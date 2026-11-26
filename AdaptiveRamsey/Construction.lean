module

public import AdaptiveRamsey.Core

/-! Adaptive matching, amplification, permutation arrays, and quantitative bound.
The previous revision passed ordinary Lean 4.35.0 verification.
This revision applies module and linter cleanup; it requires a fresh build. -/

@[expose] public section

namespace AdaptiveRamsey

noncomputable section

/-- Failure count counts labels, not distinct strategies. -/
def failureCount {r d M : ℕ} (σ : Fin M → Strategy r d) (w : Word r d) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => Fails (σ i) w).card

/-! Matching lemma: the actual deterministic state machine. -/
structure MatchState (q : ℕ) where
  active : Finset (Fin q)
  unseen : Finset (Fin q)
  used : Finset (Fin q × Fin q)

def initial (q : ℕ) : MatchState q := ⟨Finset.univ, Finset.univ, ∅⟩

/-- Perfect matching of active strategies to unseen coordinates, avoiding
    previously used pairs. -/
def PerfectOn {q : ℕ} (S : MatchState q) (P : Finset (Fin q × Fin q)) : Prop :=
  (∀ a i, (a,i) ∈ P → a ∈ S.active ∧ i ∈ S.unseen ∧ (a,i) ∉ S.used) ∧
  (∀ a ∈ S.active, ∃! i, (a,i) ∈ P) ∧
  (∀ i ∈ S.unseen, ∃! a, (a,i) ∈ P)

def chosen {q : ℕ} (r : ℕ) (S : MatchState q) : Finset (Fin q × Fin q) := by
  classical
  exact if h : 2*r < S.active.card ∧ ∃ P, PerfectOn S P
    then Classical.choose h.2 else ∅

def reveal {r q : ℕ} (w : Word r q) (j : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun i => (w i).val = j

/-- Remove exactly the successful matched strategies and their matched
    coordinates; when there are no guesses, leave the state unchanged. -/
def advance {q : ℕ} (r : ℕ) (S : MatchState q) (D : Finset (Fin q)) : MatchState q := by
  classical
  let P := chosen r S
  exact ⟨S.active.filter (fun a => ¬ ∃ i ∈ D, (a,i) ∈ P),
    S.unseen.filter (fun i => ¬ (i ∈ D ∧ ∃ a, (a,i) ∈ P)), S.used ∪ P⟩

def stateAt {r q : ℕ} (w : Word r q) : ℕ → MatchState q
  | 0 => initial q
  | j+1 => advance r (stateAt w j) (reveal w j)

def makesGuess {r q : ℕ} (a : Fin q) (w : Word r q) (p : Fin r) (i : Fin q) : Prop :=
  (a,i) ∈ chosen r (stateAt w p.val)

/-- State is a function only of prior revelations. -/
theorem stateAt_history {r q : ℕ} {u v : Word r q} (j : ℕ)
    (h : ∀ a < j, reveal u a = reveal v a) : stateAt u j = stateAt v j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hprev : ∀ a < j, reveal u a = reveal v a :=
      fun a ha => h a (Nat.lt_trans ha (Nat.lt_succ_self j))
    have hnow := h j (Nat.lt_succ_self j)
    simp only [stateAt, ih hprev, hnow]

theorem makesGuess_causal {r q : ℕ} (a : Fin q) {u v : Word r q} {p : Fin r}
    (h : HistoryEq u v p) (i : Fin q) : makesGuess a u p i ↔ makesGuess a v p i := by
  have heq : stateAt u p.val = stateAt v p.val := by
    apply stateAt_history
    intro j hj
    let j' : Fin r := ⟨j, Nat.lt_trans hj p.isLt⟩
    have hj' : j' < p := hj
    ext i
    simp only [reveal, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => congrArg Fin.val ((h j' hj' i).mp (Fin.ext hi)),
      fun hi => congrArg Fin.val ((h j' hj' i).mpr (Fin.ext hi))⟩
  unfold makesGuess
  rw [heq]

/-- M1: dense balanced bipartite graphs have perfect matchings.
    Use Mathlib's Finset.all_card_le_biUnion_card_iff_exists_injective
    on the subtypes of active and unseen. The forbidden degree is at
    most j on both sides; hence every allowed degree exceeds N/2. -/
theorem dense_matching {q r j : ℕ} (S : MatchState q)
    (hbal : S.active.card = S.unseen.card) (hN : 2*r < S.active.card)
    (hj : j ≤ r)
    (hleft : ∀ a, (S.used.filter fun e => e.1 = a).card ≤ j)
    (hright : ∀ i, (S.used.filter fun e => e.2 = i).card ≤ j) :
    ∃ P, PerfectOn S P := by
  classical
  let A := ↥S.active
  let B := ↥S.unseen
  let allowed : A → B → Prop := fun a i => (a.val,i.val) ∉ S.used
  let : DecidableRel allowed := fun _ _ => Classical.propDecidable _
  have hcA : Fintype.card A = S.active.card := by simp [A]
  have hcB : Fintype.card B = S.active.card := by simp [B, hbal]
  have badL (a : A) :
      (Finset.univ.filter (fun i : B => ¬ allowed a i)).card ≤ j := by
    apply le_trans (Finset.card_le_card_of_injOn
      (fun i : B => (a.val,i.val)) ?_ ?_) (hleft a.val)
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨by simpa [allowed] using h, rfl⟩
    · intro x hx y hy he
      exact Subtype.ext (congrArg Prod.snd he)
  have badR (i : B) :
      (Finset.univ.filter (fun a : A => ¬ allowed a i)).card ≤ j := by
    apply le_trans (Finset.card_le_card_of_injOn
      (fun a : A => (a.val,i.val)) ?_ ?_) (hright i.val)
    · intro a ha
      have h := (Finset.mem_filter.mp ha).2
      exact Finset.mem_filter.mpr ⟨by simpa [allowed] using h, rfl⟩
    · intro x hx y hy he
      exact Subtype.ext (congrArg Prod.fst he)
  have hall : ∀ T : Finset A,
      T.card ≤ (Finset.univ.filter (fun i : B => ∃ a ∈ T, allowed a i)).card := by
    intro T
    let N := Finset.univ.filter (fun i : B => ∃ a ∈ T, allowed a i)
    change T.card ≤ N.card
    by_cases hsmall : T.card ≤ j
    · by_cases hemp : T.Nonempty
      · obtain ⟨a, ha⟩ := hemp
        let U := Finset.univ.filter (allowed a)
        have hsub : U ⊆ N := by
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, (Finset.mem_filter.mp hi).2⟩
        have hpart := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset B)) (allowed a)
        have hbad := badL a
        have hcard := Finset.card_le_card hsub
        change U.card + (Finset.univ.filter (fun i : B => ¬ allowed a i)).card = _ at hpart
        rw [Finset.card_univ, hcB] at hpart
        omega
      · have hz : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        simp [hz]
    · have hfull : N = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro i
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hnone
        have hsub : T ⊆ Finset.univ.filter (fun a : A => ¬ allowed a i) := by
          intro a ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hnone ⟨a,ha,h⟩⟩
        have := Finset.card_le_card hsub
        have := badR i
        omega
      rw [hfull, Finset.card_univ, hcB, ← hcA]
      exact Finset.card_le_univ T
  obtain ⟨f,hf,hallow⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective allowed).mp hall
  have hsurj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcA.trans hcB.symm⟩ |>.2
  let P : Finset (Fin q × Fin q) := Finset.univ.image (fun a : A => (a.val,(f a).val))
  refine ⟨P, ?_, ?_, ?_⟩
  · intro a i hi
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hi
    have ha : x.val = a := congrArg Prod.fst hx
    have hb : (f x).val = i := congrArg Prod.snd hx
    exact ⟨ha ▸ x.property, hb ▸ (f x).property, by rw [← ha, ← hb]; exact hallow x⟩
  · intro a ha
    let x : A := ⟨a,ha⟩
    refine ⟨(f x).val, Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩, ?_⟩
    intro i hi
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hi
    have hxy : y = x := Subtype.ext (congrArg Prod.fst hy)
    subst y
    exact (congrArg Prod.snd hy).symm
  · intro i hi
    let y : B := ⟨i,hi⟩
    obtain ⟨x,hx⟩ := hsurj y
    refine ⟨x.val, Finset.mem_image.mpr ⟨x,Finset.mem_univ _,by simp [hx,y]⟩, ?_⟩
    intro a ha
    obtain ⟨x',_,hx'⟩ := Finset.mem_image.mp ha
    have hfx : f x' = f x := by
      apply Subtype.ext
      rw [hx]
      exact congrArg Prod.snd hx'
    have he := hf hfx
    subst x'
    exact (congrArg Prod.fst hx').symm

/-- M2: induction over rounds. Prove jointly that the sets are
    balanced, used degrees are at most j, used pairs are never repeated,
    the active set is precisely the strategies not yet successful, and
    while it has size > 2r the unseen set is precisely the unrevealed
    coordinates. Use dense_matching at each nonterminal step. -/
structure RunInvariants {r q : ℕ} (w : Word r q) : Prop where
  balanced : ∀ j ≤ r, (stateAt w j).active.card = (stateAt w j).unseen.card
  no_repeat : ∀ a (p p' : Fin r) i, makesGuess a w p i → makesGuess a w p' i → p = p'
  unrevealed : ∀ a (p : Fin r) i, makesGuess a w p i → p ≤ w i
  active_iff : ∀ a j, j ≤ r → (a ∈ (stateAt w j).active ↔
    ¬ ∃ p : Fin r, p.val < j ∧ ∃ i, makesGuess a w p i ∧ w i = p)
  unseen_large : ∀ j ≤ r, 2*r < (stateAt w j).active.card →
    ∀ i, i ∈ (stateAt w j).unseen ↔ j ≤ (w i).val

/-- One round either has no matching, or uses a perfect permitted matching. -/
theorem chosen_empty_or_perfect {q : ℕ} (r : ℕ) (S : MatchState q) :
    chosen r S = ∅ ∨ PerfectOn S (chosen r S) := by
  classical
  unfold chosen
  split
  · rename_i h
    exact Or.inr (Classical.choose_spec h.2)
  · exact Or.inl rfl

theorem chosen_perfect_of_large {q r j : ℕ} (S : MatchState q)
    (hbal : S.active.card = S.unseen.card) (hN : 2*r < S.active.card)
    (hj : j ≤ r)
    (hleft : ∀ a, (S.used.filter fun e => e.1 = a).card ≤ j)
    (hright : ∀ i, (S.used.filter fun e => e.2 = i).card ≤ j) :
    PerfectOn S (chosen r S) := by
  classical
  have h : 2*r < S.active.card ∧ ∃ P, PerfectOn S P :=
    ⟨hN,dense_matching S hbal hN hj hleft hright⟩
  unfold chosen
  rw [dite_eq_left h]
  exact Classical.choose_spec h.2

theorem chosen_mem {q : ℕ} (r : ℕ) (S : MatchState q) {a i : Fin q}
    (h : (a,i) ∈ chosen r S) : a ∈ S.active ∧ i ∈ S.unseen ∧ (a,i) ∉ S.used := by
  rcases chosen_empty_or_perfect r S with he | hp
  · rw [he] at h
    exact (Finset.notMem_empty _ h).elim
  · exact hp.1 a i h

theorem chosen_left_unique {q : ℕ} (r : ℕ) (S : MatchState q)
    {a i i' : Fin q} (hi : (a,i) ∈ chosen r S) (hi' : (a,i') ∈ chosen r S) : i = i' := by
  rcases chosen_empty_or_perfect r S with he | hp
  · rw [he] at hi
    exact (Finset.notMem_empty _ hi).elim
  · obtain ⟨j, _, hj⟩ := hp.2.1 a (chosen_mem r S hi).1
    exact (hj i hi).trans (hj i' hi').symm

theorem chosen_right_unique {q : ℕ} (r : ℕ) (S : MatchState q)
    {a a' i : Fin q} (ha : (a,i) ∈ chosen r S) (ha' : (a',i) ∈ chosen r S) : a = a' := by
  rcases chosen_empty_or_perfect r S with he | hp
  · rw [he] at ha
    exact (Finset.notMem_empty _ ha).elim
  · obtain ⟨b, _, hb⟩ := hp.2.2 i (chosen_mem r S ha).2.1
    exact (hb a ha).trans (hb a' ha').symm

theorem advance_balanced {q : ℕ} (r : ℕ) (S : MatchState q) (D : Finset (Fin q))
    (hbal : S.active.card = S.unseen.card) :
    (advance r S D).active.card = (advance r S D).unseen.card := by
  classical
  let P := chosen r S
  let Q := P.filter (fun e => e.2 ∈ D)
  let A := Q.image Prod.fst
  let B := Q.image Prod.snd
  have ha : A ⊆ S.active := by
    intro a ha
    obtain ⟨⟨x,i⟩,hx,rfl⟩ := Finset.mem_image.mp ha
    exact (chosen_mem r S (Finset.mem_filter.mp hx).1).1
  have hb : B ⊆ S.unseen := by
    intro i hi
    obtain ⟨⟨a,x⟩,hx,rfl⟩ := Finset.mem_image.mp hi
    exact (chosen_mem r S (Finset.mem_filter.mp hx).1).2.1
  have hA : A.card = Q.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    rcases x with ⟨a,i⟩; rcases y with ⟨b,j⟩
    change a = b at he
    subst b
    have h := chosen_left_unique r S (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
    cases h; rfl
  have hB : B.card = Q.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    rcases x with ⟨a,i⟩; rcases y with ⟨b,j⟩
    change i = j at he
    subst j
    have h := chosen_right_unique r S (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
    cases h; rfl
  have hA' : (advance r S D).active = S.active \ A := by
    ext a
    simp only [advance, Finset.mem_filter, Finset.mem_sdiff, A, Q, Finset.mem_image]
    constructor
    · rintro ⟨ha,hn⟩
      refine ⟨ha,?_⟩
      rintro ⟨⟨x,i⟩,⟨hp,hi⟩,he⟩
      change x = a at he
      subst x
      exact hn ⟨i,hi,hp⟩
    · rintro ⟨ha,hn⟩
      refine ⟨ha,?_⟩
      rintro ⟨i,hi,hp⟩
      exact hn ⟨(a,i),⟨hp,hi⟩,rfl⟩
  have hB' : (advance r S D).unseen = S.unseen \ B := by
    ext i
    simp only [advance, Finset.mem_filter, Finset.mem_sdiff, B, Q, Finset.mem_image]
    constructor
    · rintro ⟨hi,hn⟩
      refine ⟨hi,?_⟩
      rintro ⟨⟨a,x⟩,⟨hp,hd⟩,he⟩
      change x = i at he
      subst x
      exact hn ⟨hd,a,hp⟩
    · rintro ⟨hi,hn⟩
      refine ⟨hi,?_⟩
      rintro ⟨hd,a,hp⟩
      exact hn ⟨(a,i),⟨hp,hd⟩,rfl⟩
  rw [hA', hB', Finset.card_sdiff_of_subset ha, Finset.card_sdiff_of_subset hb, hA, hB, hbal]

theorem advance_used_left {q : ℕ} (r : ℕ) (S : MatchState q) (D : Finset (Fin q)) (a : Fin q) :
    ((advance r S D).used.filter fun e => e.1 = a).card ≤
      (S.used.filter fun e => e.1 = a).card + 1 := by
  classical
  let P := chosen r S
  have h : (P.filter fun e => e.1 = a).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    rcases x with ⟨b,i⟩; rcases y with ⟨c,j⟩
    obtain ⟨hx,hba⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hca⟩ := Finset.mem_filter.mp hy
    change b = a at hba; change c = a at hca
    subst b; subst c
    have he := chosen_left_unique r S hx hy
    cases he; rfl
  change ((S.used ∪ P).filter fun e => e.1 = a).card ≤ _
  rw [Finset.filter_union]
  exact (Finset.card_union_le _ _).trans (by omega)

theorem advance_used_right {q : ℕ} (r : ℕ) (S : MatchState q) (D : Finset (Fin q)) (i : Fin q) :
    ((advance r S D).used.filter fun e => e.2 = i).card ≤
      (S.used.filter fun e => e.2 = i).card + 1 := by
  classical
  let P := chosen r S
  have h : (P.filter fun e => e.2 = i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    rcases x with ⟨a,j⟩; rcases y with ⟨b,k⟩
    obtain ⟨hx,hji⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hki⟩ := Finset.mem_filter.mp hy
    change j = i at hji; change k = i at hki
    subst j; subst k
    have he := chosen_right_unique r S hx hy
    cases he; rfl
  change ((S.used ∪ P).filter fun e => e.2 = i).card ≤ _
  rw [Finset.filter_union]
  exact (Finset.card_union_le _ _).trans (by omega)

structure RoundInvariant {r q : ℕ} (w : Word r q) (j : ℕ) : Prop where
  balanced : (stateAt w j).active.card = (stateAt w j).unseen.card
  left_deg : ∀ a, ((stateAt w j).used.filter fun e => e.1 = a).card ≤ j
  right_deg : ∀ i, ((stateAt w j).used.filter fun e => e.2 = i).card ≤ j
  active_iff : ∀ a, a ∈ (stateAt w j).active ↔
    ¬ ∃ p : Fin r, p.val < j ∧ ∃ i, makesGuess a w p i ∧ w i = p
  unseen_large : 2*r < (stateAt w j).active.card →
    ∀ i, i ∈ (stateAt w j).unseen ↔ j ≤ (w i).val

theorem round_invariant {r q : ℕ} (w : Word r q) (j : ℕ) (hj : j ≤ r) :
    RoundInvariant w j := by
  classical
  induction j with
  | zero =>
    constructor <;> simp [stateAt, initial]
  | succ j ih =>
    have hprev := ih (by omega)
    let S := stateAt w j
    let D := reveal w j
    let p : Fin r := ⟨j,by omega⟩
    have hbal := advance_balanced r S D hprev.balanced
    have hleft (a : Fin q) := (advance_used_left r S D a).trans (Nat.add_le_add_right (hprev.left_deg a) 1)
    have hright (i : Fin q) := (advance_used_right r S D i).trans (Nat.add_le_add_right (hprev.right_deg i) 1)
    refine ⟨hbal,hleft,hright,?_,?_⟩
    · intro a
      change (a ∈ (advance r S D).active) ↔ _
      simp only [advance, Finset.mem_filter]
      rw [show a ∈ S.active ↔ _ from hprev.active_iff a]
      constructor
      · rintro ⟨hold,hnow⟩ ⟨p',hp',i,hi,he⟩
        by_cases hlt : p'.val < j
        · exact hold ⟨p',hlt,i,hi,he⟩
        · have hval : p'.val = j := by omega
          have hp : p' = p := Fin.ext hval
          have he' : w i = p := he.trans hp
          have hi' : makesGuess a w p i := hp ▸ hi
          apply hnow
          refine ⟨i,?_,?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Fin.val he'⟩
          · exact hi'
      · intro hn
        refine ⟨?_,?_⟩
        · rintro ⟨p',hp',i,hi,he⟩
          exact hn ⟨p',by omega,i,hi,he⟩
        · rintro ⟨i,hi,hpair⟩
          have he : w i = p := Fin.ext (Finset.mem_filter.mp hi).2
          exact hn ⟨p,by dsimp [p]; omega,i,hpair,he⟩
    · intro hlarge i
      have hsub : (advance r S D).active ⊆ S.active := by
        intro a ha
        exact (Finset.mem_filter.mp ha).1
      have hN : 2*r < S.active.card := lt_of_lt_of_le hlarge (Finset.card_le_card hsub)
      have hp := chosen_perfect_of_large S hprev.balanced hN (by omega) hprev.left_deg hprev.right_deg
      change i ∈ (advance r S D).unseen ↔ j+1 ≤ (w i).val
      simp only [advance,Finset.mem_filter]
      constructor
      · rintro ⟨hi,hn⟩
        have hge := (hprev.unseen_large hN i).mp hi
        have hne : (w i).val ≠ j := by
          intro he
          obtain ⟨a,ha,_⟩ := hp.2.2 i hi
          exact hn ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,a,ha⟩
        omega
      · intro hge
        have hi : i ∈ S.unseen := (hprev.unseen_large hN i).mpr (by omega)
        refine ⟨hi,?_⟩
        rintro ⟨hd,_⟩
        have he : (w i).val = j := (Finset.mem_filter.mp hd).2
        omega

theorem used_mono {r q : ℕ} (w : Word r q) {a b : ℕ} (h : a ≤ b) :
    (stateAt w a).used ⊆ (stateAt w b).used := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    rw [ha]
  | succ b ih =>
    by_cases he : a = b+1
    · subst a; exact fun _ h => h
    · have h' : a ≤ b := by omega
      intro x hx
      change x ∈ (stateAt w b).used ∪ chosen r (stateAt w b)
      exact Finset.mem_union.mpr (Or.inl (ih h' hx))

theorem run_invariants {r q : ℕ} (w : Word r q) : RunInvariants w := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j hj
    exact (round_invariant w j hj).balanced
  · intro a p p' i hp hp'
    by_contra hne
    have aux (u v : Fin r) (hlt : u < v) (hu : makesGuess a w u i)
        (hv : makesGuess a w v i) : False := by
      have hmem : (a,i) ∈ (stateAt w (u.val+1)).used := by
        change (a,i) ∈ (stateAt w u.val).used ∪ chosen r (stateAt w u.val)
        exact Finset.mem_union.mpr (Or.inr hu)
      have hsub := used_mono w (a := u.val+1) (b := v.val) (by exact hlt)
      exact (chosen_mem r (stateAt w v.val) hv).2.2 (hsub hmem)
    rcases lt_or_gt_of_ne hne with h | h
    · exact aux p p' h hp hp'
    · exact aux p' p h hp' hp
  · intro a p i hp
    have hlarge : 2*r < (stateAt w p.val).active.card := by
      by_contra hnot
      unfold makesGuess chosen at hp
      rw [dite_eq_right (fun h => hnot h.1)] at hp
      exact Finset.notMem_empty _ hp
    exact ((round_invariant w p.val p.isLt.le).unseen_large hlarge i).mp
      (chosen_mem r (stateAt w p.val) hp).2.1
  · intro a j hj
    exact (round_invariant w j hj).active_iff a
  · intro j hj
    exact (round_invariant w j hj).unseen_large

/-- Paper's matching lemma, reduced to M1/M2. -/
theorem matching_strategies (r q : ℕ) (hr : 2 ≤ r) (_hq : 2*r ≤ q) :
    ∃ σ : Fin q → Strategy r q, ∀ w, failureCount σ w ≤ 2*r := by
  classical
  let σ : Fin q → Strategy r q := fun a =>
    { guess := makesGuess a
      causal := fun h i => makesGuess_causal a h i
      once := fun {w} {p} {p'} {i} hp hp' => (run_invariants w).no_repeat a p p' i hp hp'
      unrevealed := fun {w} {p} {i} hp => (run_invariants w).unrevealed a p i hp }
  refine ⟨σ, ?_⟩
  intro w
  let S := stateAt w r
  have hI := run_invariants w
  have hsmall : S.active.card ≤ 2*r := by
    by_contra! hlarge
    have hempty : S.unseen = ∅ := by
      ext i
      simp only [Finset.notMem_empty, iff_false]
      intro hi
      have hge := (hI.unseen_large r (le_refl r) hlarge i).mp hi
      exact (Nat.not_le_of_lt (w i).isLt) hge
    have hbal := hI.balanced r (le_refl r)
    change S.active.card = S.unseen.card at hbal
    rw [hempty, Finset.card_empty] at hbal
    omega
  have heq : (Finset.univ.filter fun a => Fails (σ a) w) = S.active := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show a ∈ S.active ↔ _ from hI.active_iff a r (le_refl r)]
    constructor
    · intro hf hbad
      obtain ⟨p, _, i, hg, he⟩ := hbad
      apply hf i
      change makesGuess a w (w i) i
      rwa [he]
    · intro hf i hi
      apply hf
      exact ⟨w i, (w i).isLt, i, hi, rfl⟩
  unfold failureCount
  rw [heq]
  exact hsmall

/-! Amplification: separate the counting of labels from the adaptive game. -/

def ListSeparating {M L q b : ℕ} (code : Fin M → Fin L → Fin q) : Prop :=
  ∀ J : Finset (Fin M), J.card = q →
    ∃ l : Fin L, b < (J.image fun a => code a l).card

/-- A1: probabilistic amplification as a finite counting lemma.
    If q = 8r, b = 2r and M < 2^L, count bad codes by choosing q indices
    and, independently in each block, a b-set of labels. The union bound
    is at most M^q * 2^(-qL) < 1. No probability API is required. -/
theorem exists_listSeparating (r M L : ℕ) (hr : 2 ≤ r) (hM : M < 2^L) :
    ∃ code : Fin M → Fin L → Fin (8*r), ListSeparating (b := 2*r) code := by
  classical
  let q := 8*r
  let b := 2*r
  have hq : 0 < q := by dsimp [q]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hqb : b ≤ q := by dsimp [b,q]; omega
  have h4 : q = 4*b := by dsimp [q,b]; omega
  by_cases hsmall : M < q
  · refine ⟨fun _ _ => ⟨0,hq⟩,?_⟩
    intro J hJ
    have h := Finset.card_le_univ J
    rw [Fintype.card_fin,hJ] at h
    omega
  have hqM : q ≤ M := by omega
  let Code := Fin M → Fin L → Fin q
  let Js := (Finset.univ : Finset (Fin M)).powersetCard q
  let Bs := (Finset.univ : Finset (Fin q)).powersetCard b
  let Constraints := ↥Js × (Fin L → ↥Bs)
  let valid (c : Constraints) : Finset Code := Finset.univ.filter
    (fun f => ∀ a ∈ c.1.val, ∀ l, f a l ∈ (c.2 l).val)
  have hcardJ (J : ↥Js) : J.val.card = q := (Finset.mem_powersetCard.mp J.property).2
  have hcardB (B : ↥Bs) : B.val.card = b := (Finset.mem_powersetCard.mp B.property).2
  let bound := b^(q*L) * q^((M-q)*L)
  have hvalid (c : Constraints) : (valid c).card ≤ bound := by
    let J := c.1.val
    let K := (Finset.univ : Finset (Fin M)) \ J
    have hK : K.card = M-q := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ J),Finset.card_univ,Fintype.card_fin,hcardJ c.1]
    let ej : ↥J ≃ Fin q := J.equivFinOfCardEq (hcardJ c.1)
    let ek : ↥K ≃ Fin (M-q) := K.equivFinOfCardEq hK
    let eb (l : Fin L) : ↥(c.2 l).val ≃ Fin b := (c.2 l).val.equivFinOfCardEq (hcardB (c.2 l))
    let pack : ↥(valid c) → ((Fin q → Fin L → Fin b) × (Fin (M-q) → Fin L → Fin q)) :=
      fun f => (fun a l => eb l ⟨f.val (ej.symm a).val l,
        (Finset.mem_filter.mp f.property).2 _ (ej.symm a).property l⟩,
        fun a l => f.val (ek.symm a).val l)
    have hinj : Function.Injective pack := by
      intro f g hfg
      apply Subtype.ext
      funext a l
      by_cases ha : a ∈ J
      · have he := congrFun (congrFun (congrArg Prod.fst hfg) (ej ⟨a,ha⟩)) l
        have hsub := (eb l).injective he
        simpa [pack] using congrArg Subtype.val hsub
      · have ha' : a ∈ K := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ha⟩
        have he := congrFun (congrFun (congrArg Prod.snd hfg) (ek ⟨a,ha'⟩)) l
        simpa [pack] using he
    have hc := Fintype.card_le_of_injective pack hinj
    simpa [bound, Fintype.card_fun, ← pow_mul, Nat.mul_comm] using hc
  by_contra! hnone
  have hcover : (Finset.univ : Finset Code) ⊆ (Finset.univ : Finset Constraints).biUnion valid := by
    intro f _
    have hbad := hnone f
    unfold ListSeparating at hbad
    push Not at hbad
    obtain ⟨J,hJ,hJbad⟩ := hbad
    have hj : J ∈ Js := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hJ⟩
    have hB (l : Fin L) : ∃ B : ↥Bs, (J.image fun a => f a l) ⊆ B.val := by
      obtain ⟨B,hsub,huniv,hcard⟩ := Finset.exists_subsuperset_card_eq
        (Finset.subset_univ (J.image fun a => f a l)) (hJbad l)
        (by simpa using hqb)
      exact ⟨⟨B,Finset.mem_powersetCard.mpr ⟨huniv,hcard⟩⟩,hsub⟩
    choose B hB using hB
    let c : Constraints := (⟨J,hj⟩,B)
    apply Finset.mem_biUnion.mpr
    refine ⟨c,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    intro a ha l
    exact hB l (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
  have hcount : Fintype.card Code ≤ Fintype.card Constraints * bound := by
    calc
      Fintype.card Code ≤ ((Finset.univ : Finset Constraints).biUnion valid).card := Finset.card_le_card hcover
      _ ≤ ∑ c : Constraints, (valid c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c : Constraints, bound := Finset.sum_le_sum fun c _ => hvalid c
      _ = Fintype.card Constraints * bound := by simp
  have hjc : Fintype.card ↥Js ≤ M^q := by
    have he : Fintype.card ↥Js = M.choose q := by simp [Js]
    rw [he]
    exact Nat.choose_le_pow _ _
  have hbc : Fintype.card ↥Bs ≤ 2^q := by
    have he : Fintype.card ↥Bs = q.choose b := by simp [Bs]
    rw [he]
    exact Nat.choose_le_two_pow _ _
  have hconstraints : Fintype.card Constraints ≤ M^q * (2^q)^L := by
    simp only [Constraints,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    exact Nat.mul_le_mul hjc (Nat.pow_le_pow_left hbc L)
  have hMpow : M^q < (2^L)^q := Nat.pow_lt_pow_left hM (by omega)
  have hpos : 0 < (2^q : ℕ)^L * bound := by dsimp [bound]; positivity
  have hstrict : M^q * (2^q)^L * bound < (2^L)^q * (2^q)^L * bound := by
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right hMpow (by positivity)) (by dsimp [bound]; positivity)
  have heq : (2^L)^q * (2^q)^L * bound = q^(M*L) := by
    have h1 : (2^L : ℕ)^q = 2^(q*L) := by rw [← pow_mul, Nat.mul_comm L q]
    have h2 : (2^q : ℕ)^L = 2^(q*L) := by rw [← pow_mul]
    rw [h1,h2]
    dsimp [bound]
    calc
      2^(q*L) * 2^(q*L) * (b^(q*L) * q^((M-q)*L)) =
          (2*2*b)^(q*L) * q^((M-q)*L) := by simp only [mul_pow]; ring
      _ = q^(q*L) * q^((M-q)*L) := by rw [h4]
      _ = q^(M*L) := by rw [← pow_add,← Nat.add_mul,Nat.add_sub_of_le hqM]
  have hc : Fintype.card Code = q^(M*L) := by simp [Code,← pow_mul,Nat.mul_comm]
  rw [hc] at hcount
  exact (not_lt_of_ge (hcount.trans (Nat.mul_le_mul_right bound hconstraints))) (heq ▸ hstrict)

/-- Compose base strategies on disjoint coordinate blocks. The equivalence
    e identifies the global coordinate with (block, local coordinate). -/
def blockStrategy {r q L d : ℕ} (e : Fin d ≃ Fin L × Fin q)
    (base : Fin q → Strategy r q) (labels : Fin L → Fin q) : Strategy r d where
  guess w p i := (base (labels (e i).1)).guess
    (fun j => w (e.symm ((e i).1,j))) p (e i).2
  causal := by
    intro u v p h i
    apply (base (labels (e i).1)).causal
    intro j hj a
    exact h j hj (e.symm ((e i).1,a))
  once := by
    intro w p p' i hp hp'
    exact (base (labels (e i).1)).once hp hp'
  unrevealed := by
    intro w p i hp
    have h := (base (labels (e i).1)).unrevealed hp
    simpa using h

/-- If q global strategies fail, their labels in each
    block belong to the at-most-2r base failures. Apply ListSeparating.
    Use an equivalence Fin ((8*r)*L) ≃ Fin L × Fin (8*r). -/
theorem amplification (r M L : ℕ) (hr : 2 ≤ r) (hM : M < 2^L) :
    ∃ σ : Fin M → Strategy r ((8*r)*L), ∀ w, failureCount σ w < 8*r := by
  obtain ⟨base, hb⟩ := matching_strategies r (8*r) hr (by omega)
  obtain ⟨code, hcode⟩ := exists_listSeparating r M L hr hM
  classical
  let e : Fin ((8*r)*L) ≃ Fin L × Fin (8*r) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let σ : Fin M → Strategy r ((8*r)*L) := fun a => blockStrategy e base (code a)
  refine ⟨σ, ?_⟩
  intro w
  let F : Finset (Fin M) := Finset.univ.filter fun a => Fails (σ a) w
  change F.card < 8*r
  by_contra! hlarge
  obtain ⟨J, hJF, hJ⟩ := Finset.exists_subset_card_eq hlarge
  obtain ⟨l, hl⟩ := hcode J hJ
  let w' : Word r (8*r) := fun j => w (e.symm (l,j))
  let B : Finset (Fin (8*r)) := Finset.univ.filter fun a => Fails (base a) w'
  have hsub : (J.image fun a => code a l) ⊆ B := by
    intro a ha
    obtain ⟨b, hbJ, rfl⟩ := Finset.mem_image.mp ha
    have hfail := (Finset.mem_filter.mp (hJF hbJ)).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro j hj
    have hn := hfail (e.symm (l,j))
    apply hn
    change (base (code b (e (e.symm (l,j))).1)).guess
      (fun i => w (e.symm ((e (e.symm (l,j))).1,i)))
      (w (e.symm (l,j))) (e (e.symm (l,j))).2
    simpa [Correct, w'] using hj
  have hcard := Finset.card_le_card hsub
  have hB := hb w'
  change B.card ≤ 2*r at hB
  omega

/-- Integer parameter choices avoid ceilings of real logarithms.
    They may use slightly more coordinates than the note, but have
    the same order O(r^2 log r). -/
def repairWidth (r : ℕ) := 8*r
def blockCount (r : ℕ) := repairWidth r * (Nat.log 2 r + 1) + 1
def guessWidth (r : ℕ) := repairWidth r * blockCount r

/-- A3: instantiate M = r^m, transport Fin M to Word r m
    using Fintype.card_fun, and choose injections from failure subtypes
    into Fin m. Values of repair at successful indices can be arbitrary. -/
theorem exists_repairFamily (r : ℕ) (hr : 2 ≤ r) :
    Nonempty (RepairFamily r (repairWidth r) (guessWidth r)) := by
  classical
  let m := repairWidth r
  let L := blockCount r
  let M := r^m
  have hm : 0 < m := by dsimp [m,repairWidth]; omega
  have hrpow : r < 2^(Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by decide) r
  have hp : r^m ≤ (2^(Nat.log 2 r + 1))^m := Nat.pow_le_pow_left (le_of_lt hrpow) _
  have hM : M < 2^L := by
    calc
      M ≤ (2^(Nat.log 2 r + 1))^m := hp
      _ = 2^(m*(Nat.log 2 r + 1)) := by rw [← pow_mul, Nat.mul_comm (Nat.log 2 r + 1) m]
      _ < 2^L := by
        dsimp [L,blockCount,m]
        rw [Nat.pow_succ]
        have hp0 : 0 < (2 : ℕ)^(repairWidth r * (Nat.log 2 r + 1)) := by positivity
        omega
  obtain ⟨σ,hσ⟩ := amplification r M L hr hM
  let e : Word r m ≃ Fin M := Fintype.equivFinOfCardEq (by simp [Word,M])
  let Fail (w : Word r (guessWidth r)) := Finset.univ.filter (fun a : Fin M => Fails (σ a) w)
  have hc (w : Word r (guessWidth r)) : (Fail w).card ≤ m := le_of_lt (hσ w)
  let inj (w : Word r (guessWidth r)) : ↥(Fail w) ↪ Fin m :=
    (Fail w).equivFin.toEmbedding.trans (Fin.castLEEmb (hc w))
  let repair (w : Word r (guessWidth r)) (z : Word r m) : Fin m :=
    if hz : e z ∈ Fail w then inj w ⟨e z,hz⟩ else ⟨0,hm⟩
  refine ⟨{strategy := fun z => σ (e z), repair := repair, repair_inj := ?_}⟩
  intro w u v hu hv he
  have hu' : e u ∈ Fail w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩
  have hv' : e v ∈ Fail w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
  change repair w u = repair w v at he
  have hh : inj w ⟨e u,hu'⟩ = inj w ⟨e v,hv'⟩ := by
    simpa only [repair,dite_eq_left hu',dite_eq_left hv'] using he
  exact e.injective (congrArg Subtype.val ((inj w).injective hh))

/-! Permutation arrays and finite packing. -/
abbrev ArrayVertex (s t : ℕ) := Fin t → Equiv.Perm (Fin s)
abbrev Palette (s t : ℕ) := Fin s × Fin t

def arrayRow {s t : ℕ} (X : ArrayVertex s t) (p : Fin s) : Fin t → Fin s :=
  fun i => X i p

def arrayRank {s t : ℕ} (X : ArrayVertex s t) (c : Palette s t) : Fin s :=
  (X c.2).symm c.1

def RowSeparated {s t : ℕ} (V : Finset (ArrayVertex s t)) (d : ℕ) : Prop :=
  ∀ X ∈ V, ∀ Y ∈ V, ∀ p : Fin s,
    arrayRow X p ≠ arrayRow Y p →
    d ≤ (Finset.univ.filter fun i : Fin t => arrayRow X p i ≠ arrayRow Y p i).card

/-- Counting a Hamming ball by recording the support and its replacement values. -/
theorem ball_card_le (s t d : ℕ) (hs : 0 < s) (x : Word s t) :
    (Finset.univ.filter (fun y : Word s t =>
      (Finset.univ.filter fun i : Fin t => x i ≠ y i).card < d)).card ≤ 2^t*s^d := by
  classical
  let B := Finset.univ.filter (fun y : Word s t =>
      (Finset.univ.filter fun i : Fin t => x i ≠ y i).card < d)
  let D (y : Word s t) := Finset.univ.filter (fun i : Fin t => x i ≠ y i)
  let vals (y : Word s t) (j : Fin d) : Fin s :=
    if h : j.val < (D y).card then y ((D y).equivFin.symm ⟨j.val,h⟩).val
    else ⟨0,hs⟩
  let f : ↥B → Finset (Fin t) × (Fin d → Fin s) := fun y => (D y.val,vals y.val)
  have hf : Function.Injective f := by
    intro y z he
    have hD : D y.val = D z.val := congrArg Prod.fst he
    have hval : vals y.val = vals z.val := congrArg Prod.snd he
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ D y.val
    · have hsize : (D y.val).card < d := (Finset.mem_filter.mp y.property).2
      let a := (D y.val).equivFin ⟨i,hi⟩
      let j : Fin d := Fin.castLE (le_of_lt hsize) a
      have h := congrFun hval j
      have hz : i ∈ D z.val := hD ▸ hi
      have hd : j.val < (D y.val).card := a.isLt
      -- Rewrite the common support before evaluating its enumerations.
      have eval (w : Word s t) (hh : D w = D y.val) (hw : i ∈ D w) : vals w j = w i := by
        unfold vals
        have hlt : j.val < (D w).card := by rw [hh]; exact hd
        rw [dite_eq_left hlt]
        congr 1
        have enum_eq (T : Finset (Fin t)) (hT : T = D y.val)
            (h : j.val < T.card) : (T.equivFin.symm ⟨j.val,h⟩).val = i := by
          subst T
          change ((D y.val).equivFin.symm a).val = i
          exact congrArg Subtype.val ((D y.val).equivFin.symm_apply_apply ⟨i,hi⟩)
        exact enum_eq (D w) hh hlt
      rw [eval y.val rfl hi, eval z.val hD.symm hz] at h
      exact h
    · have hz : i ∉ D z.val := by simpa [← hD] using hi
      have hy' : x i = y.val i := by simpa [D] using hi
      have hz' : x i = z.val i := by simpa [D] using hz
      exact hy'.symm.trans hz'
  have hc := Fintype.card_le_of_injective f hf
  change B.card ≤ 2^t*s^d
  rw [← Fintype.card_coe B]
  simpa using hc

/-- Greedy colouring of the row graph, with an explicit finite palette. -/
theorem row_labels (s t d : ℕ) (hs : 0 < s) :
    ∃ f : Word s t → Fin (2^t*s^d), ∀ x y, x ≠ y →
      (Finset.univ.filter fun i : Fin t => x i ≠ y i).card < d → f x ≠ f y := by
  classical
  let B := 2^t*s^d
  have hB : 0 < B := by dsimp [B]; positivity
  let near (x y : Word s t) : Prop :=
    (Finset.univ.filter fun i : Fin t => x i ≠ y i).card < d
  have symm (x y : Word s t) : near x y ↔ near y x := by
    have he : (Finset.univ.filter fun i : Fin t => x i ≠ y i) =
        (Finset.univ.filter fun i : Fin t => y i ≠ x i) := by
      ext i
      simp [ne_comm]
    simp only [near,he]
  have aux (A : Finset (Word s t)) : ∃ f : Word s t → Fin B,
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → near x y → f x ≠ f y := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,hB⟩,by simp⟩
    | @insert a A ha ih =>
      obtain ⟨f,hf⟩ := ih
      let N := A.filter (near a)
      have hN : N.card < B := by
        by_cases hd : d = 0
        · have he : N = ∅ := by ext y; simp [N,near,hd]
          simpa [he] using hB
        · let C := Finset.univ.filter (near a)
          have hac : a ∈ C := by simp [C,near,Nat.pos_of_ne_zero hd]
          have hsub : N ⊆ C.erase a := by
            intro y hy
            have hh := Finset.mem_filter.mp hy
            apply Finset.mem_erase.mpr
            refine ⟨fun he => ha (he ▸ hh.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.2⟩⟩
          have hc := ball_card_le s t d hs a
          change C.card ≤ B at hc
          have hnc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hac] at hnc
          have hp := Finset.card_pos.mpr ⟨a,hac⟩
          omega
      have hused : (N.image f).card < (Finset.univ : Finset (Fin B)).card := by
        rw [Finset.card_univ,Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_image_le hN
      obtain ⟨b,_,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hused
      let g : Word s t → Fin B := fun x => if x = a then b else f x
      refine ⟨g,?_⟩
      intro x hx y hy hxy hn
      by_cases hxa : x = a
      · subst x
        have hya : y ≠ a := hxy.symm
        have hyA := (Finset.mem_insert.mp hy).resolve_left hya
        have hyN : y ∈ N := Finset.mem_filter.mpr ⟨hyA,hn⟩
        have hneq : b ≠ f y := fun he => hb (Finset.mem_image.mpr ⟨y,hyN,he.symm⟩)
        simpa [g,hya] using hneq
      · by_cases hya : y = a
        · subst y
          have hxA := (Finset.mem_insert.mp hx).resolve_left hxa
          have hxN : x ∈ N := Finset.mem_filter.mpr ⟨hxA,(symm x a).mp hn⟩
          have hneq : f x ≠ b := fun he => hb (Finset.mem_image.mpr ⟨x,hxN,he⟩)
          simpa [g,hxa] using hneq
        · have hxA := (Finset.mem_insert.mp hx).resolve_left hxa
          have hyA := (Finset.mem_insert.mp hy).resolve_left hya
          simpa [g,hxa,hya] using hf x hxA y hyA hxy hn
  obtain ⟨f,hf⟩ := aux Finset.univ
  exact ⟨f,fun x y h hn => hf x (Finset.mem_univ _) y (Finset.mem_univ _) h hn⟩

/-- The single term of the exponential series at index s gives s! ≥ (s/e)^s. -/
theorem factorial_real_lower (s : ℕ) :
    ((s : ℝ)/Real.exp 1)^s ≤ (s.factorial : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (s : ℝ)) (by positivity) (s+1)
  have hterm : (s : ℝ)^s / (s.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (s+1), (s : ℝ)^i / (i.factorial : ℝ) := by
    exact Finset.single_le_sum (f := fun i => (s : ℝ)^i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self s))
  have hf : 0 < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  have hpow := (div_le_iff₀ hf).mp (hterm.trans h)
  rw [div_pow]
  apply (div_le_iff₀ (by positivity : 0 < (Real.exp 1)^s)).mpr
  have hexp : Real.exp (s : ℝ) = (Real.exp 1)^s := by
    rw [← Real.exp_nat_mul]; simp
  rw [hexp] at hpow
  linarith only [hpow]

/-- P1: the finite Hamming-graph colouring and pigeonhole
    argument in construction proposition of the note. Count arrays by (s!)^t;
    colour the row graph with ≤ 2^t*s^d labels and take the largest
    common row-label fibre. Use s! ≥ (s/e)^s for the last inequality. -/
theorem exists_large_array_family (s t d : ℕ) (hs : 2 ≤ s) (_hdt : d ≤ t)
    (hlog : (d : ℝ) * Real.log s ≤ t) :
    ∃ V : Finset (ArrayVertex s t), RowSeparated V d ∧
      ((s : ℝ) / (2 * Real.exp 2))^(s*t) ≤ (V.card : ℝ) := by
  classical
  let B := 2^t*s^d
  have hspos : 0 < s := by omega
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hspos
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨f,hf⟩ := row_labels s t d hspos
  let label : ArrayVertex s t → Fin s → Fin B := fun X p => f (arrayRow X p)
  have hBreal : (B : ℝ) ≤ (2*Real.exp 1)^t := by
    have hdlog : (s : ℝ)^d ≤ Real.exp (t : ℝ) := by
      have he := Real.exp_le_exp.mpr hlog
      rw [Real.exp_nat_mul, Real.exp_log hsR] at he
      exact he
    have h := mul_le_mul_of_nonneg_left hdlog (by positivity : 0 ≤ (2:ℝ)^t)
    have he : Real.exp (t : ℝ) = (Real.exp 1)^t := by rw [← Real.exp_nat_mul]; simp
    rw [he,← mul_pow] at h
    simpa [B,Nat.cast_mul,Nat.cast_pow] using h
  let a : ℝ := ((s : ℝ)/(2*Real.exp 2))^(s*t)
  have hcount : (Fintype.card (Fin s → Fin B) : ℝ) * a ≤
      (Fintype.card (ArrayVertex s t) : ℝ) := by
    have h1 : (B : ℝ)^s ≤ (2*Real.exp 1)^(s*t) := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (B : ℝ)) hBreal s
      simpa [← pow_mul,Nat.mul_comm] using hh
    have h2 : (2*Real.exp 1)^(s*t)*a = ((s : ℝ)/Real.exp 1)^(s*t) := by
      dsimp [a]
      rw [← mul_pow]
      congr 1
      rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
      field_simp [Real.exp_ne_zero]
    have h3 : ((s : ℝ)/Real.exp 1)^(s*t) ≤ (s.factorial : ℝ)^t := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (factorial_real_lower s) t
    have h4 : (B : ℝ)^s*a ≤ (s.factorial : ℝ)^t := by
      calc
        _ ≤ (2*Real.exp 1)^(s*t)*a := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := h2
        _ ≤ _ := h3
    simpa [ArrayVertex,Fintype.card_fun,Fintype.card_perm,Nat.cast_pow] using h4
  let : Nonempty (Fin B) := ⟨⟨0,hB⟩⟩
  obtain ⟨l,hl,hsize⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := (Finset.univ : Finset (ArrayVertex s t)))
    (t := (Finset.univ : Finset (Fin s → Fin B))) (f := label) (b := a)
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty (by simpa [nsmul_eq_mul] using hcount)
  let V := Finset.univ.filter (fun X : ArrayVertex s t => label X = l)
  refine ⟨V,?_ ,hsize⟩
  intro X hX Y hY p hne
  have hlabel : label X = label Y := ((Finset.mem_filter.mp hX).2).trans ((Finset.mem_filter.mp hY).2).symm
  by_contra! hdist
  exact hf (arrayRow X p) (arrayRow Y p) hne hdist (congrFun hlabel p)

/-- P2: construct the Scheme from separated rows and the
    adaptive family. Choose an arbitrary strict total order of row sets;
    choose m and d distinct colours in the two row differences. Rank
    inequalities follow because every column is a permutation and all
    earlier rows agree. Choices must depend on the ordered row pair only.
    For ordered row pairs not used by vertices, choose arbitrary injections.
    The inequality d ≤ s*t guarantees enough palette elements. -/
theorem scheme_of_arrays (s t m d : ℕ) (hs : 2 ≤ s) (hm : m ≤ d)
    (hdt : d ≤ t) (family : RepairFamily s m d)
    (V : Finset (ArrayVertex s t)) (hsep : RowSeparated V d) :
    Nonempty (Scheme (↥V) (Palette s t) s m d (fun X => arrayRank X.val)) := by
  classical
  let C := Palette s t
  let rank : ↥V → C → Fin s := fun X => arrayRank X.val
  let diff (U W : Set C) : Finset C := Finset.univ.filter (fun c => c ∈ U ∧ c ∉ W)
  let : Fintype (Set C) := Fintype.ofFinite _
  let ord := Fintype.equivFin (Set C)
  let before (U W : Set C) : Prop := ord U < ord W
  have hd (x y : ↥V) (p : Fin s) (h : FirstDiff rank x y p) :
      d ≤ (diff (Row rank x p) (Row rank y p)).card := by
    have hne : arrayRow x.val p ≠ arrayRow y.val p := by
      intro he
      apply h.2
      ext c
      change (x.val c.2).symm c.1 = p ↔ (y.val c.2).symm c.1 = p
      have hcol := congrFun he c.2
      change x.val c.2 p = y.val c.2 p at hcol
      constructor <;> intro hh
      · apply (y.val c.2).injective
        simpa using (congrArg (x.val c.2) hh).trans hcol
      · apply (x.val c.2).injective
        simpa using (congrArg (y.val c.2) hh).trans hcol.symm
    have hsep' := hsep x.val x.property y.val y.property p hne
    apply le_trans hsep'
    apply Finset.card_le_card_of_injOn (fun i : Fin t => (x.val i p,i))
    · intro i hi
      have hn := (Finset.mem_filter.mp hi).2
      change x.val i p ≠ y.val i p at hn
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · change (x.val i).symm (x.val i p) = p
        simp
      · change (y.val i).symm (x.val i p) ≠ p
        intro hh
        exact hn (by simpa using congrArg (y.val i) hh)
    · intro i hi j hj hij
      exact congrArg Prod.snd hij
  let ebase : Fin d ↪ C :=
    { toFun := fun i => (⟨0,by omega⟩, Fin.castLE hdt i)
      inj' := by intro i j h; apply Fin.ext; exact congrArg (fun x : C => x.2.val) h }
  let pick (U W : Set C) : Fin d ↪ C :=
    if h : d ≤ (diff U W).card then
      Classical.choose (Function.Embedding.exists_of_card_le_finset
        (α := Fin d) (s := diff U W) (by simpa using h))
    else ebase
  have pick_mem (U W : Set C) (h : d ≤ (diff U W).card) (i : Fin d) :
      pick U W i ∈ diff U W := by
    unfold pick
    rw [dite_eq_left h]
    exact Classical.choose_spec (Function.Embedding.exists_of_card_le_finset
      (α := Fin d) (s := diff U W) (by simpa using h)) ⟨i,rfl⟩
  have rank_of_diff (x y : ↥V) (p : Fin s) (h : FirstDiff rank x y p)
      (c : C) (hc : c ∈ diff (Row rank x p) (Row rank y p)) :
      rank x c = p ∧ p < rank y c := by
    have hx := (Finset.mem_filter.mp hc).2.1
    have hy := (Finset.mem_filter.mp hc).2.2
    change rank x c = p at hx
    change rank y c ≠ p at hy
    refine ⟨hx, ?_⟩
    rcases lt_trichotomy (rank y c) p with hlt | heq | hgt
    · have hc' : c ∈ Row rank y (rank y c) := rfl
      rw [← h.1 (rank y c) hlt] at hc'
      change rank x c = rank y c at hc'
      exact (ne_of_lt hlt (hc'.symm.trans hx)).elim
    · exact (hy heq).elim
    · exact hgt
  refine ⟨?_⟩
  refine
    { family := family
      before := before
      asymm := fun U W h => lt_asymm h
      total := ?_
      a := fun U W i => pick W U (Fin.castLE hm i)
      b := fun U W i => pick U W i
      a_inj := ?_
      b_inj := ?_
      a_rank := ?_
      b_rank := ?_ }
  · intro U W h
    exact lt_or_gt_of_ne (fun he => h (ord.injective he))
  · intro U W _ i j h
    exact (Fin.castLEEmb hm).injective ((pick W U).injective h)
  · intro U W _
    exact (pick U W).injective
  · intro x y p h _ i
    exact rank_of_diff y x p (firstDiff_symm h) _
      (pick_mem _ _ (hd y x p (firstDiff_symm h)) (Fin.castLE hm i))
  · intro x y p h _ i
    exact rank_of_diff x y p h _ (pick_mem _ _ (hd x y p h) i)

/-- First differing row exists for distinct vertices with injective rank
    vectors. This is independent of the packing argument. -/
theorem firstDiff_exists_of_injective {V C : Type*} {r : ℕ}
    {rank : V → C → Fin r} (hinj : Function.Injective rank) {x y : V}
    (hxy : x ≠ y) : ∃ p, FirstDiff rank x y p := by
  classical
  have hne : rank x ≠ rank y := fun h => hxy (hinj h)
  have hcoord : ∃ c, rank x c ≠ rank y c := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨c,hc⟩ := hcoord
  let D : Finset (Fin r) := Finset.univ.filter fun p => Row rank x p ≠ Row rank y p
  have hD : D.Nonempty := by
    refine ⟨rank x c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro heq
    have hx : c ∈ Row rank x (rank x c) := rfl
    rw [heq] at hx
    exact hc hx.symm
  let p := D.min' hD
  have hp := D.min'_mem hD
  refine ⟨p, ?_, (Finset.mem_filter.mp hp).2⟩
  intro j hj
  by_contra hneq
  have hjD : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩
  exact (not_le_of_gt hj) (D.min'_le j hjD)

theorem arrayRank_injective (s t : ℕ) : Function.Injective (@arrayRank s t) := by
  intro X Y h
  funext i
  apply Equiv.ext
  intro p
  have hp := congrFun h (X i p, i)
  change (X i).symm (X i p) = (Y i).symm (X i p) at hp
  have h' := congrArg (Y i) hp
  simpa using h'.symm

/-- A finite lower-bound witness (colourings use at most k colours).
    This avoids relying on a particular library definition of Ramsey numbers. -/
def RamseyWitness (k n : ℕ) : Prop :=
  ∃ colour : Fin n → Fin n → Fin k, AvoidsTriangle (Fin n) (Fin k) colour

/-- Apply the Core theorem exists_colouring to the scheme
    on the large array family. Transfer the finite vertex and palette
    types to Fin V.card and Fin (s*t) via cardinality equivalences.
    The arbitrary vertex order can come from any enumeration. -/
theorem finite_construction (s t : ℕ) (hs : 2 ≤ s)
    (ht : guessWidth s ≤ t)
    (hlog : (guessWidth s : ℝ) * Real.log s ≤ t) :
    ∃ n, RamseyWitness (s*t) n ∧
      ((s : ℝ) / (2 * Real.exp 2))^(s*t) ≤ (n : ℝ) := by
  obtain ⟨family⟩ := exists_repairFamily s hs
  obtain ⟨V, hsep, hsize⟩ := exists_large_array_family s t (guessWidth s) hs ht hlog
  have hm : repairWidth s ≤ guessWidth s := by
    unfold guessWidth
    have hL : 1 ≤ blockCount s := by unfold blockCount; omega
    simpa using Nat.mul_le_mul_left (repairWidth s) hL
  obtain ⟨S⟩ := scheme_of_arrays s t (repairWidth s) (guessWidth s) hs hm ht family V hsep
  classical
  -- Transport the entire scheme to Fin V.card, giving a canonical vertex order.
  let e : Fin V.card ≃ ↥V := V.equivFin.symm
  let rank : Fin V.card → Palette s t → Fin s := fun x => arrayRank (e x).val
  let S' : Scheme (Fin V.card) (Palette s t) s (repairWidth s) (guessWidth s) rank :=
    { family := S.family
      before := S.before
      asymm := S.asymm
      total := S.total
      a := S.a
      b := S.b
      a_inj := S.a_inj
      b_inj := S.b_inj
      a_rank := fun x y p h ho i => S.a_rank (e x) (e y) p h ho i
      b_rank := fun x y p h ho i => S.b_rank (e x) (e y) p h ho i }
  have hinj : Function.Injective rank := by
    intro x y h
    apply e.injective
    apply Subtype.ext
    exact arrayRank_injective s t h
  have hsplit : ∀ x y : Fin V.card, x ≠ y → ∃ p, FirstDiff rank x y p :=
    fun _ _ h => firstDiff_exists_of_injective hinj h
  have htpos : 0 < t := by
    have hmpos : 0 < repairWidth s := by unfold repairWidth; omega
    omega
  let : Nonempty (Palette s t) := ⟨(⟨0, by omega⟩, ⟨0, htpos⟩)⟩
  obtain ⟨colour, hc⟩ := exists_colouring S' hsplit
  let f : Palette s t ≃ Fin (s*t) := Fintype.equivFinOfCardEq (by simp [Palette])
  refine ⟨V.card, ⟨fun x y => f (colour x y), ?_⟩, hsize⟩
  constructor
  · intro x y
    exact congrArg f (hc.1 x y)
  · intro x y z hxy hxz hyz hmono
    exact hc.2 x y z hxy hxz hyz ⟨f.injective hmono.1, f.injective hmono.2⟩

set_option maxHeartbeats 2000000 in
/-- T1: integer parameter selection and analytic estimates.
    Choose s as the last integer before the threshold
    256*(s+1)^3*(Nat.log 2 k+1)^2 > k, and t = k/s for s ≥ 2.
    Handle s < 2 using a one-vertex witness. The palette extension
    and lost-colour estimate are explicit, with c = 1/(128*exp 2). -/
theorem improved_ramsey_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k →
      ∃ n : ℕ, RamseyWitness k n ∧
        (c * Real.rpow (k : ℝ) (1/3 : ℝ) /
          Real.rpow (Real.log (k : ℝ)) (2/3 : ℝ))^k ≤ (n : ℝ) := by
  classical
  let c : ℝ := 1/(128*Real.exp 2)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro k hk
  let L := Nat.log 2 k + 1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hlog2lo : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢; linarith only [h]
  have hlog2hi : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢; linarith only [h]
  have hlogklo : (1/2:ℝ) ≤ Real.log k :=
    hlog2lo.trans (Real.log_le_log (by norm_num) hkR)
  have hlogpos : 0 < Real.log (k : ℝ) := by linarith
  have hlogkL : Real.log (k : ℝ) ≤ L := by
    have hpow : k < 2^L := Nat.lt_pow_succ_log_self (by decide) k
    have hpowR : (k:ℝ) ≤ (2:ℝ)^L := by exact_mod_cast hpow.le
    have h := Real.log_le_log (by positivity : 0 < (k:ℝ)) hpowR
    rw [Real.log_pow] at h
    have hLR : 0 ≤ (L:ℝ) := by positivity
    nlinarith [mul_nonneg hLR (sub_nonneg.mpr hlog2hi)]
  have hLlog : (L:ℝ) ≤ 4*Real.log k := by
    have hp := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
    have hpR : (2:ℝ)^Nat.log 2 k ≤ (k:ℝ) := by exact_mod_cast hp
    have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 k) hpR
    rw [Real.log_pow] at h
    have hnon : 0 ≤ (Nat.log 2 k : ℝ) := by positivity
    dsimp [L]
    push_cast
    nlinarith [mul_nonneg hnon (sub_nonneg.mpr hlog2lo)]
  have hex : ∃ a : ℕ, k < 256*a^3*L^2 := by
    refine ⟨k+1,?_⟩
    have h1 : k+1 ≤ (k+1)^3 := by
      calc
        k+1 = (k+1)*1*1 := by ring
        _ ≤ (k+1)*(k+1)*(k+1) := by gcongr <;> omega
        _ = (k+1)^3 := by ring
    have h2 : (k+1)^3 ≤ 256*(k+1)^3*L^2 := by
      calc
        (k+1)^3 = 1*(k+1)^3*1 := by ring
        _ ≤ 256*(k+1)^3*L^2 := by gcongr <;> nlinarith
    omega
  let a := Nat.find hex
  have ha : k < 256*a^3*L^2 := Nat.find_spec hex
  have hap : 0 < a := by
    by_contra! hz
    have : a = 0 := by omega
    simp [this] at ha
  let s := a-1
  have hsa : s+1 = a := by dsimp [s]; omega
  have hmax : 256*s^3*L^2 ≤ k := by
    by_contra! h
    have h' : a ≤ s := Nat.find_min' hex h
    omega
  let A : ℝ := Real.rpow (k : ℝ) (1/3 : ℝ) /
    Real.rpow (Real.log (k : ℝ)) (2/3 : ℝ)
  have hApos : 0 < A := by dsimp [A]; positivity
  have hcub (x : ℝ) (hx : 0 ≤ x) (e : ℝ) :
      (x ^ e) ^ (3 : ℕ) = x ^ (e * 3) := by
    simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast hx e 3).symm
  have hAcube : A^3 = (k:ℝ)/(Real.log k)^2 := by
    change (((k : ℝ) ^ (1/3 : ℝ)) / ((Real.log (k : ℝ)) ^ (2/3 : ℝ))) ^ (3 : ℕ) = _
    rw [div_pow, hcub (k : ℝ) (by positivity) (1/3),
      hcub (Real.log (k : ℝ)) hlogpos.le (2/3)]
    rw [show (1/3 : ℝ) * 3 = 1 by norm_num,
      show (2/3 : ℝ) * 3 = 2 by norm_num, Real.rpow_one, Real.rpow_two]
  have hbound : A ≤ 16*(a:ℝ) := by
    have haR : (k:ℝ) ≤ 256*(a:ℝ)^3*(L:ℝ)^2 := by exact_mod_cast ha.le
    have hLR : 0 ≤ (L:ℝ) := by positivity
    have hsquare := pow_le_pow_left₀ hLR hLlog 2
    have hmul := mul_le_mul_of_nonneg_left hsquare (by positivity : 0 ≤ 256*(a:ℝ)^3)
    have hc' : A^3 ≤ (16*(a:ℝ))^3 := by
      rw [hAcube]
      apply (div_le_iff₀ (by positivity : 0 < (Real.log (k:ℝ))^2)).mpr
      calc
        (k:ℝ) ≤ 256*(a:ℝ)^3*(L:ℝ)^2 := haR
        _ ≤ 256*(a:ℝ)^3*(4*Real.log k)^2 := hmul
        _ = (16*(a:ℝ))^3 * (Real.log k)^2 := by ring
    by_contra! hgt
    have hbad := pow_lt_pow_left₀ hgt (by positivity : 0 ≤ 16*(a:ℝ)) (by decide : 3 ≠ 0)
    exact (not_lt_of_ge hc') hbad
  have he : 1 ≤ Real.exp 2 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by norm_num)
  have hbase : c * Real.rpow (k : ℝ) (1/3 : ℝ) /
      Real.rpow (Real.log (k : ℝ)) (2/3 : ℝ) = c*A := by dsimp [A]; rw [mul_div_assoc]
  by_cases hs : 2 ≤ s
  · have hspos : 0 < s := by omega
    have hs2 : s^2 ≤ k := by
      calc
        s^2 ≤ s^3 := by
          rw [pow_succ]
          exact Nat.le_mul_of_pos_right _ hspos
        _ ≤ 256*s^3*L^2 := by
          calc
            s^3 = 1*s^3*1 := by ring
            _ ≤ 256*s^3*L^2 := by gcongr <;> nlinarith
        _ ≤ k := hmax
    have hsk : s ≤ k := by
      have hss : s ≤ s^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hspos
      omega
    let t := k/s
    have ht : 256*s^2*L^2 ≤ t := by
      apply (Nat.le_div_iff_mul_le hspos).mpr
      calc
        256*s^2*L^2*s = 256*s^3*L^2 := by ring
        _ ≤ k := hmax
    have hlog : Nat.log 2 s + 1 ≤ L := by
      dsimp [L]
      exact Nat.add_le_add_right (Nat.log_mono_right hsk) 1
    have hguess : guessWidth s ≤ 128*s^2*L := by
      have hh : s ≤ s^2*L := by
        calc
          s ≤ s^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hspos
          _ ≤ s^2*L := Nat.le_mul_of_pos_right _ (by omega)
      calc
        guessWidth s = 64*s^2*(Nat.log 2 s+1)+8*s := by
          unfold guessWidth blockCount repairWidth
          ring
        _ ≤ 64*s^2*L+8*s := by gcongr
        _ ≤ 64*s^2*L+8*(s^2*L) := Nat.add_le_add_left (Nat.mul_le_mul_left 8 hh) _
        _ = 72*s^2*L := by ring
        _ ≤ 128*s^2*L := by gcongr; norm_num
    have ht' : guessWidth s ≤ t := by
      calc
        guessWidth s ≤ 128*s^2*L := hguess
        _ ≤ 256*s^2*L^2 := by
          rw [pow_two L]
          calc
            128*s^2*L ≤ (256*s^2*L)*L := by
              have h : 128*s^2*L ≤ 256*s^2*L := by gcongr; norm_num
              exact h.trans (Nat.le_mul_of_pos_right _ (by omega))
            _ = _ := by ring
        _ ≤ t := ht
    have hlogs : Real.log (s:ℝ) ≤ (L:ℝ) :=
      (Real.log_le_log (by positivity) (by exact_mod_cast hsk)).trans hlogkL
    have hguessR : (guessWidth s:ℝ) ≤ 128*(s:ℝ)^2*(L:ℝ) := by exact_mod_cast hguess
    have hlogt : (guessWidth s:ℝ)*Real.log s ≤ t := by
      have htR : (256:ℝ)*(s:ℝ)^2*(L:ℝ)^2 ≤ (t:ℝ) := by exact_mod_cast ht
      calc
        _ ≤ (guessWidth s:ℝ)*(L:ℝ) := mul_le_mul_of_nonneg_left hlogs (by positivity)
        _ ≤ (128*(s:ℝ)^2*(L:ℝ))*(L:ℝ) := mul_le_mul_of_nonneg_right hguessR (by positivity)
        _ ≤ 256*(s:ℝ)^2*(L:ℝ)^2 := by nlinarith [sq_nonneg ((s:ℝ)*(L:ℝ))]
        _ ≤ _ := htR
    obtain ⟨n,⟨f,hf⟩,hn⟩ := finite_construction s t hs ht' hlogt
    have hst : s*t ≤ k := by
      dsimp [t]
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    have hmod : k-s*t < s := by
      have h := Nat.mod_add_div k s
      have hm := Nat.mod_lt k hspos
      change k % s + s*t = k at h
      omega
    let B : ℝ := (s:ℝ)/(2*Real.exp 2)
    have hBpos : 0 < B := by dsimp [B]; positivity
    have hBs : B ≤ (s:ℝ) := by
      dsimp [B]
      apply (div_le_iff₀ (by positivity : 0 < 2*Real.exp 2)).mpr
      calc
        (s : ℝ) = (s : ℝ) * 1 := by ring
        _ ≤ (s : ℝ) * (2 * Real.exp 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [he]) (by positivity)
    have hca : c*A ≤ B/2 := by
      have haR : (a:ℝ) ≤ 2*(s:ℝ) := by
        exact_mod_cast (show a ≤ 2*s by omega)
      have hh := hbound.trans (mul_le_mul_of_nonneg_left haR (by norm_num : (0:ℝ) ≤ 16))
      have hh' := mul_le_mul_of_nonneg_left hh hc.le
      calc
        c*A ≤ c*(16*(2*(s:ℝ))) := hh'
        _ = B/2 := by dsimp [c,B]; field_simp [Real.exp_ne_zero]; ring
    have htwo (u : ℕ) : u ≤ 2^u := by
      exact (show u < (2:ℕ)^u from by
        exact Nat.lt_two_pow_self).le
    have hrest : B^(k-s*t) ≤ (2:ℝ)^k := by
      have hsR : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
      calc
        B^(k-s*t) ≤ (s:ℝ)^(k-s*t) := pow_le_pow_left₀ hBpos.le hBs _
        _ ≤ (s:ℝ)^s := pow_le_pow_right₀ hsR (by omega)
        _ ≤ ((2:ℝ)^s)^s := pow_le_pow_left₀ (by positivity) (by exact_mod_cast htwo s) _
        _ = (2:ℝ)^(s^2) := by rw [← pow_mul,pow_two]
        _ ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hs2
    have hfin : (c*A)^k ≤ B^(s*t) := by
      calc
        (c*A)^k ≤ (B/2)^k := pow_le_pow_left₀ (by positivity) hca _
        _ = B^k/(2:ℝ)^k := by rw [div_pow]
        _ ≤ B^(s*t) := by
          apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr
          have hk' : k = s*t+(k-s*t) := by omega
          calc
            B^k = B^(s*t)*B^(k-s*t) := by
              calc
                B^k = B^(s*t+(k-s*t)) := congrArg (fun u : ℕ => B^u) hk'
                _ = _ := pow_add _ _ _
            _ ≤ B^(s*t)*(2:ℝ)^k := mul_le_mul_of_nonneg_left hrest (by positivity)
    let e : Fin (s*t) ↪ Fin k := Fin.castLEEmb hst
    refine ⟨n,⟨fun x y => e (f x y),?_⟩,?_⟩
    · constructor
      · intro x y; exact congrArg e (hf.1 x y)
      · intro x y z hxy hxz hyz hmono
        exact hf.2 x y z hxy hxz hyz ⟨e.injective hmono.1,e.injective hmono.2⟩
    · rw [hbase]
      exact hfin.trans hn
  · have ha2 : (a:ℝ) ≤ 2 := by exact_mod_cast (show a ≤ 2 by omega)
    have hsmall : c*A ≤ 1 := by
      have hh := hbound.trans (mul_le_mul_of_nonneg_left ha2 (by norm_num : (0:ℝ) ≤ 16))
      have hh' := mul_le_mul_of_nonneg_left hh hc.le
      have h' : c*(16*2) ≤ 1 := by
        dsimp [c]
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ (by positivity : 0 < 128*Real.exp 2)).mpr
        nlinarith
      exact hh'.trans h'
    refine ⟨1,⟨fun _ _ => ⟨0,by omega⟩,?_⟩,?_⟩
    · constructor
      · intro x y; rfl
      · intro x y z hxy _ _ _
        exact hxy (Subsingleton.elim x y)
    · rw [hbase]
      simpa using pow_le_pow_left₀ (by positivity : 0 ≤ c*A) hsmall k

end
end AdaptiveRamsey

#print axioms AdaptiveRamsey.matching_strategies
#print axioms AdaptiveRamsey.amplification
#print axioms AdaptiveRamsey.improved_ramsey_bound

#print axioms AdaptiveRamsey.dense_matching
#print axioms AdaptiveRamsey.round_invariant
#print axioms AdaptiveRamsey.run_invariants
#print axioms AdaptiveRamsey.exists_repairFamily
#print axioms AdaptiveRamsey.ball_card_le
#print axioms AdaptiveRamsey.row_labels
#print axioms AdaptiveRamsey.factorial_real_lower
#print axioms AdaptiveRamsey.exists_large_array_family
#print axioms AdaptiveRamsey.scheme_of_arrays
#print axioms AdaptiveRamsey.finite_construction
