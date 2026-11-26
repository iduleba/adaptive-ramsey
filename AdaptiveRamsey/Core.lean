module

public import Mathlib

/-! Core of the adaptive Ramsey construction.

The previous revision passed the ordinary Lean kernel and axiom audit.
This revision applies the Lean 4.35.0 module and linter cleanup.
Ranks are zero-based (`Fin r`), unlike the one-based ranks in the note.
-/

@[expose] public section

namespace AdaptiveRamsey

abbrev Word (r d : ℕ) := Fin d → Fin r

/-- The two inputs give identical revelations strictly before round p. -/
def HistoryEq {r d : ℕ} (u v : Word r d) (p : Fin r) : Prop :=
  ∀ j : Fin r, j < p → ∀ i : Fin d, (u i = j ↔ v i = j)

structure Strategy (r d : ℕ) where
  guess : Word r d → Fin r → Fin d → Prop
  causal : ∀ {u v : Word r d} {p : Fin r}, HistoryEq u v p →
    ∀ i : Fin d, (guess u p i ↔ guess v p i)
  once : ∀ {w : Word r d} {p q : Fin r} {i : Fin d},
    guess w p i → guess w q i → p = q
  unrevealed : ∀ {w : Word r d} {p : Fin r} {i : Fin d},
    guess w p i → p ≤ w i

def Correct {r d : ℕ} (σ : Strategy r d) (w : Word r d) (i : Fin d) : Prop :=
  σ.guess w (w i) i

def Fails {r d : ℕ} (σ : Strategy r d) (w : Word r d) : Prop :=
  ∀ i, ¬ Correct σ w i

/-- Causality lemma of the note: a correct guess cannot occur twice across
    inputs with the same history before the earlier rank. -/
theorem causality {r d : ℕ} (σ : Strategy r d) {u v : Word r d} {i : Fin d}
    (hlt : u i < v i) (hist : HistoryEq u v (u i))
    (hu : Correct σ u i) (hv : Correct σ v i) : False := by
  have h₁ : σ.guess v (u i) i := (σ.causal hist i).mp hu
  have h₂ : u i = v i := σ.once h₁ hv
  exact (ne_of_lt hlt) h₂

/-- A family of strategies and an injective assignment of exceptional
    indices to repair coordinates, separately for every input. -/
structure RepairFamily (r m d : ℕ) where
  strategy : Word r m → Strategy r d
  repair : Word r d → Word r m → Fin m
  repair_inj : ∀ (w : Word r d) (u v : Word r m),
    Fails (strategy u) w → Fails (strategy v) w →
    repair w u = repair w v → u = v

/-- An array is abstracted by its rank of each colour. The row sets are
    exactly the colours of a given rank; no extra coherence is assumed. -/
def Row {V C : Type*} {r : ℕ} (rank : V → C → Fin r)
    (x : V) (p : Fin r) : Set C := {c | rank x c = p}

def SameBefore {V C : Type*} {r : ℕ} (rank : V → C → Fin r)
    (x y : V) (p : Fin r) : Prop :=
  ∀ j : Fin r, j < p → Row rank x j = Row rank y j

def FirstDiff {V C : Type*} {r : ℕ} (rank : V → C → Fin r)
    (x y : V) (p : Fin r) : Prop :=
  SameBefore rank x y p ∧ Row rank x p ≠ Row rank y p

theorem firstDiff_symm {V C : Type*} {r : ℕ} {rank : V → C → Fin r}
    {x y : V} {p : Fin r} (h : FirstDiff rank x y p) : FirstDiff rank y x p := by
  exact ⟨fun j hj => (h.1 j hj).symm, Ne.symm h.2⟩

/-- If two arrays agree before p, the rank words on any common candidate
    list have the same revelation history before p. -/
theorem history_of_prefix {V C : Type*} {r d : ℕ} {rank : V → C → Fin r}
    {x y : V} {p : Fin r} (h : SameBefore rank x y p) (b : Fin d → C) :
    HistoryEq (fun i => rank x (b i)) (fun i => rank y (b i)) p := by
  intro j hj i
  change (b i ∈ Row rank x j ↔ b i ∈ Row rank y j)
  rw [h j hj]

/-- Candidate lists are functions of the ordered pair of first differing
    rows, not of the unrevealed suffixes. The ordering is arbitrary but
    must be strict and total on distinct rows. -/
structure Scheme (V C : Type*) (r m d : ℕ) (rank : V → C → Fin r) where
  family : RepairFamily r m d
  before : Set C → Set C → Prop
  asymm : ∀ U W, before U W → ¬ before W U
  total : ∀ U W, U ≠ W → before U W ∨ before W U
  a : Set C → Set C → Fin m → C
  b : Set C → Set C → Fin d → C
  a_inj : ∀ U W, before U W → Function.Injective (a U W)
  b_inj : ∀ U W, before U W → Function.Injective (b U W)
  a_rank : ∀ x y p, FirstDiff rank x y p → before (Row rank x p) (Row rank y p) →
    ∀ i, rank y (a (Row rank x p) (Row rank y p) i) = p ∧
      p < rank x (a (Row rank x p) (Row rank y p) i)
  b_rank : ∀ x y p, FirstDiff rank x y p → before (Row rank x p) (Row rank y p) →
    ∀ i, rank x (b (Row rank x p) (Row rank y p) i) = p ∧
      p < rank y (b (Row rank x p) (Row rank y p) i)

variable {V C : Type*} {r m d : ℕ} {rank : V → C → Fin r}

/-- The two branches of the colouring rule, with x the lower-rank endpoint
    for the particular colour c, and p = rank x c. -/
def LowChoice (S : Scheme V C r m d rank) (x y : V) (c : C) (p : Fin r) : Prop :=
  let U := Row rank x p
  let W := Row rank y p
  (S.before U W ∧ ∃ i : Fin d,
      c = S.b U W i ∧
      Correct (S.family.strategy (fun j => rank x (S.a U W j)))
        (fun j => rank y (S.b U W j)) i) ∨
  (S.before W U ∧ ∃ i : Fin m,
      c = S.a W U i ∧
      Fails (S.family.strategy (fun j => rank y (S.a W U j)))
        (fun j => rank x (S.b W U j)) ∧
      S.family.repair (fun j => rank x (S.b W U j))
        (fun j => rank y (S.a W U j)) = i)

structure DirectedEdge (S : Scheme V C r m d rank) (x y : V) (c : C) : Prop where
  increasing : rank x c < rank y c
  split : FirstDiff rank x y (rank x c)
  choice : LowChoice S x y c (rank x c)

def Permitted (S : Scheme V C r m d rank) (x y : V) (c : C) : Prop :=
  DirectedEdge S x y c ∨ DirectedEdge S y x c

theorem permitted_symm {S : Scheme V C r m d rank} {x y : V} {c : C}
    (h : Permitted S x y c) : Permitted S y x c := h.elim Or.inr Or.inl

theorem permitted_rank_ne {S : Scheme V C r m d rank} {x y : V} {c : C}
    (h : Permitted S x y c) : rank x c ≠ rank y c := by
  rcases h with h | h
  · exact ne_of_lt h.increasing
  · exact ne_of_gt h.increasing

theorem directed_of_lt {S : Scheme V C r m d rank} {x y : V} {c : C}
    (h : Permitted S x y c) (hlt : rank x c < rank y c) : DirectedEdge S x y c := by
  rcases h with h | h
  · exact h
  · exact (lt_asymm hlt h.increasing).elim

/-- Every pair with a first differing row has a permitted colour. -/
theorem permitted_exists (S : Scheme V C r m d rank) {x y : V} {p : Fin r}
    (hsplit : FirstDiff rank x y p) : ∃ c, Permitted S x y c := by
  classical
  -- First prove the claim for an oriented pair, then use totality.
  have oriented : ∀ (u v : V), FirstDiff rank u v p →
      S.before (Row rank u p) (Row rank v p) → ∃ c, Permitted S u v c := by
    intro u v hsplit' hord
    let U := Row rank u p
    let W := Row rank v p
    let z : Word r m := fun i => rank u (S.a U W i)
    let w : Word r d := fun i => rank v (S.b U W i)
    by_cases hgood : ∃ i, Correct (S.family.strategy z) w i
    · obtain ⟨i, hi⟩ := hgood
      let c := S.b U W i
      have hr : rank u c = p ∧ p < rank v c := S.b_rank u v p hsplit' hord i
      refine ⟨c, Or.inl ⟨?_, ?_, ?_⟩⟩
      · rw [hr.1]
        exact hr.2
      · rw [hr.1]
        exact hsplit'
      · rw [hr.1]
        exact Or.inl ⟨hord, i, rfl, hi⟩
    · have hf : Fails (S.family.strategy z) w := fun i hi => hgood ⟨i, hi⟩
      let i := S.family.repair w z
      let c := S.a U W i
      have hr : rank v c = p ∧ p < rank u c := S.a_rank u v p hsplit' hord i
      refine ⟨c, Or.inr ⟨?_, ?_, ?_⟩⟩
      · rw [hr.1]
        exact hr.2
      · rw [hr.1]
        exact firstDiff_symm hsplit'
      · rw [hr.1]
        exact Or.inr ⟨hord, i, rfl, hf, rfl⟩
  rcases S.total (Row rank x p) (Row rank y p) hsplit.2 with h | h
  · exact oriented x y hsplit h
  · obtain ⟨c, hc⟩ := oriented y x (firstDiff_symm hsplit) h
    exact ⟨c, permitted_symm hc⟩

/-- Main structural lemma: no triangle with increasing ranks can have a
    common permitted colour. Includes both orientations of the two edges
    from the lowest-rank vertex. -/
theorem no_ordered_triangle (S : Scheme V C r m d rank) {x y z : V} {c : C}
    (hxy : Permitted S x y c) (hxz : Permitted S x z c) (hyz : Permitted S y z c)
    (h₁ : rank x c < rank y c) (h₂ : rank y c < rank z c) : False := by
  have exy := directed_of_lt hxy h₁
  have exz := directed_of_lt hxz (lt_trans h₁ h₂)
  have eyz := directed_of_lt hyz h₂
  let p := rank x c
  let U := Row rank x p
  let W := Row rank y p
  have hrow : Row rank z p = W := (eyz.split.1 p h₁).symm
  have cy : LowChoice S x y c p := exy.choice
  have cz : LowChoice S x z c p := exz.choice
  change (S.before U W ∧ ∃ i : Fin d, c = S.b U W i ∧
    Correct (S.family.strategy (fun j => rank x (S.a U W j)))
      (fun j => rank y (S.b U W j)) i) ∨
    (S.before W U ∧ ∃ i : Fin m, c = S.a W U i ∧
      Fails (S.family.strategy (fun j => rank y (S.a W U j)))
        (fun j => rank x (S.b W U j)) ∧
      S.family.repair (fun j => rank x (S.b W U j))
        (fun j => rank y (S.a W U j)) = i) at cy
  -- Replace the first differing row of z by the identical row of y.
  change (S.before U (Row rank z p) ∧ ∃ i : Fin d,
    c = S.b U (Row rank z p) i ∧
    Correct (S.family.strategy (fun j => rank x (S.a U (Row rank z p) j)))
      (fun j => rank z (S.b U (Row rank z p) j)) i) ∨
    (S.before (Row rank z p) U ∧ ∃ i : Fin m, c = S.a (Row rank z p) U i ∧
      Fails (S.family.strategy (fun j => rank z (S.a (Row rank z p) U j)))
        (fun j => rank x (S.b (Row rank z p) U j)) ∧
      S.family.repair (fun j => rank x (S.b (Row rank z p) U j))
        (fun j => rank z (S.a (Row rank z p) U j)) = i) at cz
  rw [hrow] at cz
  rcases cy with ⟨hord, i, hi, hgi⟩ | ⟨hord, i, hi, hfi, hri⟩
  · rcases cz with ⟨_, j, hj, hgj⟩ | ⟨hopp, _⟩
    · have hij : i = j := S.b_inj U W hord (hi.symm.trans hj)
      subst j
      let wy : Word r d := fun j => rank y (S.b U W j)
      let wz : Word r d := fun j => rank z (S.b U W j)
      have heq : wy i = rank y c := congrArg (rank y) hi.symm
      have hlt : wy i < wz i := by
        change rank y (S.b U W i) < rank z (S.b U W i)
        rw [← hi]
        exact h₂
      have hh : HistoryEq wy wz (wy i) := by
        rw [heq]
        exact history_of_prefix eyz.split.1 (S.b U W)
      exact causality _ hlt hh hgi hgj
    · exact S.asymm U W hord hopp
  · rcases cz with ⟨hopp, _⟩ | ⟨_, j, hj, hfj, hrj⟩
    · exact S.asymm W U hord hopp
    · have hij : i = j := S.a_inj W U hord (hi.symm.trans hj)
      have heq := S.family.repair_inj (fun j => rank x (S.b W U j))
        (fun j => rank y (S.a W U j)) (fun j => rank z (S.a W U j))
        hfi hfj (hri.trans (hij.trans hrj.symm))
      have hc := congrFun heq i
      change rank y (S.a W U i) = rank z (S.a W U i) at hc
      rw [← hi] at hc
      exact (ne_of_lt h₂) hc

/-- All six orderings of the three unequal ranks. -/
theorem no_triangle (S : Scheme V C r m d rank) {x y z : V} {c : C}
    (hxy : Permitted S x y c) (hxz : Permitted S x z c) (hyz : Permitted S y z c) : False := by
  have hyx := permitted_symm hxy
  have hzx := permitted_symm hxz
  have hzy := permitted_symm hyz
  have nxy := permitted_rank_ne hxy
  have nxz := permitted_rank_ne hxz
  have nyz := permitted_rank_ne hyz
  rcases lt_or_gt_of_ne nxy with hxy' | hyx'
  · rcases lt_or_gt_of_ne nyz with hyz' | hzy'
    · exact no_ordered_triangle S hxy hxz hyz hxy' hyz'
    · rcases lt_or_gt_of_ne nxz with hxz' | hzx'
      · exact no_ordered_triangle S hxz hxy hzy hxz' hzy'
      · exact no_ordered_triangle S hzx hzy hxy hzx' hxy'
  · rcases lt_or_gt_of_ne nxz with hxz' | hzx'
    · exact no_ordered_triangle S hyx hyz hxz hyx' hxz'
    · rcases lt_or_gt_of_ne nyz with hyz' | hzy'
      · exact no_ordered_triangle S hyz hyx hzx hyz' hzx'
      · exact no_ordered_triangle S hzy hzx hyx hzy' hyx'

/-- Ordinary symmetric complete-graph edge colouring, with arbitrary
    diagonal values (irrelevant for triangles). -/
def AvoidsTriangle (V C : Type*) (colour : V → V → C) : Prop :=
  (∀ x y, colour x y = colour y x) ∧
  ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
    ¬ (colour x y = colour x z ∧ colour x y = colour y z)

/-- Turn the symmetric permitted-colour relation into a single colour
    per edge using a fixed order of the finite vertex set. -/
theorem exists_colouring (S : Scheme V C r m d rank) [LinearOrder V] [Nonempty C]
    (hsplit : ∀ x y : V, x ≠ y → ∃ p, FirstDiff rank x y p) :
    ∃ colour : V → V → C, AvoidsTriangle V C colour := by
  classical
  have hp : ∀ x y : V, x ≠ y → ∃ c, Permitted S x y c := by
    intro x y hne
    obtain ⟨p, h⟩ := hsplit x y hne
    exact permitted_exists S h
  let pick : V → V → C := fun x y =>
    if h : x ≠ y then Classical.choose (hp x y h) else Classical.choice ‹Nonempty C›
  have hpick : ∀ x y, x ≠ y → Permitted S x y (pick x y) := by
    intro x y h
    simp only [pick, dite_eq_left h]
    exact Classical.choose_spec (hp x y h)
  let colour : V → V → C := fun x y => if x ≤ y then pick x y else pick y x
  have hsym : ∀ x y, colour x y = colour y x := by
    intro x y
    rcases lt_trichotomy x y with h | h | h
    · simp [colour, le_of_lt h, not_le_of_gt h]
    · subst y
      rfl
    · simp [colour, le_of_lt h, not_le_of_gt h]
  have hc : ∀ x y, x ≠ y → Permitted S x y (colour x y) := by
    intro x y hne
    by_cases h : x ≤ y
    · simpa only [colour, ite_eq_left h] using hpick x y hne
    · simpa only [colour, ite_eq_right h] using permitted_symm (hpick y x hne.symm)
  refine ⟨colour, hsym, ?_⟩
  intro x y z hxy hxz hyz hmono
  have e₁ := hc x y hxy
  have e₂ := hc x z hxz
  have e₃ := hc y z hyz
  rw [← hmono.1] at e₂
  rw [← hmono.2] at e₃
  exact no_triangle S e₁ e₂ e₃

end AdaptiveRamsey

#print axioms AdaptiveRamsey.causality
#print axioms AdaptiveRamsey.no_triangle
#print axioms AdaptiveRamsey.exists_colouring
