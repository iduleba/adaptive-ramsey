module

public import AdaptiveRamsey.Construction

/- Identical headline statement to Challenge.lean; no import of Challenge. -/
public theorem adaptiveRamseyHeadline :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ,
      (∀ f : Fin n → Fin n → Fin k,
        (∀ x y, f x y = f y x) →
        ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
          f x y = f x z ∧ f x y = f y z) →
      (c * Real.rpow (k : ℝ) (1 / 3 : ℝ) /
        Real.rpow (Real.log (k : ℝ)) (2 / 3 : ℝ)) ^ k ≤ (n : ℝ) := by
  obtain ⟨c, hc, h⟩ := AdaptiveRamsey.improved_ramsey_bound
  refine ⟨c, hc, ?_⟩
  intro k hk n hforce
  obtain ⟨N, ⟨f, hf⟩, hN⟩ := h k hk
  by_contra! hlt
  have hnR : (n : ℝ) ≤ (N : ℝ) := le_of_lt (lt_of_lt_of_le hlt hN)
  have hn : n ≤ N := by exact_mod_cast hnR
  let e : Fin n → Fin N := Fin.castLE hn
  have he : Function.Injective e := by
    intro x y hxy
    apply Fin.ext
    have hval : (e x).val = (e y).val :=
      congrArg (fun a : Fin N => a.val) hxy
    exact hval
  obtain ⟨x, y, z, hxy, hxz, hyz, h1, h2⟩ :=
    hforce (fun x y => f (e x) (e y)) (fun x y => hf.1 (e x) (e y))
  exact hf.2 (e x) (e y) (e z)
    (fun h => hxy (he h)) (fun h => hxz (he h)) (fun h => hyz (he h)) ⟨h1,h2⟩

#print axioms adaptiveRamseyHeadline
