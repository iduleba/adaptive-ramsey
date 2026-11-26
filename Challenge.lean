module

public import Mathlib

/- Standalone challenge. This file is not imported by the solution.
   Review this statement independently of the proof files.
   The sole placeholder here is intentional, as required by comparator. -/

public theorem adaptiveRamseyHeadline :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ,
      (∀ f : Fin n → Fin n → Fin k,
        (∀ x y, f x y = f y x) →
        ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
          f x y = f x z ∧ f x y = f y z) →
      (c * Real.rpow (k : ℝ) (1 / 3 : ℝ) /
        Real.rpow (Real.log (k : ℝ)) (2 / 3 : ℝ)) ^ k ≤ (n : ℝ) := by
  sorry
