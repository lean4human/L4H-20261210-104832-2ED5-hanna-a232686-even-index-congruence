import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.Nat.Factorial.Basic

/-- The normalized formal series equation in OEIS A232686. -/
def hannaA232686IsSeries (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 1 ∧
    PowerSeries.derivative (R := ℚ) A =
      (A.subst (PowerSeries.X * PowerSeries.derivative (R := ℚ) A)) ^ 2

/-- Hanna's congruence for every even index, including zero. -/
def wishpool_target_prop : Prop :=
  ∀ A : PowerSeries ℚ, hannaA232686IsSeries A →
    ∀ n : ℕ, ∃ a : ℤ,
      ((2 * n).factorial : ℚ) * PowerSeries.coeff (2 * n) A = (a : ℚ) ∧
        (2 : ℤ) ^ (n + 1) ∣ (a - (2 : ℤ) ^ n)
