import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Discriminant term in the averaged Colmez formula

In a tower of number fields the absolute discriminant of the base divides that of the
extension. The absolute discriminant ratio is at least one, so its logarithm is nonnegative.
-/

open NumberField

namespace ERHLiteratureInputs

variable (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]

/-- `|disc k|` divides `|disc F|` (as natural numbers). -/
theorem natAbs_discr_dvd : (discr k).natAbs ∣ (discr F).natAbs :=
  Int.natAbs_dvd_natAbs.mpr (NumberField.discr_dvd_discr k F)

/-- The ratio in `AveragedColmez` is at least 1. -/
theorem one_le_discr_ratio :
    (1 : ℝ) ≤ ((discr F).natAbs : ℝ) / ((discr k).natAbs : ℝ) := by
  have hk : 0 < (discr k).natAbs := Int.natAbs_pos.mpr (discr_ne_zero k)
  have hF : 0 < (discr F).natAbs := Int.natAbs_pos.mpr (discr_ne_zero F)
  have hle : (discr k).natAbs ≤ (discr F).natAbs := Nat.le_of_dvd hF (natAbs_discr_dvd k F)
  rw [le_div_iff₀ (by exact_mod_cast hk)]
  simpa using (by exact_mod_cast hle : ((discr k).natAbs : ℝ) ≤ ((discr F).natAbs : ℝ))

/-- The logarithmic discriminant term of the averaged Colmez formula is non-negative. -/
theorem discr_log_term_nonneg :
    0 ≤ (1 / 4 : ℝ) * Real.log (((discr F).natAbs : ℝ) / ((discr k).natAbs : ℝ)) :=
  mul_nonneg (by norm_num) (Real.log_nonneg (one_le_discr_ratio k F))

end ERHLiteratureInputs
