-- Prove2me | solution 1 for Auto.thetaTOffcenter_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:58:33.518585+00:00
-- url     : https://prove2.me/submissions/aff1f711-e158-49bc-8f46-d94189b10d55

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Theorems.hex_34.hex_be.Thm_Auto_thetaTOffcenter_bracket_pos

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators FourierTransform Real RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (R c v : ℝ) (hR : 0 < R) (hc : 0 < c)
    (h : 1 + |v| ≤ c * R) :
    Real.rpow R (-(3 / 2 : ℝ)) ≤
      Real.rpow c (3 / 2 : ℝ) * Real.rpow (bracketBump v) (3 / 2 : ℝ) := by
  have hbase : R⁻¹ ≤ c * bracketBump v := by
    change R⁻¹ ≤ c / (1 + |v|)
    rw [le_div_iff₀ (by positivity)]
    calc
      R⁻¹ * (1 + |v|) ≤ R⁻¹ * (c * R) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hR.le)
      _ = c := by field_simp [hR.ne']
  calc
    Real.rpow R (-(3 / 2 : ℝ)) = Real.rpow R⁻¹ (3 / 2 : ℝ) :=
      Real.rpow_neg_eq_inv_rpow R _
    _ ≤ Real.rpow (c * bracketBump v) (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (inv_nonneg.mpr hR.le) hbase (by norm_num)
    _ = Real.rpow c (3 / 2 : ℝ) * Real.rpow (bracketBump v) (3 / 2 : ℝ) :=
      Real.mul_rpow hc.le (thetaTOffcenter_bracket_pos v).le
end Auto
