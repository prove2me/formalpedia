-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.integral_abs_inner_circleVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:17:09.93961+00:00
-- url     : https://prove2.me/submissions/cf530641-df59-4ebd-91b3-61536d7259f4

import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
import Definitions.hex_7f.hex_12.Def_HumanVerification_CauchyCrofton_CyclicSum
import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Theorems.hex_24.hex_c1.Thm_HumanVerification_CauchyCrofton_integral_abs_cos_full_period
import Theorems.hex_6a.hex_77.Thm_HumanVerification_CauchyCrofton_exists_angle
import Theorems.hex_34.hex_4c.Thm_HumanVerification_CauchyCrofton_inner_circleVec_circleVec


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (e : Point2) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), |(inner ℝ e (circleVec θ) : ℝ)|) = 4 * ‖e‖ := by
  obtain ⟨φ, -, hφ⟩ := exists_angle e 0
  have hpoint : ∀ θ : ℝ, (inner ℝ e (circleVec θ) : ℝ) = ‖e‖ * Real.cos (θ - φ) := by
    intro θ
    conv_lhs => rw [hφ]
    rw [real_inner_smul_left, inner_circleVec_circleVec]
  have hcongr : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      |(inner ℝ e (circleVec θ) : ℝ)| = ‖e‖ * |Real.cos (θ - φ)| := by
    intro θ _
    rw [hpoint θ, abs_mul, abs_of_nonneg (norm_nonneg e)]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    integral_abs_cos_full_period]
  ring
end HumanVerification.CauchyCrofton
