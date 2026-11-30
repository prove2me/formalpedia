-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.add_ball_subset_of_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:02:46.431055+00:00
-- url     : https://prove2.me/submissions/bf1910ba-5d7c-4687-bfee-d3b3bbf606dd

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution {K : Body} {ρ : ℝ}
    (hball : Metric.ball (0 : Point2) ρ ⊆ (K : Set Point2))
    {r : ℝ} (hr : 1 < r) {x : Point2} (hx : x ∈ r⁻¹ • (K : Set Point2))
    {y : Point2} (hy : ‖y - x‖ < (1 - r⁻¹) * ρ) : y ∈ (K : Set Point2) := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hr0 : (0 : ℝ) < r := lt_trans zero_lt_one hr
  have hrinv0 : (0 : ℝ) < r⁻¹ := by positivity
  have hrinv1 : r⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right; exact hr
  set c : ℝ := 1 - r⁻¹ with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  set w : Point2 := c⁻¹ • (y - r⁻¹ • z) with hw
  have hwball : w ∈ Metric.ball (0 : Point2) ρ := by
    rw [Metric.mem_ball, dist_zero_right, hw, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ c⁻¹)]
    rw [inv_mul_eq_div, div_lt_iff₀ hcpos]
    calc ‖y - r⁻¹ • z‖ < c * ρ := hy
      _ = ρ * c := by ring
  have hyeq : y = r⁻¹ • z + c • w := by
    rw [hw, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
    abel
  rw [hyeq]
  exact K.convex hz (hball hwball) hrinv0.le hcpos.le (by rw [hc]; ring)
end HumanVerification.CauchyCrofton
