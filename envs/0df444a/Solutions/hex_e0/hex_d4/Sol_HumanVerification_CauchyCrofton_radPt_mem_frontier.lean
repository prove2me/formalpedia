-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.radPt_mem_frontier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:18:15.459132+00:00
-- url     : https://prove2.me/submissions/aa1749c0-e665-4d77-8e24-b9ff2aa8d5b0

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_19.hex_74.Thm_HumanVerification_CauchyCrofton_rad_nonneg
import Theorems.hex_a0.hex_89.Thm_HumanVerification_CauchyCrofton_radPt_mem
import Theorems.hex_78.hex_56.Thm_HumanVerification_CauchyCrofton_le_rad
import Theorems.hex_f0.hex_65.Thm_NRR_Geometry_ConvexBody_interior_subset
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
attribute [local simp] NRR.Geometry.norm_circleVec



set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2)) (θ : ℝ) :
    radPt K θ ∈ frontier (K : Set Point2) := by
  rw [K.isCompact.isClosed.frontier_eq]
  refine ⟨radPt_mem (interior_subset h0) θ, ?_⟩
  intro hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
  have hmem : (rad K θ + ε / 2) • circleVec θ ∈ (K : Set Point2) := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, radPt, ← sub_smul, norm_smul, norm_circleVec, mul_one,
      Real.norm_eq_abs]
    have : rad K θ + ε / 2 - rad K θ = ε / 2 := by ring
    rw [this, abs_of_nonneg (by positivity : (0:ℝ) ≤ ε / 2)]
    linarith
  have hnn : (0:ℝ) ≤ rad K θ + ε / 2 := by
    have := rad_nonneg (interior_subset h0) θ
    linarith
  have := le_rad hnn hmem
  linarith
end HumanVerification.CauchyCrofton
