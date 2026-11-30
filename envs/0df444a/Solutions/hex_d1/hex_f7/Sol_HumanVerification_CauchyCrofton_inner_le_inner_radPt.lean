-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.inner_le_inner_radPt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:48:45.274255+00:00
-- url     : https://prove2.me/submissions/636aef19-8dcc-4462-8eec-503dba49f36f

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_78.hex_56.Thm_HumanVerification_CauchyCrofton_le_rad

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution {β μ : ℝ} (hμ : 0 < μ)
    (hx : μ • circleVec β ∈ (K : Set Point2)) {n : Point2}
    (hn : 0 ≤ (inner ℝ (μ • circleVec β) n : ℝ)) :
    (inner ℝ (μ • circleVec β) n : ℝ) ≤ (inner ℝ (radPt K β) n : ℝ) := by
  have hle : μ ≤ rad K β := le_rad hμ.le hx
  rw [real_inner_smul_left] at hn ⊢
  rw [radPt, real_inner_smul_left]
  have hc : 0 ≤ (inner ℝ (circleVec β) n : ℝ) := nonneg_of_mul_nonneg_right hn hμ
  exact mul_le_mul_of_nonneg_right hle hc
end HumanVerification.CauchyCrofton
