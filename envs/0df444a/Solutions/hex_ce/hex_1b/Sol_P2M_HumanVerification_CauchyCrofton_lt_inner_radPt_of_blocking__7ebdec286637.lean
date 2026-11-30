-- Prove2me | solution 1 for P2M_HumanVerification_CauchyCrofton_lt_inner_radPt_of_blocking__7ebdec286637
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:11:37.175949+00:00
-- url     : https://prove2.me/submissions/db47a099-cccf-4b84-88e3-67286fe74e98

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Theorems.hex_b4.hex_2c.Thm_HumanVerification_CauchyCrofton_blocking

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution {α β γ : ℝ} (hαβ : α < β) (hβγ : β < γ)
    (hlt : γ - α ≤ Real.pi) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : a • circleVec α ∈ (K : Set Point2)) (hy : c • circleVec γ ∈ (K : Set Point2))
    {n : Point2} {d : ℝ} (hd : 0 < d)
    (hxn : d < (inner ℝ (a • circleVec α) n : ℝ))
    (hyn : d ≤ (inner ℝ (c • circleVec γ) n : ℝ)) :
    d < (inner ℝ (radPt K β) n : ℝ) := by
  obtain ⟨lam, hlam0, hlam1, hle⟩ :=
    blocking hαβ hβγ hlt ha hc hx hy (lt_trans hd hxn) (lt_of_lt_of_le hd hyn)
  nlinarith
end HumanVerification.CauchyCrofton
