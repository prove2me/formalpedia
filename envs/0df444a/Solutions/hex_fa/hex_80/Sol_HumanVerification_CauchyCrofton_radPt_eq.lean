-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.radPt_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:34:28.717465+00:00
-- url     : https://prove2.me/submissions/621d7cc2-f8f1-4c05-b39e-262b528f09a8

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (K : Body) (θ : ℝ) : radPt K θ = rad K θ • circleVec θ := rfl
end HumanVerification.CauchyCrofton
