-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.polyBody_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:29:14.26549+00:00
-- url     : https://prove2.me/submissions/980ccff9-e253-4bd4-bece-7ffda6717ef7

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    ((polyBody K A h0 : Body) : Set Point2) = polySet K A := rfl
end HumanVerification.CauchyCrofton
