-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.edgeLengthSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:04:33.43103+00:00
-- url     : https://prove2.me/submissions/15639fa9-fc83-4194-ab48-d368eb533cff

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff

set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (K : Body) (A : AngleSystem) : 0 ≤ edgeLengthSum K A :=
  Finset.sum_nonneg fun _ _ => dist_nonneg
end HumanVerification.CauchyCrofton
