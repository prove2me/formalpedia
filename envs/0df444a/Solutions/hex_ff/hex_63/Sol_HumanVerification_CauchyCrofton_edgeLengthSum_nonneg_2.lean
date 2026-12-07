-- Prove2me | solution 2 for HumanVerification.CauchyCrofton.edgeLengthSum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:00:48.020507+00:00
-- url     : https://prove2.me/submissions/30d63e3c-3fd8-4f9e-91af-4895b44bca5d

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_7f.hex_ff.Def_HumanVerification_CauchyCrofton_PolygonHausdorff
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable {K : Body} {A : AngleSystem}
theorem solution (K : Body) (A : AngleSystem) : 0 ≤ edgeLengthSum K A := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
