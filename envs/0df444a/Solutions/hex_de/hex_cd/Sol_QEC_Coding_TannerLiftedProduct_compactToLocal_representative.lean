-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.compactToLocal_representative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T08:00:34.570654+00:00
-- url     : https://prove2.me/submissions/ef12996f-5193-4b1e-afe3-55c27bef86bf

import Definitions.hex_8d.hex_e6.Def_QEC_Coding_ExpanderCodes_LPSOriginalCompactMeromorphicFunctionField
import Definitions.hex_66.hex_69.Def_QEC_Coding_AlgebraicGeometry_Places_MeromorphicGerms
import Definitions.hex_d1.hex_a9.Def_QEC_Coding_ExpanderCodes_LPSOriginalGenericCompactDifferentialComparison
import Definitions.hex_3f.hex_5c.Def_QEC_Coding_ExpanderCodes_LPSOriginalLocalMeromorphicOrder

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open QEC.Coding.AlgebraicGeometry.MeromorphicGerms Filter Topology
noncomputable section
variable (N : ℕ) [NeZero N] (hN : 4 ∣ N)
attribute [local instance] QEC.Coding.TannerLiftedProduct.lpsOriginalLocalChartGermTopology
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (x : LPSOriginalFilledCurve N)
    (F : LPSOriginalFilledMeromorphicFunctionRing N hN) :
    lpsOriginalCompactToLocal N hN x ((lpsOriginalCompactMeromorphicGermMap N hN).rangeRestrict F) =
      lpsOriginalRepresentativeToLocal N hN x F :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _
end QEC.Coding.TannerLiftedProduct
