-- Prove2me | solution 1 for LateralTheory.E.CurveKrullDim.LeafCurveSmall_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:12:20.827594+00:00
-- url     : https://prove2.me/submissions/4ad4c5d3-555c-4a00-804e-1e4f3fa139d9

import Definitions.hex_f7.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_QuotientFieldNonconstantLift
import Definitions.hex_23.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendVCut
import Definitions.hex_bb.hex_c5.Def_Development_EtaleCohomology_EtaleSheaves_CurveKrullDimTopology
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_8c.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_CurveKrullDim
import Theorems.hex_a8.hex_f7.Thm_LateralTheory_E_CurveKrullDim_LeafCurveSmall_of_cut
import Theorems.hex_e4.hex_4b.Thm_LateralTheory_E_CurveKrullDim_curveNotPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4 Set Topology TopologicalSpace
open LateralTheory LateralTheory.E LateralTheory.E.CurveKrullDim
namespace LateralTheory.E.CurveKrullDim
theorem _root_.solution (hD : LateralTheory.E.LeafDescendVCut.LeafDimBound) :
    LateralTheory.E.QuotientFieldNonconstantLift.LeafCurveSmall :=
  LeafCurveSmall_of_cut hD curveNotPoint
end LateralTheory.E.CurveKrullDim
