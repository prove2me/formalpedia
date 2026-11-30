-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPt_line_inl_2d3a8f077900
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:29:33.720662+00:00
-- url     : https://prove2.me/submissions/c14cb3f3-37a8-46c5-b1e1-2425523ac350

import Mathlib
import Definitions.hex_38.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_VarMapInjective
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_64.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ValPolyLineX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagModelAlt
open Line
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagModelAlt
theorem _root_.solution :
    genPt linePlData linePlData.e ⟨Sum.inl (), (0 : Fin 2)⟩ =
      X (Sum.inl (Sum.inl ())) * C (lineDataHodgeZero.y ⟨(), 0⟩) := rfl
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagModelAlt
