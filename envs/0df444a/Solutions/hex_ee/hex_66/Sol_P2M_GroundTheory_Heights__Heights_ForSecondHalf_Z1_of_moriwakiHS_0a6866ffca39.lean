-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_Z1_of_moriwakiHS_0a6866ffca39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:40:45.88715+00:00
-- url     : https://prove2.me/submissions/4ccd04b2-18c2-4ce4-b363-80609dca6cf4

import Mathlib
import Definitions.hex_be.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_OfMoriwakiHS
import Definitions.hex_72.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBirationalModelExists
import Definitions.hex_24.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_OfMoriwakiHS
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_99.hex_12.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BirationalModelExists_proof_cbc4c0b8ad90
import Theorems.hex_27.hex_91.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurvePointsFinite_proof_1a53106a6849
import Theorems.hex_ba.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_proof_778fdb38237b
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_44.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Z1_proof_96283c8619a3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace Z1
theorem _root_.solution (hM : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.MoriwakiHSStatement) : ReciprocityTheory.ChartRestriction.G.Geo.SuccessiveMinimaLowerBound :=
  LowerBoundFree.Z1.proof hM HilbertSamuel.BirationalModelExists.proof
end Z1
end GroundTheory.Heights₂.Heights.ForSecondHalf
