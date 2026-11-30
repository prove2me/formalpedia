-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants.PP_eq_params
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:13:36.372365+00:00
-- url     : https://prove2.me/submissions/082270b7-a708-48b8-9e2b-eefbe86b28d0

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants
open Formalism.BasicNotions NumberField
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants
theorem _root_.solution {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    PP L T.CP T.eP = T.PP := T.PP_eq.symm
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants
