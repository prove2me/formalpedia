-- Prove2me | solution 1 for GlobalTheory.T.split_place_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:30:06.713323+00:00
-- url     : https://prove2.me/submissions/d369357c-240f-42be-9e27-0f7dcd31c2e4

import Mathlib
import Definitions.hex_d7.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceExists
import Definitions.hex_6d.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_IsPairLevel
import Definitions.hex_16.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceExistsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_d2.hex_dc.Thm_GlobalTheory_CompanionTheory_SplitLevel_splitEx
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.BCT Formalism.L2.Host PositivityTheory.Rg.BcB.F.Ex0 PositivityTheory.Rg.Bc.ArchbcB.B
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SplitEx := by
  first | exact @GlobalTheory.CompanionTheory.SplitLevel.splitEx | exact GlobalTheory.CompanionTheory.SplitLevel.splitEx | (intros; apply GlobalTheory.CompanionTheory.SplitLevel.splitEx <;> assumption)
end _root_.GlobalTheory.T
