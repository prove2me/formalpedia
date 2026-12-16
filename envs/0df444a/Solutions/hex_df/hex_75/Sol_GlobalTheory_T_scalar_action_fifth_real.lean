-- Prove2me | solution 1 for GlobalTheory.T.scalar_action_fifth_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:34:58.59271+00:00
-- url     : https://prove2.me/submissions/359d0b2d-7c9c-43a3-9d98-57df7cd24dad

import Mathlib
import Definitions.hex_e9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthReal
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_91.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarActionFifthRealStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_a9.hex_97.Thm_GlobalTheory_CompanionTheory_CapScal_capScal
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgBcC.RealD.CapelliProductsScalar := by
  first | exact @GlobalTheory.CompanionTheory.CapScal.capScal | exact GlobalTheory.CompanionTheory.CapScal.capScal | (intros; apply GlobalTheory.CompanionTheory.CapScal.capScal <;> assumption)
end _root_.GlobalTheory.T
