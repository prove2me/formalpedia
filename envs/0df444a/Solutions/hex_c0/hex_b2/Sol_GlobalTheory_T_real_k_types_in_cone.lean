-- Prove2me | solution 1 for GlobalTheory.T.real_k_types_in_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:57:39.214447+00:00
-- url     : https://prove2.me/submissions/ef0eff5e-cdc0-4ab0-ab44-9decd442f030

import Mathlib
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_3b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInConeStatement
import Theorems.hex_e0.hex_cb.Thm_GlobalTheory_CompanionTheory_KTypeCone_k_types_in_weight_cone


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
theorem _root_.solution : PositivityTheory.RgBcC.RealD.KTypeGenerationHighest := by
  first | exact @GlobalTheory.CompanionTheory.KTypeCone.k_types_in_weight_cone | exact GlobalTheory.CompanionTheory.KTypeCone.k_types_in_weight_cone | (intros; apply GlobalTheory.CompanionTheory.KTypeCone.k_types_in_weight_cone <;> assumption)
end _root_.GlobalTheory.T
