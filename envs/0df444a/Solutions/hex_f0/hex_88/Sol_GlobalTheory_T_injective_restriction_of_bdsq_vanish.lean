-- Prove2me | solution 1 for GlobalTheory.T.injective_restriction_of_bdsq_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:05.118313+00:00
-- url     : https://prove2.me/submissions/47160a79-fb85-40d6-95a6-b8e7b85d3ac3

import Mathlib
import Definitions.hex_31.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_fc.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanishStatement
import Theorems.hex_98.hex_8d.Thm_GlobalTheory_CompanionTheory_InjRL_injRL_of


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
theorem _root_.solution : PositivityTheory.RgBcC.RealD.BdSqL → PositivityTheory.RgBcC.RealD.VanKL → PositivityTheory.RgBcC.RealD.InjRL := by
  first | exact @GlobalTheory.CompanionTheory.InjRL.injRL_of | exact GlobalTheory.CompanionTheory.InjRL.injRL_of | (intros; apply GlobalTheory.CompanionTheory.InjRL.injRL_of <;> assumption)
end _root_.GlobalTheory.T
