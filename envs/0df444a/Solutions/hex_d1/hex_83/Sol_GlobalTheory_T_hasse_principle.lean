-- Prove2me | solution 1 for GlobalTheory.T.hasse_principle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:43:21.223994+00:00
-- url     : https://prove2.me/submissions/2cfb68bc-6ec7-4341-a73a-0485708731f2

import Mathlib
import Definitions.hex_a5.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HassePrinciple
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_cb.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HassePrincipleStatement
import Theorems.hex_f7.hex_0d.Thm_GlobalTheory_CompanionTheory_SW_MassHasse_hasse


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Mass
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hasse := by
  first | exact @GlobalTheory.CompanionTheory.SW.MassHasse.hasse | exact GlobalTheory.CompanionTheory.SW.MassHasse.hasse | (intros; apply GlobalTheory.CompanionTheory.SW.MassHasse.hasse <;> assumption)
end _root_.GlobalTheory.T
