-- Prove2me | solution 1 for GlobalTheory.T.mixed_cycle_of_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:00:45.396199+00:00
-- url     : https://prove2.me/submissions/a9cfca6f-aa14-4aba-a6cb-53d238ac685c

import Mathlib
import Definitions.hex_78.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleOfRational
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_7b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedCycleOfRationalStatement
import Theorems.hex_d0.hex_66.Thm_GlobalTheory_CompanionTheory_MixZ_CycleRat_cycleOfRat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.MixZ.CycleOfRat := by
  first | exact @GlobalTheory.CompanionTheory.MixZ.CycleRat.cycleOfRat | exact GlobalTheory.CompanionTheory.MixZ.CycleRat.cycleOfRat | (intros; apply GlobalTheory.CompanionTheory.MixZ.CycleRat.cycleOfRat <;> assumption)
end _root_.GlobalTheory.T
