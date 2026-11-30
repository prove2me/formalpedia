-- Prove2me | solution 1 for GlobalTheory.T.block_index_monotone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:31:14.906661+00:00
-- url     : https://prove2.me/submissions/cb799a15-9bb0-419c-928d-2ea4fc90f26b

import Mathlib
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockIndexMonotone
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_58.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockIndexMonotoneStatement
import Theorems.hex_78.hex_09.Thm_GlobalTheory_CompanionTheory_BlockIndex_blockIdx_monotone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N), Monotone (Zl.JC.blockIdx d hd) := by
  first | exact @GlobalTheory.CompanionTheory.BlockIndex.blockIdx_monotone | exact GlobalTheory.CompanionTheory.BlockIndex.blockIdx_monotone | (intros; apply GlobalTheory.CompanionTheory.BlockIndex.blockIdx_monotone <;> assumption)
end _root_.GlobalTheory.T
