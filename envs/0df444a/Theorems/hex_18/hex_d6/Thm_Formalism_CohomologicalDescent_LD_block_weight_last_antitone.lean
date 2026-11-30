-- Prove2me | Theorems.hex_18.hex_d6.Thm_Formalism_CohomologicalDescent_LD_block_weight_last_antitone
-- name    : Formalism.CohomologicalDescent.LD.block_weight_last_antitone
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T23:00:34.761032+00:00
-- url     : https://prove2.me/theorems/18d62060-d787-4846-adc3-ef9c6ffd59bc
-- title:
--   LD: block weight last antitone
-- statement:
--   The LD construction uses the block weight last antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LastGradedImpliesOneBlock.lean#L197-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LastGradedImpliesOneBlock.lean#L197-L215

import Definitions.hex_96.hex_05.Def_Formalism_PieriBlockIdeals_BranchingBoundLastGradedOneRow
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_0c.hex_52.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LastGradedImpliesOneBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LD
open Formalism.GradedWeylDivisibility

theorem Formalism.CohomologicalDescent.LD.block_weight_last_antitone (p q w : ℕ) (lam2 : Fin q → ℕ) (ha : Antitone lam2) (hb : ∀ b, w ≤ lam2 b) :
    Antitone (blockWtLast p q w lam2) := by sorry
