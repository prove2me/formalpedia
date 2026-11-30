-- Prove2me | Theorems.hex_2a.hex_8e.Thm_UpperTheory_V_log_mul_le_rpow_of_winPair
-- name    : UpperTheory.V.log_mul_le_rpow_of_winPair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:30:48.852021+00:00
-- url     : https://prove2.me/theorems/2a8e19d6-48ad-4e8b-855b-3ddbb14da111
-- title:
--   V: log mul le rpow of win Pair
-- statement:
--   The V construction uses the log mul le rpow of win Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/logpair.lean#L6-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CMFieldExponentialBounds/logpair.lean#L6-L28

import Mathlib
import Definitions.hex_79.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StmtFields
import Definitions.hex_7a.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_logpair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HC UpperTheory.Top UpperTheory.V

theorem UpperTheory.V.log_mul_le_rpow_of_winPair :
    ∀ eps : ℝ, 0 < eps → ∃ Y0 : ℝ, ∀ Y ≥ Y0, ∀ q d : ℕ, WinPair eps Y q d → Real.log ((q : ℝ) * d) ≤ Y ^ (eps / 4) := by sorry
