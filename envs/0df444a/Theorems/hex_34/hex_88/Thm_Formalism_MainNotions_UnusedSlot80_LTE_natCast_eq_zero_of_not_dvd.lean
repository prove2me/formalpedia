-- Prove2me | Theorems.hex_34.hex_88.Thm_Formalism_MainNotions_UnusedSlot80_LTE_natCast_eq_zero_of_not_dvd
-- name    : Formalism.MainNotions.UnusedSlot80.LTE.natCast_eq_zero_of_not_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:09:06.67627+00:00
-- url     : https://prove2.me/theorems/34888b8b-d009-42d9-b079-b3f3fc1a6a51
-- title:
--   LTE: nat Cast eq zero of not dvd
-- statement:
--   The LTE construction uses the nat Cast eq zero of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L22-L43

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))

theorem Formalism.MainNotions.UnusedSlot80.LTE.natCast_eq_zero_of_not_dvd {p : ℕ} (hp : p.Prime) (hv : v (p : K) = 1) {m : ℕ}
    (hm : ¬ p ∣ m) : v (m : K) = 0 := by sorry
