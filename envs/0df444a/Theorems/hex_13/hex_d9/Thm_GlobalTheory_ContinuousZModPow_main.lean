-- Prove2me | Theorems.hex_13.hex_d9.Thm_GlobalTheory_ContinuousZModPow_main
-- name    : GlobalTheory.ContinuousZModPow.main
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:53:54.242962+00:00
-- url     : https://prove2.me/theorems/13d9a04f-dac8-415f-9de3-3ecb42665be0
-- title:
--   Continuous ZMod Pow: main
-- statement:
--   The Continuous ZMod Pow construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousToZModPow.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ContinuousToZModPow.lean#L16-L19

import Mathlib
import Definitions.hex_36.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousToZModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ContinuousZModPow

theorem GlobalTheory.ContinuousZModPow.main : ∀ (l : ℕ) [hl : Fact (Nat.Prime l)] (n : ℕ),
    Continuous (⇑(PadicInt.toZModPow n) : ℤ_[l] → ZMod (l ^ n)) := by sorry
