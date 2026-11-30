-- Prove2me | Theorems.hex_40.hex_be.Thm_GlobalTheory_OnbSum_trace_im_eq_zero
-- name    : GlobalTheory.OnbSum.trace_im_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:06:40.319142+00:00
-- url     : https://prove2.me/theorems/40be4545-5487-592c-9230-e8ec03da8d26
-- title:
--   Onb Sum: trace im eq zero
-- statement:
--   The Onb Sum construction uses the trace im eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqOfIsometry.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqOfIsometry.lean#L16-L30

import Mathlib
import Definitions.hex_50.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrbitStepSpace
import Definitions.hex_47.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqOfIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Matrix
open GlobalTheory GlobalTheory.OnbSum

theorem GlobalTheory.OnbSum.trace_im_eq_zero {n : ℕ} {ε : Fin n → Bool} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : inG ε A) (hB : inG ε B) : (Matrix.trace (A * Bᴴ)).im = 0 := by sorry
