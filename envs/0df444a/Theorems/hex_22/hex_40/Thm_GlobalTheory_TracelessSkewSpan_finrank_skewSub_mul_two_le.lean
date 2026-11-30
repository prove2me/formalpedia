-- Prove2me | Theorems.hex_22.hex_40.Thm_GlobalTheory_TracelessSkewSpan_finrank_skewSub_mul_two_le
-- name    : GlobalTheory.TracelessSkewSpan.finrank_skewSub_mul_two_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:47:47.265056+00:00
-- url     : https://prove2.me/theorems/2240e41c-141a-438a-980a-844221148fd1
-- title:
--   Traceless Skew Span: finrank skew Sub mul two le
-- statement:
--   The Traceless Skew Span construction uses the finrank skew Sub mul two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraSpanned.lean#L56-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryLieAlgebraSpanned.lean#L56-L78

import Mathlib
import Definitions.hex_80.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpanned
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.TracelessSkewSpan
variable {r : ℕ}

theorem GlobalTheory.TracelessSkewSpan.finrank_skewSub_mul_two_le {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.det ≠ 0) :
    2 * Module.finrank ℝ (skewSub A) ≤ 2 * (r * r) := by sorry
