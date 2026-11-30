-- Prove2me | Theorems.hex_1a.hex_cc.Thm_GlobalTheory_AlmostEt_approxRoot_pow_le
-- name    : GlobalTheory.AlmostEt.approxRoot_pow_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:12:26.889748+00:00
-- url     : https://prove2.me/theorems/1acc1110-dce0-5c03-9181-8d5ec134730f
-- title:
--   Almost Et: approx Root pow le
-- statement:
--   The Almost Et construction uses the approx Root pow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApproxPthRootClosedMulDivPow.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApproxPthRootClosedMulDivPow.lean#L9-L14

import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_f0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxPthRootClosedMulDivPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
variable {L : Type} [Field L] (v : Valuation L ℝ≥0) {p : ℕ} {θ : ℝ≥0}

theorem GlobalTheory.AlmostEt.approxRoot_pow_le (hθ : θ ≤ 1) {u w : L} (h : v (u - w ^ p) ≤ θ * v u) :
    v (w ^ p) ≤ v u := by sorry
