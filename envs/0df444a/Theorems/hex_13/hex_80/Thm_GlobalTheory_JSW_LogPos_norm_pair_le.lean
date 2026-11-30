-- Prove2me | Theorems.hex_13.hex_80.Thm_GlobalTheory_JSW_LogPos_norm_pair_le
-- name    : GlobalTheory.JSW.LogPos.norm_pair_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:52:48.623452+00:00
-- url     : https://prove2.me/theorems/13807b0a-7aef-464e-ab19-ae1f13201784
-- title:
--   Log Pos: norm pair le
-- statement:
--   The Log Pos construction uses the norm pair le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxLocLConjBound.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMaxLocLConjBound.lean#L55-L63

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLocLConjBound
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.LogPos

theorem GlobalTheory.JSW.LogPos.norm_pair_le {B : Multiset ℂˣ} {M : ℝ} (hM : ∀ b ∈ B, ‖(b : ℂ)‖ ^ 2 ≤ M) {p : ℂˣ × ℂˣ}
    (hp : p ∈ B ×ˢ B.map star) : ‖(p.1 : ℂ)‖ * ‖(p.2 : ℂ)‖ ≤ M := by sorry
