-- Prove2me | Theorems.hex_3d.hex_e6.Thm_GlobalTheory_AlmostEt_klc_scale
-- name    : GlobalTheory.AlmostEt.klc_scale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:14:02.831325+00:00
-- url     : https://prove2.me/theorems/3de66032-cd81-55fa-a7bb-78aaa913d4b8
-- title:
--   Almost Et: klc scale
-- statement:
--   The Almost Et construction uses the klc scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPthPowerScaleThinShell.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsPthPowerScaleThinShell.lean#L86-L89

import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPthPowerScaleThinShell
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
variable {L : Type} [Field L]

theorem GlobalTheory.AlmostEt.klc_scale : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ F : Subfield L,
    ApproxRoot p v F → 0 < v (p : L) → v (p : L) < 1 → ∀ r : ℝ≥0, r < 1 → ∀ x : L, x ≠ 0 →
    ∃ d ∈ F, d ≠ 0 ∧ r < v (x * d ^ p) ∧ v (x * d ^ p) ≤ 1 := by sorry
