-- Prove2me | Theorems.hex_47.hex_85.Thm_GlobalTheory_FlagVolume_lintegral_comp_vecMul
-- name    : GlobalTheory.FlagVolume.lintegral_comp_vecMul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T12:05:13.323954+00:00
-- url     : https://prove2.me/theorems/47853f9c-9915-47e0-ad91-519f0ac86f1d
-- title:
--   Flag Volume: lintegral comp vec Mul
-- statement:
--   The Flag Volume construction uses the lintegral comp vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/LintegralProdPartialSums.lean#L132-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/LintegralProdPartialSums.lean#L132-L147

import Mathlib
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LintegralProdPartialSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Nat
open GlobalTheory GlobalTheory.FlagVolume

theorem GlobalTheory.FlagVolume.lintegral_comp_vecMul {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℂ)
    (hR : R.det ≠ 0) {f : (n → ℂ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ b, f b = ENNReal.ofReal (‖R.det‖ ^ 2) * ∫⁻ y, f (Matrix.vecMul y R) := by sorry
