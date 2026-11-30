-- Prove2me | Theorems.hex_12.hex_3d.Thm_GlobalTheory_KZ_ExpBound_series_bound
-- name    : GlobalTheory.KZ.ExpBound.series_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:45:29.681494+00:00
-- url     : https://prove2.me/theorems/123dd2d6-0cce-4d52-ac2f-f56bb7283936
-- title:
--   Exp Bound: series bound
-- statement:
--   The Exp Bound construction uses the series bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerFunctionTendstoConstTermExponential.lean#L9-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerFunctionTendstoConstTermExponential.lean#L9-L61

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_d5.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionTendstoConstTermExponential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ExpBound

theorem GlobalTheory.KZ.ExpBound.series_bound (a : ℕ → ℂ) (ψ : ℂ → ℂ) (C : ℝ)
    (hs : ∀ z : ℂ, C < z.im →
      HasSum (fun n : ℕ => a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * z)) (ψ z)) :
    ∃ B t : ℝ, ∀ w : ℂ, t < w.im → ‖ψ w - a 0‖ ≤ B * Real.exp (-(2 * Real.pi * (w.im - t))) := by sorry
