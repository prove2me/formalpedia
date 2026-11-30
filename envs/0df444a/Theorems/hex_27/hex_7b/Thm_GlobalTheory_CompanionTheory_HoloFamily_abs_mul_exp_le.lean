-- Prove2me | Theorems.hex_27.hex_7b.Thm_GlobalTheory_CompanionTheory_HoloFamily_abs_mul_exp_le
-- name    : GlobalTheory.CompanionTheory.HoloFamily.abs_mul_exp_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:42.154406+00:00
-- url     : https://prove2.me/theorems/277b0a56-b255-4759-b404-cb7c4d030420
-- title:
--   Holo Family: abs mul exp le
-- statement:
--   The Holo Family construction uses the abs mul exp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnLaplaceIntegralRightHalf.lean#L27-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnLaplaceIntegralRightHalf.lean#L27-L53

import Mathlib
import Definitions.hex_37.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnLaplaceIntegralRightHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HoloFamily

theorem GlobalTheory.CompanionTheory.HoloFamily.abs_mul_exp_le (σ t y : ℝ) (hσ : 0 < σ) (h1 : 3 * σ / 4 ≤ t) (h2 : t ≤ 5 * σ / 4) :
    |y| * Real.exp (t * y) ≤ (4 / σ) * (Real.exp (σ / 2 * y) + 2 * Real.exp (σ * y)
      + Real.exp (3 * σ / 2 * y)) := by sorry
