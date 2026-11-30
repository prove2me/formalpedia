-- Prove2me | Theorems.hex_17.hex_6d.Thm_GlobalTheory_CompanionTheory_HoloFamily_abs_le_exp_add_exp_neg
-- name    : GlobalTheory.CompanionTheory.HoloFamily.abs_le_exp_add_exp_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:53:30.71303+00:00
-- url     : https://prove2.me/theorems/176d7df3-adbb-5d44-9426-8e4881fc622b
-- title:
--   Holo Family: abs le exp add exp neg
-- statement:
--   The Holo Family construction uses the abs le exp add exp neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnLaplaceIntegralRightHalf.lean#L6-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableOnLaplaceIntegralRightHalf.lean#L6-L13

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

theorem GlobalTheory.CompanionTheory.HoloFamily.abs_le_exp_add_exp_neg (δ y : ℝ) (hδ : 0 < δ) :
    |y| ≤ (Real.exp (δ * y) + Real.exp (-(δ * y))) / δ := by sorry
