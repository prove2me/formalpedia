-- Prove2me | Theorems.hex_23.hex_5d.Thm_GlobalTheory_CompanionTheory_SobGL_Expand_contDiff_mul_right
-- name    : GlobalTheory.CompanionTheory.SobGL.Expand.contDiff_mul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:22:00.766318+00:00
-- url     : https://prove2.me/theorems/235de8f4-c8e5-5360-8d9e-8f307fe9f8fb
-- title:
--   Expand: cont Diff mul right
-- statement:
--   The Expand construction uses the cont Diff mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeAsRightWords.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeAsRightWords.lean#L71-L74

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeAsRightWords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL GlobalTheory.CompanionTheory.SobGL.Expand
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SobGL.Expand.contDiff_mul_right (X : Mat n) : ContDiff ℝ ∞ (fun y : Mat n => y * X) := by sorry
