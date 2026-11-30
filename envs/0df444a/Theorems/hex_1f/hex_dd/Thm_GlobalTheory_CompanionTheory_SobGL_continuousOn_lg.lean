-- Prove2me | Theorems.hex_1f.hex_dd.Thm_GlobalTheory_CompanionTheory_SobGL_continuousOn_lg
-- name    : GlobalTheory.CompanionTheory.SobGL.continuousOn_lg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:30:33.951316+00:00
-- url     : https://prove2.me/theorems/1fdde3a6-4b83-4bbc-9013-650e83a6ecc6
-- title:
--   Sob GL: continuous On lg
-- statement:
--   The Sob GL construction uses the continuous On lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthContinuousProperSublevel.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthContinuousProperSublevel.lean#L54-L58

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_ea.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthContinuousProperSublevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobGL

theorem GlobalTheory.CompanionTheory.SobGL.continuousOn_lg {n : ℕ} : ContinuousOn (lg (n := n)) (GLs n) := by sorry
