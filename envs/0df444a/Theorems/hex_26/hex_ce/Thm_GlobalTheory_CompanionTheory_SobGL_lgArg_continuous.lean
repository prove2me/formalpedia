-- Prove2me | Theorems.hex_26.hex_ce.Thm_GlobalTheory_CompanionTheory_SobGL_lgArg_continuous
-- name    : GlobalTheory.CompanionTheory.SobGL.lgArg_continuous
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:22:21.840437+00:00
-- url     : https://prove2.me/theorems/26ce5553-98eb-5245-9d5f-50ac3db6fa2f
-- title:
--   Sob GL: lg Arg continuous
-- statement:
--   The Sob GL construction uses the lg Arg continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthContinuousProperSublevel.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthContinuousProperSublevel.lean#L16-L23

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

theorem GlobalTheory.CompanionTheory.SobGL.lgArg_continuous {n : ℕ} : Continuous (lgArg (n := n)) := by sorry
