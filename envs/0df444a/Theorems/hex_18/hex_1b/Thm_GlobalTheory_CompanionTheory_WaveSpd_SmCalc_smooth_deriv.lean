-- Prove2me | Theorems.hex_18.hex_1b.Thm_GlobalTheory_CompanionTheory_WaveSpd_SmCalc_smooth_deriv
-- name    : GlobalTheory.CompanionTheory.WaveSpd.SmCalc.smooth_deriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:23:49.071251+00:00
-- url     : https://prove2.me/theorems/181b171e-c739-5240-ae7e-ece9b077721f
-- title:
--   Sm Calc: smooth deriv
-- statement:
--   The Sm Calc construction uses the smooth deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothTimeRightDerivativesCommute.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothTimeRightDerivativesCommute.lean#L55-L63

import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_b9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommute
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
open scoped ContDiff ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory.CompanionTheory.WaveSpd.SmCalc
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {u : ℝ → E → W} {O : Set E}

theorem GlobalTheory.CompanionTheory.WaveSpd.SmCalc.smooth_deriv (hO : IsOpen O)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Set.univ ×ˢ O)) :
    ContDiffOn ℝ ∞ (Function.uncurry fun s y => deriv (fun r => u r y) s) (Set.univ ×ˢ O) := by sorry
