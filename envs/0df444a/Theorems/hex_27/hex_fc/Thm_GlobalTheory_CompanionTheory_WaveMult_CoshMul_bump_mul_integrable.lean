-- Prove2me | Theorems.hex_27.hex_fc.Thm_GlobalTheory_CompanionTheory_WaveMult_CoshMul_bump_mul_integrable
-- name    : GlobalTheory.CompanionTheory.WaveMult.CoshMul.bump_mul_integrable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:28:14.243713+00:00
-- url     : https://prove2.me/theorems/27fc7190-5e1d-5f91-ac8b-a7678217be30
-- title:
--   Cosh Mul: bump mul integrable
-- statement:
--   The Cosh Mul construction uses the bump mul integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoshTransformConvolution.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoshTransformConvolution.lean#L25-L29

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_23.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoshTransformConvolution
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
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.CoshMul

theorem GlobalTheory.CompanionTheory.WaveMult.CoshMul.bump_mul_integrable {g : ℝ → ℝ} {T : ℝ} (h : IsBump g T) {f : ℝ → ℂ} (hf : Continuous f) :
    Integrable (fun t => (g t : ℂ) * f t) := by sorry
