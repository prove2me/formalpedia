-- Prove2me | Theorems.hex_44.hex_9a.Thm_GlobalTheory_CompanionTheory_WaveMult_ValPhi_bser_zero
-- name    : GlobalTheory.CompanionTheory.WaveMult.ValPhi.bser_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:38:18.427873+00:00
-- url     : https://prove2.me/theorems/449afc61-575d-51b9-ac7c-7f7b5d6edbe5
-- title:
--   Val Phi: bser zero
-- statement:
--   The Val Phi construction uses the bser zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandValueNegation.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandValueNegation.lean#L59-L66

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_ea.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandSeriesShiftIdentityStatement
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValueNegation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.ValPhi
open PowerSeries
variable (N : ℂ) (τ : ℕ → ℂ)

theorem GlobalTheory.CompanionTheory.WaveMult.ValPhi.bser_zero : (1 - C N * X) * bser N τ 0 = 1 - X * PowerSeries.mk τ := by sorry
