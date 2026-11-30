-- Prove2me | Theorems.hex_18.hex_4f.Thm_GlobalTheory_CompanionTheory_WaveField_iteratedDeriv_two_clm
-- name    : GlobalTheory.CompanionTheory.WaveField.iteratedDeriv_two_clm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:38:46.589369+00:00
-- url     : https://prove2.me/theorems/184f6714-d4ac-41af-acd1-3731ccdee018
-- title:
--   Wave Field: iterated Deriv two clm
-- statement:
--   The Wave Field construction uses the iterated Deriv two clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivTwoClm.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IteratedDerivTwoClm.lean#L31-L39

import Mathlib
import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_54.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IteratedDerivTwoClm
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
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveField
open PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.WaveField.iteratedDeriv_two_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (B : V →L[ℂ] V) {f : ℝ → V} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    iteratedDeriv 2 (fun s => B (f s)) t = B (iteratedDeriv 2 f t) := by sorry
