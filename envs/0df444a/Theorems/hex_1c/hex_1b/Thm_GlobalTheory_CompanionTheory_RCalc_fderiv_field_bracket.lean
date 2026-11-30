-- Prove2me | Theorems.hex_1c.hex_1b.Thm_GlobalTheory_CompanionTheory_RCalc_fderiv_field_bracket
-- name    : GlobalTheory.CompanionTheory.RCalc.fderiv_field_bracket
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:10:35.079702+00:00
-- url     : https://prove2.me/theorems/1c1b90a1-20e8-539a-a3eb-dd34c40aa3c0
-- title:
--   RCalc: fderiv field bracket
-- statement:
--   The RCalc construction uses the fderiv field bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableAtOfSmooth.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiableAtOfSmooth.lean#L27-L41

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem GlobalTheory.CompanionTheory.RCalc.fderiv_field_bracket {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (A B : E →L[ℝ] E)
    {g : E} (hg : g ∈ U) :
    fderiv ℝ (fun y => fderiv ℝ f y (B y)) g (A g) - fderiv ℝ (fun y => fderiv ℝ f y (A y)) g (B g) =
      fderiv ℝ f g (B (A g) - A (B g)) := by sorry
