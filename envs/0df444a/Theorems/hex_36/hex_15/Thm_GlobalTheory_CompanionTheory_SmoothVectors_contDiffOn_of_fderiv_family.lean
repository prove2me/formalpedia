-- Prove2me | Theorems.hex_36.hex_15.Thm_GlobalTheory_CompanionTheory_SmoothVectors_contDiffOn_of_fderiv_family
-- name    : GlobalTheory.CompanionTheory.SmoothVectors.contDiffOn_of_fderiv_family
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:40:27.995825+00:00
-- url     : https://prove2.me/theorems/3615d64a-13d5-5548-97ae-0c35682f3795
-- title:
--   Smooth Vectors: cont Diff On of fderiv family
-- statement:
--   The Smooth Vectors construction uses the cont Diff On of fderiv family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffOnOfFderivFamily.lean#L11-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffOnOfFderivFamily.lean#L11-L37

import Mathlib
import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_6a.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffOnOfFderivFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory.jumpWindows
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothVectors

theorem GlobalTheory.CompanionTheory.SmoothVectors.contDiffOn_of_fderiv_family {E F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {U : Set E} (hU : IsOpen U)
    (o : P → E → F) (S : Set P) (A : Fin n → E → E →L[ℝ] ℝ)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    (h : ∀ v ∈ S, ∃ w : Fin n → P, (∀ i, w i ∈ S) ∧
      ∀ M ∈ U, HasFDerivAt (o v) (∑ i, (A i M).smulRight (o (w i) M)) M) :
    ∀ v ∈ S, ContDiffOn ℝ ∞ (o v) U := by sorry
