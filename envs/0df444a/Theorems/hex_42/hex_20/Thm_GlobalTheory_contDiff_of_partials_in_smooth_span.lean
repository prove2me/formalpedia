-- Prove2me | Theorems.hex_42.hex_20.Thm_GlobalTheory_contDiff_of_partials_in_smooth_span
-- name    : GlobalTheory.contDiff_of_partials_in_smooth_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:39.96387+00:00
-- url     : https://prove2.me/theorems/4220d299-c0bb-5e5b-bc0d-67613347c35d
-- title:
--   Global Theory: cont Diff of partials in smooth span
-- statement:
--   The Global Theory construction uses the cont Diff of partials in smooth span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOfPartialDerivativeClosure.lean#L8-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOfPartialDerivativeClosure.lean#L8-L51

import Mathlib
import Definitions.hex_15.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFDerivAtOfContinuousPartials
import Definitions.hex_7e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOfPartialDerivativeClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.contDiff_of_partials_in_smooth_span :
    ∀ (k : ℕ) (S : Set ((Fin k → ℝ) → ℂ)), (∀ f ∈ S, Continuous f) →
    (∀ f ∈ S, ∀ j : Fin k, ∃ (ι : Type) (_ : Fintype ι) (c : ι → (Fin k → ℝ) → ℂ) (g : ι → (Fin k → ℝ) → ℂ),
      (∀ i, ContDiff ℝ ∞ (c i)) ∧ (∀ i, g i ∈ S) ∧
      ∀ t, HasDerivAt (fun s : ℝ => f (t + s • Pi.single j 1)) (∑ i, c i t * g i t) 0) →
    ∀ f ∈ S, ContDiff ℝ ∞ f := by sorry
