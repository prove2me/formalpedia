-- Prove2me | Theorems.hex_23.hex_fd.Thm_GlobalTheory_CompanionTheory_Metric_harmonicAt_update_of_levi_eq_zero
-- name    : GlobalTheory.CompanionTheory.Metric.harmonicAt_update_of_levi_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:37.515523+00:00
-- url     : https://prove2.me/theorems/23fddd72-09f0-4ed4-937e-4c51e949e5dd
-- title:
--   Metric: harmonic At update of levi eq zero
-- statement:
--   The Metric construction uses the harmonic At update of levi eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LeviFlatSeparatelyHarmonic.lean#L10-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LeviFlatSeparatelyHarmonic.lean#L10-L63

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_67.hex_27.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviFlatSeparatelyHarmonic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric

theorem GlobalTheory.CompanionTheory.Metric.harmonicAt_update_of_levi_eq_zero :
    ∀ (n : ℕ) (φ : (Fin n → ℂ) → ℝ) (O : Set (Fin n → ℂ)), IsOpen O → ContDiffOn ℝ ∞ φ O →
      (∀ z ∈ O, ∀ w, levi φ z w = 0) → ∀ z ∈ O, ∀ i,
        InnerProductSpace.HarmonicAt (fun t : ℂ => φ (Function.update z i t)) (z i) := by sorry
