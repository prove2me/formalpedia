-- Prove2me | Theorems.hex_43.hex_eb.Thm_GlobalTheory_CompanionTheory_LeviChart_levi_eq_zero_of_compatChart
-- name    : GlobalTheory.CompanionTheory.LeviChart.levi_eq_zero_of_compatChart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:04:19.495955+00:00
-- url     : https://prove2.me/theorems/43eb4277-3b07-4923-a788-99356a5177f2
-- title:
--   Levi Chart: levi eq zero of compat Chart
-- statement:
--   The Levi Chart construction uses the levi eq zero of compat Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LeviZeroInCompatibleChart.lean#L8-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LeviZeroInCompatibleChart.lean#L8-L32

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1e.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviZeroInCompatibleChart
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviChart

theorem GlobalTheory.CompanionTheory.LeviChart.levi_eq_zero_of_compatChart : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (U : Set X) (g : X → ℝ), IsCompatChart A ψ →
    IsOpen U → A.SmoothOn U g →
    (∀ j, ∀ y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U, ∀ w,
      levi (g ∘ (A.chart j).symm) y w = 0) →
    ∀ z ∈ ψ.target, ψ.symm z ∈ U → ∀ w, levi (g ∘ ψ.symm) z w = 0 := by sorry
