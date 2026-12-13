-- Prove2me | Theorems.hex_0b.hex_83.Thm_RefractedLevy2010_Bridges_poissonIntegralPrefixMartingale
-- name    : RefractedLevy2010.Bridges.poissonIntegralPrefixMartingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:41:51.599024+00:00
-- url     : https://prove2.me/theorems/0b83e42a-93b5-5569-9bc1-23eae8e1c1a0
-- title:
--   Exact compensated Poisson integral prefixes form a martingale
-- statement:
--   Exact compensated Poisson integral prefixes form a martingale.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_58.hex_d5.Def_LeanLevy_RandomMeasure_PoissonMartingale
import Definitions.hex_5b.hex_2a.Def_LeanLevy_RandomMeasure_PoissonCompensated

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.poissonIntegralPrefixMartingale {Ω : Type} [MeasurableSpace Ω] {ν : Measure ℝ} [SigmaFinite ν]
    {K : ℕ → Ω → ℕ} {X : ℕ → ℕ → Ω → ℝ × ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hd : IsPoissonPointFamily K X ((volume : Measure ℝ).prod ν) P)
    (φ : ℝ≥0 → Lp ℝ 2 (volume.prod ν))
    (hBand : ∀ (s t : ℝ≥0), s ≤ t → ∀ᵐ z ∂(volume.prod ν),
      z ∉ Ioc (s:ℝ) t ×ˢ (univ : Set ℝ) → (φ t-φ s) z=0)
    (M : ℝ≥0 → Ω → ℝ)
    (hM : ∀ t, StronglyMeasurable[prmFiltration K X ν hd.measurable_count hd.measurable_point t] (M t))
    (hEval : ∀ t, M t =ᵐ[P] compensatedPoissonIntegral hd (φ t)) :
    Martingale M (prmFiltration K X ν hd.measurable_count hd.measurable_point) P  := by sorry
