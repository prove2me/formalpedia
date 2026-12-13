-- Prove2me | Theorems.hex_30.hex_45.Thm_RefractedLevy2010_Bridges_compactMartingaleCauchyFromVariance
-- name    : RefractedLevy2010.Bridges.compactMartingaleCauchyFromVariance
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:00:25.59547+00:00
-- url     : https://prove2.me/theorems/3045955b-99b3-57f1-9468-dfc5da097822
-- title:
--   Cauchy terminal variance of a common-filtration martingale family controls compact paths
-- statement:
--   Cauchy terminal variance of a common-filtration martingale family controls compact paths.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.compactMartingaleCauchyFromVariance {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ)
    (M : ℕ → ℝ≥0 → Ω → ℝ)
    (hM : ∀ n, Martingale (M n) 𝓕 P)
    (hR : ∀ n, ∀ᵐ ω ∂P,∀ t : ℝ≥0,ContinuousWithinAt (fun s => M n s ω) (Ici t) t)
    (hI : ∀ n m t, Integrable (fun ω => (M n t ω-M m t ω)^2) P)
    (hVar : ∀ t : ℝ≥0, ∀ e>0,∃ N : ℕ,∀ n≥N,∀ m≥N,
        (∫ ω,(M n t ω-M m t ω)^2 ∂P)<e) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂P,∃ L : ℝ≥0 → ℝ,
        (∀ t,Tendsto (fun n => M (φ n) t ω) atTop (𝓝 (L t))) ∧
        ∀ T : ℝ≥0,TendstoUniformlyOn (fun n t => M (φ n) t ω) L atTop (Iic T)  := by sorry
