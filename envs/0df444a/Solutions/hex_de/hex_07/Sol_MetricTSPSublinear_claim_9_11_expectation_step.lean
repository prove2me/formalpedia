-- Prove2me | solution 1 for MetricTSPSublinear.claim_9_11_expectation_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:03:06.985633+00:00
-- url     : https://prove2.me/submissions/2fd70db6-e6cf-4ff3-9ea8-3daea7620d33

import Mathlib

open MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (muHat muH : Ω → ℝ) (Ustar ε : ℝ) (G : Set Ω) (hG : MeasurableSet G)
    (hint1 : MeasureTheory.Integrable muHat P) (hint2 : MeasureTheory.Integrable muH P)
    (hU : 0 ≤ Ustar) (htrunc : ∀ ω, 0 ≤ muHat ω ∧ muHat ω ≤ Ustar / 2) (hpos : ∀ ω, 0 ≤ muH ω)
    (hgood : ∀ ω ∈ G, muHat ω ≤ muH ω) (hfail : P.real Gᶜ ≤ ε / 8) :
    ∫ ω, muHat ω ∂P ≤ ∫ ω, muH ω ∂P + ε * Ustar / 16 := by
  have hpt : ∀ ω, muHat ω ≤ muH ω + Gᶜ.indicator (fun _ => Ustar / 2) ω := by
    intro ω
    by_cases hω : ω ∈ G
    · have : ω ∉ Gᶜ := fun h => h hω
      rw [Set.indicator_of_notMem this, add_zero]; exact hgood ω hω
    · rw [Set.indicator_of_mem (show ω ∈ Gᶜ from hω)]
      linarith [(htrunc ω).2, hpos ω]
  have hind : Integrable (Gᶜ.indicator (fun _ : Ω => Ustar / 2)) P :=
    (integrable_const (Ustar / 2)).indicator hG.compl
  calc ∫ ω, muHat ω ∂P ≤ ∫ ω, (muH ω + Gᶜ.indicator (fun _ => Ustar / 2) ω) ∂P :=
        integral_mono hint1 (hint2.add hind) hpt
    _ = ∫ ω, muH ω ∂P + (Ustar / 2) * P.real Gᶜ := by
        rw [integral_add hint2 hind, integral_indicator_const _ hG.compl, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, muH ω ∂P + (Ustar / 2) * (ε / 8) := by
        gcongr
    _ = ∫ ω, muH ω ∂P + ε * Ustar / 16 := by ring
