-- Prove2me | Theorems.hex_48.hex_b4.Thm_AvramDividend_Classical_avram_ubv_finite9_turn11_original_gaussian_grid_initial_event_zero
-- name    : AvramDividend.Classical.avram_ubv_finite9_turn11_original_gaussian_grid_initial_event_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-08T00:34:46.90024+00:00
-- url     : https://prove2.me/theorems/48b4b851-88b0-4c80-9649-42f1f23675f2
-- title:
--   Actual zero-jump Lévy Gaussian stopped Taylor grid has zero integral on every initial-filtration event
-- statement:
--   For the original spectrally negative Lévy process with zero negative-jump measure and predictably weighted stopped Gaussian Taylor cells, every finite cell-sum integrates to zero over each event observable at initial time. This upgrades the earlier strictly-positive-clock grid cancellation and provides the actual-source centring needed for the finite-cap conditional budget after an L1 mesh limit.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_78.hex_51.Thm_AvramDividend_Classical_isStoppingTime_withTop_of_le_events
import Theorems.hex_4a.hex_4b.Thm_AvramDividend_Classical_avram_gaussian12_original_zero_jump_stopped_gaussian_cells
import Theorems.hex_ce.hex_3b.Thm_AvramDividend_Classical_avram_ubv_finite9_turn11_stopped_condexp_initial_event_zero

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_ubv_finite9_turn11_original_gaussian_grid_initial_event_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {ι : Type*}
    (X : SpectrallyNegativeLevy P 𝓕) (hν : X.ν = 0)
    (A : Set Ω) (hA : MeasurableSet[𝓕.rightCont 0] A)
    (S : Finset ι) (τ : ι → Ω → ℝ≥0)
    (hτ : ∀ i ∈ S, ∀ s : ℝ≥0,
      MeasurableSet[𝓕.rightCont s] {ω : Ω | τ i ω ≤ s})
    (B : ι → ℝ≥0) (hbounded : ∀ i ∈ S, ∀ ω, τ i ω ≤ B i)
    (h : ι → ℝ≥0) (G H : ι → Ω → ℝ)
    (hG : ∀ i (hi : i ∈ S),
      Measurable[(isStoppingTime_withTop_of_le_events (τ i)
        (hτ i hi)).measurableSpace] (G i))
    (hH : ∀ i (hi : i ∈ S),
      Measurable[(isStoppingTime_withTop_of_le_events (τ i)
        (hτ i hi)).measurableSpace] (H i))
    (M : ι → Ω → ℝ)
    (hM : M = (fun i ω =>
      (X.X (τ i ω + h i) ω - ((τ i ω + h i) : ℝ) * X.c) -
      (X.X (τ i ω) ω - (τ i ω : ℝ) * X.c)))
    (hGI : ∀ i ∈ S, Integrable (fun ω => G i ω * M i ω) P)
    (hHI : ∀ i ∈ S, Integrable (H i) P)
    (hH2I : ∀ i ∈ S,
      Integrable (fun ω => H i ω * (M i ω) ^ 2) P) :
    let F : ι → Ω → ℝ := fun i ω =>
      G i ω * M i ω +
        (H i ω * M i ω ^ 2 - ((h i : ℝ) * X.σ ^ 2) * H i ω)
    (∫ ω in A, ∑ i ∈ S, F i ω ∂P) = 0 := by sorry
