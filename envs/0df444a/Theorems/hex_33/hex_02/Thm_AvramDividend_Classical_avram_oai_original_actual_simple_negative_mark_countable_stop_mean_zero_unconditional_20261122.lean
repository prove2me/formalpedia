-- Prove2me | Theorems.hex_33.hex_02.Thm_AvramDividend_Classical_avram_oai_original_actual_simple_negative_mark_countable_stop_mean_zero_unconditional_20261122
-- name    : AvramDividend.Classical.avram_oai_original_actual_simple_negative_mark_countable_stop_mean_zero_unconditional_20261122
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-22T16:18:28.238792+00:00
-- url     : https://prove2.me/theorems/33026332-189c-4b75-925e-a86a96302eca
-- title:
--   Actual original all-activity finite simple negative jump-mark stopped martingale has exact zero mean under any bounded countably-valued right-continuous stopping time, no martingale source assumptions
-- statement:
--   For any original spectrally negative Lévy process X with intrinsic physical marked jump measure, arbitrary locally finite-intensity negative mark Borel region S, real finite-range simple mark g, and any bounded countably valued right-continuous stopping time τ, its genuine physical compensated signed simple-mark process F stopped at τ is integrable and has expected value zero. The proof applies the newly remotely Proved ACTUAL original source martingale theorem 4bb4b8b7, the existing Proved optional sampling of first moments ddc917ee, and martingale expectation preservation from F_0=0. No global finite negative Lévy intensity, no artificial PRM, no extra conditional martingale hypothesis. This is the true positive-clock marked jump stopped source needed by the original Itô–Meyer expected reward argument.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_4b.hex_b4.Thm_AvramDividend_Classical_avram_oai_original_physical_finite_simple_negative_mark_rightCont_martingale_allactivity_20261122
import Theorems.hex_dd.hex_c9.Thm_AvramDividend_Classical_avram_lsv_finite_grid_stopped_martingale_expectation
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_oai_original_actual_simple_negative_mark_countable_stop_mean_zero_unconditional_20261122
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hNeg : S ⊆ Iio (0 : ℝ))
    (hν : X.ν S < ⊤) (g : SimpleFunc ℝ ℝ)
    (T : ℝ≥0) (τ : Ω → WithTop ℝ≥0)
    (hτ : IsStoppingTime 𝓕.rightCont τ)
    (hτbound : ∀ ω, τ ω ≤ (T : WithTop ℝ≥0))
    (hτcount : (Set.range τ).Countable) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let B : ℝ → Set ℝ := fun y => S ∩ g ⁻¹' {y}
    let F : ℝ≥0 → Ω → ℝ := fun t ω =>
      ∑ y ∈ g.range, y *
        ((NX ω (Ioc 0 t ×ˢ B y)).toReal -
          (((t : ℝ≥0∞) * X.ν (B y))).toReal)
    Integrable (stoppedValue F τ) P ∧
      (∫ ω, stoppedValue F τ ω ∂P) = 0 := by sorry
