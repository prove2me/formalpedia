-- Prove2me | Theorems.hex_1e.hex_f1.Thm_LoeffenRenaud2010_Bridges_actual_avram_finite_horizon_large_jump_mean
-- name    : LoeffenRenaud2010.Bridges.actual_avram_finite_horizon_large_jump_mean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:51:22.317964+00:00
-- url     : https://prove2.me/theorems/1ef1e982-7c7e-5421-abcc-19ea8bc5bda5
-- title:
--   Expected total large negative jump magnitude up to a finite time
-- statement:
--   Use the intrinsic jump kernel and actual stopped compensator. Its expectation is the horizon times the first moment of jumps of magnitude at least one.
-- source:
--   Loeffen and Renaud (2010), support for Lemma 2.2.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_avram_finite_horizon_large_jump_mean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [SFinite X.ν] :
    ∃ κ : Kernel Ω (ℝ≥0 × ℝ), IsSFiniteKernel κ ∧
      (∀ w, κ w =
        ((Measure.count.restrict {u : ℝ≥0 | 0 < u ∧ X.X u w -
          Function.leftLim (fun v : ℝ≥0 => X.X v w) u ≠ 0}).map
          (fun u => (u,X.X u w - Function.leftLim (fun v : ℝ≥0 => X.X v w) u)))) ∧
      ∀ T : ℝ≥0, (∫⁻ w, ∫⁻ p in Iic T ×ˢ (univ : Set ℝ),
        (Iic (-1 : ℝ)).indicator (fun z => ENNReal.ofReal (-z)) p.2 ∂(κ w) ∂P) =
          (T : ℝ≥0∞) * ∫⁻ z in Iic (-1 : ℝ), ENNReal.ofReal (-z) ∂X.ν := by
  sorry
