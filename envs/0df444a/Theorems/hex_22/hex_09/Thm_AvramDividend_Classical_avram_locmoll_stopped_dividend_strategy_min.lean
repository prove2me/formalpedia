-- Prove2me | Theorems.hex_22.hex_09.Thm_AvramDividend_Classical_avram_locmoll_stopped_dividend_strategy_min
-- name    : AvramDividend.Classical.avram_locmoll_stopped_dividend_strategy_min
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:22:55.374505+00:00
-- url     : https://prove2.me/theorems/2209f48c-708b-598f-9fa8-a44bc1dc212a
-- title:
--   Stopped dividend process at a right-continuous filtration stopping time
-- statement:
--   The dividend process stopped at a finite stopping time is a left-continuous dividend strategy in the right-continuous filtration. Its right limits agree with those of the original strategy strictly before the stop, and equal the stopped cumulative dividend at and after the stop.
-- source:
--   Supporting 86a88792-93f3-4f00-b45d-6c5293c328a5; stopped strategy and positive-reserve translation.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_stopped_dividend_strategy_min
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (𝓕 : Filtration ℝ≥0 mΩ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0))) :
    let E : ℝ≥0 → Ω → ℝ := fun t ω => D (min t (τ ω)) ω
    IsDividendStrategy 𝓕.rightCont E ∧
      (∀ ω t, t < τ ω → rightLimit E t ω = rightLimit D t ω) ∧
      (∀ ω t, τ ω ≤ t → rightLimit E t ω = D (τ ω) ω) := by sorry
