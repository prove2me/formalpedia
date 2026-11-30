-- Prove2me | Theorems.hex_37.hex_af.Thm_AvramDividend_Classical_avram_locmoll_band_step_indicator_value
-- name    : AvramDividend.Classical.avram_locmoll_band_step_indicator_value
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:14:57.427029+00:00
-- url     : https://prove2.me/theorems/37afa69a-a062-56b8-adae-2889af49af20
-- title:
--   Finite half-open grid step function evaluates at its unique cell and is measurable
-- statement:
--   Finite half-open grid step function evaluates at its unique cell and is measurable
-- source:
--   Exact physical dividend cell certificate 26046577-5352-401a-93c1-5e0820265669

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_step_indicator_value
    (v : ℕ → ℝ) (N : ℕ) (f : ℕ → ℝ) :
    let S : ℝ → ℝ := fun t => ∑ i ∈ Finset.range N,
      (Ioc (v i) (v (i+1))).indicator (fun _ => f i) t
    Measurable S ∧
      ∀ t i, i ∈ Finset.range N → t ∈ Ioc (v i) (v (i+1)) →
        (∀ j ∈ Finset.range N, t ∈ Ioc (v j) (v (j+1)) → j = i) → S t = f i := by sorry
