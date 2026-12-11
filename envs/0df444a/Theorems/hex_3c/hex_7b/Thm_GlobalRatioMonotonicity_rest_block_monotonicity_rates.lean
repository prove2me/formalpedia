-- Prove2me | Theorems.hex_3c.hex_7b.Thm_GlobalRatioMonotonicity_rest_block_monotonicity_rates
-- name    : GlobalRatioMonotonicity.rest_block_monotonicity_rates
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:27:07.838798+00:00
-- url     : https://prove2.me/theorems/3c7bdd1a-4046-5742-a262-6cfd39d46213
-- title:
--   Rest block monotonicity rates: 26. Rest-block monotonicity rational rates at beta0 = 1000/9
-- statement:
--   26. Rest-block monotonicity rational rates at beta0 = 1000/9.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.rest_block_monotonicity_rates` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L359-L368

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.rest_block_monotonicity_rates :
    let beta0 : Rat := 1000 / 9
    let c0 : Rat := 7 / 10
    let v0 : Rat := 159 / 500
    c0 * c0 < 1 / 2 ∧
    (11 / 2 : Rat) / beta0 < 2 * c0 * v0 ∧
    (1 / 10 : Rat) < 1 / 9 ∧
    (7 : Rat) / beta0 < (8 / 3 : Rat) * c0 := by sorry
