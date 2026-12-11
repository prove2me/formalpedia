-- Prove2me | Theorems.hex_37.hex_22.Thm_GlobalRatioMonotonicity_far_relay_exact_rational_margin
-- name    : GlobalRatioMonotonicity.far_relay_exact_rational_margin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:26:41.011119+00:00
-- url     : https://prove2.me/theorems/37221d95-fc69-5482-806e-af389204fe83
-- title:
--   Far relay exact rational margin: 24. Exact rational far-lane terminal margin (p <= 101/200), explicitly including
-- statement:
--   24. Exact rational far-lane terminal margin (p <= 101/200), explicitly including
--       the (1 + 10^-15) upper bound on d1/d when X_1 < 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.far_relay_exact_rational_margin` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L333-L340

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.far_relay_exact_rational_margin :
    let d1dHi : Rat := 1 + (1 : Rat) / 1000000000000000
    (899 / 1000 : Rat) <
      (19 / 20 : Rat) - d1dHi * ((1 / 20 : Rat) + (1 : Rat) / 1000000000000000000000000000000) -
        (1 / 100000 : Rat) := by sorry
