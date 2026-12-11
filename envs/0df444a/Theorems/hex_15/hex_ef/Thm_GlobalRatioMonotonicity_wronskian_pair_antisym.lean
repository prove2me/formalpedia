-- Prove2me | Theorems.hex_15.hex_ef.Thm_GlobalRatioMonotonicity_wronskian_pair_antisym
-- name    : GlobalRatioMonotonicity.wronskian_pair_antisym
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T17:01:14.36188+00:00
-- url     : https://prove2.me/theorems/15ef3388-a69d-59cb-9dda-c94b5180f3ff
-- title:
--   Wronskian pair antisym: 4. Wronskian antisymmetrization identity for a pair (m, n)
-- statement:
--   4. Wronskian antisymmetrization identity for a pair (m, n).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.wronskian_pair_antisym` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L116-L119

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.wronskian_pair_antisym (am an bm bn Gmn : Rat) :
    2 * (am * bn * Gmn + an * bm * (-Gmn)) = (am * bn - an * bm) * (2 * Gmn) := by sorry
