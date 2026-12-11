-- Prove2me | Theorems.hex_39.hex_94.Thm_GlobalRatioMonotonicity_rat_mul_pos
-- name    : GlobalRatioMonotonicity.rat_mul_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:46:54.211667+00:00
-- url     : https://prove2.me/theorems/39948cf8-2d50-5491-a106-fe787b3b1be6
-- title:
--   Rat mul pos: ! ## Helper Lemmas for Ordered Rational Arithmetic
-- statement:
--   ! ## Helper Lemmas for Ordered Rational Arithmetic
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.rat_mul_pos` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L17-L28

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by sorry
