-- Prove2me | Theorems.hex_27.hex_25.Thm_GlobalRatioMonotonicity_near_relay_propagation
-- name    : GlobalRatioMonotonicity.near_relay_propagation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:31:23.688763+00:00
-- url     : https://prove2.me/theorems/27252746-6381-5364-99d4-973b142dce63
-- title:
--   Near relay propagation: 23. General monotonic near-lane relay propagation: certified bounds imply Q + X_full > 0
-- statement:
--   23. General monotonic near-lane relay propagation: certified bounds imply Q + X_full > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.near_relay_propagation` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L288-L331

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.near_relay_propagation {Q Xmain rho Cmir Crest d1d : Rat}
    (hQ : 19 / 20 < Q)
    (hX : -1 / 20 ≤ Xmain)
    (hrho0 : 0 ≤ rho) (hrho1 : rho < 7 / 200)
    (hCmir : -43 / 50 < Cmir)
    (hCrest : -1 / 100000 < Crest)
    (hd0 : 0 < d1d) (hd1 : d1d < 1 + (1 : Rat) / 1000000000000000) :
    0 < Q + (d1d / (1 - rho)) * Xmain + d1d * Cmir + Crest := by sorry
