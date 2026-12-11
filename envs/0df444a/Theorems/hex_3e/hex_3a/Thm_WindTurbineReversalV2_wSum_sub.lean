-- Prove2me | Theorems.hex_3e.hex_3a.Thm_WindTurbineReversalV2_wSum_sub
-- name    : WindTurbineReversalV2.wSum_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:00:56.392058+00:00
-- url     : https://prove2.me/theorems/3e3a3284-36bc-5118-9394-7670f9b7b0d1
-- title:
--   W Sum sub (ARR-2026-76FTWW50T38K2RSY)
-- statement:
--   Formalized theorem `WindTurbineReversalV2.wSum_sub` from **Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals** (`ARR-2026-76FTWW50T38K2RSY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L110-L114

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.wSum_sub (w f g : Nat → Int) (n : Nat) :
    wSum w (fun i => f i - g i) n = wSum w f n - wSum w g n := by sorry
