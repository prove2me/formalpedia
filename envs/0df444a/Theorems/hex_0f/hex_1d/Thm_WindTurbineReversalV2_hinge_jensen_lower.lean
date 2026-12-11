-- Prove2me | Theorems.hex_0f.hex_1d.Thm_WindTurbineReversalV2_hinge_jensen_lower
-- name    : WindTurbineReversalV2.hinge_jensen_lower
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:03:01.178556+00:00
-- url     : https://prove2.me/theorems/0f1de156-e807-5b9c-a670-a0658a25ea5d
-- title:
--   Hinge jensen lower: Theorem 2 (Exact Jensen / Convex-Order Inequality for Every Hinge Call-Option)
-- statement:
--   Theorem 2 (Exact Jensen / Convex-Order Inequality for Every Hinge Call-Option).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.hinge_jensen_lower` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L198-L211

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.hinge_jensen_lower (w v : Nat → Int) (n : Nat) (k : Int) (hw : ∀ i, i < n → 0 ≤ w i) :
    ipos (wSum w v n - totW w n * k) ≤ wSum w (fun i => ipos (v i - k)) n := by sorry
