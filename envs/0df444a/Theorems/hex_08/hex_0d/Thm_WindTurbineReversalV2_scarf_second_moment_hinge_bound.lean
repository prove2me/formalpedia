-- Prove2me | Theorems.hex_08.hex_0d.Thm_WindTurbineReversalV2_scarf_second_moment_hinge_bound
-- name    : WindTurbineReversalV2.scarf_second_moment_hinge_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:03:43.422546+00:00
-- url     : https://prove2.me/theorems/080d96c3-3b50-5e06-9668-2973f0bf4d3b
-- title:
--   Scarf second moment hinge bound: Theorem 5 (Exact Scarf-Gallego-Moon Second-Moment Hinge-Excess Inequality)
-- statement:
--   Theorem 5 (Exact Scarf-Gallego-Moon Second-Moment Hinge-Excess Inequality).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.scarf_second_moment_hinge_bound` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L255-L304

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.scarf_second_moment_hinge_bound (w v : Nat → Int) (n : Nat) (k : Int)
    (hw : ∀ i, i < n → 0 ≤ w i) :
    0 ≤ wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k) ∧
    4 * (wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k)) *
        (wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k)) +
    4 * iabs (wSum w v n - totW w n * k) *
        (wSum w (fun i => ipos (v i - k)) n - ipos (wSum w v n - totW w n * k)) ≤
    totW w n * wSum w (fun i => v i * v i) n - wSum w v n * wSum w v n := by sorry
