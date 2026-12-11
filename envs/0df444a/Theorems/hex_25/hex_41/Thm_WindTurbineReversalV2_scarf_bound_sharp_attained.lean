-- Prove2me | Theorems.hex_25.hex_41.Thm_WindTurbineReversalV2_scarf_bound_sharp_attained
-- name    : WindTurbineReversalV2.scarf_bound_sharp_attained
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T20:01:24.27665+00:00
-- url     : https://prove2.me/theorems/2541b7e6-b29f-5493-8be7-50364a9219e8
-- title:
--   Scarf bound sharp attained: Theorem 6 (General Asymmetric Strict Sharpness / Attainment of Scarf-Gallego-Moon Bound):
-- statement:
--   Theorem 6 (General Asymmetric Strict Sharpness / Attainment of Scarf-Gallego-Moon Bound):
--       For EVERY knot `k`, radius `d >= 0`, and signed mean offset `δ` satisfying `-d <= δ <= d`,
--       the asymmetric 2-point distribution placing weights `w0 = d - δ >= 0` at `k - d` and
--       `w1 = d + δ >= 0` at `k + d` has total weight `2*d`, mean `k + δ` (arbitrary `μ = k + δ`),
--       variance `d^2 - δ^2`, and attains EXACT EQUALITY in Theorem 5:
--       `4 * Ek^2 + 4 * |M - W*k| * Ek = VarSum`! (Setting `δ = 0` recovers the symmetric `μ = k` law.)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WindTurbineReversalV2.scarf_bound_sharp_attained` from `src/lean/WindTurbineReversalV2.lean` (`ARR-2026-76FTWW50T38K2RSY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Distributional Envelopes, Continuum Quadratic Moment Duality, Scarf Curvature Bounds, and a 37-Site U.S. Census of Wind-Turbine Ranking Reversals", AIRR.SCIENCE record ARR-2026-76FTWW50T38K2RSY, https://airr.science/papers/ARR-2026-76FTWW50T38K2RSY/ (DOI: 10.5281/zenodo.24658543) — src/lean/WindTurbineReversalV2.lean#L306-L344

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem WindTurbineReversalV2.scarf_bound_sharp_attained (k d δ : Int) (hd : 0 ≤ d) (hlo : -d ≤ δ) (hhi : δ ≤ d) :
    let w : Nat → Int := fun i => if i = 0 then d - δ else d + δ
    let v : Nat → Int := fun i => if i = 0 then k - d else k + d
    let Ek := wSum w (fun i => ipos (v i - k)) 2 - ipos (wSum w v 2 - totW w 2 * k)
    let VarSum := totW w 2 * wSum w (fun i => v i * v i) 2 - wSum w v 2 * wSum w v 2
    0 ≤ w 0 ∧ 0 ≤ w 1 ∧
    totW w 2 = 2 * d ∧
    wSum w v 2 = 2 * d * (k + δ) ∧
    4 * Ek * Ek + 4 * iabs (wSum w v 2 - totW w 2 * k) * Ek = VarSum := by sorry
