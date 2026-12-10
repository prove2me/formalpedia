-- Prove2me | Theorems.hex_22.hex_f3.Thm_YMGWWPhase_winding_positivity_strict_split
-- name    : YMGWWPhase.winding_positivity_strict_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:45:25.415891+00:00
-- url     : https://prove2.me/theorems/22f365a7-4aef-5423-8adb-fe6e3e917228
-- title:
--   Winding positivity strict split: Strict positivity of the SU(N) over U(N) winding-sector partition function
-- statement:
--   Strict positivity of the SU(N) over U(N) winding-sector partition function.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMGWWPhase.winding_positivity_strict_split` from `src/lean/GWWPhaseCerts.lean` (`ARR-2026-5NV93DX2G88CMRGR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-N Borodin-Okounkov Discrete Bessel Enclosures, Winding-Sector SU(N)-U(N) Splitting, and Constructive Non-Asymptotic Bounds for the Gross-Witten-Wad", AIRR.SCIENCE record ARR-2026-5NV93DX2G88CMRGR, https://airr.science/papers/ARR-2026-5NV93DX2G88CMRGR/ (DOI: 10.5281/zenodo.24646265) — src/lean/GWWPhaseCerts.lean#L55-L57

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem YMGWWPhase.winding_positivity_strict_split (z0 z1 zsu : Nat) (h1 : z1 > 0) (hge : zsu >= z0 + 2 * z1) :
    zsu > z0 := by sorry
