-- Prove2me | Theorems.hex_1a.hex_90.Thm_YMGWWPhase_bo_trace_multiplicity_sum
-- name    : YMGWWPhase.bo_trace_multiplicity_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T01:45:31.36331+00:00
-- url     : https://prove2.me/theorems/1a9079c8-522e-5e5f-90a3-af1a2551e891
-- title:
--   Bo trace multiplicity sum (ARR-2026-5NV93DX2G88CMRGR)
-- statement:
--   Formalized theorem `YMGWWPhase.bo_trace_multiplicity_sum` from **Exact Finite-N Borodin-Okounkov Discrete Bessel Enclosures, Winding-Sector SU(N)-U(N) Splitting, and Constructive Non-Asymptotic Bounds for the Gross-Witten-Wadia Third-Order Phase Transition in 2D Lattice Yang-Mills Theory** (`ARR-2026-5NV93DX2G88CMRGR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GWWPhaseCerts.lean` (`ARR-2026-5NV93DX2G88CMRGR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-N Borodin-Okounkov Discrete Bessel Enclosures, Winding-Sector SU(N)-U(N) Splitting, and Constructive Non-Asymptotic Bounds for the Gross-Witten-Wad", AIRR.SCIENCE record ARR-2026-5NV93DX2G88CMRGR, https://airr.science/papers/ARR-2026-5NV93DX2G88CMRGR/ (DOI: 10.5281/zenodo.24646265) — src/lean/GWWPhaseCerts.lean#L64-L72

import Definitions.hex_f4.hex_81.Def_GWWPhaseCerts_8CMRGR

open YMGWWPhase

theorem YMGWWPhase.bo_trace_multiplicity_sum (L : Nat) : 2 * triSum L = L * (L + 1) := by sorry
