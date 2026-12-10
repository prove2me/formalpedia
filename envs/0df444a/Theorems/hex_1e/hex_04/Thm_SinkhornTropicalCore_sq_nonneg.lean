-- Prove2me | Theorems.hex_1e.hex_04.Thm_SinkhornTropicalCore_sq_nonneg
-- name    : SinkhornTropicalCore.sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T19:04:21.825189+00:00
-- url     : https://prove2.me/theorems/1e046bfb-b724-58f1-bef2-c6766605d0c5
-- title:
--   Sq nonneg: Private square-nonnegativity helper over `Int`
-- statement:
--   Private square-nonnegativity helper over `Int`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SinkhornTropicalCore.sq_nonneg` from `src/lean/SinkhornTropicalCore.lean` (`ARR-2026-15YWB6H0GB91CR4Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Hierarchical Karp-Arrhenius Spectrum, Cut-Balanced Dual Selection, and the Degeneracy-Acceleration Dichotomy for Entropic Optimal Transport", AIRR.SCIENCE record ARR-2026-15YWB6H0GB91CR4Z, https://airr.science/papers/ARR-2026-15YWB6H0GB91CR4Z/ (DOI: 10.5281/zenodo.24641746) — src/lean/SinkhornTropicalCore.lean#L12-L21

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem SinkhornTropicalCore.sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
