-- Prove2me | Theorems.hex_05.hex_4c.Thm_PolyReconfigCore_sq_eq_zero_iff
-- name    : PolyReconfigCore.sq_eq_zero_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:18:48.778689+00:00
-- url     : https://prove2.me/theorems/054ce88d-9013-57a8-ab33-6ecbc94a82f6
-- title:
--   Sq eq zero iff (ARR-2026-2FNF76TQBF8W0SRK)
-- statement:
--   Formalized theorem `PolyReconfigCore.sq_eq_zero_iff` from **Machine-Checked Exact-Rational Polynomial Decomposition, Discrete Tomography Switch, and Legendre Cross-Polytope Coupling Certificates** (`ARR-2026-2FNF76TQBF8W0SRK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PolyReconfigCore.lean` (`ARR-2026-2FNF76TQBF8W0SRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Polynomial Decomposition, Discrete Tomography Switch, and Legendre Cross-Polytope Coupling Certificates", AIRR.SCIENCE record ARR-2026-2FNF76TQBF8W0SRK, https://airr.science/papers/ARR-2026-2FNF76TQBF8W0SRK/ (DOI: 10.5281/zenodo.24645616) â€” lean/PolyReconfigCore.lean#L24-L34

import Definitions.hex_cc.hex_32.Def_PolyReconfigCore_8W0SRK

open PolyReconfigCore

theorem PolyReconfigCore.sq_eq_zero_iff (z : Int) : z * z = 0 ↔ z = 0 := by sorry
