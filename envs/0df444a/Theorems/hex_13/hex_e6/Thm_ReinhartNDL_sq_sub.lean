-- Prove2me | Theorems.hex_13.hex_e6.Thm_ReinhartNDL_sq_sub
-- name    : ReinhartNDL.sq_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:34:39.961895+00:00
-- url     : https://prove2.me/theorems/13e6ee0b-b9e5-5b63-8c22-79f573e514a1
-- title:
--   Sq sub: Helper: (x - y)^2 = x^2 - 2*x*y + y^2 over Int
-- statement:
--   Helper: (x - y)^2 = x^2 - 2*x*y + y^2 over Int.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ReinhartNDL.sq_sub` from `src/lean/ReinhartNormalizedDistanceLaplacianCore.lean` (`ARR-2026-0XPTDFT8VJ8JDTRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability", AIRR.SCIENCE record ARR-2026-0XPTDFT8VJ8JDTRK, https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/ (DOI: 10.5281/zenodo.24731540) — src/lean/ReinhartNormalizedDistanceLaplacianCore.lean#L39-L42

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem ReinhartNDL.sq_sub (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by sorry
