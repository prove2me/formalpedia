-- Prove2me | Theorems.hex_43.hex_74.Thm_MatroidHStarCore_lower_term_exponent_excess
-- name    : MatroidHStarCore.lower_term_exponent_excess
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:31:36.015732+00:00
-- url     : https://prove2.me/theorems/437463ea-bf1e-58e9-9152-bd3ba720648b
-- title:
--   Lower term exponent excess: Exact exponent excess for every lower inclusion-exclusion term (`1 <= r < k`):
-- statement:
--   Exact exponent excess for every lower inclusion-exclusion term (`1 <= r < k`):
--       `r * k - r * (k - r) = r * r > 0`, ensuring `(rk/s) - r = r^2/s > 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.lower_term_exponent_excess` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L704-L713

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.lower_term_exponent_excess (k r : Nat) (hr : 1 ≤ r) (hrk : r < k) :
    r * (k - r) + r * r = r * k ∧ r * (k - r) < r * k := by sorry
