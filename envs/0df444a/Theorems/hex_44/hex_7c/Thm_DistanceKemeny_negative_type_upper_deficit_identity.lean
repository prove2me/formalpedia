-- Prove2me | Theorems.hex_44.hex_7c.Thm_DistanceKemeny_negative_type_upper_deficit_identity
-- name    : DistanceKemeny.negative_type_upper_deficit_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:08:20.756649+00:00
-- url     : https://prove2.me/theorems/447ca452-91a3-5585-ae80-54b99a76ee4e
-- title:
--   Negative type upper deficit identity: Theorem 3 (Negative-Type Exact Upper Deficit Identity, Theorem 1.1(b)):
-- statement:
--   Theorem 3 (Negative-Type Exact Upper Deficit Identity, Theorem 1.1(b)):
--   For scaled eigenvalue `d` at scale `M`:
--     `d * (d - M) - 2 * (d - M)^2 = (d - M) * (2 * M - d)`.
--   Dividing by `2 * M * d` and summing over `i = 2..n` yields
--     `(n - 3/2) - K(X, d) = sum_{i=2}^n (partial_i - 1)(2 - partial_i) / (2 * partial_i)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceKemeny.negative_type_upper_deficit_identity` from `src/lean/DistanceKemenyConstantCore.lean` (`ARR-2026-4G3B4T37278HWTCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Constant-Window Collapse of Kemeny's Constant for Distance Random Walks on Finite Metric Spaces and Graphs", AIRR.SCIENCE record ARR-2026-4G3B4T37278HWTCX, https://airr.science/papers/ARR-2026-4G3B4T37278HWTCX/ (DOI: 10.5281/zenodo.24731626) â€” src/lean/DistanceKemenyConstantCore.lean#L67-L90

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem DistanceKemeny.negative_type_upper_deficit_identity (d M : Int) :
    d * (d - M) - 2 * ((d - M) * (d - M)) = (d - M) * (2 * M - d) := by sorry
