-- Prove2me | Theorems.hex_36.hex_be.Thm_DistanceKemeny_t_orthogonal_shift_monotone
-- name    : DistanceKemeny.t_orthogonal_shift_monotone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:09:16.932607+00:00
-- url     : https://prove2.me/theorems/36be82d0-f451-551b-9944-675b3e64245f
-- title:
--   T orthogonal shift monotone: Theorem 6: `T`-orthogonal shift monotonicity `sum t_u y_u^2 <= sum t_u (y_u - c)^2`
-- statement:
--   Theorem 6: `T`-orthogonal shift monotonicity `sum t_u y_u^2 <= sum t_u (y_u - c)^2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceKemeny.t_orthogonal_shift_monotone` from `src/lean/DistanceKemenyConstantCore.lean` (`ARR-2026-4G3B4T37278HWTCX`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Constant-Window Collapse of Kemeny's Constant for Distance Random Walks on Finite Metric Spaces and Graphs", AIRR.SCIENCE record ARR-2026-4G3B4T37278HWTCX, https://airr.science/papers/ARR-2026-4G3B4T37278HWTCX/ (DOI: 10.5281/zenodo.24731626) â€” src/lean/DistanceKemenyConstantCore.lean#L154-L162

import Definitions.hex_1f.hex_35.Def_DistanceKemenyConstantCore_8HWTCX

open DistanceKemeny

theorem DistanceKemeny.t_orthogonal_shift_monotone (c : Int) (xs : List (Int × Int))
    (horth : sumTY xs = 0) (ht : 0 ≤ sumT xs) :
    sumTY2 xs ≤ sumTShift2 c xs := by sorry
