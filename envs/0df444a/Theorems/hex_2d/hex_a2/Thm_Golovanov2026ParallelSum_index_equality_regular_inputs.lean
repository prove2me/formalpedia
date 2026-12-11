-- Prove2me | Theorems.hex_2d.hex_a2.Thm_Golovanov2026ParallelSum_index_equality_regular_inputs
-- name    : Golovanov2026ParallelSum.index_equality_regular_inputs
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:41:44.632994+00:00
-- url     : https://prove2.me/theorems/2da29d19-3a3f-5ee9-873d-a746aab98e91
-- title:
--   Proposition 2.2: index m - 1 forces regular inputs
-- statement:
--   For complex nilpotent N, C with N + C invertible and nilpotent residue nu, if nu^(m-2) != 0 then both N and C are regular nilpotent (index m).
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Proposition 2.2 (equality case)

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem index_equality_regular_inputs (m : ℕ) (hm : 2 ≤ m) (N C : Matrix (Fin m) (Fin m) ℂ) (hN : IsNilpotent N)
    (hC : IsNilpotent C) (hS : IsUnit (N + C)) (hν : IsNilpotent (parallelSum N C))
    (hind : parallelSum N C ^ (m - 2) ≠ 0) : IsRegularNilpotent N ∧ IsRegularNilpotent C := by sorry

end Golovanov2026ParallelSum
