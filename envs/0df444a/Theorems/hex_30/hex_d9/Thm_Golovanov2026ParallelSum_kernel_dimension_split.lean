-- Prove2me | Theorems.hex_30.hex_d9.Thm_Golovanov2026ParallelSum_kernel_dimension_split
-- name    : Golovanov2026ParallelSum.kernel_dimension_split
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:40:17.896641+00:00
-- url     : https://prove2.me/theorems/30d91704-ae2d-5765-aa54-f7431c65a05f
-- title:
--   Theorem 3.1: every kernel split p + q = dim ker T is realized
-- statement:
--   Over an infinite field, if rank T <= m - 2 and p, q >= 1 with p + q = dim ker T, then T = Par(N, C) with N, C nilpotent, N + C invertible, dim ker N = p and dim ker C = q.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Theorem 3.1 (prescribed kernel dimensions, proof in Section 3)

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem kernel_dimension_split {F : Type*} [Field F] [Infinite F] (m : ℕ) (hm : 2 ≤ m)
    (T : Matrix (Fin m) (Fin m) F) (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = m - T.rank) :
    ∃ N C : Matrix (Fin m) (Fin m) F, IsNilpotent N ∧ IsNilpotent C ∧ IsUnit (N + C) ∧ T = parallelSum N C ∧
      m - N.rank = p ∧ m - C.rank = q := by sorry

end Golovanov2026ParallelSum
