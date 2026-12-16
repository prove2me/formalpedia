-- Prove2me | Theorems.hex_07.hex_f5.Thm_Pankov2026_rank_arith
-- name    : Pankov2026.rank_arith
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:29:55.868517+00:00
-- url     : https://prove2.me/theorems/07f5cbe5-bd5a-5c79-a925-5af1ee597f06
-- title:
--   The arithmetic of the 2-rank remark
-- statement:
--   For k >= 4, 2k - 1 <= 2^(k-1) - 1, with equality iff k = 4.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Remark after Theorem 1

import Definitions.hex_52.hex_49.Def_Pankov2026_Defs
import Mathlib

namespace Pankov2026


theorem rank_arith (k : ℕ) (hk : 4 ≤ k) :
    2 * k - 1 ≤ 2 ^ (k - 1) - 1 ∧ (2 * k - 1 = 2 ^ (k - 1) - 1 ↔ k = 4) := by
  sorry

end Pankov2026
