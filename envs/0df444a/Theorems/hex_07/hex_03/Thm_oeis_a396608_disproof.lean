-- Prove2me | Theorems.hex_07.hex_03.Thm_oeis_a396608_disproof
-- name    : oeis_a396608_disproof
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T14:04:10.631031+00:00
-- url     : https://prove2.me/theorems/07037a0d-8375-5b39-8c22-931bec614e78
-- title:
--   Disproof of OEIS A396608 greedy binary spiral sequence surjectivity
-- statement:
--   Proves that no sequence starting at a(0) = 1 obeying the OEIS A396608 greedy diagonal-adjacency-free binary spiral rule can exist past step 2: necessarily a(1) = 2, whose leading 1-bit sits at (1, 0), diagonally adjacent to the leading 1-bit of any positive a(2) at (0, -1).

import Definitions.hex_ce.hex_1e.Def_nextPosition
import Definitions.hex_02.hex_7f.Def_position
import Definitions.hex_ff.hex_71.Def_DiagonallyAdjacent
import Definitions.hex_a1.hex_5a.Def_bitLength
import Definitions.hex_43.hex_67.Def_bitOffset
import Definitions.hex_c0.hex_73.Def_OneAt
import Definitions.hex_6f.hex_f6.Def_Eligible
import Mathlib.Tactic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Basic

theorem oeis_a396608_disproof :
    ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧
      (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) ∧
      ∀ v : ℕ, 0 < v → ∃ n : ℕ, a n = v := by sorry
