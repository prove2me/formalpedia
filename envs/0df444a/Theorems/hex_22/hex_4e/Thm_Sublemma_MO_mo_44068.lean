-- Prove2me | Theorems.hex_22.hex_4e.Thm_Sublemma_MO_mo_44068
-- name    : Sublemma.MO.mo_44068
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:48.698489+00:00
-- url     : https://prove2.me/theorems/224e84b2-0454-5e32-a531-0501181e78ed
-- title:
--   Closed walks on the loop-plus-edge graph satisfy the Fibonacci recurrence
-- statement:
--   # Closed walks on the loop-plus-edge graph satisfy the Fibonacci recurrence
--
--   The question observes: for the graph with two vertices `A`, `B`, a loop at `A` and an
--   undirected edge `{A, B}`, the number `W_n` of closed walks of length `n ≥ 1` starting at `A`
--   satisfies `W_1 = 1`, `W_2 = 2` and `W_n = W_(n-1) + W_(n-2)` (Fibonacci numbers).
--   Here the number of walks of length `n` from `A` to `A` is the `(A, A)` entry of the `n`-th
--   power of the adjacency matrix `!![1, 1; 1, 0]` (row/column `0` is `A`, a loop contributes
--   `1` on the diagonal). This file formalizes only this stated observation, not the general
--   question about which recurrences are realizable by walk counts.
--
--   Source: https://mathoverflow.net/questions/44068
--
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/44068

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_44068 : let M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]
    (M ^ 1) 0 0 = 1 ∧ (M ^ 2) 0 0 = 2 ∧
      ∀ n : ℕ, 1 ≤ n → (M ^ (n + 2)) 0 0 = (M ^ (n + 1)) 0 0 + (M ^ n) 0 0 := by sorry
end Sublemma.MO
