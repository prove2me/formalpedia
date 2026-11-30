-- Prove2me | Theorems.hex_1c.hex_9b.Thm_ChenCapacityTerminals_Exact_Checks_nine_size_ranks
-- name    : ChenCapacityTerminals.Exact.Checks.nine_size_ranks
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:41:42.567914+00:00
-- url     : https://prove2.me/theorems/1c9b4a39-a6d5-4a27-af23-e5abdf05d0be
-- title:
--   Appendix C: half-size children drop rank, so a 686-vertex input has nine size ranks
-- statement:
--   This verifies a count reported in Appendix C of the source, "Terminal construction": "A 686-vertex input takes twelve rounds and has only nine possible size ranks." Size ranks are those of the guide charging in Section 2.3. Within a merge "the guide targets only children other than the largest. Each such child has at most half the vertices of its parent", and targets are grouped by size rank.
--
--   Write the size rank of a part with $s\ge1$ vertices as $\lfloor\log_2 s\rfloor$. Then:
--   1. if a child has $s\ge1$ vertices and its parent has $n\ge2s$ vertices, the child's rank is strictly smaller:
--   $$
--   \lfloor\log_2 s\rfloor<\lfloor\log_2 n\rfloor ;
--   $$
--   2. in a $686$-vertex input every non-largest child has $1\le s\le343$ vertices. The ranks occurring for such sizes are exactly $0,1,\dots,8$, so there are nine possible size ranks.
--
--   **Formalization Note.** The rank is `Nat.log 2 s`. Item 2 states that the image of $[1,343]$ under `Nat.log 2` is `range 9`, which has cardinality $9$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix C 'Terminal construction' (p. 16: 'A 686-vertex input takes twelve rounds and has only nine possible size ranks'); Section 1 (p. 3: 'Each such child has at most half the vertices of its parent. Straddling targets of the same size rank are therefore disjoint').

import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

open Finset

namespace ChenCapacityTerminals.Exact.Checks

theorem nine_size_ranks :
    -- a child with at most half of its parent's vertices has strictly smaller size rank ⌊log₂ s⌋ ...
    (∀ s n : ℕ, 1 ≤ s → 2 * s ≤ n → Nat.log 2 s < Nat.log 2 n) ∧
    -- ... and in a 686-vertex input the non-heavy children (1 ≤ s ≤ 343) take exactly nine ranks
    (Icc 1 (686 / 2)).image (Nat.log 2) = range 9 ∧
    ((Icc 1 (686 / 2)).image (Nat.log 2)).card = 9 := by sorry

end ChenCapacityTerminals.Exact.Checks
