-- Prove2me | Theorems.hex_0e.hex_d3.Thm_ChenCapacityTerminals_Exact_Oracle_query_block_packing
-- name    : ChenCapacityTerminals.Exact.Oracle.query_block_packing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:07:18.327453+00:00
-- url     : https://prove2.me/theorems/0ed30fab-aea0-4790-8777-c0b34676dfee
-- title:
--   Section 4.1: closing blocks at cumulative size $n$ gives $\le 1+S/n$ blocks of size $<(1+c)n$
-- statement:
--   This is the block-packing step in Section 4.1 (counting full-size oracle calls).
--
--   At one recursion depth, the queries have nonnegative normalized sizes, each at most $cn$ for a constant $c\ge0$ (the paper: "each has normalized size $O(n)$"). They are packed in order into consecutive blocks. A block is closed when its cumulative normalized size first reaches $n$, and a final partial block is closed at the end of the depth. Formally:
--
--   - every block except the last has total size at least $n$;
--   - in every block, the sizes before its last query total less than $n$.
--
--   Let $S$ be the total normalized size at the depth, and $n>0$. Then:
--
--   1. the number of blocks is at most $1+S/n$, i.e. $O(1+S/n)$;
--   2. every block has normalized size less than $n+cn$, so it has $O(n)$ vertices and $O(M)$ arcs.
--
--   In the paper: "Close a block of queries whenever its cumulative normalized size first reaches $n$, also closing a final partial block at the end of the depth. A block has $O(n)$ vertices and $O(M)$ arcs. … If a depth uses normalized size $S$, it requires $O(1+S/n)$ blocks."
--
--   **Formalization Note.** The blocks are a list of lists of reals. The closing rule appears as the two hypotheses `hfull` and `hfirst`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, third paragraph: 'Close a block of queries whenever its cumulative normalized size first reaches n ... A block has O(n) vertices and O(M) arcs' and fourth paragraph: 'If a depth uses normalized size S, it requires O(1 + S/n) blocks.'

import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Oracle

theorem query_block_packing (n c : ℝ) (hn : 0 < n) (hc : 0 ≤ c) (blocks : List (List ℝ))
    (hnn : ∀ B ∈ blocks, ∀ x ∈ B, 0 ≤ x)
    (hsmall : ∀ B ∈ blocks, ∀ x ∈ B, x ≤ c * n)
    -- a block is closed when its cumulative size first reaches n (the last block may be partial)
    (hfull : ∀ B ∈ blocks.dropLast, n ≤ B.sum)
    (hfirst : ∀ B ∈ blocks, B.dropLast.sum < n) :
    -- the number of blocks is at most 1 + S / n, with S the total normalized size
    (blocks.length : ℝ) ≤ 1 + (blocks.map List.sum).sum / n ∧
    -- and every block has normalized size below n + c n
    ∀ B ∈ blocks, B.sum < n + c * n := by sorry

end ChenCapacityTerminals.Exact.Oracle
