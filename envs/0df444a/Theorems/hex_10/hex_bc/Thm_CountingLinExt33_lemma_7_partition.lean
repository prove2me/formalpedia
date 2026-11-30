-- Prove2me | Theorems.hex_10.hex_bc.Thm_CountingLinExt33_lemma_7_partition
-- name    : CountingLinExt33.lemma_7_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T03:23:38.495622+00:00
-- url     : https://prove2.me/theorems/10bc6f95-b8e9-5661-ae63-5f2a7f577cb9
-- title:
--   Lemma 7 — $C$ partitions into blocks containing a spanning star with $1$ to $5$ leaves (existence)
-- statement:
--   Let $G$ be a simple graph, $C$ a set of vertices and $f:C\to C$ a map as in Lemma 6: $vf(v)\in E$ and $f(v)\neq v$ for all $v\in C$, and $|f^{-1}(u)|\le 5$ for all $u\in C$. Then $C$ can be partitioned into blocks $C_1,\dots,C_t$ such that each block $C_i$ induces a subgraph of $G$ containing a spanning star with $1$ to $5$ leaves (so $2\le|C_i|\le 6$).
-- source:
--   Keigo Oka, Counting Linear Extensions Faster than 2^n, STOC 2027 submission #725 (manuscript dated October 26, 2026; sha256 39412ca8…f151825), Lemma 7, p. 8 (first sentence, without the running time)

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main

namespace CountingLinExt33

theorem lemma_7_partition (n : ℕ) (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) (hf : IsStarMap G C f) :
    ∃ blocks : Finset (Finset (Fin n)), IsStarPartition G C blocks := by sorry

end CountingLinExt33
