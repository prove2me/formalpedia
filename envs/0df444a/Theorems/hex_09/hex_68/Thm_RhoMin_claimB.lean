-- Prove2me | Theorems.hex_09.hex_68.Thm_RhoMin_claimB
-- name    : RhoMin.claimB
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:47:54.209573+00:00
-- url     : https://prove2.me/theorems/096851b2-dd11-5386-a809-5c1057307581
-- title:
--   The split graph has a perfect matching
-- statement:
--   Let $\sigma$ be a permutation of $[n] = \{0, 1, \dots, n-1\}$. The graph $H_\sigma$ on $[n]$ has **P-edges** $\{i, i+1\}$ and **V-edges** $\{u, v\}$ with $\sigma(u), \sigma(v)$ consecutive integers. A **PC path** is a sequence of distinct vertices whose consecutive vertices are joined by edges of alternating colours, and $\rho(\sigma)$ is the largest number of vertices of a PC path of $H_\sigma$.
--
--   Fix $t \in [n]$ with $t \ne 0$ and let $G = G^t_\sigma$ be the split graph: every vertex $v \ne t$ has a V-copy $v_V$, every vertex $v \notin \{0, t\}$ also has a P-copy $v_P$, and $t$ is a single vertex; P-copies are joined along P-edges, V-copies along V-edges, and the two copies of a vertex by a rung.
--
--   Then $G$ has a perfect matching.
--
--   The proof in the paper verifies Tutte's condition for $G$; with Lemma 2.2 the lemma gives the Reach Lemma.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 4, Lemma 2.3

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Data.Set.Card
open RhoMin
open SimpleGraph
variable {n : ℕ} (σ : Equiv.Perm (Fin n)) {t : Fin n}

theorem RhoMin.claimB (ht0 : t.val ≠ 0) : ∃ M : (Gt σ t).Subgraph, M.IsPerfectMatching := by sorry
