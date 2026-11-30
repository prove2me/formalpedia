-- Prove2me | Theorems.hex_0e.hex_46.Thm_RhoMin_pass
-- name    : RhoMin.pass
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:49:05.918824+00:00
-- url     : https://prove2.me/theorems/0e468d3b-0899-5dca-9c2c-2f3a2e0eee50
-- title:
--   Passing by: a path with no end in a piece meets it in at most one vertex
-- statement:
--   An **abstract chain** consists of a finite set $X$ of positions, a number $K$ of pieces, and for each $j < K$ two **gates** $a_j, b_j$ and an **interior block** $I_j$ with **corners** $c_j, w_j$, together with **joints** $z_0, \dots, z_K$. The $j$-th **piece** is $M_j = \{a_j, b_j\} \cup I_j$. For a digraph $A$ on $\mathbb N$, the chain conditions say that the pieces are pairwise disjoint, the joints are distinct and lie in no piece, every position of $X$ is a joint or lies in a piece, the gates are distinct and not in the block, and the only arcs of $A$ within $X$ that cross the boundary of a piece or of a block are the port arcs: into $M_j$ only $z_j \to a_j$ and $z_{j+1} \to b_j$; out of $M_j$ only $a_j \to z_{j+1}$ and $b_j \to z_j$; into $I_j$ only $a_j \to w_j$ and $b_j \to c_j$; out of $I_j$ only $c_j \to a_j$ and $w_j \to b_j$.
--
--   Let $Q$ be a path of $A$ inside $X$ (distinct positions, each step an arc), and let $j < K$. If neither end of $Q$ lies in the piece $M_j$, then
--
--   $$
--   |Q \cap M_j| \le 1 ,
--   $$
--
--   and if $Q$ meets $M_j$ then $Q$ contains both joints $z_j$ and $z_{j+1}$.
--
--   **Formalization Note** $Q$ is a list of natural numbers without repetition, and $|Q \cap M_j|$ is the number of its entries in $M_j$. The statement is about an arbitrary digraph $A$ satisfying the chain conditions.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 8, Lemma 5.1 (Passing by)

import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
open RhoMin
variable {A : ℕ → ℕ → Prop}
variable {C : ChainData}

theorem RhoMin.pass (hC : IsChain A C) {j : ℕ} (hj : j < C.K) {Q : List ℕ} (hnd : Q.Nodup) (hw : Walk A Q)
    (hX : ∀ x ∈ Q, x ∈ C.X) (hend : ∀ x, IsEnd x Q → x ∉ C.M j) :
    cnt (C.M j) Q ≤ 1 ∧ (cnt (C.M j) Q ≠ 0 → C.z j ∈ Q ∧ C.z (j + 1) ∈ Q) := by sorry
