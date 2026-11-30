-- Prove2me | Theorems.hex_28.hex_49.Thm_RhoMin_chainR
-- name    : RhoMin.chainR
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:49:45.142442+00:00
-- url     : https://prove2.me/theorems/2849a976-190e-49d6-8164-0338943d9d92
-- title:
--   Recurrence (R1): every path of a chain has at most $\max(R^*, M^*+1, 2K+2L^*+5)$ vertices
-- statement:
--   An **abstract chain** consists of a finite set $X$ of positions, a number $K$ of pieces, and for each $j < K$ two **gates** $a_j, b_j$ and an **interior block** $I_j$ with **corners** $c_j, w_j$, together with **joints** $z_0, \dots, z_K$. The $j$-th **piece** is $M_j = \{a_j, b_j\} \cup I_j$. For a digraph $A$ on $\mathbb N$, the chain conditions say that the pieces are pairwise disjoint, the joints are distinct and lie in no piece, every position of $X$ is a joint or lies in a piece, the gates are distinct and not in the block, and the only arcs of $A$ within $X$ that cross the boundary of a piece or of a block are the port arcs: into $M_j$ only $z_j \to a_j$ and $z_{j+1} \to b_j$; out of $M_j$ only $a_j \to z_{j+1}$ and $b_j \to z_j$; into $I_j$ only $a_j \to w_j$ and $b_j \to c_j$; out of $I_j$ only $c_j \to a_j$ and $w_j \to b_j$.
--
--   For a set $S$ of positions with corners $c, w$: $R$ **bounds the paths** of $S$ if every path inside $S$ has at most $R$ vertices; $L$ **bounds the corner paths** if every path inside $S$ with an end at $c$ or at $w$ has at most $L$ vertices; $M$ **bounds the corner pairs** if any two vertex-disjoint paths inside $S$, the first with an end at $c$ and the second with an end at $w$, have at most $M$ vertices in total.
--
--   Suppose that for every $j < K$ the numbers $R^*$, $L^*$, $M^*$ bound the paths, the corner paths and the corner pairs of the block $I_j$ with corners $c_j, w_j$. Then every path of $A$ inside $X$ has at most
--
--   $$
--   \max\bigl(R^*,\; M^* + 1,\; 2K + 2L^* + 5\bigr)
--   $$
--
--   vertices.
--
--   **Formalization Note** The conclusion is `BoundR A C.X (max (max R (Mm + 1)) (2 * C.K + 2 * L + 5))` for an arbitrary digraph $A$ satisfying the chain conditions.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 9, Theorem 6.1 (Recurrences), part (R1)

import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
open RhoMin
variable {A : ℕ → ℕ → Prop} {C : ChainData}

theorem RhoMin.chainR (hC : IsChain A C) {R L Mm : ℕ} (hR : ∀ j < C.K, BoundR A (C.I j) R)
    (hL : ∀ j < C.K, BoundL A (C.I j) (C.c j) (C.w j) L)
    (hM : ∀ j < C.K, BoundM A (C.I j) (C.c j) (C.w j) Mm) :
    BoundR A C.X (max (max R (Mm + 1)) (2 * C.K + 2 * L + 5)) := by sorry
