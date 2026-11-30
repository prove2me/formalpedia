-- Prove2me | Theorems.hex_34.hex_cc.Thm_RhoMin_isChain_of_fits
-- name    : RhoMin.isChain_of_fits
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T10:48:57.911881+00:00
-- url     : https://prove2.me/theorems/34cc33e2-940e-5bf2-ba24-389781cb0ddd
-- title:
--   Ports: a chain of gadgets satisfies the abstract chain conditions
-- statement:
--   Positions are natural numbers and a permutation is given by its value function $f : \mathbb N \to \mathbb N$. The digraph $D_f$ on $\mathbb N$ has an arc $u \to v$ when $|u - v| = 1$ and $u$ is even (a P-edge leaving its even end), or when $|f(u) - f(v)| = 1$ and $u$ is odd (a V-edge leaving its odd end). A **path** is a sequence of distinct positions in which each step is an arc.
--
--   An **abstract chain** consists of a finite set $X$ of positions, a number $K$ of pieces, and for each $j < K$ two **gates** $a_j, b_j$ and an **interior block** $I_j$ with **corners** $c_j, w_j$, together with **joints** $z_0, \dots, z_K$. The $j$-th **piece** is $M_j = \{a_j, b_j\} \cup I_j$. For a digraph $A$ on $\mathbb N$, the chain conditions say that the pieces are pairwise disjoint, the joints are distinct and lie in no piece, every position of $X$ is a joint or lies in a piece, the gates are distinct and not in the block, and the only arcs of $A$ within $X$ that cross the boundary of a piece or of a block are the port arcs: into $M_j$ only $z_j \to a_j$ and $z_{j+1} \to b_j$; out of $M_j$ only $a_j \to z_{j+1}$ and $b_j \to z_j$; into $I_j$ only $a_j \to w_j$ and $b_j \to c_j$; out of $I_j$ only $c_j \to a_j$ and $w_j \to b_j$.
--
--   Let $f$ be the value function of a chain of $K$ gadgets, with joints $z_j$, gates $a_j, b_j$, interior blocks $I_j$ and corners $c_j, w_j$ as in Lemma 4.5 of the paper. Then these data form an abstract chain for the digraph $D_f$. In particular, for every $j < K$:
--
--   1. the only arcs into the piece $M_j$ from outside are $z_j \to a_j$ and $z_{j+1} \to b_j$;
--   2. the only arcs out of $M_j$ are $a_j \to z_{j+1}$ and $b_j \to z_j$;
--   3. the only arcs into the block $I_j$ from outside are $a_j \to w_j$ and $b_j \to c_j$;
--   4. the only arcs out of $I_j$ are $c_j \to a_j$ and $w_j \to b_j$.
--
--   All later results about paths in a chain are proved from these conditions alone.
--
--   **Formalization Note** The conclusion is `IsChain (Arc f) P.toData`, which also records the disjointness and covering facts listed above.
-- source:
--   "The longest properly coloured path in the union of two Hamiltonian paths has logarithmic order", draft paper, 2026 (unpublished; no public link yet), p. 7, Corollary 4.6 (Ports)

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
open RhoMin
variable {f : ℕ → ℕ} {P : Pieces}

theorem RhoMin.isChain_of_fits (hF : Fits f P) : IsChain (Arc f) P.toData := by sorry
