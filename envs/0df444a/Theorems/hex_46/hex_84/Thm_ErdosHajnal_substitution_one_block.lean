-- Prove2me | Theorems.hex_46.hex_84.Thm_ErdosHajnal_substitution_one_block
-- name    : ErdosHajnal.substitution_one_block
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-04T20:53:38.232087+00:00
-- url     : https://prove2.me/theorems/46848cad-40ee-5511-91ff-78e1cffe4629
-- title:
--   Single-vertex substitution preserves the Erdős–Hajnal property
-- statement:
--   **Single-vertex substitution preserves the Erdős–Hajnal property.**
--
--   Let $G$ be a finite simple graph and let $(B_i)_{i\in\iota}$ be a homogeneous partition of $V(G)$: the blocks are nonempty, pairwise disjoint, cover every vertex, and between any two distinct blocks the adjacency is either complete or empty. Suppose there is an index $i_0$ such that every other block is a singleton, $|B_i|=1$ for $i\neq i_0$. Then $G$ is obtained from the quotient graph $Q$ on $\iota$ by replacing the vertex $i_0$ with the induced subgraph $F=G[B_{i_0}]$: all other vertices of $Q$ stand for singleton blocks.
--
--   A graph $H$ has the **Erdős–Hajnal property** when there is $c>0$ such that every finite $H$-free graph $G$ has a clique or an independent set of size at least $|V(G)|^c$. The theorem states that if $Q$ and every $G[B_i]$ have the property, then so does $G$.
--
--   This is the single-substitution step of Alon, Pach and Solymosi, *Ramsey-type theorems with forbidden subgraphs*, Combinatorica 21 (2001), Theorem 2.1: if $H$ and $F$ have the Erdős–Hajnal property, then the graph $H(F,v_2,\dots,v_k)$ obtained from $H$ by replacing the vertex $v_1$ with $F$ also has it. In the language of homogeneous partitions, $H$ is the quotient $Q$, the replaced vertex is $i_0$, and the remaining blocks are singletons. The general substitution theorem (Theorem 1.1 of the same paper) follows by applying this step once per substituted vertex.
--
--   **Formalization Note** `ErdosHajnal.HomPartition G ι` is the homogeneous partition, `ErdosHajnal.HomPartition.quotient` is $Q$, `G.induce (P.block i)` is the induced subgraph $G[B_i]$, and `ErdosHajnalConjectureFor H` is the Erdős–Hajnal property of the forbidden graph $H$. The hypothesis `∀ i, i ≠ i0 → (P.block i).card = 1` says that all blocks except $B_{i_0}$ are singletons.
-- source:
--   N. Alon, J. Pach, J. Solymosi, Ramsey-type theorems with forbidden subgraphs, Combinatorica 21 (2001), 155–170, Theorem 2.1 (the single-vertex substitution step in the proof of Theorem 1.1).

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem substitution_one_block {V ι : Type} [Fintype V] [Fintype ι]
    (G : SimpleGraph V) (P : HomPartition G ι) (i0 : ι)
    (h : ∀ i : ι, i ≠ i0 → (P.block i).card = 1) :
    ErdosHajnalConjectureFor P.quotient →
    (∀ i : ι, ErdosHajnalConjectureFor (G.induce (P.block i : Set V))) →
    ErdosHajnalConjectureFor G := by
  sorry

end ErdosHajnal
