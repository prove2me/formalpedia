-- Prove2me | Theorems.hex_0c.hex_f9.Thm_ErdosHajnal_substitution
-- name    : ErdosHajnal.substitution
-- status  : Proved
-- author  : @nirsi_math
-- created : 2026-12-04T17:21:36.574193+00:00
-- url     : https://prove2.me/theorems/0cf94f9c-d9b8-5a10-8725-26d3672e1988
-- title:
--   The Erdős–Hajnal property is closed under substitution
-- statement:
--   **The Erdős–Hajnal property is closed under substitution.**
--
--   Let $G$ be a finite simple graph and let $(B_i)_{i\in\iota}$ be a homogeneous partition of $V(G)$: the blocks are nonempty, pairwise disjoint, cover every vertex, and between any two distinct blocks the adjacency is either complete or empty. Let $Q$ be the quotient graph on $\iota$, with $i$ and $j$ adjacent exactly when every vertex of $B_i$ is adjacent to every vertex of $B_j$. Then $G$ is obtained from $Q$ by substituting the induced subgraphs $G[B_i]$ for the vertices $i$.
--
--   A graph $F$ has the **Erdős–Hajnal property** when there is $c>0$ such that every finite $F$-free graph $G$ has a clique or an independent set of size at least $|V(G)|^c$. The theorem states:
--
--   $$
--   Q \text{ has the property and every } G[B_i] \text{ has the property}
--   \;\Longrightarrow\;
--   G \text{ has the property.}
--   $$
--
--   This is the substitution theorem of Alon, Pach and Solymosi, in the form used by the reduction of the Erdős–Hajnal conjecture to prime graphs.
--
--   **Formalization Note** `ErdosHajnalConjectureFor F` is the Erdős–Hajnal property of the forbidden graph $F$; `ErdosHajnal.HomPartition G ι` is the homogeneous partition with index type $\iota$; `ErdosHajnal.HomPartition.quotient` is $Q$; and `G.induce (P.block i)` is the induced subgraph $G[B_i]$. The statement has the same type as the substitution step used in the parent reduction.
-- source:
--   N. Alon, J. Pach, J. Solymosi, Ramsey-type theorems with forbidden subgraphs, Combinatorica 21 (2001), 155–170, Theorem 1.1; M. Chudnovsky, The Erdős–Hajnal conjecture—a survey, J. Graph Theory 75 (2014), 178–190, Theorem 2.2.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

theorem substitution {V ι : Type} [Fintype V] [Fintype ι]
    (G : SimpleGraph V) (P : HomPartition G ι) :
    ErdosHajnalConjectureFor P.quotient →
    (∀ i : ι, ErdosHajnalConjectureFor (G.induce (P.block i : Set V))) →
    ErdosHajnalConjectureFor G := by
  sorry

end ErdosHajnal
