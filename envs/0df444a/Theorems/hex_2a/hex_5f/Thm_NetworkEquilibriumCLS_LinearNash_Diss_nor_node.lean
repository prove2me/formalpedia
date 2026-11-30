-- Prove2me | Theorems.hex_2a.hex_5f.Thm_NetworkEquilibriumCLS_LinearNash_Diss_nor_node
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.nor_node
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:54:15.745917+00:00
-- url     : https://prove2.me/theorems/2a5f438a-5942-4a08-9d9c-a0619e71bbf7
-- title:
--   A NOR node of a local max-cut computes NOR
-- statement:
--   Let $w$ be a nonnegative weighted graph and let $b$ be a local maximum of the cut under single-vertex flips. Write $w_{gr}$ for the symmetric weight of $\{g,r\}$.
--
--   Let $g$ be a vertex with three distinct neighbours $a,a',t$ of equal weight
--   $$w_{ga}=w_{ga'}=w_{gt}=W,$$
--   and assume all other neighbours of $g$ together weigh less than $W$:
--   $$\sum_{r\notin\{a,a',t\}}w_{gr}<W.$$
--
--   Call a vertex *black* when it has the colour of $t$. Then
--   $$g\text{ is black}\iff a\text{ and }a'\text{ are both not black},$$
--   that is, $g$ computes $\mathrm{NOR}(a,a')$ relative to the constant $t$.
--
--   This is the behaviour of the NOR-nodes (nodes of Type III) in the graph that constitutes a Boolean circuit. Such a node has its two input edges and an edge to a black constant, all of the same weight $2^i$, and lighter edges to the gates it feeds (proof of the Constituting Theorem 3.3.1, pp.22–24). Together with the NOT-node behaviour, it is the basic step in the correctness of the "looks at / biases" subgraphs $G_f$ used by the Types 8–15 components of Theorem 4.4.2.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 3.3.1 (Constituting Theorem), edges (a) and Table 3.1, pp.22–24 (PDF pp.32–34)

import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
open Finset

theorem NetworkEquilibriumCLS.LinearNash.Diss.nor_node {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool)
    (hb : NetworkEquilibriumCLS.LinearNash.LocalMaxCut w b) (g a a' t : Fin n) (W : ℕ)
    (h1 : a ≠ a') (h2 : a ≠ t) (h3 : a' ≠ t)
    (ha : NetworkEquilibriumCLS.LinearNash.symW w g a = W) (ha' : NetworkEquilibriumCLS.LinearNash.symW w g a' = W)
    (ht : NetworkEquilibriumCLS.LinearNash.symW w g t = W)
    (hrest : ∑ r ∈ ({a, a', t} : Finset (Fin n))ᶜ, NetworkEquilibriumCLS.LinearNash.symW w g r < W) :
    (b g = b t ↔ (b a ≠ b t ∧ b a' ≠ b t)) := by sorry
