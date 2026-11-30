-- Prove2me | Theorems.hex_04.hex_fc.Thm_ChenCapacityTerminals_Exact_Oracle_block_joint_network_projection
-- name    : ChenCapacityTerminals.Exact.Oracle.block_joint_network_projection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:24:40.436449+00:00
-- url     : https://prove2.me/theorems/04fc11dd-8e81-5867-b1e4-dd61ec7d7b2a
-- title:
--   Joint network of a block: cuts add up and minimum cuts project to every component
-- statement:
--   This is the joint-network step for a whole block of oracle queries in Section 4 of the source (resource-bound paragraph): "Give its networks disjoint copies of all vertices and arcs, then identify only their sources with one another and their sinks with one another. A feasible joint cut is a tuple of component cuts and its value is their sum. Consequently every minimum-cut partition projects to an individual minimum cut in every component, including tied components."
--
--   Let $G_1,\dots,G_k$ be valid directed networks, each containing a common source $s$ and sink $t$, whose vertex sets pairwise meet exactly in $\{s,t\}$:
--   $$
--   V(G_i)\cap V(G_j)=\{s,t\}\qquad(i\ne j).
--   $$
--   Let $U$ be the joint network with vertex set $\{s,t\}\cup\bigcup_i V(G_i)$ and arc list the concatenation of the arc lists of $G_1,\dots,G_k$. Then:
--   1. for every vertex set $X$, the joint cut splits as
--   $$
--   f_U(X)=\sum_{i=1}^{k} f_{G_i}\bigl(X\cap V(G_i)\bigr);
--   $$
--   2. if $X$ is a minimum $s$-$t$ sink side of $U$, then for every $i$ the projection $X\cap V(G_i)$ is a minimum $s$-$t$ sink side of $G_i$.
--
--   So a single maximum-flow call on the joint network answers every query of the block exactly, including components whose minimum cut is tied.
--
--   **Formalization Note.** $U$ is the right fold of the components over the base network $(\{s,t\},\emptyset)$, sink sides and optimality are `PairSide` and `OptimalPair`, and $f$ is the mission's `cut`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, resource-bound paragraph: 'identify only their sources with one another and their sinks with one another. A feasible joint cut is a tuple of component cuts and its value is their sum. Consequently every minimum-cut partition projects to an individual minimum cut in every component, including tied components.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem block_joint_network_projection (s t : ℕ) (Gs : List Network)
    (hV : ∀ G ∈ Gs, G.Valid)
    (hst : ∀ G ∈ Gs, s ∈ G.vertices ∧ t ∈ G.vertices)
    (hdisj : Gs.Pairwise fun G G' => G.vertices ∩ G'.vertices = {s, t}) :
    -- the joint network of a whole block: disjoint copies glued only at s and at t
    let U : Network := Gs.foldr (fun G U => ⟨G.vertices ∪ U.vertices, G.arcs ++ U.arcs⟩) ⟨{s, t}, []⟩
    -- a joint cut is the tuple of its component cuts, and its value is their sum ...
    (∀ X : Finset ℕ, cut U X = (Gs.map fun G => cut G (X ∩ G.vertices)).sum) ∧
    -- ... so every minimum joint s-t cut projects to a minimum s-t cut in every component
    (∀ X : Finset ℕ, OptimalPair U s t X → ∀ G ∈ Gs, OptimalPair G s t (X ∩ G.vertices)) := by sorry

end ChenCapacityTerminals.Exact.Oracle
