-- Prove2me | Theorems.hex_45.hex_9f.Thm_RSGPaper_thm_6_1_socle
-- name    : RSGPaper.thm_6_1_socle
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-29T00:00:44.382445+00:00
-- url     : https://prove2.me/theorems/459f2a14-efbd-513f-abe5-f7be55c05155
-- title:
--   The displacement group is the unique minimal normal subgroup of a primitive witness group
-- statement:
--   Let $G$ be a connected finite graph with at least one edge and let $(s_a)$ be a full Riemannian system on $G$ whose witness group $H$ acts primitively on the vertices. Then the vertex displacement group
--   $$N=\langle s_xs_y : x,y\in V(G)\rangle$$
--   is a minimal nontrivial normal subgroup of $H$, and it is the only one.
--
--   This identifies $N$ with the socle of $H$ and opens the structural classification.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Theorem 6.1, first sentence (p. 12)

import Definitions.hex_c8.hex_d3.Def_rsg_paper_primitive

open RSGRecognition

namespace RSGPaper

theorem thm_6_1_socle {V : Type} [Finite V] (G : SimpleGraph V) (hconn : G.Connected)
    (hedge : G.edgeSet.Nonempty) (σ : Index G → GraphAut G) (hσ : IsPrimitiveSystem G σ) :
    IsMinimalNormalIn (displacementGroup (vertexLabel σ)) (witnessGroup G IndexKind.full σ) ∧
      ∀ M : Subgroup (Equiv.Perm V), IsMinimalNormalIn M (witnessGroup G IndexKind.full σ) →
        M = displacementGroup (vertexLabel σ) := by sorry

end RSGPaper
