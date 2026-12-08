-- Prove2me | Theorems.hex_11.hex_10.Thm_Prove2MeBraunBrueggeMinimum_minimum_and_equality
-- name    : Prove2MeBraunBrueggeMinimum.minimum_and_equality
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:39:12.256476+00:00
-- url     : https://prove2.me/theorems/11101828-fde4-5802-a4fd-ec75db0ded1e
-- title:
--   Both lower bounds and the unique graph attaining equality
-- statement:
--   For every connected simple graph of order n≥2, the number of facets is at least 2 to the floor of n/2 plus 2 to the ceiling of n/2 minus two. Equality is equivalent to graph isomorphism with the balanced complete bipartite graph. [Original source](https://cs.uwaterloo.ca/journals/JIS/VOL26/Braun/braun6.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/braun-bruegge-minimum-facets/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/braun-bruegge-minimum-facets/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/braun-bruegge-minimum-facets/FORMALIZATION.md)
-- source:
--   Braun and Bruegge, Facets of Symmetric Edge Polytopes for Graphs with Few Edges, Conjecture 2(3)–(4), https://cs.uwaterloo.ca/journals/JIS/VOL26/Braun/braun6.pdf

import Definitions.hex_5a.hex_40.Def_Prove2MeBraunBrueggeMinimum

open Prove2MeBraunBrueggeMinimum

open scoped BigOperators

theorem Prove2MeBraunBrueggeMinimum.minimum_and_equality {V : Type*} [Fintype V] (G : SimpleGraph V) (_hG : G.Connected)
    (_hn : 2 ≤ Fintype.card V) :
    let n := Fintype.card V
    minimum n ≤ facetCount G ∧
      (minimum n = facetCount G ↔
        Nonempty (G ≃g completeBipartiteGraph (Fin (n/2)) (Fin ((n+1)/2)))) := by sorry
