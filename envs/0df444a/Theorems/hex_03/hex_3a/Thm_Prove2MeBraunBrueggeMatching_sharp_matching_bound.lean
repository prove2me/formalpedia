-- Prove2me | Theorems.hex_03.hex_3a.Thm_Prove2MeBraunBrueggeMatching_sharp_matching_bound
-- name    : Prove2MeBraunBrueggeMatching.sharp_matching_bound
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:39:03.626353+00:00
-- url     : https://prove2.me/theorems/033a2667-495b-5aba-8544-d12e46b74c0e
-- title:
--   Bound and equality at the exact maximum matching size
-- statement:
--   For every connected simple graph of order n≥3 whose maximum matching has m edges, the number of facets is at least 2^(n−m)+2^m−2, with equality exactly at the complete bipartite graph with part sizes m and n−m. [Original source](https://cs.uwaterloo.ca/journals/JIS/VOL26/Braun/braun6.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/braun-bruegge-minimum-facets/FIXED-MATCHING.md)
-- source:
--   Braun and Bruegge, Facets of Symmetric Edge Polytopes for Graphs with Few Edges, refinement of Conjecture 2(3)–(4), https://cs.uwaterloo.ca/journals/JIS/VOL26/Braun/braun6.pdf

import Definitions.hex_fe.hex_fb.Def_Prove2MeBraunBrueggeMatching

open Prove2MeBraunBrueggeMatching

open scoped BigOperators

theorem Prove2MeBraunBrueggeMatching.sharp_matching_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (_hG : G.Connected)
    (_hn : 3 ≤ Fintype.card V) :
    let n := Fintype.card V
    let m := matchingNumber G
    let bound := 2^(n-m)+2^m-2
    bound ≤ facetCount G ∧ (bound = facetCount G ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin m) (Fin (n-m)))) := by sorry
