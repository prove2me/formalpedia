-- Prove2me | Theorems.hex_1b.hex_77.Thm_P06_SourceBackdoorRankFourSearch
-- name    : P06_SourceBackdoorRankFourSearch
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T09:43:49.763348+00:00
-- url     : https://prove2.me/theorems/1b77710a-8a5a-5247-90bc-008d48258205
-- title:
--   A bounded four-way search for source-preserving two-occurrence backdoors
-- statement:
--   For a finite source-indexed width-at-most-three CNF, build the finite hypergraph of triple-occurrence conflicts and branch on each vertex of one remaining edge, to depth k. The search tree accepts exactly when there exists a source-preserving strong two-occurrence backdoor of size at most k. Its number of nodes at depths 0 through k is at most 1+4+⋯+4^k, and there are no nodes below that depth; the conflict hypergraph has at most |V| n³ edges for n indexed clauses. Equal residual clauses retain their source identities, and no subsumption simplification is performed. The theorem establishes finite search-tree correctness and node counts, not a particular machine encoding or formal bit-complexity bound.
-- source:
--   P06 research archive, strong two-occurrence backdoors with source-preserving semantics; explicit bounded-search refinement; no originality claim.

import Definitions.hex_53.hex_32.Def_P06_SourceBackdoorSearchModel

theorem P06_SourceBackdoorRankFourSearch {α : Type} [Fintype α] [DecidableEq α]
    {n : ℕ} (C : Fin n → Finset (SourcePreserving.Literal α)) (k : ℕ)
    (hwidth : ∀ i, (C i).card ≤ 3) :
    (RankFourSearch.accepts (RankFourSearch.buildSearchTree k (SourcePreserving.sourceEdgeFamily C)) ↔
      ∃ B : Finset α, B.card ≤ k ∧ SourcePreserving.strongDoubleOccurrence B C) ∧
    (∑ d ∈ Finset.range (k + 1),
      RankFourSearch.nodesAtDepth (RankFourSearch.buildSearchTree k (SourcePreserving.sourceEdgeFamily C)) d) ≤
        RankFourSearch.nodeBound k ∧
    (∀ d, k < d →
      RankFourSearch.nodesAtDepth (RankFourSearch.buildSearchTree k (SourcePreserving.sourceEdgeFamily C)) d = 0) ∧
    (SourcePreserving.sourceEdgeFamily C).card ≤ Fintype.card α * n * n * n := by sorry
