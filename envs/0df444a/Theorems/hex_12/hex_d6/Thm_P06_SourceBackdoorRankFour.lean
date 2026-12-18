-- Prove2me | Theorems.hex_12.hex_d6.Thm_P06_SourceBackdoorRankFour
-- name    : P06_SourceBackdoorRankFour
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T08:44:23.470607+00:00
-- url     : https://prove2.me/theorems/12d6951c-1cfa-5e17-918d-da7989510352
-- title:
--   Source-preserving two-occurrence backdoors are exactly rank-four hitting sets for width-three CNF
-- statement:
--   Let a CNF be a finite source-indexed family of finite sets of signed literals, and simplify under every assignment to a chosen finite variable set B by deleting satisfied clauses and removing assigned literals from survivors. Identical residual clauses retain their separate source indices. For a variable x and three distinct source clauses containing x, form a hyperedge consisting of x and every other variable occurring with both signs across the three clauses. Then every residual variable occurs in at most two source clauses under every assignment to B if and only if B hits every such hyperedge. Whenever each of the three clauses has width at most three, its hyperedge has at most four variables. The theorem does not identify identical residual clauses, perform subsumption or unit propagation, or formalize a search algorithm or a coNP-hardness theorem.
-- source:
--   P06 research archive, 2026-12-01, source-preserving strong two-occurrence backdoor characterization; no originality claim.

import Definitions.hex_53.hex_2a.Def_P06_SourceBackdoorModel

theorem P06_SourceBackdoorRankFour {α : Type} [DecidableEq α] {n : ℕ}
    (B : Finset α) (C : Fin n → Finset (SourcePreserving.Literal α)) :
    (SourcePreserving.strongDoubleOccurrence B C ↔
      SourcePreserving.hitsEverySourceEdge B C) ∧
    (∀ (x : α) (i j k : Fin n),
      (C i).card ≤ 3 → (C j).card ≤ 3 → (C k).card ≤ 3 →
      SourcePreserving.containsVariable x (C i) →
      SourcePreserving.containsVariable x (C j) →
      SourcePreserving.containsVariable x (C k) →
      (SourcePreserving.sourceEdge x (C i ∪ C j ∪ C k)).card ≤ 4) := by sorry
