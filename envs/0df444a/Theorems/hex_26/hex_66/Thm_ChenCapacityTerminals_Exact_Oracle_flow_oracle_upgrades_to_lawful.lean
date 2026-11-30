-- Prove2me | Theorems.hex_26.hex_66.Thm_ChenCapacityTerminals_Exact_Oracle_flow_oracle_upgrades_to_lawful
-- name    : ChenCapacityTerminals.Exact.Oracle.flow_oracle_upgrades_to_lawful
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:10:00.369324+00:00
-- url     : https://prove2.me/theorems/26665897-e979-56ba-ab9b-62e9b39d2452
-- title:
--   Section 4.1: a flow-returning maximum-flow oracle upgrades to a lawful exact oracle by residual reachability
-- statement:
--   This formalizes the model remark of Section 4.1 of the source in terms of the mission's exact oracle interface: "A maximum-flow oracle returning a flow yields such a partition by residual reachability. A scalar value alone would not suffice."
--
--   Let $F$ be a map that assigns to every valid fixed-pair query $Q=(H,s,t)$ a list of arc flows $x=F(Q)$ satisfying:
--   1. one entry per arc record;
--   2. $0\le x_i\le c_i$;
--   3. conservation at every vertex other than $s$ and $t$;
--   4. maximality: the divergence of $x$ at $s$ equals $f_H(X)$ for some $s$-$t$ sink side $X$.
--
--   Then there is a lawful exact oracle $O$ with the same flows, $O(Q)$ having flow $F(Q)$ for every query. Lawful means that on every valid query it returns a correct flow together with a sink side $Z$ forming a flow-cut answer.
--
--   So an oracle that returns only maximum flows can be upgraded, by residual reachability, to the cut-returning oracle used by the algorithm.
--
--   **Formalization Note.** Queries and answers are the mission's `ExactQuery` and `ExactAnswer`, lawfulness is `LawfulExactOracle`, and flow-cut answers are `FlowCutAnswer`. The upgraded oracle returns, on valid queries, the residual-unreachable set from the platform theorem `ChenCapacityTerminals.Exact.Oracle.residual_flow_cut_answer`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1 'Counting full-size oracle calls', second paragraph: 'A maximum-flow oracle returning a flow yields such a partition by residual reachability. A scalar value alone would not suffice.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem flow_oracle_upgrades_to_lawful (F : ExactQuery → List ℝ)
    -- F returns, on every valid query, a maximum flow indexed by arc positions
    (hF : ∀ Q : ExactQuery, Q.Valid →
      (F Q).length = Q.graph.arcs.length ∧
      (∀ i < Q.graph.arcs.length,
        0 ≤ (F Q).getD i 0 ∧ (F Q).getD i 0 ≤ Q.graph.arcs[i]!.capacity) ∧
      (∀ v ∈ Q.graph.vertices, v ≠ Q.source → v ≠ Q.sink →
        divergence Q.graph (fun i => (F Q).getD i 0) v = 0) ∧
      ∃ X, PairSide Q.graph Q.source Q.sink X ∧
        divergence Q.graph (fun i => (F Q).getD i 0) Q.source = cut Q.graph X) :
    -- then attaching the residual-reachability shore gives a lawful exact oracle with the same flows
    ∃ O : ExactQuery → ExactAnswer, LawfulExactOracle O ∧ ∀ Q, (O Q).flow = F Q := by sorry

end ChenCapacityTerminals.Exact.Oracle
