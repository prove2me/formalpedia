-- Prove2me | Theorems.hex_20.hex_ec.Thm_StationaryBipMatching_rule_policy_admissible
-- name    : StationaryBipMatching.rule_policy_admissible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:46:08.615453+00:00
-- url     : https://prove2.me/theorems/20ec687c-0fa5-56a4-b01d-240d65c02273
-- title:
--   Rule-induced matching policies are admissible
-- statement:
--   Let $M$ be an instance of online stationary bipartite matching and let $R$ be an online matching rule: at the arrival of an online node of type $j$, it receives the list $L$ of available offline nodes (identity and type, in arrival order) and a stream $u\in\mathbb R^{\mathbb N}$ of uniform numbers, and names the offline node to match (or none).
--
--   If, for every arriving type $j$, every list $L$ and every possible answer $o$, the set $\{u : R(j,L,u)=o\}$ is measurable, then the policy $\pi_R$ induced by running $R$ chronologically on the seed space is admissible: every matching time is measurable, the event that a pair is matched by time $t$ is determined (up to a null set) by the history observed up to time $t$, and almost every sample path is feasible (each online node is matched only at its arrival, only to a present unmatched offline node, and no node is matched twice).
--
--   This is the non-anticipation statement shared by every algorithm of the paper (Algorithms 1, 2 and 3), which are all of this form.
--
--   **Formalization Note** The rule receives the per-node coins of the listed offline nodes and then fresh coins of the arrival, exactly as in `rulePolicy`; measurability of the decision sets is the only hypothesis.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, arXiv:2411.08218v1, Section 1 (p. 2-3, online decisions are made at arrival from the observed history) and Algorithms 1-3 (pp. 6, 13, 43); admissibility as in the published DynStochMatching.Reward model.

import Definitions.hex_c5.hex_8f.Def_StationaryBipMatching_OnlineRule

open MeasureTheory
open scoped ENNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- The policy induced by an online rule is admissible as soon as each decision is a measurable
function of the uniforms. -/
theorem rule_policy_admissible {m k : ℕ} (M : Market m k) (R : Rule m k)
    (hR : ∀ (j : Fin k) (L : List (ℕ × Fin m)) (o : Option ℕ), MeasurableSet {u : ℕ → ℝ | R j L u = o}) :
    admissible M.toInstance (rulePolicy M R) := by sorry

end StationaryBipMatching
