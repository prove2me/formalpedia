-- Prove2me | Theorems.hex_1a.hex_e3.Thm_PriorAgnosticAgg_known01_general_minimax_marginals
-- name    : PriorAgnosticAgg.known01_general_minimax_marginals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:11:16.972732+00:00
-- url     : https://prove2.me/theorems/1ae39c28-54eb-5e7b-819c-7b3f4baa1e0c
-- title:
--   Known states and known marginals, general structures: minimax regret still $\tfrac14$
-- statement:
--   **Known states and known marginals do not help for general structures: the minimax regret is still $\tfrac14$.** Restrict the state space to $\Theta=\{0,1\}$, allow arbitrary (possibly correlated) information structures, and let the aggregator know both experts' marginal forecast distributions $P_1^{\pi},P_2^{\pi}$. Then:
--
--   1. for every marginal-aware rule $g$, mapping $(P_1,P_2)$ to a function $g(P_1,P_2):\mathbb R^2\to\mathbb R$, already on structures in which each expert's signal takes at most two values,
--   $$\sup\Big\{\mathrm{regret}\big(g(P_1^{\pi},P_2^{\pi}),I\big)\ :\ \Theta_I=\{0,1\},\ |\mathrm{supp}\,\pi_i|\le2\Big\}\ \ge\ \frac14;$$
--   2. the constant rule $f\equiv\tfrac12$ attains it: $\sup_{I:\ \Theta_I=\{0,1\}}\mathrm{regret}(\tfrac12,I)=\frac14$.
--
--   Proposition 5.4 (p. 24) shows that, with an unknown state space, knowing the marginals leaves the minimax regret for general structures at $\tfrac14$. The paper also notes (p. 4) that for conditionally independent structures with known states $\{0,1\}$, the marginals make aggregation trivial. This theorem shows that the triviality depends on conditional independence: for general structures, the value $\tfrac14$ persists even when both the states and the marginals are known.
--
--   **Formalization Note** `RegM g P` is the supremum in `EReal` of `regret (g P₁ P₂) I` over instances satisfying `P`; `g : MarginalAgg` is unrestricted.
-- source:
--   arXiv:2604.24517v2, Proposition 5.4 and its proof (p. 24), Table 7; Section 1, p. 4 (known {0,1} CI with known marginals is trivial)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem known01_general_minimax_marginals :
    (∀ g : MarginalAgg, ((1 / 4 : ℝ) : EReal)
        ≤ RegM.{u} g (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1 ∧ I.TwoSignals)) ∧
      RegM.{u} (fun _ _ _ _ => (1:ℝ) / 2) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
