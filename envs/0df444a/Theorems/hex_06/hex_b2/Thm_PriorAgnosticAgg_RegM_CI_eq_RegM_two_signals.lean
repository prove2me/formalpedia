-- Prove2me | Theorems.hex_06.hex_b2.Thm_PriorAgnosticAgg_RegM_CI_eq_RegM_two_signals
-- name    : PriorAgnosticAgg.RegM_CI_eq_RegM_two_signals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:33:30.130286+00:00
-- url     : https://prove2.me/theorems/06b241af-cb0d-59fa-8f9d-82448d822d88
-- title:
--   Known-marginal Lemma 3.3, class form: binary signals are worst case for prior-mean aggregators
-- statement:
--   **Lemma 3.3 for the known-marginal setting, class form.** Let $F:[0,1]\times[0,1]^2\to[0,1]$ be such that for every $\mu\in[0,1]$, $F(\mu,\cdot,\cdot)$ is a Borel-measurable aggregation function. Consider the marginal-aware aggregator that reads off the prior mean $\mu=\int x\,dP_1(x)$ from expert 1's marginal forecast distribution (Bayes plausibility) and then applies $F(\mu,\cdot,\cdot)$, as the generalized log-odds aggregator of Definition 5.2 does. Its worst-case regret over all conditionally independent structures, with every binary state space and arbitrary signal spaces, equals its worst-case regret over those in which each expert's signal takes at most two values:
--   $$
--   \mathrm{RegM}_{\Pi^{CI}}\big[F(\textstyle\int x\,dP_1)\big]=\mathrm{RegM}_{\Pi^{CI}\cap\{|\mathrm{supp}\,\pi_i|\le2\}}\big[F(\textstyle\int x\,dP_1)\big].
--   $$
--
--   This is the binary-signal reduction that the analysis of Proposition 5.3 (p. 23) relies on, stated over all state spaces at once: the worst-case regret of a prior-mean-based aggregator with known marginals is attained on binary-signal structures.
--
--   **Formalization Note** `RegM g P` is the supremum in `EReal` of `regret (g P₁ P₂) I` over instances satisfying `P`; here `g P₁ P₂ = F (∫ x ∂P₁)`.
-- source:
--   arXiv:2604.24517v2, Lemma 3.3 (p. 10), Definition 5.2 and Proposition 5.3 (pp. 22-23)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem RegM_CI_eq_RegM_two_signals (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ∀ μ ∈ Set.Icc (0:ℝ) 1, IsAggFn (F μ)) (hFm : ∀ μ, Measurable (Function.uncurry (F μ))) :
    RegM.{u} (fun P₁ _ => F (∫ x, x ∂P₁)) Instance.IsCI
      = RegM.{u} (fun P₁ _ => F (∫ x, x ∂P₁)) (fun I => I.IsCI ∧ I.TwoSignals) := by sorry
end PriorAgnosticAgg
