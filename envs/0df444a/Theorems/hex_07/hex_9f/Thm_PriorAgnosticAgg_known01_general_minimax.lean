-- Prove2me | Theorems.hex_07.hex_9f.Thm_PriorAgnosticAgg_known01_general_minimax
-- name    : PriorAgnosticAgg.known01_general_minimax
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:00:09.796489+00:00
-- url     : https://prove2.me/theorems/079f969e-91bd-5bbd-9219-a433807dfe21
-- title:
--   Known-$\{0,1\}$ general structures: minimax regret $\tfrac14$, attained by $f\equiv\tfrac12$
-- statement:
--   **Known-$\{0,1\}$ version of Corollary 4.2: the minimax regret over general structures is $\tfrac14$.** Restrict the state space to $\Theta=\{0,1\}$ and allow arbitrary (possibly correlated) information structures. Then:
--
--   1. for every function $f:\mathbb R^2\to\mathbb R$, already on structures in which each expert's signal takes at most two values,
--   $$\sup\Big\{\mathbb E_I\big[(f(x_1,x_2)-\mathbb E[\theta\mid s_1,s_2])^2\big]\ :\ \Theta_I=\{0,1\},\ |\mathrm{supp}\,\pi_i|\le2\Big\}\ \ge\ \frac14;$$
--   2. the constant aggregator $f\equiv\tfrac12$ attains it:
--   $$\sup_{I:\ \Theta_I=\{0,1\}}\mathrm{regret}\big(\tfrac12,I\big)=\frac14 .$$
--
--   Corollary 4.2 (p. 19) establishes $\inf_f\mathrm{Reg}_\Pi[f]=\tfrac14$ for the unknown-state problem, with the lower bound coming from the classic binary-state hard instance (the paper cites Arieli et al. (2018) for the known-state lower bound, p. 3). This theorem records that the same value is the minimax regret of the known-$\{0,1\}$ problem itself, and that binary signals suffice for the lower bound. Not knowing the state space thus costs nothing for general structures.
--
--   **Formalization Note** `Reg f P` is the supremum in `EReal` of the regret over instances satisfying `P`; the classes are `θ₁ = 0 ∧ θ₂ = 1 ∧ TwoSignals` (lower bound) and `θ₁ = 0 ∧ θ₂ = 1` (value of $f\equiv\frac12$).
-- source:
--   arXiv:2604.24517v2, Corollary 4.2 and its proof (p. 19), Table 7 (p. 24); p. 3 (known-state lower bound attributed to Arieli et al. 2018)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem known01_general_minimax :
    (∀ f : ℝ → ℝ → ℝ, ((1 / 4 : ℝ) : EReal)
        ≤ Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1 ∧ I.TwoSignals)) ∧
      Reg.{u} (fun _ _ => (1:ℝ) / 2) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
