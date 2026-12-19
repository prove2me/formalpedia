-- Prove2me | Theorems.hex_1a.hex_db.Thm_PriorAgnosticAgg_known01_BO_minimax
-- name    : PriorAgnosticAgg.known01_BO_minimax
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:10:11.822158+00:00
-- url     : https://prove2.me/theorems/1adba24f-2cbc-5c05-acee-54338dad3cf1
-- title:
--   Known-$\{0,1\}$ Blackwell-ordered minimax regret $(5\sqrt5-11)/8$, attained by $f_{pre}$
-- statement:
--   **Known-$\{0,1\}$ Blackwell-ordered minimax regret (Arieli et al. 2018, Theorem 1).** Restrict the state space to $\Theta=\{0,1\}$ and consider Blackwell-ordered information structures (one expert's signal is sufficient for the pair). Write $c=\frac{5\sqrt5-11}{8}\approx0.0225$. Then:
--
--   1. for every function $f:\mathbb R^2\to\mathbb R$,
--   $$\sup_{I\in\Pi^{BO},\ \Theta_I=\{0,1\}}\mathrm{regret}_f(I)\ \ge\ c;$$
--   2. the precision-weighted average scheme $f_{pre}$ (Corollary 4.1, p. 17) attains it:
--   $$\sup_{I\in\Pi^{BO},\ \Theta_I=\{0,1\}}\mathrm{regret}_{f_{pre}}(I)=c;$$
--   3. the same value is attained on the smaller class of structures that are also conditionally independent:
--   $$\sup_{I\in\Pi^{CI}\cap\Pi^{BO},\ \Theta_I=\{0,1\}}\mathrm{regret}_{f_{pre}}(I)=c.$$
--
--   The paper's proof of Corollary 4.1 imports this known-state result from Arieli et al. (2018) and observes that the unknown-state problem has the same value. Here the known-state statement is derived from the platform's unknown-state upper bound for $f_{pre}$ and the CI$\cap$BO lower bound, so the two settings provably share the value $c$.
--
--   **Formalization Note** `Reg f P` is the supremum in `EReal` of the regret over instances satisfying `P`; `IsBlackwellOrdered` allows either expert to be the sufficient one; `fPre` is the platform definition of the precision-weighted scheme.
-- source:
--   arXiv:2604.24517v2, Corollary 4.1 and its proof (pp. 17-18), citing Arieli, Babichenko, Smorodinsky (2018), Robust forecast aggregation, PNAS 115(52), Theorem 1

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem known01_BO_minimax :
    (∀ f : ℝ → ℝ → ℝ, (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
        ≤ Reg.{u} f (fun I => I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)) ∧
      Reg.{u} fPre (fun I => I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)
        = (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) ∧
      Reg.{u} fPre (fun I => I.IsCI ∧ I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1)
        = (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
