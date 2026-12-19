-- Prove2me | Theorems.hex_36.hex_e5.Thm_PriorAgnosticAgg_known01_CI_BO_lower_bound
-- name    : PriorAgnosticAgg.known01_CI_BO_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:44:00.015968+00:00
-- url     : https://prove2.me/theorems/36e52a00-4500-5e57-b6ce-1cead37c1ebc
-- title:
--   Arieli's $(5\sqrt5-11)/8$ already on $\Pi^{CI}\cap\Pi^{BO}$ with states $\{0,1\}$
-- statement:
--   This is a strengthening of the known-$\{0,1\}$ benchmark lower bound of Arieli et al. (2018), quoted in the paper on p. 2 and p. 3: the same constant is forced already on information structures that are **both** conditionally independent and Blackwell-ordered.
--
--   For every aggregation function $f:\mathbb R^2\to\mathbb R$,
--   $$
--   \sup\Big\{\ \mathbb E_I\big[(f(x_1,x_2)-\mathbb E[\theta\mid s_1,s_2])^2\big]\ :\ I\in\Pi^{CI}\cap\Pi^{BO},\ \Theta_I=\{0,1\}\Big\}\ \ge\ \frac{5\sqrt5-11}{8}\approx0.0225 .
--   $$
--
--   Because the class is contained in each of $\Pi^{CI}_{\{0,1\}}$ (known states, conditionally independent) and $\Pi^{BO}_{\{0,1\}}$ (known states, Blackwell-ordered), this implies the known-$\{0,1\}$ CI bound and the lower half of Corollary 4.1 at once. The paper shows that $(5\sqrt5-11)/8$ is exactly the minimax value for $\Pi^{BO}$ (Corollary 4.1), so the bound is tight for this intersection class as well: the precision-weighted aggregator attains it.
--
--   **Formalization Note** The class is `IsCI ∧ IsBlackwellOrdered ∧ θ₁ = 0 ∧ θ₂ = 1`; `Reg` is a supremum in `EReal`. No regularity is assumed on $f$.
-- source:
--   arXiv:2604.24517v2, Section 1, p. 2, Section 1.2, p. 3 (Arieli et al. 2018 lower bound (5√5−11)/8 for known {0,1}) and Corollary 4.1, p. 17; Arieli, Babichenko, Smorodinsky (2018), Robust forecast aggregation, PNAS 115(52)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem known01_CI_BO_lower_bound (f : ℝ → ℝ → ℝ) :
    (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.IsCI ∧ I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
