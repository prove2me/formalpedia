-- Prove2me | Theorems.hex_02.hex_45.Thm_PriorAgnosticAgg_known01_CI_lower_bound
-- name    : PriorAgnosticAgg.known01_CI_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:38:42.093517+00:00
-- url     : https://prove2.me/theorems/024551ff-6665-5848-9d2b-f48c8404ac1f
-- title:
--   Known-$\{0,1\}$ benchmark: $\inf_f \mathrm{Reg}\ge(5\sqrt5-11)/8$ (Arieli et al.)
-- statement:
--   This is the lower bound of Arieli et al. (2018) for robust forecast aggregation with a **known binary state space** $\{0,1\}$, which the paper uses as its known-state benchmark (Section 1, p. 2, and Related Work, p. 3).
--
--   Consider two experts with conditionally independent signals about a state $\theta\in\{0,1\}$ (that is, the state space is fixed to $\theta_1=0$, $\theta_2=1$). For every aggregation function $f:\mathbb R^2\to\mathbb R$,
--   $$
--   \mathrm{Reg}_{\Pi^{CI}_{\{0,1\}}}[f]\;=\;\sup_{I\in\Pi^{CI},\ \Theta_I=\{0,1\}}\ \mathbb E_I\big[(f(x_1,x_2)-\mathbb E[\theta\mid s_1,s_2])^2\big]\;\ge\;\frac{5\sqrt5-11}{8}\approx0.0225 .
--   $$
--
--   The paper contrasts this value with its lower bound $31/1326\approx0.0234$ for the unknown-state problem (Theorem 3.4): the gap between the two bounds is the strict separation between the known-state and the unknown-state problems. The same constant reappears in Theorem 5.1 (known marginals) and Corollary 4.1 (Blackwell-ordered structures).
--
--   **Formalization Note** `Reg f P` is the supremum, in `EReal`, of the regret over instances satisfying `P`. The class here is conditionally independent instances (`IsCI`) with states `θ₁ = 0`, `θ₂ = 1`. No regularity is assumed on $f$.
-- source:
--   arXiv:2604.24517v2, Section 1, p. 2 ("under the setting with a known binary state space {0,1}, Arieli et al. (2018) have established a regret lower bound of (5√5−11)/8 ≈ 0.0225") and Section 1.2, p. 3; originally Arieli, Babichenko, Smorodinsky (2018), Robust forecast aggregation, PNAS 115(52).

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u
namespace PriorAgnosticAgg
open MeasureTheory
theorem known01_CI_lower_bound (f : ℝ → ℝ → ℝ) :
    (((5 * Real.sqrt 5 - 11) / 8 : ℝ) : EReal)
      ≤ Reg.{u} f (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
