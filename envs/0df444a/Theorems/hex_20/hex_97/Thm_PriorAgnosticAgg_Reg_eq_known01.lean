-- Prove2me | Theorems.hex_20.hex_97.Thm_PriorAgnosticAgg_Reg_eq_known01
-- name    : PriorAgnosticAgg.Reg_eq_known01
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:05:58.355836+00:00
-- url     : https://prove2.me/theorems/20976387-8dc7-5f0d-99c2-c2b29386d0da
-- title:
--   Unknown states do not hurt: $\mathrm{Reg}$ equals the known-$\{0,1\}$ value (general and Blackwell-ordered)
-- statement:
--   For every Borel measurable aggregation function $f:[0,1]^2\to[0,1]$:
--   1. over **general** information structures, $f$ has the same worst-case regret whether the state space is unknown or known to be $\{0,1\}$:
--   $$\sup_{\Theta,\pi}L(f\mid\Theta,\pi)=\sup_{\pi}L(f\mid\{0,1\},\pi);$$
--   2. over **Blackwell-ordered** information structures, likewise:
--   $$\mathrm{Reg}_{\Pi_{BO}}[f]=\sup_{\pi\in\Pi_{BO}}L(f\mid\{0,1\},\pi).$$
--
--   This is the statement "not knowing the state values does not hurt the worst-case aggregation performance" (Section 1.1 for Blackwell-ordered structures; Corollaries 4.1 and 4.2; the Blackwell-ordered and General columns of Table 1). It holds aggregator by aggregator, not only for the minimax value. In particular the minimax regrets $\frac{5\sqrt5-11}{8}$ (Blackwell-ordered) and $\frac14$ (general) coincide in the two settings.
--
--   **Formalization Note** Worst-case regret is `Reg f P` (a supremum in `EReal`) over all instances satisfying the class predicate `P`; the known-state classes add $\theta_1=0$ and $\theta_2=1$ to the predicate.
-- source:
--   arXiv:2604.24517v2, Section 1.1 (p. 3, 'not knowing the state values does not hurt'), Corollaries 4.1 and 4.2 (pp. 17-19), Table 1

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses

universe u

namespace PriorAgnosticAgg
theorem Reg_eq_known01 (f : ℝ → ℝ → ℝ) (hf : IsAggFn f) (hfm : Measurable (Function.uncurry f)) :
    Reg.{u} f (fun _ => True) = Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    Reg.{u} f Instance.IsBlackwellOrdered =
      Reg.{u} f (fun I => I.IsBlackwellOrdered ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
