-- Prove2me | Theorems.hex_1e.hex_4c.Thm_RobustTrust_bo_region_connected
-- name    : RobustTrust.bo_region_connected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:49:40.434487+00:00
-- url     : https://prove2.me/theorems/1e4c40d3-396c-5509-b1a8-84020375012c
-- title:
--   Trust regions of upward-closed menus are connected
-- statement:
--   Beliefs that trust an upward-closed menu form a connected set.
--
--   Let the decision problem be admissible with feasible payoff profiles $W$, and let $C\subseteq W$ be a nonempty, compact, convex menu of payoff profiles that is upward closed within $W$: if $w\in C$, $v\in W$ and $v(\omega)\ge w(\omega)$ for all states, then $v\in C$. Then the set of beliefs at which some profile of $C$ is Bayes-optimal,
--
--   $$T=\{\mu\in\Delta(\Omega):\ \exists\, w\in C\ \text{with}\ \mu\cdot w=\max_{\tilde w\in W}\mu\cdot\tilde w\},$$
--
--   is nonempty and connected.
--
--   This is the connectedness argument of Step 2 of the proof of Theorem 1 (Appendix A.2), stated for an arbitrary upward-closed menu. The trust region of Theorem 1 is the case $C=(K_g+\mathbb R^N_+)\cap W$. The enlarged trust region of Section 5.1 is the case $C=\{w\in W:\ \mu_i\cdot w\ge U^*_i\ \forall i\}$.
--
--   **Formalization Note.** The state space is assumed nonempty (otherwise there are no beliefs). Bayes-optimality of a profile is `IsBayesOptimalProfile`.
-- source:
--   Dworczak and Smolin, Robust Trust, arXiv:2602.09490v3, Appendix A.2, Step 2 and footnote 30, pp. 50-51 (PDF 51-52); used again in Section 5.1, p. 33 (PDF 34): 'T is connected by the argument used in the proof of Theorem 1'

import Mathlib
import Definitions.hex_4e.hex_f3.Def_RobustTrust_LP
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem bo_region_connected {Ω : Type} [Fintype Ω] [Nonempty Ω] (D : DecisionProblem Ω)
    (hD : D.IsAdmissible) (C : Set (Ω → ℝ)) (hCW : C ⊆ feasibleProfiles D) (hne : C.Nonempty)
    (hC : IsCompact C) (hconv : Convex ℝ C)
    (hup : ∀ w ∈ C, ∀ v ∈ feasibleProfiles D, (∀ ω, w ω ≤ v ω) → v ∈ C) :
    IsConnected {μ : Belief Ω | ∃ w ∈ C, IsBayesOptimalProfile D μ w} := by sorry

end RobustTrust
