-- Prove2me | Theorems.hex_26.hex_46.Thm_RobustTrust_regular_problem_exists
-- name    : RobustTrust.regular_problem_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:16:18.134957+00:00
-- url     : https://prove2.me/theorems/2646dd19-ea75-5832-a827-a66d6f09aa38
-- title:
--   Regular admissible decision problems exist
-- statement:
--   For every nonempty finite state space $\Omega$ there is an admissible decision problem $D$ (compact metric type and action spaces, a payoff continuous in the action with an integrable envelope) that is **regular**, in the following sense:
--
--   1. at every prior, all optimal decision rules induce the same profile of state-contingent payoffs;
--   2. no decision rule is optimal at two distinct interior priors.
--
--   An example is a strictly proper scoring rule: there is no private type, the action is a belief $a\in\Delta(\Omega)$, and
--   $$u(a,\omega)=2a(\omega)-\sum_{\omega'}a(\omega')^2.$$
--   For this payoff the unique optimal action at belief $\mu$ is $a=\mu$.
--
--   This fact links clauses (1) and (2) of Theorem 3: once advice is valuable in every regular problem, it is valuable in some problem.
-- source:
--   Dworczak & Smolin, Robust Trust, arXiv:2602.09490v3, Section 2, regularity definition, p. 11 (PDF 12); used in Theorem 3 (1)-(2), p. 23 (PDF 24)

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace RobustTrust

theorem regular_problem_exists {Ω : Type} [Fintype Ω] [Nonempty Ω] :
    ∃ D : DecisionProblem Ω, D.IsAdmissible ∧ IsRegular D := by sorry

end RobustTrust
