-- Prove2me | Theorems.hex_0b.hex_71.Thm_StratMisrep_optimal_slack_slope
-- name    : StratMisrep.optimal_slack_slope
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:21:48.046229+00:00
-- url     : https://prove2.me/theorems/0b71707b-1f30-5ae6-8a04-a5caa08c1a82
-- title:
--   Slack feasibility forces $U'(\theta^+)=\eta$ in optimal contests
-- statement:
--   **Where feasibility is slack, utility rises at the maximal rate** (arXiv:2603.04173v1, Lemma 6 (p. 27) together with Lemma 7 (p. 28), in pointwise form).
--
--   Let $(Q,U)$ be an optimal solution of $(\hat P_\alpha)$ for $n>k\ge1$, $\eta>0$, $\alpha\in(0,1)$, and let $\theta\in[\underline\theta,\bar\theta)$ be a type at which the cumulative feasibility constraint is slack:
--
--   $$\int_\theta^{\bar\theta}Q(t)\,dF(t)<\int_\theta^{\bar\theta}Q_E(t)\,dF(t).$$
--
--   Then $U$ has right derivative $\eta$ at $\theta$:
--
--   $$U'(\theta^+)=\eta.$$
--
--   Lemma 6 shows that at such a type $U(\theta)=Q(\theta)$ and $U'(\theta)\in\{0,\eta\}$, and Lemma 7 excludes the flat case $U'=0$ (Case 1b). This statement combines them pointwise: on every interval where (ĉIF) is slack, the contest is a no-effort region.
--
--   **Formalization Note** $U'(\theta^+)$ is the right derivative `HasDerivWithinAt U η (Set.Ici θ) θ`; slackness is `cumAlloc D Q θ - cumAlloc D (QE D n k) θ < 0`, as in `StratMisrep.lemma_6`.
-- source:
--   Li--Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Lemma 6 (p. 27) and Lemma 7 (p. 28)

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program

namespace StratMisrep
theorem optimal_slack_slope (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U)
    (θ : ℝ) (hθ : θ ∈ Set.Ico D.lo D.hi)
    (hslack : cumAlloc D Q θ - cumAlloc D (QE D n k) θ < 0) :
    HasDerivWithinAt U η (Set.Ici θ) θ := by sorry
end StratMisrep
