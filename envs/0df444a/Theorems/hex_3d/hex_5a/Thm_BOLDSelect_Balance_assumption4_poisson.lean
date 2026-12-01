-- Prove2me | Theorems.hex_3d.hex_5a.Thm_BOLDSelect_Balance_assumption4_poisson
-- name    : BOLDSelect.Balance.assumption4_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T04:38:38.186158+00:00
-- url     : https://prove2.me/theorems/3d5ab350-4dcf-557f-91d2-de08020ec796
-- title:
--   Assumption 4 for Poisson distributions
-- statement:
--   Assumption 4 holds for Poisson sampling distributions.
--
--   For $\theta>0$ let $F_x(\theta)$ be the Poisson law with mean $\theta$; for $\theta\le0$, outside the parameter space, the member is the point mass at $\theta$. On the effective domain $(0,\infty)^2$, the rate function is $I_x(u;\theta)=u\log\frac u\theta-u+\theta$, and $D_x(u;\theta)=\log\frac u\theta$. Their $\theta$-derivatives are
--
--   $$
--   \frac{\partial I_x}{\partial\theta}(u;\theta)=1-\frac u\theta,\qquad
--   \frac{\partial D_x}{\partial\theta}(u;\theta)=-\frac1\theta,
--   $$
--
--   and both are continuously differentiable in $(u,\theta)$ on the effective domain. Hence Assumption 4 of the source holds.
--
--   Together with the companion theorem on Assumptions 1–3, this shows that the Poisson family satisfies all four assumptions of the source. This matches its remark that they "can be shown to hold on a variety of useful output distributions" (p. 3373).
--
--   **Formalization Note** The family is `Fam x θ = if 0 < θ then (poissonMeasure θ.toNNReal).map Nat.cast else dirac θ`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Assumption 4, p. 3374; 'all four can be shown to hold on a variety of useful output distributions', p. 3373.

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem assumption4_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ) :
    Assumption4 Fam := by sorry

end BOLDSelect.Balance
