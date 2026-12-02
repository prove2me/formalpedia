-- Prove2me | Theorems.hex_41.hex_79.Thm_BOLDSelect_Balance_legendre_logMGF_at_tilted_mean
-- name    : BOLDSelect.Balance.legendre_logMGF_at_tilted_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:20:20.101017+00:00
-- url     : https://prove2.me/theorems/41792f5a-2a93-556a-8063-41cb4f37c614
-- title:
--   Legendre rate at a tilted mean: $I(\Psi'(l))=l\Psi'(l)-\Psi(l)$
-- statement:
--   **The Fenchel–Legendre rate at a tilted mean.**
--
--   Let $F$ be a probability distribution on $\mathbb R$, and let
--   $$\Psi(\gamma)=\log\int e^{\gamma w}\,F(dw)\in(-\infty,+\infty]$$
--   be its log-moment generating function. Its Fenchel–Legendre transform is
--   $$I(u)=\sup_{\gamma\in\mathbb R}\big(\gamma u-\Psi(\gamma)\big)\in[0,+\infty],$$
--   the rate function of p. 3370 of the paper. Let $l$ be an interior point of the set where $\Psi$ is finite, and let $v=\Psi'(l)$ be the mean of the exponentially tilted law $F_l(dw)\propto e^{lw}F(dw)$. Then the supremum is attained at $\gamma=l$:
--   $$I\big(\Psi'(l)\big)=l\,\Psi'(l)-\Psi(l).$$
--
--   This identifies the exponents in the tilting (Cramér) lower bounds with the paper's rate function. The bounds `cramer_sampleMean_eventual_lower`, `pairwise_eventual_lower_bound` and `pairwise_ldp_lower_bound` are stated with $l\,\Psi'(l)-\Psi(l)$. By this theorem, that quantity is exactly $I_x(v)$ in the paper's formula (4), so they give the lower bound $-\big(\alpha_{x^*}I_{x^*}(u_1)+\alpha_xI_x(u_2)\big)$ in the Gärtner–Ellis identification of the pairwise rate.
--
--   **Formalization Note.** $\Psi$ is the extended-real `logMGF F id` and $I$ is `legendre (logMGF F id)`, the definitions used by the mission's `rateI`. Inside the domain, $\Psi$ agrees with Mathlib's `cgf id F`, which is used for $\Psi(l)$ and $\Psi'(l)$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the rate function I_x as Fenchel–Legendre transform of the log-MGF, used with the Gärtner–Ellis theorem to derive eq. (4) (supremum attained at the tilt; cf. Dembo and Zeitouni 2009, Section 2.2.1, Cramér's theorem in R)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem legendre_logMGF_at_tilted_mean (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : l ∈ interior (integrableExpSet id F)) :
    BellWilliams2001.ThresholdPolicy.legendre (BellWilliams2001.ThresholdPolicy.logMGF F id)
        (deriv (cgf id F) l) = ((l * deriv (cgf id F) l - cgf id F l : ℝ) : EReal) := by sorry

end BOLDSelect.Balance
