-- Prove2me | Theorems.hex_42.hex_8c.Thm_OfflineStochMatch_Attenuation_rest_survival_envelope
-- name    : OfflineStochMatch.Attenuation.rest_survival_envelope
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:53:11.023915+00:00
-- url     : https://prove2.me/theorems/428c6bc7-faec-510f-ad4a-3a050f8014f2
-- title:
--   Closed-form envelope for the rest survival function $e^{-vK_c}\prod(1-va_g)$
-- statement:
--   Two-sided **closed-form envelope for the survival function of the rest of a configuration** in the patience-two Poissonization step lemma.
--
--   **Setting.** Let $E$ be a finite set of edges with $0\le a_g\le\bar a$ and $p_g\in[0,1]$, where $0<\bar a<1$. Put $q_g=1-p_ga_g/2$ and $\kappa_g=a_g/q_g$, and let $S=\sum_{g\in E}\kappa_g$. For a cloud mass $K_c\in\mathbb R$ and $v\in[0,1]$, the survival function of the rest is
--   $$\Phi(v)=e^{-vK_c}\prod_{g\in E}(1-va_g).$$
--
--   **Statement.** Define
--   $$m(v)=v+\frac{\log(1-v\bar a)}{\bar a},\qquad M(v)=\frac{v\bar a}{2}(1-v)+\frac{v^2\bar a^2}{4}.$$
--   Then
--   $$e^{-v(S+K_c)+m(v)\,S}\ \le\ \Phi(v)\ \le\ e^{-v(S+K_c)+M(v)\,S}.$$
--
--   **Role.** Replacing every rest edge by Poisson mass of the same size $\kappa_g$ gives the Poisson survival $e^{-v(S+K_c)}$. The bound shows that the true survival differs from it by a factor $e^{\theta S}$ with $\theta\in[m(v),M(v)]$, uniformly over all rest configurations whose edges are at most $\bar a$. The lower bound comes from log-concavity: $\log(1-vx)/x$ is decreasing in $x$, and $\kappa_g\ge a_g$. The upper bound uses $\log(1-x)\le -x-x^2/2$ and $\kappa_g-a_g=p_g\kappa_ga_g/2$. These envelopes reduce the step lemma `side_lc_two_step_ibp_big` to finitely many real parameters; numerically the reduced inequality still holds for $R\le1$, with minimum about $0.0017\,a_f^2$.
--
--   **Formalization Note.** $\kappa_g$ is written `a g / (1 - p g * a g / 2)` and $\bar a$ is `ab`. Both bounds are stated in exponential form.
-- source:
--   Brubach, Grammel, Ma, Srinivasan, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1 (attenuation analysis of the patience-two side probability); envelope lemma for the Poissonization step lemma side_lc_two_step_ibp_big in this mission's decomposition

import Mathlib

namespace OfflineStochMatch.Attenuation

theorem rest_survival_envelope {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ)
    (ab v Kc : ℝ) (hab0 : 0 < ab) (hab1 : ab < 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1) :
    Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v + Real.log (1 - v * ab) / ab) * ∑ g ∈ E, a g / (1 - p g * a g / 2))
      ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) ∧
    Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g)
      ≤ Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * ∑ g ∈ E, a g / (1 - p g * a g / 2)) := by sorry

end OfflineStochMatch.Attenuation
