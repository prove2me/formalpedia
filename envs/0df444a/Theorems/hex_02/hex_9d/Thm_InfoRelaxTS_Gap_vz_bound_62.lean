-- Prove2me | Theorems.hex_02.hex_9d.Thm_InfoRelaxTS_Gap_vz_bound_62
-- name    : InfoRelaxTS.Gap.vz_bound_62
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T08:28:48.518911+00:00
-- url     : https://prove2.me/theorems/029d2e56-1993-5b97-ae2d-2a4bc6441a0f
-- title:
--   Theorem 3, bound (62): suboptimality gap of IRS.V-Zero $\le \sqrt L\,[1/\sqrt\nu+\sqrt{2\log T}(K/\sqrt\nu+2\sqrt{KT}-\tfrac13\sqrt{T/K})]$
-- statement:
--   This is the bound (62) of Theorem 3 of Min, Maglaras and Moallemi: an explicit finite-horizon bound on the suboptimality gap of the IRS.V-Zero policy in a conjugate natural-exponential-family bandit.
--
--   There are $K\ge1$ arms. Arm $a$ has an unknown parameter $\theta_a\in\mathbb R$ and, given $\theta_a$, i.i.d. rewards with law $h_a(dr)\exp(\theta_a r-A_a(\theta_a))$, where $\int e^{\theta r}h_a(dr)=e^{A_a(\theta)}$ for all $\theta$. The prior of $\theta_a$ is the conjugate law with belief $(\xi_a,\nu)$, proportional to $e^{\xi_a\theta-\nu A_a(\theta)}\,d\theta$, assumed proper; arms are independent. Every $A_a$ is $C^2$ with $A_a''\le L$. Write $\hat\mu_{a,i}$ for the posterior mean of arm $a$ after $i$ further rewards of that arm and $S_{a,m}=\sum_{i<m}\hat\mu_{a,i}$.
--
--   The performance bound of IRS.V-Zero is
--   $$W^{\rm VZ}(T,y)=\mathbb E_y\Big[\max_{n\in\mathcal N_T}\sum_a S_{a,n_a}\Big],\qquad \mathcal N_T=\Big\{n\in\mathbb N_0^K:\sum_a n_a=T\Big\}.$$
--   The IRS.V-Zero policy, at remaining horizon $n$ and belief $y$, samples an outcome, solves this allocation problem for an optimal allocation $\tilde n^*$ (any measurable optimal selector), and plays the arm with the most allocated pulls (any measurable argmax tie-break). Let $V(\pi^{\rm VZ},T,y)$ be its expected total reward, computed by the belief recursion of the outer loop. Then for every $T\ge2$,
--
--   $$
--   W^{\rm VZ}(T,y)-V(\pi^{\rm VZ},T,y)\le\sqrt L\Big[\frac1{\sqrt\nu}+\sqrt{2\log T}\Big(\frac K{\sqrt\nu}+2\sqrt{KT}-\frac13\sqrt{\frac TK}\Big)\Big].
--   $$
--
--   This is the third of the three suboptimality-gap bounds of Theorem 3 and, together with (60) and (61), constitutes the mission goal.
--
--   **Formalization Note** The statement is exactly the third conjunct of the platform's `InfoRelaxTS.Gap.theorem_3`, without the hypothesis on the predictive integrability, which is not needed. The argument of Appendix D.4.4 part (3) has a gap (see the mission discussion), so this statement is currently open.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Theorem 3, eq. (62), p. 27; proof in Appendix D.4.4, part (3), eqs. (278)-(284)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem vz_bound_62 {K : ℕ} [NeZero K] (M : NEFModel K) (L ν : ℝ) (ξ : Fin K → ℝ) (T : ℕ)
    (sel : (Fin K → ℝ) → Fin K) (asel : ℕ → (Fin K → ℕ → ℝ) → (Fin K → ℕ))
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (hprior : ∀ a, IsProperPrior M a (ξ a, ν))
    (hsel : IsArgmaxSel sel) (hsel_meas : Measurable sel)
    (hasel : IsOptAllocSel asel) (hasel_meas : ∀ T', Measurable (asel T'))
    (hT : 2 ≤ T) :
    WVZ M T (fun a => (ξ a, ν)) - V M (vzPol M asel sel) T (fun a => (ξ a, ν)) ≤
      Real.sqrt L * (1 / Real.sqrt ν + Real.sqrt (2 * Real.log T) *
        ((K : ℝ) / Real.sqrt ν + 2 * Real.sqrt ((K : ℝ) * T)
          - (1 / 3) * Real.sqrt ((T : ℝ) / K))) := by sorry

end InfoRelaxTS.Gap
