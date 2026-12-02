-- Prove2me | Theorems.hex_45.hex_09.Thm_InfoRelaxTS_Gap_proposition_4_regularity
-- name    : InfoRelaxTS.Gap.proposition_4_regularity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:22:36.903595+00:00
-- url     : https://prove2.me/theorems/4509e3c4-e840-557c-a19d-3b68448a0002
-- title:
--   Proposition 4: integrability of mean rewards and finiteness of $W^{TS}$
-- statement:
--   This is Proposition 4 (notes on regularity) of Min, Maglaras and Moallemi, in the conjugate natural-exponential-family setting of Theorem 3.
--
--   Consider $K\ge 1$ arms. Arm $a$ has reward law $\mathcal R_a(\theta_a)$ from a natural exponential family with $L$-smooth log-partition function $A_a$ and conditional mean reward $\mu_a(\theta_a)=\mathbb E[R_{a,n}\mid\theta_a]$. Let $y=(y_a)_a$ be a belief in which each arm has a proper conjugate prior $\mathcal P_a(y_a)$, and suppose the predictive rewards are integrable: $\mathbb E_y|R_{a,n}|<\infty$ for all $a$. Then:
--
--   1. $\mathbb E_y|\mu_a(\theta_a)|<\infty$ for every arm $a$;
--   2. $\theta\mapsto\max_a\mu_a(\theta_a)$ is integrable under the joint prior $\mathcal P(y)$;
--   3. for every horizon $T$,
--
--   $$
--   \big|W^{\mathrm{TS}}(T,y)\big| = T\,\Big|\mathbb E_y\big[\max_a \mu_a(\theta_a)\big]\Big| \le T\sum_{a=1}^K \mathbb E_y|\mu_a(\theta_a)| <\infty .
--   $$
--
--   This is the regularity fact that makes the Thompson-sampling performance bound $W^{\mathrm{TS}}(T,y)$, and every expectation of mean rewards appearing in the duality analysis, well defined and finite.
--
--   **Formalization Note** Item 3 is eq. (107). The conclusion $W^{\mathrm{TS}}<\infty$ is expressed by the integrability in item 2 together with the explicit bound, since a Lean real number is always finite.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix D.1, Proposition 4, eqs. (105)-(107)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem proposition_4_regularity {K : ℕ} [NeZero K] (M : NEFModel K) (L : ℝ)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b))
    (hint : ∀ a, Integrable (fun r : ℝ => r) (predLaw M a (y a))) (T : ℕ) :
    (∀ a, Integrable (mu M a) (prior M a (y a))) ∧
    Integrable (fun θ : Fin K → ℝ => maxArm (fun a => mu M a (θ a))) (priorLaw M y) ∧
    |WTS M T y| ≤ T * ∑ a, ∫ θ, |mu M a θ| ∂(prior M a (y a)) := by sorry

end InfoRelaxTS.Gap
