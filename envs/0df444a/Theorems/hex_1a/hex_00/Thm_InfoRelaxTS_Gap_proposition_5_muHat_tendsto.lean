-- Prove2me | Theorems.hex_1a.hex_00.Thm_InfoRelaxTS_Gap_proposition_5_muHat_tendsto
-- name    : InfoRelaxTS.Gap.proposition_5_muHat_tendsto
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:44:16.690143+00:00
-- url     : https://prove2.me/theorems/1a00133f-7016-523c-a75e-b51dcea13ad8
-- title:
--   Proposition 5: $\hat\mu_{a,n}\to\mu_a(\theta_a)$ almost surely
-- statement:
--   This is Proposition 5 of Min, Maglaras and Moallemi (consistency of the posterior predictive mean) in the conjugate natural-exponential-family setting of Theorem 3.
--
--   Consider $K$ arms with natural-exponential-family rewards whose log-partition functions $A_b$ are $C^2$ with $A_b''\le L$, and a belief $y$ under which every arm's conjugate prior is proper. Draw the outcome $\omega\sim\mathcal I(y)$: for each arm $a$, a parameter $\theta_a$ from the prior and i.i.d. rewards $R_{a,1},R_{a,2},\dots$ given $\theta_a$. Let
--   $$
--   \hat\mu_{a,n}=\mathbb E_{y_a}\big[\mu_a(\theta_a)\,\big|\,R_{a,1},\dots,R_{a,n}\big]
--   $$
--   be the posterior predictive mean after $n$ rewards. Then, almost surely,
--   $$
--   \lim_{n\to\infty}\hat\mu_{a,n}=\mu_a(\theta_a).
--   $$
--
--   This consistency is what makes the IRS.FH and IRS.V-Zero policies behave like Thompson sampling at long horizons (Proposition 1).
--
--   **Formalization Note** $\hat\mu_{a,n}$ is `muHat`, the conjugate posterior predictive mean under the belief $(\xi_a+R_{a,1}+\dots+R_{a,n},\,\nu_a+n)$, and $\mu_a(\theta_a)$ is `mu M a (ω a).1`. The paper's proof goes through the strong law of large numbers and Lévy's upward theorem. The formal statement records the limit $\lim_n\hat\mu_{a,n}=\mu_a(\theta_a)$ only.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix D.1, Proposition 5, eq. (108), p. 54

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem proposition_5_muHat_tendsto {K : ℕ} (M : NEFModel K) (L : ℝ)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) :
    ∀ᵐ ω ∂(I M y), Filter.Tendsto (fun n => muHat M y a n ω) Filter.atTop
      (nhds (mu M a (ω a).1)) := by sorry

end InfoRelaxTS.Gap
