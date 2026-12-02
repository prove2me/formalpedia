-- Prove2me | Theorems.hex_04.hex_75.Thm_InfoRelaxTS_Gap_remark_10_vz
-- name    : InfoRelaxTS.Gap.remark_10_vz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:01:45.045103+00:00
-- url     : https://prove2.me/theorems/04756075-1517-5964-be01-ac859ce3ceb4
-- title:
--   Remark 10 / (203) for IRS.V-Zero: the inner problem after the first action is again a V-Zero problem
-- statement:
--   This is the recursive structure of the IRS.V-Zero inner problem (Remarks 9–10 and the sub-inner reformulation (203)–(204) in the proof of Proposition 7) of Min, Maglaras and Moallemi, stated for the first action.
--
--   Consider $K$ arms with natural-exponential-family rewards whose log-partition functions $A_b$ are $C^2$ with $A_b''\le L$, and a belief $y=(y_b)_b$ under which every arm's conjugate prior is proper. For an outcome $\omega\sim\mathcal I(y)$ write $\hat\mu_{b,i}(\omega)$ for the posterior mean of arm $b$ after its first $i$ rewards. For a horizon $n$ let $\mathcal N_n$ be the set of allocations $m=(m_1,\dots,m_K)$ with $\sum_b m_b=n$, and let
--   $$
--   W^{\mathrm{VZ}}(n,y)=\mathbb E_{\omega\sim\mathcal I(y)}\Big[\max_{m\in\mathcal N_n}\sum_b\sum_{i<m_b}\hat\mu_{b,i}(\omega)\Big]
--   $$
--   be the performance bound of IRS.V-Zero (37). Fix an arm $a$. The inner value of taking $a$ first with $n$ pulls remaining afterwards is
--   $$
--   Q^{\mathrm{in}}(a,\omega)=\max_{m\in\mathcal N_n}\sum_b\sum_{i<(m+e_a)_b}\hat\mu_{b,i}(\omega),
--   $$
--   where $m+e_a$ adds one pull of arm $a$. Then $r\mapsto W^{\mathrm{VZ}}(n,y^{a,r})$ is integrable under the predictive law of arm $a$, and
--   $$
--   \mathbb E_{\omega\sim\mathcal I(y)}\big[Q^{\mathrm{in}}(a,\omega)\big]=\bar\mu_a(y_a)+\int W^{\mathrm{VZ}}\big(n,\,y^{a,r}\big)\,\mathbb P_{y_a}(R_{a,0}\in dr),
--   $$
--   where $\bar\mu_a(y_a)$ is the prior mean reward of arm $a$, $y^{a,r}$ is $y$ with arm $a$'s belief replaced by the Bayesian update $\mathcal U(y_a,r)$, and $\mathbb P_{y_a}(R_{a,0}\in dr)$ is the predictive law of arm $a$'s next reward.
--
--   In words: after committing to arm $a$, the clairvoyant's remaining problem is again an IRS.V-Zero inner problem at the updated belief with one fewer pull. This identity links the inner problems at consecutive times and is the starting point of the per-step suboptimality analysis of IRS.V-Zero (Lemma 7 and (62)).
--
--   **Formalization Note** $\hat\mu_{b,i}(\omega)$ is `muHat M y b i ω`, $\mathcal N_n$ is `allocSet K n`, and $m+e_a$ is `Function.update m a (m a + 1)`.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Appendix D.4.2, Remarks 9-10 (eqs. (194)-(195)) and proof of Proposition 7 (eqs. (198)-(204)), pp. 64-66

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem remark_10_vz {K : ℕ} [NeZero K] (M : NEFModel K) (L : ℝ)
    (hnorm : IsNormalized M) (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) (n : ℕ) :
    Integrable (fun r => WVZ M n (Function.update y a (U (y a) r))) (predLaw M a (y a)) ∧
    ∫ ω, (allocSet K n).sup' (allocSet_nonempty n)
        (fun m => allocPayoff (fun b i => muHat M y b i ω) (Function.update m a (m a + 1)))
        ∂(I M y) =
      muBar M a (y a) +
        ∫ r, WVZ M n (Function.update y a (U (y a) r)) ∂(predLaw M a (y a)) := by sorry

end InfoRelaxTS.Gap
