-- Prove2me | Theorems.hex_08.hex_b3.Thm_MultiunitProphetEVT_weibull_endpoint_regVar
-- name    : MultiunitProphetEVT.weibull_endpoint_regVar
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T19:49:09.15789+00:00
-- url     : https://prove2.me/theorems/08b3a64c-c04c-5f45-90cc-65bee1254bc3
-- title:
--   Weibull domain: $x^*-U(t)$ is regularly varying with index $\gamma$
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ satisfying the extreme value condition with index $\gamma<0$ (Weibull domain), with finite right end-point $x^*$. Write $U(t)=F^{\leftarrow}(1-1/t)$ and $a(t)=x^*-U(t)$. Then:
--
--   1. $a(t)>0$ for every $t>1$;
--   2. $a$ is regularly varying at infinity with index $\gamma$: for every $c>0$,
--   $$\lim_{t\to\infty}\frac{x^*-U(ct)}{x^*-U(t)}=c^{\gamma}.$$
--
--   This is the scale fact the paper quotes from de Haan–Ferreira (Theorem 1.2.1 and Corollary 1.2.10) at the start of the proofs of Propositions 6.4 and 6.8: the distance of the high quantile $U(n)$ to the end-point is the natural normalization of the deficiencies $kx^*-V^{dp}(n,k)$ and $kx^*-V^{ce}(n,k)$.
--
--   **Formalization Note.** "Over $\mathbb R_+$" is `μ (Iio 0) = 0`, the end-point is `IsRightEndpoint μ xs`, and the extreme value condition is `InD μ (evdCDF γ)`.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, https://arxiv.org/abs/2602.18756, Appendix C.3, proof of Proposition 6.4 (PDF p. 35): 'Since F ∈ D_γ with γ < 0, the Weibull domain-of-attraction characterization gives a(n) ∈ RV_γ', citing [26, Theorem 1.2.1 and Corollary 1.2.10]; also Appendix C.7, proof of Proposition 6.8 (PDF p. 38): 'Since a ∈ RV_γ'.

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set

theorem weibull_endpoint_regVar (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (γ : ℝ) (hγ : γ < 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (xs : ℝ) (hxs : IsRightEndpoint μ xs) :
    (∀ t : ℝ, 1 < t → 0 < xs - U μ t) ∧
      ∀ c : ℝ, 0 < c → Tendsto (fun t : ℝ => (xs - U μ (c * t)) / (xs - U μ t)) atTop
        (nhds (c ^ γ)) := by sorry

end MultiunitProphetEVT
