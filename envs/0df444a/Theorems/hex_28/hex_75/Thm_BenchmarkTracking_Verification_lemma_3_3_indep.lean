-- Prove2me | Theorems.hex_28.hex_75.Thm_BenchmarkTracking_Verification_lemma_3_3_indep
-- name    : BenchmarkTracking.Verification.lemma_3_3_indep
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:51:38.169451+00:00
-- url     : https://prove2.me/theorems/2875c134-aeeb-535d-aac7-57343256bef6
-- title:
--   Lemma 3.3 (first part): $G^h$ and $R^r$ are independent
-- statement:
--   On a probability space carrying a standard three-dimensional Brownian motion $(B^0,B^1,B^2)$ with continuous paths, let $R^r$ be the reflected drifted Brownian motion (3.2),
--   $$
--   R^r_t=r+\Big(\frac{\alpha^2}2-\rho\Big)t+\alpha B^1_t+L^r_t,\qquad L^r_t=0\vee\Big\{-r+\max_{s\in[0,t]}\Big[-\alpha B^1_s-\Big(\frac{\alpha^2}2-\rho\Big)s\Big]\Big\},
--   $$
--   and let $G^h$ be the local time (regulator) of the reflected Brownian motion (3.14) driven by $B^0$,
--   $$
--   G^h_t=h\vee\max_{l\in[0,t]}\big(\mu_Bl+\sigma_BB^0_l\big)-h .
--   $$
--   Then for every $(r,h)\in\mathbb R^2_+$ the processes $G^h=(G^h_t)_{t\ge0}$ and $R^r=(R^r_t)_{t\ge0}$, viewed as random paths, are independent.
--
--   This is the first assertion of Lemma 3.3. It is the property that lets the expectation $\varphi(r,h)=-\beta\,\mathbb E\big[\int_0^\infty e^{-\rho s-R^r_s}dG^h_s\big]$ factor as $-\beta\int_0^\infty\mathbb E[e^{-\rho s-R^r_s}]\,d\mathbb E[G^h_s]$ in (3.21).
--
--   **Formalization Note** The processes are functions $\Omega\to(\mathbb R\to\mathbb R)$ with the product $\sigma$-algebra on path space; independence is `IndepFun`. No restriction on the model parameters is needed.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 10, Lemma 3.3, first assertion; (3.2), (3.5), (3.14) and the formula for G^h on p. 13

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem lemma_3_3_indep {d : ℕ} (M : Params d) (ρ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r h : ℝ, 0 ≤ r → 0 ≤ h →
      IndepFun (fun ω (t : ℝ) => regG M B h t ω) (fun ω (t : ℝ) => procR M ρ B r t ω) Pr := by sorry

end BenchmarkTracking.Verification
