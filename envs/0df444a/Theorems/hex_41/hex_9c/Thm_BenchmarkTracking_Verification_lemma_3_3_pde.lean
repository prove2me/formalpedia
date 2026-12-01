-- Prove2me | Theorems.hex_41.hex_9c.Thm_BenchmarkTracking_Verification_lemma_3_3_pde
-- name    : BenchmarkTracking.Verification.lemma_3_3_pde
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T05:51:38.088027+00:00
-- url     : https://prove2.me/theorems/419c2b9c-6db0-579d-912a-ff3766148d67
-- title:
--   Lemma 3.3 (second part): $\varphi$ solves the Neumann problem (3.15)
-- statement:
--   Let the model parameters satisfy the standing assumptions, $\rho>0$ and $\sigma_B\neq0$. On a probability space carrying independent standard Brownian motions $B^0,B^1,B^2$, let
--   $$
--   \varphi(r,h)=-\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho s-R^r_s}\,dG^h_s\Big],\qquad (r,h)\in\mathbb R^2_+,
--   $$
--   be the function (3.13), where $R^r$ is the reflected drifted Brownian motion (3.2) and $G^h$ the local time of the reflected Brownian motion (3.14) driven by $B^0$. Then $\varphi$ is a classical solution of the Neumann problem (3.15):
--   $$
--   \frac{\alpha^2}2\varphi_{rr}+\Big(\frac{\alpha^2}2-\rho\Big)\varphi_r+\frac{\sigma_B^2}2\varphi_{hh}-\mu_B\varphi_h=\rho\varphi\quad\text{on }(0,\infty)^2,
--   $$
--   $$
--   \varphi_r(0,h)=0\quad(h\ge0),\qquad \varphi_h(r,0)=\beta e^{-r}\quad(r\ge0),
--   $$
--   and $\varphi\in C^2(\mathbb R^2_+)$.
--
--   This is the second assertion of Lemma 3.3. With the homogenization of Proposition 3.5, it is the building block for the last term of the representation (3.1).
--
--   **Formalization Note** The expectation is a `lintegral` against the Lebesgue–Stieltjes measure of $G^h$, converted with `toReal`. Classical solutions are taken in the sense of `IsClassicalSol315`.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 10, Lemma 3.3, second assertion, eqs. (3.13)-(3.15); proof pp. 13-15

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem lemma_3_3_pde {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    IsClassicalSol315 M ρ (phiRep M ρ Pr B) := by sorry

end BenchmarkTracking.Verification
