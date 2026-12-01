-- Prove2me | Theorems.hex_00.hex_ad.Thm_BenchmarkTracking_Verification_psi_bounded
-- name    : BenchmarkTracking.Verification.psi_bounded
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T05:44:25.435163+00:00
-- url     : https://prove2.me/theorems/00ad65a6-3c2f-57b4-bbe2-57e72a8a4468
-- title:
--   Boundedness of $\psi=\varphi+\xi$ on $\mathbb R^2_+$
-- statement:
--   Let the model parameters satisfy the standing assumptions, $\rho>0$ and $\sigma_B\ne0$. On a probability space carrying independent standard Brownian motions $B^0,B^1,B^2$, let $\varphi$ be the function (3.13), $\xi$ the function (3.36), and
--   $$
--   \psi(r,h)=\varphi(r,h)+\xi(r,h)=-\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho s-R^r_s}dG^h_s\Big]-\kappa_1\mathbb E\Big[\int_0^\infty e^{-\rho s}\varphi_{rh}(R^r_s,H^h_s)\,ds\Big]
--   $$
--   the function (3.37). Then $\psi$ is bounded on $\mathbb R^2_+$: there is a constant $C$ with
--   $$
--   |\psi(r,h)|\le C\qquad\text{for all }(r,h)\in\mathbb R^2_+ .
--   $$
--
--   This is the boundedness used at the end of the proof of Proposition 3.5. $\varphi$ is bounded by its definition (3.13), and $\varphi_{rh}$ is bounded by (3.32) of Lemma 3.4. Boundedness is the growth condition under which Proposition 3.5 identifies $\psi$ with the last term of $v$ in (3.1).
--
--   **Formalization Note** $\psi$ is `psiRep`. The expectation in $\varphi$ is a `lintegral` converted with `toReal`, and $\xi$ uses Bochner integrals in $s$ and in $\omega$, so the statement is about these real-valued definitions.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 17, end of the proof of Proposition 3.5 ('we have the boundedness of psi on R^2_+'), using (3.13) and (3.32) of Lemma 3.4

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem psi_bounded {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∃ C : ℝ, ∀ r h : ℝ, 0 ≤ r → 0 ≤ h → |psiRep M ρ Pr B r h| ≤ C := by sorry

end BenchmarkTracking.Verification
