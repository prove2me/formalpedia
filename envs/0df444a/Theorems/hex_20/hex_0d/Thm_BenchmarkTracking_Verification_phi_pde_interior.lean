-- Prove2me | Theorems.hex_20.hex_0d.Thm_BenchmarkTracking_Verification_phi_pde_interior
-- name    : BenchmarkTracking.Verification.phi_pde_interior
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T06:49:44.058433+00:00
-- url     : https://prove2.me/theorems/200db70b-4c48-5b10-bd3b-c0025a40aa9d
-- title:
--   Interior PDE of the Neumann problem (3.15) for $\varphi$
-- statement:
--   **The interior equation of the Neumann problem (3.15) for $\varphi$.**
--
--   Assume the standing assumptions of the model, $\rho>0$ and $\sigma_B\neq0$, and let $B=(B^0,B^1,B^2)$ be a standard three-dimensional Brownian motion. For $(r,h)\in\mathbb R_+^2$ let
--
--   $$
--   \varphi(r,h)=-\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho s-R^r_s}\,dG^h_s\Big]
--   $$
--
--   be the function (3.13). Here $R^r$ is the reflected drifted Brownian motion (3.2) and $G^h$ the regulator of the reflected process (3.14). Then at every interior point $(r,h)\in(0,\infty)^2$,
--
--   $$
--   \frac{\alpha^2}{2}\varphi_{rr}+\Big(\frac{\alpha^2}{2}-\rho\Big)\varphi_r+\frac{\sigma_B^2}{2}\varphi_{hh}-\mu_B\varphi_h=\rho\varphi .
--   $$
--
--   This is the partial differential equation of the Neumann problem (3.15), the interior part of the second assertion of Lemma 3.3. The paper derives it in the proof of Lemma 3.3 (pp. 14–15) from the strong Markov property, Itô's formula on a small stopping time $\hat t\wedge\tau_\epsilon$ (3.33), and the smoothness of Lemma 3.4.
--
--   **Formalization Note** Partial derivatives are one-variable derivatives of coordinate sections within $[0,\infty)$ (`pd2₁`, `pd2₂`). At interior points they are the ordinary partial derivatives.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 10, Lemma 3.3 and Neumann problem (3.15) on (0,∞)^2, function (3.13); proof pp. 14-15

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem phi_pde_interior {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hσB : M.sigmaB ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r h : ℝ, 0 < r → 0 < h →
      M.alpha ^ 2 / 2 * pd2₁ (pd2₁ (phiRep M ρ Pr B) (Ici 0)) (Ici 0) r h +
        (M.alpha ^ 2 / 2 - ρ) * pd2₁ (phiRep M ρ Pr B) (Ici 0) r h +
        M.sigmaB ^ 2 / 2 * pd2₂ (pd2₂ (phiRep M ρ Pr B) (Ici 0)) (Ici 0) r h -
        M.muB * pd2₂ (phiRep M ρ Pr B) (Ici 0) r h = ρ * phiRep M ρ Pr B r h := by sorry

end BenchmarkTracking.Verification
