-- Prove2me | Theorems.hex_10.hex_02.Thm_BenchmarkTracking_Verification_eq_3_16_phi_r
-- name    : BenchmarkTracking.Verification.eq_3_16_phi_r
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:47:49.283159+00:00
-- url     : https://prove2.me/theorems/1002d465-96f1-55c0-969d-e6f5b5ac0376
-- title:
--   Lemma 3.4 (3.16): $\varphi_r(r,h)=\beta\,\mathbb E\int_0^{\tau_r}e^{-\rho s-R^r_s}dG^h_s$
-- statement:
--   **Lemma 3.4, formula (3.16) for $\varphi_r$**: the derivative of $\varphi$ in $r$ is the discounted regulator mass collected before the free path first reaches level $r$.
--
--   Assume the standing assumptions of the model and $\rho>0$, and let $B=(B^0,B^1,B^2)$ be a standard three-dimensional Brownian motion. For $(r,h)\in\mathbb R_+^2$ let
--
--   $$
--   \varphi(r,h)=-\beta\,\mathbb E\Big[\int_0^\infty e^{-\rho s-R^r_s}\,dG^h_s\Big]
--   $$
--
--   be the function (3.13). Here $R^r$ is the reflected drifted Brownian motion (3.2) started at $r$, and $G^h_s=0\vee\{\max_{l\le s}(\mu_B l+\sigma_B B^0_l)-h\}$ is the regulator of the reflected process (3.14) started at $h$. Let
--
--   $$
--   \tau_r=\inf\Big\{s\ge0:\ -\alpha B^1_s-\big(\tfrac12\alpha^2-\rho\big)s=r\Big\},\qquad \inf\emptyset=+\infty .
--   $$
--
--   Then for all $r,h\ge0$ the partial derivative of $\varphi$ in $r$ (one-sided at $r=0$) exists and
--
--   $$
--   \varphi_r(r,h)=\beta\,\mathbb E\Big[\int_0^{\tau_r}e^{-\rho s-R^r_s}\,dG^h_s\Big].
--   $$
--
--   This is the first formula of (3.16) in Lemma 3.4. It is the starting point for the second derivative $\varphi_{rr}$ in (3.17) and the mixed derivative $\varphi_{rh}$ in (3.18). At $r=0$ it gives back the Neumann condition $\varphi_r(0,h)=0$, because $\tau_0=0$.
--
--   **Formalization Note** The partial derivative is `pd2₁ φ (Ici 0) r h`, the derivative of $r\mapsto\varphi(r,h)$ within $[0,\infty)$; it is two-sided for $r>0$. The integral over $[0,\tau_r)$ is written as the Stieltjes integral over $[0,\infty)$ of the integrand restricted to the times $s$ such that the path $u\mapsto-\alpha B^1_u-(\frac12\alpha^2-\rho)u$ does not take the value $r$ on $[0,s]$; since the hitting set is closed, these are exactly the times $s<\tau_r$. The paper assumes $\sigma_B\neq0$ throughout Lemma 3.4; this formula does not need that assumption.
-- source:
--   Bo, Huang & Yu, Stochastic control problems with state-reflections arising from relaxed benchmark tracking, arXiv:2302.08302v4, p. 10, Lemma 3.4, eq. (3.16) (formula for phi_r) with tau_r defined below (3.18); proof pp. 11-12

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BenchmarkTracking.Verification

theorem eq_3_16_phi_r {d : ℕ} (M : Params d) (hM : M.Standing) (ρ : ℝ) (hρ0 : 0 < ρ)
    {Ω : Type*} [MeasurableSpace Ω] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 3)) (hB : EthierKurtz.IsStandardBrownian Pr B) :
    ∀ r h : ℝ, 0 ≤ r → 0 ≤ h →
      pd2₁ (phiRep M ρ Pr B) (Ici 0) r h =
        M.beta * (∫⁻ ω, stieltjesLIntegral (fun s => regG M B h s ω)
          ({s : ℝ | ∀ u ∈ Icc 0 s, -M.alpha * bm B 1 u ω - (M.alpha ^ 2 / 2 - ρ) * u ≠ r}.indicator
            (fun s => ENNReal.ofReal (Real.exp (-ρ * s - procR M ρ B r s ω)))) ∂Pr).toReal := by
  sorry

end BenchmarkTracking.Verification
