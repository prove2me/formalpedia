-- Prove2me | Theorems.hex_0c.hex_11.Thm_DynPrincipalAgent_HJB_eq_4_18_I2_bound
-- name    : DynPrincipalAgent.HJB.eq_4_18_I2_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:42:40.193693+00:00
-- url     : https://prove2.me/theorems/0c115cc7-5ddb-5293-9e2c-6e3d868c94fe
-- title:
--   (4.18): $\mathbb E^{\theta,Z}[I_2^+]\le C\sqrt{T-t}+\omega_0^+$ in the proof of Proposition 4.2 (i)
-- statement:
--   Let Assumptions 2.2 and 3.1 hold. Fix a type $\theta$, a time $0\le t<T$ and an initial value $x$ with $\underline L^\theta_t\le x\le\overline L^\theta_t$. Let $(\eta,Z)\in\mathcal A^\theta_{t,x}$ be an admissible contract with quitting time $\tau=\tau^{\theta;t,x,\eta,Z}$, and let $\mathbb P^{\theta,Z}$ be the associated Girsanov measure. Let $g$ be any function with $g(s)\le\omega_0$ for all $s\in[t,T]$; it plays the role of the value $u_0$ after quitting. Put
--   $$
--   I_2=\int_t^\tau\big[I^h(\theta;s,Z_s)-\eta_s\big]\,ds+g(\tau)\,\mathbf 1_{\{\tau<T\}}+C_0\,(T-t).
--   $$
--   There is a constant $C>0$ depending only on $T,C_0,\Lambda_0$ such that
--   $$
--   \mathbb E^{\theta,Z}\big[(I_2)^+\big]\le C\sqrt{T-t}+\max(\omega_0,0).
--   $$
--
--   This is estimate (4.18) in the proof of Proposition 4.2 (i), the bound on $I_2$ near maturity. There $t=T_{2\delta}=T-2\delta$, and $g=u_0$ satisfies $u_0(s)\le\sup_{T-2\delta\le s\le T}|u_0(s)-u_0(T)|\le 2\rho_0(\delta)$. This gives $I_2\le C\sqrt\delta+2\rho_0(\delta)$. The bound rests on the a priori estimate (2.20) of Lemma 2.5 applied on the short interval $[t,T]$.
--
--   **Formalization Note** The paper's conditional expectation at $T_{2\delta}$ is stated at a deterministic starting point $(t,x)$. The paper's last term $\int_{T_{2\delta}}^T\eta_s\,ds$, the continuation payment of the shifted contract, is bounded by $C_0(T-t)$ because admissible $\eta$ satisfy $\eta\le C_0$. That bound is the term that appears here. The bound is for the positive part $(I_2)^+$, written as a lower integral of `ENNReal.ofReal`, so no integrability of $I_2$ is assumed. The constant has the form `∀ T C₀ Λ₀, ∃ C`, uniform over models with these constants.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.2 (i), pp. 22-23, definition of I2 in (4.16) and estimate (4.18): "I2 ≤ C√δ + C E[u0(τ̄)1{τ̄<T}] ... u0(τ̄) ≤ sup_{T2δ≤s≤T}|u0(s) − u0(T)| ≤ 2ρ0(δ). Thus I2 ≤ C√δ + 2ρ0(δ) ≤ Cρ0(δ)".

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_4_18_I2_bound : ∀ (T : ℝ≥0) (C₀ Λ₀ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ →
    M.A22 → M.A31 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → M.Lund θ t ≤ x → x ≤ M.Lbar θ t →
      ∀ η Z J I : ℝ≥0 → Ω → ℝ, M.InAWith S θ t x η Z J →
      IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
      ∀ (g : ℝ → ℝ) (ω₀ : ℝ), (∀ s ∈ Icc (t : ℝ) M.T, g s ≤ ω₀) →
      ∫⁻ ω, ENNReal.ofReal ((∫ r in Icc (t : ℝ) (M.hitTime θ t x η Z J ω),
          (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω)) +
          (if M.hitTime θ t x η Z J ω < M.T then g (M.hitTime θ t x η Z J ω) else 0) +
          M.C₀ * ((M.T : ℝ) - t)) ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
        ≤ ENNReal.ofReal (C * Real.sqrt ((M.T : ℝ) - t) + max ω₀ 0) := by sorry
end DynPrincipalAgent.HJB
