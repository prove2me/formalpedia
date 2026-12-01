-- Prove2me | Theorems.hex_31.hex_45.Thm_MonotoneMVJump_Compare_lemma_3_first
-- name    : MonotoneMVJump.Compare.lemma_3_first
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T02:54:03.954868+00:00
-- url     : https://prove2.me/theorems/31454cb7-2f16-5f04-8dc9-90e344e6865d
-- title:
--   Lemma 3, p. 24 — Feynman–Kac with a jump density: $f(z,t)=\mathbb E[f(Z_T,T)K_T]$
-- statement:
--   Let $Z=Z^{z,t}$ be the factor process (3) started at $Z_t=z$, $t<T$, in the jump-diffusion market of the paper under its standing assumptions and the Conditions of Proposition 1. Let $c,\sigma_0:\mathbb R\times[0,T]\to\mathbb R$ be measurable and bounded. Let $\gamma_0(z,s,p)$ be measurable with $\int_{\mathbb R}\gamma_0(z,s,p)^2\nu(dp)$ finite and bounded on $\mathbb R\times[0,T]$. Let $K$ solve the linear SDE
--   $$dK_s=K_s\,c(Z_s,s)\,ds+K_s\,\sigma_0(Z_s,s)\,dW^1_s+K_{s-}\int_{\mathbb R}\gamma_0(Z_s,s,p)\,\tilde N(ds,dp),\qquad K_t=1 .$$
--   Let $f$ be continuous on $\mathbb R\times[0,T]$, $C^1$ in time on $(0,T)$ and $C^2$ in space on $[0,T)$, with $f,f_t,f_z,f_{zz}$ continuous and bounded there (the class of the paper's solution $G$). If on $\mathbb R\times(0,T)$
--   $$f_t+\big(a(z)+\rho_W b(z)\sigma_0(z,s)\big)f_z+\tfrac12 b(z)^2f_{zz}+c(z,s)f=0,$$
--   then
--   $$f(z,t)=\mathbb E\big[f(Z_T,T)\,K_T\big].$$
--
--   This is Lemma 3 (Feynman–Kac with a jump density) in the form in which the proof of Theorem 8 applies it. In the paper's notation, $K=e^{\int g\,ds}K^{\rm paper}$ with $g=c$. The paper's auxiliary factor with drift $a-\rho_Wb\sigma_0$ becomes the original factor once its drift is written as $a+\rho_Wb\sigma_0-\rho_Wb\sigma_0$, and the coefficients may depend on time. With $f=H$, $c=\zeta(\mu-r)$, $\sigma_0=\zeta\sigma$ and $\gamma_0=\zeta\gamma$, equation (41) is exactly the hypothesis, and the lemma gives $\mathbb E_{z,t}[R_T]=H(z,t)$.
--
--   **Formalization Note** The paper requires $\gamma_0$ to be bounded; here only $\int\gamma_0^2\,d\nu$ is bounded, which is what the application to $\zeta\gamma$ needs and still gives $\mathbb E\sup_{s}K_s^2<\infty$. The SDE for $K$ is `Market.IsJumpIto`, and measurability is required on $\mathbb R\times[0,T]$ only.
-- source:
--   B. Li, Z. Liang, L. Pang, Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model, arXiv:2211.14473v2, p. 24 Lemma 3 and its application in the proof of Theorem 8, p. 26 (equations (41), (42))

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare

/-- Lemma 3 (p. 24), Feynman–Kac representation with a jump density, in the form used in the
proof of Theorem 8: if `K` solves `dK = K c ds + K σ₀ dW¹ + K₋ ∫ γ₀ dÑ`, `K_t = 1`, along the
factor `Z = Z^{z,t}`, and `f` solves `f_t + (a + ρ_W b σ₀) f_z + ½ b² f_zz + c f = 0`, then
`f(z, t) = E[f(Z_T, T) K_T]`. -/
theorem lemma_3_first {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω) (hM : M.Standing)
    (hP1 : PropOneConditions M) (t : ℝ≥0) (ht : t < M.T) (z : ℝ) (Z : ℝ≥0 → Ω → ℝ)
    (hZ : M.IsFactor t z Z) (f : ℝ → ℝ → ℝ)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ Set.Icc 0 (M.T : ℝ)))
    (hf_t : ∀ w, ∀ s ∈ Set.Ioo 0 (M.T : ℝ), DifferentiableAt ℝ (fun v => f w v) s)
    (hf_z : ∀ s ∈ Set.Ico 0 (M.T : ℝ), Differentiable ℝ (fun w => f w s))
    (hf_zz : ∀ s ∈ Set.Ico 0 (M.T : ℝ), Differentiable ℝ (fun w => dz f w s))
    (hf_ct : ContinuousOn (Function.uncurry (dt f)) (Set.univ ×ˢ Set.Ioo 0 (M.T : ℝ)))
    (hf_cz : ContinuousOn (Function.uncurry (dz f)) (Set.univ ×ˢ Set.Ico 0 (M.T : ℝ)))
    (hf_czz : ContinuousOn (Function.uncurry (dzz f)) (Set.univ ×ˢ Set.Ico 0 (M.T : ℝ)))
    (hf_bdd : ∃ C : ℝ, ∀ w, (∀ s ∈ Set.Icc 0 (M.T : ℝ), |f w s| ≤ C) ∧
      (∀ s ∈ Set.Ico 0 (M.T : ℝ), |dz f w s| ≤ C ∧ |dzz f w s| ≤ C) ∧
      ∀ s ∈ Set.Ioo 0 (M.T : ℝ), |dt f w s| ≤ C)
    (c σ₀ : ℝ → ℝ → ℝ) (γ₀ : ℝ → ℝ → ℝ → ℝ)
    (hc_meas : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => c q.1 q.2)
    (hσ₀_meas : Measurable fun q : ℝ × Set.Icc (0 : ℝ) M.T => σ₀ q.1 q.2)
    (hγ₀_meas : Measurable fun q : (ℝ × Set.Icc (0 : ℝ) M.T) × ℝ => γ₀ q.1.1 q.1.2 q.2)
    (hcoef : ∃ C : ℝ, ∀ w, ∀ s ∈ Set.Icc 0 (M.T : ℝ), |c w s| ≤ C ∧ |σ₀ w s| ≤ C ∧
      Integrable (fun p => γ₀ w s p ^ 2) M.ν ∧ ∫ p, γ₀ w s p ^ 2 ∂M.ν ≤ C)
    (hpde : ∀ w, ∀ s ∈ Set.Ioo 0 (M.T : ℝ),
      dt f w s + (M.a w + M.ρW * M.b w * σ₀ w s) * dz f w s + 1 / 2 * M.b w ^ 2 * dzz f w s
        + c w s * f w s = 0)
    (K : ℝ≥0 → Ω → ℝ)
    (hK : M.IsJumpIto t 1 (fun u ω => K u ω * c (Z u ω) u) (fun u ω => K u ω * σ₀ (Z u ω) u)
      (fun _ _ => 0) (fun u ω p => Function.leftLim (fun v => K v ω) u * γ₀ (Z u ω) u p) K) :
    ∫ ω, f (Z M.T ω) M.T * K M.T ω ∂M.P = f z t := by sorry

end MonotoneMVJump.Compare
