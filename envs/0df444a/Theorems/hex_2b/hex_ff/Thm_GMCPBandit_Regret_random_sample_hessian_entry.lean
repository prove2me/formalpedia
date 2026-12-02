-- Prove2me | Theorems.hex_2b.hex_ff.Thm_GMCPBandit_Regret_random_sample_hessian_entry
-- name    : GMCPBandit.Regret.random_sample_hessian_entry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:30:06.823363+00:00
-- url     : https://prove2.me/theorems/2bff4def-8fc0-58cd-9c79-e3eb1b9767e8
-- title:
--   Sample-Hessian entry concentration over random samples (EC.120)–(EC.123)
-- statement:
--   Consider the G-MCP-Bandit of §4 with forced-sampling parameter $t_0>0$, run on the random primitives of §3, under A.1 (constants $x_{\max},s,R_{\max},\beta_{\min},b$) and A.5 (constants $\sigma,\sigma_2,\sigma_3$). Write $f(r\mid\eta)=-\log g(r\mid\eta)$ and $f''$ for its second derivative in $\eta$. Let $U_k=\{x\in\mathcal X:\mu(x^\top\beta_k)>\max_{j\ne k}\mu(x^\top\beta_j)+h\}$ be the optimality region of decision $k$ (assumed measurable), and let
--   $$\Sigma_k(\xi)_{il}=\mathbb E\big[f''(R_k\mid X^\top\xi)X_iX_l\ \big|\ X\in U_k\big]$$
--   be the expected Hessian of A.4. Let $\mathcal R_k(T)$ be the random samples of decision $k$ up to time $T$.
--
--   Fix $\xi$ with $\|\xi\|_1\le b$ and entries $i,l$. Let $m$ satisfy $\sum_{s=1}^T\min\{1,t_0/s\}/|\mathcal K|\le m$, and let $0<\tau\le4m\sigma_2x_{\max}^2$. Then
--   $$\mathbb P\Big(\Big|\sum_{s\in\mathcal R_k(T)}\Big(\mathbf 1\{X_s\in U_k\}f''\big(R_s(k)\mid X_s^\top\xi\big)X_{s,i}X_{s,l}-\mathcal P_x(U_k)\,\Sigma_k(\xi)_{il}\Big)\Big|\ge\tau\Big)\le2\exp\Big(-\frac{\tau^2}{16\,m\,\sigma_2^2x_{\max}^4}\Big).$$
--
--   Dividing by the sample size $n_k=|\mathcal R_k(T)|$, this says that the restricted sample Hessian $\frac1{n_k}\sum_{s\in\mathcal R_k(T)}\mathbf 1\{X_s\in U_k\}f''(R_s(k)\mid X_s^\top\xi)X_sX_s^\top$ is entrywise close to $\mathcal P_x(U_k)\Sigma_k(\xi)$. This is the entrywise concentration of (EC.120)–(EC.123) in Lemma EC.9. Combined with the restricted eigenvalue condition A.4, it yields the curvature of the empirical loss needed by the weighted-Lasso error bound.
--
--   **Formalization Note** The hypotheses are `IsGLMFamily`, `IsPrimitives`, `A1`, `A5` and measurability of `optRegion`. $\Sigma_k$ is `condHessian`, $f''$ is `iteratedDeriv 2`, and the probability is `P.real`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec18–ec19, Lemma EC.9 proof, (EC.120)–(EC.123): entrywise concentration of the sample Hessian on the random samples in U_k; A.4 (p. 9) for the expected Hessian

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Concentration of a sample-Hessian entry restricted to `U_k`** (the Hoeffding steps
(EC.120)–(EC.123) of Lemma EC.9 for a fixed point `ξ`, without conditioning on the random sample
set). Under A.1 and A.5, for `‖ξ‖₁ ≤ b`, entries `(i, l)`, `∑_{s=1}^T min(1, t₀/s)/K ≤ m` and
`0 < τ ≤ 4mσ₂x_max²`, the sum over the random samples of `k` of
`1{X_s ∈ U_k} f''(R_s(k) | X_sᵀξ) X_{s,i} X_{s,l} − 𝒫_x(U_k) 𝔼[∇²ℒ(ξ)]_{il}` exceeds `τ` in
absolute value with probability at most `2 exp(−τ²/(16 m (σ₂ x_max²)²))`. -/
theorem random_sample_hessian_entry {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax s Rmax βmin b h σ σ2 σ3 : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (hA1 : A1 𝒳 β xmax s Rmax βmin b) (hA5 : A5 g Rmax b xmax σ σ2 σ3)
    (k : Fin K) (hU : MeasurableSet (optRegion 𝒳 ν g β h k)) (ξ : Fin d → ℝ) (hξ : l1 ξ ≤ b) (i l : Fin d) (t0 : ℝ) (ht0 : 0 < t0) (T : ℕ)
    (m : ℝ) (hm : ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ m) (τ : ℝ) (hτ : 0 < τ)
    (hτm : τ ≤ 4 * m * (σ2 * xmax ^ 2)) :
    P.real {ω | τ ≤ |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        ((optRegion 𝒳 ν g β h k).indicator (fun _ => (1 : ℝ)) (X s ω) *
            iteratedDeriv 2 (fun η => negLogDens g (R s ω k) η) (X s ω ⬝ᵥ ξ) * X s ω i * X s ω l -
          (PX (optRegion 𝒳 ν g β h k)).toReal * condHessian 𝒳 PX ν g β h k ξ i l)|} ≤
      2 * Real.exp (-(τ ^ 2 / (16 * m * (σ2 * xmax ^ 2) ^ 2))) := by sorry

end GMCPBandit.Regret
