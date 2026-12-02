-- Prove2me | Theorems.hex_15.hex_f5.Thm_GMCPBandit_Regret_random_sample_uniform_deviation
-- name    : GMCPBandit.Regret.random_sample_uniform_deviation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T09:16:11.005502+00:00
-- url     : https://prove2.me/theorems/15f5844d-584a-548c-afa3-8931e343c4a6
-- title:
--   Uniform concentration over the $\ell_1$-ball for random-sample sums
-- statement:
--   Fix $b\ge0$ and a mesh $\eta>0$. There is an integer $N$, depending only on $d$, $b$ and $\eta$, with the following property.
--
--   Consider the primitives of the G-MCP-Bandit: i.i.d. covariates $X_s\sim\mathcal P_x$, potential rewards $R_s(k)$ with density $g(\cdot\mid X_s^\top\beta_k)$ with respect to $\nu$, and exploration coins. Let $\mathcal R_k(T)$ be the set of times $s\le T$ at which a random sample was drawn and decision $k$ was selected, with $\sum_{s=1}^T\min(1,t_0/s)/K\le m$. Let $\{\Phi_\xi\}_{\|\xi\|_1\le b}$ be measurable functions of $(x,r)$ such that, for all $\xi,\xi'$ in the $\ell_1$-ball $B_b$:
--
--   1. $|\Phi_\xi|\le M$ with $M>0$;
--   2. $|\Phi_\xi(x,r)-\Phi_{\xi'}(x,r)|\le L\,\|\xi-\xi'\|_1$ with $L\ge0$.
--
--   Write $\mathbb E\Phi_\xi=\int\!\int\Phi_\xi(x,r)\,g(r\mid x^\top\beta_k)\,d\nu(r)\,d\mathcal P_x(x)$. Then for every $0<\tau\le4mM$,
--
--   $$
--   \mathbb P\Big(\exists\,\xi\in B_b:\ \Big|\sum_{s\in\mathcal R_k(T)}\big(\Phi_\xi(X_s,R_s(k))-\mathbb E\Phi_\xi\big)\Big|\ \ge\ \tau+2L\eta\,|\mathcal R_k(T)|\Big)\ \le\ 2N\,e^{-\tau^2/(16mM^2)}.
--   $$
--
--   The paper controls the sample Hessian of the random-sample loss uniformly over the parameter by a net argument ((EC.120)–(EC.123)). This lemma is that argument in general form for any Lipschitz family. Applied to the excess loss $\Phi_\xi(x,r)=f(r\mid x^\top\xi)-f(r\mid x^\top\beta_k)$, with $M=2\sigma x_{\max}b$ and $L=\sigma x_{\max}$ by A.5, it gives a uniform law of large numbers for the random-sample loss. That law shows that every random-sample estimate, including those of the suboptimal arms in $\mathcal K_s$ (where A.4 is not assumed), has small excess population loss.
--
--   **Formalization Note** The event is not required to be measurable: $\mathbb P$ is applied as an outer measure (`P.real`). $N$ is the size of an $\eta$-net of $B_b$ from `l1_ball_net`, and it is quantified before the probability space so that it can be fixed among the constants of Theorem 1.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec27–ec28, (EC.120)–(EC.123) (net over B_b plus Hoeffding, uniform in the parameter); p. 10, A.5 (bounded f'); used for the random-sample estimates of all decisions in the proof of Theorem 1 (p. 15)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

universe u

/-- **Uniform concentration over `B_b`** for sums over the random samples `ℛ_k(T)` (the union bound
over a net of `B_b` used for (EC.120)–(EC.123), applied to a parametrized family). For a family `Φ_ξ`,
`‖ξ‖₁ ≤ b`, bounded by `M` and `L`-Lipschitz in `ξ` for the `ℓ₁` distance, and a mesh `η > 0`, there
is `N` (depending only on `d, b, η`) such that, with probability at least `1 − 2N e^{−τ²/(16mM²)}`,
every `ξ ∈ B_b` has `|∑_{s ∈ ℛ_k(T)} (Φ_ξ(X_s, R_s(k)) − 𝔼Φ_ξ)| < τ + 2Lη |ℛ_k(T)|`. -/
theorem random_sample_uniform_deviation {d K : ℕ} (b η : ℝ) (hb : 0 ≤ b) (hη : 0 < η) :
    ∃ N : ℕ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ) (g : ℝ → ℝ → ℝ)
      (β : Fin K → Fin d → ℝ) (Rmax : ℝ) (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ)
      (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsGLMFamily ν g Rmax → IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
      ∀ (k : Fin K) (t0 : ℝ), 0 < t0 →
      ∀ (Φ : (Fin d → ℝ) → (Fin d → ℝ) × ℝ → ℝ), (∀ ξ, Measurable (Φ ξ)) →
      ∀ (M : ℝ), 0 < M → (∀ ξ, l1 ξ ≤ b → ∀ p, |Φ ξ p| ≤ M) →
      ∀ (L : ℝ), 0 ≤ L →
      (∀ ξ ξ', l1 ξ ≤ b → l1 ξ' ≤ b → ∀ p, |Φ ξ p - Φ ξ' p| ≤ L * l1 (ξ - ξ')) →
      ∀ (T : ℕ) (m : ℝ), ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ m →
      ∀ τ : ℝ, 0 < τ → τ ≤ 4 * m * M →
      P.real {ω | ∃ ξ, l1 ξ ≤ b ∧
          τ + 2 * L * η * ((randomSet t0 (fun s => V s ω) (fun s => A s ω) k T).card : ℝ) ≤
          |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
            (Φ ξ (X s ω, R s ω k) - ∫ x, (∫ r, Φ ξ (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX)|} ≤
        N * (2 * Real.exp (-(τ ^ 2 / (16 * m * M ^ 2)))) := by sorry

end GMCPBandit.Regret
