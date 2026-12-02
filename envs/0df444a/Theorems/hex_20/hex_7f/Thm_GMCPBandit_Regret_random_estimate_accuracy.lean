-- Prove2me | Theorems.hex_20.hex_7f.Thm_GMCPBandit_Regret_random_estimate_accuracy
-- name    : GMCPBandit.Regret.random_estimate_accuracy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:13:35.264349+00:00
-- url     : https://prove2.me/theorems/207f68b6-2e22-5bf8-819b-7918dff7ae82
-- title:
--   Random-sample estimates of every decision are $\delta$-accurate in expected reward w.p. $\ge1-3/(T+1)$
-- statement:
--   Consider the G-MCP-Bandit model of §3: covariates $X_t\sim\mathcal P_x$ concentrated on $\mathcal X\subseteq\{\|x\|_\infty\le x_{\max}\}$, potential rewards $R_t(k)\in[-R_{\max},R_{\max}]$ with density $g(\cdot\mid X_t^\top\beta_k)$, true parameters with $\|\beta_k\|_1\le b$ ($b>0$), mean function $\mu$, and a loss $f=-\log g$ with $|f'(r\mid\eta)|\le\sigma$ for $|\eta|\le bx_{\max}$ (A.1, A.5). Let $|\mathcal K|\ge2$ and $\delta>0$.
--
--   Then there are constants $C_0^*$ and $C_5^*>0$ with the following property. Run the $\epsilon$-decay random sampling with $t_0=2C_0|\mathcal K|$, where $C_0\ge\max\{20,C_0^*\}$, and the random-sample estimator $\beta^{\rm random}_k(T)$ (2sWL on $\mathcal R_k(T)$ with $\lambda_1(T)=C_5\sqrt{1+\log d/\log(T+1)}$, $0<C_5\le C_5^*$, any $a>0$ and any minimizing selection rule). Then for every $T\ge\max\{(t_0+1)^2/e^2-1,\,e\}$ and every decision $k\in\mathcal K$,
--
--   $$
--   \mathbb P\Big(\big|\mu\big(x^\top\beta^{\rm random}_k(T)\big)-\mu\big(x^\top\beta_k\big)\big|\le\delta\ \text{ for }\mathcal P_x\text{-a.e. }x\Big)\ \ge\ 1-\frac{3}{T+1}.
--   $$
--
--   In the G-MCP-Bandit the first level keeps every decision whose random-sample prediction is within $h/2$ of the best one. With $\delta=h/4$, this result shows that, except with probability $O(1/T)$ per decision, the shortlist $\Pi_t$ contains an optimal decision and no decision of $\mathcal K_s$. This holds for every decision, including those of $\mathcal K_s$, without A.3 or the restricted-eigenvalue condition A.4. The proof of Theorem 1 in the paper uses this accuracy for all decisions but derives it (Proposition 4) only for $\mathcal K_o$.
--
--   **Formalization Note** The proof combines the basic inequality (EC.88) (`estOn_excess_loss`), the random sample size bound $|\mathcal R_k(T)|\ge C_0\log(T+1)/4$ (`random_sample_size_lower`), a uniform law of large numbers for the loss differences $f(r\mid x^\top\xi)-f(r\mid x^\top\beta_k)$ over $\|\xi\|_1\le b$ (`random_sample_uniform_deviation`), and `excess_loss_pointwise`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 13, Proposition 2 (random sample size); p. 14, G-MCP-Bandit first level (shortlist with h/2); p. 18, Proposition 4 (accuracy of β^random, stated for K_o); proof of Theorem 1 (pp. 15, ec5–ec7), which uses the accuracy for all decisions; p. ec26, (EC.88)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

universe u

/-- **Accuracy of the random-sample estimates for every decision** (the first-level ingredient of the
proof of Theorem 1; no restricted-eigenvalue condition needed). For every `δ > 0` there are `C₀*` and
`C₅* > 0` such that, with `t₀ = 2C₀|𝒦|`, `C₀ ≥ max{20, C₀*}`, `0 < λ_{1,0} = C₅ ≤ C₅*`, every 2sWL
selection rule, every `a > 0`, every `T ≥ max{(t₀+1)²/e² − 1, e}` and every decision `k`, with probability
at least `1 − 3/(T+1)` the estimate `β^random_k(T)` predicts the expected reward within `δ` at
`𝒫_x`-almost every covariate. -/
theorem random_estimate_accuracy {d K : ℕ} [NeZero K] (hK : 2 ≤ K)
    (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) [IsFiniteMeasure PX] (hPX : PX 𝒳ᶜ = 0)
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (xmax b Rmax σ : ℝ)
    (hglm : IsGLMFamily ν g Rmax) (hxmax : 0 ≤ xmax) (hb : 0 < b)
    (h𝒳 : ∀ x ∈ 𝒳, ∀ j, |x j| ≤ xmax) (hβ : ∀ k, l1 (β k) ≤ b)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax, Differentiable ℝ (fun η => negLogDens g r η) ∧
      ∀ η : ℝ, |η| ≤ b * xmax → |deriv (fun η => negLogDens g r η) η| ≤ σ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C0min C5max : ℝ, 0 < C5max ∧ ∀ C0 : ℝ, max 20 C0min ≤ C0 →
    ∀ C5 : ℝ, 0 < C5 → C5 ≤ C5max →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K),
      IsPrimitives P 𝒳 PX ν g β Rmax X R V A →
    ∀ sel : WLSelector d, IsWLSelector g Rmax b sel → ∀ a : ℝ, 0 < a →
    ∀ T : ℕ, max ((2 * C0 * K + 1) ^ 2 / Real.exp 1 ^ 2 - 1) (Real.exp 1) ≤ (T : ℝ) →
    ∀ k : Fin K,
      ENNReal.ofReal (1 - 3 / ((T : ℝ) + 1)) ≤
        P {ω | PX {x | δ < |meanFn ν g (x ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A k T ω) -
          meanFn ν g (x ⬝ᵥ β k)|} = 0} := by sorry

end GMCPBandit.Regret
