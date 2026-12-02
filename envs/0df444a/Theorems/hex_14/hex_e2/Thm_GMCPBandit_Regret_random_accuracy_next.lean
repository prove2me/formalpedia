-- Prove2me | Theorems.hex_14.hex_e2.Thm_GMCPBandit_Regret_random_accuracy_next
-- name    : GMCPBandit.Regret.random_accuracy_next
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:16:43.466767+00:00
-- url     : https://prove2.me/theorems/14e21edf-97d4-501d-aaa9-cf1b075dbbd0
-- title:
--   All random-sample estimates are $\delta$-accurate at the next covariate $X_{t+1}$, except w.p. $2|\mathcal K|/(t+1)^2$
-- statement:
--   Consider the G-MCP-Bandit model of §3 with covariates $X_t\sim\mathcal P_x$ concentrated on $\mathcal X\subseteq\{\|x\|_\infty\le x_{\max}\}$, rewards in $[-R_{\max},R_{\max}]$ with densities $g(\cdot\mid x^\top\beta_k)$, $\|\beta_k\|_1\le b$, and $|f'(r\mid\eta)|\le\sigma$ for $|\eta|\le bx_{\max}$. Let $|\mathcal K|\ge2$ and $\delta>0$.
--
--   Then there are constants $C_0^*$ and $C_5^*>0$ such that, for $C_0\ge\max\{20,C_0^*\}$, $t_0=2C_0|\mathcal K|$, $0<C_5\le C_5^*$, every 2sWL selection rule, every $a>0$, and every $t$ with $\log(t+1)\ge2(1+\log t_0)$,
--   $$
--   \mathbb P\Big(\exists j\in\mathcal K:\ \big|\mu\big(X_{t+1}^\top\beta^{\rm random}_j(t)\big)-\mu\big(X_{t+1}^\top\beta_j\big)\big|>\delta\Big)\ \le\ \frac{2|\mathcal K|}{(t+1)^2}.
--   $$
--
--   The random-sample estimates $\beta^{\rm random}_j(t)$ are the ones the algorithm uses in round $t+1$, and they are computed from the first $t$ rounds only. `random_estimate_accuracy_sq` shows that each is accurate at $\mathcal P_x$-almost every covariate except with probability $2/(t+1)^2$. Since $X_{t+1}$ is independent of the past, this almost-everywhere accuracy transfers to the covariate actually drawn. With $\delta=h/4$, `arm_eq_of_accurate` then shows that a covariate of $U_k$ is assigned to $k$ in round $t+1$, except in exploration rounds and on an event of probability $O(1/t^2)$. The failure probabilities are summable over $t$, so the expected number of rounds with inaccurate first-level estimates is bounded.
--
--   **Formalization Note** The proof writes $\beta^{\rm random}_j(t)$ as a measurable function of the history $(X_s,R_s,V_s,A_s)_{s\le t}$, which is independent of $X_{t+1}$. `indep_lintegral_le` then bounds the probability of an inaccurate prediction at $X_{t+1}$ by the expectation of the $\mathcal P_x$-measure of the inaccuracy set of $\beta^{\rm random}_j(t)$. That measure vanishes on the event of `random_estimate_accuracy_sq` and is at most $1$ elsewhere. A union bound over the $|\mathcal K|$ decisions completes the proof.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. 18, Proposition 4 and event E₆ (8); p. ec5, proof of Proposition 6; pp. 15, ec5–ec7, proof of Theorem 1; p. ec33, Lemma EC.10

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

universe u

/-- **Accuracy of all random-sample estimates at the next covariate** (the event `E₆` of the proof of
Theorem 1 and Proposition 6, at the covariate actually drawn). With the constants of
`random_estimate_accuracy_sq`, for every `t` with `log(t+1) ≥ 2(1 + log t₀)`, the probability that some
estimate `β^random_j(t)` predicts the expected reward at `X_{t+1}` with error larger than `δ` is at most
`2|𝒦|/(t+1)²`. -/
theorem random_accuracy_next {d K : ℕ} [NeZero K] (hK : 2 ≤ K)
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
    ∀ t : ℕ, 2 * (1 + Real.log (2 * C0 * K)) ≤ Real.log ((t : ℝ) + 1) →
      P.real {ω | ∃ j : Fin K,
        δ < |meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel (2 * C0 * K) C5 a X R V A j t ω) -
          meanFn ν g (X (t + 1) ω ⬝ᵥ β j)|} ≤ 2 * K / ((t : ℝ) + 1) ^ 2 := by sorry

end GMCPBandit.Regret
