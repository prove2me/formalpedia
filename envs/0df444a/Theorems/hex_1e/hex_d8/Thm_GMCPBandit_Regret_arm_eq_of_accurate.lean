-- Prove2me | Theorems.hex_1e.hex_d8.Thm_GMCPBandit_Regret_arm_eq_of_accurate
-- name    : GMCPBandit.Regret.arm_eq_of_accurate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:08:20.502301+00:00
-- url     : https://prove2.me/theorems/1ed8165e-5ef6-561f-92de-6be29ae2c3d3
-- title:
--   On $U_k$, accurate random-sample estimates force the decision $\pi_{t+1}=k$
-- statement:
--   Consider the G-MCP-Bandit run on a sample path $\omega$ with covariates $X_s$, potential rewards $R_s$, exploration coins $V_s$ and uniform draws $A_s$, input parameters $\theta=(t_0,h,\lambda_{1,0},\lambda_{2,0},a)$, any 2sWL selection rule and any tie-breaking rule that returns a maximizer within a nonempty shortlist. Let $\pi_s$ be the decision played at time $s$ and $\beta^{\rm random}_j(t)$ the random-sample estimator of decision $j$ after round $t$ (2sWL on $\mathcal R_j(t)$ with $\lambda_1(t)$). Suppose that:
--
--   1. round $t+1$ is not a forced-exploration round, i.e. $\mathcal D_{t+1}=0$;
--   2. $X_{t+1}\in U_k=\{x\in\mathcal X:\mu(x^\top\beta_k)>\max_{j\neq k}\mu(x^\top\beta_j)+h\}$;
--   3. for every decision $j$,
--   $$
--   \big|\mu\big(X_{t+1}^\top\beta^{\rm random}_j(t)\big)-\mu\big(X_{t+1}^\top\beta_j\big)\big|\le\frac h4 .
--   $$
--
--   Then $\pi_{t+1}=k$.
--
--   This is the decision-level form of the second part of Lemma EC.10, as used in the proof of Proposition 6. In the whole-sample analysis it identifies the rounds in which a covariate of $U_k$ is not assigned to $k$. Each such round is either a forced-exploration round or a round in which some random-sample estimate is inaccurate at the current covariate.
--
--   **Formalization Note** The algorithm computes its first-level estimates from the observed rewards $R_s(\pi_s)$. On the random-sample set $\mathcal R_j(t)$ the decision played was the uniform draw $\pi_s=A_s=j$, so these estimates coincide with $\beta^{\rm random}_j(t)$, which is defined from the potential rewards $R_s(j)$. The statement then follows from `banditStep_eq_of_accurate`.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, p. ec33, Lemma EC.10 (part 2); p. 14, algorithm box; p. ec5, proof of Proposition 6

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **The decision played on `U_k` when the random-sample estimates are accurate** (Lemma EC.10, part 2,
for the decisions `π_t` of the G-MCP-Bandit; proof of Proposition 6). If round `t + 1` is not a
forced-exploration round, `X_{t+1} ∈ U_k`, and every random-sample estimate `β^random_j(t)` predicts the
expected reward at `X_{t+1}` within `h/4`, then `π_{t+1} = k`. -/
theorem arm_eq_of_accurate {Ω : Type*} {d K : ℕ} [NeZero K] (𝒳 : Set (Fin d → ℝ))
    (ν : Measure ℝ) (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (sel : WLSelector d)
    (tb : ArgmaxRule K) (htb : IsArgmaxRule tb) (θ : AlgParams)
    (X : ℕ → Ω → Fin d → ℝ) (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (ω : Ω) (t : ℕ) (k : Fin K) (hexp : ¬ explore θ.t0 (fun s => V s ω) (t + 1))
    (hU : X (t + 1) ω ∈ optRegion 𝒳 ν g β θ.h k)
    (hacc : ∀ j, |meanFn ν g (X (t + 1) ω ⬝ᵥ betaRandom sel θ.t0 θ.lam10 θ.a X R V A j t ω) -
      meanFn ν g (X (t + 1) ω ⬝ᵥ β j)| ≤ θ.h / 4) :
    arm ν g sel tb θ X R V A ω (t + 1) = k := by sorry

end GMCPBandit.Regret
