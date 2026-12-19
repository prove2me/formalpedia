-- Prove2me | Theorems.hex_2d.hex_df.Thm_HumanAIProd_proposition_B_5
-- name    : HumanAIProd.proposition_B_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:52.416181+00:00
-- url     : https://prove2.me/theorems/2ddf9beb-9167-5070-a2a5-fa2defc7c2a1
-- title:
--   Proposition B.5 — exogenous skill development: E(a) = ∑π_i(x⋆ − h(s_i, a))⁺, P(a) = ∑π_i max(p(x⋆), p(h(s_i, a)))
-- statement:
--   Let $p$ be of the Section 2 class, $c(e)=\gamma e$, $h$ a skill–AI interaction function, and consider the chain of Appendix B.7 on $N\ge2$ states $0\le s_1\le\dots\le s_N$ with exogenous up-rates $\lambda_k>0$ and down-rate $\mu>0$, steady state $\pi$ by (2). For every $a\ge0$, the steady-state effort $E(a)=\sum_k\pi_ke^\star(s_k,a)$ and productivity $P(a)=\sum_k\pi_kp(e^\star(s_k,a)+h(s_k,a))$ satisfy
--   $$E(a)=\sum_{i=1}^N\pi_i(x^\star-h(s_i,a))^+,\qquad P(a)=\sum_{i=1}^N\pi_i\max\big(p(x^\star),p(h(s_i,a))\big).$$
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - encoding: exogenous rates λ_k, μ > 0 and states s₁ ≤ ⋯ ≤ s_N (Appendix B.7, N ≥ 2) → lamk : ℕ → ℝ positive on 1..N, μ > 0, s : ℕ → ℝ nondecreasing on 1..N with s_i ≥ 0; reason: same data
--   - reading: 'increasing' (h, λ, v, and b, w, φ of Appendix B.1) versus '(weakly) increasing' → 'increasing' is strict (StrictMonoOn), '(weakly) increasing' is MonotoneOn; reason: the paper marks weak monotonicity explicitly as '(weakly)' and calls h 'strictly increasing' in the proofs of Lemmas 4.3 and C.2 (p. 37)
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Proposition B.5, p. 34

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

/-- Proposition B.5 (arXiv:2605.11350v2, p. 34). With exogenous transition rates `λ_k > 0` and
`μ > 0` (Appendix B.7, states `s₁ ≤ ⋯ ≤ s_N`, `N ≥ 2`), the steady-state effort and productivity
are `E(a) = ∑_i π_i (x⋆ − h(s_i, a))⁺` and `P(a) = ∑_i π_i max(p(x⋆), p(h(s_i, a)))`. -/
theorem proposition_B_5 (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (lamk : ℕ → ℝ) (μ : ℝ) (N : ℕ)
    (s : ℕ → ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ) (hh : IsInteraction h)
    (hlamk : ∀ k ∈ Finset.Icc 1 N, 0 < lamk k) (hμ : 0 < μ) (hN : 2 ≤ N)
    (hs : ∀ i ∈ Finset.Icc 1 N, 0 ≤ s i) (hmono : ∀ i, 1 ≤ i → i < N → s i ≤ s (i + 1))
    (a : ℝ) (ha : 0 ≤ a) :
    effortExo p h γ lamk μ N s a =
        ∑ i ∈ Finset.Icc 1 N, stationary N lamk μ i * max (xstar p γ - h (s i) a) 0 ∧
      prodExo p h γ lamk μ N s a =
        ∑ i ∈ Finset.Icc 1 N, stationary N lamk μ i * max (p (xstar p γ)) (p (h (s i) a)) := by sorry

end HumanAIProd
