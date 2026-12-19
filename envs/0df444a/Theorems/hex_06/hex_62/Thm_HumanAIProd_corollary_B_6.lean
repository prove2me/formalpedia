-- Prove2me | Theorems.hex_06.hex_62.Thm_HumanAIProd_corollary_B_6
-- name    : HumanAIProd.corollary_B_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:49:48.606058+00:00
-- url     : https://prove2.me/theorems/066211a2-ee14-5bfb-b7b3-67d6e4105c3c
-- title:
--   Corollary B.6 — exogenous rates, h = s + a: E(a) decreases to 0; P(a) is constant on [0, (x⋆ − s_N)⁺], then increasing
-- statement:
--   In the setting of Proposition B.5 with $h(s,a)=s+a$: the steady-state effort $E(a)$ is (weakly) decreasing on $[0,\infty)$ and equals $0$ for all $a$ beyond some $A_0\ge0$; the steady-state productivity $P(a)$ is constant on the initial interval $[0,(x^\star-s_N)^+]$ and (weakly) increasing on $[(x^\star-s_N)^+,\infty)$.
--
--   Differences from the source:
--   - encoding: functions of s, e, x, a ≥ 0 differentiable on [0, ∞) (one-sided at 0) → functions ℝ → ℝ differentiable on ℝ, with sign, monotonicity and concavity required on [0, ∞) only; reason: every such function extends to ℝ (Taylor polynomial at 0) without changing its values or derivatives at points ≥ 0, and the statement only evaluates at points ≥ 0
--   - encoding: limsup_{x→∞} p(x)/x < γ (p. 7) → p(x) ≤ c x for all large x, for some c < γ; reason: equivalent formulations
--   - encoding: π is the steady state of the birth–death chain, given by Equation (2) through Lemma A.1 ([GS01]) → π defined by the closed form (2); reason: Lemma A.1 is quoted from [GS01] and excluded from the mission; (2) is the paper's own formula
--   - encoding: exogenous rates λ_k, μ > 0 and states s₁ ≤ ⋯ ≤ s_N (Appendix B.7, N ≥ 2) → lamk : ℕ → ℝ positive on 1..N, μ > 0, s : ℕ → ℝ nondecreasing on 1..N with s_i ≥ 0; reason: same data
--   - reading: 'P(a) is initially constant and then becomes (weakly) increasing' → P is constant on [0, (x⋆ − s_N)⁺] and weakly increasing on [(x⋆ − s_N)⁺, ∞); reason: the constant phase is where every state exerts effort (Proposition B.5); it is degenerate when s_N ≥ x⋆, where no nondegenerate constant phase exists, so the explicit endpoint is the only true reading of 'initially'
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Corollary B.6, p. 35

import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

namespace HumanAIProd

open Set

/-- Corollary B.6 (arXiv:2605.11350v2, p. 35). With exogenous rates and `h(s, a) = s + a`, the
steady-state effort `E(a)` is (weakly) decreasing in `a` and eventually `0`; the productivity
`P(a)` is constant on the initial interval `[0, (x⋆ − s_N)⁺]` and (weakly) increasing afterwards. -/
theorem corollary_B_6 (p : ℝ → ℝ) (γ : ℝ) (lamk : ℕ → ℝ) (μ : ℝ) (N : ℕ) (s : ℕ → ℝ)
    (hγ : 0 < γ) (hp : IsProductionFn p γ)
    (hlamk : ∀ k ∈ Finset.Icc 1 N, 0 < lamk k) (hμ : 0 < μ) (hN : 2 ≤ N)
    (hs : ∀ i ∈ Finset.Icc 1 N, 0 ≤ s i) (hmono : ∀ i, 1 ≤ i → i < N → s i ≤ s (i + 1)) :
    AntitoneOn (effortExo p (fun s a => s + a) γ lamk μ N s) (Ici 0) ∧
      (∃ A0 : ℝ, 0 ≤ A0 ∧ ∀ a, A0 ≤ a → effortExo p (fun s a => s + a) γ lamk μ N s a = 0) ∧
      (∀ a ∈ Icc 0 (max (xstar p γ - s N) 0),
        prodExo p (fun s a => s + a) γ lamk μ N s a = prodExo p (fun s a => s + a) γ lamk μ N s 0) ∧
      MonotoneOn (prodExo p (fun s a => s + a) γ lamk μ N s) (Ici (max (xstar p γ - s N) 0)) := by sorry

end HumanAIProd
