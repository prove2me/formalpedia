-- Prove2me | Theorems.hex_29.hex_82.Thm_SwitchbackFLD_exists_bounded_optimal_value
-- name    : SwitchbackFLD.exists_bounded_optimal_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:54:38.516972+00:00
-- url     : https://prove2.me/theorems/2982fb99-5ab5-509a-bb31-594e5d106d71
-- title:
--   Existence of a bounded measurable buyer value for the switchback kernel
-- statement:
--   Let $v\ge0$ be the buyer's value, $\gamma\in[0,1]$ her patience, and $\delta\in[0,1]$ the ending probability. For any experimental price law and any post-experiment belief kernel, the Bellman equation admits a measurable value function on histories satisfying
--   $$
--   0\le J(h)\le v.
--   $$
--
--   This existence result gives a witness for the optimal decision in the finite and perpetual experimental models. The endpoint $\gamma=1$ is included for existence alone.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, equilibrium behavior p. 11, Bellman equation and Assumption 5 p. 14. Extension to patience one for existence.

import Definitions.hex_40.hex_e0.Def_SwitchbackFLD_BuyerModel
open SwitchbackFLD

theorem SwitchbackFLD.exists_bounded_optimal_value {K : ℕ} (S q : Fin (K+1) → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (δ v γ : ℝ) (hδ : δ ∈ Set.Icc 0 1) (hv : 0 ≤ v) (hγ : γ ∈ Set.Icc 0 1) (b : PostBelief) :
    ∃ J, IsOptimalValue S q δ v γ b J ∧ ∀ n h, J n h ∈ Set.Icc 0 v := by sorry
