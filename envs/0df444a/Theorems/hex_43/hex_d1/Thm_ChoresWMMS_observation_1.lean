-- Prove2me | Theorems.hex_43.hex_d1.Thm_ChoresWMMS_observation_1
-- name    : ChoresWMMS.observation_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:02.44842+00:00
-- url     : https://prove2.me/theorems/43d1e1ea-fa57-5fba-a8c1-1b1143ff41d3
-- title:
--   Observation 1 — B_{i+1} goes to the first i groups (corrected: M_i^2 cost)
-- statement:
--   For $0<\epsilon<1$, every integer $k>4/\epsilon^2$ and an allocation of the Theorem 4 instance that is $\beta$-WMMS for some $\beta<2-\epsilon$: for each $i\in[k-1]$, every item of $B_{i+1}$ is allocated to an agent of $G_1\cup\dots\cup G_i$. (As in the paper, the observation is a step of the proof by contradiction of Theorem 4: by Theorem 4 no such allocation exists, so the hypothesis never holds.)
--
--   Differences from the source:
--   - correction: p. 16: a group-i agent pays 2^{i−2}/(2n_i) = w_i on M_i^2 (the formula equals w_i/2) → a group-i agent pays w_i on M_i^2 (T4.cost); reason: Figure 2 (bar w_i over M_i^2), Lemma 2's partition (each agent of G_i gets one item of M_i^2 at cost equal to her weight), Property 2 (v_{i+1}(e') = w_{i+1} > w_{i+1}/2 on M^2_{i+1}) and Claim 13's estimate v_p(M_p^2) = 2^{p−2} all use w_i; with w_i/2 Property 2 fails
--   - reading: 'let k > 4/ϵ² be a sufficiently large integer' → every integer k > 4/ϵ² (with the implied instance [NeZero k]); reason: the proof uses only k > 4/ϵ² and Δ = 2^k (planning decision)
--   - encoding: arbitrary partitions M_i = M_i^1 ∪ M_i^2 and arbitrary T_i ⊆ M_i^1 → M_i^1 and M_i^2 are separate index blocks and T_i is the first |T_i| items of M_i^1; reason: all choices give isomorphic instances
--   - encoding: 'an allocation A whose approximation ratio α < 2 − ϵ' → A is β-WMMS for some β < 2 − ϵ; reason: same condition
-- source:
--   arXiv:2510.06581v2, Observation 1, p. 32

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

/-- Observation 1 (arXiv:2510.06581v2, p. 32): in the instance of Theorem 4 (`0 < ϵ < 1`, integer
`k > 4/ϵ²`), in an allocation that is `β`-WMMS for some `β < 2 − ϵ`, for each `i ∈ [k − 1]` all
items of `B_{i+1}` are allocated to agents of `G_1 ∪ ⋯ ∪ G_i`. -/
theorem observation_1 (ϵ : ℝ) (hϵ0 : 0 < ϵ) (hϵ1 : ϵ < 1) (k : ℕ) [NeZero k]
    (hk : 4 / ϵ ^ 2 < k) (A : T4Item k → T4Agent k) (β : ℝ) (hβ : β < 2 - ϵ)
    (hA : IsApproxWMMS (thm4Instance k) β A) (i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k - 1)
    (x : T4Item k) (hx : T4.inB (i + 1) x = true) :
    T4.agentGroup (A x) ≤ i := by sorry

end ChoresWMMS
