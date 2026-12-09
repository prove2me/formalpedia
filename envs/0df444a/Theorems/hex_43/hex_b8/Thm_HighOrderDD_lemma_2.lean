-- Prove2me | Theorems.hex_43.hex_b8.Thm_HighOrderDD_lemma_2
-- name    : HighOrderDD.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:23:25.317993+00:00
-- url     : https://prove2.me/theorems/43b86ac8-aa9f-5c3d-8df3-71985dc850dd
-- title:
--   Lemma 2 ($\Omega(K)$ lower bound on the number of sign changes)
-- statement:
--   Let $r,K\ge0$, let $0<\tau_1<\cdots<\tau_r<1$, and let $y$ be a function that on $[0,1]$ is constant, equal to $s_k\in\{1,-1\}$, on each open segment $(\tau_k,\tau_{k+1})$ ($\tau_0=0$, $\tau_{r+1}=1$); in particular every piecewise-constant $y:[0,1]\to\{\pm1\}$ with $r$ sign changes on $(0,1)$ is of this form, taking the $\tau_k$ to be its sign changes. If
--   $$\int_0^1 y(\tau)\tau^m\,d\tau=0\qquad(m=0,1,\dots,K-1),$$
--   then $r\ge K$.
--
--   Differences from the source:
--   - generalization: y with r sign changes on (0,1) → y constant (= ±1) on the open segments cut out by r breakpoints 0 < τ_1 < … < τ_r < 1; consecutive values may coincide; reason: a function with r sign changes satisfies the hypothesis with its sign-change points as breakpoints, so the conclusion r ≥ K specializes to the printed lemma
--   - generalization: y : [0,1] → {±1} → y : ℝ → ℝ, its values at the r breakpoints and outside [0,1] unconstrained; reason: finitely many points do not change the integrals in (11)
-- source:
--   Kim and Marvian, arXiv:2602.05343v2, Lemma 2, p. 4

import Mathlib
import Definitions.hex_a3.hex_56.Def_HighOrderDD_Switching

set_option autoImplicit false

namespace HighOrderDD

/-- **Lemma 2** (Ω(K) lower bound, arXiv:2602.05343v2, p. 4). Let `y` be piecewise constant on
`[0, 1]` with values `±1`, constant on the open segments cut out by `r` points
`0 < τ_1 < ⋯ < τ_r < 1` (in particular, `y` may have `r` sign changes there). If
`∫_0^1 y(τ) τ^m dτ = 0` for `m = 0, 1, …, K - 1`, then `r ≥ K`. -/
theorem lemma_2 (K r : ℕ) (τ : Fin r → ℝ) (hτ : IsPulseTimes τ) (s : Fin (r + 1) → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) (y : ℝ → ℝ)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, (∀ i, t ≠ τ i) → y t = s (segIndex τ t))
    (hmom : ∀ m < K, moment y m = 0) : K ≤ r := by sorry

end HighOrderDD
