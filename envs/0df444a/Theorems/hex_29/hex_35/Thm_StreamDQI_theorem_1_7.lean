-- Prove2me | Theorems.hex_29.hex_35.Thm_StreamDQI_theorem_1_7
-- name    : StreamDQI.theorem_1_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:52.963688+00:00
-- url     : https://prove2.me/theorems/29356084-1bf1-5aac-b8e9-7e4dcfbc3adc
-- title:
--   Theorem 1.7 (p. 5): classical p-pass space lower bound q^{1+ℓκ(α)}/p·(ℓ log q)^{−C_α ℓ}
-- statement:
--   Let $\alpha\in(3/4,1]$. There is $C_\alpha>0$ such that for all integers $\ell,p\ge1$ and primes $q\ge3$, every randomized $p$-pass classical streaming algorithm with $s$ bits that, in some fixed grouped order, outputs an $\alpha$-approximate maximizer with probability at least $2/3$ on a uniformly random instance $S\sim\mu$ (in particular every algorithm solving $(\alpha,q,\ell)$-HOPI) has $s\ge\frac{q^{1+\ell\kappa(\alpha)}}{p}(\ell\log_2q)^{-C_\alpha\ell}$. Algorithms with $s$ bits are distributions over deterministic $p$-pass machines with $2^s$ states, arbitrary transitions and unlimited time.
--
--   Differences from the source:
--   - generalization: any randomized p-pass algorithm solving (α,q,ℓ)-HOPI (every instance, probability ≥ 0.99) → any algorithm with success probability ≥ 2/3 on S ∼ µ in one fixed grouped order σ; reason: Section 1.1, p. 4: "All our lower bounds hold for uniformly random instances in a fixed grouped order"; p. 25: the bound holds with success probability 2/3; an algorithm solving every instance with probability 0.99 in σ satisfies the hypothesis
--   - generalization: every randomized p-pass classical streaming algorithm using s bits of space → every probability distribution (PMF) over deterministic p-pass machines with 2^s states and arbitrary transition functions of (pass, position, entry, state) and arbitrary output maps; reason: every randomized algorithm with s bits of memory is such a distribution (fix its random choices in advance); the Lean class also allows free randomness and unlimited time, so the lower bound is at least as strong as printed
-- source:
--   arXiv:2610.01902v2, Theorem 1.7, p. 5

import Mathlib
import Definitions.hex_e7.hex_ce.Def_StreamDQI_Streaming

set_option autoImplicit false

namespace StreamDQI

/-- **Theorem 1.7** (arXiv:2610.01902v2, p. 5). Let `α ∈ (3/4, 1]`, integers `ℓ, p ≥ 1` and a prime
`q ≥ 3` be arbitrary. Any randomized `p`-pass classical streaming algorithm solving
`(α, q, ℓ)`-HOPI has space complexity at least `q^{1+ℓκ(α)}/p · (ℓ log q)^{−C_α ℓ}`, where
`C_α > 0` depends only on `α`. Algorithms with `s` bits are distributions over deterministic
`p`-pass machines with `2^s` states, arbitrary transitions and unlimited time. The bound already
holds for uniformly random instances (`S ∼ µ`) in one fixed grouped order with success probability
`2/3` (Section 1.1, p. 4; p. 25); an algorithm solving every instance with probability `0.99` in
that order satisfies this hypothesis. -/
theorem theorem_1_7 (α : ℝ) (hα : 3 / 4 < α) (hα1 : α ≤ 1) :
    ∃ Cα : ℝ, 0 < Cα ∧ ∀ (ℓ p q : ℕ) [Fact q.Prime], 1 ≤ ℓ → 1 ≤ p → 3 ≤ q →
      ∀ (s : ℕ) (σ : StreamOrder q ℓ), IsGroupedOrder σ →
        ∀ A : PMF (DetStreamAlg q ℓ p (2 ^ s)), 2 / 3 ≤ classicalMuSuccess α A σ →
          (q : ℝ) ^ (1 + (ℓ : ℝ) * kappa α) / p * ((ℓ : ℝ) * Real.logb 2 q) ^ (-(Cα * ℓ)) ≤ s := by sorry

end StreamDQI
