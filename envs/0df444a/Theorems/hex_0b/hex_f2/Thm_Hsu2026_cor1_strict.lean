-- Prove2me | Theorems.hex_0b.hex_f2.Thm_Hsu2026_cor1_strict
-- name    : Hsu2026.cor1_strict
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T08:19:45.025224+00:00
-- url     : https://prove2.me/theorems/0bf2638b-e1c5-5574-8d0a-a58dacc64519
-- title:
--   Corollary 1 (strict case): geometric ergodicity
-- statement:
--   If every two rows of Q^(L)_mu and Q^(L)_nu have common mass at least b for all distributions mu, nu, and d_r(Q^(L)_mu, Q^(L)_nu) <= l ||mu - nu||_1 with 0 <= l < b, then the nonlinear chain has a unique invariant distribution pi and ||T^k(mu) - pi||_1 <= 2 (1 - b + l)^floor(k/L) for every mu and k.
-- source:
--   S.-P. Hsu, Cross-Sarymsakov Conditions for Ergodicity of Nonlinear Markov Chains, arXiv:2612.09423v1 (2026), Corollary 1, (32)-(33); Theorem 1, (17)-(19)

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib

namespace Hsu2026

theorem cor1_strict {n : ℕ} (hn : 2 ≤ n) (P : (Fin n → ℝ) → Mat n)
    (hP : ∀ μ, IsProbRow μ → IsStochastic (P μ)) (L : ℕ) (b ℓ : ℝ)
    (hov : ∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
      b ≤ overlap (prodSeq P L μ i) (prodSeq P L ν j))
    (hsens : ∀ μ ν, IsProbRow μ → IsProbRow ν →
      rowDist (prodSeq P L μ) (prodSeq P L ν) ≤ ℓ * l1norm (μ - ν))
    (hℓ0 : 0 ≤ ℓ) (hℓb : ℓ < b) :
    ∃ π, IsProbRow π ∧ chainMap P π = π ∧
      (∀ π', IsProbRow π' → chainMap P π' = π' → π' = π) ∧
      ∀ μ, IsProbRow μ → ∀ k : ℕ, l1norm ((chainMap P)^[k] μ - π) ≤ 2 * (1 - b + ℓ) ^ (k / L) := by sorry

end Hsu2026
