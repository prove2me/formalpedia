-- Prove2me | Theorems.hex_33.hex_a1.Thm_PIRLB_subkey_bound
-- name    : PIRLB.subkey_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T14:54:03.367274+00:00
-- url     : https://prove2.me/theorems/33a110b2-c992-5a8d-841b-b788c2574882
-- title:
--   Subkey prediction bound
-- statement:
--   There is $N$ such that for all $n \ge N$ and all $t, k$ with $2t \le n$ and $1000 \log_2 n \le k \le 0.19 n$, every leakage function $A_1 : \{0,1\}^n \to \{0,1\}^t$ and predictor $A_2$ satisfy
--
--   $$
--   \Pr_{D,Q}\big[A_2(Q, A_1(D)) = D[Q]\big] \;\le\; 2^{-0.15 k},
--   $$
--
--   where $D$ is uniform in $\{0,1\}^n$ and $Q$ is uniform in $[n]^k$.
--
--   Leaking up to half of an $n$-bit key lets an adversary predict $k$ random positions only with probability exponentially small in $k$.

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

theorem subkey_bound : ∃ N : ℕ, ∀ n ≥ N, ∀ t k : ℕ, 2 * t ≤ n →
    1000 * Real.logb 2 n ≤ k → (k : ℝ) ≤ 0.19 * n →
    ∀ (A₁ : DB n → Fin (2 ^ t)) (A₂ : Batch n k → Fin (2 ^ t) → Fin k → Bool),
      subkeySuccess A₁ A₂ ≤ (2 : ℝ) ^ (-(0.15 * (k : ℝ))) := by
  sorry

end PIRLB
