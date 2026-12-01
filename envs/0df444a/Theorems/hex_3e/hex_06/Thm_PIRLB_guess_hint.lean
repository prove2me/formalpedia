-- Prove2me | Theorems.hex_3e.hex_06.Thm_PIRLB_guess_hint
-- name    : PIRLB.guess_hint
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T14:53:40.164236+00:00
-- url     : https://prove2.me/theorems/3e06f761-251d-5021-ad3d-06b555eab514
-- title:
--   Guessing the hint
-- statement:
--   For every $(n,k,t,h)$-dual PIR there are a leakage function $A_1 : \{0,1\}^n \to \{0,1\}^t$ and a predictor $A_2 : [n]^k \times \{0,1\}^t \to \{0,1\}^k$ with
--
--   $$
--   \Pr[R = D[Q]] \;\le\; 2^h \cdot \Pr_{D,Q}\big[A_2(Q, A_1(D)) = D[Q]\big].
--   $$
--
--   An $h$-bit hint can raise the success probability of subkey prediction by at most a factor $2^h$, even with shared randomness.

import Definitions.hex_f3.hex_64.Def_PIRLB
open Filter Topology

namespace PIRLB

theorem guess_hint {n k t h : ℕ} (T : DualPIR n k t h) :
    ∃ (A₁ : DB n → Fin (2 ^ t)) (A₂ : Batch n k → Fin (2 ^ t) → Fin k → Bool),
      T.success ≤ (2 : ℝ) ^ h * subkeySuccess A₁ A₂ := by
  sorry

end PIRLB
