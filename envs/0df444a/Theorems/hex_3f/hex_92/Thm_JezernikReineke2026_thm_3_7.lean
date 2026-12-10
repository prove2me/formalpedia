-- Prove2me | Theorems.hex_3f.hex_92.Thm_JezernikReineke2026_thm_3_7
-- name    : JezernikReineke2026.thm_3_7
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:56:49.358278+00:00
-- url     : https://prove2.me/theorems/3f92cc8e-d5a7-5952-8fa9-eed325538dea
-- title:
--   Theorem 3.7: non-optimal expansion along Fibonacci dimensions
-- statement:
--   Let k = 2 and n_j = 2 F_{2j}. The probability 1 - p_j that a random pair is not an eps_opt-expander satisfies lambda_q/(1 + lambda_q) <= liminf (1 - p_j) <= limsup (1 - p_j) <= lambda_q, where lambda_q = C_q^2 / q; stated as: for every delta > 0, eventually lambda_q/(1 + lambda_q) - delta <= 1 - p_j <= lambda_q + delta.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, Theorem 3.7

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem thm_3_7 (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    ∀ δ > 0, ∀ᶠ j in Filter.atTop,
      lam (Fintype.card F) / (1 + lam (Fintype.card F)) - δ ≤
          failProb F 2 (2 * Nat.fib (2 * j)) (epsOpt 2) ∧
        failProb F 2 (2 * Nat.fib (2 * j)) (epsOpt 2) ≤ lam (Fintype.card F) + δ := by
  sorry

end JezernikReineke2026
