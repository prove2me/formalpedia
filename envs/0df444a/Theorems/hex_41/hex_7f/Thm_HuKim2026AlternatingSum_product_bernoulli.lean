-- Prove2me | Theorems.hex_41.hex_7f.Thm_HuKim2026AlternatingSum_product_bernoulli
-- name    : HuKim2026AlternatingSum.product_bernoulli
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:49:38.765432+00:00
-- url     : https://prove2.me/theorems/417f6026-bcf5-5c77-90e8-b096ced06ae9
-- title:
--   Equation (6.4): the parity-restricted Bernoulli identity
-- statement:
--   For n >= 1 and rational a, the sum over 0 <= i <= n with n + i odd of C(n, i) B_{n+i}(a) equals one half of the derivative of a^n (a - 1)^n.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 6, equation (6.4)

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem product_bernoulli (n : ℕ) (_hn : 1 ≤ n) (a : ℚ) :
    ∑ i ∈ (range (n + 1)).filter (fun i => Odd (n + i)),
        (n.choose i : ℚ) * (Polynomial.bernoulli (n + i)).eval a =
      1 / 2 * (derivative (X ^ n * (X - 1) ^ n : ℚ[X])).eval a := by
  sorry

end HuKim2026AlternatingSum
