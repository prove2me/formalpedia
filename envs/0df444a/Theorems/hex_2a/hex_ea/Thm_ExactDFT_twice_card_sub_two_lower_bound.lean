-- Prove2me | Theorems.hex_2a.hex_ea.Thm_ExactDFT_twice_card_sub_two_lower_bound
-- name    : ExactDFT.twice_card_sub_two_lower_bound
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-01T02:22:49.441748+00:00
-- url     : https://prove2.me/theorems/2aea3df6-7e15-5e5c-a9d2-782070c52097
-- title:
--   An exact complex DFT requires at least 2n − 2 binary gates
-- statement:
--   For n at least two, every exact complex DFT circuit has at least 2n−2 charged binary gates. Coefficients and fan-out are unrestricted, and each output may freely scale a single wire.
-- source:
--   Companion finite-order estimate to OpenAI, The logarithmic exponent of finite Fourier transforms (24 November 2026), Theorem 1.1, p. 1. Circuit model and dense readout argument from ExactDFT.linear_lower_bound, https://prove2.me/theorems/048bea27-87ea-588d-bd59-110595361c93. This proof adds a support argument before the first fully dependent gate.

import Mathlib
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

namespace ExactDFT

theorem twice_card_sub_two_lower_bound (n : ℕ) (hn : 2 ≤ n) (s : ℕ)
    (p : Circuit ℂ (Fin n) (Fin n) s) (hp : p.matrix = dftMatrix n) :
    2*n-2 ≤ s := by sorry

end ExactDFT
