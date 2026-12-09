-- Prove2me | solution 1 for IntegralResistanceCore.balanced_bipartite_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:12:00.953541+00:00
-- url     : https://prove2.me/submissions/1a173b3e-f57f-433d-a479-208485bfb738

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore
theorem solution (a : Nat) :
    2 * (a * a) ∣ 2 * (a * a) * (4 * a - 3) := by
  exact Nat.dvd_mul_right _ _
