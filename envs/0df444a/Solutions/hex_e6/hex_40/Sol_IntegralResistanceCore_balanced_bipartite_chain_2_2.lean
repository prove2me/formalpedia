-- Prove2me | solution 2 for IntegralResistanceCore.balanced_bipartite_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:14:39.980125+00:00
-- url     : https://prove2.me/submissions/f3cfa0aa-64d1-4c4a-973c-5030c57be2b0

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem solution (a : Nat) :
    2 * (a * a) ∣ 2 * (a * a) * (4 * a - 3) :=
  Nat.dvd_mul_right _ _
