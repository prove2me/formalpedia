-- Prove2me | solution 1 for ZNReflectionPositivity.fixed_link_fixed_point_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:20:39.815236+00:00
-- url     : https://prove2.me/submissions/0e96e63a-73d4-4f00-ae39-5d37d7eac156

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH
import Theorems.hex_47.hex_51.Thm_ZNReflectionPositivity_nat_pow_lt_pow_of_lt

open ZNReflectionPositivity

theorem solution (N Ep E0 : Nat) (hN : 2 ≤ N) (hE0 : 1 ≤ E0) :
    N ^ Ep < N ^ (Ep + E0) := by
  exact nat_pow_lt_pow_of_lt hN (by omega)
