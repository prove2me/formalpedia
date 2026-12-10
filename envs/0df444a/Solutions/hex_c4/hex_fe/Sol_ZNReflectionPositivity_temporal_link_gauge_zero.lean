-- Prove2me | solution 1 for ZNReflectionPositivity.temporal_link_gauge_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:23:28.762305+00:00
-- url     : https://prove2.me/submissions/07254a59-aefb-44eb-8f54-5b6e6f941331

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (N u_perp l_plus : Int) :
    (u_perp + l_plus - (u_perp + l_plus)) % N = 0 := by
  have h : u_perp + l_plus - (u_perp + l_plus) = 0 := by grind
  rw [h]; exact Int.zero_emod N
