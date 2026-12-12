-- Prove2me | solution 1 for IsingPottsLadderV4.sq_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:41:06.160741+00:00
-- url     : https://prove2.me/submissions/aac9706b-8e5f-445d-9745-2560677b4d67

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (x : Int) : x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact hx
    · have hpos : 0 < x * x := by
        by_cases hp : 0 < x
        · exact Int.mul_pos hp hp
        · have hn : 0 < -x := by omega
          have hm := Int.mul_pos hn hn
          have heq : (-x) * (-x) = x * x := by grind
          omega
      omega
  · intro h; subst h; rfl
