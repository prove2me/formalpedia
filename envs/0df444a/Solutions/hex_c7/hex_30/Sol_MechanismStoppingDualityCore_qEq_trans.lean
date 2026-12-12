-- Prove2me | solution 1 for MechanismStoppingDualityCore.qEq_trans
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:05:07.342502+00:00
-- url     : https://prove2.me/submissions/bd9bc92c-e5cc-4999-9733-01daae9bc022

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM
import Theorems.hex_09.hex_5a.Thm_MechanismStoppingDualityCore_den_int_pos
import Theorems.hex_50.hex_5d.Thm_MechanismStoppingDualityCore_int_mul_right_cancel

open MechanismStoppingDualityCore

theorem solution {a b c : RatQ} (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  unfold qEq at *
  have hb := den_int_pos b
  apply int_mul_right_cancel hb
  calc
    a.num * (c.den : Int) * (b.den : Int)
      = (a.num * (b.den : Int)) * (c.den : Int) := by grind
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by grind
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int)   := by grind
