-- Prove2me | solution 1 for OpenAISunflowersSharpExt.vXor_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:06:03.612627+00:00
-- url     : https://prove2.me/submissions/0f1f2514-d950-47c5-ad85-1a228a255972

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_89.hex_b2.Thm_OpenAISunflowersSharpExt_bool_xor_eq_false
import Theorems.hex_bc.hex_1c.Thm_OpenAISunflowersSharpExt_vXor_self

open OpenAISunflowersSharpExt

theorem solution {b : Nat} (u v : Vec2 b) : vXor u v = vZero ↔ u = v := by
  constructor
  · intro h
    funext i
    exact bool_xor_eq_false (u i) (v i) (congrFun h i)
  · intro h
    subst h
    exact vXor_self u
