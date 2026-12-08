-- Prove2me | solution 3 for Scott1980.Neighborhood.Example23.scan_append_falseTrue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:05.101353+00:00
-- url     : https://prove2.me/submissions/b45153d1-7a06-4b6b-810c-2bc2d70f971d

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example23
open Scott1980.Neighborhood NeighborhoodSystem ExampleB
theorem solution (τ : Str) : scan ([false, true] ++ τ) = some false := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold scan; try unfold false; try unfold true; first | rfl | ring | abel | norm_num | simp_all | grind)
