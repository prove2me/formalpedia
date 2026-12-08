-- Prove2me | solution 3 for Scott1980.Neighborhood.triSys_master
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:17:12.108199+00:00
-- url     : https://prove2.me/submissions/8f4c56e3-e654-49ca-8db0-5a31c8bb31ae

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
theorem solution : triSys.master = (Set.univ : Set (Fin 3)) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
