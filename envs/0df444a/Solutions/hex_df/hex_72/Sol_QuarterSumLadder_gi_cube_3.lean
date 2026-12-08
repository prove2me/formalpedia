-- Prove2me | solution 3 for QuarterSumLadder.gi_cube
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:19.615805+00:00
-- url     : https://prove2.me/submissions/7abbe9f2-73d9-45d7-8a9e-9232c213da5b

module
public import Definitions.hex_6b.hex_d0.Def_QuarterSumLadder_Classes
public import Definitions.hex_77.hex_c2.Def_QuarterSumLadder_Counts
set_option autoImplicit true
@[expose] public section
public section
open QuarterSumLadder
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
theorem solution : gi ^ 3 = -gi := by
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
