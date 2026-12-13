-- Prove2me | solution 2 for BSLambda.PartialAssign.proj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:18.74556+00:00
-- url     : https://prove2.me/submissions/94c0e1b4-1f7f-4397-a2d7-5ed3fe122620

module
public import Definitions.hex_82.hex_8b.Def_LeanPool_BlockSpectralSensitivity_Defs_Cube
public import Definitions.hex_fc.hex_b9.Def_LeanPool_BlockSpectralSensitivity_Defs_Subcube
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.PartialAssign
variable {V : Type*}
theorem solution (P : PartialAssign V) (x : Input V) (v : V) :
    P.proj x v = (P v).getD (x v) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold P.proj; try unfold getD; first | rfl | simp_all | ring | omega | grind | aesop)
