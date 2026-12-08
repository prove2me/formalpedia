-- Prove2me | solution 3 for PretorsionImageClosed.Statement.PretorsionTheory.meet_F
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:58:54.425963+00:00
-- url     : https://prove2.me/submissions/4971fcd9-5ee5-4eb1-9091-787f2f9d32a4

module
public import Definitions.hex_88.hex_9f.Def_PretorsionImageClosed_Pretorsion_Partners
public import Definitions.hex_e6.hex_f7.Def_PretorsionImageClosed_Pretorsion_Duality
public import Definitions.hex_52.hex_f8.Def_PretorsionImageClosed_Pretorsion_Lattice
public import Theorems.hex_52.hex_2f.Thm_PretorsionImageClosed_Statement_Subcategory_IsImageClosed_iInf

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed PretorsionImageClosed.Statement
open CategoryTheory Limits Subcategory
variable {C : Type*} [Category C] [Abelian C]
variable [HasLength C]
open PretorsionImageClosed.Statement.PretorsionTheory
theorem solution (S : Set (PretorsionTheory C)) :
    (meet S).F = Subcategory.iInf (fun F : MeetPartners S => F.1) := by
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
  | (try unfold MeetPartners; first | rfl | ring | abel | norm_num | simp_all | grind)
