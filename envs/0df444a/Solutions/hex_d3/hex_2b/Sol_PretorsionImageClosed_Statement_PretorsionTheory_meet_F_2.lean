-- Prove2me | solution 2 for PretorsionImageClosed.Statement.PretorsionTheory.meet_F
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:54:32.680485+00:00
-- url     : https://prove2.me/submissions/eb0ba643-d8cf-49fe-b9a8-02d9d4737470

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
