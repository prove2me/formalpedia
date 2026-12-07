-- Prove2me | solution 2 for PretorsionImageClosed.Statement.PretorsionTheory.le_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:03:30.348493+00:00
-- url     : https://prove2.me/submissions/41d62556-5118-46d7-a72c-a9763bc6f9f3

module
public import Definitions.hex_88.hex_9f.Def_PretorsionImageClosed_Pretorsion_Partners
public import Definitions.hex_e6.hex_f7.Def_PretorsionImageClosed_Pretorsion_Duality
public import Definitions.hex_52.hex_f8.Def_PretorsionImageClosed_Pretorsion_Lattice
public import Theorems.hex_3a.hex_6f.Thm_PretorsionImageClosed_Statement_Subcategory_le_iff

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed PretorsionImageClosed.Statement
open CategoryTheory Limits Subcategory
variable {C : Type*} [Category C] [Abelian C]
theorem solution {P Q : PretorsionTheory C} : P ≤ Q ↔ P.LE Q := by 
  exact Iff.rfl
