-- Prove2me | solution 3 for PretorsionImageClosed.Statement.PretorsionTheory.le_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:20.40149+00:00
-- url     : https://prove2.me/submissions/31e1a3f9-1feb-480b-a703-0a2a95cd69af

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold P.LE; first | tauto | simp_all | grind | aesop)
