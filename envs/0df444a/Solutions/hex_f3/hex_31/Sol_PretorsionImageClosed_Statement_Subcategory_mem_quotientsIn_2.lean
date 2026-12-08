-- Prove2me | solution 2 for PretorsionImageClosed.Statement.Subcategory.mem_quotientsIn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:10.041481+00:00
-- url     : https://prove2.me/submissions/b6325ce1-3350-4f1e-a039-b1c48beb43d1

module
public import Definitions.hex_f1.hex_61.Def_PretorsionImageClosed_Subcategories_Basic
public import Definitions.hex_18.hex_71.Def_PretorsionImageClosed_Length_Basic
public import Definitions.hex_bd.hex_b3.Def_PretorsionImageClosed_Subobjects_Preimage
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Definitions.hex_0a.hex_77.Def_PretorsionImageClosed_Subcategories_Trace
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits Statement ZeroObject
variable {C : Type*} [Category C] [Abelian C]
open PretorsionImageClosed.Statement PretorsionImageClosed.Statement.Subcategory
variable (T : Subcategory C) (X : C)
variable (F : Subcategory C)
theorem solution {K : Subobject X} : K ∈ F.quotientsIn X ↔ F.prop (cokernel K.arrow) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold F.quotientsIn; try unfold F.prop; try unfold cokernel; first | tauto | simp_all | grind | aesop)
