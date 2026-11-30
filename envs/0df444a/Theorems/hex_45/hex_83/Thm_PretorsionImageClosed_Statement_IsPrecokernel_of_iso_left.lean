-- Prove2me | Theorems.hex_45.hex_83.Thm_PretorsionImageClosed_Statement_IsPrecokernel_of_iso_left
-- name    : PretorsionImageClosed.Statement.IsPrecokernel.of_iso_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T01:56:09.197843+00:00
-- url     : https://prove2.me/theorems/45830359-49c1-4048-b19e-fc20a905047a
-- title:
--   Is Precokernel: of iso left
-- statement:
--   The Is Precokernel construction uses the of iso left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Pretorsion/Basic.lean#L68-L73
-- source:
--   https://github.com/haruhisa-enomoto/pretorsion-image-closed/blob/e803b5d1325bc1ce2b779efbff157b6cd3234bc8/PretorsionImageClosed/Pretorsion/Basic.lean#L68-L73

module
public import Definitions.hex_f1.hex_61.Def_PretorsionImageClosed_Subcategories_Basic
public import Definitions.hex_10.hex_d4.Def_PretorsionImageClosed_Pretorsion_Basic
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits ZeroObject
open PretorsionImageClosed.Statement
variable {C : Type*} [Category C] {Z : ObjectProperty C}

theorem PretorsionImageClosed.Statement.IsPrecokernel.of_iso_left {T T' X F : C} {u : T ⟶ X} {v : X ⟶ F}
    (h : IsPrecokernel Z u v) (e : T' ≅ T) : IsPrecokernel Z (e.hom ≫ u) v := by sorry
