-- Prove2me | Theorems.hex_45.hex_55.Thm_MarshallHall_symPathHom_forget_cast_apply
-- name    : MarshallHall.symPathHom_forget_cast_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:16.468256+00:00
-- url     : https://prove2.me/theorems/4555ea49-74d6-5745-b267-f3589effb64e
-- title:
--   Marshall Hall: sym Path Hom forget cast apply
-- statement:
--   The Marshall Hall construction uses the sym Path Hom forget cast apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L64-L76
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L64-L76

import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
attribute [local instance] _p2m_inst_isIso_of_symm
set_option backward.isDefEq.respectTransparency false

theorem MarshallHall.symPathHom_forget_cast_apply
    {G : Type u} [Groupoid G] [IsFreeGroupoid G]
    {P : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G))}
    {a a' b b' : P} {R : Type u}
    (f : ∀ {x y : G}, (x ⟶ y) → R)
    (p : @Path P P.quiver a b) (ha : a = a') (hb : b = b') :
    f (symPathHom (G := G)
      (forgetSubquiverPath (P := P) (p.cast ha hb))) =
    f (symPathHom (G := G)
      (forgetSubquiverPath (P := P) p)) := by sorry
