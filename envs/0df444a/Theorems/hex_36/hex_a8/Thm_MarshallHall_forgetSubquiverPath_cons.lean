-- Prove2me | Theorems.hex_36.hex_a8.Thm_MarshallHall_forgetSubquiverPath_cons
-- name    : MarshallHall.forgetSubquiverPath_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:08:30.677228+00:00
-- url     : https://prove2.me/theorems/36a87cf3-894f-56a7-b972-90738e0116b9
-- title:
--   Marshall Hall: forget Subquiver Path cons
-- statement:
--   The Marshall Hall construction uses the forget Subquiver Path cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L58-L61
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L58-L61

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

theorem MarshallHall.forgetSubquiverPath_cons {V : Type u} [Quiver V]
    {P : WideSubquiver V} {a b c : P}
    (p : @Path P P.quiver a b) (e : b ⟶ c) :
    forgetSubquiverPath (p.cons e) = (forgetSubquiverPath p).cons e.1 := by sorry

attribute [defeq] MarshallHall.forgetSubquiverPath_cons
