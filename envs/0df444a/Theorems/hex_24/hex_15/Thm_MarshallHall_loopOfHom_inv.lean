-- Prove2me | Theorems.hex_24.hex_15.Thm_MarshallHall_loopOfHom_inv
-- name    : MarshallHall.loopOfHom_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:09:04.399441+00:00
-- url     : https://prove2.me/theorems/24159313-db5c-506a-81da-13a88df2839f
-- title:
--   Marshall Hall: loop Of Hom inv
-- statement:
--   The Marshall Hall construction uses the loop Of Hom inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L118-L124
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L118-L124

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

theorem MarshallHall.loopOfHom_inv {T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G))}
    [Arborescence T] {a b : G} (p : a ⟶ b) :
      IsFreeGroupoid.SpanningTree.loopOfHom T (inv p) =
      (IsFreeGroupoid.SpanningTree.loopOfHom T p)⁻¹ := by sorry
