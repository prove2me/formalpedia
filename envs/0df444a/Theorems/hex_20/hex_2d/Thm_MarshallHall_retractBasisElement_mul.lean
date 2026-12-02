-- Prove2me | Theorems.hex_20.hex_2d.Thm_MarshallHall_retractBasisElement_mul
-- name    : MarshallHall.retractBasisElement_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:08:28.940783+00:00
-- url     : https://prove2.me/theorems/202d9243-3e71-589b-bb07-43924184abc1
-- title:
--   Marshall Hall: retract Basis Element mul
-- statement:
--   The Marshall Hall construction uses the retract Basis Element mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L95-L102
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L95-L102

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

theorem MarshallHall.retractBasisElement_mul {X K : Type u} [Group K]
    (B : FreeGroupBasis X K) (Y : Set X) (z w : K) :
    retractBasisElement B Y (z * w) =
      retractBasisElement B Y z * retractBasisElement B Y w := by sorry
