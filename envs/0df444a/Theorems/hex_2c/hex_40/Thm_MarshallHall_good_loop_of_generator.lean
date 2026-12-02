-- Prove2me | Theorems.hex_2c.hex_40.Thm_MarshallHall_good_loop_of_generator
-- name    : MarshallHall.good_loop_of_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:29.474675+00:00
-- url     : https://prove2.me/theorems/2c409cfd-e599-561b-a173-cbf9aa722b9b
-- title:
--   Marshall Hall: good loop of generator
-- statement:
--   The Marshall Hall construction uses the good loop of generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Completion.lean#L472-L518
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/Completion.lean#L472-L518

import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
import Definitions.hex_40.hex_58.Def_MarshallHall_FiniteCore
import Definitions.hex_c9.hex_60.Def_MarshallHall_Completion
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.ActionCategory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {α : Type u} [DecidableEq α]
set_option backward.isDefEq.respectTransparency false

theorem MarshallHall.good_loop_of_generator
    {O : Type u} [MulAction (FreeGroup α) O]
    [IsFreeGroupoid (ActionCategory (FreeGroup α) O)]
    (H : Subgroup (FreeGroup α)) (q : O → LeftCosetQuotient H)
    (P : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators
      (ActionCategory (FreeGroup α) O))))
    (r : P)
    [@RootedConnected (WideSubquiver.toType
      (Symmetrify (IsFreeGroupoid.Generators (ActionCategory (FreeGroup α) O))) P)
      P.quiver r]
    (hP : ∀ {a b} (f : a ⟶ b), f ∈ P a b → goodSymmetricEdge H q f)
    {a b : IsFreeGroupoid.Generators (ActionCategory (FreeGroup α) O)}
    (e : a ⟶ b) (he : goodGeneratorEdge H q e) :
    let T := flatGeodesicSubtree P r
    leftMulEquiv H
        (IsFreeGroupoid.SpanningTree.loopOfHom T
          (IsFreeGroupoid.of e)).val (q (root T).back) = q (root T).back := by sorry
