-- Prove2me | Theorems.hex_2f.hex_bc.Thm_MarshallHall_basis_retraction_loop_of_subquiver_path
-- name    : MarshallHall.basis_retraction_loop_of_subquiver_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:17.115155+00:00
-- url     : https://prove2.me/theorems/2fbca27f-342d-58fa-96de-09e6c4dfe2b3
-- title:
--   Marshall Hall: basis retraction loop of subquiver path
-- statement:
--   The Marshall Hall construction uses the basis retraction loop of subquiver path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L203-L243
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L203-L243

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

theorem MarshallHall.basis_retraction_loop_of_subquiver_path
    {T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G))}
    [Arborescence T]
    (P : Set (Quiver.Total (IsFreeGroupoid.Generators G)))
    (Q : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G)))
    (hQ : ∀ {a b : Symmetrify (IsFreeGroupoid.Generators G)}
      (e : a ⟶ b), e ∈ Q a b → positiveEdgeOfSym e ∈ P)
    {a : Q} (p : @Path (WideSubquiver.toType
      (Symmetrify (IsFreeGroupoid.Generators G)) Q) Q.quiver
      (show Q from root T) a) :
    retractBasisElement (spanningTreeBasis T) (basisSupport (T := T) P)
        (IsFreeGroupoid.SpanningTree.loopOfHom T
          (symPathHom (forgetSubquiverPath p))) =
      IsFreeGroupoid.SpanningTree.loopOfHom T
        (symPathHom (forgetSubquiverPath p)) := by sorry
