-- Prove2me | solution 1 for MarshallHall.basis_retraction_loop_of_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:09:32.674575+00:00
-- url     : https://prove2.me/submissions/6d2baf32-21c3-4b64-af10-d73129a9484f

import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
import Theorems.hex_f8.hex_17.Thm_MarshallHall_retractBasisElement_one
import Theorems.hex_4c.hex_f2.Thm_MarshallHall_spanningTreeBasis_apply


set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
attribute [local instance] _p2m_inst_isIso_of_symm
set_option backward.isDefEq.respectTransparency false
namespace MarshallHall
theorem _root_.solution
    {T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G))}
    [Arborescence T]
    (P : Set (Quiver.Total (IsFreeGroupoid.Generators G)))
    {a b : IsFreeGroupoid.Generators G} (e : a ⟶ b)
    (heP : ⟨a, b, e⟩ ∈ P) :
    retractBasisElement (spanningTreeBasis T) (basisSupport (T := T) P)
      (IsFreeGroupoid.SpanningTree.loopOfHom T (IsFreeGroupoid.of e)) =
      IsFreeGroupoid.SpanningTree.loopOfHom T (IsFreeGroupoid.of e) := by
  let B := spanningTreeBasis T
  let X := ((wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T))ᶜ :
      Set (Quiver.Total (IsFreeGroupoid.Generators G)))
  let Y := basisSupport (T := T) P
  by_cases heT : e ∈ wideSubquiverSymmetrify T a b
  · rw [IsFreeGroupoid.SpanningTree.loopOfHom_eq_id T e heT]
    exact retractBasisElement_one B Y
  · let x : X := ⟨⟨a, b, e⟩, by
      change ¬ e ∈ wideSubquiverSymmetrify T a b
      exact heT⟩
    have hxY : x ∈ Y := by
      change (⟨a, b, e⟩ : Quiver.Total (IsFreeGroupoid.Generators G)) ∈ P
      exact heP
    have hBx : B x = IsFreeGroupoid.SpanningTree.loopOfHom T
        (IsFreeGroupoid.of e) := by
      exact spanningTreeBasis_apply T x
    have hrepr : B.repr (IsFreeGroupoid.SpanningTree.loopOfHom T
        (IsFreeGroupoid.of e)) = FreeGroup.of x := by
      rw [← hBx]
      exact B.repr_apply_coe x
    calc
      retractBasisElement B Y (IsFreeGroupoid.SpanningTree.loopOfHom T
          (IsFreeGroupoid.of e)) =
          subsetBasisHom B Y (FreeGroup.of ⟨x, hxY⟩) := by
            rw [retractBasisElement, hrepr,
              basisRetraction_apply_of_mem Y hxY]
      _ = (B x : End (show G from root T)) := by
        rw [subsetBasisHom_apply_of]
      _ = IsFreeGroupoid.SpanningTree.loopOfHom T (IsFreeGroupoid.of e) := hBx
end MarshallHall
