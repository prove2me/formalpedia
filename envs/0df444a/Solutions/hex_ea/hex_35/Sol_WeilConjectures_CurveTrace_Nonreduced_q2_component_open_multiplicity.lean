-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.q2_component_open_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:35.411059+00:00
-- url     : https://prove2.me/submissions/c6ca447b-f97f-4110-98d7-1562b6fbb29a

import Mathlib
import Definitions.hex_cc.hex_b2.Def_WeilConjectures_CurveTrace_CurveTraceGenericMultiplicities

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.q2_component_open_multiplicity`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

open CategoryTheory AlgebraicGeometry Topology

namespace WeilConjectures.CurveTrace.Nonreduced

/-- A nonempty open in one irreducible component has one component with the same generic multiplicity -/
theorem _root_.solution {X : Scheme.{0}}
    (i : irreducibleComponents X) (U : X.Opens) (hU : (U : Set X).Nonempty)
    (hSub : (U : Set X) ⊆ (i : Set X)) :
    Nonempty (irreducibleComponents U.toScheme) ∧ Subsingleton (irreducibleComponents U.toScheme) ∧
      ∀ r : irreducibleComponents U.toScheme,
        genericMultiplicity U.toScheme r = genericMultiplicity X i := by
  let η := i.property.1.genericPoint
  have hη : IsGenericPoint η (i : Set X) := genericPoints.isGenericPoint_ofComponent i
  have hClosure : closure {η} = (i : Set X) := hη.def
  have hm : η ∈ U := by
    obtain ⟨x, hx⟩ := hU
    exact (hη.mem_open_set_iff U.isOpen).mpr ⟨x, hSub hx, hx⟩
  let ξ : U := ⟨η, hm⟩
  have hξ : IsGenericPoint ξ (Set.univ : Set U) := by
    change closure {ξ} = Set.univ
    rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
      Set.image_singleton]
    change Subtype.val ⁻¹' closure {η} = Set.univ
    rw [hClosure]
    exact Set.eq_univ_of_forall (fun x ↦ hSub x.property)
  have hIrred := hξ.isIrreducible
  have huniv : (Set.univ : Set U) ∈ irreducibleComponents U :=
    ⟨hIrred, fun _ _ _ ↦ Set.subset_univ _⟩
  have hcomp (r : irreducibleComponents U) : (r : Set U) = Set.univ :=
    (Set.subset_univ _).antisymm (r.property.2 hIrred (Set.subset_univ _))
  refine ⟨⟨⟨Set.univ, huniv⟩⟩, ⟨fun a b ↦ Subtype.ext ((hcomp a).trans (hcomp b).symm)⟩, ?_⟩
  intro r
  have hrg : IsGenericPoint r.property.1.genericPoint (Set.univ : Set U) :=
    (hcomp r) ▸ genericPoints.isGenericPoint_ofComponent r
  have hpoint := hrg.eq hξ
  unfold genericMultiplicity
  rw [hpoint]
  let j : U.toScheme ⟶ X := U.ι
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion U.ι)
  let e := (asIso (j.stalkMap ξ)).commRingCatIsoToRingEquiv
  apply congrArg ENat.toNat
  rw [Module.length_eq_height, Module.length_eq_height]
  change Order.height (⊤ : Ideal (U.toScheme.presheaf.stalk ξ)) =
    Order.height (⊤ : Ideal (X.presheaf.stalk (j ξ)))
  let o : Ideal (U.toScheme.presheaf.stalk ξ) ≃o Ideal (X.presheaf.stalk (j ξ)) :=
    e.idealComapOrderIso
  rw [← o.map_top]
  exact (Order.height_orderIso o ⊤).symm

end WeilConjectures.CurveTrace.Nonreduced
end

end
