-- Prove2me | solution 1 for WeilConjectures.Etale.DimClosure.exists_specializes_of_mem_closure
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:40.876232+00:00
-- url     : https://prove2.me/submissions/2863671e-3961-4bde-8fb9-db18af1325bd

import Mathlib
import Definitions.hex_d8.hex_31.Def_WeilConjectures_Etale_DimClosure

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.DimClosure.exists_specializes_of_mem_closure`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option maxHeartbeats 400000
set_option linter.style.haveILetI false

noncomputable section

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace Algebra

namespace WeilConjectures.Etale.DimClosure

section Geometry

variable {K : Type} [Field K] {X : Scheme.{0}} (g : X ⟶ Spec (.of K)) [LocallyOfFiniteType g]

include g in

/-- A point in the closure of an open set of a scheme locally of finite type over a field is a specialization of a point of the open -/
theorem _root_.solution {S : Set X} (hS : IsOpen S) {η : X}
    (hη : η ∈ closure S) : ∃ ξ ∈ S, ξ ⤳ η := by
  obtain ⟨W, hW, hηW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := η) trivial
  obtain ⟨_, _⟩ := exists_algebra_finiteType g hW
  haveI : IsNoetherianRing Γ(X, W) := Algebra.FiniteType.isNoetherianRing K _
  haveI : NoetherianSpace W := noetherianSpace_of_isAffineOpen W hW
  let T : Set W := Subtype.val ⁻¹' S
  let ι : T → X := fun t ↦ t.1.1
  have hι : Continuous ι := continuous_subtype_val.comp continuous_subtype_val
  have hrange : (W : Set X) ∩ S ⊆ Set.range ι := fun x hx ↦ ⟨⟨⟨x, hx.1⟩, hx.2⟩, rfl⟩
  have hη' : η ∈ closure (Set.range ι) :=
    closure_mono hrange (W.isOpen.inter_closure ⟨hηW, hη⟩)
  have hsub : Set.range ι ⊆ ⋃ C ∈ irreducibleComponents T, ι '' C := by
    rintro _ ⟨t, rfl⟩
    exact Set.mem_biUnion (irreducibleComponent_mem_irreducibleComponents t)
      ⟨t, mem_irreducibleComponent, rfl⟩
  have hfin : (irreducibleComponents T).Finite := NoetherianSpace.finite_irreducibleComponents
  have h2 := closure_mono hsub hη'
  rw [hfin.closure_biUnion (fun C ↦ ι '' C)] at h2
  obtain ⟨C, hC, hηC⟩ := Set.mem_iUnion₂.1 h2
  have hirr : IsIrreducible (ι '' C) := hC.1.image ι hι.continuousOn
  have hgen := hirr.isGenericPoint_genericPoint_closure
  refine ⟨hirr.genericPoint, ?_, hgen.specializes hηC⟩
  obtain ⟨_, t, htC, rfl⟩ := hirr.nonempty
  exact (hgen.mem_open_set_iff hS).2 ⟨ι t, subset_closure ⟨t, htC, rfl⟩, t.2⟩

end Geometry

end WeilConjectures.Etale.DimClosure
end

end
