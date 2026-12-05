-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.fibreWeight_spec_overField
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:21:24.400644+00:00
-- url     : https://prove2.me/submissions/88710e84-9ee6-41d8-9fa6-9a367cf1e1ba

import Mathlib
import Theorems.hex_77.hex_f4.Thm_WeilConjectures_Etale_TraceFlat_fibreWeight_eq_finrank_of_spec

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.fibreWeight_spec_overField`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.Etale.TraceFlat

set_option backward.isDefEq.respectTransparency.types false in

/-- Fibre weights of a finite algebra over an algebraically closed field -/
theorem _root_.solution {K R : Type} [Field K] [IsAlgClosed K]
    [CommRing R] [Algebra K R] [Module.Finite K R]
    (t : FibPt (Spec.map (CommRingCat.ofHom (algebraMap K R))) (𝟙 (Spec (.of K)))) :
    letI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K R))) :=
      (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
    Module.finrank K (Localization.AtPrime (t.val default).asIdeal) =
      fibreWeight (Spec.map (CommRingCat.ofHom (algebraMap K R))) (𝟙 (Spec (.of K))) t := by
  let ψ := CommRingCat.ofHom (algebraMap K R)
  let f := Spec.map ψ
  let : IsFinite f := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
  let s := 𝟙 (Spec (.of K))
  let e := asIso (pullback.snd s f)
  have he : e.hom ≫ f = pullback.fst s f := by
    change pullback.snd s f ≫ f = pullback.fst s f
    exact (pullback.condition (f := s) (g := f)).symm.trans (Category.comp_id _)
  let q := (geometricLift f s t ≫ e.hom) default
  let w (a : Algebra K R) :=
    letI := a
    Module.finrank K (Localization.AtPrime q.asIdeal)
  have ha : ψ.hom.toAlgebra = (inferInstance : Algebra K R) := toAlgebra_algebraMap
  have hw : Module.finrank K (Localization.AtPrime q.asIdeal) = fibreWeight f s t :=
    (congrArg w ha).symm.trans
      (fibreWeight_eq_finrank_of_spec f s t ψ ((RingHom.finite_algebraMap).2 inferInstance) e he)
  have hq : q = t.val default :=
    congrArg (fun a : Spec (.of K) ⟶ Spec (.of R) ↦ a default) (geometricLift_snd f s t)
  exact (congrArg (fun a : PrimeSpectrum R ↦ Module.finrank K (Localization.AtPrime a.asIdeal))
    hq).symm.trans hw

end WeilConjectures.Etale.TraceFlat
end

end
