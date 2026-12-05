-- Prove2me | solution 1 for WeilConjectures.HigherDirectImage.Sp.exists_fac_geomPt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:52.070923+00:00
-- url     : https://prove2.me/submissions/79ec54dd-93fc-46e7-9521-34eccbc0cc9a

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.HigherDirectImage.Sp.exists_fac_geomPt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}}

section Sp

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}

end Sp

section Fac

variable {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']

/-- Geometric points lying over a point factor through its separable closure geometric point -/
theorem _root_.solution {T : Scheme.{u}} (p : Spec (.of Ω) ⟶ T) {t : T} (hp : p default = t) :
    ∃ e : Spec (.of Ω) ⟶ Spec (.of (SeparableClosure (T.residueField t))),
      e ≫ geomPt T t = p := by
  obtain ⟨⟨t', a⟩, rfl⟩ := (Scheme.SpecToEquivOfField Ω T).symm.surjective p
  obtain rfl : t' = t := by simpa [Scheme.SpecToEquivOfField] using hp
  let m : T.residueField t' →+* Ω := a.hom
  algebraize [m]
  let b : SeparableClosure (T.residueField t') →ₐ[T.residueField t'] Ω := IsSepClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom b.toRingHom), ?_⟩
  have hb : CommRingCat.ofHom (algebraMap (T.residueField t')
      (SeparableClosure (T.residueField t'))) ≫ CommRingCat.ofHom b.toRingHom = a := by
    ext1; exact b.comp_algebraMap
  simp only [geomPt, Scheme.SpecToEquivOfField, Equiv.coe_fn_symm_mk, Equiv.invFun_as_coe]
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun φ ↦ Spec.map φ ≫ T.fromSpecResidueField t') hb

end Fac

end WeilConjectures.HigherDirectImage.Sp
end

end
