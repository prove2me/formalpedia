-- Prove2me | solution 1 for WeilConjectures.Etale.sheafFiber_geomPt_eq_zero_of_algPt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:43.079871+00:00
-- url     : https://prove2.me/submissions/7588ec3b-7511-4b8e-87fe-7e3c3df2d4cf

import Mathlib
import Definitions.hex_8a.hex_5d.Def_WeilConjectures_CurveTrace_PerfectEtalePointExtension
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.sheafFiber_geomPt_eq_zero_of_algPt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- Vanishing on stalks at the algebraic closure implies vanishing at the separable closure -/
theorem _root_.solution {T : Scheme.{0}} (t : T)
    {F G : SmallEtaleAbelianSheaf T} (m : F ⟶ G)
    (h : (Scheme.pointSmallEtale (algPt T t)).sheafFiber.map m = 0) :
    (Scheme.pointSmallEtale (geomPt T t)).sheafFiber.map m = 0 := by
  let κ := T.residueField t
  let r : Spec (.of (AlgebraicClosure κ)) ⟶ Spec (.of (SeparableClosure κ)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (SeparableClosure κ) (AlgebraicClosure κ)))
  have hr : r ≫ geomPt T t = algPt T t := by
    have hg : geomPt T t = Spec.map (CommRingCat.ofHom (algebraMap κ (SeparableClosure κ))) ≫
        T.fromSpecResidueField t := rfl
    have ha : algPt T t = Spec.map (CommRingCat.ofHom (algebraMap κ (AlgebraicClosure κ))) ≫
        T.fromSpecResidueField t := rfl
    rw [hg, ha, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  have h' : (Scheme.pointSmallEtale (r ≫ geomPt T t)).sheafFiber.map m = 0 := by
    rw [hr]; exact h
  let E := WeilConjectures.CurveTrace.EtalePointExtension.sheafIso (geomPt T t) r
  have : (Scheme.pointSmallEtale (geomPt T t)).sheafFiber.map m =
      E.hom.app F ≫ (Scheme.pointSmallEtale (r ≫ geomPt T t)).sheafFiber.map m ≫ E.inv.app G := by
    rw [← Category.assoc, ← E.hom.naturality m, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [this, h', Limits.zero_comp, Limits.comp_zero]
end

end
