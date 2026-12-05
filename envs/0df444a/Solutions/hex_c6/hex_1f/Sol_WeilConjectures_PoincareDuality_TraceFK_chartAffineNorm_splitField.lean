-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartAffineNorm_splitField
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:56:43.449635+00:00
-- url     : https://prove2.me/submissions/779ad9d9-9235-4d18-8775-d1c4ca2bedcf

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Flat.Rank
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.RingHom.Flat
import Definitions.hex_1f.hex_dc.Def_WeilConjectures_PoincareDuality_TraceFKChartNormAffine
import Theorems.hex_fb.hex_02.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_components
import Theorems.hex_68.hex_14.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_pointPushout

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartAffineNorm_splitField`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped BigOperators

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The norm over a field splits over a product -/
theorem _root_.solution {U V : Scheme.{0}} (p : U ⟶ V)
    [IsAffine U] [IsAffine V] [IsLocallyNoetherian V] [IsFinite p] [Flat p]
    {K I : Type} [Field K] [Fintype I] (L : I → Type) [∀ i, CommRing (L i)]
    (e : Γ(V, ⊤) ≃+* K) (E : Γ(U, ⊤) ≃+* (∀ i, L i)) (x : Γ(U, ⊤)) :
    let : ∀ i, Algebra K (L i) := fun i ↦
      ((Pi.evalRingHom L i).comp (E.toRingHom.comp (p.appTop.hom.comp e.symm.toRingHom))).toAlgebra
    e (chartAffineNorm p x) = ∏ i, Algebra.norm K (E x i) := by
  intro A
  let R := Γ(V, ⊤)
  let S := Γ(U, ⊤)
  let P := CommRingCat.of (∀ i, L i)
  let q : R ≅ CommRingCat.of K := e.toCommRingCatIso
  let r : S ≅ P := E.toCommRingCatIso
  let l : CommRingCat.of K ⟶ P := q.inv ≫ p.appTop ≫ r.hom
  have h : IsPushout p.appTop q.hom r.hom l :=
    IsPushout.of_vert_isIso ⟨by simp only [l, Iso.hom_inv_id_assoc]⟩
  let : Algebra R S := p.appTop.hom.toAlgebra
  let : Module.Finite R S := p.finite_appTop
  let : Module.Flat R S := p.flat_appTop
  let : IsNoetherianRing R :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top V⟩
  have hn := chartNorm_pointPushout p.appTop q.hom r.hom l h
    (p.finite_appTop) (p.flat_appTop) x
  have hc : l.hom = algebraMap K (∀ i, L i) := rfl
  let T : S →ₛₗ[q.hom.hom] (∀ i, L i) :=
    { E.toAddEquiv.toAddMonoidHom with
      map_smul' := fun a s ↦ by
        change E (a • s) = (q.hom a : K) • E s
        simp only [Algebra.smul_def, map_mul, ← hc]
        have he : l (q.hom a) = E (p.appTop a) := by
          change E (p.appTop (e.symm (e a))) = _
          rw [RingEquiv.symm_apply_apply]
        exact congrArg (fun t ↦ t * E s) he.symm }
  let : Module.Finite K (∀ i, L i) :=
    Module.Finite.of_surjective T E.surjective
  let h_i (i : I) : Module.Finite K (L i) := by
    let j : (∀ i, L i) →ₐ[K] L i := Pi.evalAlgHom K L i
    exact Module.Finite.of_surjective j.toLinearMap (Function.surjective_eval i)
  let : ∀ i, Module.Finite K (L i) := h_i
  exact hn.trans (chartNorm_components L (E x))

end WeilConjectures.PoincareDuality.TraceFK
end

end
