-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_chart_spread
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T14:50:24.771818+00:00
-- url     : https://prove2.me/submissions/30fea649-39db-44c5-8994-b71172d60835

import Mathlib
import Definitions.hex_7f.hex_c6.Def_WeilConjectures_TraceFormula_FinitenessCdCurveSpread
import Theorems.hex_6f.hex_6b.Thm_WeilConjectures_TraceFormula_Finiteness_exists_etale_model

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_chart_spread`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] WeilConjectures.Curve.rightAlg WeilConjectures.Curve.genericField

set_option maxHeartbeats 1600000 in
include c in

/-- Spreading out a finite separable extension of the function field over an étale chart -/
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] {B : CommRingCat.{0}}
    (φ : Γ(X, U) ⟶ B) (hφ : φ.hom.Etale) [IsDomain B] :
    letI := φ.hom.toAlgebra
    haveI : Algebra.Etale Γ(X, U) B := hφ
    haveI := functionField_isFractionRing_of_isAffineOpen X U hU
    ∀ (M : Type) [Field M] [Algebra (X.functionField ⊗[Γ(X, U)] B) M] [Algebra X.functionField M]
      [IsScalarTower X.functionField (X.functionField ⊗[Γ(X, U)] B) M]
      [FiniteDimensional (X.functionField ⊗[Γ(X, U)] B) M] [FiniteDimensional X.functionField M]
      [Algebra.IsSeparable (X.functionField ⊗[Γ(X, U)] B) M]
      [Algebra.IsSeparable X.functionField M],
      ∃ (V' : X.Etale) (f : V' ⟶ chart hU φ hφ)
        (ι : (smallEtaleBaseChange (genericMap X)).obj V' ≅ etaleObj X.functionField M),
        ι.inv ≫ (smallEtaleBaseChange (genericMap X)).map f ≫ (chartFibreObjIso hU φ hφ).hom =
          etaleHom X.functionField (X.functionField ⊗[Γ(X, U)] B) M := by
  letI := φ.hom.toAlgebra
  haveI : Algebra.Etale Γ(X, U) B := hφ
  haveI := functionField_isFractionRing_of_isAffineOpen X U hU
  intro M _ _ _ _ _ _ _ _
  have := isDedekindDomain_affine c hU
  have : IsDedekindDomain B := Curve.isDedekindDomain_of_etale' (A := Γ(X, U))
  have : IsFractionRing B (X.functionField ⊗[Γ(X, U)] B) :=
    Curve.isFractionRing_genericFibre Γ(X, U) B X.functionField
  letI : Algebra B M := ((algebraMap (X.functionField ⊗[Γ(X, U)] B) M).comp
    (algebraMap B (X.functionField ⊗[Γ(X, U)] B))).toAlgebra
  haveI : IsScalarTower B (X.functionField ⊗[Γ(X, U)] B) M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨B'', _, _, _, hB'', _, _, _⟩ := exists_etale_model B (X.functionField ⊗[Γ(X, U)] B) M
  let β : B ⟶ CommRingCat.of B'' := CommRingCat.ofHom (algebraMap B B'')
  have hβ : β.hom.Etale := RingHom.etale_algebraMap.mpr hB''
  have hφ'' : (φ ≫ β).hom.Etale := RingHom.Etale.stableUnderComposition φ.hom β.hom hφ hβ
  have : IsDomain (CommRingCat.of B'') := inferInstanceAs (IsDomain B'')
  let f : chart hU (φ ≫ β) hφ'' ⟶ chart hU φ hφ := MorphismProperty.Over.homMk (Spec.map β) (by
    change Spec.map β ≫ Spec.map φ ≫ hU.fromSpec = Spec.map (φ ≫ β) ≫ hU.fromSpec
    rw [Spec.map_comp, Category.assoc]) trivial
  letI : Algebra Γ(X, U) B'' := (φ ≫ β).hom.toAlgebra
  haveI : Algebra.Etale Γ(X, U) B'' := hφ''
  have hAB : ∀ a : Γ(X, U), algebraMap Γ(X, U) B'' a = algebraMap B B'' (φ a) := fun _ ↦ rfl
  have : IsFractionRing B'' (X.functionField ⊗[Γ(X, U)] B'') :=
    Curve.isFractionRing_genericFibre Γ(X, U) B'' X.functionField
  let e0 : (X.functionField ⊗[Γ(X, U)] B'') ≃ₐ[B''] M :=
    IsLocalization.algEquiv (nonZeroDivisors B'') _ _
  have hK : ∀ x : X.functionField, e0 (algebraMap X.functionField _ x) =
      algebraMap X.functionField M x := by
    have h := IsLocalization.ringHom_ext (nonZeroDivisors Γ(X, U))
      (j := e0.toRingEquiv.toRingHom.comp (algebraMap X.functionField _))
      (k := algebraMap X.functionField M) (by
        refine RingHom.ext fun a ↦ ?_
        change e0 (algebraMap X.functionField (X.functionField ⊗[Γ(X, U)] B'')
          (algebraMap Γ(X, U) X.functionField a)) =
          algebraMap X.functionField M (algebraMap Γ(X, U) X.functionField a)
        rw [← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
        change e0 (algebraMap B'' _ (algebraMap Γ(X, U) B'' a)) = _
        rw [AlgEquiv.commutes, hAB, ← IsScalarTower.algebraMap_apply B B'' M]
        change algebraMap (X.functionField ⊗[Γ(X, U)] B) M
          ((1 : X.functionField) ⊗ₜ[Γ(X, U)] φ a) = _
        rw [show ((1 : X.functionField) ⊗ₜ[Γ(X, U)] φ a : X.functionField ⊗[Γ(X, U)] B) =
            algebraMap Γ(X, U) (X.functionField ⊗[Γ(X, U)] B) a from
            (Algebra.TensorProduct.algebraMap_apply' a).symm,
          IsScalarTower.algebraMap_apply Γ(X, U) X.functionField (X.functionField ⊗[Γ(X, U)] B),
          ← IsScalarTower.algebraMap_apply])
    exact fun x ↦ congrArg (fun r : X.functionField →+* M ↦ r x) h
  let E : (X.functionField ⊗[Γ(X, U)] B'') ≃ₐ[X.functionField] M :=
    AlgEquiv.ofRingEquiv (f := e0.toRingEquiv) hK
  refine ⟨chart hU (φ ≫ β) hφ'', f, chartFibreObjIso hU (φ ≫ β) hφ'' ≪≫
    etaleObjIso X.functionField E, ?_⟩
  refine MorphismProperty.Over.Hom.ext ?_
  change ((etaleObjIso X.functionField E).inv.left ≫ (chartFibreIso hU (φ ≫ β) hφ'').inv) ≫
      ((smallEtaleBaseChange (genericMap X)).map f).left ≫ (chartFibreIso hU φ hφ).hom =
    Spec.map (CommRingCat.ofHom (algebraMap (X.functionField ⊗[Γ(X, U)] B) M))
  rw [← cancel_mono (chartFibreIso hU φ hφ).inv, Category.assoc, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, etaleObjIso_inv_left]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, bc_map_left_fst, ← Category.assoc
      (chartFibreIso hU (φ ≫ β) hφ'').inv, chartFibreIso_inv_fst, Category.assoc,
      chartFibreIso_inv_fst]
    change _ ≫ _ ≫ Spec.map β = _
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    ext b
    change e0 (algebraMap B'' _ (algebraMap B B'' b)) =
      algebraMap (X.functionField ⊗[Γ(X, U)] B) M (algebraMap B _ b)
    rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply B B'' M]
    rfl
  · rw [Category.assoc, Category.assoc, bc_map_left_snd, chartFibreIso_inv_snd, Category.assoc,
      chartFibreIso_inv_snd]
    simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    ext x
    change e0 (algebraMap X.functionField _ x) =
      algebraMap (X.functionField ⊗[Γ(X, U)] B) M (algebraMap X.functionField _ x)
    rw [hK, ← IsScalarTower.algebraMap_apply]

end WeilConjectures.TraceFormula.Finiteness
end

end
