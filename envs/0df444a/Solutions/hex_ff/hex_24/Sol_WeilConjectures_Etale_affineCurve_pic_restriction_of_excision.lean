-- Prove2me | solution 1 for WeilConjectures.Etale.affineCurve_pic_restriction_of_excision
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:29:53.04948+00:00
-- url     : https://prove2.me/submissions/52ae3a10-0646-4380-8e26-26615d782a1d

import Mathlib
import Definitions.hex_6d.hex_71.Def_WeilConjectures_Etale_AffineCurvePicardTorsionFinitenessHeavy
import Theorems.hex_9e.hex_89.Thm_WeilConjectures_Etale_equivZero_pullbackCoeff
import Theorems.hex_ba.hex_46.Thm_WeilConjectures_Etale_pullbackCoeff_bdry
import Theorems.hex_8c.hex_be.Thm_WeilConjectures_PoincareDuality_OpenDivisors_picOpen_placeClass

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineCurve_pic_restriction_of_excision`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace.Twist

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

section Points

variable {K : Type} [Field K] {X U : Scheme.{0}} (c : X ⟶ Spec (.of K))
  (j : U ⟶ X) [IsOpenImmersion j]

theorem restrict_surjective : Function.Surjective (restrict c j) :=
  fun D => ⟨Finsupp.mapDomain (point c j) D, Finsupp.comapDomain_mapDomain (point c j) (point_injective c j) D⟩

end Points

section Orders

variable {K : Type} [Field K] [IsAlgClosed K] {X U : Scheme.{0}} [IsIntegral X] [IsIntegral U]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ X) [IsOpenImmersion j]

variable [SmoothOfRelativeDimension 1 (j ≫ c)]

end Orders

section Divisor

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c]

variable {U : Scheme.{0}} [IsIntegral U] [CompactSpace U] (j : U ⟶ X)
  [IsOpenImmersion j] [SmoothOfRelativeDimension 1 (j ≫ c)]

end Divisor

end WeilConjectures.PoincareDuality.OpenDivisors
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

section Quotient

variable {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}}
  [IsIntegral U] [CompactSpace U] (d : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 d]
  [Algebra (RatFunc K) U.functionField] [FiniteDimensional (RatFunc K) U.functionField]

theorem openClass_surjective : Function.Surjective (openClass d) :=
  (H1Gm_equiv d).surjective.comp
    ((QuotientAddGroup.mk'_surjective _).comp (globalDivEquiv d).symm.surjective)

variable {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] (c : X ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 c] [IsProper c] (j : U ⟶ X) [IsOpenImmersion j]

private def divisorOpen [SmoothOfRelativeDimension 1 (j ≫ c)] :
    letI := ffAlg c
    Divisor K X.functionField →+ (Gm U).H 1 :=
  letI := ffAlg c
  (openClass (j ≫ c)).comp ((restrict c j).comp (Finsupp.domCongr (placeEquiv c).symm).toAddMonoidHom)

theorem picOpen_surjective [SmoothOfRelativeDimension 1 (j ≫ c)] :
    Function.Surjective (picOpen c j) := by
  letI := ffAlg c
  have h := (openClass_surjective (j ≫ c)).comp
    ((restrict_surjective c j).comp (Finsupp.domCongr (placeEquiv c).symm).surjective)
  intro y
  obtain ⟨D, hD⟩ := h y
  exact ⟨QuotientAddGroup.mk D, hD⟩

end Quotient

section Boundary

variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i]

end Boundary

end WeilConjectures.PoincareDuality.OpenDivisors
end

end

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.Etale.RSFINp8s3

open Opposite WeilConjectures.PoincareDuality.OpenDivisors

section Aux

variable {k : Type} [Field k] [IsAlgClosed k] {Y U : Scheme.{0}} [IsIntegral Y] [IsIntegral U]
  (c : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
  (j : U ⟶ Y) [IsOpenImmersion j] [SmoothOfRelativeDimension 1 (j ≫ c)]

private def termJ : termObj U ⟶ (smallEtaleBaseChange j).obj (termObj Y) :=
  MorphismProperty.Over.homMk (pullback.lift j (𝟙 U)
    ((Category.comp_id j).trans (Category.id_comp j).symm))
    (pullback.lift_snd _ _ _) trivial

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma genericJ : j (genericPoint U) = genericPoint Y :=
  genericPoint_eq_of_isOpenImmersion j

private def jFF : Y.functionField ⟶ U.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq (genericJ j)) ≫ j.stalkMap (genericPoint U)

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma genericMap_j : genericMap U ≫ j = Spec.map (jFF j) ≫ genericMap Y := by
  rw [genericMap, genericMap, ← Scheme.SpecMap_stalkMap_fromSpecStalk, jFF, Spec.map_comp,
    Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

private def genMapJ (V : Y.Etale) :
    pullback (pullback.snd (V.hom : V.left ⟶ Y) j) (genericMap U) ⟶
      pullback (V.hom : V.left ⟶ Y) (genericMap Y) :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (jFF j)) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition, Category.assoc]
    erw [genericMap_j j]
    rfl)

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma genMapJ_fst (V : Y.Etale) :
    genMapJ j V ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst (V.hom : V.left ⟶ Y) j :=
  pullback.lift_fst _ _ _

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma genMapJ_snd (V : Y.Etale) :
    genMapJ j V ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (jFF j) :=
  pullback.lift_snd _ _ _

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma genNatJ_fst {W V : Y.Etale} (h : W ⟶ V) :
    (((smallEtaleBaseChange (genericMap U)).map ((smallEtaleBaseChange j).map h)).left ≫
        genMapJ j V) ≫ pullback.fst (V.hom : V.left ⟶ Y) (genericMap Y) =
      (genMapJ j W ≫ ((smallEtaleBaseChange (genericMap Y)).map h).left) ≫
        pullback.fst (V.hom : V.left ⟶ Y) (genericMap Y) := by
  simp only [Category.assoc]
  refine (congrArg (_ ≫ ·) (genMapJ_fst j V)).trans ?_
  refine Eq.trans ?_ (congrArg (genMapJ j W ≫ ·) (bc_map_fst (genericMap Y) h)).symm
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (bc_map_fst (genericMap U) ((smallEtaleBaseChange j).map h)))).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (bc_map_fst j h))).trans ?_
  refine Eq.trans ?_ ((Category.assoc (genMapJ j W) _ h.left).symm.trans
    (congrArg (· ≫ h.left) (genMapJ_fst j W))).symm
  exact (Category.assoc _ _ _).symm

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma genNatJ_snd {W V : Y.Etale} (h : W ⟶ V) :
    (((smallEtaleBaseChange (genericMap U)).map ((smallEtaleBaseChange j).map h)).left ≫
        genMapJ j V) ≫ pullback.snd (V.hom : V.left ⟶ Y) (genericMap Y) =
      (genMapJ j W ≫ ((smallEtaleBaseChange (genericMap Y)).map h).left) ≫
        pullback.snd (V.hom : V.left ⟶ Y) (genericMap Y) := by
  simp only [Category.assoc]
  refine (congrArg (_ ≫ ·) (genMapJ_snd j V)).trans ?_
  refine Eq.trans ?_ (congrArg (genMapJ j W ≫ ·) (bc_map_snd (genericMap Y) h)).symm
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (bc_map_snd (genericMap U) ((smallEtaleBaseChange j).map h)))).trans ?_
  exact (genMapJ_snd j W).symm

private def genNatJ : smallEtaleBaseChange j ⋙ smallEtaleBaseChange (genericMap U) ⋙
      etaleToScheme (Spec U.functionField) ⟶
    smallEtaleBaseChange (genericMap Y) ⋙ etaleToScheme (Spec Y.functionField) where
  app V := genMapJ j V
  naturality {W V} h := by
    change ((smallEtaleBaseChange (genericMap U)).map ((smallEtaleBaseChange j).map h)).left ≫
        genMapJ j V = genMapJ j W ≫ ((smallEtaleBaseChange (genericMap Y)).map h).left
    exact pullback.hom_ext (genNatJ_fst j h) (genNatJ_snd j h)

private def betaGpushJ : Gpush Y ⟶ (smallEtalePushforward j).obj (Gpush U) :=
  ObjectProperty.homMk (Functor.whiskerRight (NatTrans.op (genNatJ j)) (Scheme.Γ ⋙ unitsAb))

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private theorem incl_betaGpushJ :
    incl Y ≫ betaGpushJ j = betaGm j ≫ (smallEtalePushforward j).map (incl U) := by
  ext V s
  apply Gm.unit_injective
  apply Units.ext
  change (genMapJ j V.unop).appTop ((pullback.fst V.unop.hom (genericMap Y)).appTop _) =
    (pullback.fst _ (genericMap U)).appTop ((pullback.fst V.unop.hom j).appTop _)
  have key : ∀ {A B C : Scheme.{0}} (f₁ : A ⟶ B) (f₂ : B ⟶ C) (x : Γ(C, ⊤)),
      f₁.appTop (f₂.appTop x) = (f₁ ≫ f₂).appTop x := fun f₁ f₂ x ↦ by
    rw [Scheme.Hom.comp_appTop]; rfl
  rw [key, key, genMapJ_fst]

private def ptMapJ (V : Y.Etale) : (etalePt (kPts (j ≫ c))).obj ((smallEtaleBaseChange j).obj V) →
    (etalePt (kPts c)).obj V :=
  fun l ↦ ⟨l.1 ≫ pullback.fst V.hom j, by
    have := l.2
    change (l.1 ≫ pullback.snd V.hom j) ≫ j ≫ c = 𝟙 _ at this
    change ((l.1 ≫ pullback.fst V.hom j) ≫ V.hom) ≫ c = 𝟙 _
    refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans ?_
    exact (congrArg (l.1 ≫ ·) (pullback.condition_assoc (f := V.hom) (g := j) c)).trans
      ((Category.assoc _ _ _).symm.trans this)⟩

omit [IsAlgClosed k] [IsIntegral Y] [IsIntegral U] [SmoothOfRelativeDimension 1 c]
  [IsOpenImmersion j] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma ptMapJ_naturality {W V : Y.Etale} (h : W ⟶ V) (l) :
    ptMapJ c j V ((etalePt (kPts (j ≫ c))).map ((smallEtaleBaseChange j).map h) l) =
      (etalePt (kPts c)).map h (ptMapJ c j W l) := by
  apply Subtype.ext
  change (l.1 ≫ ((smallEtaleBaseChange j).map h).left) ≫ pullback.fst V.hom j =
    (l.1 ≫ pullback.fst W.hom j) ≫ h.left
  simp only [Category.assoc]
  exact congrArg (l.1 ≫ ·) (bc_map_fst j h)

omit [IsAlgClosed k] [IsIntegral Y] [IsIntegral U] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 (j ≫ c)] in

private lemma ptMapJ_mem_Dsub (V : Y.Etale) {φ : (etalePt (kPts c)).obj V → ℤ}
    (hφ : φ ∈ Cech.Dsub (etalePt (kPts c)) (qcObj Y) V) :
    φ ∘ ptMapJ c j V ∈
      Cech.Dsub (etalePt (kPts (j ≫ c))) (qcObj U) ((smallEtaleBaseChange j).obj V) := by
  intro W' h' hW'
  let W'' : Y.Etale := Scheme.Etale.mk (W'.hom ≫ j)
  have hw : (h'.left ≫ pullback.fst V.hom j) ≫ V.hom = W'.hom ≫ j :=
    (Category.assoc _ _ _).trans ((congrArg (h'.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (MorphismProperty.Over.w h'))))
  let h'' : W'' ⟶ V := MorphismProperty.Over.homMk (h'.left ≫ pullback.fst V.hom j) hw trivial
  have hW'' : W'' ∈ qcObj Y := hW'
  let ι : (etalePt (kPts (j ≫ c))).obj W' → (etalePt (kPts c)).obj W'' := fun l ↦ ⟨l.1, by
    have := l.2
    change (l.1 ≫ W'.hom) ≫ j ≫ c = 𝟙 _ at this
    change ((l.1 ≫ W'.hom ≫ j) ≫ c) = 𝟙 _
    simp only [Category.assoc] at this ⊢
    exact this⟩
  have hι : Function.Injective ι := fun l₁ l₂ h ↦ Subtype.ext (congrArg Subtype.val h)
  have key : ∀ l, ptMapJ c j V ((etalePt (kPts (j ≫ c))).map h' l) =
      (etalePt (kPts c)).map h'' (ι l) := fun l ↦ by
    apply Subtype.ext
    change (l.1 ≫ h'.left) ≫ pullback.fst V.hom j = l.1 ≫ h'.left ≫ pullback.fst V.hom j
    simp only [Category.assoc]
  have hsupp : Function.support (φ ∘ ptMapJ c j V ∘ (etalePt (kPts (j ≫ c))).map h') =
      ι ⁻¹' Function.support (φ ∘ (etalePt (kPts c)).map h'') := by
    ext l
    simp only [Function.mem_support, Function.comp_apply, Set.mem_preimage]
    rw [key]
  change (Function.support (φ ∘ ptMapJ c j V ∘ (etalePt (kPts (j ≫ c))).map h')).Finite
  rw [hsupp]
  exact (hφ W'' h'' hW'').preimage hι.injOn

private def betaDJ : Dq c ⟶ (smallEtalePushforward j).obj (Dq (j ≫ c)) :=
  ObjectProperty.homMk
    { app := fun V ↦ AddCommGrpCat.ofHom
        { toFun := fun s ↦ Cech.mkD (Cech.val s ∘ ptMapJ c j V.unop)
            (ptMapJ_mem_Dsub c j V.unop s.down.2)
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      naturality := fun {V W} h ↦ by
        ext s
        apply Cech.val_injective
        funext l
        change Cech.val s ((etalePt (kPts c)).map h.unop (ptMapJ c j W.unop l)) =
          Cech.val s (ptMapJ c j V.unop
            ((etalePt (kPts (j ≫ c))).map ((smallEtaleBaseChange j).map h.unop) l))
        rw [ptMapJ_naturality] }

private theorem betaDJ_term (x : ToType ((Dq c).obj.obj (op (termObj Y)))) (u : Points (j ≫ c)) :
    Cech.val ((Dq (j ≫ c)).obj.map (termJ j).op ((betaDJ c j).hom.app (op (termObj Y)) x)) u =
      Cech.val x (point c j u) := by
  change Cech.val x (ptMapJ c j (termObj Y) ((etalePt (kPts (j ≫ c))).map (termJ j) u)) = _
  congr 1
  apply Subtype.ext
  change (u.1 ≫ (termJ j).left) ≫ pullback.fst (termObj Y).hom j = u.1 ≫ j
  rw [Category.assoc]
  exact congrArg (u.1 ≫ ·) (pullback.lift_fst _ _ _)

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

omit [IsAlgClosed k] [IsIntegral Y] [IsIntegral U] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma pushLE (e : ChartData U) : e.U ≤ j ⁻¹ᵁ (j ''ᵁ e.U) :=
  (j.preimage_image_eq e.U).ge

omit [IsAlgClosed k] [IsIntegral Y] [IsIntegral U] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma pushPhi_spec (e : ChartData U) :
    Spec.map (j.appLE (j ''ᵁ e.U) e.U (pushLE j e) ≫ e.φ) ≫
      (e.hU.image_of_isOpenImmersion j).fromSpec = e.obj.hom ≫ j := by
  rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec j
    (e.hU.image_of_isOpenImmersion j) e.hU (pushLE j e)]
  exact (Category.assoc _ _ _).symm

omit [IsAlgClosed k] [IsIntegral Y] [IsIntegral U] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma pushPhi_etale (e : ChartData U) :
    (j.appLE (j ''ᵁ e.U) e.U (pushLE j e) ≫ e.φ).hom.Etale := by
  have h2 : Etale (Spec.map (j.appLE (j ''ᵁ e.U) e.U (pushLE j e) ≫ e.φ) ≫
      (e.hU.image_of_isOpenImmersion j).fromSpec) := by
    rw [pushPhi_spec]
    have h1 : Etale e.obj.hom := e.obj.prop
    have h2 : Etale j := inferInstance
    exact MorphismProperty.comp_mem @Etale _ _ h1 h2
  have h3 : Etale (Spec.map (j.appLE (j ''ᵁ e.U) e.U (pushLE j e) ≫ e.φ)) :=
    Etale.of_comp _ (e.hU.image_of_isOpenImmersion j).fromSpec
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp h3

private def pushChart (e : ChartData U) : ChartData Y where
  U := j ''ᵁ e.U
  hU := e.hU.image_of_isOpenImmersion j
  ne := by
    obtain ⟨x⟩ := e.ne
    exact ⟨⟨j x.1, (Scheme.Hom.apply_mem_image_iff j).mpr x.2⟩⟩
  B := e.B
  φ := j.appLE (j ''ᵁ e.U) e.U (pushLE j e) ≫ e.φ
  hφ := pushPhi_etale j e
  dom := e.dom
  ded := e.ded

omit [IsAlgClosed k] [IsIntegral Y] [IsIntegral U] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma pushChart_hom (e : ChartData U) : (pushChart j e).obj.hom = e.obj.hom ≫ j :=
  pushPhi_spec j e

private def kMapJ (e : ChartData U) :
    pullback e.obj.hom (genericMap U) ⟶ pullback (pushChart j e).obj.hom (genericMap Y) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (jFF j))
    ((congrArg (pullback.fst e.obj.hom (genericMap U) ≫ ·) (pushChart_hom j e)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) pullback.condition).trans
        ((Category.assoc _ _ _).trans ((congrArg (pullback.snd e.obj.hom (genericMap U) ≫ ·)
          (genericMap_j j)).trans (Category.assoc _ _ _).symm)))))

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma kMapJ_fst (e : ChartData U) :
    kMapJ j e ≫ pullback.fst _ _ = pullback.fst e.obj.hom (genericMap U) :=
  pullback.lift_fst _ _ _

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma kMapJ_snd (e : ChartData U) :
    kMapJ j e ≫ pullback.snd _ _ = pullback.snd e.obj.hom (genericMap U) ≫ Spec.map (jFF j) :=
  pullback.lift_snd _ _ _

private def lamJ (e : ChartData U) : (pushChart j e).L →+* e.L :=
  e.ψ.comp ((kMapJ j e).appTop.hom.comp (pushChart j e).ψinv)

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma ψ_kMapJ (e : ChartData U)
    (y : Γ(((smallEtaleBaseChange (genericMap Y)).obj (pushChart j e).obj).left, ⊤)) :
    e.ψ ((kMapJ j e).appTop y) = lamJ j e ((pushChart j e).ψ y) := by
  have h := ChartData.ψinv_ψ (pushChart j e) y
  exact congrArg (fun z => e.ψ ((kMapJ j e).appTop.hom z)) h.symm

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma lamJ_algebraMap (e : ChartData U) (b : e.B) :
    lamJ j e (algebraMap (pushChart j e).B (pushChart j e).L b) = algebraMap e.B e.L b := by
  rw [← (pushChart j e).ψ_fst, ← ψ_kMapJ]
  have := congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso e.B).inv b))
    (Scheme.Hom.comp_appTop (kMapJ j e) (pullback.fst (pushChart j e).obj.hom (genericMap Y)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  erw [← this]
  rw [kMapJ_fst]
  exact e.ψ_fst b

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in

private lemma ordAt_lamJ (e : ChartData U) {Ω : Type} [Field Ω] (m : Spec (CommRingCat.of Ω) ⟶ Spec e.B)
    (x : (pushChart j e).L) : e.ordAt m (lamJ j e x) = (pushChart j e).ordAt m x := by
  unfold ChartData.ordAt
  change (if h : (pushChart j e).ptIdeal m = ⊥ then _ else _) =
    if h : (pushChart j e).ptIdeal m = ⊥ then _ else _
  split_ifs with h
  · rfl
  · congr 2
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := (pushChart j e).B) x
    rw [map_div₀, lamJ_algebraMap, lamJ_algebraMap, map_div₀, map_div₀,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    rfl

private def bJ (d : ChartData Y) (e : ChartData U) (a : e.obj ⟶ (smallEtaleBaseChange j).obj d.obj) :
    (pushChart j e).obj ⟶ d.obj :=
  MorphismProperty.Over.homMk (a.left ≫ pullback.fst d.obj.hom j)
    ((Category.assoc _ _ _).trans ((congrArg (a.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j) (MorphismProperty.Over.w a)).trans
        (pushChart_hom j e).symm)))) trivial

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma kMapJ_comp_fst (d : ChartData Y) (e : ChartData U)
    (a : e.obj ⟶ (smallEtaleBaseChange j).obj d.obj) :
    (kMapJ j e ≫ ((smallEtaleBaseChange (genericMap Y)).map (bJ j d e a)).left) ≫
        pullback.fst (d.obj.hom : d.obj.left ⟶ Y) (genericMap Y) =
      (((smallEtaleBaseChange (genericMap U)).map a).left ≫ genMapJ j d.obj) ≫
        pullback.fst (d.obj.hom : d.obj.left ⟶ Y) (genericMap Y) := by
  refine ((Category.assoc _ _ _).trans ((congrArg (kMapJ j e ≫ ·)
    (bc_map_fst (genericMap Y) (bJ j d e a))).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (bJ j d e a).left) (kMapJ_fst j e))))).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg
    (((smallEtaleBaseChange (genericMap U)).map a).left ≫ ·) (genMapJ_fst j d.obj)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst d.obj.hom j)
        (bc_map_fst (genericMap U) a))))).symm
  exact (Category.assoc _ _ _).symm

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma kMapJ_comp_snd (d : ChartData Y) (e : ChartData U)
    (a : e.obj ⟶ (smallEtaleBaseChange j).obj d.obj) :
    (kMapJ j e ≫ ((smallEtaleBaseChange (genericMap Y)).map (bJ j d e a)).left) ≫
        pullback.snd (d.obj.hom : d.obj.left ⟶ Y) (genericMap Y) =
      (((smallEtaleBaseChange (genericMap U)).map a).left ≫ genMapJ j d.obj) ≫
        pullback.snd (d.obj.hom : d.obj.left ⟶ Y) (genericMap Y) := by
  refine ((Category.assoc _ _ _).trans ((congrArg (kMapJ j e ≫ ·)
    (bc_map_snd (genericMap Y) (bJ j d e a))).trans (kMapJ_snd j e))).trans ?_
  exact ((Category.assoc _ _ _).trans ((congrArg
    (((smallEtaleBaseChange (genericMap U)).map a).left ≫ ·) (genMapJ_snd j d.obj)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Spec.map (jFF j))
        (bc_map_snd (genericMap U) a))))).symm

omit [IsAlgClosed k] [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private lemma kMapJ_comp (d : ChartData Y) (e : ChartData U)
    (a : e.obj ⟶ (smallEtaleBaseChange j).obj d.obj) :
    kMapJ j e ≫ ((smallEtaleBaseChange (genericMap Y)).map (bJ j d e a)).left =
      ((smallEtaleBaseChange (genericMap U)).map a).left ≫ genMapJ j d.obj :=
  pullback.hom_ext (kMapJ_comp_fst j d e a) (kMapJ_comp_snd j d e a)

private lemma chart_eq (d : ChartData Y) (s : ToType ((Gpush Y).obj.obj (op d.obj)))
    (l : (etalePt (kPts (j ≫ c))).obj ((smallEtaleBaseChange j).obj d.obj)) :
    Cech.val ((divMap c).hom.app (op d.obj) s) (ptMapJ c j d.obj l) =
      Cech.val ((divMap (j ≫ c)).hom.app (op ((smallEtaleBaseChange j).obj d.obj))
        ((betaGpushJ j).hom.app (op d.obj) s)) l := by
  obtain ⟨e, a, m, rfl⟩ := exists_chart_point (j ≫ c) _ l
  rw [divMap_val, divMap_val]
  have hnat := congrFun (divMapP_naturality (j ≫ c) a ((betaGpushJ j).hom.app (op d.obj) s)) m
  simp only [Function.comp_apply] at hnat
  rw [← hnat, divMapP_app, divMapP_app]
  have hu : ((Gm.unit _ ((Gpush U).obj.map a.op ((betaGpushJ j).hom.app (op d.obj) s))) :
      Γ(((smallEtaleBaseChange (genericMap U)).obj e.obj).left, ⊤)) =
      ((smallEtaleBaseChange (genericMap U)).map a).left.appTop
        ((genMapJ j d.obj).appTop (Gm.unit _ s).1) := rfl
  have hkey : (kMapJ j e).appTop (((smallEtaleBaseChange (genericMap Y)).map
      (bJ j d e a)).left.appTop (Gm.unit _ s).1) =
      ((smallEtaleBaseChange (genericMap U)).map a).left.appTop
        ((genMapJ j d.obj).appTop (Gm.unit _ s).1) := by
    have h1 := congrArg (fun φ => φ.hom (Gm.unit _ s).1) (Scheme.Hom.comp_appTop (kMapJ j e)
      ((smallEtaleBaseChange (genericMap Y)).map (bJ j d e a)).left)
    have h2 := congrArg (fun φ => φ.hom (Gm.unit _ s).1) (Scheme.Hom.comp_appTop
      ((smallEtaleBaseChange (genericMap U)).map a).left (genMapJ j d.obj))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2
    rw [kMapJ_comp] at h1
    exact h1.symm.trans h2
  change d.ordAt ((m.1 ≫ a.left) ≫ pullback.fst d.obj.hom j) (d.ψ (Gm.unit _ s).1) =
    e.ordAt m.1 (e.ψ (Gm.unit _ ((Gpush U).obj.map a.op
      ((betaGpushJ j).hom.app (op d.obj) s))).1)
  rw [hu, ← hkey, ψ_kMapJ, ordAt_lamJ, ψ_map, ordAt_comp]
  exact congrArg (fun z => d.ordAt z (d.ψ (Gm.unit _ s).1))
    (Category.assoc m.1 a.left (pullback.fst d.obj.hom j))

private theorem divMap_betaDJ :
    divMap c ≫ betaDJ c j = betaGpushJ j ≫ (smallEtalePushforward j).map (divMap (j ≫ c)) := by
  have := chartIncl_isCoverDense c
  apply Sheaf.hom_ext
  rw [← Functor.IsCoverDense.sheafHom_eq (chartIncl Y) (divMap c ≫ betaDJ c j).hom,
    ← Functor.IsCoverDense.sheafHom_eq (chartIncl Y)
      (betaGpushJ j ≫ (smallEtalePushforward j).map (divMap (j ≫ c))).hom]
  congr 1
  ext d s
  apply Cech.val_injective
  funext l
  set d₀ : ChartData Y := d.unop
  change Cech.val ((divMap c).hom.app (op d₀.obj) s) (ptMapJ c j d₀.obj l) =
    Cech.val ((divMap (j ≫ c)).hom.app (op ((smallEtaleBaseChange j).obj d₀.obj))
      ((betaGpushJ j).hom.app (op d₀.obj) s)) l
  exact chart_eq c j d₀ s l

private theorem exists_divSeq_hom :
    ∃ (β₂ : Gpush Y ⟶ (smallEtalePushforward j).obj (Gpush U))
      (β₃ : Dq c ⟶ (smallEtalePushforward j).obj (Dq (j ≫ c))),
      incl Y ≫ β₂ = betaGm j ≫ (smallEtalePushforward j).map (incl U) ∧
      divMap c ≫ β₃ = β₂ ≫ (smallEtalePushforward j).map (divMap (j ≫ c)) ∧
      ∀ (x : ToType ((Dq c).obj.obj (op (termObj Y)))) (u : Points (j ≫ c)),
        Cech.val ((Dq (j ≫ c)).obj.map (termJ j).op (β₃.hom.app (op (termObj Y)) x)) u =
          Cech.val x (point c j u) :=
  ⟨betaGpushJ j, betaDJ c j, incl_betaGpushJ j, divMap_betaDJ c j, betaDJ_term c j⟩

omit [IsOpenImmersion j] in

private theorem restriction_boundary
    (β₂ : Gpush Y ⟶ (smallEtalePushforward j).obj (Gpush U))
    (β₃ : Dq c ⟶ (smallEtalePushforward j).obj (Dq (j ≫ c)))
    (h₁₂ : incl Y ≫ β₂ = betaGm j ≫ (smallEtalePushforward j).map (incl U))
    (h₂₃ : divMap c ≫ β₃ = β₂ ≫ (smallEtalePushforward j).map (divMap (j ≫ c)))
    (x : ToType ((Dq c).obj.obj (op (termObj Y)))) :
    affineCurvePicRestriction j (boundary (divSeq_shortExact c) (termIsTerminal Y) x) =
      boundary (divSeq_shortExact (j ≫ c)) (termIsTerminal U)
        ((Dq (j ≫ c)).obj.map (termJ j).op (β₃.hom.app (op (termObj Y)) x)) := by
  have h0 : pullbackCoeff j β₃ 0 ((Sheaf.H.equiv₀ (Dq c) (termIsTerminal Y)).symm x) =
      (Sheaf.H.equiv₀ (Dq (j ≫ c)) (termIsTerminal U)).symm
        ((Dq (j ≫ c)).obj.map (termJ j).op (β₃.hom.app (op (termObj Y)) x)) := by
    apply (Sheaf.H.equiv₀ (Dq (j ≫ c)) (termIsTerminal U)).injective
    rw [AddEquiv.apply_symm_apply, WeilConjectures.Etale.equivZero_pullbackCoeff j β₃ (termIsTerminal Y)
      (termIsTerminal U) (termJ j), AddEquiv.apply_symm_apply]
  change pullbackCoeff j (betaGm j) (0 + 1) (bdry (divSeq_shortExact c) 0
    ((Sheaf.H.equiv₀ (Dq c) (termIsTerminal Y)).symm x)) =
      bdry (divSeq_shortExact (j ≫ c)) 0 ((Sheaf.H.equiv₀ (Dq (j ≫ c)) (termIsTerminal U)).symm
        ((Dq (j ≫ c)).obj.map (termJ j).op (β₃.hom.app (op (termObj Y)) x)))
  rw [← h0]
  exact pullbackCoeff_bdry j (divSeq_shortExact c) (divSeq_shortExact (j ≫ c)) (betaGm j)
    β₂ β₃ h₁₂ h₂₃ 0 _

private theorem picEquivH1Gm_mk' [IsProper c] [CompactSpace Y]
    (D : @AlgebraicCurve.Divisor k Y.functionField _ _ (ffAlg c)) :
    letI := ffAlg c
    picEquivH1Gm c (QuotientAddGroup.mk D) =
      boundary (divSeq_shortExact c) (termIsTerminal Y) ((divisorEquiv c).symm D) :=
  rfl

omit [IsAlgClosed k] [IsIntegral Y] [IsIntegral U] [SmoothOfRelativeDimension 1 c]
  [SmoothOfRelativeDimension 1 (j ≫ c)] in

private theorem exists_point_of_mem (x : Points c)
    (hx : x.1 (default : Spec (CommRingCat.of k)) ∈ Set.range j) :
    ∃ u : Points (j ≫ c), point c j u = x := by
  have hr : Set.range x.1 ⊆ Set.range j := by
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q default]
    exact hx
  obtain ⟨l, hl⟩ : ∃ l : Spec (CommRingCat.of k) ⟶ U, l ≫ j = x.1 :=
    ⟨IsOpenImmersion.lift j x.1 hr, IsOpenImmersion.lift_fac j x.1 hr⟩
  refine ⟨⟨l, ?_⟩, Subtype.ext hl⟩
  have h2 := x.2
  change (x.1 ≫ 𝟙 Y) ≫ c = 𝟙 _ at h2
  change (l ≫ 𝟙 U) ≫ j ≫ c = 𝟙 _
  rw [Category.comp_id, ← Category.assoc, hl]
  exact (congrArg (· ≫ c) (Category.comp_id x.1).symm).trans h2

omit [IsAlgClosed k] [IsIntegral Y] [IsIntegral U] [SmoothOfRelativeDimension 1 c]
  [IsOpenImmersion j] [SmoothOfRelativeDimension 1 (j ≫ c)] in
private theorem not_point {x : Points c} (hx : x ∈ affineCurveBoundaryPoints c j) :
    ∀ u : Points (j ≫ c), point c j u ≠ x := by
  intro u he
  have hx' : x.1 (default : Spec (CommRingCat.of k)) ∉ Set.range j := hx
  apply hx'
  refine ⟨u.val (default : Spec (CommRingCat.of k)), ?_⟩
  have h := congrArg (fun a : Points c => a.val (default : Spec (CommRingCat.of k))) he
  exact h

variable [IsProper c] [CompactSpace Y] [CompactSpace U] [Algebra (RatFunc k) U.functionField]
  [FiniteDimensional (RatFunc k) U.functionField]

private theorem key
    (β₂ : Gpush Y ⟶ (smallEtalePushforward j).obj (Gpush U))
    (β₃ : Dq c ⟶ (smallEtalePushforward j).obj (Dq (j ≫ c)))
    (h₁₂ : incl Y ≫ β₂ = betaGm j ≫ (smallEtalePushforward j).map (incl U))
    (h₂₃ : divMap c ≫ β₃ = β₂ ≫ (smallEtalePushforward j).map (divMap (j ≫ c)))
    (hβ : ∀ (x : ToType ((Dq c).obj.obj (op (termObj Y)))) (u : Points (j ≫ c)),
        Cech.val ((Dq (j ≫ c)).obj.map (termJ j).op (β₃.hom.app (op (termObj Y)) x)) u =
          Cech.val x (point c j u))
    (P : @AlgebraicCurve.Pic k Y.functionField _ _ (ffAlg c)) :
    affineCurvePicRestriction j (picEquivH1Gm c P) = picOpen c j P := by
  let := ffAlg c
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective P
  rw [picEquivH1Gm_mk' c D, restriction_boundary c j β₂ β₃ h₁₂ h₂₃]
  have hx : globalDivEquiv c ((divisorEquiv c).symm D) =
      Finsupp.domCongr (placeEquiv c).symm D := by
    apply (Finsupp.domCongr (placeEquiv c)).injective
    have h1 : Finsupp.domCongr (placeEquiv c) (globalDivEquiv c ((divisorEquiv c).symm D)) = D :=
      (divisorEquiv c).apply_symm_apply D
    rw [h1]
    ext v
    simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  have hsec : globalDivEquiv (j ≫ c) ((Dq (j ≫ c)).obj.map (termJ j).op
      (β₃.hom.app (op (termObj Y)) ((divisorEquiv c).symm D))) =
        restrict c j (Finsupp.domCongr (placeEquiv c).symm D) := by
    ext u
    rw [globalDivEquiv_apply, hβ, ← globalDivEquiv_apply, hx]
    try rfl
  change _ = openClass (j ≫ c) (restrict c j ((Finsupp.domCongr (placeEquiv c).symm) D))
  rw [← hsec]
  simp only [openClass, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]
  try rfl

private theorem mem_closure_of_picOpen_eq_zero
    (P : @AlgebraicCurve.Pic k Y.functionField _ _ (ffAlg c)) (hP : picOpen c j P = 0) :
    P ∈ AddSubgroup.closure ((fun x => @WeilConjectures.Curve.placeClass k Y.functionField _ _
      (ffAlg c) (placeOf c x)) '' affineCurveBoundaryPoints c j) := by
  let := ffAlg c
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective P
  obtain ⟨D', hD'⟩ : ∃ D' : Points c →₀ ℤ, D' = Finsupp.domCongr (placeEquiv c).symm D :=
    ⟨_, rfl⟩
  have h1 : openClass (j ≫ c) (restrict c j D') = 0 := by
    rw [hD']
    exact hP
  simp only [openClass, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at h1
  rw [AddEquiv.map_eq_zero_iff, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    AddMonoidHom.mem_range] at h1
  obtain ⟨s, hs⟩ := h1
  obtain ⟨f, rfl⟩ := globalUnit_surjective (j ≫ c) s
  have hf : unitDiv (j ≫ c) f = restrict c j D' := by
    have h2 := congrArg (globalDivEquiv (j ≫ c)) hs
    rw [AddEquiv.apply_symm_apply] at h2
    exact h2
  obtain ⟨g, hg⟩ : ∃ g : Y.functionFieldˣ, Units.map (fieldIso j).toMonoidHom g = f :=
    ⟨Units.map (fieldIso j).symm.toMonoidHom f, Units.ext (by simp)⟩
  obtain ⟨E, hE⟩ : ∃ E : Points c →₀ ℤ, E = D' - unitDiv c g := ⟨_, rfl⟩
  have hres : restrict c j E = 0 := by
    rw [hE, map_sub, restrict_unitDiv, hg, hf, sub_self]
  have hsupp : ∀ x ∈ E.support, x ∈ affineCurveBoundaryPoints c j := by
    intro x hx
    show x.1 (default : Spec (CommRingCat.of k)) ∉ Set.range j
    intro hmem
    obtain ⟨u, rfl⟩ := exists_point_of_mem c j x hmem
    have h0 : E (point c j u) = 0 := congrArg (fun F : Points (j ≫ c) →₀ ℤ => F u) hres
    exact (Finsupp.mem_support_iff.mp hx) h0
  have hprin : (QuotientAddGroup.mk (Finsupp.domCongr (placeEquiv c) (unitDiv c g)) :
      AlgebraicCurve.Pic k Y.functionField) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨(g : Y.functionField), g.ne_zero, fun v => ?_⟩
    rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, unitDiv_apply,
      show placeOf c ((placeEquiv c).symm v) = v from (placeEquiv c).apply_symm_apply v]
  have hD : D = Finsupp.domCongr (placeEquiv c) E +
      Finsupp.domCongr (placeEquiv c) (unitDiv c g) := by
    rw [← map_add, hE, sub_add_cancel, hD']
    ext v
    simp [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  rw [hD, QuotientAddGroup.mk_add, hprin, add_zero]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Points c →₀ ℤ) →+ AlgebraicCurve.Pic k Y.functionField,
      ∀ F, Φ F = QuotientAddGroup.mk (Finsupp.domCongr (placeEquiv c) F) :=
    ⟨(QuotientAddGroup.mk' _).comp (Finsupp.domCongr (placeEquiv c)).toAddMonoidHom,
      fun _ => rfl⟩
  rw [← hΦ, ← Finsupp.sum_single E, map_finsuppSum, Finsupp.sum]
  refine AddSubgroup.sum_mem _ fun x hx => ?_
  have hn : Φ (Finsupp.single x (E x)) = (E x) • Φ (Finsupp.single x 1) := by
    have h3 := map_zsmul (Φ.comp (Finsupp.singleAddHom x)) (E x) 1
    simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, zsmul_eq_mul,
      mul_one] at h3
    exact h3
  rw [hn]
  have hmem : Φ (Finsupp.single x 1) ∈ (fun x => @WeilConjectures.Curve.placeClass k
      Y.functionField _ _ (ffAlg c) (placeOf c x)) '' affineCurveBoundaryPoints c j := by
    refine ⟨x, hsupp x hx, ?_⟩
    rw [hΦ, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
    try rfl
  exact zsmul_mem (AddSubgroup.subset_closure hmem) _

end Aux

private theorem addSubgroup_fg_of_le {M : Type*} [AddCommGroup M] {H L : AddSubgroup M}
    (hL : L.FG) (h : H ≤ L) : H.FG := by
  have h1 : (AddSubgroup.toIntSubmodule L).FG := by
    rw [Submodule.fg_iff_addSubgroup_fg, AddSubgroup.toIntSubmodule_toAddSubgroup]
    exact hL
  have h2 : (AddSubgroup.toIntSubmodule H).FG :=
    Submodule.FG.of_le h1 (AddSubgroup.toIntSubmodule.monotone h)
  rw [Submodule.fg_iff_addSubgroup_fg, AddSubgroup.toIntSubmodule_toAddSubgroup] at h2
  exact h2

section Boundary

variable {k : Type} [Field k] [IsAlgClosed k] {Y U : Scheme.{0}} [IsIntegral Y] [IsIntegral U]
  (c : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (j : U ⟶ Y) [IsOpenImmersion j] [SmoothOfRelativeDimension 1 (j ≫ c)]

omit [SmoothOfRelativeDimension 1 (j ≫ c)] in

private theorem finite_boundary [Nonempty U] : (affineCurveBoundaryPoints c j).Finite := by
  have := isLocallyNoetherian_of_curve c
  have : CompactSpace Y := compactSpace_of_isProper c
  have : IsNoetherian Y := { }
  have hZ : IsClosed (Set.range j)ᶜ := (IsOpenImmersion.isOpen_range j).isClosed_compl
  obtain ⟨S, hSf, hSc, hSi, hSU⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have hsing : ∀ t ∈ S, ∃ z : Y, t = {z} := by
    intro t ht
    obtain ⟨z, hz⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
    refine ⟨z, ?_⟩
    have hzZ : z ∈ (Set.range j)ᶜ := by
      rw [hSU]
      exact Set.mem_sUnion_of_mem hz.mem ht
    have hzg : z ≠ genericPoint Y := fun h =>
      hzZ ⟨genericPoint U, (genericPoint_eq_of_isOpenImmersion j).trans h.symm⟩
    have hcl := (WeilConjectures.TraceFormula.Finiteness.isClosed_or_eq_genericPoint c
      z).resolve_right hzg
    rw [← hz.def, hcl.closure_eq]
  have hZfin : ((Set.range j)ᶜ : Set Y).Finite := by
    rw [hSU]
    refine hSf.sUnion fun t ht => ?_
    obtain ⟨z, rfl⟩ := hsing t ht
    exact Set.finite_singleton z
  have hinj : Function.Injective
      (fun x : Points c => x.1 (default : Spec (CommRingCat.of k))) := by
    intro x y hxy
    have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    have h : toSection c x = toSection c y := (pointEquivClosedPoint c).injective
      (Subtype.ext (by rw [pointEquiv_toSection, pointEquiv_toSection]; exact hxy))
    exact Subtype.ext (congrArg Subtype.val h)
  exact hZfin.preimage fun a _ b _ hab => hinj hab

private theorem exists_boundary [IsAffine U] [Nonempty U] :
    ∃ x : Points c, x ∈ affineCurveBoundaryPoints c j := by
  by_contra hne
  simp only [not_exists] at hne
  have hsurj : Function.Surjective j := by
    intro y
    rcases WeilConjectures.TraceFormula.Finiteness.isClosed_or_eq_genericPoint c y with hcl | rfl
    · have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
      let x := (pointEquivClosedPoint c).symm ⟨y, hcl⟩
      let t : Points c := ⟨x.val, by
        change (x.val ≫ 𝟙 Y) ≫ c = 𝟙 _
        rw [Category.comp_id]
        exact x.property⟩
      have ht : t.val (default : Spec (CommRingCat.of k)) = y := by
        have he : toSection c t = x := rfl
        rw [← pointEquiv_toSection c t, he, Equiv.apply_symm_apply]
      have h := hne t
      simp only [affineCurveBoundaryPoints, Set.mem_ofPred_eq, not_not] at h
      rw [ht] at h
      exact h
    · exact ⟨genericPoint U, genericPoint_eq_of_isOpenImmersion j⟩
  have : IsIso j := (isIso_iff_isOpenImmersion_and_surjective j).mpr ⟨inferInstance, ⟨hsurj⟩⟩
  have : UniversallyClosed (j ≫ c) := inferInstance
  have hfield : IsField Γ(U, ⊤) := isField_of_universallyClosed k (j ≫ c)
  have : Nonempty (⊤ : U.Opens) := ⟨⟨Classical.arbitrary U, trivial⟩⟩
  obtain ⟨φ, hφ, hfin, -⟩ := exists_polynomial_finite (j ≫ c) (isAffineOpen_top U)
  let := φ.toAlgebra
  have : Module.Finite (Polynomial k) Γ(U, ⊤) := hfin
  exact Polynomial.not_isField k (isField_of_isIntegral_of_isField hφ hfield)

end Boundary

end WeilConjectures.Etale.RSFINp8s3

open WeilConjectures WeilConjectures.Etale in

/-- Picard group of an affine curve as a quotient of that of its compactification -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {Y U : Scheme.{0}} [IsIntegral Y]
    (c : Y ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
    (j : U ⟶ Y) [IsOpenImmersion j] [IsAffine U] [Nonempty U] :
    (WeilConjectures.Etale.affineCurvePicRestriction j).ker =
        WeilConjectures.Etale.affineCurveBoundaryPic c j ∧
      Function.Surjective (WeilConjectures.Etale.affineCurvePicRestriction j) ∧
      letI := ffAlg c
      (∀ x : (Gm U).H 1, ∃ z : AlgebraicCurve.Pic0 k Y.functionField,
        WeilConjectures.Etale.affineCurvePicRestriction j
          (picEquivH1Gm c (WeilConjectures.Curve.toPic k Y.functionField z)) = x) ∧
      AddSubgroup.FG ((WeilConjectures.Etale.affineCurvePicRestriction j).comp
        ((picEquivH1Gm c).toAddMonoidHom.comp
          (WeilConjectures.Curve.toPic k Y.functionField))).ker := by
  have : IsIntegral U := isIntegral_of_isOpenImmersion j
  have : SmoothOfRelativeDimension 1 (j ≫ c) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j ≫ c))
  have : CompactSpace Y := compactSpace_of_isProper c
  obtain ⟨A, hA⟩ := exists_finiteDimensional_ratFunc (j ≫ c)
  let := A
  have := hA
  obtain ⟨β₂, β₃, h₁₂, h₂₃, hβ⟩ := WeilConjectures.Etale.RSFINp8s3.exists_divSeq_hom c j
  have key := WeilConjectures.Etale.RSFINp8s3.key c j β₂ β₃ h₁₂ h₂₃ hβ
  let := ffAlg c
  have := hasPrincipalDivisors_ff c
  have := WeilConjectures.isCurveOver_functionField c
  obtain ⟨x₀, hx₀⟩ := WeilConjectures.Etale.RSFINp8s3.exists_boundary c j
  refine ⟨?_, fun z => ?_, fun z => ?_, ?_⟩
  · apply le_antisymm
    · intro y hy
      rw [AddMonoidHom.mem_ker] at hy
      obtain ⟨P, rfl⟩ := (picEquivH1Gm c).surjective y
      rw [key] at hy
      have hP := WeilConjectures.Etale.RSFINp8s3.mem_closure_of_picOpen_eq_zero c j P hy
      have hm := AddSubgroup.mem_map_of_mem (picEquivH1Gm c).toAddMonoidHom hP
      rw [AddMonoidHom.map_closure, ← Set.image_comp] at hm
      exact hm
    · rw [WeilConjectures.Etale.affineCurveBoundaryPic, AddSubgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
      change WeilConjectures.Etale.affineCurvePicRestriction j
        (picEquivH1Gm c (WeilConjectures.Curve.placeClass (placeOf c x))) = 0
      rw [key, WeilConjectures.PoincareDuality.OpenDivisors.picOpen_placeClass c j x
        (WeilConjectures.Etale.RSFINp8s3.not_point c j hx)]
  · obtain ⟨P, hP⟩ := WeilConjectures.PoincareDuality.OpenDivisors.picOpen_surjective c j z
    exact ⟨picEquivH1Gm c P, (key P).trans hP⟩
  · obtain ⟨P, rfl⟩ := WeilConjectures.PoincareDuality.OpenDivisors.picOpen_surjective c j z
    have hB : WeilConjectures.Curve.picDeg k Y.functionField
        (WeilConjectures.Curve.placeClass (placeOf c x₀)) = 1 :=
      WeilConjectures.Curve.picDeg_placeClass _
        (AlgebraicCurve.IsCurveOver.deg_eq_one_of_isAlgClosed _)
    have hz : WeilConjectures.Curve.picDeg k Y.functionField
        (P - WeilConjectures.Curve.picDeg k Y.functionField P •
          WeilConjectures.Curve.placeClass (placeOf c x₀)) = 0 := by
      rw [map_sub, map_zsmul, hB]
      simp
    obtain ⟨w, hw⟩ := (WeilConjectures.Curve.mem_range_toPic _).mpr hz
    refine ⟨w, ?_⟩
    rw [key, hw, map_sub, map_zsmul,
      WeilConjectures.PoincareDuality.OpenDivisors.picOpen_placeClass c j x₀
        (WeilConjectures.Etale.RSFINp8s3.not_point c j hx₀), smul_zero, sub_zero]
  · obtain ⟨ψ, hψ⟩ : ∃ ψ : AlgebraicCurve.Pic0 k Y.functionField →+ (Gm U).H 1,
        ψ = (WeilConjectures.Etale.affineCurvePicRestriction j).comp
          ((picEquivH1Gm c).toAddMonoidHom.comp
            (WeilConjectures.Curve.toPic k Y.functionField)) := ⟨_, rfl⟩
    rw [← hψ]
    have hT : (AddSubgroup.closure ((fun x => WeilConjectures.Curve.placeClass
        (placeOf c x)) '' WeilConjectures.Etale.affineCurveBoundaryPoints c j)).FG := by
      have := ((WeilConjectures.Etale.RSFINp8s3.finite_boundary c j).image
        (fun x => WeilConjectures.Curve.placeClass (placeOf c x))).to_subtype
      exact (AddGroup.fg_iff_addSubgroup_fg _).mp (AddGroup.closure_finite_fg _)
    have hle : ψ.ker.map (WeilConjectures.Curve.toPic k Y.functionField) ≤
        AddSubgroup.closure ((fun x => WeilConjectures.Curve.placeClass
          (placeOf c x)) '' WeilConjectures.Etale.affineCurveBoundaryPoints c j) := by
      rintro _ ⟨w, hw, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker] at hw
      rw [hψ] at hw
      apply WeilConjectures.Etale.RSFINp8s3.mem_closure_of_picOpen_eq_zero c j
      rw [← key]
      exact hw
    have hmap := WeilConjectures.Etale.RSFINp8s3.addSubgroup_fg_of_le hT hle
    rw [← AddGroup.fg_iff_addSubgroup_fg] at hmap ⊢
    have := hmap
    exact AddGroup.fg_of_surjective (f := (AddSubgroup.equivMapOfInjective ψ.ker _
      WeilConjectures.Curve.toPic_injective).symm.toAddMonoidHom)
      (AddSubgroup.equivMapOfInjective ψ.ker _
        WeilConjectures.Curve.toPic_injective).symm.surjective
end

end
