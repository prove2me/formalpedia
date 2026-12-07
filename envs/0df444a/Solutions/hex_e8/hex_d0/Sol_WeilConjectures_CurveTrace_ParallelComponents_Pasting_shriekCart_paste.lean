-- Prove2me | solution 1 for WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCart_paste
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:11:38.024629+00:00
-- url     : https://prove2.me/submissions/ee16060c-ef73-477e-b332-b6a756d6b53c

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.ParallelComponents.Pasting.shriekCart_paste`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
namespace WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false

section
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)

theorem pushComp_hom_app (H : SmallEtaleAbelianSheaf X) (V : (SmallEtaleSite Z)ᵒᵖ) :
    ((smallEtalePushforwardComp f g).hom.app H).hom.app V =
      H.obj.map ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) f g).hom.app
        V.unop).op := rfl
theorem pushComp_inv_app (H : SmallEtaleAbelianSheaf X) (V : (SmallEtaleSite Z)ᵒᵖ) :
    ((smallEtalePushforwardComp f g).inv.app H).hom.app V =
      H.obj.map ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) f g).inv.app
        V.unop).op := rfl

theorem push_map_app {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G) (V : (SmallEtaleSite Y)ᵒᵖ) :
    ((smallEtalePushforward f).map φ).hom.app V = φ.hom.app (op ((smallEtaleBaseChange f).obj V.unop)) := rfl
end

variable {X X' X'' Y Y' Y'' : Scheme.{0}}
  {f : Y ⟶ X}

section
variable {A B C : Scheme.{0}} (p : A ⟶ B) (q : B ⟶ C)

theorem unit_pullbackComp (c : SmallEtaleAbelianSheaf C) :
    (smallEtalePullbackPushforwardAdjunction q).unit.app c ≫
      (smallEtalePushforward q).map ((smallEtalePullbackPushforwardAdjunction p).unit.app
        ((smallEtalePullback q).obj c)) ≫
      (smallEtalePushforwardComp p q).hom.app _ =
    (smallEtalePullbackPushforwardAdjunction (p ≫ q)).unit.app c ≫
      (smallEtalePushforward (p ≫ q)).map ((smallEtalePullbackComp p q).hom.app c) := by
  have k := unit_conjugateEquiv ((smallEtalePullbackPushforwardAdjunction q).comp
    (smallEtalePullbackPushforwardAdjunction p)) (smallEtalePullbackPushforwardAdjunction (p ≫ q))
    (smallEtalePullbackComp p q).hom c
  have e : conjugateEquiv ((smallEtalePullbackPushforwardAdjunction q).comp
      (smallEtalePullbackPushforwardAdjunction p)) (smallEtalePullbackPushforwardAdjunction (p ≫ q))
      (smallEtalePullbackComp p q).hom = (smallEtalePushforwardComp p q).hom :=
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _
  rw [e, Adjunction.comp_unit_app, Category.assoc] at k
  exact k
end

end WeilConjectures.Etale
end

end

section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Pasting
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {U X Y P : Scheme.{0}} (j : U ⟶ X) [Etale j] (f : Y ⟶ X)
  (p : P ⟶ U) (j' : P ⟶ Y) [Etale j'] (H : IsPullback p j' j f)

theorem restrCart_hom_app (G : SmallEtaleAbelianSheaf Y) (W : (SmallEtaleSite U)ᵒᵖ) :
    ((restrCartesianPushforwardIso j f p j' H).hom.app G).hom.app W =
      G.obj.map ((shriekCartesianSiteIso j f p j' H).hom.app W.unop).op := rfl

theorem restr_map_app {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G) (W : (SmallEtaleSite U)ᵒᵖ) :
    ((restr j).map φ).hom.app W = φ.hom.app (op ((etaleMap j).obj W.unop)) := rfl

theorem shriekCart_unit_hom (F : SmallEtaleAbelianSheaf U) :
    (shriekAdj j).unit.app F ≫
      (restr j).map ((smallEtalePullbackPushforwardAdjunction f).unit.app ((shriek j).obj F)) ≫
      (restr j).map ((smallEtalePushforward f).map ((shriekCartesianIso j f p j' H).hom.app F)) ≫
      (restrCartesianPushforwardIso j f p j' H).hom.app ((shriek j').obj ((smallEtalePullback p).obj F)) =
    (smallEtalePullbackPushforwardAdjunction p).unit.app F ≫
      (smallEtalePushforward p).map ((shriekAdj j').unit.app ((smallEtalePullback p).obj F)) := by
  have h := shriekCartesianIso_unit j f p j' H F
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Category.assoc] at h
  rw [reassoc_of% h, Iso.inv_hom_id_app]
  exact congrArg (_ ≫ ·) (Category.comp_id _)
end

variable {U X Y₁ Y₂ P₁ P₂ : Scheme.{0}} {j : U ⟶ X} [Etale j] {f₂ : Y₂ ⟶ X} {p₂ : P₂ ⟶ U}
  {j₂ : P₂ ⟶ Y₂} [Etale j₂] (H₂ : IsPullback p₂ j₂ j f₂) {f₁ : Y₁ ⟶ Y₂} {p₁ : P₁ ⟶ P₂}
  {j₁ : P₁ ⟶ Y₁} [Etale j₁] (H₁ : IsPullback p₁ j₁ j₂ f₁)

omit [Etale j] [Etale j₂] [Etale j₁] in
set_option linter.unusedSimpArgs false in

theorem siteIso_paste_left {W : Scheme.{0}} (w : W ⟶ U) :
    ((IsPullback.of_hasPullback w (p₁ ≫ p₂)).paste_vert (H₁.paste_horiz H₂)).isoPullback.hom =
      pullback.map w (p₁ ≫ p₂) w (p₁ ≫ p₂) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
        (pullbackLeftPullbackSndIso w p₂ p₁).inv ≫
        ((IsPullback.of_hasPullback (pullback.snd w p₂) p₁).paste_vert H₁).isoPullback.hom ≫
        pullback.lift (pullback.fst (pullback.snd w p₂ ≫ j₂) f₁ ≫
            ((IsPullback.of_hasPullback w p₂).paste_vert H₂).isoPullback.hom)
          (pullback.snd _ f₁) (by
            rw [Category.assoc, IsPullback.isoPullback_hom_snd]
            exact pullback.condition (f := pullback.snd w p₂ ≫ j₂) (g := f₁)) ≫
        (pullbackLeftPullbackSndIso (w ≫ j) f₂ f₁).hom ≫
        pullback.map (w ≫ j) (f₁ ≫ f₂) (w ≫ j) (f₁ ≫ f₂) (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, Category.id_comp, Category.comp_id, IsPullback.isoPullback_hom_fst,
      IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
      pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd,
      pullbackLeftPullbackSndIso_hom_fst, pullbackLeftPullbackSndIso_hom_snd_assoc,
      pullbackLeftPullbackSndIso_inv_fst_assoc, pullbackLeftPullbackSndIso_inv_snd_snd,
      pullbackLeftPullbackSndIso_inv_snd_snd_assoc,
      pullbackLeftPullbackSndIso_inv_fst_snd_assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
      pullbackLeftPullbackSndIso_inv_fst, pullback.congrHom_hom,
      pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
      pullback.map, limit.lift_π, limit.lift_π_assoc, PullbackCone.mk_π_app]
  · simp only [Category.assoc, Category.id_comp, Category.comp_id, IsPullback.isoPullback_hom_fst,
      IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
      pullbackLeftPullbackSndIso_hom_fst_assoc, pullbackLeftPullbackSndIso_hom_snd,
      pullbackLeftPullbackSndIso_hom_fst, pullbackLeftPullbackSndIso_hom_snd_assoc,
      pullbackLeftPullbackSndIso_inv_fst_assoc, pullbackLeftPullbackSndIso_inv_snd_snd,
      pullbackLeftPullbackSndIso_inv_snd_snd_assoc,
      pullbackLeftPullbackSndIso_inv_fst_snd_assoc, pullbackLeftPullbackSndIso_inv_fst_snd,
      pullbackLeftPullbackSndIso_inv_fst, pullback.congrHom_hom,
      pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_snd_assoc, pullback.lift_snd,
      pullback.map, limit.lift_π, limit.lift_π_assoc, PullbackCone.mk_π_app]

set_option linter.unusedSimpArgs false in

theorem restrCart_paste (G : SmallEtaleAbelianSheaf Y₁) :
    (restrCartesianPushforwardIso j (f₁ ≫ f₂) (p₁ ≫ p₂) j₁ (H₁.paste_horiz H₂)).hom.app G =
      (restr j).map ((smallEtalePushforwardComp f₁ f₂).inv.app G) ≫
        (restrCartesianPushforwardIso j f₂ p₂ j₂ H₂).hom.app ((smallEtalePushforward f₁).obj G) ≫
        (smallEtalePushforward p₂).map ((restrCartesianPushforwardIso j₂ f₁ p₁ j₁ H₁).hom.app G) ≫
        (smallEtalePushforwardComp p₁ p₂).hom.app ((restr j₁).obj G) := by
  ext W : 3
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, push_map_app, restr_map_app,
    restrCart_hom_app, pushComp_hom_app, pushComp_inv_app]
  change G.obj.map _ = G.obj.map _ ≫ G.obj.map _ ≫ G.obj.map _ ≫ G.obj.map _
  simp only [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  simp only [Quiver.Hom.unop_op, unop_comp, Functor.op_map]
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left]
  simp only [shriekCartesianSiteIso, NatIso.ofComponents_hom_app, etaleMap_map_left, smallEtaleBaseChange]
  simp only [MorphismProperty.Over.isoMk_hom_left, MorphismProperty.Over.pullback_map_left,
    MorphismProperty.Over.pullbackComp_hom_app_left, MorphismProperty.Over.pullbackComp_inv_app_left]
  dsimp only [id]
  simp only [MorphismProperty.Over.pullback_map_left]
  simp only [Category.assoc]
  exact siteIso_paste_left H₂ H₁ (unop W).hom

/-- Base change of extension by zero along pasted cartesian squares -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf U) :
    (shriekCartesianIso j (f₁ ≫ f₂) (p₁ ≫ p₂) j₁ (H₁.paste_horiz H₂)).hom.app F =
      (smallEtalePullbackComp f₁ f₂).hom.app ((shriek j).obj F) ≫
        (smallEtalePullback f₁).map ((shriekCartesianIso j f₂ p₂ j₂ H₂).hom.app F) ≫
        (shriekCartesianIso j₂ f₁ p₁ j₁ H₁).hom.app ((smallEtalePullback p₂).obj F) ≫
        (shriek j₁).map ((smallEtalePullbackComp p₁ p₂).inv.app F) := by
  apply (((shriekAdj j).comp (smallEtalePullbackPushforwardAdjunction (f₁ ≫ f₂))).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply (cancel_mono ((restrCartesianPushforwardIso j (f₁ ≫ f₂) (p₁ ≫ p₂) j₁ (H₁.paste_horiz H₂)).hom.app
    ((shriek j₁).obj ((smallEtalePullback (p₁ ≫ p₂)).obj F)))).1
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Category.assoc]
  rw [shriekCart_unit_hom j (f₁ ≫ f₂) (p₁ ≫ p₂) j₁ (H₁.paste_horiz H₂) F, restrCart_paste H₂ H₁]
  have hA := congrArg (fun z => (restr j).map z) (unit_pullbackComp f₁ f₂ ((shriek j).obj F))
  have nB := (smallEtalePushforwardComp f₁ f₂).hom.naturality
    ((smallEtalePullback f₁).map ((shriekCartesianIso j f₂ p₂ j₂ H₂).hom.app F) ≫
      (shriekCartesianIso j₂ f₁ p₁ j₁ H₁).hom.app ((smallEtalePullback p₂).obj F) ≫
      (shriek j₁).map ((smallEtalePullbackComp p₁ p₂).inv.app F))
  have hB : (smallEtalePushforwardComp f₁ f₂).hom.app _ ≫ (smallEtalePushforward (f₁ ≫ f₂)).map
      ((smallEtalePullback f₁).map ((shriekCartesianIso j f₂ p₂ j₂ H₂).hom.app F) ≫
        (shriekCartesianIso j₂ f₁ p₁ j₁ H₁).hom.app ((smallEtalePullback p₂).obj F) ≫
        (shriek j₁).map ((smallEtalePullbackComp p₁ p₂).inv.app F)) ≫
      (smallEtalePushforwardComp f₁ f₂).inv.app _ =
      (smallEtalePushforward f₂).map ((smallEtalePushforward f₁).map
      ((smallEtalePullback f₁).map ((shriekCartesianIso j f₂ p₂ j₂ H₂).hom.app F) ≫
        (shriekCartesianIso j₂ f₁ p₁ j₁ H₁).hom.app ((smallEtalePullback p₂).obj F) ≫
        (shriek j₁).map ((smallEtalePullbackComp p₁ p₂).inv.app F))) := by
    have e := nB =≫ (smallEtalePushforwardComp f₁ f₂).inv.app
      ((shriek j₁).obj ((smallEtalePullback (p₁ ≫ p₂)).obj F))
    simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at e
    exact e.symm
  have hBr := congrArg (fun z => (restr j).map z) hB
  have hC := ((smallEtalePullbackPushforwardAdjunction f₁).unit.naturality
    ((shriekCartesianIso j f₂ p₂ j₂ H₂).hom.app F)).symm
  have hCr := congrArg (fun z => (restr j).map ((smallEtalePushforward f₂).map z)) hC
  have hD := (restrCartesianPushforwardIso j f₂ p₂ j₂ H₂).hom.naturality
    ((smallEtalePullbackPushforwardAdjunction f₁).unit.app ((shriek j₂).obj ((smallEtalePullback p₂).obj F)) ≫
      (smallEtalePushforward f₁).map ((shriekCartesianIso j₂ f₁ p₁ j₁ H₁).hom.app ((smallEtalePullback p₂).obj F) ≫
        (shriek j₁).map ((smallEtalePullbackComp p₁ p₂).inv.app F)))
  have hE := shriekCart_unit_hom j f₂ p₂ j₂ H₂ F
  have hF := congrArg (fun z => (smallEtalePushforward p₂).map z)
    ((restrCartesianPushforwardIso j₂ f₁ p₁ j₁ H₁).hom.naturality
      ((shriek j₁).map ((smallEtalePullbackComp p₁ p₂).inv.app F)))
  have hG := congrArg (fun z => (smallEtalePushforward p₂).map z)
    (shriekCart_unit_hom j₂ f₁ p₁ j₁ H₁ ((smallEtalePullback p₂).obj F))
  have hH := congrArg (fun z => (smallEtalePushforward p₂).map ((smallEtalePushforward p₁).map z))
    ((shriekAdj j₁).unit.naturality ((smallEtalePullbackComp p₁ p₂).inv.app F))
  have hI := (smallEtalePushforwardComp p₁ p₂).hom.naturality
    ((smallEtalePullbackComp p₁ p₂).inv.app F ≫ (shriekAdj j₁).unit.app ((smallEtalePullback (p₁ ≫ p₂)).obj F))
  have hJ := unit_pullbackComp p₁ p₂ F
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj,
    CategoryTheory.Functor.map_comp, Category.assoc] at hA hBr hCr hD hE hF hG hH hI hJ ⊢
  rw [← reassoc_of% hA, reassoc_of% hBr, reassoc_of% hCr, reassoc_of% hD, reassoc_of% hE, reassoc_of% hF,
    reassoc_of% hG, ← reassoc_of% hH, hI, reassoc_of% hJ, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

end WeilConjectures.CurveTrace.ParallelComponents.Pasting
end

end
