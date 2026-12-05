-- Prove2me | solution 1 for WeilConjectures.Etale.shriekCartesianIso_paste
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:29:39.945588+00:00
-- url     : https://prove2.me/submissions/970404af-6577-4e6b-b5cd-8e548ecbe018

import Mathlib
import Definitions.hex_42.hex_b4.Def_WeilConjectures_CurveTrace_ShriekCartesianUnit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.shriekCartesianIso_paste`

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

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.Etale.RScrii

open WeilConjectures.CurveTrace.ParallelComponents.Pasting

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section AbsMate
variable {A B C D E G : Type*} [Category A] [Category B] [Category C] [Category D] [Category E] [Category G]

theorem ofNatIsoRight_unit_app' {F : A ⥤ B} {R R' : B ⥤ A} (adj : F ⊣ R) (iso : R ≅ R') (x : A) :
    (adj.ofNatIsoRight iso).unit.app x = adj.unit.app x ≫ iso.hom.app (F.obj x) := by
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_id]

theorem leftAdjointUniq_app_eq {F F' : A ⥤ B} {R : B ⥤ A} (adj1 : F ⊣ R) (adj2 : F' ⊣ R) (x : A)
    (φ : F.obj x ⟶ F'.obj x) (h : adj1.unit.app x ≫ R.map φ = adj2.unit.app x) :
    (adj1.leftAdjointUniq adj2).hom.app x = φ := by
  apply (adj1.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.unit_leftAdjointUniq_hom_app, h]

variable {Lj : A ⥤ B} {Rj : B ⥤ A} (aj : Lj ⊣ Rj)
  {Lf2 : B ⥤ C} {Rf2 : C ⥤ B} (af2 : Lf2 ⊣ Rf2)
  {Lp2 : A ⥤ D} {Rp2 : D ⥤ A} (ap2 : Lp2 ⊣ Rp2)
  {Lj2 : D ⥤ C} {Rj2 : C ⥤ D} (aj2 : Lj2 ⊣ Rj2)
  {Lf1 : C ⥤ E} {Rf1 : E ⥤ C} (af1 : Lf1 ⊣ Rf1)
  {Lp1 : D ⥤ G} {Rp1 : G ⥤ D} (ap1 : Lp1 ⊣ Rp1)
  {Lj1 : G ⥤ E} {Rj1 : E ⥤ G} (aj1 : Lj1 ⊣ Rj1)
  {Lf : B ⥤ E} {Rf : E ⥤ B} (af : Lf ⊣ Rf)
  {Lp : A ⥤ G} {Rp : G ⥤ A} (ap : Lp ⊣ Rp)
  (cf : Lf ≅ Lf2 ⋙ Lf1) (cp : Lp ≅ Lp2 ⋙ Lp1)
  (ψf : Rf1 ⋙ Rf2 ≅ Rf) (ψp : Rp1 ⋙ Rp2 ≅ Rp)
  (ρ₂ : Rf2 ⋙ Rj ≅ Rj2 ⋙ Rp2) (ρ₁ : Rf1 ⋙ Rj2 ≅ Rj1 ⋙ Rp1) (ρ : Rf ⋙ Rj ≅ Rj1 ⋙ Rp)

theorem mate_paste
    (hf : ∀ c, af2.unit.app c ≫ Rf2.map (af1.unit.app (Lf2.obj c)) ≫ ψf.hom.app _ =
      af.unit.app c ≫ Rf.map (cf.hom.app c))
    (hp : ∀ a, ap2.unit.app a ≫ Rp2.map (ap1.unit.app (Lp2.obj a)) ≫ ψp.hom.app _ =
      ap.unit.app a ≫ Rp.map (cp.hom.app a))
    (hρ : ∀ M, ρ.hom.app M = Rj.map (ψf.inv.app M) ≫ ρ₂.hom.app (Rf1.obj M) ≫ Rp2.map (ρ₁.hom.app M) ≫
      ψp.hom.app (Rj1.obj M))
    (x : A) :
    ((aj.comp af).leftAdjointUniq ((ap.comp aj1).ofNatIsoRight ρ.symm)).hom.app x =
      cf.hom.app (Lj.obj x) ≫ Lf1.map (((aj.comp af2).leftAdjointUniq ((ap2.comp aj2).ofNatIsoRight ρ₂.symm)).hom.app x) ≫
        ((aj2.comp af1).leftAdjointUniq ((ap1.comp aj1).ofNatIsoRight ρ₁.symm)).hom.app (Lp2.obj x) ≫
        Lj1.map (cp.inv.app x) := by
  set σ₂ := (aj.comp af2).leftAdjointUniq ((ap2.comp aj2).ofNatIsoRight ρ₂.symm)
  set σ₁ := (aj2.comp af1).leftAdjointUniq ((ap1.comp aj1).ofNatIsoRight ρ₁.symm)
  have u₂ := Adjunction.unit_leftAdjointUniq_hom_app (aj.comp af2) ((ap2.comp aj2).ofNatIsoRight ρ₂.symm) x
  have u₁ := Adjunction.unit_leftAdjointUniq_hom_app (aj2.comp af1) ((ap1.comp aj1).ofNatIsoRight ρ₁.symm)
    (Lp2.obj x)
  rw [ofNatIsoRight_unit_app'] at u₂ u₁
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.comp_obj, Category.assoc, Iso.symm_hom] at u₂ u₁
  apply leftAdjointUniq_app_eq
  rw [ofNatIsoRight_unit_app', ← cancel_mono (ρ.hom.app _)]
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Functor.comp_obj, Category.assoc, Iso.symm_hom,
    Iso.inv_hom_id_app, Category.comp_id, Functor.map_comp]
  rw [hρ]

  have F1 : ∀ {Z} (k : Rj.obj (Rf.obj (Lf1.obj (Lf2.obj (Lj.obj x)))) ⟶ Z),
      Rj.map (af.unit.app (Lj.obj x)) ≫ Rj.map (Rf.map (cf.hom.app (Lj.obj x))) ≫ k =
        Rj.map (af2.unit.app (Lj.obj x)) ≫ Rj.map (Rf2.map (af1.unit.app (Lf2.obj (Lj.obj x)))) ≫
          Rj.map (ψf.hom.app _) ≫ k := by
    intro Z k
    simp only [← Functor.map_comp_assoc, Category.assoc, hf]

  have F2 : ∀ {M M' Z} (g : M ⟶ M') (k : Rj.obj (Rf.obj M') ⟶ Z),
      Rj.map (ψf.hom.app M) ≫ Rj.map (Rf.map g) ≫ k = Rj.map (Rf2.map (Rf1.map g)) ≫ Rj.map (ψf.hom.app M') ≫ k := by
    intro M M' Z g k
    simp only [← Functor.map_comp_assoc]
    rw [← ψf.hom.naturality g]; rfl
  have C1 : ∀ {M Z} (k : Rj.obj (Rf2.obj (Rf1.obj M)) ⟶ Z),
      Rj.map (ψf.hom.app M) ≫ Rj.map (ψf.inv.app M) ≫ k = k := by
    intro M Z k
    rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

  have F3 : ∀ {c c' Z} (g : c ⟶ c') (k : Rj.obj (Rf2.obj (Rf1.obj (Lf1.obj c'))) ⟶ Z),
      Rj.map (Rf2.map (af1.unit.app c)) ≫ Rj.map (Rf2.map (Rf1.map (Lf1.map g))) ≫ k =
        Rj.map (Rf2.map g) ≫ Rj.map (Rf2.map (af1.unit.app c')) ≫ k := by
    intro c c' Z g k
    have := af1.unit.naturality g
    simp only [Functor.id_map, Functor.comp_map] at this
    rw [← Functor.map_comp_assoc, ← Rf2.map_comp, ← this, Rf2.map_comp, Functor.map_comp_assoc]

  have F4 : ∀ {Z} (k : Rj.obj (Rf2.obj (Lj2.obj (Lp2.obj x))) ⟶ Z),
      aj.unit.app x ≫ Rj.map (af2.unit.app (Lj.obj x)) ≫ Rj.map (Rf2.map (σ₂.hom.app x)) ≫ k =
        ap2.unit.app x ≫ Rp2.map (aj2.unit.app (Lp2.obj x)) ≫ ρ₂.inv.app _ ≫ k := by
    intro Z k
    rw [reassoc_of% u₂]
  have F5 : ∀ {M M' Z} (g : M ⟶ M') (k : Rj.obj (Rf2.obj M') ⟶ Z),
      ρ₂.inv.app M ≫ Rj.map (Rf2.map g) ≫ k = Rp2.map (Rj2.map g) ≫ ρ₂.inv.app M' ≫ k := by
    intro M M' Z g k
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact (ρ₂.inv.naturality g).symm
  have C2 : ∀ {M Z} (k : Rp2.obj (Rj2.obj M) ⟶ Z), ρ₂.inv.app M ≫ ρ₂.hom.app M ≫ k = k := by
    intro M Z k; rw [Iso.inv_hom_id_app_assoc]

  have F6 : ∀ {Z} (k : Rp2.obj (Rj2.obj (Rf1.obj (Lj1.obj (Lp1.obj (Lp2.obj x))))) ⟶ Z),
      Rp2.map (aj2.unit.app (Lp2.obj x)) ≫ Rp2.map (Rj2.map (af1.unit.app (Lj2.obj (Lp2.obj x)))) ≫
          Rp2.map (Rj2.map (Rf1.map (σ₁.hom.app (Lp2.obj x)))) ≫ k =
        Rp2.map (ap1.unit.app (Lp2.obj x)) ≫ Rp2.map (Rp1.map (aj1.unit.app (Lp1.obj (Lp2.obj x)))) ≫
          Rp2.map (ρ₁.inv.app _) ≫ k := by
    intro Z k
    simp only [← Functor.map_comp_assoc, Category.assoc]
    rw [u₁]
  have F7 : ∀ {M M' Z} (g : M ⟶ M') (k : Rp2.obj (Rj2.obj (Rf1.obj M')) ⟶ Z),
      Rp2.map (ρ₁.inv.app M) ≫ Rp2.map (Rj2.map (Rf1.map g)) ≫ k =
        Rp2.map (Rp1.map (Rj1.map g)) ≫ Rp2.map (ρ₁.inv.app M') ≫ k := by
    intro M M' Z g k
    have := ρ₁.inv.naturality g
    simp only [Functor.comp_map] at this
    rw [← Functor.map_comp_assoc, ← this, Functor.map_comp_assoc]
  have C3 : ∀ {M Z} (k : Rp2.obj (Rp1.obj (Rj1.obj M)) ⟶ Z),
      Rp2.map (ρ₁.inv.app M) ≫ Rp2.map (ρ₁.hom.app M) ≫ k = k := by
    intro M Z k
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have F8 : ∀ {c c' Z} (g : c ⟶ c') (k : Rp2.obj (Rp1.obj (Rj1.obj (Lj1.obj c'))) ⟶ Z),
      Rp2.map (Rp1.map (aj1.unit.app c)) ≫ Rp2.map (Rp1.map (Rj1.map (Lj1.map g))) ≫ k =
        Rp2.map (Rp1.map g) ≫ Rp2.map (Rp1.map (aj1.unit.app c')) ≫ k := by
    intro c c' Z g k
    have := aj1.unit.naturality g
    simp only [Functor.id_map, Functor.comp_map] at this
    rw [← Functor.map_comp_assoc, ← Rp1.map_comp, ← this, Rp1.map_comp, Functor.map_comp_assoc]
  have F10 : ap2.unit.app x ≫ Rp2.map (ap1.unit.app (Lp2.obj x)) ≫ ψp.hom.app _ ≫ Rp.map (cp.inv.app x) =
      ap.unit.app x := by
    rw [reassoc_of% (hp x), ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  rw [F1, F2, F2, F2, C1, F3, F4, F5, F5, F5, C2, F6, F7, C3, F8]
  rw [← F10]
  simp only [Category.assoc]
  congr 2
  have h := ψp.hom.naturality (cp.inv.app x ≫ aj1.unit.app (Lp.obj x))
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at h
  exact h

end AbsMate

variable {U X Y P₂ Y₁ P₁ : Scheme.{0}}
    (j : U ⟶ X) [Etale j] {f₂ : Y ⟶ X} {p₂ : P₂ ⟶ U} {j₂ : P₂ ⟶ Y} [Etale j₂]
    (H₂ : IsPullback p₂ j₂ j f₂) {f₁ : Y₁ ⟶ Y} {p₁ : P₁ ⟶ P₂} {j₁ : P₁ ⟶ Y₁} [Etale j₁]
    (H₁ : IsPullback p₁ j₁ j₂ f₁)

theorem rCPI_app {U X Y P : Scheme.{0}} (j : U ⟶ X) [Etale j] (f : Y ⟶ X) (p : P ⟶ U) (j' : P ⟶ Y) [Etale j']
    (H : IsPullback p j' j f) (M : SmallEtaleAbelianSheaf Y) (V : (SmallEtaleSite U)ᵒᵖ) :
    ((restrCartesianPushforwardIso j f p j' H).hom.app M).hom.app V =
      M.obj.map ((shriekCartesianSiteIso j f p j' H).hom.app V.unop).op := by
  first
  | rfl
  | simp [restrCartesianPushforwardIso]

theorem sCSI_left {U X Y P : Scheme.{0}} (j : U ⟶ X) [Etale j] (f : Y ⟶ X) (p : P ⟶ U) (j' : P ⟶ Y) [Etale j']
    (H : IsPullback p j' j f) (V : SmallEtaleSite U) :
    ((shriekCartesianSiteIso j f p j' H).hom.app V).left =
      ((IsPullback.of_hasPullback V.hom p).paste_vert H).isoPullback.hom := rfl

theorem siteAbs {W : Scheme.{0}} (v : W ⟶ U) :
    ((IsPullback.of_hasPullback v (p₁ ≫ p₂)).paste_vert (H₁.paste_horiz H₂)).isoPullback.hom =
      (pullbackLeftPullbackSndIso v p₂ p₁).inv ≫
        ((IsPullback.of_hasPullback (pullback.snd v p₂) p₁).paste_vert H₁).isoPullback.hom ≫
        pullback.lift (pullback.fst (pullback.snd v p₂ ≫ j₂) f₁ ≫
            ((IsPullback.of_hasPullback v p₂).paste_vert H₂).isoPullback.hom) (pullback.snd _ _)
          (by simp [pullback.condition]) ≫
        (pullbackLeftPullbackSndIso (v ≫ j) f₂ f₁).hom := by
  apply pullback.hom_ext
  · simp
  · simp

theorem siteP (V : SmallEtaleSite U) :
    (shriekCartesianSiteIso j (f₁ ≫ f₂) (p₁ ≫ p₂) j₁ (H₁.paste_horiz H₂)).hom.app V =
      (etaleMap j₁).map ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) p₁ p₂).hom.app V) ≫
        (shriekCartesianSiteIso j₂ f₁ p₁ j₁ H₁).hom.app ((smallEtaleBaseChange p₂).obj V) ≫
        (smallEtaleBaseChange f₁).map ((shriekCartesianSiteIso j f₂ p₂ j₂ H₂).hom.app V) ≫
        (MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) f₁ f₂).inv.app ((etaleMap j).obj V) := by
  apply MorphismProperty.Over.Hom.ext
  erw [MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left, MorphismProperty.Comma.comp_left,
    sCSI_left, sCSI_left, etaleMap_map_left, MorphismProperty.Over.pullback_map_left,
    MorphismProperty.Over.pullbackComp_hom_app_left, MorphismProperty.Over.pullbackComp_inv_app_left]
  simp only [pullback.map_id, Category.id_comp, Category.comp_id, Category.assoc]
  exact siteAbs j H₂ H₁ V.hom

theorem restrCPI_paste (M : SmallEtaleAbelianSheaf Y₁) :
    (restrCartesianPushforwardIso j (f₁ ≫ f₂) (p₁ ≫ p₂) j₁ (H₁.paste_horiz H₂)).hom.app M =
      (restr j).map ((smallEtalePushforwardComp f₁ f₂).inv.app M) ≫
        (restrCartesianPushforwardIso j f₂ p₂ j₂ H₂).hom.app ((smallEtalePushforward f₁).obj M) ≫
        (smallEtalePushforward p₂).map ((restrCartesianPushforwardIso j₂ f₁ p₁ j₁ H₁).hom.app M) ≫
        (smallEtalePushforwardComp p₁ p₂).hom.app ((restr j₁).obj M) := by
  apply Sheaf.hom_ext
  ext V : 2
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rw [rCPI_app, rCPI_app, push_map_app, rCPI_app, pushComp_hom_app]
  change _ = M.obj.map ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) f₁ f₂).inv.app
      ((etaleMap j).obj V.unop)).op ≫ M.obj.map ((smallEtaleBaseChange f₁).map
        ((shriekCartesianSiteIso j f₂ p₂ j₂ H₂).hom.app V.unop)).op ≫
      M.obj.map ((shriekCartesianSiteIso j₂ f₁ p₁ j₁ H₁).hom.app ((smallEtaleBaseChange p₂).obj V.unop)).op ≫
      M.obj.map ((etaleMap j₁).map
        ((MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale) (Q := ⊤) p₁ p₂).hom.app V.unop)).op
  rw [siteP j H₂ H₁ V.unop]
  simp only [op_comp, Functor.map_comp, Category.assoc]

end WeilConjectures.Etale.RScrii

open WeilConjectures.Etale.RScrii WeilConjectures.CurveTrace.ParallelComponents.Pasting in

/-- The base change isomorphism for $j_!$ composes along pasted squares -/
theorem _root_.solution {U X Y P₂ Y₁ P₁ : Scheme.{0}}
    (j : U ⟶ X) [Etale j] {f₂ : Y ⟶ X} {p₂ : P₂ ⟶ U} {j₂ : P₂ ⟶ Y} [Etale j₂]
    (H₂ : IsPullback p₂ j₂ j f₂) {f₁ : Y₁ ⟶ Y} {p₁ : P₁ ⟶ P₂} {j₁ : P₁ ⟶ Y₁} [Etale j₁]
    (H₁ : IsPullback p₁ j₁ j₂ f₁) (F : SmallEtaleAbelianSheaf U) :
    (shriekCartesianIso j (f₁ ≫ f₂) (p₁ ≫ p₂) j₁ (H₁.paste_horiz H₂)).hom.app F =
      (smallEtalePullbackComp f₁ f₂).hom.app ((shriek j).obj F) ≫
        (smallEtalePullback f₁).map ((shriekCartesianIso j f₂ p₂ j₂ H₂).hom.app F) ≫
        (shriekCartesianIso j₂ f₁ p₁ j₁ H₁).hom.app ((smallEtalePullback p₂).obj F) ≫
        (shriek j₁).map ((smallEtalePullbackComp p₁ p₂).inv.app F) := by
  exact mate_paste (shriekAdj j) (smallEtalePullbackPushforwardAdjunction f₂)
    (smallEtalePullbackPushforwardAdjunction p₂) (shriekAdj j₂) (smallEtalePullbackPushforwardAdjunction f₁)
    (smallEtalePullbackPushforwardAdjunction p₁) (shriekAdj j₁)
    (smallEtalePullbackPushforwardAdjunction (f₁ ≫ f₂)) (smallEtalePullbackPushforwardAdjunction (p₁ ≫ p₂))
    (smallEtalePullbackComp f₁ f₂) (smallEtalePullbackComp p₁ p₂)
    (smallEtalePushforwardComp f₁ f₂) (smallEtalePushforwardComp p₁ p₂)
    (restrCartesianPushforwardIso j f₂ p₂ j₂ H₂) (restrCartesianPushforwardIso j₂ f₁ p₁ j₁ H₁)
    (restrCartesianPushforwardIso j (f₁ ≫ f₂) (p₁ ≫ p₂) j₁ (H₁.paste_horiz H₂))
    (unit_pullbackComp f₁ f₂) (unit_pullbackComp p₁ p₂) (restrCPI_paste j H₂ H₁) F

end
