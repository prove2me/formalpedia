-- Prove2me | solution 1 for WeilConjectures.Etale.exists_stage_constHom_of_limit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:53:28.588044+00:00
-- url     : https://prove2.me/submissions/4e0dd3ac-5459-47ee-817e-5d7112a1a418

import Mathlib
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_25.hex_37.Def_WeilConjectures_Etale_StalkBaseChangeHeavy2
import Theorems.hex_ec.hex_94.Thm_WeilConjectures_Etale_CohPb_pullbackFreeIso_comp_inv
import Theorems.hex_f9.hex_44.Thm_WeilConjectures_Etale_exists_stage_lift_of_finite

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_stage_constHom_of_limit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.Etale.ProLim WeilConjectures.Etale.CohPb WeilConjectures.Etale.ShStalk
open private smallEtalePullbackConstantAdjunction from Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback

namespace WeilConjectures.Etale.RSLs4

set_option backward.isDefEq.respectTransparency.types false

private lemma homEquiv_uniq_inv {C D : Type*} [Category C] [Category D] {L₁ L₂ : C ⥤ D}
    {R : D ⥤ C} (adj₁ : L₁ ⊣ R) (adj₂ : L₂ ⊣ R) {x : C} {y : D} (f : L₁.obj x ⟶ y) :
    adj₂.homEquiv x y ((adj₁.leftAdjointUniq adj₂).inv.app x ≫ f) = adj₁.homEquiv x y f := by
  rw [Adjunction.homEquiv_unit, ← Adjunction.homEquiv_leftAdjointUniq_hom_app adj₁ adj₂ x,
    ← Adjunction.homEquiv_naturality_right, ← Category.assoc, Iso.hom_inv_id_app,
    Category.id_comp]

variable (A : Ab.{1})

private def sec {X : Scheme.{0}} {H : SmallEtaleAbelianSheaf X} (β : const X A ⟶ H) :
    A ⟶ H.obj.obj (op (topEt X)) :=
  (constAdj X).homEquiv A H β ≫ H.obj.map (terminal.from (topEt X)).op

private def isTerminal_topEt (X : Scheme.{0}) : IsTerminal (topEt X) := termIsTerminal X

private lemma sec_injective {X : Scheme.{0}} {H : SmallEtaleAbelianSheaf X}
    {β β' : const X A ⟶ H} (h : sec A β = sec A β') : β = β' := by
  have : IsIso (terminal.from (topEt X)) := by
    have e : terminal.from (topEt X) = (terminalIsoIsTerminal (isTerminal_topEt X)).inv :=
      terminal.hom_ext _ _
    rw [e]
    infer_instance
  apply ((constAdj X).homEquiv A H).injective
  exact (cancel_mono (H.obj.map (terminal.from (topEt X)).op)).mp h

private lemma sec_comp {X : Scheme.{0}} {H H' : SmallEtaleAbelianSheaf X} (β : const X A ⟶ H)
    (k : H ⟶ H') : sec A (β ≫ k) = sec A β ≫ k.hom.app (op (topEt X)) := by
  simp only [sec, Adjunction.homEquiv_naturality_right, Category.assoc]
  congr 1
  exact (k.hom.naturality (terminal.from (topEt X)).op).symm

private def dlt {X X' : Scheme.{0}} (g : X' ⟶ X) :
    topEt X' ⟶ (smallEtaleBaseChange g).obj (topEt X) :=
  MorphismProperty.Over.homMk (pullback.lift g (𝟙 X') ((Category.comp_id g).trans (Category.id_comp g).symm))
    (pullback.lift_snd _ _ _) trivial

private lemma sec_pullback {X X' : Scheme.{0}} (g : X' ⟶ X) {H : SmallEtaleAbelianSheaf X}
    (β : const X A ⟶ H) :
    sec A ((constIso g A).inv ≫ (smallEtalePullback g).map β) =
      sec A β ≫ ((smallEtalePullbackPushforwardAdjunction g).unit.app H).hom.app (op (topEt X)) ≫
        ((smallEtalePullback g).obj H).obj.map (dlt g).op := by
  have h1 := homEquiv_uniq_inv (smallEtalePullbackConstantAdjunction g) (constAdj X')
    ((smallEtalePullback g).map β)
  have h1' : (constAdj X').homEquiv A _ ((constIso g A).inv ≫ (smallEtalePullback g).map β) =
      (smallEtalePullbackConstantAdjunction g).homEquiv A _ ((smallEtalePullback g).map β) := h1
  unfold sec
  rw [h1']
  unfold smallEtalePullbackConstantAdjunction
  rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_unit (smallEtalePullbackPushforwardAdjunction g),
    Adjunction.unit_naturality, Adjunction.homEquiv_naturality_right]
  simp only [Category.assoc]
  congr 1
  have hT : IsTerminal ((smallEtaleBaseChange g).obj (⊤_ (SmallEtaleSite X))) :=
    IsTerminal.isTerminalObj (smallEtaleBaseChange g) _ terminalIsTerminal
  have e : terminal.from (topEt X') ≫ (PreservesTerminal.iso (smallEtaleBaseChange g)).inv =
      dlt g ≫ (smallEtaleBaseChange g).map (terminal.from (topEt X)) := hT.hom_ext _ _
  have key : ∀ y, ((smallEtalePullback g).obj H).obj.map (terminal.from (topEt X')).op
      (((smallEtalePullback g).obj H).obj.map (PreservesTerminal.iso (smallEtaleBaseChange g)).inv.op y) =
      ((smallEtalePullback g).obj H).obj.map (dlt g).op
        (((smallEtalePullback g).obj H).obj.map
          ((smallEtaleBaseChange g).map (terminal.from (topEt X))).op y) := by
    intro y
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← op_comp, e]
  ext x
  have hn := NatTrans.naturality_apply ((smallEtalePullbackPushforwardAdjunction g).unit.app H).hom
    (terminal.from (topEt X)).op x
  exact (key _).trans (congrArg (((smallEtalePullback g).obj H).obj.map (dlt g).op) hn.symm)

private lemma homFree_pullback {X X' : Scheme.{0}} (g : X' ⟶ X) (W : X.Etale)
    {H : SmallEtaleAbelianSheaf X} (f : freeSheaf (smallEtaleSiteTopology X) W ⟶ H) :
    homFreeSheafEquiv (smallEtaleSiteTopology X') ((smallEtaleBaseChange g).obj W)
        ((smallEtalePullback g).obj H) ((pullbackFreeIso g W).inv ≫ (smallEtalePullback g).map f) =
      ((smallEtalePullbackPushforwardAdjunction g).unit.app H).hom.app (op W)
        (homFreeSheafEquiv (smallEtaleSiteTopology X) W H f) := by
  have h : homFreePush (smallEtaleSiteTopology X') (smallEtaleSiteTopology X)
      (smallEtaleBaseChange g) W _ ((pullbackFreeIso g W).inv ≫ (smallEtalePullback g).map f) =
      (smallEtalePullbackPushforwardAdjunction g).homEquiv _ _ ((smallEtalePullback g).map f) := by
    rw [homFreePush_comp]
    change homFreePush _ _ _ W _ ((homFreePush _ _ _ W _).symm
      ((smallEtalePullbackPushforwardAdjunction g).homEquiv _ _ (𝟙 _))) ≫ _ = _
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
      CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    rfl
  rw [Adjunction.homEquiv_unit] at h
  replace h := h.trans ((smallEtalePullbackPushforwardAdjunction g).unit_naturality f)
  have h2 := congrArg (homFreeSheafEquiv (smallEtaleSiteTopology X) W _) h
  simp only [homFreePush, Equiv.coe_fn_mk, Equiv.apply_symm_apply] at h2
  exact h2.trans (homFreeSheafEquiv_comp (smallEtaleSiteTopology X) f
    ((smallEtalePullbackPushforwardAdjunction g).unit.app H))

private lemma extFree_mk₀ {X : Scheme.{0}} (U : X.Etale) {H : SmallEtaleAbelianSheaf X}
    (k : freeSheaf (smallEtaleSiteTopology X) U ⟶ H) :
    extFreeZeroEquiv (smallEtaleSiteTopology X) U H (Ext.mk₀ k) =
      homFreeSheafEquiv (smallEtaleSiteTopology X) U H k := by
  simp only [extFreeZeroEquiv, Equiv.trans_apply]
  congr 1
  exact Ext.homEquiv₀.apply_symm_apply k

section Mu

variable {Y : Scheme.{0}} {I : Type} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

private lemma mu_sec (G : SmallEtaleAbelianSheaf Y) (j : I)
    (f : freeSheaf (smallEtaleSiteTopology Y) (E.obj j) ⟶ G) :
    ((pstarIso p).hom.app G).hom.app (op (topEt c.pt))
        (extFreeZeroEquiv (smallEtaleSiteTopology c.pt) (topEt c.pt) ((pstar p).obj G)
          (WeilConjectures.Etale.ProLim.mu p hp 0 G j (Ext.mk₀ f))) =
      homFreeSheafEquiv (smallEtaleSiteTopology c.pt) (topEt c.pt) ((smallEtalePullback p).obj G)
        ((freeSheafFunctor _).map (gamma p hp j) ≫ (pullbackFreeIso p (E.obj j)).inv ≫
          (smallEtalePullback p).map f) := by
  rw [mu_eq_pbExt, pbExt_apply, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, extFree_mk₀, homFreeSheafEquiv_comp]
  change ((pstarIso p).inv.app G ≫ (pstarIso p).hom.app G).hom.app _ _ = _
  rw [Iso.inv_hom_id_app]
  rfl

end Mu

private lemma topEt_hom_ext {X Z : Scheme.{0}} (q : X ⟶ Z) (W : Z.Etale)
    {u u' : topEt X ⟶ (smallEtaleBaseChange q).obj W}
    (h : u.left ≫ pullback.fst W.hom q = u'.left ≫ pullback.fst W.hom q) : u = u' := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext h
  exact (MorphismProperty.Over.w u).trans (MorphismProperty.Over.w u').symm

private def sig {Y : Scheme.{0}} (W : Y.Etale) : topEt W.left ⟶ (smallEtaleBaseChange W.hom).obj W :=
  MorphismProperty.Over.homMk (pullback.lift (𝟙 W.left) (𝟙 W.left) rfl) (pullback.lift_snd _ _ _)
    trivial

private lemma map_identity {X Y : Scheme.{0}} (W : Y.Etale) (π : X ⟶ W.left)
    (u : topEt X ⟶ (smallEtaleBaseChange (π ≫ W.hom)).obj W)
    (hu : u.left ≫ pullback.fst W.hom (π ≫ W.hom) = π) :
    dlt π ≫ (smallEtaleBaseChange π).map (sig W) ≫ (bcComp π W.hom).inv.app W = u := by
  apply topEt_hom_ext (π ≫ W.hom) W
  rw [hu]
  change (dlt π).left ≫ (((smallEtaleBaseChange π).map (sig W)).left ≫
    ((bcComp π W.hom).inv.app W).left) ≫ pullback.fst W.hom (π ≫ W.hom) = π
  have e1 : ((bcComp π W.hom).inv.app W).left ≫ pullback.fst W.hom (π ≫ W.hom) =
      pullback.fst ((smallEtaleBaseChange W.hom).obj W).hom π ≫ pullback.fst W.hom W.hom :=
    bcComp_inv_left_fst π W.hom W
  have e2 : ((smallEtaleBaseChange π).map (sig W)).left ≫
      pullback.fst ((smallEtaleBaseChange W.hom).obj W).hom π =
      pullback.fst (topEt W.left).hom π ≫ (sig W).left := bc_map_fst' π (sig W)
  have e3 : (dlt π).left ≫ pullback.fst (topEt W.left).hom π = π := pullback.lift_fst _ _ _
  have e4 : (sig W).left ≫ pullback.fst W.hom W.hom = 𝟙 _ := pullback.lift_fst _ _ _
  calc (dlt π).left ≫ (((smallEtaleBaseChange π).map (sig W)).left ≫
        ((bcComp π W.hom).inv.app W).left) ≫ pullback.fst W.hom (π ≫ W.hom)
      = (dlt π).left ≫ (((smallEtaleBaseChange π).map (sig W)).left ≫
          pullback.fst ((smallEtaleBaseChange W.hom).obj W).hom π) ≫ pullback.fst W.hom W.hom :=
        congrArg ((dlt π).left ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) e1).trans (Category.assoc _ _ _).symm))
    _ = ((dlt π).left ≫ pullback.fst (topEt W.left).hom π) ≫
          ((sig W).left ≫ pullback.fst W.hom W.hom) := by
        rw [e2]
        exact (congrArg ((dlt π).left ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm
    _ = π := by
        rw [e3, e4]
        exact Category.comp_id π

private lemma rs_identity {X Y : Scheme.{0}} (W : Y.Etale) (π : X ⟶ W.left)
    {G : SmallEtaleAbelianSheaf Y} (f : freeSheaf (smallEtaleSiteTopology Y) W ⟶ G) :
    (freeSheafFunctor _).map (dlt π) ≫ (pullbackFreeIso π (topEt W.left)).inv ≫
        (smallEtalePullback π).map ((freeSheafFunctor _).map (sig W) ≫
          (pullbackFreeIso W.hom W).inv ≫ (smallEtalePullback W.hom).map f) ≫
        (smallEtalePullbackComp π W.hom).inv.app G =
      (freeSheafFunctor _).map (dlt π ≫ (smallEtaleBaseChange π).map (sig W) ≫
          (bcComp π W.hom).inv.app W) ≫
        (pullbackFreeIso (π ≫ W.hom) W).inv ≫ (smallEtalePullback (π ≫ W.hom)).map f := by
  have h3 : (pullbackFreeIso (π ≫ W.hom) W).inv =
      ((freeSheafFunctor _).map ((bcComp π W.hom).hom.app W) ≫
        (pullbackFreeIso π ((smallEtaleBaseChange W.hom).obj W)).inv ≫
          (smallEtalePullback π).map (pullbackFreeIso W.hom W).inv) ≫
        (smallEtalePullbackComp π W.hom).inv.app (freeSheaf (smallEtaleSiteTopology Y) W) :=
    (Iso.eq_comp_inv ((smallEtalePullbackComp π W.hom).app
      (freeSheaf (smallEtaleSiteTopology Y) W))).mpr (pullbackFreeIso_comp_inv π W.hom W)
  have h3' : (pullbackFreeIso π ((smallEtaleBaseChange W.hom).obj W)).inv ≫
      (smallEtalePullback π).map (pullbackFreeIso W.hom W).inv ≫
        (smallEtalePullbackComp π W.hom).inv.app (freeSheaf (smallEtaleSiteTopology Y) W) =
      (freeSheafFunctor _).map ((bcComp π W.hom).inv.app W) ≫
        (pullbackFreeIso (π ≫ W.hom) W).inv := by
    rw [h3]
    conv_rhs => rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  have hi := leftAdjFreeIso_inv_naturality (smallEtaleSiteTopology X)
    (smallEtaleSiteTopology W.left) (smallEtaleBaseChange π)
    (smallEtalePullbackPushforwardAdjunction π) (sig W)
  have hii := (smallEtalePullbackComp π W.hom).inv.naturality f
  rw [(freeSheafFunctor _).map_comp, (freeSheafFunctor _).map_comp,
    (smallEtalePullback π).map_comp, (smallEtalePullback π).map_comp]
  simp only [Category.assoc, Functor.comp_map] at hi hii h3' ⊢
  rw [hii]
  erw [reassoc_of% hi, reassoc_of% h3']

private lemma mm {X : Scheme.{0}} (H : SmallEtaleAbelianSheaf X) {U V W : X.Etale} (f : U ⟶ V)
    (g : V ⟶ W) (x : ToType (H.obj.obj (op W))) :
    H.obj.map f.op (H.obj.map g.op x) = H.obj.map (f ≫ g).op x := by
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]

private lemma sec_stage {Y : Scheme.{0}} (W : Y.Etale) {G : SmallEtaleAbelianSheaf Y}
    (f : ToType A → (freeSheaf (smallEtaleSiteTopology Y) W ⟶ G))
    (t : ToType A →+ ToType (G.obj.obj (op W)))
    (ht : ∀ a, t a = homFreeSheafEquiv (smallEtaleSiteTopology Y) W G (f a))
    (β' : const W.left A ⟶ (smallEtalePullback W.hom).obj G)
    (hb : (constAdj W.left).homEquiv A _ β' = AddCommGrpCat.ofHom t ≫
      ((smallEtalePullbackPushforwardAdjunction W.hom).unit.app G).hom.app (op W) ≫
        ((smallEtalePullback W.hom).obj G).obj.map
          ((isTerminal_topEt W.left).from (⊤_ (SmallEtaleSite W.left)) ≫ sig W).op)
    (a : ToType A) :
    (sec A β') a = homFreeSheafEquiv (smallEtaleSiteTopology W.left) (topEt W.left)
      ((smallEtalePullback W.hom).obj G)
      ((freeSheafFunctor _).map (sig W) ≫ (pullbackFreeIso W.hom W).inv ≫
        (smallEtalePullback W.hom).map (f a)) := by
  have e : terminal.from (topEt W.left) ≫
      (isTerminal_topEt W.left).from (⊤_ (SmallEtaleSite W.left)) ≫ sig W = sig W :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sig W)
      ((isTerminal_topEt W.left).hom_ext _ (𝟙 _))).trans (Category.id_comp _))
  have h1 := congrArg (fun z ↦ (z ≫ ((smallEtalePullback W.hom).obj G).obj.map
    (terminal.from (topEt W.left)).op).hom a) hb
  refine h1.trans ((mm _ _ _ _).trans ?_)
  rw [e]
  exact (congrArg (fun y ↦ ((smallEtalePullback W.hom).obj G).obj.map (sig W).op
      (((smallEtalePullbackPushforwardAdjunction W.hom).unit.app G).hom.app (op W) y)) (ht a)).trans
    ((congrArg (((smallEtalePullback W.hom).obj G).obj.map (sig W).op)
      (homFree_pullback W.hom W (f a)).symm).trans
      (homFreeSheafEquiv_naturality (smallEtaleSiteTopology W.left) (sig W) _).symm)

private lemma crux_lemma {X Y : Scheme.{0}} (W : Y.Etale) (π : X ⟶ W.left)
    {G : SmallEtaleAbelianSheaf Y} (f : ToType A → (freeSheaf (smallEtaleSiteTopology Y) W ⟶ G))
    (βj : const W.left A ⟶ (smallEtalePullback W.hom).obj G)
    (β : const X A ⟶ (smallEtalePullback (π ≫ W.hom)).obj G)
    (u : topEt X ⟶ (smallEtaleBaseChange (π ≫ W.hom)).obj W)
    (hu : u.left ≫ pullback.fst W.hom (π ≫ W.hom) = π)
    (hβj : ∀ a, (sec A βj) a = homFreeSheafEquiv (smallEtaleSiteTopology W.left) (topEt W.left)
      ((smallEtalePullback W.hom).obj G)
      ((freeSheafFunctor _).map (sig W) ≫ (pullbackFreeIso W.hom W).inv ≫
        (smallEtalePullback W.hom).map (f a)))
    (hβ : ∀ a, (sec A β) a = homFreeSheafEquiv (smallEtaleSiteTopology X) (topEt X)
      ((smallEtalePullback (π ≫ W.hom)).obj G)
      ((freeSheafFunctor _).map u ≫ (pullbackFreeIso (π ≫ W.hom) W).inv ≫
        (smallEtalePullback (π ≫ W.hom)).map (f a))) :
    β = ((constIso π A).inv ≫ (smallEtalePullback π).map βj) ≫
      (smallEtalePullbackComp π W.hom).inv.app G := by
  apply sec_injective A
  ext a
  have h1 := congrArg (fun z ↦ z.hom a) (sec_comp A ((constIso π A).inv ≫ (smallEtalePullback π).map βj)
    ((smallEtalePullbackComp π W.hom).inv.app G))
  have h2 := congrArg (fun z ↦ z.hom a) (sec_pullback A π βj)
  rw [h1, ConcreteCategory.comp_apply, h2]
  simp only [ConcreteCategory.comp_apply]
  rw [hβj a, ← homFree_pullback]
  have M : ((freeSheafFunctor _).map (dlt π) ≫ (pullbackFreeIso π (topEt W.left)).inv ≫
      (smallEtalePullback π).map ((freeSheafFunctor _).map (sig W) ≫
        (pullbackFreeIso W.hom W).inv ≫ (smallEtalePullback W.hom).map (f a))) ≫
      (smallEtalePullbackComp π W.hom).inv.app G =
      (freeSheafFunctor _).map u ≫ (pullbackFreeIso (π ≫ W.hom) W).inv ≫
        (smallEtalePullback (π ≫ W.hom)).map (f a) :=
    ((Category.assoc _ _ _).trans (congrArg ((freeSheafFunctor _).map (dlt π) ≫ ·)
      (Category.assoc _ _ _))).trans ((rs_identity W π (f a)).trans
        (congrArg (fun v ↦ (freeSheafFunctor _).map v ≫ (pullbackFreeIso (π ≫ W.hom) W).inv ≫
          (smallEtalePullback (π ≫ W.hom)).map (f a)) (map_identity W π u hu)))
  refine (hβ a).trans ?_
  exact (congrArg (homFreeSheafEquiv _ _ _) M.symm).trans
    ((homFreeSheafEquiv_comp (smallEtaleSiteTopology X) _ _).trans
      (congrArg (((smallEtalePullbackComp π W.hom).inv.app G).hom.app (op (topEt X)))
        (homFreeSheafEquiv_naturality (smallEtaleSiteTopology X) (dlt π) _)))

end WeilConjectures.Etale.RSLs4

namespace WeilConjectures.Etale

open RSLs4

/-- A map from a finite constant sheaf on a limit descends to a stage -/
theorem _root_.solution {Y : Scheme.{0}} {I : Type} [SmallCategory I]
    [IsCofiltered I] {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
    (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
    [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
    (A : Ab.{1}) [Module.Finite ℤ A] (G : SmallEtaleAbelianSheaf Y)
    (β : const c.pt A ⟶ (smallEtalePullback p).obj G) :
    ∃ (j : I) (βj : const (E.obj j).left A ⟶ (smallEtalePullback (E.obj j).hom).obj G),
      β ≫ eqToHom (congrArg (fun f ↦ (smallEtalePullback f).obj G) (hp j).symm) =
        ((constIso (c.π.app j) A).inv ≫ (smallEtalePullback (c.π.app j)).map βj) ≫
        (smallEtalePullbackComp (c.π.app j) (E.obj j).hom).inv.app G := by
  classical

  obtain ⟨j, ψ, hψ⟩ := exists_stage_lift_of_finite hc p hp 0 G (ToType A)
    ((extFreeZeroAddEquiv (smallEtaleSiteTopology c.pt) (topEt c.pt) ((pstar p).obj G)).symm.toAddMonoidHom.comp
      ((((pstarIso p).inv.app G).hom.app (op (topEt c.pt))).hom.comp (WeilConjectures.Etale.RSLs4.sec A β).hom))
  have hsec : ∀ a : ToType A, (WeilConjectures.Etale.RSLs4.sec A β) a =
      homFreeSheafEquiv (smallEtaleSiteTopology c.pt) (topEt c.pt) ((smallEtalePullback p).obj G)
        ((freeSheafFunctor _).map (gamma p hp j) ≫ (pullbackFreeIso p (E.obj j)).inv ≫
          (smallEtalePullback p).map (Ext.homEquiv₀ (ψ a))) := by
    intro a
    have h1 : WeilConjectures.Etale.ProLim.mu p hp 0 G j (ψ a) = (extFreeZeroAddEquiv (smallEtaleSiteTopology c.pt) (topEt c.pt)
        ((pstar p).obj G)).symm ((((pstarIso p).inv.app G).hom.app (op (topEt c.pt))) ((WeilConjectures.Etale.RSLs4.sec A β) a)) :=
      congrArg (fun φ ↦ φ a) hψ
    have hk : Ext.mk₀ (Ext.homEquiv₀ (ψ a)) = ψ a := Ext.homEquiv₀.symm_apply_apply (ψ a)
    have h2 := mu_sec p hp G j (Ext.homEquiv₀ (ψ a))
    rw [hk, h1] at h2
    refine Eq.trans ?_ h2
    change _ = ((pstarIso p).hom.app G).hom.app _ ((extFreeZeroAddEquiv _ _ _)
      ((extFreeZeroAddEquiv _ _ _).symm _))
    rw [AddEquiv.apply_symm_apply]
    change _ = ((pstarIso p).inv.app G ≫ (pstarIso p).hom.app G).hom.app _ _
    rw [Iso.inv_hom_id_app]
    rfl
  have hpj := hp j
  subst hpj

  obtain ⟨βj, hβj⟩ : ∃ βj : const (E.obj j).left A ⟶ (smallEtalePullback (E.obj j).hom).obj G,
      (constAdj (E.obj j).left).homEquiv A _ βj =
        AddCommGrpCat.ofHom ((extFreeZeroAddEquiv (smallEtaleSiteTopology Y) (E.obj j) G).toAddMonoidHom.comp ψ) ≫
          ((smallEtalePullbackPushforwardAdjunction (E.obj j).hom).unit.app G).hom.app (op (E.obj j)) ≫
            ((smallEtalePullback (E.obj j).hom).obj G).obj.map
              ((isTerminal_topEt (E.obj j).left).from (⊤_ (SmallEtaleSite (E.obj j).left)) ≫
                sig (E.obj j)).op :=
    ⟨_, Equiv.apply_symm_apply _ _⟩
  have hβj' := sec_stage A (E.obj j) (fun a ↦ Ext.homEquiv₀ (ψ a)) _ (fun _ ↦ rfl) βj hβj

  have crux := crux_lemma A (E.obj j) (c.π.app j) (fun a ↦ Ext.homEquiv₀ (ψ a)) βj β
    (gamma _ hp j) (gamma_left_fst _ hp j) hβj' hsec
  refine ⟨j, βj, ?_⟩
  change β ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact crux

end WeilConjectures.Etale
end

end
