-- Prove2me | solution 1 for WeilConjectures.Etale.relStepConclusion_of_strictHenselization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:58:30.76421+00:00
-- url     : https://prove2.me/submissions/1b033da8-b2fd-4c8d-b350-0348d09aa321

import Mathlib
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_6f.hex_c3.Thm_WeilConjectures_PoincareDuality_shriekGen_torsion
import Definitions.hex_4f.hex_e7.Def_WeilConjectures_Etale_RSL_IsLimitOverEtaleDiagram
import Theorems.hex_ae.hex_1e.Thm_WeilConjectures_Etale_exists_pullback_hom_eq_zero_of_inverseLimit_eq_zero
import Theorems.hex_e5.hex_ad.Thm_WeilConjectures_Etale_exists_stage_constHom_of_limit
import Theorems.hex_fc.hex_a0.Thm_WeilConjectures_Etale_exists_stage_monoFactor_of_limit
import Theorems.hex_33.hex_3f.Thm_WeilConjectures_Etale_exists_stage_rsl
import Theorems.hex_d9.hex_4b.Thm_WeilConjectures_Etale_restrict_stage_rsl
import Theorems.hex_8e.hex_e7.Thm_WeilConjectures_Etale_rsl_stage_facts
import Theorems.hex_52.hex_1a.Thm_WeilConjectures_Etale_RSL_bcHigher_map_eq_zero_of_two_lt
import Theorems.hex_59.hex_a9.Thm_WeilConjectures_Etale_RSL_isConstructibleTorsion_bcHigher_shriekGen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStepConclusion_of_strictHenselization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.RSL

set_option backward.isDefEq.respectTransparency.types false

open Opposite WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc

section Stage

variable {B : Type} [CommRing B] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of B))

private abbrev Dg : I₀ s ⥤ Scheme.{0} := (Rf s).rightOp ⋙ Scheme.Spec

private abbrev cone : Cone (Dg s) := Scheme.Spec.mapCone (coneRightOpOfCocone (coc s))

private def isLimitCone : IsLimit (cone s) :=
  isLimitOfPreserves Scheme.Spec (isLimitConeRightOpOfCocone _ (isColimitCoc s))

private instance isAffine_Dg (i : I₀ s) : IsAffine ((Dg s).obj i) :=
  inferInstanceAs (IsAffine (Spec ((Rf s).obj (op i))))

private instance isAffineHom_Dg {i j : I₀ s} (h : i ⟶ j) : IsAffineHom ((Dg s).map h) :=
  isAffineHom_of_isAffine _

private instance compactSpace_Dg (i : I₀ s) : CompactSpace ((Dg s).obj i) :=
  inferInstanceAs (CompactSpace (Spec ((Rf s).obj (op i))))

private instance quasiSeparatedSpace_Dg (i : I₀ s) : QuasiSeparatedSpace ((Dg s).obj i) :=
  inferInstanceAs (QuasiSeparatedSpace (Spec ((Rf s).obj (op i))))

private theorem stage_eq_zero (i : I₀ s) [TopologicalSpace.NoetherianSpace ((Dg s).obj i)]
    {F G : SmallEtaleAbelianSheaf ((Dg s).obj i)} (a : F ⟶ G) (hF : IsConstructibleTorsion F)
    (hG : IsConstructibleTorsion G) (h0 : (smallEtalePullback (Spec.map (psi s i))).map a = 0) :
    ∃ (k : I₀ s) (g : k ⟶ i), (smallEtalePullback ((Dg s).map g)).map a = 0 :=
  WeilConjectures.Etale.exists_pullback_hom_eq_zero_of_inverseLimit_eq_zero (Dg s) (cone s)
    (isLimitCone s) i a hF hG h0

end Stage

private theorem pb_comp_eq_zero {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {F G : SmallEtaleAbelianSheaf Z} (a : F ⟶ G) (ha : (smallEtalePullback g).map a = 0) :
    (smallEtalePullback (f ≫ g)).map a = 0 := by
  have pullbackAdditiveRSL {X Y : Scheme.{0}} (f : X ⟶ Y) :
      (smallEtalePullback f).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (by
      simp only [rightExactFunctor_iff]
      infer_instance)
  have h := (smallEtalePullbackComp f g).hom.naturality a
  rw [Functor.comp_map, ha, CategoryTheory.Functor.map_zero, comp_zero] at h
  rw [← cancel_mono ((smallEtalePullbackComp f g).hom.app G), h, zero_comp]

private def FactorsThrough {C : Type*} [Category C] {X Y : C} (L : C) (f : X ⟶ Y) : Prop :=
  ∃ (α : X ⟶ L) (β : L ⟶ Y), α ≫ β = f

private def MonoFactor {C : Type*} [Category C] {X Y : C} (L : C) (m : X ⟶ Y) : Prop :=
  ∃ (α : X ⟶ L) (β : L ⟶ Y), Mono β ∧ α ≫ β = m

private theorem factor_of_iterated_pullback {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {F L G : SmallEtaleAbelianSheaf Z} (m : F ⟶ G)
    (h : FactorsThrough ((smallEtalePullback f).obj ((smallEtalePullback g).obj L))
      ((smallEtalePullback f).map ((smallEtalePullback g).map m))) :
    FactorsThrough ((smallEtalePullback (f ≫ g)).obj L) ((smallEtalePullback (f ≫ g)).map m) := by
  let S := smallEtalePullbackComp f g
  obtain ⟨a, b, hab⟩ := h
  refine ⟨S.hom.app F ≫ a ≫ S.inv.app L, S.hom.app L ≫ b ≫ S.inv.app G, ?_⟩
  have hn := S.hom.naturality m
  change (smallEtalePullback (f ≫ g)).map m ≫ S.hom.app G =
    S.hom.app F ≫ (smallEtalePullback f).map ((smallEtalePullback g).map m) at hn
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, reassoc_of% hab]
  rw [← Category.assoc (S.hom.app F), ← hn, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

private theorem factor_pullback {X Y : Scheme.{0}} (f : X ⟶ Y)
    {F L G : SmallEtaleAbelianSheaf Y} (m : F ⟶ G) (h : FactorsThrough L m) :
    FactorsThrough ((smallEtalePullback f).obj L) ((smallEtalePullback f).map m) := by
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨_, _, (CategoryTheory.Functor.map_comp _ _ _).symm⟩

private theorem lift_factor_at_limit {X Y Z : Scheme.{0}} (p : X ⟶ Z) (q : X ⟶ Y) (g : Y ⟶ Z)
    (hp : q ≫ g = p) (A : Ab.{1}) {F L G : SmallEtaleAbelianSheaf Z} (m : F ⟶ G)
    (e : (smallEtalePullback p).obj L ≅ const X A)
    (ej : (smallEtalePullback g).obj L ≅ const Y A)
    (α : (smallEtalePullback p).obj F ⟶ (smallEtalePullback p).obj L)
    (β : (smallEtalePullback p).obj L ⟶ (smallEtalePullback p).obj G)
    (hβ : Mono β) (hαβ : α ≫ β = (smallEtalePullback p).map m)
    (βj : const Y A ⟶ (smallEtalePullback g).obj G)
    (hβj : (e.inv ≫ β) ≫ eqToHom (congrArg (fun f ↦ (smallEtalePullback f).obj G) hp.symm) =
      ((constIso q A).inv ≫ (smallEtalePullback q).map βj) ≫
        (smallEtalePullbackComp q g).inv.app G) :
    Mono ((smallEtalePullback q).map (ej.hom ≫ βj)) ∧
      ∃ a, a ≫ (smallEtalePullback q).map (ej.hom ≫ βj) =
        (smallEtalePullback q).map ((smallEtalePullback g).map m) := by
  subst p
  let S := smallEtalePullbackComp q g
  let E := (smallEtalePullback q).mapIso ej ≪≫ constIso q A ≪≫ e.symm
  have hb : (smallEtalePullback q).map βj = (constIso q A).hom ≫ e.inv ≫ β ≫ S.hom.app G := by
    change (e.inv ≫ β) ≫ 𝟙 _ = _ at hβj
    rw [Category.comp_id] at hβj
    have hh := congrArg (fun b ↦ (constIso q A).hom ≫ b ≫ S.hom.app G) hβj
    simp only [S, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_app] at hh
    exact (Category.comp_id ((smallEtalePullback q).map βj)).symm.trans hh.symm
  have hB : (smallEtalePullback q).map (ej.hom ≫ βj) = E.hom ≫ β ≫ S.hom.app G := by
    rw [CategoryTheory.Functor.map_comp, hb]
    simp only [E, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  refine ⟨by rw [hB]; infer_instance, S.inv.app F ≫ α ≫ E.inv, ?_⟩
  have hn := S.hom.naturality m
  simp only [Functor.comp_map] at hn
  simp only [hB, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hαβ, hn, Iso.inv_hom_id_app_assoc]

private theorem factor_of_limit {I : Type} [SmallCategory I] [IsCofiltered I]
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (h : i ⟶ j), IsAffineHom (D.map h)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    [∀ i, TopologicalSpace.NoetherianSpace (D.obj i)]
    (i : I) (hEtale : ∀ {j : I} (h : j ⟶ i), AlgebraicGeometry.Etale (D.map h))
    {F L G : SmallEtaleAbelianSheaf (D.obj i)} (m : F ⟶ G)
    (A : Ab.{1}) [Module.Finite ℤ A] (e : L ≅ const (D.obj i) A)
    (hF : IsConstructibleTorsion F) (hL : IsConstructibleTorsion L)
    (hG : IsConstructibleTorsion G)
    (h : MonoFactor ((smallEtalePullback (c.π.app i)).obj L) ((smallEtalePullback (c.π.app i)).map m)) :
    ∃ (k : I) (g : k ⟶ i), ∀ (k' : I) (a : k' ⟶ k),
      FactorsThrough ((smallEtalePullback (D.map (a ≫ g))).obj L)
        ((smallEtalePullback (D.map (a ≫ g))).map m) := by
  let E := overEtaleDiagram D i hEtale
  let c' : Cone (WeilConjectures.Etale.ProLim.Ed E) := c.whisker (Over.forget i)
  let p := c.π.app i
  let e₀ := (smallEtalePullback p).mapIso e ≪≫ constIso p A
  obtain ⟨α, β, hβ, hαβ⟩ := h
  have : ∀ {j k : Over i} (a : j ⟶ k), IsAffineHom (E.map a).left :=
    fun a ↦ inferInstanceAs (IsAffineHom (D.map a.left))
  have : ∀ j : Over i, CompactSpace (E.obj j).left := fun j ↦ inferInstanceAs (CompactSpace (D.obj j.left))
  have : ∀ j : Over i, QuasiSeparatedSpace (E.obj j).left :=
    fun j ↦ inferInstanceAs (QuasiSeparatedSpace (D.obj j.left))
  obtain ⟨j, βj, hβj⟩ := exists_stage_constHom_of_limit (E := E) (c := c')
    (isLimitOverEtaleDiagram D c hc i hEtale) p (fun j ↦ c.w j.hom) A G (e₀.inv ≫ β)
  let v := D.map j.hom
  let ej := (smallEtalePullback v).mapIso e ≪≫ constIso v A
  let b := ej.hom ≫ βj
  have hlim := lift_factor_at_limit p (c.π.app j.left) v (c.w j.hom) A m e₀ ej α β hβ hαβ βj hβj
  obtain ⟨k, a, a', hmono, hf⟩ := exists_stage_monoFactor_of_limit D c hc j.left
    ((smallEtalePullback v).map m) b (isConstructibleTorsion_pullback v hF)
    (isConstructibleTorsion_pullback v hL) (isConstructibleTorsion_pullback v hG) hlim.1 hlim.2
  have hk := factor_of_iterated_pullback (D.map a) v m ⟨a', _, hf⟩
  have hg : FactorsThrough ((smallEtalePullback (D.map (a ≫ j.hom))).obj L)
      ((smallEtalePullback (D.map (a ≫ j.hom))).map m) := by
    rw [CategoryTheory.Functor.map_comp]
    exact hk
  refine ⟨k, a ≫ j.hom, fun k' t ↦ ?_⟩
  rw [CategoryTheory.Functor.map_comp]
  exact factor_of_iterated_pullback (D.map t) (D.map (a ≫ j.hom)) m (factor_pullback _ _ hg)

section Data

variable {B : Type} [CommRing B] (D : WeilConjectures.P1Proper.ElemFib.ElemFibData B)
  {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀]
  (w₀ : W₀) {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B))

private structure StageData (i : I₀ s) where
  U : Scheme.{0}
  j : U ⟶ bcW₀ D e j₀ (phi s i)
  et : Etale j
  u : U
  aff : IsAffine U
  pt : pullback.fst j₀ _ (j u) = w₀
  ypt : ∃ y : Spec (.of (OSh s)),
    Spec.map (CommRingCat.ofHom ((coc s).ι.app (Opposite.op i)).hom) y = bcPi D e j₀ (phi s i) (j u)

attribute [local instance] StageData.et

variable (ℓ : ℕ) [Fact ℓ.Prime] (ν : ℕ)

set_option hygiene false in

local notation "SMAP " d:max q:max =>
  (bcHigher D e (phi s _) q).map (shriekGenMap ℓ (bcJ₀ D e j₀ (phi s _)) (StageData.j d) ν)

set_option hygiene false in

local notation "LAM " i:max => shriekGen ℓ (𝟙 (Spec (.of ((Rf s).obj (op i))))) ν

private theorem pack_null {i : I₀ s} {U : Scheme.{0}} (j : U ⟶ bcW₀ D e j₀ (phi s i)) (hj : Etale j)
    (u : U) (hU : IsAffine U) (hpt : pullback.fst j₀ _ (j u) = w₀)
    (hy : ∃ y : Spec (.of (OSh s)),
      Spec.map (CommRingCat.ofHom ((coc s).ι.app (Opposite.op i)).hom) y = bcPi D e j₀ (phi s i) (j u))
    (h01 : ∀ q, q ≠ 2 → (smallEtalePullback (Spec.map (psi s i))).map
      ((bcHigher D e (phi s i) q).map (shriekGenMap ℓ (bcJ₀ D e j₀ (phi s i)) j ν)) = 0) :
    ∀ q, q ≠ 2 → (smallEtalePullback (Spec.map (psi s i))).map
      (SMAP (⟨U, j, hj, u, hU, hpt, hy⟩ : StageData D e j₀ w₀ s i) q) = 0 := h01

private theorem pack_fact {i : I₀ s} {U : Scheme.{0}} (j : U ⟶ bcW₀ D e j₀ (phi s i)) (hj : Etale j)
    (u : U) (hU : IsAffine U) (hpt : pullback.fst j₀ _ (j u) = w₀)
    (hy : ∃ y : Spec (.of (OSh s)),
      Spec.map (CommRingCat.ofHom ((coc s).ι.app (Opposite.op i)).hom) y = bcPi D e j₀ (phi s i) (j u))
    (hfac : MonoFactor ((smallEtalePullback (Spec.map (psi s i))).obj (LAM i))
      ((smallEtalePullback (Spec.map (psi s i))).map
        ((bcHigher D e (phi s i) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (phi s i)) j ν)))) :
    MonoFactor ((smallEtalePullback (Spec.map (psi s i))).obj (LAM i))
      ((smallEtalePullback (Spec.map (psi s i))).map
        (SMAP (⟨U, j, hj, u, hU, hpt, hy⟩ : StageData D e j₀ w₀ s i) 2)) := hfac

private theorem descent [IsAffine W] [IsAffine W₀] (hSL : WeilConjectures.Etale.RelStepConclusionAt ℓ D e j₀
      (algebraMap B (OSh s)) ν w₀) :
    ∃ (i : I₀ s) (d : StageData D e j₀ w₀ s i),
      (∀ q, q ≠ 2 → (smallEtalePullback (Spec.map (psi s i))).map (SMAP d q) = 0) ∧
      MonoFactor ((smallEtalePullback (Spec.map (psi s i))).obj (LAM i))
        ((smallEtalePullback (Spec.map (psi s i))).map (SMAP d 2)) := by
  obtain ⟨i, U, j, hj, u, hU, hpt, hy, h01, hfac⟩ :=
    WeilConjectures.Etale.exists_stage_rsl ℓ D e j₀ w₀ s ν hSL
  exact ⟨i, _, pack_null D e j₀ w₀ s ℓ ν j hj u hU hpt hy h01,
    pack_fact D e j₀ w₀ s ℓ ν j hj u hU hpt hy hfac⟩

private theorem pack_rnull {i k : I₀ s} (g : k ⟶ i) (d : StageData D e j₀ w₀ s i) {U' : Scheme.{0}}
    (j₂ : U' ⟶ bcW₀ D e j₀ (phi s k)) (hj₂ : Etale j₂) (u' : U') (hU' : IsAffine U')
    (hpt' : pullback.fst j₀ _ (j₂ u') = w₀)
    (hy' : ∃ y : Spec (.of (OSh s)),
      Spec.map (CommRingCat.ofHom ((coc s).ι.app (Opposite.op k)).hom) y = bcPi D e j₀ (phi s k) (j₂ u'))
    (hnull : ∀ q, (smallEtalePullback ((Dg s).map g)).map
        ((bcHigher D e (phi s i) q).map (shriekGenMap ℓ (bcJ₀ D e j₀ (phi s i)) d.j ν)) = 0 →
      (bcHigher D e (phi s k) q).map (shriekGenMap ℓ (bcJ₀ D e j₀ (phi s k)) j₂ ν) = 0) :
    ∀ q, (smallEtalePullback ((Dg s).map g)).map (SMAP d q) = 0 →
      SMAP (⟨U', j₂, hj₂, u', hU', hpt', hy'⟩ : StageData D e j₀ w₀ s k) q = 0 :=
  hnull

private theorem pack_rfact {i k : I₀ s} (g : k ⟶ i) (d : StageData D e j₀ w₀ s i) {U' : Scheme.{0}}
    (j₂ : U' ⟶ bcW₀ D e j₀ (phi s k)) (hj₂ : Etale j₂) (u' : U') (hU' : IsAffine U')
    (hpt' : pullback.fst j₀ _ (j₂ u') = w₀)
    (hy' : ∃ y : Spec (.of (OSh s)),
      Spec.map (CommRingCat.ofHom ((coc s).ι.app (Opposite.op k)).hom) y = bcPi D e j₀ (phi s k) (j₂ u'))
    (hfact : FactorsThrough ((smallEtalePullback ((Dg s).map g)).obj (LAM i))
        ((smallEtalePullback ((Dg s).map g)).map
          ((bcHigher D e (phi s i) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (phi s i)) d.j ν))) →
      FactorsThrough (LAM k)
        ((bcHigher D e (phi s k) 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ (phi s k)) j₂ ν))) :
    FactorsThrough ((smallEtalePullback ((Dg s).map g)).obj (LAM i))
        ((smallEtalePullback ((Dg s).map g)).map (SMAP d 2)) →
      FactorsThrough (LAM k)
        (SMAP (⟨U', j₂, hj₂, u', hU', hpt', hy'⟩ : StageData D e j₀ w₀ s k) 2) :=
  hfact

private theorem restrict {i k : I₀ s} (g : k ⟶ i) (d : StageData D e j₀ w₀ s i) :
    ∃ d' : StageData D e j₀ w₀ s k,
      (∀ q, (smallEtalePullback ((Dg s).map g)).map (SMAP d q) = 0 →
        SMAP d' q = 0) ∧
      (FactorsThrough ((smallEtalePullback ((Dg s).map g)).obj (LAM i))
          ((smallEtalePullback ((Dg s).map g)).map (SMAP d 2)) →
        FactorsThrough (LAM k) (SMAP d' 2)) := by
  obtain ⟨y, hy⟩ := d.ypt
  have := d.aff
  obtain ⟨U', j₂, hj₂, u', hU', hpt', hy', hnull, hfact⟩ :=
    WeilConjectures.Etale.restrict_stage_rsl ℓ D e j₀ w₀ s g d.j d.u d.pt y hy ν
  exact ⟨_, pack_rnull D e j₀ w₀ s ℓ ν g d j₂ hj₂ u' hU' hpt' hy' hnull,
    pack_rfact D e j₀ w₀ s ℓ ν g d j₂ hj₂ u' hU' hpt' hy' hfact⟩

private theorem phi_etale (i : I₀ s) : (phi s i).Etale := by
  have hV : Etale ((J₀ s).obj i).1.hom := ((J₀ s).obj i).1.prop
  have hA : IsAffine ((𝟭 Scheme).obj ((J₀ s).obj i).1.left) := ((WeilConjectures.Etale.ShStalk.incl s).obj i).2
  have hB : IsAffine ((Functor.fromPUnit (Spec (CommRingCat.of B))).obj ((J₀ s).obj i).1.right) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  have h := HasRingHomProperty.appTop (P := @Etale) ((J₀ s).obj i).1.hom hV
  rw [phi, CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv)) h

private theorem noetherian_stage (K : Type) [Field K] [Algebra K B] [Algebra.FiniteType K B]
    (i : I₀ s) : TopologicalSpace.NoetherianSpace ((Dg s).obj i) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing K B
  let _ : Algebra B ((Rf s).obj (op i)) := (phi s i).toAlgebra
  have : Algebra.Etale B ((Rf s).obj (op i)) := phi_etale s i
  have : IsNoetherianRing ((Rf s).obj (op i)) :=
    Algebra.FiniteType.isNoetherianRing B ((Rf s).obj (op i))
  have h : TopologicalSpace.NoetherianSpace (Spec ((Rf s).obj (op i))) := inferInstance
  exact h

private theorem cons_stage (K : Type) [Field K] [IsAlgClosed K] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : (ℓ : K) ≠ 0) [IsAffine W] [IsAffine W₀] {i : I₀ s}
    (d : StageData D e j₀ w₀ s i) (q : ℕ) :
    IsConstructibleTorsion
        ((bcHigher D e (phi s i) q).obj (shriekGen ℓ (d.j ≫ bcJ₀ D e j₀ (phi s i)) ν)) ∧
      IsConstructibleTorsion
        ((bcHigher D e (phi s i) q).obj (shriekGen ℓ (bcJ₀ D e j₀ (phi s i)) ν)) := by
  let _ : Algebra B ((Rf s).obj (op i)) := (phi s i).toAlgebra
  have : Algebra.Etale B ((Rf s).obj (op i)) := phi_etale s i
  let _ : Algebra K ((Rf s).obj (op i)) := ((phi s i).comp (algebraMap K B)).toAlgebra
  have : IsScalarTower K B ((Rf s).obj (op i)) := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.FiniteType K ((Rf s).obj (op i)) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : IsAffine d.U := d.aff
  have h0 : IsAffineHom
      (pullback.fst D.f (Spec.map (CommRingCat.ofHom (phi s i)))) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have h1 : IsAffineHom
      (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (phi s i))))) :=
    MorphismProperty.pullback_fst _ _ h0
  have : IsAffine (bcW D e (phi s i)) :=
    isAffine_of_isAffineHom
      (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom (phi s i)))))
  have : IsAffine (bcW₀ D e j₀ (phi s i)) := inferInstance
  exact ⟨WeilConjectures.Etale.RSL.isConstructibleTorsion_bcHigher_shriekGen ℓ hℓ D e (phi s i)
      (d.j ≫ bcJ₀ D e j₀ (phi s i)) ν q,
    WeilConjectures.Etale.RSL.isConstructibleTorsion_bcHigher_shriekGen ℓ hℓ D e (phi s i)
      (bcJ₀ D e j₀ (phi s i)) ν q⟩

private theorem factor_stage (K : Type) [Field K] [IsAlgClosed K] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : (ℓ : K) ≠ 0) [IsAffine W] [IsAffine W₀] {i : I₀ s}
    (d : StageData D e j₀ w₀ s i)
    (h2 : MonoFactor ((smallEtalePullback (Spec.map (psi s i))).obj (LAM i))
        ((smallEtalePullback (Spec.map (psi s i))).map (SMAP d 2))) :
    ∃ (k : I₀ s) (g : k ⟶ i), ∀ (k' : I₀ s) (h : k' ⟶ k),
      FactorsThrough ((smallEtalePullback ((Dg s).map (h ≫ g))).obj (LAM i))
        ((smallEtalePullback ((Dg s).map (h ≫ g))).map (SMAP d 2)) := by
  have : ∀ j : I₀ s, TopologicalSpace.NoetherianSpace ((Dg s).obj j) :=
    fun j ↦ noetherian_stage s K j
  have hEtale {j : I₀ s} (a : j ⟶ i) : AlgebraicGeometry.Etale ((Dg s).map a) :=
    (WeilConjectures.Etale.rsl_stage_facts s).2.2 a
  have hcons := cons_stage D e j₀ w₀ s ℓ ν K hℓ d 2
  let A := TorsionColim.zmodAb.{0} (ℓ ^ (ν + 1))
  have hNZ : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hFin : Finite (ToType A) := inferInstanceAs (Finite (ULift (ZMod (ℓ ^ (ν + 1)))))
  have : Module.Finite ℤ A := Module.Finite.of_finite
  let cA := shriekGenConstIso ℓ (𝟙 ((Dg s).obj i)) ν
  have hL := (isConstructibleTorsion_iso cA).mpr (isConstructibleTorsion_constant ((Dg s).obj i) A)
  exact factor_of_limit (Dg s) (cone s) (isLimitCone s) i hEtale (SMAP d 2) A cA hcons.1 hL hcons.2 h2

private theorem high_eq_zero (K : Type) [Field K] [IsAlgClosed K] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : (ℓ : K) ≠ 0) {i : I₀ s} (d : StageData D e j₀ w₀ s i) (q : ℕ)
    (hq : 2 < q) : SMAP d q = 0 := by
  let _ : Algebra B ((Rf s).obj (op i)) := (phi s i).toAlgebra
  have : Algebra.Etale B ((Rf s).obj (op i)) := phi_etale s i
  let _ : Algebra K ((Rf s).obj (op i)) := ((phi s i).comp (algebraMap K B)).toAlgebra
  have : IsScalarTower K B ((Rf s).obj (op i)) := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.FiniteType K ((Rf s).obj (op i)) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  exact WeilConjectures.Etale.RSL.bcHigher_map_eq_zero_of_two_lt ℓ hℓ D e (phi s i) _
    ⟨ν + 1, shriekGen_torsion ℓ _ ν⟩ q hq

private theorem conclusion_of_stage {k : I₀ s} (d : StageData D e j₀ w₀ s k)
    (hz : ∀ q, q ≠ 2 → SMAP d q = 0)
    (hf : FactorsThrough (LAM k) (SMAP d 2)) :
    RelStepConclusion ℓ D e j₀ ν w₀ :=
  ⟨((Rf s).obj (op k) : Type), _, phi s k, phi_etale s k, d.U, d.j, d.et, d.u, d.aff, d.pt, hz, hf⟩

end Data

end WeilConjectures.Etale.RSL

open WeilConjectures WeilConjectures.Etale in

/-- The relative step: reduction to a strictly local base -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] {B : Type} [CommRing B] [Algebra K B]
    [Algebra.FiniteType K B] (hℓ : (ℓ : K) ≠ 0)
    (D : WeilConjectures.P1Proper.ElemFib.ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
    [IsOpenImmersion e] [IsAffine W] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (ν : ℕ) (w₀ : W₀)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of B))
    (hSL : WeilConjectures.Etale.RelStepConclusionAt ℓ D e j₀
      (algebraMap B (WeilConjectures.Etale.OSh s)) ν w₀) :
    WeilConjectures.PoincareDuality.FundSucc.RelStepConclusion ℓ D e j₀ ν w₀ := by
  obtain ⟨i, d, h01, h2⟩ := RSL.descent D e j₀ w₀ s ℓ ν hSL
  have := RSL.noetherian_stage s K i
  obtain ⟨k₀, g₀, z₀⟩ := RSL.stage_eq_zero s i _ (RSL.cons_stage D e j₀ w₀ s ℓ ν K hℓ d 0).1
    (RSL.cons_stage D e j₀ w₀ s ℓ ν K hℓ d 0).2 (h01 0 (by decide))
  obtain ⟨k₁, g₁, z₁⟩ := RSL.stage_eq_zero s i _ (RSL.cons_stage D e j₀ w₀ s ℓ ν K hℓ d 1).1
    (RSL.cons_stage D e j₀ w₀ s ℓ ν K hℓ d 1).2 (h01 1 (by decide))
  obtain ⟨k₂, g₂, f₂⟩ := RSL.factor_stage D e j₀ w₀ s ℓ ν K hℓ d h2
  obtain ⟨m, t₀, t₁, ht⟩ := IsCofiltered.cospan g₀ g₁
  obtain ⟨k, r, t₂, hr⟩ := IsCofiltered.cospan (t₀ ≫ g₀) g₂
  obtain ⟨d', hz, hf⟩ := RSL.restrict D e j₀ w₀ s ℓ ν (r ≫ t₀ ≫ g₀) d
  refine RSL.conclusion_of_stage D e j₀ w₀ s ℓ ν d' (fun q hq ↦ ?_) ?_
  · rcases (by omega : q = 0 ∨ q = 1 ∨ 2 < q) with rfl | rfl | hq'
    · have h0 := RSL.pb_comp_eq_zero ((RSL.Dg s).map (r ≫ t₀)) _ _ z₀
      rw [← CategoryTheory.Functor.map_comp, Category.assoc] at h0
      exact hz 0 h0
    · have h1 := RSL.pb_comp_eq_zero ((RSL.Dg s).map (r ≫ t₁)) _ _ z₁
      rw [← CategoryTheory.Functor.map_comp, Category.assoc, ← ht] at h1
      exact hz 1 h1
    · exact RSL.high_eq_zero D e j₀ w₀ s ℓ ν K hℓ d' q hq'
  · have h2' := f₂ k t₂
    rw [← hr] at h2'
    exact hf h2'
end

end
