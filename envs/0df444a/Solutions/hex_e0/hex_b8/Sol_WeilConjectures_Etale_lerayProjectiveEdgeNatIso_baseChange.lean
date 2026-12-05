-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveEdgeNatIso_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:13.317251+00:00
-- url     : https://prove2.me/submissions/55a889b3-96fd-4675-9004-25f173b1fc4c

import Mathlib
import Definitions.hex_03.hex_c1.Def_WeilConjectures_Etale_LerayProjectiveEdgeNatIsoBaseChangeDefs
import Definitions.hex_a0.hex_1b.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveEdgeNatHeavy
import Theorems.hex_5b.hex_cc.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_baseChange
import Theorems.hex_7f.hex_b3.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_baseChange
import Theorems.hex_5e.hex_4c.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_hom_app
import Theorems.hex_f8.hex_37.Thm_WeilConjectures_Homological_pullPlus_isLE
import Theorems.hex_92.hex_a0.Thm_WeilConjectures_Homological_topKappa_naturality

attribute [local instance] WeilConjectures.Etale.bc5e9ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveEdgeNatIso_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso lerayShriekAb lerayShriekTopReadNatIso LerayLevelDiagram lerayProjectiveCompositionNatIso lerayProjectiveEdgeNatIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.derivedBaseChange_preservesInjective

private theorem edge_baseChange_abstract {D C₀ C₀' M M' C C' 𝒜 𝒜' : Type*} [Category* D] [Category* C₀]
    [Category* C₀'] [Category* M] [Category* M'] [Category* C] [Category* C'] [Category* 𝒜] [Category* 𝒜']
    (E : D ⥤ C₀) (vXf : C₀ ⥤ C₀') (vYf : M ⥤ M') (V : C ⥤ C') (φ : 𝒜 ⥤ 𝒜')
    (Aj : C₀ ⥤ C) (A : C₀ ⥤ M) (B : M ⥤ C) (HS : C ⥤ 𝒜) (T : M ⥤ 𝒜)
    (Aj' : C₀' ⥤ C') (A' : C₀' ⥤ M') (B' : M' ⥤ C') (HS' : C' ⥤ 𝒜') (T' : M' ⥤ 𝒜')
    (c : E ⋙ Aj ≅ E ⋙ A ⋙ B) (c' : (E ⋙ vXf) ⋙ Aj' ≅ (E ⋙ vXf) ⋙ A' ⋙ B')
    (tr : (E ⋙ A) ⋙ B ⋙ HS ≅ (E ⋙ A) ⋙ T)
    (tr1 : ((E ⋙ A) ⋙ vYf) ⋙ B' ⋙ HS' ≅ ((E ⋙ A) ⋙ vYf) ⋙ T')
    (tr' : ((E ⋙ vXf) ⋙ A') ⋙ B' ⋙ HS' ≅ ((E ⋙ vXf) ⋙ A') ⋙ T')
    (ed : E ⋙ Aj ⋙ HS ≅ E ⋙ A ⋙ T) (ed' : (E ⋙ vXf) ⋙ Aj' ⋙ HS' ≅ (E ⋙ vXf) ⋙ A' ⋙ T')
    (hed : ed = ((Functor.associator E Aj HS).symm ≪≫ Functor.isoWhiskerRight c HS ≪≫
      Functor.isoWhiskerRight (Functor.associator E A B).symm HS ≪≫ Functor.associator (E ⋙ A) B HS ≪≫ tr :
        E ⋙ Aj ⋙ HS ≅ E ⋙ A ⋙ T))
    (hed' : ed' = ((Functor.associator (E ⋙ vXf) Aj' HS').symm ≪≫ Functor.isoWhiskerRight c' HS' ≪≫
      Functor.isoWhiskerRight (Functor.associator (E ⋙ vXf) A' B').symm HS' ≪≫
      Functor.associator ((E ⋙ vXf) ⋙ A') B' HS' ≪≫ tr' :
        (E ⋙ vXf) ⋙ Aj' ⋙ HS' ≅ (E ⋙ vXf) ⋙ A' ⋙ T'))
    (χ : V ⋙ HS' ≅ HS ⋙ φ)
    (βj : Aj ⋙ V ⟶ vXf ⋙ Aj') (βk : B ⋙ V ⟶ vYf ⋙ B') (βir : A ⋙ vYf ⟶ vXf ⋙ A') (x : D)
    (tail : φ.obj (T.obj (A.obj (E.obj x))) ⟶ T'.obj (A'.obj (vXf.obj (E.obj x))))
    (tail5 : φ.obj (T.obj (A.obj (E.obj x))) ⟶ T'.obj (vYf.obj (A.obj (E.obj x))))
    (htail : tail = tail5 ≫ T'.map (βir.app (E.obj x)))
    (h8 : V.map (c.hom.app x) ≫ βk.app (A.obj (E.obj x)) ≫ B'.map (βir.app (E.obj x)) =
      βj.app (E.obj x) ≫ c'.hom.app x)
    (h5 : φ.map (tr.hom.app x) ≫ tail5 =
      χ.inv.app (B.obj (A.obj (E.obj x))) ≫ HS'.map (βk.app (A.obj (E.obj x))) ≫ tr1.hom.app x)
    (hn : tr1.hom.app x ≫ T'.map (βir.app (E.obj x)) =
      HS'.map (B'.map (βir.app (E.obj x))) ≫ tr'.hom.app x) :
    φ.map (ed.hom.app x) ≫ tail =
      χ.inv.app (Aj.obj (E.obj x)) ≫ HS'.map (βj.app (E.obj x)) ≫ ed'.hom.app x := by
  subst hed hed' htail
  have hχ := χ.inv.naturality (c.hom.app x)
  simp only [Functor.comp_map] at hχ
  have h8' : HS'.map (V.map (c.hom.app x)) ≫ HS'.map (βk.app (A.obj (E.obj x))) ≫
      HS'.map (B'.map (βir.app (E.obj x))) =
      HS'.map (βj.app (E.obj x)) ≫ HS'.map (c'.hom.app x) := by
    rw [← Functor.map_comp, ← Functor.map_comp, h8, Functor.map_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.comp_obj, CategoryTheory.Functor.map_id, Category.id_comp,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% h5, hn, reassoc_of% hχ, reassoc_of% h8']

private theorem torsion_pullPlus {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (φ : A ⥤ B) [φ.Additive] [PreservesFiniteLimits φ]
    [PreservesFiniteColimits φ] (K : DerivedCategory.Plus A) (a : ℤ) (n : ℕ)
    (h : n • 𝟙 ((DerivedCategory.Plus.homologyFunctor A a).obj K) = 0) :
    n • 𝟙 ((DerivedCategory.Plus.homologyFunctor B a).obj ((pullPlus φ).obj K)) = 0 := by
  have h1 : n • 𝟙 (φ.obj ((DerivedCategory.Plus.homologyFunctor A a).obj K)) = 0 := by
    rw [← φ.map_id, ← φ.map_nsmul, h, φ.map_zero]
  have h2 : ((exactPlusHomologyNatIso φ a).app K).hom ≫
      (n • 𝟙 (φ.obj ((DerivedCategory.Plus.homologyFunctor A a).obj K))) ≫
      ((exactPlusHomologyNatIso φ a).app K).inv =
      n • 𝟙 ((DerivedCategory.Plus.homologyFunctor B a).obj ((pullPlus φ).obj K)) := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul]
    congr 1
    erw [Category.id_comp]
    exact Iso.hom_inv_id _
  rw [← h2, h1, zero_comp, comp_zero]

private theorem topRead_nat_abstract {C₁ C₂ 𝒜 ℬ : Type*} [Category* C₁] [Category* C₂] [Category* 𝒜]
    [Category* ℬ] (Pf : C₁ ⥤ C₂) (H H0 : C₂ ⥤ ℬ) (Se S0 : 𝒜 ⥤ C₁)
    (shift : Se ⋙ Pf ⋙ H ≅ S0 ⋙ Pf ⋙ H0)
    {Y₁ Y₂ : C₁} {M₁ M₂ N₁ N₂ : 𝒜} (κ₁ : Y₁ ⟶ Se.obj M₁) (κ₂ : Y₂ ⟶ Se.obj M₂) (c₁ : M₁ ⟶ N₁)
    (c₂ : M₂ ⟶ N₂) (f : Y₁ ⟶ Y₂) (m : M₁ ⟶ M₂) (g : N₁ ⟶ N₂)
    (hk : κ₁ ≫ Se.map m = f ≫ κ₂) (hc : m ≫ c₂ = c₁ ≫ g) :
    (H.map (Pf.map (κ₁ ≫ Se.map c₁)) ≫ shift.hom.app N₁) ≫ H0.map (Pf.map (S0.map g)) =
      H.map (Pf.map f) ≫ H.map (Pf.map (κ₂ ≫ Se.map c₂)) ≫ shift.hom.app N₂ := by
  have hs := shift.hom.naturality g
  simp only [Functor.comp_map] at hs
  have key : (κ₁ ≫ Se.map c₁) ≫ Se.map g = f ≫ κ₂ ≫ Se.map c₂ := by
    rw [Category.assoc, ← Se.map_comp, ← hc, Se.map_comp, reassoc_of% hk]
  rw [Category.assoc, ← hs, ← Category.assoc, ← H.map_comp, ← Pf.map_comp, key, Pf.map_comp, H.map_comp,
    Category.assoc]

set_option backward.isDefEq.respectTransparency.types false in

private theorem lerayShriekTopReadNatIso_naturality {K : Type} [Field K] [PerfectField K]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {D D' : Type*} [Category* D] [Category* D']
    (F₁ : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (F₂ : D' ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (e : ℕ)
    [∀ x, (F₁.obj x).IsLE (e : ℤ)] [∀ x, ((F₁ ⋙ pullPlus (shriek j)).obj x).IsLE (e : ℤ)]
    [∀ x, (F₂.obj x).IsLE (e : ℤ)] [∀ x, ((F₂ ⋙ pullPlus (shriek j)).obj x).IsLE (e : ℤ)]
    (h₁ : ∀ (x : D) (i : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj (F₁.obj x)) = 0)
    (h₂ : ∀ (x : D') (i : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj (F₂.obj x)) = 0)
    (x : D) (x' : D') (f : F₁.obj x ⟶ F₂.obj x') :
    (lerayShriekTopReadNatIso j p hp d ℓ hd hℓ F₁ e h₁).hom.app x ≫
        (DerivedCategory.Plus.homologyFunctor _ (2 * (d : ℤ))).map ((derivedPush p).map
          ((DerivedCategory.Plus.singleFunctor _ 0).map ((shriek j).map
            ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).map f)))) =
      (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map ((lerayShriekAb j p).map f) ≫
        (lerayShriekTopReadNatIso j p hp d ℓ hd hℓ F₂ e h₂).hom.app x' := by

  have hL : (lerayShriekAb j p).map f = (derivedPush p).map ((pullPlus (shriek j)).map f) := rfl
  rw [lerayShriekTopReadNatIso_hom_app, lerayShriekTopReadNatIso_hom_app, hL]
  exact topRead_nat_abstract (derivedPush p) _ _ _ _ (topReadShiftIso (smallEtalePushforward p) e d) _ _ _ _
    ((pullPlus (shriek j)).map f) _ _
    (topKappa_naturality (F₁ ⋙ pullPlus (shriek j)) (F₂ ⋙ pullPlus (shriek j)) (e : ℤ) x x'
      ((pullPlus (shriek j)).map f))
    ((exactPlusHomologyNatIso (shriek j) (e : ℤ)).hom.naturality f)

set_option backward.isDefEq.respectTransparency.types false in

/-- The top-degree Leray edge isomorphism commutes with base change -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M X' Y' S' P' Q' M' : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (w' : S' ⟶ Spec (.of K))
    {j : X ⟶ P} [IsOpenImmersion j] {p : P ⟶ S} [IsProper p]
    {k : Y ⟶ Q} [IsOpenImmersion k] {q : Q ⟶ S} [IsProper q]
    {i : X ⟶ M} [IsOpenImmersion i] {r : M ⟶ Y} [IsProper r]
    {j' : X' ⟶ P'} [IsOpenImmersion j'] {p' : P' ⟶ S'} [IsProper p']
    {k' : Y' ⟶ Q'} [IsOpenImmersion k'] {q' : Q' ⟶ S'} [IsProper q']
    {i' : X' ⟶ M'} [IsOpenImmersion i'] {r' : M' ⟶ Y'} [IsProper r']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [LocallyOfFiniteType (p' ≫ w')] [LocallyOfFiniteType (q' ≫ w')]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    [IsLocallyNoetherian S] [IsLocallyNoetherian S']
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q)
    (hp' : LocallyProjective K p') (hq' : LocallyProjective K q') (hr' : LocallyProjective K r')
    (h' : j' ≫ p' = ((i' ≫ r') ≫ k') ≫ q')
    {vX : X' ⟶ X} {vP : P' ⟶ P} {vQ : Q' ⟶ Q} {vY : Y' ⟶ Y} {vM : M' ⟶ M} {vS : S' ⟶ S}
    (hj : IsPullback vX j' j vP) (hk : IsPullback vY k' k vQ) (hi : IsPullback vX i' i vM)
    (wP : vP ≫ p = p' ≫ vS) (wQ : vQ ≫ q = q' ≫ vS) (wR : vM ≫ r = r' ≫ vY)
    (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hd' : ∀ s : S', topologicalKrullDim ↥((k' ≫ q').base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (hℓ' : IsUnit (ℓ : Γ(S', ⊤)))
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (hE' : LerayLevelDiagram (E ⋙ pullPlus (smallEtalePullback vX)))
    [hB : ∀ x, ((lerayShriekAb i r).obj (E.obj x)).IsLE (e : ℤ)]
    [hB' : ∀ x, ((lerayShriekAb i' r').obj ((E ⋙ pullPlus (smallEtalePullback vX)).obj x)).IsLE (e : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
        ((lerayShriekAb i r).obj (E.obj x))) = 0)
    (ht' : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
        ((lerayShriekAb i' r').obj ((E ⋙ pullPlus (smallEtalePullback vX)).obj x))) = 0)
    (ed : E ⋙ lerayShriekAb j p ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((e : ℤ) + 2 * (d : ℤ)) ≅
      E ⋙ lerayShriekAb i r ⋙ DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) (e : ℤ) ⋙
        shriek k ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush q ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ)))
    (hed : ed = lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d e ℓ hd hℓ E hE ht)
    (ed' : (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb j' p' ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S') ((e : ℤ) + 2 * (d : ℤ)) ≅
      (E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb i' r' ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y') (e : ℤ) ⋙
        shriek k' ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush q' ⋙
        DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S') (2 * (d : ℤ)))
    (hed' : ed' = lerayProjectiveEdgeNatIso w' j' p' k' q' i' r' hp' hq' hr' h' d e ℓ hd' hℓ'
      (E ⋙ pullPlus (smallEtalePullback vX)) hE' ht') (x : D) :
    (smallEtalePullback vS).map (ed.hom.app x) ≫
        (exactPlusHomologyNatIso (smallEtalePullback vS) (2 * (d : ℤ))).inv.app
          ((derivedPush q).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((shriek k).obj
            ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj ((lerayShriekAb i r).obj (E.obj x)))))) ≫
        (DerivedCategory.Plus.homologyFunctor _ (2 * (d : ℤ))).map
          ((derivedBaseChange wQ).app ((DerivedCategory.Plus.singleFunctor _ 0).obj ((shriek k).obj
              ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj ((lerayShriekAb i r).obj (E.obj x))))) ≫
            (derivedPush q').map ((exactPlusSingleNatIso (smallEtalePullback vQ) 0).hom.app
                ((shriek k).obj ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj
                  ((lerayShriekAb i r).obj (E.obj x)))) ≫
              (DerivedCategory.Plus.singleFunctor _ 0).map
                ((shriekCartesianIso k vQ vY k' hk).hom.app
                    ((DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).obj
                      ((lerayShriekAb i r).obj (E.obj x))) ≫
                  (shriek k').map ((exactPlusHomologyNatIso (smallEtalePullback vY) (e : ℤ)).inv.app
                      ((lerayShriekAb i r).obj (E.obj x)) ≫
                    (DerivedCategory.Plus.homologyFunctor _ (e : ℤ)).map
                      ((lerayShriekBaseChange hi wR).app (E.obj x)))))) =
      (exactPlusHomologyNatIso (smallEtalePullback vS) ((e : ℤ) + 2 * (d : ℤ))).inv.app
          ((lerayShriekAb j p).obj (E.obj x)) ≫
        (DerivedCategory.Plus.homologyFunctor _ ((e : ℤ) + 2 * (d : ℤ))).map
          ((lerayShriekBaseChange hj wP).app (E.obj x)) ≫
        ed'.hom.app x := by

  haveI : ∀ x, ((E ⋙ lerayShriekAb i r).obj x).IsLE (e : ℤ) := hB
  haveI : ∀ x, (((E ⋙ lerayShriekAb i r) ⋙ pullPlus (smallEtalePullback vY)).obj x).IsLE (e : ℤ) :=
    fun x => pullPlus_isLE (smallEtalePullback vY) ((lerayShriekAb i r).obj (E.obj x)) (e : ℤ)
  haveI : ∀ x, (((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb i' r').obj x).IsLE (e : ℤ) := hB'
  haveI : ∀ x, ((((E ⋙ lerayShriekAb i r) ⋙ pullPlus (smallEtalePullback vY)) ⋙
      pullPlus (shriek k')).obj x).IsLE (e : ℤ) :=
    fun x => pullPlus_isLE (shriek k') _ (e : ℤ)
  haveI : ∀ x, ((((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb i' r') ⋙
      pullPlus (shriek k')).obj x).IsLE (e : ℤ) :=
    fun x => pullPlus_isLE (shriek k') _ (e : ℤ)
  have ht₁ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ a).obj
      (((E ⋙ lerayShriekAb i r) ⋙ pullPlus (smallEtalePullback vY)).obj x)) = 0 := fun x a => by
    obtain ⟨N, hN⟩ := ht x a
    exact ⟨N, torsion_pullPlus (smallEtalePullback vY) _ a _ hN⟩

  have h8 := lerayProjectiveCompositionNatIso_baseChange w w' hp hq hr h hp' hq' hr' h' hj hk hi wP wQ wR
    E hE hE' _ rfl _ rfl x
  have h5 := lerayShriekTopReadNatIso_baseChange (K := K) hk wQ hq hq' d ℓ hd hd' hℓ hℓ'
    (E ⋙ lerayShriekAb i r) e ht ht₁ x
  have hn := lerayShriekTopReadNatIso_naturality k' q' hq' d ℓ hd' hℓ'
    ((E ⋙ lerayShriekAb i r) ⋙ pullPlus (smallEtalePullback vY))
    ((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb i' r') e ht₁ ht' x x
    ((lerayShriekBaseChange hi wR).app (E.obj x))
  refine edge_baseChange_abstract E (pullPlus (smallEtalePullback vX)) (pullPlus (smallEtalePullback vY))
    (pullPlus (smallEtalePullback vS)) (smallEtalePullback vS)
    (lerayShriekAb j p) (lerayShriekAb i r) (lerayShriekAb k q)
    (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((e : ℤ) + 2 * (d : ℤ)))
    (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) (e : ℤ) ⋙ shriek k ⋙
      DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush q ⋙
      DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (2 * (d : ℤ)))
    (lerayShriekAb j' p') (lerayShriekAb i' r') (lerayShriekAb k' q')
    (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S') ((e : ℤ) + 2 * (d : ℤ)))
    (DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y') (e : ℤ) ⋙ shriek k' ⋙
      DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedPush q' ⋙
      DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S') (2 * (d : ℤ)))
    (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E hE)
    (lerayProjectiveCompositionNatIso w' j' p' k' q' i' r' hp' hq' hr' h'
      (E ⋙ pullPlus (smallEtalePullback vX)) hE')
    (lerayShriekTopReadNatIso k q hq d ℓ hd hℓ (E ⋙ lerayShriekAb i r) e ht)
    (lerayShriekTopReadNatIso k' q' hq' d ℓ hd' hℓ'
      ((E ⋙ lerayShriekAb i r) ⋙ pullPlus (smallEtalePullback vY)) e ht₁)
    (lerayShriekTopReadNatIso k' q' hq' d ℓ hd' hℓ'
      ((E ⋙ pullPlus (smallEtalePullback vX)) ⋙ lerayShriekAb i' r') e ht')
    ed ed' (hed.trans rfl) (hed'.trans rfl)
    (exactPlusHomologyNatIso (smallEtalePullback vS) ((e : ℤ) + 2 * (d : ℤ)))
    (lerayShriekBaseChange hj wP) (lerayShriekBaseChange hk wQ) (lerayShriekBaseChange hi wR) x
    _ _ ?_ h8 h5 hn
  simp only [Functor.map_comp, Category.assoc, Functor.comp_map, Functor.comp_obj]

end WeilConjectures.Etale
end

end
