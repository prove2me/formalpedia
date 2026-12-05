-- Prove2me | solution 1 for WeilConjectures.Etale.cKa.lerayProjectiveCompositionNatIso_changeSecond_corner
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:49:41.993151+00:00
-- url     : https://prove2.me/submissions/631bd8ea-8513-4118-a26d-02ad0a4a5900

import Mathlib
import Theorems.hex_cb.hex_f7.Thm_WeilConjectures_Etale_L5_lerayThroughOpenIso_grid
import Theorems.hex_58.hex_35.Thm_WeilConjectures_Etale_cTr_lerayProjectiveCompositionNatIso_corner
import Theorems.hex_8b.hex_c0.Thm_WeilConjectures_Etale_lerayDominatedNatIso_eq_through
import Theorems.hex_69.hex_6a.Thm_WeilConjectures_Etale_lerayIndependentNatIso_eq_of_dominating
import Theorems.hex_d7.hex_e8.Thm_WeilConjectures_Etale_lerayIndependentNatIso_natural
import Theorems.hex_39.hex_ea.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_shriek

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.cKa.lerayProjectiveCompositionNatIso_changeSecond_corner`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayDominatedNatIso lerayIndependentNatIso lerayProjectiveCompositionNatIso)

namespace WeilConjectures.Etale.cKa

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem grid_abs {𝒟 𝒳 𝒴₁ 𝒴₂ 𝒮 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴₁] [Category* 𝒴₂]
    [Category* 𝒮] (E : 𝒟 ⥤ 𝒳) (L₁ : 𝒳 ⥤ 𝒴₁) (L₂ : 𝒴₁ ⥤ 𝒴₂) (L₁₂ : 𝒳 ⥤ 𝒴₂) (N : 𝒴₁ ⥤ 𝒮) (K : 𝒴₂ ⥤ 𝒮)
    {F F' : 𝒟 ⥤ 𝒮} (e : F' = F) (Big : F' ≅ E ⋙ L₁₂ ⋙ K) (A : F ≅ E ⋙ L₁ ⋙ N)
    (B : (E ⋙ L₁) ⋙ N ≅ (E ⋙ L₁) ⋙ L₂ ⋙ K) (C : E ⋙ L₁₂ ≅ E ⋙ L₁ ⋙ L₂)
    (h : ∀ x, Big.hom.app x = eqToHom (by rw [e]) ≫ A.hom.app x ≫ B.hom.app x ≫ K.map (C.inv.app x)) :
    Big = eqToIso e ≪≫ A ≪≫ (Functor.associator E L₁ N).symm ≪≫ B ≪≫
      (Functor.associator (E ⋙ L₁) L₂ K).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator E L₁ L₂ ≪≫ C.symm) K ≪≫ Functor.associator E L₁₂ K := by
  ext x
  rw [h x]
  simp

private theorem ck_abs {𝒟 𝒳 𝒴 𝒮 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴] [Category* 𝒮]
    (E : 𝒟 ⥤ 𝒳) (L₀ L₁ : 𝒳 ⥤ 𝒴) (I : 𝒴 ⥤ 𝒴) (Lk Lk' : 𝒴 ⥤ 𝒮) (Lj LuA Mk Mk' : 𝒳 ⥤ 𝒮)
    (Fk Fk' : 𝒟 ⥤ 𝒮) (Nk Nk' Dk Dk' : 𝒴 ⥤ 𝒮)
    (Dp : E ⋙ LuA ≅ E ⋙ Lj) (Xk : Fk ≅ E ⋙ L₁ ⋙ Nk) (Xk' : Fk' ≅ E ⋙ L₁ ⋙ Nk')
    (J : E ⋙ L₀ ≅ E ⋙ L₁ ⋙ I) (ι : I ≅ 𝟭 𝒴)
    (domk : (E ⋙ L₁) ⋙ Dk ≅ (E ⋙ L₁) ⋙ Lk) (domk' : (E ⋙ L₁) ⋙ Dk' ≅ (E ⋙ L₁) ⋙ Lk')
    (Θk : (E ⋙ L₁) ⋙ Nk ≅ (E ⋙ L₁) ⋙ I ⋙ Lk) (Θk' : (E ⋙ L₁) ⋙ Nk' ≅ (E ⋙ L₁) ⋙ I ⋙ Lk')
    (ind₀ : (E ⋙ L₁) ⋙ Lk ≅ (E ⋙ L₁) ⋙ Lk') (ind₁ : (E ⋙ L₀) ⋙ Lk ≅ (E ⋙ L₀) ⋙ Lk')
    (Ck : E ⋙ Lj ≅ E ⋙ L₀ ⋙ Lk) (Ck' : E ⋙ Lj ≅ E ⋙ L₀ ⋙ Lk')
    (Thk : E ⋙ Mk ≅ E ⋙ L₀ ⋙ Lk) (Thk' : E ⋙ Mk' ≅ E ⋙ L₀ ⋙ Lk')
    (e₁ : E ⋙ LuA = E ⋙ Mk) (e₁' : E ⋙ LuA = E ⋙ Mk') (g : E ⋙ Mk = Fk) (g' : E ⋙ Mk' = Fk')
    (d : (E ⋙ L₁) ⋙ Dk = (E ⋙ L₁) ⋙ Nk) (d' : (E ⋙ L₁) ⋙ Dk' = (E ⋙ L₁) ⋙ Nk')
    (x₁ : Fk' = Fk) (x₂ : E ⋙ L₁ ⋙ Nk = E ⋙ L₁ ⋙ Nk') (l : (E ⋙ L₁) ⋙ Dk = (E ⋙ L₁) ⋙ Dk')
    (hCk : Ck = Dp.symm ≪≫ eqToIso e₁ ≪≫ Thk) (hCk' : Ck' = Dp.symm ≪≫ eqToIso e₁' ≪≫ Thk')
    (hThk : Thk = eqToIso g ≪≫ Xk ≪≫ (Functor.associator E L₁ Nk).symm ≪≫ Θk ≪≫
      (Functor.associator (E ⋙ L₁) I Lk).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator E L₁ I ≪≫ J.symm) Lk ≪≫ Functor.associator E L₀ Lk)
    (hThk' : Thk' = eqToIso g' ≪≫ Xk' ≪≫ (Functor.associator E L₁ Nk').symm ≪≫ Θk' ≪≫
      (Functor.associator (E ⋙ L₁) I Lk').symm ≪≫
      Functor.isoWhiskerRight (Functor.associator E L₁ I ≪≫ J.symm) Lk' ≪≫ Functor.associator E L₀ Lk')
    (hdk : domk = eqToIso d ≪≫ Θk ≪≫
      Functor.isoWhiskerLeft (E ⋙ L₁) (Functor.isoWhiskerRight ι Lk ≪≫ Functor.leftUnitor Lk))
    (hdk' : domk' = eqToIso d' ≪≫ Θk' ≪≫
      Functor.isoWhiskerLeft (E ⋙ L₁) (Functor.isoWhiskerRight ι Lk' ≪≫ Functor.leftUnitor Lk'))
    (hX : Xk' = eqToIso x₁ ≪≫ Xk ≪≫ eqToIso x₂)
    (hind₀ : ind₀ = domk.symm ≪≫ eqToIso l ≪≫ domk')
    (hnat : Functor.whiskerRight (J ≪≫ (Functor.associator E L₁ I).symm ≪≫
          Functor.isoWhiskerLeft (E ⋙ L₁) ι ≪≫ Functor.rightUnitor (E ⋙ L₁)).hom Lk ≫ ind₀.hom =
      ind₁.hom ≫ Functor.whiskerRight (J ≪≫ (Functor.associator E L₁ I).symm ≪≫
          Functor.isoWhiskerLeft (E ⋙ L₁) ι ≪≫ Functor.rightUnitor (E ⋙ L₁)).hom Lk') :
    Ck' = Ck ≪≫ (Functor.associator E L₀ Lk).symm ≪≫ ind₁ ≪≫ Functor.associator E L₀ Lk' := by
  set ψ := J ≪≫ (Functor.associator E L₁ I).symm ≪≫ Functor.isoWhiskerLeft (E ⋙ L₁) ι ≪≫
    Functor.rightUnitor (E ⋙ L₁) with hψ
  have hind₁ : ind₁ = Functor.isoWhiskerRight ψ Lk ≪≫ ind₀ ≪≫ (Functor.isoWhiskerRight ψ Lk').symm := by
    ext1
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv]
    rw [← Category.assoc, hnat, Category.assoc, ← Functor.whiskerRight_comp, Iso.hom_inv_id,
      Functor.whiskerRight_id', Category.comp_id]
  clear hnat
  subst hCk hCk' hThk hThk' hX hind₀ hind₁ hdk hdk'
  ext x
  simp [hψ]

private lemma through_congr_q {K : Type} [Field K] [PerfectField K]
    {X T P Q Y S : Scheme.{0}} (t : T ⟶ P) [IsOpenImmersion t] (s : T ⟶ Y)
    (b : P ⟶ Q) [IsProper b] (hb : LocallyProjective K b) (k : Y ⟶ Q) [IsOpenImmersion k]
    (H : IsPullback t s b k) (v : X ⟶ T) [IsOpenImmersion v] (q₁ q₂ : Q ⟶ S) (e : q₁ = q₂)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayThroughOpenIso t s b hb k H v q₂ E hE =
      eqToIso (by subst e; rfl) ≪≫ lerayThroughOpenIso t s b hb k H v q₁ E hE ≪≫ eqToIso (by subst e; rfl) := by
  subst e
  simp

/-- Changing the second model of the Leray composition isomorphism on an explicit corner -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q Q' W T A : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (k' : Y ⟶ Q') [IsOpenImmersion k'] (q' : Q' ⟶ S) [IsProper q']
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)] [LocallyOfFiniteType (q' ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hq' : LocallyProjective K q')
    (hk : k ≫ q = k' ≫ q')
    (uW : Y ⟶ W) [IsOpenImmersion uW] [QuasiCompact uW] (α : W ⟶ Q) [IsProper α] (β : W ⟶ Q')
    [IsProper β] (hα : LocallyProjective K α) (hβ : LocallyProjective K β) (hαβ : α ≫ q = β ≫ q')
    (Hα : IsPullback uW (𝟙 Y) α k) (Hβ : IsPullback uW (𝟙 Y) β k') (gW : W ⟶ Spec (.of K))
    [LocallyOfFiniteType gW]
    (u : X ⟶ T) [IsOpenImmersion u] (a : T ⟶ P) [IsProper a] (c : T ⟶ W) [IsProper c]
    (ha : LocallyProjective K a) (hc : LocallyProjective K c) (hcα : LocallyProjective K (c ≫ α))
    (hcβ : LocallyProjective K (c ≫ β)) (hu : u ≫ a = j) (hac : a ≫ p = (c ≫ α) ≫ q)
    (Hu : IsPullback u (𝟙 X) a j)
    (t : A ⟶ T) [IsOpenImmersion t] (r₀ : A ⟶ Y) [IsProper r₀] (hr₀ : LocallyProjective K r₀)
    (Ht : IsPullback t r₀ c uW) (i₀ : X ⟶ A) [IsOpenImmersion i₀] [QuasiCompact i₀] (hit : i₀ ≫ t = u)
    (hr : LocallyProjective K (r₀ ≫ 𝟙 Y))
    (h : j ≫ p = (((i₀ ≫ 𝟙 A) ≫ (r₀ ≫ 𝟙 Y)) ≫ k) ≫ q)
    (h' : j ≫ p = (((i₀ ≫ 𝟙 A) ≫ (r₀ ≫ 𝟙 Y)) ≫ k') ≫ q')
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayProjectiveCompositionNatIso w j p k' q' (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hp hq' hr h' E hE =
      lerayProjectiveCompositionNatIso w j p k q (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hp hq hr h E hE ≪≫
        (Functor.associator E (lerayShriekAb (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y)) (lerayShriekAb k q)).symm ≪≫
        lerayIndependentNatIso w k q k' q' hq hq' hk (E ⋙ lerayShriekAb (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y))
          (lerayLevelDiagram_comp_shriek (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) E hE) ≪≫
        Functor.associator E (lerayShriekAb (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y)) (lerayShriekAb k' q') := by
  have hE₀ := lerayLevelDiagram_comp_shriek i₀ r₀ E hE
  have hit' : (i₀ ≫ 𝟙 A) ≫ t = u := by rw [Category.comp_id, hit]
  have hub : u ≫ (c ≫ α) = ((i₀ ≫ 𝟙 A) ≫ (r₀ ≫ 𝟙 Y)) ≫ k := by
    rw [← hit, Category.assoc, reassoc_of% Ht.w, Hα.w]; simp
  have hub' : u ≫ (c ≫ β) = ((i₀ ≫ 𝟙 A) ≫ (r₀ ≫ 𝟙 Y)) ≫ k' := by
    rw [← hit, Category.assoc, reassoc_of% Ht.w, Hβ.w]; simp
  have hac' : a ≫ p = (c ≫ β) ≫ q' := by rw [hac, Category.assoc, hαβ, Category.assoc]
  have Hv : IsPullback t (r₀ ≫ 𝟙 Y) (c ≫ α) k := Ht.paste_vert Hα
  have Hv' : IsPullback t (r₀ ≫ 𝟙 Y) (c ≫ β) k' := Ht.paste_vert Hβ
  have Hc : IsPullback (𝟙 A ≫ t) r₀ c (𝟙 Y ≫ uW) := by simpa only [Category.id_comp] using Ht
  have Hτ : IsPullback (𝟙 A) r₀ r₀ (𝟙 Y) := IsPullback.id_horiz r₀
  have cr := cTr.lerayProjectiveCompositionNatIso_corner w j p k q (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hp hq hr h
    u a (c ≫ α) hu hub hac Hu ha hcα t Hv hit' E hE
  have cr' := cTr.lerayProjectiveCompositionNatIso_corner w j p k' q' (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hp hq' hr h'
    u a (c ≫ β) hu hub' hac' Hu ha hcβ t Hv' hit' E hE
  have gr := grid_abs E (lerayShriekAb i₀ r₀) (lerayShriekAb (𝟙 Y) (𝟙 Y))
    (lerayShriekAb (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y)) (lerayShriekAb (𝟙 Y ≫ uW) (α ≫ q)) (lerayShriekAb k q)
    (by rw [L5.shriekAb_congr₂ (Category.assoc i₀ (𝟙 A) t) (Category.assoc c α q)])
    (lerayThroughOpenIso t (r₀ ≫ 𝟙 Y) (c ≫ α) hcα k Hv (i₀ ≫ 𝟙 A) q E hE)
    (lerayThroughOpenIso (𝟙 A ≫ t) r₀ c hc (𝟙 Y ≫ uW) Hc i₀ (α ≫ q) E hE)
    (lerayThroughOpenIso uW (𝟙 Y) α hα k Hα (𝟙 Y) q (E ⋙ lerayShriekAb i₀ r₀) hE₀)
    (lerayThroughOpenIso (𝟙 A) r₀ r₀ hr₀ (𝟙 Y) Hτ i₀ (𝟙 Y) E hE)
    (fun x ↦ L5.lerayThroughOpenIso_grid i₀ (𝟙 A) t r₀ r₀ hr₀ c hc (𝟙 Y) uW (𝟙 Y) α hα hcα k q
      Ht Hτ Hα Hc Hv E hE hE₀ x)
  have gr' := grid_abs E (lerayShriekAb i₀ r₀) (lerayShriekAb (𝟙 Y) (𝟙 Y))
    (lerayShriekAb (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y)) (lerayShriekAb (𝟙 Y ≫ uW) (β ≫ q')) (lerayShriekAb k' q')
    (by rw [L5.shriekAb_congr₂ (Category.assoc i₀ (𝟙 A) t) (Category.assoc c β q')])
    (lerayThroughOpenIso t (r₀ ≫ 𝟙 Y) (c ≫ β) hcβ k' Hv' (i₀ ≫ 𝟙 A) q' E hE)
    (lerayThroughOpenIso (𝟙 A ≫ t) r₀ c hc (𝟙 Y ≫ uW) Hc i₀ (β ≫ q') E hE)
    (lerayThroughOpenIso uW (𝟙 Y) β hβ k' Hβ (𝟙 Y) q' (E ⋙ lerayShriekAb i₀ r₀) hE₀)
    (lerayThroughOpenIso (𝟙 A) r₀ r₀ hr₀ (𝟙 Y) Hτ i₀ (𝟙 Y) E hE)
    (fun x ↦ L5.lerayThroughOpenIso_grid i₀ (𝟙 A) t r₀ r₀ hr₀ c hc (𝟙 Y) uW (𝟙 Y) β hβ hcβ k' q'
      Ht Hτ Hβ Hc Hv' E hE hE₀ x)
  have dk := lerayDominatedNatIso_eq_through uW α hα k Hα q (E ⋙ lerayShriekAb i₀ r₀) hE₀
  have dk' := lerayDominatedNatIso_eq_through uW β hβ k' Hβ q' (E ⋙ lerayShriekAb i₀ r₀) hE₀
  have hX := through_congr_q (𝟙 A ≫ t) r₀ c hc (𝟙 Y ≫ uW) Hc i₀ (α ≫ q) (β ≫ q') hαβ E hE
  have i₀d := lerayIndependentNatIso_eq_of_dominating w k q k' q' hq hq' hk uW α β hα hβ hαβ Hα Hβ gW
    (E ⋙ lerayShriekAb i₀ r₀) hE₀
  have nat := lerayIndependentNatIso_natural w k q k' q' hq hq' hk
    (E ⋙ lerayShriekAb (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y)) (E ⋙ lerayShriekAb i₀ r₀)
    (lerayLevelDiagram_comp_shriek (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) E hE) hE₀
    ((lerayThroughOpenIso (𝟙 A) r₀ r₀ hr₀ (𝟙 Y) Hτ i₀ (𝟙 Y) E hE) ≪≫
      (Functor.associator E (lerayShriekAb i₀ r₀) (lerayShriekAb (𝟙 Y) (𝟙 Y))).symm ≪≫
      Functor.isoWhiskerLeft (E ⋙ lerayShriekAb i₀ r₀)
        (Functor.isoWhiskerRight (shriekIdPlus Y) (derivedPush (𝟙 Y)) ≪≫ Functor.leftUnitor _ ≪≫
          pushIdPlus Y) ≪≫ Functor.rightUnitor (E ⋙ lerayShriekAb i₀ r₀)).hom
  exact ck_abs E (lerayShriekAb (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y)) (lerayShriekAb i₀ r₀) (lerayShriekAb (𝟙 Y) (𝟙 Y))
    (lerayShriekAb k q) (lerayShriekAb k' q') (lerayShriekAb j p) (lerayShriekAb u (a ≫ p))
    (lerayShriekAb ((i₀ ≫ 𝟙 A) ≫ t) ((c ≫ α) ≫ q)) (lerayShriekAb ((i₀ ≫ 𝟙 A) ≫ t) ((c ≫ β) ≫ q'))
    (E ⋙ lerayShriekAb (i₀ ≫ 𝟙 A ≫ t) (c ≫ α ≫ q)) (E ⋙ lerayShriekAb (i₀ ≫ 𝟙 A ≫ t) (c ≫ β ≫ q'))
    (lerayShriekAb (𝟙 Y ≫ uW) (α ≫ q)) (lerayShriekAb (𝟙 Y ≫ uW) (β ≫ q'))
    (lerayShriekAb uW (α ≫ q)) (lerayShriekAb uW (β ≫ q'))
    (lerayDominatedNatIso j p a ha u Hu E hE)
    (lerayThroughOpenIso (𝟙 A ≫ t) r₀ c hc (𝟙 Y ≫ uW) Hc i₀ (α ≫ q) E hE)
    (lerayThroughOpenIso (𝟙 A ≫ t) r₀ c hc (𝟙 Y ≫ uW) Hc i₀ (β ≫ q') E hE)
    (lerayThroughOpenIso (𝟙 A) r₀ r₀ hr₀ (𝟙 Y) Hτ i₀ (𝟙 Y) E hE)
    (Functor.isoWhiskerRight (shriekIdPlus Y) (derivedPush (𝟙 Y)) ≪≫ Functor.leftUnitor _ ≪≫ pushIdPlus Y)
    (lerayDominatedNatIso k q α hα uW Hα (E ⋙ lerayShriekAb i₀ r₀) hE₀)
    (lerayDominatedNatIso k' q' β hβ uW Hβ (E ⋙ lerayShriekAb i₀ r₀) hE₀)
    (lerayThroughOpenIso uW (𝟙 Y) α hα k Hα (𝟙 Y) q (E ⋙ lerayShriekAb i₀ r₀) hE₀)
    (lerayThroughOpenIso uW (𝟙 Y) β hβ k' Hβ (𝟙 Y) q' (E ⋙ lerayShriekAb i₀ r₀) hE₀)
    (lerayIndependentNatIso w k q k' q' hq hq' hk (E ⋙ lerayShriekAb i₀ r₀) hE₀)
    (lerayIndependentNatIso w k q k' q' hq hq' hk (E ⋙ lerayShriekAb (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y))
      (lerayLevelDiagram_comp_shriek (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) E hE))
    (lerayProjectiveCompositionNatIso w j p k q (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hp hq hr h E hE)
    (lerayProjectiveCompositionNatIso w j p k' q' (i₀ ≫ 𝟙 A) (r₀ ≫ 𝟙 Y) hp hq' hr h' E hE)
    (lerayThroughOpenIso t (r₀ ≫ 𝟙 Y) (c ≫ α) hcα k Hv (i₀ ≫ 𝟙 A) q E hE)
    (lerayThroughOpenIso t (r₀ ≫ 𝟙 Y) (c ≫ β) hcβ k' Hv' (i₀ ≫ 𝟙 A) q' E hE)
    _ _ _ _ _ _ _ _ _ cr cr' gr gr' dk dk' hX i₀d nat

end WeilConjectures.Etale.cKa
end

end
