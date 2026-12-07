-- Prove2me | solution 1 for WeilConjectures.Etale.lerayTwoStepTopRead_kappa
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:23.99509+00:00
-- url     : https://prove2.me/submissions/a3fabf1c-949a-4daf-859c-4e27affc0595

import Mathlib
import Definitions.hex_be.hex_da.Def_WeilConjectures_Etale_LerayTwoStepTopReadKappaDefs
import Theorems.hex_6d.hex_e7.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_crossNat
import Theorems.hex_37.hex_cb.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_crossNatural
import Theorems.hex_ce.hex_79.Thm_WeilConjectures_Homological_topKappa_homology

attribute [local instance] WeilConjectures.Etale.tkShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayTwoStepTopRead_kappa`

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
open WeilConjectures.PoincareDuality.TraceFK (topTruncationNatIso lerayShriekAb lerayShriekTopReadNatIso LerayLevelDiagram lerayProjectiveEdgeNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma hp_index {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] {n m : ℤ} (hnm : n = m)
    {A B : DerivedCategory.Plus 𝒜} (f : A ⟶ B) :
    (Hp 𝒜 m).map f = eqToHom (by rw [hnm]) ≫ (Hp 𝒜 n).map f ≫ eqToHom (by rw [hnm]) := by
  subst hnm
  simp

private theorem kappa_abs {𝒴 𝒮 : Type*} [Category* 𝒴] [Category* 𝒮] (C1 : 𝒴 ⥤ 𝒮)
    {y₂ y₂' y₀ y₀' y₁ y₁' : 𝒴} {a₀ b₀ : 𝒮}
    (ed : a₀ ⟶ C1.obj y₂) (ed0 : b₀ ⟶ C1.obj y₂') (cs : a₀ ⟶ b₀)
    (hirE : y₂ ⟶ y₂') (hir : y₀ ⟶ y₀') (eY : y₂ = y₀) (eY' : y₂' = y₀')
    (hhir : hirE = eqToHom eY ≫ hir ≫ eqToHom eY'.symm)
    (tri : y₀ ⟶ y₁) (tri0 : y₀' ⟶ y₁') (s1 : y₁ ⟶ y₁') (s1i : y₁' ⟶ y₁) (hs1 : s1 ≫ s1i = 𝟙 _)
    (N2 : tri ≫ s1 = hir ≫ tri0) (N1 : ed ≫ C1.map hirE = cs ≫ ed0) :
    ed ≫ C1.map (eqToHom eY ≫ tri) = cs ≫ ed0 ≫ C1.map (eqToHom eY' ≫ tri0 ≫ s1i) := by
  have htri : tri = hir ≫ tri0 ≫ s1i := by
    rw [← reassoc_of% N2, hs1, Category.comp_id]
  subst htri hhir
  subst eY eY'
  have N1' := N1
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc] at N1' ⊢
  rw [reassoc_of% N1']

set_option backward.isDefEq.respectTransparency.types false in

/-- Two-step reading in degree $n$ reduced along the truncation -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e n ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hS : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D]
    (L : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hL : LerayLevelDiagram L)
    (hLn : LerayLevelDiagram (L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)))
    [∀ x, (L.obj x).IsLE (n : ℤ)] [∀ x, ((L ⋙ pullPlus (shriek i)).obj x).IsLE (n : ℤ)]
    [∀ x, ((lerayShriekAb i r).obj (L.obj x)).IsLE ((n + 2 * e : ℕ) : ℤ)]
    [∀ x, ((L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)).obj x).IsLE (n : ℤ)]
    [∀ x, (((L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)) ⋙ pullPlus (shriek i)).obj x).IsLE (n : ℤ)]
    [∀ x, ((lerayShriekAb i r).obj ((L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)).obj x)).IsLE ((n + 2 * e : ℕ) : ℤ)]
    (t₁ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj (L.obj x)) = 0)
    (t₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i r).obj (L.obj x))) = 0)
    (t₃ : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)).obj x)) = 0)
    (t₄ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)).obj x))) = 0)
    (x : D) :
    (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (n + 2 * e) ℓ hd hS L hL t₂).hom.app x ≫
        (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map
          (eqToHom (by push_cast; rfl) ≫ (lerayShriekTopReadNatIso i r hr e ℓ he hY L n t₁).hom.app x) =
      (Hp _ (((n + 2 * e : ℕ) : ℤ) + 2 * (d : ℤ))).map ((lerayShriekAb j p).map
          ((DerivedCategory.Plus.TStructure.t.truncGEπ (n : ℤ)).app (L.obj x) ≫
            (topTruncationNatIso L (n : ℤ)).hom.app x)) ≫
        (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (n + 2 * e) ℓ hd hS
          (L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)) hLn t₄).hom.app x ≫
        (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map
          (eqToHom (by push_cast; rfl) ≫
            (lerayShriekTopReadNatIso i r hr e ℓ he hY (L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)) n t₃).hom.app x ≫
            (Hp _ (2 * (e : ℤ))).map ((derivedPush r).map ((Sp _ 0).map ((shriek i).map
              ((sH (n : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app ((Hp _ (n : ℤ)).obj (L.obj x))))))) := by
  let κ : L.obj x ⟶ (L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)).obj x :=
    (DerivedCategory.Plus.TStructure.t.truncGEπ (n : ℤ)).app (L.obj x) ≫ (topTruncationNatIso L (n : ℤ)).hom.app x
  have kh := topKappa_homology L (n : ℤ) x
  have hk0 : (Hp _ (n : ℤ)).map κ =
      (sH (n : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).inv.app ((Hp _ (n : ℤ)).obj (L.obj x)) := by
    rw [← cancel_mono ((sH (n : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app _), Iso.inv_hom_id_app]
    exact kh
  have N1 := lerayProjectiveEdgeNatIso_crossNat w j p k q i r hp hq hr h d (n + 2 * e) ℓ hd hS L hL
    (L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)) hLn t₂ t₄ κ
  have N2 := lerayShriekTopReadNatIso_crossNatural i r hr e ℓ he hY L (L ⋙ Hp _ (n : ℤ) ⋙ Sp _ (n : ℤ)) n
    t₁ t₃ x x κ
  have hs1 : (Hp _ (2 * (e : ℤ))).map ((derivedPush r).map ((Sp _ 0).map ((shriek i).map
        ((Hp _ (n : ℤ)).map κ)))) ≫
      (Hp _ (2 * (e : ℤ))).map ((derivedPush r).map ((Sp _ 0).map ((shriek i).map
        ((sH (n : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app ((Hp _ (n : ℤ)).obj (L.obj x)))))) = 𝟙 _ := by
    rw [hk0]
    simp only [← Functor.map_comp, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  have hhir := hp_index (n := (n : ℤ) + 2 * (e : ℤ)) (m := ((n + 2 * e : ℕ) : ℤ)) (by push_cast; ring)
    ((lerayShriekAb i r).map κ)
  exact kappa_abs (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ (2 * (d : ℤ))) _ _ _ _ _ _ _ hhir _ _ _ _ hs1 N2 N1

end WeilConjectures.Etale
end

end
