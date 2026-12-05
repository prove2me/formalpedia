-- Prove2me | solution 1 for WeilConjectures.Etale.cT.lerayProjectiveCompositionNatIso_tower
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:49:43.404154+00:00
-- url     : https://prove2.me/submissions/08804651-82b1-4f11-897b-6a85fd464e70

import Mathlib
import Definitions.hex_28.hex_c5.Def_WeilConjectures_Etale_LerayModelTower_RecOn
import Theorems.hex_d3.hex_de.Thm_WeilConjectures_TraceFormula_ModEll_PNHc_locallyProjective_of_closed
import Theorems.hex_cb.hex_f7.Thm_WeilConjectures_Etale_L5_lerayThroughOpenIso_grid
import Theorems.hex_58.hex_35.Thm_WeilConjectures_Etale_cTr_lerayProjectiveCompositionNatIso_corner
import Theorems.hex_3e.hex_4c.Thm_WeilConjectures_Etale_lerayDominatedNatIso_id

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.cT.lerayProjectiveCompositionNatIso_tower`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.ProjLine WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

theorem locallyProjective_of_isClosedImmersion (K : Type) [Field K] {X V : Scheme.{0}}
    (g : V ⟶ Spec (.of K)) [LocallyOfFiniteType g] (i : X ⟶ V) [IsClosedImmersion i] :
    LocallyProjective K i := by
  have h := ModEll.PNHc.locallyProjective_of_closed K g 0
    (i ≫ inv (pullback.snd (ProjSpace.π K 0) g))
  rwa [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h

end WeilConjectures.TraceFormula.Glue
end

end

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveCompositionNatIso)

namespace WeilConjectures.Etale.cT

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

private theorem tower_abs {𝒟 𝒳 𝒴₁ 𝒴₂ 𝒮 : Type*} [Category* 𝒟] [Category* 𝒳] [Category* 𝒴₁] [Category* 𝒴₂]
    [Category* 𝒮] (E : 𝒟 ⥤ 𝒳) (L₁ : 𝒳 ⥤ 𝒴₁) (L₂ : 𝒴₁ ⥤ 𝒴₂) (L₁₂ L₁₂' : 𝒳 ⥤ 𝒴₂) (M M' N : 𝒴₁ ⥤ 𝒮)
    (K : 𝒴₂ ⥤ 𝒮) {F₀ G₀ GA GC : 𝒟 ⥤ 𝒮} (d : F₀ ≅ G₀) (eA : G₀ = GA) (eC : G₀ = GC) (eG : GC = GA)
    (ThA : GA ≅ E ⋙ L₁ ⋙ N) (eA' : E ⋙ L₁ ⋙ N = E ⋙ L₁ ⋙ M) (eB0 : (E ⋙ L₁) ⋙ M' = (E ⋙ L₁) ⋙ M)
    (eB1 : (E ⋙ L₁) ⋙ M' = (E ⋙ L₁) ⋙ N) (ThB : (E ⋙ L₁) ⋙ N ≅ (E ⋙ L₁) ⋙ L₂ ⋙ K)
    (ThD : E ⋙ L₁₂ ≅ E ⋙ L₁ ⋙ L₂) (eD0 : E ⋙ L₁₂' = E ⋙ L₁₂) (eD1 : E ⋙ L₁₂' = E ⋙ L₁₂) :
    (d ≪≫ eqToIso eA ≪≫ ThA ≪≫ eqToIso eA') ≪≫ (Functor.associator E L₁ M).symm ≪≫
        (eqToIso eB0).symm ≪≫ eqToIso eB1 ≪≫ ThB =
      (d ≪≫ eqToIso eC ≪≫ eqToIso eG ≪≫ ThA ≪≫ (Functor.associator E L₁ N).symm ≪≫ ThB ≪≫
          (Functor.associator (E ⋙ L₁) L₂ K).symm ≪≫
          Functor.isoWhiskerRight (Functor.associator E L₁ L₂ ≪≫ ThD.symm) K ≪≫ Functor.associator E L₁₂ K) ≪≫
        (Functor.associator E L₁₂ K).symm ≪≫
        Functor.isoWhiskerRight (((eqToIso eD0).symm ≪≫ eqToIso eD1 ≪≫ ThD) ≪≫
          (Functor.associator E L₁ L₂).symm) K ≪≫
        Functor.associator (E ⋙ L₁) L₂ K := by
  ext x
  simp

private lemma through_congr_k {K : Type} [Field K] [PerfectField K]
    {X T P Q Y S : Scheme.{0}} (t : T ⟶ P) [IsOpenImmersion t] (s : T ⟶ Y)
    (b : P ⟶ Q) [IsProper b] (hb : LocallyProjective K b) (k k' : Y ⟶ Q) [IsOpenImmersion k]
    [IsOpenImmersion k'] (e : k = k') (H : IsPullback t s b k) (H' : IsPullback t s b k')
    (v : X ⟶ T) [IsOpenImmersion v] (q : Q ⟶ S) {D : Type*} [Category* D]
    (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE : LerayLevelDiagram E) :
    lerayThroughOpenIso t s b hb k H v q E hE =
      lerayThroughOpenIso t s b hb k' H' v q E hE ≪≫ eqToIso (by subst e; rfl) := by
  subst e
  rw [eqToIso_refl, Iso.trans_refl]

/-- Cocycle condition for the canonical models of a model tower -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y₁ Y₂ S P M₃ A₁ A₂ A₁₂ : Scheme.{0}} (w : S ⟶ Spec (.of K)) (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ S) [IsProper p] (i₃ : Y₂ ⟶ M₃) [IsOpenImmersion i₃] (r₃ : M₃ ⟶ S) [IsProper r₃]
    (f₁ : X ⟶ Y₁) (f₂ : Y₁ ⟶ Y₂) (Tw : LerayModelTower w j p i₃ r₃ f₁ f₂)
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (r₃ ≫ w)]
    [LocallyOfFiniteType ((Tw.b₂ ≫ r₃) ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y₁]
    (hp : LocallyProjective K p) (hr₃ : LocallyProjective K r₃)
    (v₁ : X ⟶ A₁) [IsOpenImmersion v₁] [QuasiCompact v₁] (s₁ : A₁ ⟶ Y₁) [IsProper s₁]
    (v₂ : Y₁ ⟶ A₂) [IsOpenImmersion v₂] [QuasiCompact v₂] (s₂ : A₂ ⟶ Y₂) [IsProper s₂]
    (v₁₂ : X ⟶ A₁₂) [IsOpenImmersion v₁₂] [QuasiCompact v₁₂] (s₁₂ : A₁₂ ⟶ Y₂) [IsProper s₁₂]
    (hs₁ : LocallyProjective K s₁) (hs₂ : LocallyProjective K s₂) (hs₁₂ : LocallyProjective K s₁₂)
    (t₂ : A₂ ⟶ Tw.T₂) [IsOpenImmersion t₂] (t₁₂ : A₁₂ ⟶ Tw.G₁.T) [IsOpenImmersion t₁₂]
    (τ : A₁ ⟶ A₁₂) [IsOpenImmersion τ] (π : A₁₂ ⟶ A₂) [IsProper π] (hπ : LocallyProjective K π)
    (H₂ : IsPullback t₂ s₂ Tw.b₂ i₃) (Hπ : IsPullback t₁₂ π Tw.G₁.b t₂) (Hτ : IsPullback τ s₁ π v₂)
    (H₁₂ : IsPullback t₁₂ s₁₂ (Tw.G₁.b ≫ Tw.b₂) i₃) (H₁ : IsPullback (τ ≫ t₁₂) s₁ Tw.G₁.b Tw.u₂)
    (hf₁ : v₁ ≫ s₁ = f₁) (hf₂ : v₂ ≫ s₂ = f₂) (hπs : π ≫ s₂ = s₁₂) (hv₂ : v₂ ≫ t₂ = Tw.u₂) (hv₁ : v₁ ≫ τ ≫ t₁₂ = Tw.G₁.u) (hv₁τ : v₁ ≫ τ = v₁₂)
    (hA : j ≫ p = ((v₁ ≫ s₁) ≫ Tw.u₂) ≫ (Tw.b₂ ≫ r₃))
    (hB : Tw.u₂ ≫ (Tw.b₂ ≫ r₃) = ((v₂ ≫ s₂) ≫ i₃) ≫ r₃)
    (hC : j ≫ p = ((v₁₂ ≫ s₁₂) ≫ i₃) ≫ r₃)
    (hD : v₁₂ ≫ s₁₂ = ((v₁ ≫ s₁) ≫ v₂) ≫ s₂)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) (hE' : LerayLevelDiagram (E ⋙ lerayShriekAb v₁ s₁)) :
    lerayProjectiveCompositionNatIso w j p Tw.u₂ (Tw.b₂ ≫ r₃) v₁ s₁ hp Tw.b₂r₃Projective hs₁ hA E hE ≪≫
        (Functor.associator E (lerayShriekAb v₁ s₁) (lerayShriekAb Tw.u₂ (Tw.b₂ ≫ r₃))).symm ≪≫
        lerayProjectiveCompositionNatIso w Tw.u₂ (Tw.b₂ ≫ r₃) i₃ r₃ v₂ s₂ Tw.b₂r₃Projective hr₃ hs₂ hB
          (E ⋙ lerayShriekAb v₁ s₁) hE' =
      lerayProjectiveCompositionNatIso w j p i₃ r₃ v₁₂ s₁₂ hp hr₃ hs₁₂ hC E hE ≪≫
        (Functor.associator E (lerayShriekAb v₁₂ s₁₂) (lerayShriekAb i₃ r₃)).symm ≪≫
        Functor.isoWhiskerRight
          (lerayProjectiveCompositionNatIso (i₃ ≫ (r₃ ≫ w)) v₁₂ s₁₂ v₂ s₂ v₁ s₁ hs₁₂ hs₂ hs₁ hD E hE ≪≫
            (Functor.associator E (lerayShriekAb v₁ s₁) (lerayShriekAb v₂ s₂)).symm) (lerayShriekAb i₃ r₃) ≪≫
        Functor.associator (E ⋙ lerayShriekAb v₁ s₁) (lerayShriekAb v₂ s₂) (lerayShriekAb i₃ r₃) := by
  subst hf₁ hf₂ hv₁τ hπs
  have h1₂ : LocallyProjective K (𝟙 Tw.T₂) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K ((Tw.b₂ ≫ r₃) ≫ w) (𝟙 Tw.T₂)
  have : LocallyOfFiniteType (π ≫ s₂ ≫ (i₃ ≫ (r₃ ≫ w))) := inferInstance
  have h1₁₂ : LocallyProjective K (𝟙 A₁₂) :=
    WeilConjectures.TraceFormula.Glue.locallyProjective_of_isClosedImmersion K ((π ≫ s₂) ≫ (i₃ ≫ (r₃ ≫ w)))
      (𝟙 A₁₂)
  have HB : IsPullback Tw.u₂ (𝟙 Y₁) (𝟙 Tw.T₂) Tw.u₂ := IsPullback.of_vert_isIso ⟨by simp⟩
  have HD : IsPullback (v₁ ≫ τ) (𝟙 X) (𝟙 A₁₂) (v₁ ≫ τ) := IsPullback.of_vert_isIso ⟨by simp⟩
  rw [cTr.lerayProjectiveCompositionNatIso_corner w j p Tw.u₂ (Tw.b₂ ≫ r₃) v₁ s₁ hp Tw.b₂r₃Projective hs₁ hA
      Tw.G₁.u Tw.G₁.a Tw.G₁.b Tw.G₁.left Tw.G₁.right Tw.G₁.overBase Tw.G₁.leftSquare Tw.G₁.leftProjective
      Tw.G₁.rightProjective (τ ≫ t₁₂) H₁ hv₁ E hE]
  rw [cTr.lerayProjectiveCompositionNatIso_corner w Tw.u₂ (Tw.b₂ ≫ r₃) i₃ r₃ v₂ s₂ Tw.b₂r₃Projective hr₃ hs₂ hB
      Tw.u₂ (𝟙 _) Tw.b₂ (Category.comp_id _) Tw.right₂ (Category.id_comp _) HB h1₂ Tw.b₂Projective t₂ H₂ hv₂
      (E ⋙ lerayShriekAb v₁ s₁) hE']
  rw [cTr.lerayProjectiveCompositionNatIso_corner w j p i₃ r₃ (v₁ ≫ τ) (π ≫ s₂) hp hr₃ hs₁₂ hC
      Tw.G₁.u Tw.G₁.a (Tw.G₁.b ≫ Tw.b₂) Tw.G₁.left (by rw [← Category.assoc, Tw.G₁.right]; simp [Tw.right₂, reassoc_of% Hτ.w])
      (by rw [Tw.G₁.overBase]; simp) Tw.G₁.leftSquare Tw.G₁.leftProjective Tw.βb₂Projective t₁₂ H₁₂
      (by rw [Category.assoc]; exact hv₁) E hE]
  rw [cTr.lerayProjectiveCompositionNatIso_corner (i₃ ≫ (r₃ ≫ w)) (v₁ ≫ τ) (π ≫ s₂) v₂ s₂ v₁ s₁ hs₁₂ hs₂ hs₁ hD
      (v₁ ≫ τ) (𝟙 _) π (Category.comp_id _) (by rw [Category.assoc, Hτ.w, ← Category.assoc])
      (Category.id_comp _) HD h1₁₂ hπ τ Hτ rfl E hE]
  rw [lerayDominatedNatIso_id, lerayDominatedNatIso_id]
  have Hc : IsPullback (τ ≫ t₁₂) s₁ Tw.G₁.b (v₂ ≫ t₂) := by rw [hv₂]; exact H₁
  rw [through_congr_k (τ ≫ t₁₂) s₁ Tw.G₁.b Tw.G₁.rightProjective Tw.u₂ (v₂ ≫ t₂) hv₂.symm H₁ Hc v₁ (Tw.b₂ ≫ r₃)
    E hE]
  rw [grid_abs E (lerayShriekAb v₁ s₁) (lerayShriekAb v₂ s₂) (lerayShriekAb (v₁ ≫ τ) (π ≫ s₂))
    (lerayShriekAb (v₂ ≫ t₂) (Tw.b₂ ≫ r₃)) (lerayShriekAb i₃ r₃)
    (by rw [L5.shriekAb_congr₂ (Category.assoc v₁ τ t₁₂) (Category.assoc Tw.G₁.b Tw.b₂ r₃)])
    (lerayThroughOpenIso t₁₂ (π ≫ s₂) (Tw.G₁.b ≫ Tw.b₂) Tw.βb₂Projective i₃ H₁₂ (v₁ ≫ τ) r₃ E hE)
    (lerayThroughOpenIso (τ ≫ t₁₂) s₁ Tw.G₁.b Tw.G₁.rightProjective (v₂ ≫ t₂) Hc v₁ (Tw.b₂ ≫ r₃) E hE)
    (lerayThroughOpenIso t₂ s₂ Tw.b₂ Tw.b₂Projective i₃ H₂ v₂ r₃ (E ⋙ lerayShriekAb v₁ s₁) hE')
    (lerayThroughOpenIso τ s₁ π hπ v₂ Hτ v₁ s₂ E hE)
    (fun x ↦ L5.lerayThroughOpenIso_grid v₁ τ t₁₂ s₁ π hπ Tw.G₁.b Tw.G₁.rightProjective v₂ t₂ s₂ Tw.b₂
      Tw.b₂Projective Tw.βb₂Projective i₃ r₃ Hπ Hτ H₂ Hc H₁₂ E hE hE' x)]
  exact tower_abs E (lerayShriekAb v₁ s₁) (lerayShriekAb v₂ s₂) _ _ _ _ _ (lerayShriekAb i₃ r₃) _ _ _ _ _ _ _ _ _ _ _
    _

end WeilConjectures.Etale.cT
end

end
