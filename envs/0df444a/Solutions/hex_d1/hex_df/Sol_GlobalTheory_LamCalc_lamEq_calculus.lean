-- Prove2me | solution 1 for GlobalTheory.LamCalc.lamEq_calculus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:49:17.463791+00:00
-- url     : https://prove2.me/submissions/24512bd9-bb4c-4ec6-9b56-6dffc8331d82

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Theorems.hex_7e.hex_ff.Thm_GlobalTheory_LamCalc_cubeLB_isLB
import Theorems.hex_e5.hex_0e.Thm_GlobalTheory_LamCalc_lbIso_cubeLB_swap
import Theorems.hex_23.hex_c4.Thm_GlobalTheory_LamCalc_lbIso_cubeLB_mul_left_of
import Theorems.hex_cd.hex_66.Thm_GlobalTheory_LamCalc_lbIso_cubeLB_mul_right_of
import Theorems.hex_79.hex_8b.Thm_GlobalTheory_LamCalc_lbIso_cubeLB_hom
import Theorems.hex_5a.hex_30.Thm_GlobalTheory_LamCalc_lbIso_of_lamEq
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_ae.hex_64.Thm_GlobalTheory_PrimNorm_lbIso_iff
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.LamCalc
open GlobalTheory.PrimNorm
namespace GlobalTheory.LamCalc
theorem _root_.solution : ∀ (S : Scheme.{0}) (X Y A B C : Over S) [GrpObj A] [IsCommMonObj A] [GrpObj B] [IsCommMonObj B] [GrpObj C] [IsCommMonObj C] (L : LB A.left) (M : LB B.left) (N : LB C.left), L.IsLB → M.IsLB → N.IsLB →
  ∀ (f₁ f₁' : X ⟶ A) (f₂ f₂' : Y ⟶ A) (g₁ g₁' : X ⟶ B) (g₂ g₂' : Y ⟶ B) (k₁ : X ⟶ C) (k₂ : Y ⟶ C),
  LamEq L f₁ f₂ L f₁ f₂ ∧ (LamEq L f₁ f₂ M g₁ g₂ → LamEq M g₁ g₂ L f₁ f₂ ∧ LamEq L f₂ f₁ M g₂ g₁ ∧ (LamEq M g₁ g₂ N k₁ k₂ → LamEq L f₁ f₂ N k₁ k₂) ∧
    (∀ (X' Y' : Over S) (a : X' ⟶ X) (b : Y' ⟶ Y), LamEq L (a ≫ f₁) (b ≫ f₂) M (a ≫ g₁) (b ≫ g₂)) ∧
    ∀ (T : Over S) (x : T ⟶ X) (y : T ⟶ Y), LBIso (cubeLB A ![x ≫ f₁, y ≫ f₂] L) (cubeLB B ![x ≫ g₁, y ≫ g₂] M)) ∧
  ((∃ t : LB.Gen (Theta A L), t.IsGen) → (∃ t : LB.Gen (Theta B M), t.IsGen) → LamEq L f₁ f₂ M g₁ g₂ → (LamEq L f₁' f₂ M g₁' g₂ → LamEq L (f₁ * f₁') f₂ M (g₁ * g₁') g₂) ∧ (LamEq L f₁ f₂' M g₁ g₂' → LamEq L f₁ (f₂ * f₂') M g₁ (g₂ * g₂'))) ∧
  ∀ ψ : A ⟶ B, IsMonHom ψ → LBIso L (M.pull ψ.left) → LamEq L f₁ f₂ M (f₁ ≫ ψ) (f₂ ≫ ψ) := by
  intro S X Y A B C _ _ _ _ _ _ L M N hL hM hN f₁ f₁' f₂ f₂' g₁ g₁' g₂ g₂' k₁ k₂
  refine ⟨(lbIso_iff hL _ _ _ _).2 rfl, fun h => ⟨LBIso.symm h, ?_, fun h' => ?_, fun X' Y' a b => ?_,
    fun T x y => lbIso_of_lamEq h x y⟩, fun hT hT' h => ⟨fun h' => ?_, fun h' => ?_⟩, fun ψ hψ h => ?_⟩
  · exact LBIso.trans (cubeLB_isLB hL _) (cubeLB_isLB hL _) (cubeLB_isLB hM _) (lbIso_cubeLB_swap hL _ _)
      (LBIso.trans (cubeLB_isLB hL _) (cubeLB_isLB hM _) (cubeLB_isLB hM _)
        (lbIso_of_lamEq h (snd Y X) (fst Y X)) (lbIso_cubeLB_swap hM _ _))
  · exact LBIso.trans (cubeLB_isLB hL _) (cubeLB_isLB hM _) (cubeLB_isLB hN _) h h'
  · have e := lbIso_of_lamEq h (fst X' Y' ≫ a) (snd X' Y' ≫ b)
    simp only [Category.assoc] at e
    exact e
  · unfold LamEq
    rw [MonObj.comp_mul, MonObj.comp_mul]
    exact lbIso_cubeLB_mul_left_of hL hM hT hT' h h'
  · unfold LamEq
    rw [MonObj.comp_mul, MonObj.comp_mul]
    exact lbIso_cubeLB_mul_right_of hL hM hT hT' h h'
  · have e := lbIso_cubeLB_hom ψ h (fst X Y ≫ f₁) (snd X Y ≫ f₂)
    simp only [Category.assoc] at e
    exact e
end GlobalTheory.LamCalc
