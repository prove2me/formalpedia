-- Prove2me | solution 1 for GlobalTheory.FormPoly.lam_ev_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:39:07.296697+00:00
-- url     : https://prove2.me/submissions/3535812f-2c25-4e77-91f1-a4af3dd86094

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_7c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLbHermitian
import Definitions.hex_fd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolarisationFormIntPolynomialBundles
import Theorems.hex_c4.hex_c2.Thm_GlobalTheory_FormPoly_poly_induction
import Theorems.hex_fd.hex_31.Thm_GlobalTheory_FormPoly_ev_neg
import Theorems.hex_da.hex_59.Thm_GlobalTheory_FormPoly_ev_mul
import Theorems.hex_50.hex_87.Thm_GlobalTheory_FormPoly_ev_X
import Theorems.hex_33.hex_94.Thm_GlobalTheory_FormPoly_lam_inv_left
import Theorems.hex_e4.hex_e8.Thm_GlobalTheory_FormPoly_lam_inv_right
import Theorems.hex_3c.hex_22.Thm_GlobalTheory_CechPic_lam_mul_left
import Theorems.hex_58.hex_17.Thm_GlobalTheory_HermTensorLB_lam_mul_right
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.FormPoly
open GlobalTheory.CechPic Polynomial
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
variable {L : LB A.left} (hL : L.IsLB) (hΘ : ∃ t : LB.Gen (Theta A L), t.IsGen)
include hΘ
namespace GlobalTheory.FormPoly
theorem _root_.solution {s : A ⟶ A} {ev : ℤ[X] → (A ⟶ A)} (h1 : ev 1 = 𝟙 A)
    (hadd : ∀ F G, ev (F + G) = ev F * ev G) (hX : ∀ F, ev (X * F) = ev F ≫ s) {T : Over S}
    (hs : ∀ x y : T ⟶ A, lam (cls L hL) (x ≫ s) y = lam (cls L hL) x (y ≫ s)) (F : ℤ[X]) :
    ∀ x y : T ⟶ A, lam (cls L hL) (x ≫ ev F) y = lam (cls L hL) x (y ≫ ev F) := by
  have hcomm : ∀ G : ℤ[X], s ≫ ev G = ev G ≫ s := by
    intro G
    have e := ev_mul h1 hadd hX X G
    rw [ev_X h1 hX, hX] at e
    exact e.symm
  refine poly_induction (p := fun F => ∀ x y : T ⟶ A,
    lam (cls L hL) (x ≫ ev F) y = lam (cls L hL) x (y ≫ ev F)) ?_ ?_ ?_ ?_ F
  · intro x y; simp only [h1, Category.comp_id]
  · intro F G hF hG x y
    rw [hadd, MonObj.comp_mul, MonObj.comp_mul, lam_mul_left hL hΘ,
      GlobalTheory.HermTensorLB.lam_mul_right hL hΘ, hF, hG]
  · intro F hF x y
    rw [ev_neg hadd, GrpObj.comp_inv, GrpObj.comp_inv, lam_inv_left hL hΘ, lam_inv_right hL hΘ, hF]
  · intro F hF x y
    rw [hX, ← Category.assoc, hs, hF, Category.assoc, ← hcomm F]
end GlobalTheory.FormPoly
