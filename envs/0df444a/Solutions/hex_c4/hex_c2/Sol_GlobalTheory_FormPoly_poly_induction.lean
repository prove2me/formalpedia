-- Prove2me | solution 1 for GlobalTheory.FormPoly.poly_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:40:42.870927+00:00
-- url     : https://prove2.me/submissions/61e69af0-4e7b-419f-8a11-1b971bc981ed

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
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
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
namespace GlobalTheory.FormPoly
theorem _root_.solution {p : ℤ[X] → Prop} (h1 : p 1) (hadd : ∀ F G, p F → p G → p (F + G))
    (hneg : ∀ F, p F → p (-F)) (hX : ∀ F, p F → p (X * F)) (F : ℤ[X]) : p F := by
  have h0 : p 0 := by simpa using hadd 1 (-1) h1 (hneg 1 h1)
  have hC : ∀ a : ℤ, p (Polynomial.C a) := by
    intro a
    induction a using Int.induction_on with
    | zero => simpa using h0
    | succ i ih => simpa using hadd _ _ ih h1
    | pred i ih => simpa [sub_eq_add_neg] using hadd _ _ ih (hneg 1 h1)
  have hmono : ∀ (n : ℕ) (a : ℤ), p (Polynomial.monomial n a) := by
    intro n a
    induction n with
    | zero => simpa using hC a
    | succ n ih => rw [← Polynomial.X_mul_monomial]; exact hX _ ih
  induction F using Polynomial.induction_on' with
  | add F G hF hG => exact hadd _ _ hF hG
  | monomial n a => exact hmono n a
end GlobalTheory.FormPoly
