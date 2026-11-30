-- Prove2me | solution 1 for GlobalTheory.NormalUnique.pow_eight_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:23.359229+00:00
-- url     : https://prove2.me/submissions/8893846d-ec47-4e38-a1f2-43e56b6f35f6

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_2b.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenMain
import Definitions.hex_d5.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaLawSymplecticNormalForm
import Definitions.hex_5c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEqCexpQuadraticOfEquivalentFactors
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CharEqOfThetaCharEqMul
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_43.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HolomorphicUniformizationTangentUnimodularRiemann
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Theorems.hex_3d.hex_b4.Thm_GlobalTheory_NormalUnique_exists_symplectic
import Theorems.hex_fc.hex_42.Thm_GlobalTheory_KeyPow_chiAt_iff_thetaLaw
import Theorems.hex_c0.hex_36.Thm_GlobalTheory_SpMove_exists_theta_law
import Theorems.hex_7d.hex_60.Thm_GlobalTheory_SpMove_thetaChar_half
import Theorems.hex_3a.hex_47.Thm_GlobalTheory_ThetaCompare_char_eq_of_thetaChar_eq_mul
import Theorems.hex_bd.hex_ef.Thm_GlobalTheory_ThetaCompare_exists_eq_half
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_7d.hex_95.Thm_GlobalTheory_entire_eq_zero_or_eq_zero_of_mul_eq_zero
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_17.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_chi_of
import Theorems.hex_77.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_jAut_isUnit
import Theorems.hex_1f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_spGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory GlobalTheory.NormalUnique
open Matrix ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
variable {g : ℕ}
namespace GlobalTheory.NormalUnique
theorem _root_.solution (hI : InversionStatement) {τ τ' : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ SiegelH (Fin g))
    (hτ' : τ' ∈ SiegelH (Fin g)) (φ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ))
    (hφ : ∀ m' n' : Fin g → ℤ, ∃ m n : Fin g → ℤ,
      φ ((fun i => (m' i : ℂ)) + τ' *ᵥ (fun i => (n' i : ℂ))) = (fun i => (m i : ℂ)) + τ *ᵥ (fun i => (n i : ℂ)))
    {a b a' b' : Fin g → ℂ} (hab : charHalf g a b) (hab' : charHalf g a' b') {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    {e : (Fin g → ℂ) → ℂ} (he : Differentiable ℂ e) (he0 : ∀ z, e z ≠ 0) (he1 : e 0 = 1)
    (h : ∀ z, c' * thetaChar τ' a' b' z = e z * (c * thetaChar τ a b (φ z))) :
    ∃ j : Matrix (Fin g) (Fin g) ℂ, (∀ z, φ z = jᵀ *ᵥ z) ∧ c ^ 8 = c' ^ 8 * j.det ^ 4 := by
  have half : ∀ {a : Fin g → ℂ}, (∀ i, a i = 0 ∨ a i = 1 / 2) → ∃ n : Fin g → ℤ, a = fun i => (n i : ℂ) / 2 :=
    fun ha => by
      obtain ⟨p, -, rfl⟩ := ThetaCompare.exists_eq_half ha
      exact ⟨p, funext fun i => by simp⟩
  have half' : ∀ {k : Fin g → ℤ}, (∀ i, k i = 0 ∨ k i = 1) → ∀ i, (k i : ℂ) / 2 = 0 ∨ (k i : ℂ) / 2 = 1 / 2 :=
    fun hk i => (hk i).imp (fun h => by simp [h]) fun h => by simp [h]
  obtain ⟨n, rfl⟩ := half hab.1
  obtain ⟨m, rfl⟩ := half hab.2
  obtain ⟨n', rfl⟩ := half hab'.1
  obtain ⟨m', rfl⟩ := half hab'.2
  obtain ⟨δ, hδ, rfl, hj⟩ := exists_symplectic hτ hτ' φ hφ (a := halfVec n) (b := halfVec m) (a' := halfVec n')
    (b' := halfVec m') (e := fun z => c / c' * e z) (he.const_mul _)
    (fun z => mul_ne_zero (div_ne_zero hc hc') (he0 z)) (fun z => by
      have := h z
      rw [SpMove.thetaChar_half, SpMove.thetaChar_half] at this
      field_simp
      linear_combination this)
  refine ⟨_, hj, ?_⟩
  obtain ⟨k, k', hk, hk', hlaw⟩ := (chiAt_iff_thetaLaw g δ).1 (chi_of hI spGen g δ hδ) n m
  obtain ⟨r, hr, H⟩ := SpMove.exists_theta_law hδ hlaw hτ
  have hu := jAut_isUnit hδ hτ
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 4 hu.ne_zero (by rw [← hr]; simp)
  let ρ : (Fin g → ℂ) → ℂ := fun z =>
    c / (c' * r) * e z * Complex.exp (-(Real.pi * Complex.I * expArg δ τ ((jAut δ τ)ᵀ *ᵥ z)))
  have hρ : Differentiable ℂ ρ := by
    simp only [ρ, expArg, dotProduct, mulVec]
    fun_prop
  have hρ0 : ρ 0 = c / (c' * r) := by simp [ρ, he1, expArg]
  have hth : ∀ z, thetaChar (spAct δ τ) (fun i => (n' i : ℂ) / 2) (fun i => (m' i : ℂ) / 2) z =
      ρ z * thetaChar (spAct δ τ) (fun i => (k i : ℂ) / 2) (fun i => (k' i : ℂ) / 2) z := fun z => by
    have h1 := H ((jAut δ τ)ᵀ *ᵥ z)
    have h2 : zAct δ τ ((jAut δ τ)ᵀ *ᵥ z) = z := by
      rw [zAct, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.transpose_one,
        Matrix.one_mulVec]
    have h3 := h z
    rw [h2] at h1
    rw [hj, SpMove.thetaChar_half τ] at h3
    rw [SpMove.thetaChar_half _ k, h1]
    simp only [ρ, Complex.exp_neg]
    have := Complex.exp_ne_zero (Real.pi * Complex.I * expArg δ τ ((jAut δ τ)ᵀ *ᵥ z))
    field_simp
    linear_combination h3
  obtain ⟨e1, e2⟩ := ThetaCompare.char_eq_of_thetaChar_eq_mul hτ' hab'.1 hab'.2 (half' hk) (half' hk') hρ
    (by rw [hρ0]; exact div_ne_zero hc (mul_ne_zero hc' hr0)) hth
  rw [e1, e2] at hth
  simp only [SpMove.thetaChar_half] at hth
  rcases entire_eq_zero_or_eq_zero_of_mul_eq_zero (fun z => ρ z - 1) _ (hρ.sub_const 1)
    (differentiable_theta hτ' (halfVec n') (halfVec m')) (fun z => by linear_combination -hth z) with h0 | h0
  · have h1 := h0 0
    rw [hρ0, sub_eq_zero, div_eq_one_iff_eq (mul_ne_zero hc' hr0)] at h1
    rw [h1, mul_pow, hr]
  · exact absurd (funext h0) (theta_ne_zero hτ' _ _)
end GlobalTheory.NormalUnique
