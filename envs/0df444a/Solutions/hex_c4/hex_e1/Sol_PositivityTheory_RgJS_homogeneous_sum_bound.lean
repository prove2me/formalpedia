-- Prove2me | solution 1 for PositivityTheory.RgJS.homogeneous_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:51:12.295943+00:00
-- url     : https://prove2.me/submissions/1ccac193-6c88-4f97-a36b-0551ad22e20b

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_d2.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_PolynomialGeometricSums_HomogeneousSumBound
import Theorems.hex_47.hex_67.Thm_PositivityTheory_RgJS_HomogeneousSumBound_jt_le
import Theorems.hex_95.hex_20.Thm_PositivityTheory_RgJS_HomogeneousSumBound_summable_pi
import Theorems.hex_c6.hex_75.Thm_PositivityTheory_RgJS_HomogeneousSumBound_summable_poly_geom
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgJS
open HomogeneousSumBound
namespace PositivityTheory.RgJS
theorem _root_.solution : HGen → SumBd := by
  intro hG m m' A B ρ hA hB hρ hρAB
  refine ⟨?_, fun α hα l => jt_le hG α A hA hα l⟩
  have hr0 : 0 ≤ ρ * A * B := by positivity
  have hMA0 : 0 ≤ max A A⁻¹ := le_trans hA.le (le_max_left _ _)
  have hMB0 : 0 ≤ max B B⁻¹ := le_trans hB.le (le_max_left _ _)
  have hg0 : ∀ k : ℕ, 0 ≤ ((k + m' + 1 : ℕ) : ℝ) ^ (m + m') * (ρ * A * B) ^ k *
      (max A A⁻¹ ^ m' * max B B⁻¹ ^ m') := fun k => by positivity
  have hgs : Summable fun k : ℕ => ((k + m' + 1 : ℕ) : ℝ) ^ (m + m') * (ρ * A * B) ^ k *
      (max A A⁻¹ ^ m' * max B B⁻¹ ^ m') := (summable_poly_geom m' (m + m') _ hr0 hρAB).mul_right _
  have hall := (summable_pi _ hg0 hgs m').mul_left (((m'.factorial : ℝ)) * (m'.factorial : ℝ))
  refine (hall.comp_injective Subtype.val_injective).congr fun l => ?_
  have key : ∀ j, ((l.1 j + m' + 1 : ℕ) : ℝ) ^ (m + m') * (ρ * A * B) ^ l.1 j *
      (max A A⁻¹ ^ m' * max B B⁻¹ ^ m') =
      (((l.1 j + m' + 1 : ℕ) : ℝ) ^ m * A ^ l.1 j * max A A⁻¹ ^ m') *
        (((l.1 j + m' + 1 : ℕ) : ℝ) ^ m' * B ^ l.1 j * max B B⁻¹ ^ m') * ρ ^ l.1 j := fun j => by
    rw [pow_add, mul_pow, mul_pow]; ring
  simp only [Function.comp_apply, cjt]
  rw [Finset.prod_congr rfl fun j _ => key j, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring
end PositivityTheory.RgJS
