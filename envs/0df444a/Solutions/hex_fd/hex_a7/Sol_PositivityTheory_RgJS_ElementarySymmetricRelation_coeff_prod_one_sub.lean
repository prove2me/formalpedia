-- Prove2me | solution 1 for PositivityTheory.RgJS.ElementarySymmetricRelation.coeff_prod_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:34:52.513989+00:00
-- url     : https://prove2.me/submissions/cf079a2f-f525-427e-b221-03737546ce78

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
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
open Finset PowerSeries
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.ElementarySymmetricRelation
variable {m : ℕ}
namespace PositivityTheory.RgJS.ElementarySymmetricRelation
theorem _root_.solution (s : Finset (Fin m)) (α : Fin m → ℂ) (b : ℕ) :
    coeff b (∏ l ∈ s, (1 - C (α l) * X : PowerSeries ℂ)) =
      (-1) ^ b * ∑ S ∈ s.powersetCard b, ∏ l ∈ S, α l := by
  have e : ∏ l ∈ s, (1 - C (α l) * X : PowerSeries ℂ) =
      ∑ t ∈ s.powerset, C (∏ l ∈ t, -α l) * X ^ t.card := by
    rw [show (∏ l ∈ s, (1 - C (α l) * X : PowerSeries ℂ)) = ∏ l ∈ s, (C (-α l) * X + 1) from
      prod_congr rfl (fun l _ => by rw [map_neg]; ring)]
    rw [prod_add]
    refine sum_congr rfl (fun t _ => ?_)
    rw [prod_const_one, mul_one, prod_mul_distrib, prod_const, ← map_prod]
  rw [e, map_sum, mul_sum]
  simp_rw [coeff_C_mul_X_pow]
  rw [← sum_filter]
  apply sum_congr
  · ext t
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, h2.symm⟩
  · intro t ht
    rw [mem_powersetCard] at ht
    rw [← ht.2, ← prod_const (-1 : ℂ), ← prod_mul_distrib]
    exact prod_congr rfl (fun _ _ => by ring)
end PositivityTheory.RgJS.ElementarySymmetricRelation
