-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_block_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:49:06.489317+00:00
-- url     : https://prove2.me/submissions/3d300ba1-34bb-4334-ba33-a9f11d89b305

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_26.hex_ba.Def_GroundTheory_AutomorphicForms_GL2_GJLeviSupport
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_90.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaBlocks
import Theorems.hex_25.hex_70.Thm_GroundTheory_Automorphic_GodementJacquet_blockOrd_cartan
import Theorems.hex_a2.hex_03.Thm_GroundTheory_Automorphic_GodementJacquet_exists_cartan_of_coeff_ne_zero
import Theorems.hex_6e.hex_75.Thm_GroundTheory_Automorphic_GodementJacquet_cartan_apply
import Theorems.hex_b3.hex_63.Thm_GroundTheory_Automorphic_GodementJacquet_sum_fiber_bounds
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_01.hex_c5.Thm_GroundTheory_Automorphic_Parabolic_blockSize_pos
import Theorems.hex_3c.hex_4b.Thm_GroundTheory_Automorphic_Parabolic_uniformizer_ne_zero
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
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
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsSmooth σ) (hc : IsCuspidal σ) (w : W)
    {ℓ : Module.Dual ℂ W} (hℓ : ℓ ∈ smoothVectors (Representation.dual σ)) :
    ∃ N : ℕ, ∀ m : levi F n β, ℓ (σ m w) ≠ 0 → ∀ (b : Set.range β) (t : ℤ),
      (blockSize β b : ℤ) * (t + N) ≤ blockOrd F b m → ∀ i j, blockOf β i = b →
        (uniformizer F : F) ^ (-t) * ((m : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j ∈ 𝒪[F] := by
  obtain ⟨N, hN⟩ := exists_cartan_of_coeff_ne_zero hσ hc w hℓ
  refine ⟨N, fun m hm b t ht i j hi => ?_⟩
  obtain ⟨μ, c, k₁, k₂, hk₁, hk₂, hmk, hc1, hc2⟩ := hN m hm
  have hbo := blockOrd_cartan b hk₁ hk₂ hmk
  have hb := (sum_fiber_bounds hc1 hc2 hi).2
  have hpos : (0 : ℤ) < blockSize β b := by exact_mod_cast blockSize_pos β b
  have hti : t ≤ c i := by
    have : (blockSize β b : ℤ) * (t + N) ≤ (blockSize β b : ℤ) * (c i + N) := by
      rw [← hbo] at hb; linarith
    have := le_of_mul_le_mul_left this hpos
    linarith
  obtain ⟨hk₁l, hk₁i⟩ := hk₁
  obtain ⟨-, hk₂i⟩ := hk₂
  have h1 := ((mem_integralGL_iff F n).1 hk₁i).1
  have h2 := ((mem_integralGL_iff F n).1 hk₂i).1
  rw [hmk, cartan_apply, Finset.mul_sum]
  refine Subring.sum_mem _ fun l _ => ?_
  by_cases hl : β i = β l
  · have hμl : t ≤ μ l := (hti.trans_eq (hc1 i l hl)).trans (hc2 l).1
    have : (uniformizer F : F) ^ (-t) *
        ((k₁ : Matrix (Fin n) (Fin n) F) i l * (uniformizer F : F) ^ μ l *
          (k₂ : Matrix (Fin n) (Fin n) F) l j) =
        (k₁ : Matrix (Fin n) (Fin n) F) i l * (uniformizer F : F) ^ (μ l - t) *
          (k₂ : Matrix (Fin n) (Fin n) F) l j := by
      rw [zpow_sub₀ (Cartan.uniformizer_ne_zero F), div_eq_mul_inv, ← _root_.zpow_neg]
      ring
    rw [this]
    refine Subring.mul_mem _ (Subring.mul_mem _ (h1 i l) ?_) (h2 l j)
    rw [← Int.toNat_of_nonneg (sub_nonneg.2 hμl), zpow_natCast]
    exact Subring.pow_mem _ (GLnLocal.uniformizer F).2 _
  · rw [mem_levi.1 hk₁l i l hl]
    simp
end GroundTheory.Automorphic.GodementJacquet
