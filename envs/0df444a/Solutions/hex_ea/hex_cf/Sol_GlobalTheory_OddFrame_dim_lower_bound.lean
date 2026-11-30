-- Prove2me | solution 1 for GlobalTheory.OddFrame.dim_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:21:05.612309+00:00
-- url     : https://prove2.me/submissions/d8a23f94-4f07-4c78-85b4-d8726a8db867

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_63.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPointSlashEvaluationsIndependentGammaStatement
import Definitions.hex_78.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEisensteinSlashNeOutsideGammaStatement
import Definitions.hex_80.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOddWeightFrameDetNeZeroStatement
import Definitions.hex_6e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOddFrameNotReducesToSmallerOddWeightStatement
import Definitions.hex_8b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesOfDetEvMEqZeroStatement
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReducesToSmallerOddWeightOfLeadingCoeffMatrixDetStatement
import Definitions.hex_f4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTendstoSlashEvaluationMatrixMulStatement
import Definitions.hex_54.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualOddFrameCuspFormsStatement
import Definitions.hex_2e.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSmulInvOfMulTendstoInvertibleMatrixStatement
import Definitions.hex_bb.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelOneTwelveMulFinrankModularFormLowerBoundStatement
import Definitions.hex_98.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalOfGammaLeStatement
import Definitions.hex_07.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlusMinusCosetRepresentativesTwoMulCardStatement
import Definitions.hex_21.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumFinrankLevelOneLeFinrankOfFrameStatement
import Definitions.hex_f4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumFinrankLevelOneLeFinrankCuspFormOfFrameStatement
import Definitions.hex_33.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeMulCardOddFrameWeightsDvdThreeStatement
import Definitions.hex_6f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddWeightModularCuspDimensionLowerBound
import Theorems.hex_9f.hex_fb.Thm_GlobalTheory_OddFrame_neg_one_not_mem_Gamma1
import Theorems.hex_b8.hex_f3.Thm_GlobalTheory_OddFrame_exists_frame
import Theorems.hex_d8.hex_19.Thm_GlobalTheory_OddFrame_levelOne_pair
import Theorems.hex_7a.hex_87.Thm_GlobalTheory_CosetEval_evHom_apply
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_OddFrame_IsCF_coe_toCF
import Theorems.hex_5c.hex_f7.Thm_GlobalTheory_OddFrame_IsMF_coe_toLevelOne
import Theorems.hex_29.hex_04.Thm_GlobalTheory_OddFrame_IsMF_coe_toMF
import Theorems.hex_56.hex_81.Thm_GlobalTheory_OddFrame_finiteIndex_of_Gamma_le
import Theorems.hex_b0.hex_db.Thm_GlobalTheory_T_exists_plusMinusCosetRepresentatives_two_mul_card
import Theorems.hex_b2.hex_cc.Thm_GlobalTheory_T_finiteDimensional_modularForm_cuspForm_of_gamma_le
import Theorems.hex_44.hex_97.Thm_GlobalTheory_T_sum_finrank_levelOne_le_finrank_cuspForm_of_frame
import Theorems.hex_f8.hex_84.Thm_GlobalTheory_T_sum_finrank_levelOne_le_finrank_of_frame
import Theorems.hex_bf.hex_96.Thm_GlobalTheory_T_three_mul_card_oddFrame_weights_dvd_three
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CosetEval.evHom_apply
attribute [local simp] GlobalTheory.OddFrame.IsCF.coe_toCF
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toLevelOne
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toMF
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620



set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
theorem _root_.solution : ∀ (N M : ℕ) (Γ : Subgroup SL(2, ℤ)) (k : ℕ), 5 ≤ N → 0 < M →
    CongruenceSubgroup.Gamma M ≤ Γ → Γ ≤ CongruenceSubgroup.Gamma1 N → Odd k → 3 ≤ k →
    FiniteDimensional ℂ (ModularForm Γ (k : ℤ)) ∧ FiniteDimensional ℂ (CuspForm Γ (k : ℤ)) ∧
      (k - 1) * Γ.index ≤
        12 * (Module.finrank ℂ (ModularForm Γ (k : ℤ)) + Module.finrank ℂ (CuspForm Γ (k : ℤ))) := by
  intro N M Γ k hN hM hΓ hΓ1 hk hk3
  obtain ⟨hfM, hfS⟩ := GlobalTheory.T.finiteDimensional_modularForm_cuspForm_of_gamma_le M Γ k hM hΓ
  refine ⟨hfM, hfS, ?_⟩
  have hfi := finiteIndex_of_Gamma_le hM hΓ
  have h1 : (-1 : SL(2, ℤ)) ∉ Γ := fun h => neg_one_not_mem_Gamma1 hN (hΓ1 h)
  obtain ⟨r, s, hs, hr⟩ := GlobalTheory.T.exists_plusMinusCosetRepresentatives_two_mul_card Γ hfi h1
  obtain ⟨w, F, G, hF, hd, hG, hGd⟩ := exists_frame M Γ hM hΓ h1 hs
  have hcM := GlobalTheory.T.sum_finrank_levelOne_le_finrank_of_frame Γ r s w F k hfi hfM (fun j => (hF j).2) hd
  have hcS := GlobalTheory.T.sum_finrank_levelOne_le_finrank_cuspForm_of_frame Γ r s (fun j => 12 - w j) G k hfi hfS hG hGd
  have h3 := GlobalTheory.T.three_mul_card_oddFrame_weights_dvd_three N Γ r s w F hN hΓ1 hs hF (hd _)
  have hkz : Odd (k : ℤ) := by exact_mod_cast hk
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => levelOne_pair k (w j) hkz (hF j).1
  have h3' : ∑ j, (3 * (if (3 : ℤ) ∣ w j then (1 : ℤ) else 0) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (3 : ℤ) * ((Finset.univ.filter fun j => (3 : ℤ) ∣ w j).card : ℤ) = r := by exact_mod_cast h3
    omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h3', ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero] at hsum
  have hcM' : ∑ j, (Module.finrank ℂ (ModularForm 𝒮ℒ ((k : ℤ) - w j)) : ℤ) ≤
      Module.finrank ℂ (ModularForm Γ (k : ℤ)) := by exact_mod_cast hcM
  have hcS' : ∑ j, (Module.finrank ℂ (ModularForm 𝒮ℒ ((k : ℤ) - (12 - w j))) : ℤ) ≤
      Module.finrank ℂ (CuspForm Γ (k : ℤ)) := by exact_mod_cast hcS
  rw [← hr]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  zify
  simp only [Nat.add_sub_cancel]
  push_cast at hsum hcM' hcS' ⊢
  nlinarith
end GlobalTheory.OddFrame
