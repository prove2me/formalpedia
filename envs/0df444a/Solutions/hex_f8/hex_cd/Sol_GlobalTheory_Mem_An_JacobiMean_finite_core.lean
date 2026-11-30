-- Prove2me | solution 1 for GlobalTheory.Mem.An.JacobiMean.finite_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:48:05.113262+00:00
-- url     : https://prove2.me/submissions/16dbacb0-bf73-4a44-b885-08b0c281303b

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_b4.hex_6d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsExcRat_5b5b692fee064c30
import Definitions.hex_df.hex_f3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__PageThm_f2e9c9300440fc89
import Definitions.hex_8e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJacobiSymEqNegOne
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardPrimesResidueGeRpow
import Definitions.hex_ba.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquarefreePrimeSumExceptional
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.JacobiMean
open Formalism.HermitianLattices.GL2PrimeSums (Li Emain PP)
namespace GlobalTheory.Mem.An.JacobiMean
theorem _root_.solution (F : Finset ℕ) (lam N θ : ℕ → ℝ) (φ L L' ρ δ : ℝ) (hφ : 0 < φ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hL : 0 ≤ L) (hL' : 0 ≤ L') (hl : ∀ b ∈ F, |lam b| ≤ 1) (hθ : ∀ b ∈ F, |θ b| ≤ 1)
    (hs : ∑ b ∈ F, lam b = 0) (hN : ∀ b ∈ F, |φ * N b - (L - θ b * L')| ≤ ρ * (L - θ b * L'))
    (hc : ∑ b ∈ F, lam b * θ b = 0 ∨ L' ≤ δ * L) :
    |∑ b ∈ F, lam b * N b| ≤ (2 * ρ + 4 * δ) * ∑ b ∈ F, N b := by
  have hE : ∀ b ∈ F, 0 ≤ L - θ b * L' := fun b hb =>
    (mul_nonneg_iff_of_pos_left hρ0).1 (le_trans (abs_nonneg _) (hN b hb))
  have hE2 : ∀ b ∈ F, L - θ b * L' ≤ 2 * (φ * N b) := fun b hb => by
    have h1 := (abs_le.1 (hN b hb)).1
    have h2 := hE b hb
    nlinarith
  have hS : ∑ b ∈ F, (L - θ b * L') ≤ 2 * (φ * ∑ b ∈ F, N b) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum hE2
  have hS0 : 0 ≤ ∑ b ∈ F, (L - θ b * L') := Finset.sum_nonneg hE
  have e1 : φ * ∑ b ∈ F, lam b * N b = ∑ b ∈ F, lam b * (φ * N b - (L - θ b * L')) - L' * ∑ b ∈ F, lam b * θ b := by
    have : ∑ b ∈ F, lam b * L = 0 := by rw [← Finset.sum_mul, hs, zero_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← add_zero (∑ b ∈ F, (_ - _)), ← this,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h1 : |∑ b ∈ F, lam b * (φ * N b - (L - θ b * L'))| ≤ ρ * ∑ b ∈ F, (L - θ b * L') := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hl b hb)).trans (hN b hb)
  have h2 : |L' * ∑ b ∈ F, lam b * θ b| ≤ 2 * δ * ∑ b ∈ F, (L - θ b * L') := by
    rcases hc with hc | hc
    · rw [hc]; simp only [mul_zero, abs_zero]; positivity
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg hL']
      have k1 : |lam b| * |θ b| ≤ 1 := mul_le_one₀ (hl b hb) (abs_nonneg _) (hθ b hb)
      have k2 : θ b * L' ≤ L' := mul_le_of_le_one_left hL' (abs_le.1 (hθ b hb)).2
      have k3 : L / 2 ≤ L - θ b * L' := by nlinarith
      calc L' * (|lam b| * |θ b|) ≤ L' := mul_le_of_le_one_right hL' k1
        _ ≤ 2 * δ * (L / 2) := by linarith
        _ ≤ _ := by gcongr
  have h3 : φ * |∑ b ∈ F, lam b * N b| ≤ φ * ((2 * ρ + 4 * δ) * ∑ b ∈ F, N b) := by
    rw [← abs_of_pos hφ, ← abs_mul, abs_of_pos hφ, e1]
    refine (abs_sub _ _).trans ?_
    have : (ρ + 2 * δ) * ∑ b ∈ F, (L - θ b * L') ≤ (ρ + 2 * δ) * (2 * (φ * ∑ b ∈ F, N b)) := by gcongr
    nlinarith
  exact le_of_mul_le_mul_left h3 hφ
end GlobalTheory.Mem.An.JacobiMean
