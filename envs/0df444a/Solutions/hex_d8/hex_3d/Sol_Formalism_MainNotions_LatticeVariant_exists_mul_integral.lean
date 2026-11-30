-- Prove2me | solution 1 for Formalism.MainNotions.LatticeVariant.exists_mul_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:58:06.937053+00:00
-- url     : https://prove2.me/submissions/4eb00973-d57d-4a89-8bf5-82060fef9dea

import Mathlib
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_LevelLetterCocycles_CurveIdealTorusProperties
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_38.hex_16.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWHeckeDetFactors
import Definitions.hex_c8.hex_33.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CayleySignature
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonEigenvectorBis
import Definitions.hex_1a.hex_02.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLeOneOfMonicRoot
import Definitions.hex_8c.hex_86.Def_Formalism_SharpRestriction_LevelLetterCocycles_LinearIndependentSmulOfNeZero
import Theorems.hex_c8.hex_39.Thm_Formalism_MainNotions_LatticeVariant_not_lt_one_add
import Theorems.hex_3e.hex_34.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_succ
import Theorems.hex_22.hex_fd.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_zero
import Theorems.hex_4a.hex_bf.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_succ
import Theorems.hex_b2.hex_3c.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_zero
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_zero
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeVariant
open Formalism.IrreducibleCountingLemmas.TW
open Polynomial
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω] (A : ValuationSubring Ω)
namespace Formalism.MainNotions.LatticeVariant
theorem _root_.solution {x : Ω} (hx : A.valuation x ≤ 1) :
    ∀ (n : ℕ) (g : (integralClosure R Ω)[X]), g.natDegree ≤ n → aeval x g = 0 →
      (∃ j, ¬ A.valuation ((g.coeff j : integralClosure R Ω) : Ω) < 1) →
      ∃ s : integralClosure R Ω, ¬ A.valuation (s : Ω) < 1 ∧ IsIntegral R ((s : Ω) * x) := by
  intro n
  induction n with
  | zero =>
    intro g hd hg ⟨j, hj⟩
    exfalso
    have h0 : g = C (g.coeff 0) := eq_C_of_natDegree_le_zero hd
    rw [h0, aeval_C] at hg
    have h1 : g.coeff 0 = 0 := by
      have : ((g.coeff 0 : integralClosure R Ω) : Ω) = 0 := hg
      exact Subtype.ext this
    rw [h1, map_zero] at h0
    rw [h0] at hj
    simp at hj
  | succ n ih =>
    intro g hd hg ⟨j, hj⟩
    set c := g.leadingCoeff with hc
    have hint : IsIntegral R ((c : Ω) * x) := by
      have h1 : IsIntegral (integralClosure R Ω) (c • x) := isIntegral_leadingCoeff_smul g x hg
      have h2 : IsIntegral R (c • x) := isIntegral_trans _ h1
      exact h2
    by_cases hcv : A.valuation (c : Ω) < 1
    · set d := g.natDegree with hdd
      have hjd : j ≠ d := by
        rintro rfl
        exact hj hcv
      have hd0 : d ≠ 0 := by
        intro h0
        have h1 : g = C (g.coeff 0) := eq_C_of_natDegree_le_zero (le_of_eq h0)
        have h2 : g.coeff j = 0 := by
          rw [h1, coeff_C, if_neg (by rw [h0] at hjd; exact hjd)]
        rw [h2] at hj
        simp at hj
      let y : integralClosure R Ω := ⟨(c : Ω) * x, hint⟩
      have hy : A.valuation (y : Ω) < 1 := by
        show A.valuation ((c : Ω) * x) < 1
        rw [map_mul]
        exact mul_lt_one_of_lt_of_le hcv hx
      refine ih (g.eraseLead + C y * X ^ (d - 1)) ?_ ?_ ⟨j, ?_⟩
      · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (eraseLead_natDegree_le g).trans (by omega)
        · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      · have h1 : aeval x g = aeval x g.eraseLead + (c : Ω) * x ^ d := by
          conv_lhs => rw [← eraseLead_add_C_mul_X_pow g]
          rw [map_add, map_mul, aeval_C, map_pow, aeval_X]
          rfl
        rw [map_add, map_mul, aeval_C, map_pow, aeval_X]
        have h2 : (algebraMap (integralClosure R Ω) Ω) y * x ^ (d - 1) = (c : Ω) * x ^ d := by
          show (c : Ω) * x * x ^ (d - 1) = (c : Ω) * x ^ d
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hd0)]
        rw [h2, ← h1, hg]
      · rw [coeff_add, eraseLead_coeff_of_ne _ hjd, coeff_C_mul, coeff_X_pow]
        split_ifs with h
        · rw [mul_one]
          exact not_lt_one_add A hj hy
        · rw [mul_zero, add_zero]
          exact hj
    · exact ⟨c, hcv, hint⟩
end Formalism.MainNotions.LatticeVariant
