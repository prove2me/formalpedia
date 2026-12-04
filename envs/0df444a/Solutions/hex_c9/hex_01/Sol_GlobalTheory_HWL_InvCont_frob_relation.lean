-- Prove2me | solution 1 for GlobalTheory.HWL.InvCont.frob_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:49:25.994623+00:00
-- url     : https://prove2.me/submissions/a35d69cb-8cc6-428d-8a84-5a3ac34f46ac

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDiscStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Theorems.hex_9d.hex_f8.Thm_GlobalTheory_HWL_InvCont_eq_mul_const
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.InvCont
variable {L : Type} [Field L] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.HWL.InvCont
theorem _root_.solution (γ φ : L⟦X⟧ →ₐ[L] L⟦X⟧) (G G' U U' V V' P P' : Matrix ι ι L⟦X⟧) (Q : L⟦X⟧) (m m' : ℕ)
    (hU : ∀ c : ι → L⟦X⟧, G.mulVec (fun i => γ (c i)) = c →
      c = U.mulVec fun i => C (constantCoeff (c i)))
    (hUV : U * V = 1) (hUV' : U' * V' = 1) (hGU' : G' * U'.map γ = U') (hQ : IsUnit Q)
    (hc : ∀ a, γ (φ a) = φ (γ a)) (hP : P * P' = Q ^ m' • (1 : Matrix ι ι L⟦X⟧))
    (hGP : γ Q ^ m • (P * G'.map φ) = Q ^ m • (G * P.map γ)) :
    ∃ A B : Matrix ι ι L, P * U'.map φ = Q ^ m • (U * A.map C) ∧
      Q ^ (m + m') • U = (Q ^ m' • P) * U'.map φ * B.map C ∧
      Q ^ (m + m') • V.transpose =
        (Q ^ (m + m) • P'.transpose) * V'.transpose.map φ * A.transpose.map C := by
  obtain ⟨q, hq⟩ := hQ.exists_right_inv
  have hqm : ∀ k : ℕ, Q ^ k * q ^ k = 1 := fun k => by rw [← mul_pow, hq, one_pow]
  have hγq : γ q ^ m * γ Q ^ m = 1 := by rw [← mul_pow, ← map_mul, mul_comm, hq, map_one, one_pow]
  have h1 : (U'.map φ).map γ = (U'.map γ).map φ := by ext1 i j; exact hc _
  have hφ : U'.map φ * V'.map φ = 1 := by
    rw [← Matrix.map_mul, hUV', Matrix.map_one _ (map_zero _) (map_one _)]
  have hVU : V * U = 1 := mul_eq_one_comm.1 hUV
  set W : Matrix ι ι L⟦X⟧ := q ^ m • (P * U'.map φ) with hWdef
  have hWγ : W.map γ = γ q ^ m • (P.map γ * (U'.map γ).map φ) := by
    rw [← h1, ← Matrix.map_mul]; ext1 i j
    simp only [hWdef, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]
  have hGP' : G * P.map γ = (q ^ m * γ Q ^ m) • (P * G'.map φ) := by
    rw [mul_smul, hGP, smul_smul, mul_comm, hqm, one_smul]
  have hW := eq_mul_const γ G U hU W (by
    rw [hWγ, Matrix.mul_smul, ← mul_assoc, hGP', Matrix.smul_mul, mul_assoc, ← Matrix.map_mul, hGU',
      smul_smul, mul_left_comm, hγq, mul_one])
  have hinv : W * ((Q ^ m * q ^ m') • (V'.map φ * P')) = 1 := by
    rw [hWdef, Matrix.smul_mul, Matrix.mul_smul, mul_assoc, ← mul_assoc (U'.map φ), hφ, one_mul, hP,
      smul_smul, smul_smul, show q ^ m * (Q ^ m * q ^ m') * Q ^ m' = (Q ^ m * q ^ m) * (Q ^ m' * q ^ m') by ring,
      hqm, hqm, one_mul, one_smul]
  have hAB := congrArg (fun M : Matrix ι ι L⟦X⟧ => (M.map constantCoeff).map C) hinv
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hAB
  set A := W.map constantCoeff
  have hA : P * U'.map φ = Q ^ m • (U * A.map C) := by
    rw [← hW, hWdef, smul_smul, hqm, one_smul]
  refine ⟨A, ((Q ^ m * q ^ m') • (V'.map φ * P')).map constantCoeff, hA, ?_, ?_⟩
  · rw [Matrix.smul_mul, hA, smul_smul, Matrix.smul_mul, mul_assoc, hAB, mul_one, pow_add, mul_comm]
  · have h3 : Q ^ m' • V = Q ^ m • (A.map C * V'.map φ * P') := by
      have : V * (P * U'.map φ) * (V'.map φ * P') = V * (Q ^ m • (U * A.map C)) * (V'.map φ * P') := by
        rw [hA]
      rwa [mul_assoc, mul_assoc, ← mul_assoc (U'.map φ), hφ, one_mul, hP, Matrix.mul_smul, mul_one,
        Matrix.mul_smul, Matrix.smul_mul, ← mul_assoc V, hVU, one_mul, ← mul_assoc] at this
    rw [Matrix.transpose_map, Matrix.transpose_map, Matrix.smul_mul, Matrix.smul_mul,
      ← Matrix.transpose_mul, ← Matrix.transpose_mul, ← mul_assoc, pow_add, pow_add, mul_smul, mul_smul,
      ← Matrix.transpose_smul (Q ^ m') V, h3, Matrix.transpose_smul]
end GlobalTheory.HWL.InvCont
