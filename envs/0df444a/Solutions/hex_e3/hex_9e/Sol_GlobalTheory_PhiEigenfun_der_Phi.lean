-- Prove2me | solution 1 for GlobalTheory.PhiEigenfun.der_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:18:04.003152+00:00
-- url     : https://prove2.me/submissions/b38826db-575e-4f7e-a332-196632b1455f

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_78.hex_2d.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HWDiag
import Definitions.hex_b2.hex_85.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_TrPowSumFilterZero
import Definitions.hex_9e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiCentreEigenfunctionDiscreteSeries
import Theorems.hex_7c.hex_d0.Thm_GlobalTheory_PhiEigenfun_mk_apply
import Theorems.hex_c0.hex_1b.Thm_GlobalTheory_PhiEigenfun_vec_eq_deriv
import Theorems.hex_5d.hex_45.Thm_GlobalTheory_PhiEigenfun_Phi_mul_single
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Matrix Finset Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
noncomputable section
open GlobalTheory GlobalTheory.PhiEigenfun
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.PhiEigenfun
theorem _root_.solution (lam : Fin n → ℝ) (k k' : Matrix (Fin n) (Fin n) ℂ) (h : k' * k = 1) {a b : Fin n} (hab : a ≤ b) :
    der (isOpen_conj k k') (k * Matrix.single a b 1 * k') (mk (isOpen_conj k k') _ (analytic_Phi lam k k')) =
      (if a = b then -(muInt lam a : ℂ) else 0) • mk (isOpen_conj k k') _ (analytic_Phi lam k k') := by
  apply hol_ext
  intro z hz
  have hz' : k' * z * k ∈ Omega n := hz
  simp only [der, LinearMap.comp_apply]
  have hγ : HasDerivAt (fun t : ℂ => z + t • (z * (k * Matrix.single a b (1 : ℂ) * k')))
      (((LinearMap.mul ℂ (Matrix (Fin n) (Fin n) ℂ)).flip (k * Matrix.single a b 1 * k')) z) 0 := by
    have h3 := ((hasDerivAt_id (0 : ℂ)).smul_const (z * (k * Matrix.single a b (1 : ℂ) * k'))).const_add z
    rw [one_smul] at h3
    exact h3
  refine Eq.trans (vec_eq_deriv (isOpen_conj k k') _ _ (f := fun y => Phi lam (k' * y * k))
    (fun y hy => mk_apply _ _ _ hy) hz (by simp) hγ) ?_
  have hm : (mk (isOpen_conj k k') _ (analytic_Phi lam k k')).1 z = Phi lam (k' * z * k) := mk_apply _ _ _ hz
  rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hm]
  have hfun : (fun t : ℂ => Phi lam (k' * (z + t • (z * (k * Matrix.single a b (1 : ℂ) * k'))) * k)) =
      fun t => Phi lam (k' * z * k * (1 + t • Matrix.single a b 1)) := by
    funext t
    congr 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, h,
      Matrix.mul_one]
  rw [hfun]
  have hev : (fun t : ℂ => Phi lam (k' * z * k * (1 + t • Matrix.single a b 1))) =ᶠ[𝓝 0]
      fun t => (if a = b then (1 + t) ^ (-(muInt lam a)) else 1) * Phi lam (k' * z * k) := by
    have hc : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t ≠ 0 := by
      have hcont : ContinuousAt (fun t : ℂ => 1 + t) 0 := by fun_prop
      exact hcont.eventually_ne (by norm_num)
    filter_upwards [hc] with t ht using Phi_mul_single lam hz' hab ht
  rw [hev.deriv_eq]
  by_cases hab' : a = b
  · subst hab'
    simp only [if_true]
    have hd : HasDerivAt (fun t : ℂ => (1 + t) ^ (-(muInt lam a)))
        (((-(muInt lam a) : ℤ) : ℂ) * (1 + 0) ^ (-(muInt lam a) - 1) * 1) 0 :=
      (hasDerivAt_zpow (-(muInt lam a)) (1 + 0 : ℂ) (Or.inl (by norm_num))).comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_add 1)
    rw [(hd.mul_const (Phi lam (k' * z * k))).deriv]
    simp
  · simp [hab']
end GlobalTheory.PhiEigenfun
