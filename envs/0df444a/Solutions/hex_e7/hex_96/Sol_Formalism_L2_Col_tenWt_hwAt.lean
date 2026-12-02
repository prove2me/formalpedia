-- Prove2me | solution 1 for Formalism.L2.Col.tenWt_hwAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:58:43.198184+00:00
-- url     : https://prove2.me/submissions/44404bd7-95fe-46a4-96bf-a1acce967e69

import Mathlib
import Definitions.hex_8f.hex_39.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsAut
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_0f.hex_83.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_IncludeInjective
import Definitions.hex_33.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualExistence_AlgDualCore
import Definitions.hex_34.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinBranching_ExtremalFactsProofA
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_da.hex_52.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtDualUniq
import Definitions.hex_47.hex_41.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtHwUnq
import Definitions.hex_18.hex_d1.Def_Formalism_LocalToGlobal_Columns_MtAdWt
import Theorems.hex_31.hex_61.Thm_Formalism_L2_Col_mtwHw_ne
import Theorems.hex_4c.hex_74.Thm_Formalism_L2_Col_mtw_blockAct_ten
import Theorems.hex_55.hex_44.Thm_Formalism_L2_Col_mtw_rowAct_one
import Theorems.hex_60.hex_ec.Thm_Formalism_L2_Col_mtw_sqAct_upper
import Theorems.hex_c1.hex_af.Thm_Formalism_L2_Col_mtw_evPt_self
import Theorems.hex_6b.hex_01.Thm_Formalism_L2_Col_mtw_evPt_other
import Theorems.hex_c4.hex_05.Thm_Formalism_L2_Col_mtw_ten_smul
import Theorems.hex_e1.hex_9d.Thm_Formalism_L2_Col_twistPolynomial_eval_point
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c6.hex_34.Thm_Formalism_L2_DIV_bVV_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_43.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cc
import Theorems.hex_30.hex_ce.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_cl
import Theorems.hex_2b.hex_c8.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_lc
import Theorems.hex_a3.hex_26.Thm_PI_UnitaryGroupMassFormula_HwConjInf_blk_ll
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
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_cl
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_lc
attribute [local simp] PI.UnitaryGroupMassFormula.HwConjInf.blk_ll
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
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {ι : Type} [Fintype ι]
namespace Formalism.L2.Col
theorem _root_.solution (emb : ι → L →+* ℂ) (hinj : Function.Injective emb)
    (hcm : ∀ τ τ', emb τ ≠ ComplexEmbedding.conjugate (emb τ')) (lam : ι → DomWeight n)
    (h : TenIrr (mtwConj emb) lam) (τ₀ : ι) : (tenWt emb lam h).HWAt (emb τ₀) (lam τ₀).w := by
  classical
  refine ⟨VVIdx lam, inferInstance, inferInstance, bVV ℂ lam, tenP emb lam,
    fun γ γ₀ hm => tenRep_toMatrix emb lam γ γ₀ hm, ⇑((bVV ℂ lam).repr (mtwHw lam)), ?_, ?_⟩
  · intro hv
    apply mtwHw_ne lam
    apply (bVV ℂ lam).repr.injective
    rw [map_zero]
    exact Finsupp.ext fun i => congrFun hv i
  · intro B hB
    set c : ℂ := detPow ℂ n B (lam τ₀).detShift with hc
    have hc0 : c ≠ 0 := by
      rw [hc, detPow]
      exact Units.ne_zero _
    set P : ℂ := ∏ i, (B : Matrix (Fin n) (Fin n) ℂ) i i ^ (lam τ₀).w i with hP
    have hM : (fun τ => (Matrix.of fun a b => NG.evPt (emb τ₀) B (emb τ, a, b))ᵀ) =
        fun τ => if τ = τ₀ then (B : Matrix (Fin n) (Fin n) ℂ)ᵀ else 1 := by
      funext τ
      split_ifs with hτ
      · rw [hτ, mtw_evPt_self]
      · rw [mtw_evPt_other _ _ _ (fun h' => hτ (hinj h')) (hcm τ τ₀), Matrix.transpose_one]
    have hrow : ∀ τ, Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) (if τ = τ₀ then (B : Matrix (Fin n) (Fin n) ℂ)ᵀ else 1)
        (extremal ℂ n (lam τ)) = (if τ = τ₀ then c⁻¹ * P else 1) • extremal ℂ n (lam τ) := by
      intro τ
      split_ifs with hτ
      · subst hτ
        have h2 := mtw_sqAct_upper (lam τ) B hB
        unfold sqAct at h2
        rw [← hc, ← hP] at h2
        rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      · rw [mtw_rowAct_one, one_smul]
    have hact : Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => if τ = τ₀ then (B : Matrix (Fin n) (Fin n) ℂ)ᵀ else 1)
        (mtwHw lam : Pol ℂ ι n) = (c⁻¹ * P) • (mtwHw lam : Pol ℂ ι n) := by
      show Formalism.GradedWeylDivisibility.blockAct ℂ _ (ten fun τ => extremal ℂ n (lam τ)) = _ • ten fun τ => extremal ℂ n (lam τ)
      rw [mtw_blockAct_ten]
      simp only [hrow]
      rw [mtw_ten_smul]
      congr 1
      simp
    have hsum : (∑ j, ((bVV ℂ lam).repr (mtwHw lam) j) • bVVfun ℂ lam j) = (mtwHw lam : Pol ℂ ι n) := by
      have := congrArg Subtype.val ((bVV ℂ lam).sum_repr (mtwHw lam))
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul, bVV_coe] at this
      exact this
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, eval_tensorCoeff, twistPolynomial_eval_point emb hinj hcm lam τ₀ B, hM,
      Pi.smul_apply, smul_eq_mul]
    rw [← hc]
    have hlin : ∑ j, c * mtwCoord lam i (Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => if τ = τ₀ then (B : Matrix (Fin n) (Fin n) ℂ)ᵀ else 1)
        (bVVfun ℂ lam j)) * (bVV ℂ lam).repr (mtwHw lam) j =
        c * mtwCoord lam i (Formalism.GradedWeylDivisibility.blockAct ℂ (fun τ => if τ = τ₀ then (B : Matrix (Fin n) (Fin n) ℂ)ᵀ else 1)
          (∑ j, ((bVV ℂ lam).repr (mtwHw lam) j) • bVVfun ℂ lam j)) := by
      rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
      ring
    rw [hlin, hsum, hact, map_smul, smul_eq_mul, mtwCoord_spec, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
end Formalism.L2.Col
