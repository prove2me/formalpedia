-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.exists_cayley_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:18:36.642128+00:00
-- url     : https://prove2.me/submissions/0150105a-61a4-4ef7-bda0-276f81ceb73f

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_45.hex_94.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayleyA
import Definitions.hex_5e.hex_38.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroCayley
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b9.hex_76.Thm_ReciprocityTheory_ChartRestriction_DS_szc_CC
import Theorems.hex_08.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_szc_CHC
import Theorems.hex_50.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_szc_Cstar
import Theorems.hex_ae.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_szc_exists_perm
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
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) :
    ∃ P : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ,
      Formalism.MainNotions.S.IsCayleyU k r (Formalism.MainNotions.CayleySignature.eps48 k r) P := by
  obtain ⟨π, hπ⟩ := szc_exists_perm k r hk
  have hCC := szc_CC k r
  have hCs := szc_Cstar k r
  have hCHC := szc_CHC k r
  set C := szcMk (szcTau k r) (szcC k r) (szcO k r) with hCdef
  have hPs : (C.submatrix π id)ᴴ = C.submatrix id π := by
    rw [Matrix.conjTranspose_submatrix, hCs]
  have hPP : C.submatrix π id * (C.submatrix π id)ᴴ = 1 := by
    rw [hPs, ← Matrix.submatrix_mul C C (⇑π) id (⇑π) Function.bijective_id, hCC,
      Matrix.submatrix_one_equiv]
  have hPsP : (C.submatrix π id)ᴴ * C.submatrix π id = 1 := mul_eq_one_comm.mp hPP
  have hJ : Formalism.REAL.Jm (Formalism.MainNotions.CayleySignature.eps48 k r) =
      C.submatrix π id * Formalism.QuantumDeterminants.Hpk k r * (C.submatrix π id)ᴴ := by
    have e1 : C.submatrix π id * Formalism.QuantumDeterminants.Hpk k r * (C.submatrix π id)ᴴ =
        (C * Formalism.QuantumDeterminants.Hpk k r * C).submatrix π π := by
      rw [hPs, Matrix.submatrix_mul (C * Formalism.QuantumDeterminants.Hpk k r) C (⇑π) id (⇑π) Function.bijective_id,
        Matrix.submatrix_mul C (Formalism.QuantumDeterminants.Hpk k r) (⇑π) id id Function.bijective_id,
        Matrix.submatrix_id_id]
    rw [e1, hCHC, Matrix.submatrix_diagonal_equiv]
    unfold Formalism.REAL.Jm
    congr 1
    funext i
    have h := hπ i
    simp only [Function.comp_apply, szcD]
    cases he : Formalism.MainNotions.CayleySignature.eps48 k r i
    · have h' : r + k ≤ (π i).val := h.mp he
      simp [not_lt.mpr h']
    · have h' : (π i).val < r + k := by
        by_contra hh
        have := h.mpr (not_lt.mp hh)
        rw [he] at this
        exact Bool.noConfusion this
      simp [h']
  refine ⟨C.submatrix π id, ?_⟩
  unfold Formalism.MainNotions.S.IsCayleyU Formalism.MainNotions.S.IsCayley
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse hPP)
  · rw [hJ]
    calc (C.submatrix π id)ᴴ * (C.submatrix π id * Formalism.QuantumDeterminants.Hpk k r * (C.submatrix π id)ᴴ) *
          C.submatrix π id
        = ((C.submatrix π id)ᴴ * C.submatrix π id) * Formalism.QuantumDeterminants.Hpk k r *
            ((C.submatrix π id)ᴴ * C.submatrix π id) := by simp only [Matrix.mul_assoc]
      _ = Formalism.QuantumDeterminants.Hpk k r := by rw [hPsP, Matrix.one_mul, Matrix.mul_one]
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact hPP
end ReciprocityTheory.ChartRestriction.DS
