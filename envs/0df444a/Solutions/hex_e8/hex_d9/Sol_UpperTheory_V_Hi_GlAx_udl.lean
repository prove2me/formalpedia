-- Prove2me | solution 1 for UpperTheory.V.Hi.GlAx.udl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:41:10.669341+00:00
-- url     : https://prove2.me/submissions/46ef2a55-4ec3-4787-a20d-826502c933a3

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_e5.hex_5c.Thm_UpperTheory_V_Hi_GlAx_mem_low
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_73.hex_cd.Thm_Formalism_FourierDecayAlt_P_S3x7_ldu_unique
import Theorems.hex_2d.hex_b4.Thm_Formalism_FourierDecayAlt_P_S3x7_low_apply
import Theorems.hex_82.hex_fa.Thm_Formalism_FourierDecayAlt_P_S3x7_mk_low
import Theorems.hex_38.hex_72.Thm_Formalism_FourierDecayAlt_P_S3x7_mk_up
import Theorems.hex_b4.hex_3c.Thm_Formalism_FourierDecayAlt_P_S3x7_up_apply
import Theorems.hex_05.hex_dc.Thm_Formalism_FourierDecayAlt_P_ldu_decomposition_exists
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open Matrix ValuativeRel GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.GlAx
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3x7 Formalism.FourierDecayAlt.S3 Formalism.DoubleCosetMeasures
namespace UpperTheory.V.Hi.GlAx
theorem _root_.solution {A : Type} [CommRing A] [IsLocalRing A] {n : ℕ} (I : Ideal A) (hI : I ≤ IsLocalRing.maximalIdeal A)
    (g : GL (Fin n) A) (hg : GeneralLinearGroup.map (Ideal.Quotient.mk I) g = 1) :
    ∃ u ∈ unipB A (Fin n), ∃ t : Fin n → Aˣ, ∃ l ∈ (unipB A (Fin n)).comap (GlobalTheory.CuspRep.invT n A),
      GeneralLinearGroup.map (Ideal.Quotient.mk I) (diagT A (Fin n) t) = 1 ∧
      GeneralLinearGroup.map (Ideal.Quotient.mk I) l = 1 ∧ g = u * diagT A (Fin n) t * l := by
  set π := Ideal.Quotient.mk I
  have hg' : GeneralLinearGroup.map π g⁻¹ = 1 := by rw [map_inv, hg, inv_one]
  have hM : (g⁻¹).val.map π = 1 := congrArg Units.val hg'
  have hu : ∀ x : A, π x = 1 → IsUnit x := fun x hx => by
    have h1 : 1 - x ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]; exact sub_eq_zero.2 hx.symm
    exact (IsLocalRing.isUnit_or_isUnit_one_sub_self x).resolve_right (hI h1)
  obtain ⟨L, U, d, hL, hU, hE, -⟩ := ldu_decomposition_exists A n (g⁻¹).val fun l hl => hu _ (by
    rw [lead, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, hM,
      Matrix.submatrix_one _ (Fin.castLE_injective _), det_one])
  have hE' : L.map π * diagonal (fun i => π (d i)) * U.map π = 1 := by
    rw [← hM, hE, Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero π)]
  obtain ⟨h1, h2, -⟩ := ldu_unique (L := L.map π) (U := U.map π) (d := fun i => π (d i)) (L' := 1) (U' := 1)
    (d' := fun _ => 1)
    (mk_low (fun i j h => by rw [map_apply, low_apply hL h, map_zero]) fun i => by rw [map_apply, hL.2, map_one])
    (mk_up (fun i j h => by rw [map_apply, up_apply hU h, map_zero]) fun i => by rw [map_apply, hU.2, map_one])
    (isLowUni_one _) (isUpUni_one _)
    (by rw [hE', lead, Matrix.submatrix_one _ (Fin.castLE_injective _), det_one]; exact one_mem _)
    (by rw [hE']; simp)
  let L' : GL (Fin n) A := GeneralLinearGroup.mk'' L (by rw [isLowUni_det A hL]; exact isUnit_one)
  let U' : GL (Fin n) A := GeneralLinearGroup.mk'' U (by rw [isUpUni_det A hU]; exact isUnit_one)
  let t : Fin n → Aˣ := fun i => (hu _ (congrFun h2 i)).unit
  have e : g⁻¹ = L' * diagT A (Fin n) t * U' := Units.ext (by
    rw [hE, Units.val_mul, Units.val_mul, val_diagT]; rfl)
  refine ⟨U'⁻¹, inv_mem ((mem_unipB _).2 ⟨fun i j h => up_apply hU h, hU.2⟩), t⁻¹, L'⁻¹,
    inv_mem (mem_low.2 ⟨fun i j h => low_apply hL h, hL.2⟩), ?_, ?_, ?_⟩
  · rw [map_inv, map_inv, inv_eq_one]
    refine Units.ext ?_
    change (diagT A (Fin n) t).val.map π = 1
    rw [val_diagT, diagonal_map (map_zero π)]
    exact (congrArg diagonal h2).trans diagonal_one
  · rw [map_inv, inv_eq_one]
    exact Units.ext h1
  · rw [← inv_inv g, e, map_inv]; group
end UpperTheory.V.Hi.GlAx
