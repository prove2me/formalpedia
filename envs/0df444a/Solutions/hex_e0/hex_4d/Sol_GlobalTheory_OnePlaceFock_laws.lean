-- Prove2me | solution 1 for GlobalTheory.OnePlaceFock.laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:46:53.624591+00:00
-- url     : https://prove2.me/submissions/b163faa0-a5ef-4847-966f-3846df19e543

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_c8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumFockOfThetaSquareIntegrable
import Definitions.hex_e5.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAtOneRealPlaceOverVacuum
import Theorems.hex_3b.hex_87.Thm_GlobalTheory_OnePlaceFock_fockIp_eq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_33.hex_a2.Thm_GlobalTheory_FockIndep_dRho_add
import Theorems.hex_7f.hex_29.Thm_GlobalTheory_FockIndep_dRho_smul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_6c.hex_77.Thm_GlobalTheory_OrientedHeis_theta_add
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_e1.hex_69.Thm_GlobalTheory_OrientedHeis_theta_zero
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_Size_dRho_add
import Theorems.hex_3d.hex_6f.Thm_GlobalTheory_Size_dRho_smul
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Size_exists_isCovolOne
import Theorems.hex_f0.hex_28.Thm_GlobalTheory_Size_ipO_add_left
import Theorems.hex_94.hex_57.Thm_GlobalTheory_Size_ipO_add_right
import Theorems.hex_58.hex_88.Thm_GlobalTheory_Size_ipO_self_eq_zero_iff
import Theorems.hex_47.hex_37.Thm_GlobalTheory_Size_ipO_smul_left
import Theorems.hex_39.hex_31.Thm_GlobalTheory_Size_ipO_smul_right
import Theorems.hex_dd.hex_d4.Thm_GlobalTheory_ThetaSquare_derComm
import Theorems.hex_80.hex_0d.Thm_GlobalTheory_ThetaSquare_derSkew
import Theorems.hex_0a.hex_46.Thm_GlobalTheory_VacuumFockLaws_fockScale_ne
import Theorems.hex_ae.hex_26.Thm_GlobalTheory_VacuumFockLaws_fockScale_sq
import Theorems.hex_02.hex_ca.Thm_GlobalTheory_VacuumFockLaws_fock_of_ccr
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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


section
noncomputable section
namespace GlobalTheory.OnePlaceFock
section Laws
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix Complex
open GlobalTheory.Chain GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars GlobalTheory.VacuumFockLaws
open GlobalTheory.Ker (ipO)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.ArchRec (IsFrameOf Mn)
open scoped Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
private theorem cplxO_unitMap_eq_I_mul_sign_smul {m n : ℕ} {s B : Matrix (Fin n) (Fin n) ℂ} {s' B' : Matrix (Fin m) (Fin m) ℂ}
    {ε : Fin n → ℝ} {ε' : Fin m → ℝ} (hB : IsUnit B.det) (hs : s * B = B * diagonal fun a => (ε a : ℂ))
    (hs' : s' * B' = B' * diagonal fun a => (ε' a : ℂ)) (i : Fin m) (j : Fin n) :
    cplxO s s' (unitMap B B' i j) = (Complex.I * ((ε' i * ε j : ℝ) : ℂ)) • unitMap B B' i j := by
  have hBi : B⁻¹ * s = (diagonal fun a => (ε a : ℂ)) * B⁻¹ := by
    calc B⁻¹ * s = B⁻¹ * s * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]
      _ = B⁻¹ * (s * B) * B⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (diagonal fun a => (ε a : ℂ)) * B⁻¹ := by
        rw [hs, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]
  have hd : (diagonal fun a => (ε' a : ℂ)) * single i j (1 : ℂ) * (diagonal fun a => (ε a : ℂ)) =
      ((ε' i * ε j : ℝ) : ℂ) • single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    by_cases ha : i = a
    · by_cases hb : j = b
      · subst ha hb; simp
      · simp [hb]
    · simp [ha]
  calc cplxO s s' (unitMap B B' i j)
      = Complex.I • (B' * ((diagonal fun a => (ε' a : ℂ)) * (single i j (1 : ℂ) : Matrix (Fin m) (Fin n) ℂ) *
          (diagonal fun a => (ε a : ℂ))) * B⁻¹) := by
        unfold Formalism.IndefR.Datum.cplxO Formalism.IndefR.Datum.unitMap
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← hBi, ← Matrix.mul_assoc s' B', hs', Matrix.mul_assoc]
    _ = (Complex.I * ((ε' i * ε j : ℝ) : ℂ)) • unitMap B B' i j := by
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        rfl
private theorem inv_eq_mul_diagonal_sign_mul_conjTranspose {n : ℕ} {G B : Matrix (Fin n) (Fin n) ℂ} {ε : Fin n → ℝ}
    (hε : ∀ a, ε a = 1 ∨ ε a = -1) (hB : IsUnit B.det) (hG : Bᴴ * G * B = diagonal fun a => (ε a : ℂ)) :
    G⁻¹ = B * (diagonal fun a => (ε a : ℂ)) * Bᴴ := by
  have hdd : (diagonal fun a => (ε a : ℂ)) * (diagonal fun a => (ε a : ℂ)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    rcases hε a with h | h <;> simp [h]
  have e : Bᴴ * G = (diagonal fun a => (ε a : ℂ)) * B⁻¹ := by
    calc Bᴴ * G = Bᴴ * G * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]
      _ = Bᴴ * G * B * B⁻¹ := by rw [← Matrix.mul_assoc]
      _ = _ := by rw [hG]
  apply Matrix.inv_eq_left_inv
  calc B * (diagonal fun a => (ε a : ℂ)) * Bᴴ * G = B * (diagonal fun a => (ε a : ℂ)) * (Bᴴ * G) :=
        Matrix.mul_assoc _ _ _
    _ = B * ((diagonal fun a => (ε a : ℂ)) * (diagonal fun a => (ε a : ℂ))) * B⁻¹ := by
        rw [e]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hdd, Matrix.mul_one, Matrix.mul_nonsing_inv _ hB]
private theorem trace_inv_gram_conjTranspose_conj_eq_sign_trace {m n : ℕ} {G B : Matrix (Fin n) (Fin n) ℂ} {G' B' : Matrix (Fin m) (Fin m) ℂ}
    {ε : Fin n → ℝ} {ε' : Fin m → ℝ} (hε : ∀ a, ε a = 1 ∨ ε a = -1) (hB : IsUnit B.det)
    (hG : Bᴴ * G * B = diagonal fun a => (ε a : ℂ)) (hG' : B'ᴴ * G' * B' = diagonal fun a => (ε' a : ℂ))
    (X Y : Matrix (Fin m) (Fin n) ℂ) :
    (G⁻¹ * (B' * Y * B⁻¹)ᴴ * G' * (B' * X * B⁻¹)).trace =
      ((diagonal fun a => (ε a : ℂ)) * Yᴴ * (diagonal fun a => (ε' a : ℂ)) * X).trace := by
  have h1 : Bᴴ * (B⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hB, Matrix.conjTranspose_one]
  rw [inv_eq_mul_diagonal_sign_mul_conjTranspose hε hB hG, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have step : B * (diagonal fun a => (ε a : ℂ)) * Bᴴ * ((B⁻¹)ᴴ * (Yᴴ * B'ᴴ)) * G' * (B' * X * B⁻¹) =
      B * ((diagonal fun a => (ε a : ℂ)) * Yᴴ * (B'ᴴ * G' * B') * X) * B⁻¹ := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (B * (diagonal fun a => (ε a : ℂ))) Bᴴ (B⁻¹)ᴴ, h1, Matrix.mul_one]
  rw [step, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul, hG']
private theorem trace_diagonal_single_conjTranspose_single {m n : ℕ} (ε : Fin n → ℝ) (ε' : Fin m → ℝ) (i i' : Fin m) (j j' : Fin n) :
    ((diagonal fun a => (ε a : ℂ)) * (single i' j' (1 : ℂ) : Matrix (Fin m) (Fin n) ℂ)ᴴ *
      (diagonal fun a => (ε' a : ℂ)) * (single i j (1 : ℂ) : Matrix (Fin m) (Fin n) ℂ)).trace =
      if (i, j) = (i', j') then ((ε' i * ε j : ℝ) : ℂ) else 0 := by
  have hY : (single i' j' (1 : ℂ) : Matrix (Fin m) (Fin n) ℂ)ᴴ = single j' i' 1 := by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : j' = a <;> by_cases h2 : i' = b <;> simp [h1, h2]
  have hD : (diagonal fun a => (ε a : ℂ)) * (single j' i' (1 : ℂ) : Matrix (Fin n) (Fin m) ℂ) *
      (diagonal fun a => (ε' a : ℂ)) = single j' i' ((ε j' : ℂ) * ε' i') := by
    ext a b
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
    by_cases h1 : j' = a <;> by_cases h2 : i' = b <;> simp [h1, h2]
  rw [hY, hD, Matrix.trace_single_mul, Matrix.single_apply, smul_eq_mul]
  by_cases h : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := h
    simp [mul_comm]
  · have h' : ¬ (i, j) = (i', j') := fun e => h ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩
    simp [h, h']
private theorem trace_inv_gram_single_conj_eq_ite_sign {m n : ℕ} {G B : Matrix (Fin n) (Fin n) ℂ} {G' B' : Matrix (Fin m) (Fin m) ℂ}
    {ε : Fin n → ℝ} {ε' : Fin m → ℝ} (hε : ∀ a, ε a = 1 ∨ ε a = -1) (hB : IsUnit B.det)
    (hG : Bᴴ * G * B = diagonal fun a => (ε a : ℂ)) (hG' : B'ᴴ * G' * B' = diagonal fun a => (ε' a : ℂ))
    (k l : Fin m × Fin n) :
    (G⁻¹ * (B' * (single l.1 l.2 (1 : ℂ) : Matrix (Fin m) (Fin n) ℂ) * B⁻¹)ᴴ * G' *
      (B' * (single k.1 k.2 (1 : ℂ) : Matrix (Fin m) (Fin n) ℂ) * B⁻¹)).trace =
      if k = l then ((ε' k.1 * ε k.2 : ℝ) : ℂ) else 0 := by
  rw [trace_inv_gram_conjTranspose_conj_eq_sign_trace hε hB hG hG', trace_diagonal_single_conjTranspose_single]
private theorem exists_end_coe_eq_of_linear_on_submodule {X : Type*} (M : Submodule ℂ (X → ℂ)) (T : (X → ℂ) → (X → ℂ))
    (hmem : ∀ g ∈ M, T g ∈ M) (hadd : ∀ g ∈ M, ∀ h ∈ M, T (g + h) = T g + T h)
    (hsmul : ∀ (c : ℂ), ∀ g ∈ M, T (c • g) = c • T g) :
    ∃ a : Module.End ℂ M, ∀ g : M, (a g : X → ℂ) = T g :=
  ⟨{ toFun := fun g => ⟨T g, hmem g g.2⟩
     map_add' := fun g h => Subtype.ext (hadd g g.2 h h.2)
     map_smul' := fun c g => Subtype.ext (hsmul c g g.2) }, fun _ => rfl⟩
set_option maxHeartbeats 4000000 in
private theorem laws_lemma_7 {D : D7} {V W : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ)
    (τ : D.what₂.Tau) {s B : Mn V.rank} {s' B' : Mn W.rank} {ε : Fin V.rank → ℝ} {ε' : Fin W.rank → ℝ}
    (hε : ∀ a, ε a = 1 ∨ ε a = -1) (hε' : ∀ a, ε' a = 1 ∨ ε' a = -1) (hB : IsUnit B.det)
    (hs : s * B = B * diagonal fun a => (ε a : ℂ)) (hs' : s' * B' = B' * diagonal fun a => (ε' a : ℂ))
    (hG : Bᴴ * gramAt D V τ * B = diagonal fun a => (ε a : ℂ))
    (hG' : B'ᴴ * gramAt D W τ * B' = diagonal fun a => (ε' a : ℂ)) {f : WO V W → ℂ} (hf : IsThetaFunO ψ V W f)
    (hvac : IsFockVacAt (heisO ψ V W) θ τ (cplxO s s') f) :
    (∀ P, IsThetaFunO ψ V W (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f P)) ∧
      (f ≠ 0 → Function.Injective (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f)) ∧
      ∀ (μ : Measure (WO V W)) (𝓕 : Set (WO V W)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratL W V) 𝓕 μ →
        ∀ P Q, ipO μ 𝓕 (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f P) (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f Q) =
          ipO μ 𝓕 f f * fockIp P Q := by
  classical
  have hsk := GlobalTheory.ThetaSquare.derSkew (V := V) (W := W) hψ hθ
  have hco := GlobalTheory.ThetaSquare.derComm (V := V) (W := W) hψ hθ
  have hsq := GlobalTheory.VacuumFockLaws.fockScale_sq (D := D) τ
  have hc0 := GlobalTheory.VacuumFockLaws.fockScale_ne (D := D) τ
  have hcinv : (fockScale D τ : ℂ)⁻¹ * (fockScale D τ : ℂ)⁻¹ * (8 * Real.pi * ((tauE D τ D.host.xi0).im : ℂ)) = 1 := by
    rw [← hsq]
    field_simp
  have hconj : (starRingEnd ℂ) (fockScale D τ : ℂ)⁻¹ = (fockScale D τ : ℂ)⁻¹ := by rw [map_inv₀, Complex.conj_ofReal]
  have hconjE : (starRingEnd ℂ) (-((fockScale D τ : ℂ)⁻¹ * Complex.I)) = -(-((fockScale D τ : ℂ)⁻¹ * Complex.I)) := by
    rw [map_neg, map_mul, hconj, Complex.conj_I]
    ring
  have Dth : ∀ z g, IsThetaFunO ψ V W g → IsThetaFunO ψ V W (Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z g) := fun z g hg => (hsk τ z).2.1 g hg
  have Dlin : ∀ z (α β : ℂ) F G, IsThetaFunO ψ V W F → IsThetaFunO ψ V W G →
      Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z (α • F + β • G) = α • Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z F + β • Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z G := by
    intro z α β F G hF hG
    rw [GlobalTheory.Size.dRho_add hψ hθ τ z (GlobalTheory.OrientedHeis.theta_smul α hF) (GlobalTheory.OrientedHeis.theta_smul β hG),
      GlobalTheory.Size.dRho_smul, GlobalTheory.Size.dRho_smul]
  have Cm : ∀ z w g, IsThetaFunO ψ V W g → ∀ x,
      Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z (Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ w g) x = Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ w (Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z g) x + GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars.commScalar V W τ τ z w * g x := by
    intro z w g hg x
    have e := congrFun ((hco τ τ z w).2 g hg) x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e
    linear_combination e
  have hJ : ∀ k : Fin W.rank × Fin V.rank, cplxO s s' (unitMap B B' k.1 k.2) = ((Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) • unitMap B B' k.1 k.2) :=
    fun k => cplxO_unitMap_eq_I_mul_sign_smul hB hs hs' k.1 k.2
  have hσ : ∀ k : Fin W.rank × Fin V.rank, (ε' k.1 * ε k.2) * (ε' k.1 * ε k.2) = 1 := by
    intro k
    rcases hε k.2 with h | h <;> rcases hε' k.1 with h' | h' <;> rw [h, h'] <;> norm_num
  have htr : ∀ (α β : ℂ) (k l : Fin W.rank × Fin V.rank),
      ((gramAt D V τ)⁻¹ * (β • unitMap B B' l.1 l.2)ᴴ * gramAt D W τ * (α • unitMap B B' k.1 k.2)).trace =
        α * ((starRingEnd ℂ) β * (if k = l then ((ε' k.1 * ε k.2 : ℝ) : ℂ) else 0)) := by
    intro α β k l
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← trace_inv_gram_single_conj_eq_ite_sign hε hB hG hG' k l]
    rfl
  have kap : ∀ (α β : ℂ) (k l : Fin W.rank × Fin V.rank),
      GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars.commScalar V W τ τ (α • unitMap B B' k.1 k.2) (β • unitMap B B' l.1 l.2) =
        -(2 * Real.pi * Complex.I) * (((2 * (tauE D τ D.host.xi0 * (α * ((starRingEnd ℂ) β *
          (if k = l then ((ε' k.1 * ε k.2 : ℝ) : ℂ) else 0)))).re : ℝ)) : ℂ) := by
    intro α β k l
    unfold GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars.commScalar GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars.symplAt GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars.hermAt
    rw [if_pos rfl, htr]
  have kap0 : ∀ (α β : ℂ) (k l : Fin W.rank × Fin V.rank), k ≠ l →
      GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars.commScalar V W τ τ (α • unitMap B B' k.1 k.2) (β • unitMap B B' l.1 l.2) = 0 := by
    intro α β k l hkl
    rw [kap, if_neg hkl]
    simp
  have kapI : ∀ k : Fin W.rank × Fin V.rank,
      GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars.commScalar V W τ τ (unitMap B B' k.1 k.2) ((Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) • unitMap B B' k.1 k.2) =
        -(4 * Real.pi * Complex.I) * ((tauE D τ D.host.xi0).im : ℂ) := by
    intro k
    have e := kap 1 (Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) k k
    rw [one_smul] at e
    rw [e, if_pos rfl]
    have h2 : (tauE D τ D.host.xi0 * (1 * ((starRingEnd ℂ) (Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) * ((ε' k.1 * ε k.2 : ℝ) : ℂ)))).re =
        (tauE D τ D.host.xi0).im := by
      have e2 : (1 : ℂ) * ((starRingEnd ℂ) (Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) =
          -Complex.I * (((ε' k.1 * ε k.2) * (ε' k.1 * ε k.2) : ℝ) : ℂ) := by
        rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        ring
      rw [e2, hσ k]
      simp [Complex.mul_re]
    rw [h2]
    push_cast
    ring
  have hA : ∀ (k : Fin W.rank × Fin V.rank) h, Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) h = (fockScale D τ : ℂ)⁻¹ • Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ (unitMap B B' k.1 k.2) h + (-((fockScale D τ : ℂ)⁻¹ * Complex.I)) • Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ ((Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) • unitMap B B' k.1 k.2) h := by
    intro k h
    unfold Formalism.IndefR.Datum.aPlus Formalism.IndefR.Datum.crea
    rw [hJ k]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hBo : ∀ (k : Fin W.rank × Fin V.rank) h, ((-(fockScale D τ : ℂ)⁻¹) • Formalism.IndefR.Datum.annih (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) h) = (-(fockScale D τ : ℂ)⁻¹) • Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ (unitMap B B' k.1 k.2) h + (-((fockScale D τ : ℂ)⁻¹ * Complex.I)) • Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ ((Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) • unitMap B B' k.1 k.2) h := by
    intro k h
    unfold Formalism.IndefR.Datum.annih
    rw [hJ k]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have Ath : ∀ (k : Fin W.rank × Fin V.rank) g, IsThetaFunO ψ V W g → IsThetaFunO ψ V W (Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) g) := by
    intro k g hg
    rw [hA]
    exact GlobalTheory.OrientedHeis.theta_add (GlobalTheory.OrientedHeis.theta_smul _ (Dth _ _ hg)) (GlobalTheory.OrientedHeis.theta_smul _ (Dth _ _ hg))
  have Bth : ∀ (k : Fin W.rank × Fin V.rank) g, IsThetaFunO ψ V W g → IsThetaFunO ψ V W ((-(fockScale D τ : ℂ)⁻¹) • Formalism.IndefR.Datum.annih (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) g) := by
    intro k g hg
    rw [hBo]
    exact GlobalTheory.OrientedHeis.theta_add (GlobalTheory.OrientedHeis.theta_smul _ (Dth _ _ hg)) (GlobalTheory.OrientedHeis.theta_smul _ (Dth _ _ hg))
  have Aadd : ∀ (k : Fin W.rank × Fin V.rank) g h, IsThetaFunO ψ V W g → IsThetaFunO ψ V W h → Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) (g + h) = Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) g + Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) h := by
    intro k g h hg hh
    simp only [hA]
    rw [GlobalTheory.Size.dRho_add hψ hθ τ _ hg hh, GlobalTheory.Size.dRho_add hψ hθ τ _ hg hh]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have Badd : ∀ (k : Fin W.rank × Fin V.rank) g h, IsThetaFunO ψ V W g → IsThetaFunO ψ V W h → ((-(fockScale D τ : ℂ)⁻¹) • Formalism.IndefR.Datum.annih (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) (g + h)) = ((-(fockScale D τ : ℂ)⁻¹) • Formalism.IndefR.Datum.annih (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) g) + ((-(fockScale D τ : ℂ)⁻¹) • Formalism.IndefR.Datum.annih (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) h) := by
    intro k g h hg hh
    simp only [hBo]
    rw [GlobalTheory.Size.dRho_add hψ hθ τ _ hg hh, GlobalTheory.Size.dRho_add hψ hθ τ _ hg hh]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have Asmul : ∀ (k : Fin W.rank × Fin V.rank) (c : ℂ) g, Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) (c • g) = c • Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) g := by
    intro k c g
    simp only [hA]
    rw [GlobalTheory.Size.dRho_smul, GlobalTheory.Size.dRho_smul]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have Bsmul : ∀ (k : Fin W.rank × Fin V.rank) (c : ℂ) g, ((-(fockScale D τ : ℂ)⁻¹) • Formalism.IndefR.Datum.annih (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) (c • g)) = c • ((-(fockScale D τ : ℂ)⁻¹) • Formalism.IndefR.Datum.annih (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) g) := by
    intro k c g
    simp only [hBo]
    rw [GlobalTheory.Size.dRho_smul, GlobalTheory.Size.dRho_smul]
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have ccr1 : ∀ (k l : Fin W.rank × Fin V.rank) g, IsThetaFunO ψ V W g → Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) (Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' l.1 l.2) g) = Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' l.1 l.2) (Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) g) := by
    intro k l g hg
    by_cases hkl : k = l
    · rw [hkl]
    · have L := fun z z1 z2 (α β : ℂ) => Dlin z α β (Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z1 g) (Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z2 g) (Dth z1 g hg) (Dth z2 g hg)
      simp only [hA, L]
      funext x
      have k1 := kap0 1 1 k l hkl
      rw [one_smul, one_smul] at k1
      have k2 := kap0 1 (Complex.I * ((ε' l.1 * ε l.2 : ℝ) : ℂ)) k l hkl
      rw [one_smul] at k2
      have k3 := kap0 (Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) 1 k l hkl
      rw [one_smul] at k3
      have k4 := kap0 (Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) (Complex.I * ((ε' l.1 * ε l.2 : ℝ) : ℂ)) k l hkl
      have e1 := Cm (unitMap B B' k.1 k.2) (unitMap B B' l.1 l.2) g hg x
      have e2 := Cm (unitMap B B' k.1 k.2) ((Complex.I * ((ε' l.1 * ε l.2 : ℝ) : ℂ)) • unitMap B B' l.1 l.2) g hg x
      have e3 := Cm ((Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) • unitMap B B' k.1 k.2) (unitMap B B' l.1 l.2) g hg x
      have e4 := Cm ((Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) • unitMap B B' k.1 k.2) ((Complex.I * ((ε' l.1 * ε l.2 : ℝ) : ℂ)) • unitMap B B' l.1 l.2) g hg x
      rw [k1] at e1
      rw [k2] at e2
      rw [k3] at e3
      rw [k4] at e4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (fockScale D τ : ℂ)⁻¹ * (fockScale D τ : ℂ)⁻¹ * e1 + (fockScale D τ : ℂ)⁻¹ * (-((fockScale D τ : ℂ)⁻¹ * Complex.I)) * e2 + (-((fockScale D τ : ℂ)⁻¹ * Complex.I)) * (fockScale D τ : ℂ)⁻¹ * e3 + (-((fockScale D τ : ℂ)⁻¹ * Complex.I)) * (-((fockScale D τ : ℂ)⁻¹ * Complex.I)) * e4
  have ccr2 : ∀ (k l : Fin W.rank × Fin V.rank) g, IsThetaFunO ψ V W g →
      ((-(fockScale D τ : ℂ)⁻¹) • Formalism.IndefR.Datum.annih (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) (Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' l.1 l.2) g)) = Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' l.1 l.2) ((-(fockScale D τ : ℂ)⁻¹) • Formalism.IndefR.Datum.annih (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) g) + (@ite ℂ (k = l) (Classical.propDecidable (k = l)) 1 0) • g := by
    intro k l g hg
    have L := fun z z1 z2 (α β : ℂ) => Dlin z α β (Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z1 g) (Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z2 g) (Dth z1 g hg) (Dth z2 g hg)
    simp only [hA, hBo, L]
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl]
      funext x
      have e2 := Cm (unitMap B B' k.1 k.2) ((Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) • unitMap B B' k.1 k.2) g hg x
      rw [kapI k] at e2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ((-((fockScale D τ : ℂ)⁻¹ * Complex.I)) * (-(fockScale D τ : ℂ)⁻¹ - (fockScale D τ : ℂ)⁻¹)) * e2 + (g x) * hcinv +
        (-(8 * Real.pi) * (fockScale D τ : ℂ)⁻¹ * (fockScale D τ : ℂ)⁻¹ * ((tauE D τ D.host.xi0).im : ℂ) * g x) * Complex.I_mul_I
    · rw [if_neg hkl]
      funext x
      have k1 := kap0 1 1 k l hkl
      rw [one_smul, one_smul] at k1
      have k2 := kap0 1 (Complex.I * ((ε' l.1 * ε l.2 : ℝ) : ℂ)) k l hkl
      rw [one_smul] at k2
      have k3 := kap0 (Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) 1 k l hkl
      rw [one_smul] at k3
      have k4 := kap0 (Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) (Complex.I * ((ε' l.1 * ε l.2 : ℝ) : ℂ)) k l hkl
      have e1 := Cm (unitMap B B' k.1 k.2) (unitMap B B' l.1 l.2) g hg x
      have e2 := Cm (unitMap B B' k.1 k.2) ((Complex.I * ((ε' l.1 * ε l.2 : ℝ) : ℂ)) • unitMap B B' l.1 l.2) g hg x
      have e3 := Cm ((Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) • unitMap B B' k.1 k.2) (unitMap B B' l.1 l.2) g hg x
      have e4 := Cm ((Complex.I * ((ε' k.1 * ε k.2 : ℝ) : ℂ)) • unitMap B B' k.1 k.2) ((Complex.I * ((ε' l.1 * ε l.2 : ℝ) : ℂ)) • unitMap B B' l.1 l.2) g hg x
      rw [k1] at e1
      rw [k2] at e2
      rw [k3] at e3
      rw [k4] at e4
      simp only [ Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (-(fockScale D τ : ℂ)⁻¹) * (fockScale D τ : ℂ)⁻¹ * e1 + (-(fockScale D τ : ℂ)⁻¹) * (-((fockScale D τ : ℂ)⁻¹ * Complex.I)) * e2 + (-((fockScale D τ : ℂ)⁻¹ * Complex.I)) * (fockScale D τ : ℂ)⁻¹ * e3 + (-((fockScale D τ : ℂ)⁻¹ * Complex.I)) * (-((fockScale D τ : ℂ)⁻¹ * Complex.I)) * e4
  have hex : ∀ T : (WO V W → ℂ) → (WO V W → ℂ), (∀ g, IsThetaFunO ψ V W g → IsThetaFunO ψ V W (T g)) →
      (∀ g h, IsThetaFunO ψ V W g → IsThetaFunO ψ V W h → T (g + h) = T g + T h) → (∀ (c : ℂ) g, T (c • g) = c • T g) →
      ∃ e : Module.End ℂ (GlobalTheory.VacuumFockLaws.thetaSub V W ψ), ∀ g : GlobalTheory.VacuumFockLaws.thetaSub V W ψ, (e g : WO V W → ℂ) = T g :=
    fun T h1 h2 h3 => exists_end_coe_eq_of_linear_on_submodule _ T (fun g hg => h1 g hg) (fun g hg h hh => h2 g h hg hh) (fun c g _ => h3 c g)
  choose a ha using fun k : Fin W.rank × Fin V.rank => hex (fun g => Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) g) (Ath k) (Aadd k) (Asmul k)
  choose b hb using fun k : Fin W.rank × Fin V.rank => hex (fun g => ((-(fockScale D τ : ℂ)⁻¹) • Formalism.IndefR.Datum.annih (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) g)) (Bth k) (Badd k) (Bsmul k)
  have ha' : ∀ (k : Fin W.rank × Fin V.rank) (g : GlobalTheory.VacuumFockLaws.thetaSub V W ψ), (a k g : WO V W → ℂ) = Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) (g : WO V W → ℂ) := fun k g => ha k g
  have hb' : ∀ (k : Fin W.rank × Fin V.rank) (g : GlobalTheory.VacuumFockLaws.thetaSub V W ψ), (b k g : WO V W → ℂ) = ((-(fockScale D τ : ℂ)⁻¹) • Formalism.IndefR.Datum.annih (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) (g : WO V W → ℂ)) := fun k g => hb k g
  have haa : ∀ i j (g : GlobalTheory.VacuumFockLaws.thetaSub V W ψ), a i (a j g) = a j (a i g) := by
    intro i j g
    apply Subtype.ext
    simp only [ha']
    exact ccr1 i j g g.2
  have hba : ∀ i j (g : GlobalTheory.VacuumFockLaws.thetaSub V W ψ), b i (a j g) = a j (b i g) + (@ite ℂ (i = j) (Classical.propDecidable (i = j)) 1 0) • g := by
    intro i j g
    apply Subtype.ext
    simp only [ha', hb', Submodule.coe_add, Submodule.coe_smul]
    exact ccr2 i j g g.2
  have hv : ∀ z, Formalism.IndefR.Datum.annih (heisO ψ V W) θ τ (cplxO s s') z f = 0 := hvac
  have hfb : ∀ i, b i ⟨f, hf⟩ = 0 := by
    intro i
    apply Subtype.ext
    rw [hb']
    simp [hv]
  have R := GlobalTheory.VacuumFockLaws.fock_of_ccr (ι := Fin W.rank × Fin V.rank) (X := WO V W) (GlobalTheory.VacuumFockLaws.thetaSub V W ψ) (fun (k : Fin W.rank × Fin V.rank) (h : WO V W → ℂ) => Formalism.IndefR.Datum.aPlus (heisO ψ V W) θ τ (cplxO s s') (unitMap B B' k.1 k.2) h) a b
    (fun k g => (ha' k g).symm) haa hba ⟨f, hf⟩ hfb
  have thP : ∀ P, IsThetaFunO ψ V W (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f P) := fun P => R.1 P
  have IPkey : ∀ (μ : Measure (WO V W)) (𝓕 : Set (WO V W)), μ.IsAddHaarMeasure →
      IsAddFundamentalDomain (ratL W V) 𝓕 μ → ∀ (β : Fin W.rank × Fin V.rank →₀ ℕ)
        (Q : MvPolynomial (Fin W.rank × Fin V.rank) ℂ),
        ipO μ 𝓕 (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f Q) (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f (MvPolynomial.monomial β 1)) = Q.coeff β * ((multiFact β : ℂ) * ipO μ 𝓕 f f) := by
    intro μ 𝓕 hμ h𝓕
    have ipL : ∀ (α β : ℂ) F G H, IsThetaFunO ψ V W F → IsThetaFunO ψ V W G → IsThetaFunO ψ V W H →
        ipO μ 𝓕 (α • F + β • G) H = α * ipO μ 𝓕 F H + β * ipO μ 𝓕 G H := by
      intro α β F G H hF hG hH
      rw [GlobalTheory.Size.ipO_add_left hψ hμ h𝓕 (GlobalTheory.OrientedHeis.theta_smul α hF) (GlobalTheory.OrientedHeis.theta_smul β hG) hH,
        GlobalTheory.Size.ipO_smul_left, GlobalTheory.Size.ipO_smul_left]
    have ipR : ∀ (α β : ℂ) F G H, IsThetaFunO ψ V W F → IsThetaFunO ψ V W G → IsThetaFunO ψ V W H →
        ipO μ 𝓕 H (α • F + β • G) = (starRingEnd ℂ) α * ipO μ 𝓕 H F + (starRingEnd ℂ) β * ipO μ 𝓕 H G := by
      intro α β F G H hF hG hH
      rw [GlobalTheory.Size.ipO_add_right hψ hμ h𝓕 hH (GlobalTheory.OrientedHeis.theta_smul α hF) (GlobalTheory.OrientedHeis.theta_smul β hG),
        GlobalTheory.Size.ipO_smul_right, GlobalTheory.Size.ipO_smul_right]
    have sk : ∀ z F H, IsThetaFunO ψ V W F → IsThetaFunO ψ V W H → ipO μ 𝓕 (Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z F) H = -ipO μ 𝓕 F (Formalism.IndefR.Datum.dRho (heisO ψ V W) θ τ z H) :=
      fun z F H hF hH => (hsk τ z).2.2 μ 𝓕 hμ h𝓕 F H hF hH
    apply R.2 (ipO μ 𝓕)
    · intro x y z
      exact GlobalTheory.Size.ipO_add_left hψ hμ h𝓕 x.2 y.2 z.2
    · intro c x z
      exact GlobalTheory.Size.ipO_smul_left (μ := μ) (𝓕 := 𝓕) c x z
    · intro x
      have e := GlobalTheory.Size.ipO_smul_right (μ := μ) (𝓕 := 𝓕) (0 : ℂ) x 0
      simpa using e
    · intro i x y
      have hx : IsThetaFunO ψ V W (x : WO V W → ℂ) := x.2
      have hy : IsThetaFunO ψ V W (y : WO V W → ℂ) := y.2
      simp only [ha', hb', hA, hBo]
      rw [ipL _ _ _ _ _ (Dth _ _ hx) (Dth _ _ hx) hy, ipR _ _ _ _ _ (Dth _ _ hy) (Dth _ _ hy) hx,
        sk _ _ _ hx hy, sk _ _ _ hx hy, map_neg, hconj, hconjE]
      ring
    · intro i x y
      have hx : IsThetaFunO ψ V W (x : WO V W → ℂ) := x.2
      have hy : IsThetaFunO ψ V W (y : WO V W → ℂ) := y.2
      simp only [ha', hb', hA, hBo]
      rw [ipR _ _ _ _ _ (Dth _ _ hy) (Dth _ _ hy) hx, ipL _ _ _ _ _ (Dth _ _ hx) (Dth _ _ hx) hy,
        sk _ _ _ hx hy, sk _ _ _ hx hy, hconj, hconjE]
      ring
  refine ⟨thP, fun hne => ?_, fun μ 𝓕 hμ h𝓕 P Q => ?_⟩
  · intro P Q hPQ
    obtain ⟨μ, 𝓕, hcov⟩ := GlobalTheory.Size.exists_isCovolOne (D := D) V W
    obtain ⟨hμ, h𝓕, -⟩ := hcov
    have key := IPkey μ 𝓕 hμ h𝓕
    have hff : ipO μ 𝓕 f f ≠ 0 := fun h0 => hne ((GlobalTheory.Size.ipO_self_eq_zero_iff hψ hμ h𝓕 hf).mp h0)
    ext β
    have e1 := key β P
    have e2 := key β Q
    rw [hPQ] at e1
    have hm : (multiFact β : ℂ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      unfold multiFact
      rw [Finsupp.prod]
      exact Finset.prod_ne_zero_iff.mpr fun a _ => Nat.factorial_ne_zero _
    exact mul_right_cancel₀ (mul_ne_zero hm hff) (e1.symm.trans e2)
  · have key := IPkey μ 𝓕 hμ h𝓕
    have lin : GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f Q = ∑ β ∈ Q.support, Q.coeff β • GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f (MvPolynomial.monomial β 1) := by
      conv_lhs => rw [Q.as_sum]
      unfold GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt Formalism.IndefR.Datum.pureTensorL
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro β _
      rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have thsum : ∀ (t : Finset (Fin W.rank × Fin V.rank →₀ ℕ)) (cf : (Fin W.rank × Fin V.rank →₀ ℕ) → ℂ),
        IsThetaFunO ψ V W (∑ β ∈ t, cf β • GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f (MvPolynomial.monomial β 1)) := by
      intro t cf
      refine Finset.induction_on t ?_ ?_
      · rw [Finset.sum_empty]
        exact GlobalTheory.OrientedHeis.theta_zero
      · intro β t hβ ih
        rw [Finset.sum_insert hβ]
        exact GlobalTheory.OrientedHeis.theta_add (GlobalTheory.OrientedHeis.theta_smul _ (thP _)) ih
    have ipRs : ∀ (t : Finset (Fin W.rank × Fin V.rank →₀ ℕ)) (cf : (Fin W.rank × Fin V.rank →₀ ℕ) → ℂ),
        ipO μ 𝓕 (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f P) (∑ β ∈ t, cf β • GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f (MvPolynomial.monomial β 1)) =
          ∑ β ∈ t, (starRingEnd ℂ) (cf β) * ipO μ 𝓕 (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f P) (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f (MvPolynomial.monomial β 1)) := by
      intro t cf
      refine Finset.induction_on t ?_ ?_
      · rw [Finset.sum_empty, Finset.sum_empty]
        have e := GlobalTheory.Size.ipO_smul_right (μ := μ) (𝓕 := 𝓕) (0 : ℂ) (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f P) 0
        simpa using e
      · intro β t hβ ih
        rw [Finset.sum_insert hβ, Finset.sum_insert hβ,
          GlobalTheory.Size.ipO_add_right hψ hμ h𝓕 (thP P) (GlobalTheory.OrientedHeis.theta_smul _ (thP _)) (thsum t cf),
          GlobalTheory.Size.ipO_smul_right, ih]
    rw [lin, ipRs, fockIp_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    rw [key β P]
    ring
variable {D : D7} {V W : HSp D}
end Laws
section Main
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open MeasureTheory Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
end Main
end GlobalTheory.OnePlaceFock
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OnePlaceFock
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix Complex
open GlobalTheory.Chain GlobalTheory.IndefiniteRowSideFullHecke.VacuumFockVectors GlobalTheory.IndefiniteRowSideFullHecke.HermitianSymplecticScalars GlobalTheory.VacuumFockLaws
open GlobalTheory.Ker (ipO)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.ArchRec (IsFrameOf Mn)
open scoped Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V W : HSp D}
namespace GlobalTheory.OnePlaceFock
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ)
    (τ : D.what₂.Tau) {s B : Mn V.rank} {s' B' : Mn W.rank} {ε : Fin V.rank → ℝ} {ε' : Fin W.rank → ℝ}
    (hε : ∀ a, ε a = 1 ∨ ε a = -1) (hε' : ∀ a, ε' a = 1 ∨ ε' a = -1) (hB : IsUnit B.det)
    (hs : s * B = B * diagonal fun a => (ε a : ℂ)) (hs' : s' * B' = B' * diagonal fun a => (ε' a : ℂ))
    (hG : Bᴴ * gramAt D V τ * B = diagonal fun a => (ε a : ℂ))
    (hG' : B'ᴴ * gramAt D W τ * B' = diagonal fun a => (ε' a : ℂ)) {f : WO V W → ℂ} (hf : IsThetaFunO ψ V W f)
    (hvac : IsFockVacAt (heisO ψ V W) θ τ (cplxO s s') f) :
    (∀ P, IsThetaFunO ψ V W (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f P)) ∧
      (f ≠ 0 → Function.Injective (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f)) ∧
      ∀ (μ : Measure (WO V W)) (𝓕 : Set (WO V W)), μ.IsAddHaarMeasure → IsAddFundamentalDomain (ratL W V) 𝓕 μ →
        ∀ P Q, ipO μ 𝓕 (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f P) (GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.ptAt ψ θ V W τ s s' B B' f Q) =
          ipO μ 𝓕 f f * fockIp P Q :=
  laws_lemma_7 hψ hθ τ hε hε' hB hs hs' hG hG' hf hvac
end GlobalTheory.OnePlaceFock
