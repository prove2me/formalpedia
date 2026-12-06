-- Prove2me | solution 1 for GlobalTheory.ArchRec.SideAt.side_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:46:22.734532+00:00
-- url     : https://prove2.me/submissions/5bd6dc1c-f465-4631-a333-a23b1d5ebb58

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_ee.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsRealPlaceActAsFockPolynomials
import Theorems.hex_c6.hex_3f.Thm_GlobalTheory_ArchRec_SideAt_dI_mem
import Theorems.hex_c5.hex_4c.Thm_GlobalTheory_ArchRec_SideAt_dI_eq_sum
import Theorems.hex_89.hex_87.Thm_GlobalTheory_ArchRec_SideAt_mem_wtSub
import Theorems.hex_7f.hex_32.Thm_GlobalTheory_ArchRec_SideAt_eq_exp_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
namespace GlobalTheory.ArchRec.SideAt
private theorem a_dI_add_trace_smul_of_weight {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (a : Mat p q →ₗ[ℂ] Module.End ℂ V) (μ : Ix p q → ℚ) (c : ℚ) (v : V)
    (hw : ∀ j, a (Eab j j) v = ((μ j : ℚ) : ℂ) • v) (x : Ix p q → ℝ) :
    a (dI x) v + ((c : ℂ) * (dI x).trace) • v =
      (((∑ j, ((μ j + c : ℚ) : ℝ) * x j : ℝ) : ℂ) * Complex.I) • v := by
  have htr : (dI x).trace = ∑ j, (x j : ℂ) * Complex.I := Matrix.trace_diagonal _
  rw [htr, dI_eq_sum x, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, hw, smul_smul, ← Finset.sum_smul, ← add_smul]
  congr 1
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
private theorem a_Eab_diag_of_dI_add_trace_smul {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (a : Mat p q →ₗ[ℂ] Module.End ℂ V) (μ : Ix p q → ℚ) (c : ℚ) (v : V)
    (h : ∀ x : Ix p q → ℝ, a (dI x) v + ((c : ℂ) * (dI x).trace) • v =
      (((∑ j, ((μ j + c : ℚ) : ℝ) * x j : ℝ) : ℂ) * Complex.I) • v) (j : Ix p q) :
    a (Eab j j) v = ((μ j : ℚ) : ℂ) • v := by
  have hd : dI (Pi.single j (1 : ℝ) : Ix p q → ℝ) = Complex.I • Eab j j := by
    rw [dI_eq_sum, Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_apply, hb]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have h1 := h (Pi.single j (1 : ℝ) : Ix p q → ℝ)
  have htr : (Eab j j).trace = 1 := by
    unfold Eab
    simp
  have hs : ∑ j', ((μ j' + c : ℚ) : ℝ) * ((Pi.single j (1 : ℝ) : Ix p q → ℝ) j') = ((μ j + c : ℚ) : ℝ) := by
    simp [Pi.single_apply]
  rw [hd, map_smul, LinearMap.smul_apply, Matrix.trace_smul, htr, hs] at h1
  have h2 : Complex.I • a (Eab j j) v = Complex.I • (((μ j : ℚ) : ℂ) • v) := by
    rw [eq_sub_of_add_eq h1, ← sub_smul, smul_smul]
    congr 1
    push_cast
    simp only [smul_eq_mul, mul_one]
    ring
  exact smul_right_injective V Complex.I_ne_zero h2
end GlobalTheory.ArchRec.SideAt
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.SideAt
namespace GlobalTheory.ArchRec.SideAt
theorem _root_.solution {ι σ Z G : Type} [Monoid G] {n p q : ℕ} (ρ : G →* Module.End ℂ (Z → ℂ)) (at' : Mn n → G)
    (pt : MvPolynomial ι ℂ →ₗ[ℂ] (Z → ℂ)) (hpt : Function.Injective pt)
    (κ : MvPolynomial ι ℂ ≃ₗ[ℂ] MvPolynomial σ ℂ) (φ : Mat p q → Mn n) (c : ℚ)
    (a : Mat p q →ₗ[ℂ] Module.End ℂ (MvPolynomial σ ℂ))
    (hexp : ∀ (x : Ix p q → ℝ) (t : ℝ),
      φ (Matrix.diagonal fun j => Complex.exp (((t * x j : ℝ) : ℂ) * Complex.I)) = NormedSpace.exp (t • φ (dI x)))
    (hadd : ∀ Y ∈ upq p q, ∀ s t : ℝ,
      at' (NormedSpace.exp ((s + t) • φ Y)) = at' (NormedSpace.exp (s • φ Y)) * at' (NormedSpace.exp (t • φ Y)))
    (hzero : ∀ Y ∈ upq p q, at' (NormedSpace.exp ((0 : ℝ) • φ Y)) = 1)
    (hder : ∀ Y ∈ upq p q, ∀ P, ∃ P', κ P' = a Y (κ P) + ((c : ℂ) * Y.trace) • κ P ∧
      ∀ g z, HasDerivAt (fun t : ℝ => ρ (g * at' (NormedSpace.exp (t • φ Y))) (pt P) z) (ρ g (pt P') z) 0) :
    Side (fun g F => ρ (at' g) F) pt κ φ c a := by
  have hρ1 : ∀ F, ρ 1 F = F := fun F => by rw [map_one, Module.End.one_apply]
  have hlin : ∀ (g : G) (w : ℂ) (P : MvPolynomial ι ℂ) (z : Z), ρ g (pt (w • P)) z = w * ρ g (pt P) z := by
    intro g w P z
    rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
  have flow : ∀ Y ∈ upq p q, ∀ (w : ℂ) (P : MvPolynomial ι ℂ),
      κ (w • P) = a Y (κ P) + ((c : ℂ) * Y.trace) • κ P →
      ρ (at' (NormedSpace.exp ((1 : ℝ) • φ Y))) (pt P) = Complex.exp w • pt P := by
    intro Y hY w P hw
    obtain ⟨P'', h1, h2⟩ := hder Y hY P
    have hP : P'' = w • P := κ.injective (h1.trans hw.symm)
    subst hP
    funext z
    have hF : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ρ (at' (NormedSpace.exp (s • φ Y))) (pt P) z)
        (w * ρ (at' (NormedSpace.exp (t • φ Y))) (pt P) z) t := by
      intro t
      have h3 : HasDerivAt (fun s : ℝ => ρ (at' (NormedSpace.exp ((t + s) • φ Y))) (pt P) z)
          (w * ρ (at' (NormedSpace.exp (t • φ Y))) (pt P) z) 0 := by
        have h4 := h2 (at' (NormedSpace.exp (t • φ Y))) z
        rw [hlin] at h4
        simpa only [← hadd Y hY t] using h4
      have h5 : HasDerivAt (fun u : ℝ => ρ (at' (NormedSpace.exp ((t + (u - t)) • φ Y))) (pt P) z)
          (w * ρ (at' (NormedSpace.exp (t • φ Y))) (pt P) z) t :=
        HasDerivAt.comp_sub_const t t (f := fun s : ℝ => ρ (at' (NormedSpace.exp ((t + s) • φ Y))) (pt P) z)
          (by rw [sub_self]; exact h3)
      have e : ∀ u : ℝ, t + (u - t) = u := fun u => by ring
      simpa only [e] using h5
    have h6 := eq_exp_mul hF
    beta_reduce at h6
    rw [h6, hzero Y hY, hρ1, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun Y hY P P' => ?_, fun μ P => ?_⟩
  · obtain ⟨P'', h1, h2⟩ := hder Y hY P
    have h0 : ∀ z, HasDerivAt (fun t : ℝ => ρ (at' (NormedSpace.exp (t • φ Y))) (pt P) z) (pt P'' z) 0 := by
      intro z
      have := h2 1 z
      simpa only [one_mul, hρ1] using this
    constructor
    · intro hP
      have : pt P' = pt P'' := funext fun z => (hP z).unique (h0 z)
      rw [hpt this]
      exact h1
    · intro hk
      have : P' = P'' := κ.injective (hk.trans h1.symm)
      subst this
      exact h0
  · rw [mem_wtSub]
    constructor
    · intro hw x
      have hx1 := hexp x 1
      simp only [one_mul] at hx1
      show ρ (at' (φ _)) (pt P) = _
      rw [hx1]
      apply flow _ (dI_mem x)
      rw [map_smul, a_dI_add_trace_smul_of_weight a μ c (κ P) hw x]
    · intro hall
      apply a_Eab_diag_of_dI_add_trace_smul a μ c (κ P)
      intro x
      obtain ⟨P'', h1, h2⟩ := hder (dI x) (dI_mem x) P
      have h0 : ∀ z, HasDerivAt (fun t : ℝ => ρ (at' (NormedSpace.exp (t • φ (dI x)))) (pt P) z) (pt P'' z) 0 := by
        intro z
        have := h2 1 z
        simpa only [one_mul, hρ1] using this
      set w : ℂ := (((∑ j, ((μ j + c : ℚ) : ℝ) * x j : ℝ) : ℂ) * Complex.I) with hwdef
      have hfun : ∀ z, (fun t : ℝ => ρ (at' (NormedSpace.exp (t • φ (dI x)))) (pt P) z) =
          fun t : ℝ => Complex.exp ((t : ℂ) * w) * pt P z := by
        intro z
        funext t
        rw [← hexp x t]
        have := congrFun (hall (fun j => t * x j)) z
        rw [Pi.smul_apply, smul_eq_mul] at this
        rw [this, hwdef]
        congr 2
        push_cast
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have hderw : ∀ z, HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * w) * pt P z) (w * pt P z) 0 := by
        intro z
        have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const w).cexp).mul_const (pt P z)
        exact this.congr_deriv (by simp)
      have hP : pt P'' = pt (w • P) := by
        funext z
        have := h0 z
        rw [hfun z] at this
        rw [this.unique (hderw z), map_smul, Pi.smul_apply, smul_eq_mul]
      rw [← h1, hpt hP, map_smul]
end GlobalTheory.ArchRec.SideAt
