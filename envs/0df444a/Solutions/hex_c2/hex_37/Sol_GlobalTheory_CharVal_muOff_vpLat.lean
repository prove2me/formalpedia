-- Prove2me | solution 1 for GlobalTheory.CharVal.muOff_vpLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:02:27.862487+00:00
-- url     : https://prove2.me/submissions/bdcb0e5e-4485-4765-ab30-e0025f02d5fb

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
import Definitions.hex_2b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowLocKMulInf
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RingHomEqOfComapEqUnramifiedDegreeOne
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
import Definitions.hex_67.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVDetLat
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowPrincipal
import Definitions.hex_d3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocCharEqZpowMul
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjPConjP
import Definitions.hex_a2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsComapPrime
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Theorems.hex_10.hex_9d.Thm_GlobalTheory_CharVal_unit_of_finOrder
import Theorems.hex_68.hex_73.Thm_GlobalTheory_CharVal_val_vp_mul
import Theorems.hex_42.hex_21.Thm_GlobalTheory_CharVal_val_vp_zpow
import Theorems.hex_60.hex_a6.Thm_GlobalTheory_CharVal_val_vp_inv
import Theorems.hex_10.hex_47.Thm_GlobalTheory_CharVal_val_vp_unit
import Theorems.hex_0f.hex_ee.Thm_GlobalTheory_CharVal_splitOver_vT
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_CharVal_finOrder_unifVal
import Theorems.hex_62.hex_e2.Thm_GlobalTheory_CharVal_finOrder_tup
import Theorems.hex_35.hex_c1.Thm_GlobalTheory_CharVal_ordDet_vpLat
import Theorems.hex_d5.hex_5e.Thm_GlobalTheory_CharVal_mu_val
import Theorems.hex_40.hex_df.Thm_GlobalTheory_CharVal_under_conjP
import Theorems.hex_a2.hex_9e.Thm_GlobalTheory_CharVal_eq_or_eq_conjP
import Theorems.hex_ed.hex_ff.Thm_GlobalTheory_CharVal_T_notMem_rowSG
import Theorems.hex_9d.hex_bb.Thm_GlobalTheory_CharVal_g_notMem_sel
import Theorems.hex_e0.hex_bb.Thm_GlobalTheory_CharVal_mUof_val
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_3d.hex_ef.Thm_GlobalTheory_CharVal_Vp_vp_main
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain WithZero
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
variable {D : D7} {Z : Dat} {s : Seam D Z.X} {χ : TaylorLogMetric.IdE D → ℂ}
  {sel : HeightOneSpectrum (𝓞 Z.X.F) → HeightOneSpectrum (𝓞 Z.X.E)} {S : Set ℕ}
  {mu : Tup Z.X.F Z.X.E Z.X.K S} {cst : LocCst Z.X (rowSG Z.Pr sel mu)}
  {m0 : Fin Z.R.m → Formalism.L2.Host.HChar Z.X.E} {eta : Formalism.L2.Host.HChar Z.X.E}
namespace GlobalTheory.CharVal
theorem _root_.solution (hZ : Z.Ok) (ht : Z.Ch.Tied Z.sig0 (fun j τ => (Z.W.row τ).e j) m0 eta) (hsel : IsSel Z.X sel) {u : Z.Pr.Word}
    (hT : UnramOver (mu : Chr Z.X.F Z.X.E Z.X.K) (Z.Pr.T u)) (i : Fin Z.R.m)
    {w : HeightOneSpectrum (𝓞 Z.X.K)} (hw : ((Z.Pr.T u : ℕ) : 𝓞 Z.X.K) ∈ w.asIdeal) {P : HeightOneSpectrum (𝓞 Z.X.E)}
    (hP : P ∈ Z.Pr.vT u) (τ : Z.X.Tau) :
    (SeesP w τ P → val_vp w (Z.Pr.T u) (muOff sel (rowSG Z.Pr sel mu) (mUof Z.Ch mu i.1) (vpLat P)) = -(Z.W.row τ).e i) ∧
    (SeesPbar w τ P → val_vp w (Z.Pr.T u) (muOff sel (rowSG Z.Pr sel mu) (mUof Z.Ch mu i.1) (vpLat P)) = (Z.W.row τ).e i) := by
  have hS := splitOver_vT hZ.fields hZ.primes u hP
  obtain ⟨-, m1, m2, m3, -⟩ := GlobalTheory.CharVal.Vp.vp_main Z.X.E P hS.ne
  set v₀ : HeightOneSpectrum (𝓞 Z.X.F) := P.under (𝓞 Z.X.F) with hv₀
  have hPv : P.asIdeal.under (𝓞 Z.X.F) = v₀.asIdeal := rfl
  have hTv : ((Z.Pr.T u : ℕ) : 𝓞 Z.X.F) ∈ v₀.asIdeal := by
    rw [← hPv, Ideal.under_def, Ideal.mem_comap, map_natCast]
    exact hS.mem
  have hno : ¬ ∃ Q ∈ rowSG Z.Pr sel mu, Q.asIdeal.under (𝓞 Z.X.F) = v₀.asIdeal := by
    rintro ⟨Q, hQ, e⟩
    apply T_notMem_rowSG hZ hsel hT hQ
    rw [← e, Ideal.under_def, Ideal.mem_comap, map_natCast] at hTv
    exact hTv
  have hsel0 : sel v₀ = P ∨ sel v₀ = conjPrime₂ P := eq_or_eq_conjP hZ.fields hS.ne (hsel v₀)
  obtain ⟨ε, hε, hord⟩ : ∃ ε : ℤ, ((sel v₀ = P ∧ ε = 1) ∨ (sel v₀ = conjPrime₂ P ∧ ε = -1)) ∧ ordDet (sel v₀) (vpLat P) = ε := by
    rcases hsel0 with h | h
    · exact ⟨1, Or.inl ⟨h, rfl⟩, by rw [h]; exact ordDet_vpLat hS.ne m1⟩
    · exact ⟨-1, Or.inr ⟨h, rfl⟩, by rw [h]; exact ordDet_vpLat hS.ne (by rw [neg_neg]; exact m2)⟩
  have hε2 : (ε : ℚ) * ε = 1 := by rcases hε with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hoff : muOff sel (rowSG Z.Pr sel mu) (mUof Z.Ch mu i.1) (vpLat P) = ((mUof Z.Ch mu i.1 (sel v₀) : Z.X.Kˣ) : Z.X.K) ^ ε := by
    unfold muOff
    rw [finprod_eq_single _ v₀, if_neg hno, hord, Units.val_zpow_eq_zpow_val]
    intro v hv
    split_ifs
    · rfl
    · have a : sel v ≠ P := fun e => hv (HeightOneSpectrum.ext (by rw [← hsel v, e, hPv]))
      have b : sel v ≠ conjPrime₂ P := fun e => hv (HeightOneSpectrum.ext (by rw [← hsel v, e, under_conjP hZ.fields, hPv]))
      rw [ordDet_vpLat hS.ne (m := 0) (by simpa using m3 _ a b), zpow_zero, Units.val_one]
  have key := mu_val hZ.fields hZ.primes (ht.mu0 i) hS hε (ht.muVal i _ (g_notMem_sel hZ hsel hno)) hw τ
  rw [hoff, val_vp_zpow, mUof_val, val_vp_mul (by simp) (by simp), val_vp_inv, val_vp_inv,
    val_vp_unit (unit_of_finOrder (finOrder_unifVal (finOrder_tup mu) _))]
  constructor
  · intro hτ
    rw [key.1 hτ]
    linear_combination (-(Z.W.row τ).e i) * hε2
  · intro hτ
    rw [key.2 hτ]
    linear_combination ((Z.W.row τ).e i) * hε2
end GlobalTheory.CharVal
