-- Prove2me | solution 1 for GlobalTheory.NormOneUnit.prod_muAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:35:48.381347+00:00
-- url     : https://prove2.me/submissions/e4272e58-a164-4940-9d55-3259870d4ff4

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Theorems.hex_3b.hex_02.Thm_GlobalTheory_NormOneUnit_inf_mul_prod
import Theorems.hex_a8.hex_98.Thm_GlobalTheory_NormOneUnit_val_eq_one
import Theorems.hex_fe.hex_11.Thm_GlobalTheory_NormOneUnit_resChar_eq
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_NormOneUnit_exists_star_ne
import Theorems.hex_8d.hex_c3.Thm_GlobalTheory_NormOneUnit_exists_quot
import Theorems.hex_c3.hex_9b.Thm_GlobalTheory_NormOneUnit_conjP_notMem_vGs
import Theorems.hex_84.hex_47.Thm_GlobalTheory_NormOneUnit_disjoint_vGs_QE
import Theorems.hex_5b.hex_64.Thm_GlobalTheory_NormOneUnit_prod_twist
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d2.hex_e4.Thm_Formalism_L2_DIV_mem_kills
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_de.hex_5f.Thm_GlobalTheory_LastSteps_locChar_unit
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_2e.hex_bc.Thm_GlobalTheory_Mem_ReadEx_exists_reads
import Theorems.hex_fe.hex_8c.Thm_GlobalTheory_Mem_ReadTwist_tameAt
import Theorems.hex_7d.hex_21.Thm_GlobalTheory_MuConj_g_notMem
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
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
open GlobalTheory GlobalTheory.NormOneUnit
open Classical
namespace GlobalTheory.NormOneUnit
theorem _root_.solution : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (σ₀ : X.K →+* ℂ) (e : Fin R.m → X.Tau → ℤ) (m0 : Fin R.m → Formalism.L2.Host.HChar X.E) (eta : Formalism.L2.Host.HChar X.E), X.Ok → Pr.Ok → IsSel X sel → (∀ i, Pr.g i ∈ S) → (∀ v : HeightOneSpectrum (𝓞 X.F), v.asIdeal.ramificationIdxIn (𝓞 X.E) = 1) → Ch.Tied σ₀ (fun j τ => (e j τ : ℚ)) m0 eta → ∀ (j : Fin R.m) (z : X.E), z * star z = 1 → IsIntegral ℤ z → σ₀ (∏ P : rowSG Pr sel mu, muAt Ch sel mu cst j.1 P z) = ∏ τ, X.embC σ₀ τ z ^ (-(e j τ)) := by
  intro X Pr R Ch sel S mu cs σ₀ e m0 eta hX hPr hsel hS hu hT j z hz hzi
  have hzs : IsIntegral ℤ (star z) := hzi.map (starRingEnd X.E).toIntAlgHom
  have hbb : (⟨z, hzi⟩ : 𝓞 X.E) * ⟨star z, hzs⟩ = 1 := by
    ext1
    exact hz
  have hunit : ∀ P : HeightOneSpectrum (𝓞 X.E), IsUnit (redP P z) := by
    intro P
    have h1 : redP P z = Ideal.Quotient.mk P.asIdeal (⟨z, hzi⟩ : 𝓞 X.E) := reduction_coe P ⟨z, hzi⟩
    have hm : Ideal.Quotient.mk P.asIdeal (⟨z, hzi⟩ : 𝓞 X.E) * Ideal.Quotient.mk P.asIdeal ⟨star z, hzs⟩ = 1 :=
      (map_mul (Ideal.Quotient.mk P.asIdeal) _ _).symm.trans ((congrArg _ hbb).trans (map_one _))
    rw [h1]
    exact ⟨⟨_, _, hm, (mul_comm _ _).trans hm⟩, rfl⟩
  have hmv : ∀ P : rowSG Pr sel mu, muAt Ch sel mu cs j.1 P z =
      (((if P.1 ∈ Pr.vGs then chiP Ch P.1 j.1 else (resChar (mu : Chr X.F X.E X.K) P.1)⁻¹)
        (hunit P.1).unit : X.Kˣ) : X.K) := by
    intro P
    unfold muAt
    rw [GlobalTheory.LastSteps.locChar_unit _ _ (hunit P.1)]
    unfold LocE.unitV
    rw [dif_pos (hunit P.1)]
  have hdis := disjoint_vGs_QE mu hPr hsel hS
  have hsplit : σ₀ (∏ P : rowSG Pr sel mu, muAt Ch sel mu cs j.1 P z) =
      (∏ w ∈ Pr.vGs, σ₀ ((chiP Ch w j.1 (hunit w).unit : X.Kˣ) : X.K)) *
      ∏ P ∈ QE sel (mu : Chr X.F X.E X.K),
        σ₀ (((resChar (mu : Chr X.F X.E X.K) P)⁻¹ (hunit P).unit : X.Kˣ) : X.K) := by
    rw [map_prod, Finset.prod_congr rfl (fun P _ => by rw [hmv P])]
    rw [Finset.prod_coe_sort (rowSG Pr sel mu) (fun P => σ₀ ((((if P ∈ Pr.vGs then chiP Ch P j.1
      else (resChar (mu : Chr X.F X.E X.K) P)⁻¹) (hunit P).unit : X.Kˣ) : X.K)))]
    rw [show rowSG Pr sel mu = Pr.vGs ∪ QE sel (mu : Chr X.F X.E X.K) from rfl, Finset.prod_union hdis]
    congr 1
    · exact Finset.prod_congr rfl (fun w hw => by rw [if_pos hw])
    · exact Finset.prod_congr rfl (fun P hP => by rw [if_neg (Finset.disjoint_right.mp hdis hP)])
  have hzu : z * star z = 1 := hz
  let zu : X.Eˣ := ⟨z, star z, hz, (mul_comm _ _).trans hz⟩
  have hmu0 := hT.mu0 j
  have hG : ∀ w ∈ Pr.vGs, σ₀ ((chiP Ch w j.1 (hunit w).unit : X.Kˣ) : X.K) =
      (((m0 j).locK w zu : ℂˣ) : ℂ)⁻¹ := by
    intro w hw
    have ha := hmu0.atg ⟨w, hw⟩ zu ⟨z, hzi⟩ (hunit w).unit rfl
      (by rw [IsUnit.unit_spec]; exact reduction_coe w ⟨z, hzi⟩)
    rw [ha]
    simp only [chiP, chiAt, extChi, dif_pos hw, dif_pos j.2, Fin.eta, Units.val_inv_eq_inv_val, map_inv₀, inv_inv]
  have hbP : ∀ P : HeightOneSpectrum (𝓞 X.E), (⟨z, hzi⟩ : 𝓞 X.E) ∉ P.asIdeal := fun P hb =>
    P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hb ⟨⟨_, _, hbb, (mul_comm _ _).trans hbb⟩, rfl⟩)
  have hzv : ∀ P : HeightOneSpectrum (𝓞 X.E), P.valuation X.E (zu : X.E) = 1 := fun P =>
    val_eq_one (b := (⟨z, hzi⟩ : 𝓞 X.E)) (hbP P)
  obtain ⟨x, hx⟩ := exists_quot (exists_star_ne hX) hz
  have hunr : ∀ P, P ∉ Pr.vGs → conjPrime₂ P ∉ Pr.vGs → (m0 j).UnrAt P := fun P h1 h2 =>
    hmu0.unr P (fun i => GlobalTheory.MuConj.g_notMem hPr P h1 h2 i)
  have key := inf_mul_prod hX.star_F hX.rankE (exists_star_ne hX) hu hmu0.triv hmu0.tame
    (fun P hP => conjP_notMem_vGs hPr hP) hunr (x := x) (z := zu) hx hzv
  obtain ⟨⟨⟨⟨⟨hrat, hopen⟩, _⟩, _⟩, hwild⟩, _⟩ := (mu : Tup X.F X.E X.K S).2
  obtain ⟨ξ, hξ⟩ := GlobalTheory.Mem.ReadEx.exists_reads σ₀ (mu : Chr X.F X.E X.K) (Formalism.L2.DIV.mem_kills.mp hrat) hopen
  have htξ : ∀ P, ξ.TameAt P := GlobalTheory.Mem.ReadTwist.tameAt hξ (fun v =>
    Formalism.L2.DIV.mem_kills.mp (Subgroup.mem_iInf.mp hwild v))
  have htw := prod_twist mu hX hsel hu hξ hx hzv
  have hQ : ∀ P ∈ QE sel (mu : Chr X.F X.E X.K),
      σ₀ (((resChar (mu : Chr X.F X.E X.K) P)⁻¹ (hunit P).unit : X.Kˣ) : X.K) = (((ξ.locK P zu : ℂˣ) : ℂ))⁻¹ := by
    intro P _
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, map_inv₀,
      resChar_eq hξ htξ P _ ⟨z, hzi⟩ zu rfl (by rw [IsUnit.unit_spec]; exact (reduction_coe P ⟨z, hzi⟩).symm)]
  have hQ1 : ∏ P ∈ QE sel (mu : Chr X.F X.E X.K), (((ξ.locK P zu : ℂˣ) : ℂ))⁻¹ = 1 := by
    rw [Finset.prod_inv_distrib, ← Units.coe_prod, htw, Units.val_one, inv_one]
  have hG1 : ∏ w ∈ Pr.vGs, (((m0 j).locK w zu : ℂˣ) : ℂ)⁻¹ = (((m0 j).inf x : ℂˣ) : ℂ) := by
    rw [Finset.prod_inv_distrib, ← Units.coe_prod, eq_inv_of_mul_eq_one_right key, Units.val_inv_eq_inv_val, inv_inv]
  rw [hsplit, Finset.prod_congr rfl hG, Finset.prod_congr rfl hQ, hQ1, mul_one, hG1]
  obtain ⟨n, hn, hinf⟩ := hmu0.inf
  rw [hinf x]
  refine Finset.prod_congr rfl (fun τ _ => ?_)
  have hn' : n τ = 2 * -(e j τ) := by
    have h3 := hn τ
    simp only at h3
    exact_mod_cast h3
  have ha : (X.embC σ₀ τ) (x : X.E) ≠ 0 := (map_ne_zero _).mpr x.ne_zero
  have hc0 : starRingEnd ℂ ((X.embC σ₀ τ) (x : X.E)) ≠ 0 := (map_ne_zero _).mpr ha
  have hcj : (X.embC σ₀ τ) (star (x : X.E)) = starRingEnd ℂ ((X.embC σ₀ τ) (x : X.E)) := hX.conjE _ _
  have hzφ : (X.embC σ₀ τ) z = (X.embC σ₀ τ) (x : X.E) / starRingEnd ℂ ((X.embC σ₀ τ) (x : X.E)) := by
    have h2 : (X.embC σ₀ τ) (x : X.E) = (X.embC σ₀ τ) z * starRingEnd ℂ ((X.embC σ₀ τ) (x : X.E)) := by
      rw [← hcj, ← map_mul, ← hx]
    rw [eq_div_iff hc0, ← h2]
  have hsq : ((X.embC σ₀ τ) (x : X.E) / ((‖(X.embC σ₀ τ) (x : X.E)‖ : ℝ) : ℂ)) ^ (2 : ℤ) =
      (X.embC σ₀ τ) (x : X.E) / starRingEnd ℂ ((X.embC σ₀ τ) (x : X.E)) := by
    have hnorm : ((‖(X.embC σ₀ τ) (x : X.E)‖ : ℝ) : ℂ) ^ 2 =
        (X.embC σ₀ τ) (x : X.E) * starRingEnd ℂ ((X.embC σ₀ τ) (x : X.E)) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [zpow_two, div_mul_div_comm, ← pow_two, ← pow_two, hnorm, div_eq_div_iff (mul_ne_zero ha hc0) hc0]
    ring
  rw [hn', zpow_mul, hsq, ← hzφ]
end GlobalTheory.NormOneUnit
