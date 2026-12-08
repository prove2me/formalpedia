-- Prove2me | solution 2 for Formalism.L2.Col.weylFunct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:15:59.007031+00:00
-- url     : https://prove2.me/submissions/0f1fc90b-6d79-42df-9741-be38d1cb82cf

import Mathlib
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Definitions.hex_45.hex_e0.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ImageLcv
import Definitions.hex_94.hex_8d.Def_Formalism_LocalToGlobal_Columns_BrpColLatOneSpan
import Theorems.hex_11.hex_6f.Thm_Formalism_L2_Col_brp_lidx_delK
import Theorems.hex_c2.hex_31.Thm_Formalism_L2_Col_brp_lidx_colLat
import Theorems.hex_7a.hex_c2.Thm_Formalism_L2_Col_brp_vAdd_chiW
import Theorems.hex_52.hex_97.Thm_Formalism_L2_Col_brp_finsum_comb
import Theorems.hex_89.hex_51.Thm_Formalism_L2_Col_brp_alg
import Theorems.hex_ed.hex_e8.Thm_Formalism_L2_Col_brp_span_lattice
import Theorems.hex_49.hex_84.Thm_Formalism_L2_Col_brp_colLat_one_span
import Theorems.hex_3d.hex_fd.Thm_Formalism_L2_Col_brp_lcvInf_std
import Theorems.hex_27.hex_9f.Thm_Formalism_DivisionValues_idxLcv_lidx_add
import Theorems.hex_06.hex_80.Thm_Formalism_ExtensionFiltration_log_covolume_slope_mu
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_96.hex_35.Thm_Formalism_L2_Col_brp_latK_mu
import Theorems.hex_f6.hex_2c.Thm_Formalism_L2_Col_formH_spec
import Theorems.hex_93.hex_5f.Thm_Formalism_L2_Col_isLattice_ne_bot
import Theorems.hex_d6.hex_5d.Thm_Formalism_L2_Col_stdDelL_isLattice
import Theorems.hex_7d.hex_ff.Thm_Formalism_L2_Col_stdDelL_ne_bot
import Theorems.hex_01.hex_c3.Thm_Formalism_L2_Col_stdPair_pos
import Theorems.hex_9c.hex_64.Thm_Formalism_L2_Col_weylH_std
import Theorems.hex_ff.hex_95.Thm_Formalism_L2_DIV_basisAtEx
import Theorems.hex_c8.hex_43.Thm_Formalism_L2_DIV_nabDelLattice
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_12.hex_52.Thm_Formalism_LFunctionChainParameters_LLcv_covolume_exists
import Theorems.hex_68.hex_b8.Thm_Formalism_LFunctionChainParameters_LLcv_log_covolume_slope_mu
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField IsDedekindDomain Module
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HN Formalism.HermitianLatticesTheory
variable (K : Type) [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
namespace Formalism.L2.Col
theorem _root_.solution : WeylFunct K := by
  intro n lam M hM
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hM1 : M = colLat (1 : GL (Fin 0) K) := by
      ext x
      rw [Subsingleton.elim x 0]
      simp only [Submodule.zero_mem]
    rw [hM1, weylH_std]
    simp
  classical
  have : Nontrivial (Fin n → K) := Pi.nontrivial_at ⟨0, hn⟩
  have hs := formH_spec (bVV K (oneW lam)) (stdPair K lam) (stdPair_pos K lam) (stdDelL K lam)
  have hX : ∀ v, IsUnit ((stdDelH K lam).X v).det := hs.1
  have hΔ0 := stdDelL_isLattice K lam
  have hΔ1 : Submodule.IsLattice K (delK (oneW lam) fun _ => M) :=
    (nabDelLattice K Unit n (oneW lam) (fun _ => M) (fun _ => hM)).2
  have : FiniteDimensional K (VV K (oneW lam)) := Module.Finite.of_basis (bVV K (oneW lam))
  obtain ⟨x0, hx0, hx00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (stdDelL_ne_bot K lam)
  have : Nontrivial (VV K (oneW lam)) := nontrivial_of_ne x0 0 hx00
  obtain ⟨j, e, he, -, hsp⟩ := Formalism.LFunctionChainParameters.LLcv.covolume_exists K (VV K (oneW lam)) (stdDelL K lam)
  have hspT : Submodule.span K (Set.range e) = ⊤ := hsp ▸ hΔ0.span_eq_top
  obtain ⟨hrk0, hj, -, hfin0, hmu0⟩ := Formalism.LFunctionChainParameters.LLcv.log_covolume_slope_mu K (VV K (oneW lam)) _ (bVV K (oneW lam))
    (stdDelH K lam).X hX j e (stdDelL K lam) he hΔ0.fg (stdDelL_ne_bot K lam) hsp
  obtain ⟨hrk1, -, -, hfin1, hmu1⟩ := Formalism.LFunctionChainParameters.LLcv.log_covolume_slope_mu K (VV K (oneW lam)) _ (bVV K (oneW lam))
    (stdDelH K lam).X hX j e (delK (oneW lam) fun _ => M) he hΔ1.fg (isLattice_ne_bot hΔ1)
    (by rw [hΔ1.span_eq_top, hspT])
  set es : Fin n → (Fin n → K) := fun i => Pi.single i 1 with hesdef
  have hesb : es = ⇑(Pi.basisFun K (Fin n)) := by funext i; simp [hesdef]
  have hes : LinearIndependent K es := by rw [hesb]; exact (Pi.basisFun K (Fin n)).linearIndependent
  have hspS : Submodule.span K (Set.range es) = ⊤ := by rw [hesb]; exact (Pi.basisFun K (Fin n)).span_eq
  obtain ⟨hrk2, -, -, hfin2, hmu2⟩ := Formalism.LFunctionChainParameters.LLcv.log_covolume_slope_mu K (Fin n → K) (Fin n) (Pi.basisFun K (Fin n))
    (fun _ => 1) (fun _ => by simp) n es M hes hM.fg (isLattice_ne_bot hM) (by rw [hM.span_eq_top, hspS])
  have hterm : ∀ p : {p : Ideal (𝓞 K) // p.IsMaximal},
      (n : ℤ) * (haveI := p.2.isPrime; lidx p.1 (Submodule.span (𝓞 K) (Set.range e)) (delK (oneW lam) fun _ => M)) =
        n * (haveI := p.2.isPrime; lidx p.1 (Submodule.span (𝓞 K) (Set.range e)) (stdDelL K lam)) +
          (wsum lam * (dimW K lam : ℤ)) * (haveI := p.2.isPrime; lidx p.1 (Submodule.span (𝓞 K) (Set.range es)) M) := by
    intro p
    have := p.2.isPrime
    let w : HeightOneSpectrum (𝓞 K) :=
      ⟨p.1, p.2.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField p.2 (RingOfIntegers.not_isField K)⟩
    obtain ⟨B, hB⟩ := basisAtEx K n M hM w
    have hadd := Formalism.DivisionValues.idxLcv_lidx_add (K := K) p.1 (Submodule.span (𝓞 K) (Set.range e)) (stdDelL K lam)
      (delK (oneW lam) fun _ => M) (brp_span_lattice K e hspT) hΔ0 hΔ1
    have h1 : lidx p.1 (stdDelL K lam) (delK (oneW lam) fun _ => M) = vAdd w (chiW K lam B) :=
      brp_lidx_delK K lam M hM w B hB
    have h2 : lidx p.1 (Submodule.span (𝓞 K) (Set.range es)) M = vAdd w (B : Matrix (Fin n) (Fin n) K).det := by
      rw [← brp_colLat_one_span]
      exact brp_lidx_colLat K M w B hB
    have h3 := brp_vAdd_chiW K lam w B
    show (n : ℤ) * lidx p.1 _ _ = n * lidx p.1 _ _ + _ * lidx p.1 _ _
    rw [hadd, h1, h2]
    linear_combination h3
  have hF := brp_finsum_comb (fun p : {p : Ideal (𝓞 K) // p.IsMaximal} =>
      Real.log (Ideal.absNorm p.1 : ℝ) / (Module.finrank ℚ K : ℝ)) _ _ _ _ n hfin0 hfin2 hterm
  have hjD : (j : ℝ) = (dimW K lam : ℝ) := by
    rw [← hrk0]
    unfold rkK dimW
    rw [hΔ0.span_eq_top, finrank_top]
  have hmuW : (weylH K lam M).mu = muDef (bVV K (oneW lam)) (stdDelH K lam).X (delK (oneW lam) fun _ => M) := rfl
  have hmuS : (stdDelH K lam).mu = muDef (bVV K (oneW lam)) (stdDelH K lam).X (stdDelL K lam) := rfl
  rw [hmuW, hmuS, brp_latK_mu K M hM.fg]
  show _ = _ * muDef (Pi.basisFun K (Fin n)) (fun _ => 1) M + _
  rw [hmu0, hmu1, hmu2, hrk0, hrk1, hrk2]
  unfold Formalism.LFunctionChainParameters.LLcv.lcv Formalism.LFunctionChainParameters.LLcv.lcvFin
  rw [brp_lcvInf_std]
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [hjD] at hjpos ⊢
  simp only [wsum] at hF
  push_cast at hF ⊢
  exact brp_alg _ _ _ _ _ _ _ hjpos hnpos hF
end Formalism.L2.Col
