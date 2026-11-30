-- Prove2me | solution 1 for GlobalTheory.CuspSubspace.cuspidal_closed_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:08:13.796236+00:00
-- url     : https://prove2.me/submissions/429e70a6-b797-40fa-8bf4-fb700b61e879

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_79.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomainStatement
import Definitions.hex_3d.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariantStatement
import Definitions.hex_86.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadicalStatement
import Definitions.hex_e2.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AestronglyMeasurableCompRep
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalSubspaceClosedRightTranslationStable
import Theorems.hex_7e.hex_28.Thm_GlobalTheory_CuspSubspace_ae_ae_mul
import Theorems.hex_25.hex_ea.Thm_GlobalTheory_CuspSubspace_constTerm_congr
import Theorems.hex_c3.hex_ce.Thm_GlobalTheory_CuspSubspace_constTerm_add
import Theorems.hex_b2.hex_91.Thm_GlobalTheory_CuspSubspace_isClosed_constTerm_zero
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CongTop_adelic_topology
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_5a.hex_22.Thm_GlobalTheory_RightRegFund_ae_good_mul
import Theorems.hex_5f.hex_26.Thm_GlobalTheory_RightRegFund_ae_rep
import Theorems.hex_c9.hex_cb.Thm_GlobalTheory_RightRegFund_rep_mul
import Theorems.hex_29.hex_48.Thm_GlobalTheory_T_adelicUnitaryHaar_bi_invariant
import Theorems.hex_17.hex_7a.Thm_GlobalTheory_T_rationalUnitaryPoints_discrete_fundamentalDomain
import Theorems.hex_d0.hex_b0.Thm_GlobalTheory_T_strong_approximation_unitaryUnipotentRadical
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open MeasureTheory Filter Set
open scoped ENNReal Topology Pointwise
open GlobalTheory GlobalTheory.CuspSubspace
open GlobalTheory.RightRegFund
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
namespace GlobalTheory.CuspSubspace
theorem _root_.solution : ∀ B : RowsAut, ∃ S : Submodule ℂ (B.I.L2 B.μf B.fund), (∀ F, F ∈ S ↔ B.I.IsCuspFn (B.I.muA B.μf) (B.I.ext F)) ∧ IsClosed (S : Set (B.I.L2 B.μf B.fund)) ∧ (∀ g, ∀ F ∈ S, B.R g F ∈ S) ∧ ∀ (F : B.I.L2 B.μf B.fund) (f : B.I.GA → ℂ), (∀ γ ∈ B.I.GFset, ∀ y, f (γ * y) = f y) → Continuous f → f =ᵐ[B.I.muA B.μf] B.I.ext F → (F ∈ S ↔ B.I.IsCuspFn (B.I.muA B.μf) f) := by
  intro B
  classical
  obtain ⟨hT2, hLC, hSC, -⟩ := GlobalTheory.CongTop.adelic_topology B.I
  obtain ⟨Γ, hΓset, hΓc, hΓfin, hΓfd⟩ := GlobalTheory.T.rationalUnitaryPoints_discrete_fundamentalDomain B.I
  have h8 := GlobalTheory.T.adelicUnitaryHaar_bi_invariant B.I B.μf
  have : (B.I.muA B.μf).IsMulLeftInvariant := ⟨h8.1⟩
  have : (B.I.muA B.μf).IsMulRightInvariant := ⟨h8.2.1⟩
  have : SFinite (B.I.muA B.μf) := by
    unfold Formalism.MainNotions.S.AutInst.muA
    infer_instance
  have : IsFiniteMeasureOnCompacts (B.I.muA B.μf) := by
    unfold Formalism.MainNotions.S.AutInst.muA
    infer_instance
  have hD : IsFundamentalDomain Γ B.fund (B.I.muA B.μf) := hΓfd B.μf B.fund B.fund_spec
  have hDm : MeasurableSet B.fund := B.fund_spec.1
  have hfin : ∀ C : Set B.I.GA, IsCompact C → (C ∩ (Γ : Set B.I.GA)).Finite := by
    intro C hC
    rw [hΓset]
    exact hΓfin C hC
  have hr : ∀ y, ∃ γ : Γ, B.I.rep B.fund y = (γ : B.I.GA) * y ∧ B.I.rep B.fund y ∈ B.fund := by
    intro y
    have hex : ∃ γ ∈ B.I.GFset, γ * y ∈ B.fund := B.fund_spec.2.1 y
    have hrep : B.I.rep B.fund y = hex.choose * y := by
      unfold Formalism.MainNotions.S.AutInst.rep
      rw [dif_pos hex]
    have hmem : hex.choose ∈ Γ := by
      rw [← SetLike.mem_coe, hΓset]
      exact hex.choose_spec.1
    exact ⟨⟨hex.choose, hmem⟩, hrep, hrep ▸ hex.choose_spec.2⟩
  have hν : ∀ W : Submodule B.I.E (Fin B.I.n → B.I.E), B.I.IsIsot W → ∀ ν : Measure B.I.GA,
      B.I.IsNQuotMeas W ν → ∃ Cp : Set B.I.GA, IsCompact Cp ∧
        ∀ᵐ m ∂ν, ∃ γ : Γ, (γ : B.I.GA)⁻¹ * m ∈ Cp := by
    intro W hW ν hνW
    obtain ⟨-, -, -, -, Cp, hCp, -, hCpm⟩ := GlobalTheory.T.strong_approximation_unitaryUnipotentRadical B.I W hW
    refine ⟨Cp, hCp, ?_⟩
    have hN : ∀ᵐ m ∂ν, m ∈ B.I.NA W := ae_iff.2 hνW.2.2.1
    filter_upwards [hN] with m hm
    obtain ⟨γ, hγ, hγm⟩ := hCpm m hm
    have hγΓ : γ ∈ Γ := by
      rw [← SetLike.mem_coe, hΓset]
      exact hγ.1
    exact ⟨⟨γ, hγΓ⟩, hγm⟩
  have hzero : ∀ (ν : Measure B.I.GA) [IsFiniteMeasure ν],
      ∀ᵐ x ∂(B.I.muA B.μf), ∫ m, B.I.ext (0 : B.I.L2 B.μf B.fund) (m * x) ∂ν = 0 := by
    intro ν _
    have h1 : ∀ᵐ y ∂(B.I.muA B.μf), (0 : B.I.L2 B.μf B.fund) (B.I.rep B.fund y) = 0 := by
      filter_upwards [GlobalTheory.RightRegFund.ae_rep (μ := B.I.muA B.μf) hDm hr
        (Lp.coeFn_zero ℂ 2 ((B.I.muA B.μf).restrict B.fund))] with y hy
      simpa using hy
    filter_upwards [ae_ae_mul (μ := B.I.muA B.μf) ν h1] with x hx
    change ∫ m, (0 : B.I.L2 B.μf B.fund) (B.I.rep B.fund (m * x)) ∂ν = 0
    rw [integral_congr_ae hx]
    simp
  have hsmul : ∀ (ν : Measure B.I.GA) [IsFiniteMeasure ν] (c : ℂ) (F : B.I.L2 B.μf B.fund),
      ∀ᵐ x ∂(B.I.muA B.μf), ∫ m, B.I.ext (c • F) (m * x) ∂ν = c * ∫ m, B.I.ext F (m * x) ∂ν := by
    intro ν _ c F
    have h1 : ∀ᵐ y ∂(B.I.muA B.μf), (c • F) (B.I.rep B.fund y) = c * F (B.I.rep B.fund y) := by
      filter_upwards [GlobalTheory.RightRegFund.ae_rep (μ := B.I.muA B.μf) hDm hr (Lp.coeFn_smul c F)] with y hy
      simpa using hy
    filter_upwards [ae_ae_mul (μ := B.I.muA B.μf) ν h1] with x hx
    change ∫ m, (c • F) (B.I.rep B.fund (m * x)) ∂ν = c * ∫ m, F (B.I.rep B.fund (m * x)) ∂ν
    rw [integral_congr_ae hx, integral_const_mul]
  let S : Submodule ℂ (B.I.L2 B.μf B.fund) :=
    { carrier := {F | B.I.IsCuspFn (B.I.muA B.μf) (B.I.ext F)}
      add_mem' := by
        intro F F' hF hF' W hW ν hνW
        have := hνW.1
        obtain ⟨Cp, hCp, hCpm⟩ := hν W hW ν hνW
        filter_upwards [constTerm_add (μ := B.I.muA B.μf) hD hDm hr hfin hCp hCpm F F',
          hF W hW ν hνW, hF' W hW ν hνW] with x h1 h2 h3
        change ∫ m, (F + F') (B.I.rep B.fund (m * x)) ∂ν = 0
        rw [h1]
        change ∫ m, B.I.ext F (m * x) ∂ν + ∫ m, B.I.ext F' (m * x) ∂ν = 0
        rw [h2, h3, add_zero]
      zero_mem' := by
        intro W hW ν hνW
        have := hνW.1
        exact hzero ν
      smul_mem' := by
        intro c F hF W hW ν hνW
        have := hνW.1
        filter_upwards [hsmul ν c F, hF W hW ν hνW] with x h1 h2
        rw [h1, h2, mul_zero] }
  refine ⟨S, fun F => Iff.rfl, ?_, ?_, ?_⟩
  · change IsClosed {F : B.I.L2 B.μf B.fund | ∀ W : Submodule B.I.E (Fin B.I.n → B.I.E), B.I.IsIsot W →
      ∀ ν : Measure B.I.GA, B.I.IsNQuotMeas W ν → ∀ᵐ x ∂(B.I.muA B.μf), ∫ m, B.I.ext F (m * x) ∂ν = 0}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun W => isClosed_iInter fun hW => isClosed_iInter fun ν =>
      isClosed_iInter fun hνW => ?_
    have := hνW.1
    obtain ⟨Cp, hCp, hCpm⟩ := hν W hW ν hνW
    exact isClosed_constTerm_zero (μ := B.I.muA B.μf) hD hDm hr hfin hCp hCpm
  · intro g F hF W hW ν hνW
    have := hνW.1
    have h1 : ∀ᵐ y ∂(B.I.muA B.μf), B.I.ext (B.R g F) y = B.I.ext F (y * g) := by
      filter_upwards [GlobalTheory.RightRegFund.ae_rep (μ := B.I.muA B.μf) hDm hr (B.R_spec g F),
        GlobalTheory.RightRegFund.ae_good_mul hD g] with y hy hg
      change (B.R g F) (B.I.rep B.fund y) = F (B.I.rep B.fund (y * g))
      rw [hy]
      obtain ⟨γ, hγ, -⟩ := hr y
      change F (B.I.rep B.fund (B.I.rep B.fund y * g)) = F (B.I.rep B.fund (y * g))
      rw [hγ, mul_assoc, GlobalTheory.RightRegFund.rep_mul hr hg γ]
    have h2 : ∀ᵐ x ∂(B.I.muA B.μf), ∫ m, B.I.ext F (m * (x * g)) ∂ν = 0 :=
      (measurePreserving_mul_right (B.I.muA B.μf) g).quasiMeasurePreserving.ae (hF W hW ν hνW)
    filter_upwards [ae_ae_mul (μ := B.I.muA B.μf) ν h1, h2] with x hx h2x
    rw [integral_congr_ae hx]
    simpa [mul_assoc] using h2x
  · intro F f _ _ hf
    change B.I.IsCuspFn _ (B.I.ext F) ↔ B.I.IsCuspFn _ f
    refine forall_congr' fun W => forall_congr' fun hW => forall_congr' fun ν =>
      forall_congr' fun hνW => ?_
    have := hνW.1
    have h := constTerm_congr (μ := B.I.muA B.μf) ν hf
    constructor
    · intro h0
      filter_upwards [h0, h] with x h1 h2
      rw [h2]
      exact h1
    · intro h0
      filter_upwards [h0, h] with x h1 h2
      rw [← h2]
      exact h1
end GlobalTheory.CuspSubspace
