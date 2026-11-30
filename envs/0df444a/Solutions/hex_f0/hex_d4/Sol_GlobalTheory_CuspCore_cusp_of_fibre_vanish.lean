-- Prove2me | solution 1 for GlobalTheory.CuspCore.cusp_of_fibre_vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:40.15503+00:00
-- url     : https://prove2.me/submissions/bf542415-b767-47e2-92f5-1c746f2bcd32

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_f1.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsAutIdemElementary
import Definitions.hex_82.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtAeEqContRep
import Definitions.hex_18.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegrablePhStatement
import Definitions.hex_e9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealUnipotentRadicalEmbedsAdelicRadicalStatement
import Definitions.hex_c0.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegralVanishingOfFibreIntegralsStatement
import Definitions.hex_75.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReproducingFormulaDiscreteSeriesTestGrowthStatement
import Definitions.hex_20.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeBoundedBelowUnipotentRaStatement
import Definitions.hex_05.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CuspidalOfUnipotentFibreIntegralsVanish
import Theorems.hex_fa.hex_23.Thm_GlobalTheory_CuspCore_isHaarSub_map_emb
import Theorems.hex_5c.hex_24.Thm_GlobalTheory_CuspCore_constTerm_repro
import Theorems.hex_aa.hex_d4.Thm_GlobalTheory_CuspCore_continuous_phe
import Theorems.hex_c6.hex_81.Thm_GlobalTheory_CuspCore_one_le_of_isIsot
import Theorems.hex_6b.hex_83.Thm_GlobalTheory_CuspCore_isClosedEmbedding_incl
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_31.hex_eb.Thm_Formalism_Q3_CMConjugation_part1
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CongTop_adelic_topology
import Theorems.hex_e5.hex_8b.Thm_GlobalTheory_Dec_exists_isHaarSub_NW
import Theorems.hex_e9.hex_8b.Thm_GlobalTheory_Dec_isClosed_NW
import Theorems.hex_a9.hex_8f.Thm_GlobalTheory_ExtContRep_ext_ae_eq_contRep
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_3f.Thm_GlobalTheory_RightRegFund_Good_mul
import Theorems.hex_29.hex_48.Thm_GlobalTheory_T_adelicUnitaryHaar_bi_invariant
import Theorems.hex_2b.hex_52.Thm_GlobalTheory_T_realUnipotentRadical_embeds_adelicRadical
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_T_reproducing_formula_discreteSeries_test_growth
import Theorems.hex_a2.hex_30.Thm_GlobalTheory_T_truncatedLeastLatticeSize_bounded_below_unipotentRadical
import Theorems.hex_42.hex_51.Thm_GlobalTheory_T_weil_integral_vanishing_of_fibre_integrals
import Theorems.hex_a8.hex_fd.Thm_GlobalTheory_UnipApprox_Cond_mul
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
import Theorems.hex_c1.hex_e8.Thm_P2M_GlobalTheory_T_kernelB__0210c1590336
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder ContDiff
open GlobalTheory GlobalTheory.CuspCore
namespace GlobalTheory.CuspCore
theorem _root_.solution : ∀ (B : RowsAut) (d : InfinitePlace B.I.F → ℝ) (h : ℝ), IsDSData B d → (∀ (v : InfinitePlace B.I.F) (Wv : Submodule ℂ (Fin B.I.n → ℂ)), IsIsoC (B.I.ε v) Wv → ∀ ν : Measure (UJ (B.I.ε v)), IsHaarSub (NW (B.I.ε v) Wv) ν → ∀ x y : B.I.GA, ∫ m, phe B d (x * (open Classical in ((Pi.mulSingle v m, 1) : B.I.GA)) * y) ∂ν = 0) → LocDec B h → HBig B 40 h → FiniteDimensional ℂ (B.I.eHom B.σs B.μf B.fund B.R B.Re) → ∀ T, B.I.IsRConv B.μf B.fund B.R (phe B d) T → ∀ y : B.I.L2 B.μf B.fund, (∀ f : B.I.GA → ℂ, IsContRep B (T y) f → ∀ W, B.I.IsIsot W → ∀ ν : Measure B.I.GA, B.I.IsNQuotMeas W ν → ∀ x, ∫ m, f (m * x) ∂ν = 0) ∧ B.I.IsCuspFn (B.I.muA B.μf) (B.I.ext (T y)) := by
  classical
  intro B d h hd hfib hloc hbig hfd T hT y
  obtain ⟨hT2, hLC, hSC, -⟩ := GlobalTheory.CongTop.adelic_topology B.I
  have := hT2
  have := hLC
  have := hSC
  have hSF : SFinite (B.I.muA B.μf) := by
    unfold AutInst.muA
    infer_instance
  have hLI : (B.I.muA B.μf).IsMulLeftInvariant := ⟨(GlobalTheory.T.adelicUnitaryHaar_bi_invariant B.I B.μf).1⟩
  have hOP : (B.I.muA B.μf).IsOpenPosMeasure :=
    ⟨fun U hU hne => ((GlobalTheory.T.adelicUnitaryHaar_bi_invariant B.I B.μf).2.2.2.2 U hU hne).ne'⟩
  have hFC : IsFiniteMeasureOnCompacts (B.I.muA B.μf) := by
    unfold AutInst.muA
    infer_instance
  have hHaar : (B.I.muA B.μf).IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := hFC, toIsMulLeftInvariant := hLI, toIsOpenPosMeasure := hOP }
  have part1 : ∀ f : B.I.GA → ℂ, IsContRep B (T y) f → ∀ W, B.I.IsIsot W →
      ∀ ν : Measure B.I.GA, B.I.IsNQuotMeas W ν → ∀ x, ∫ m, f (m * x) ∂ν = 0 := by
    intro f hf W hW ν hν x
    have hn : 1 ≤ B.I.n := one_le_of_isIsot B.I W hW
    obtain ⟨-, ⟨Φ, hΦ, hbd⟩, hrep⟩ := GlobalTheory.T.reproducing_formula_discreteSeries_test_growth B d h hd hn hloc hbig hfd T hT y f hf
    obtain ⟨c, hc, hcle⟩ := GlobalTheory.T.truncatedLeastLatticeSize_bounded_below_unipotentRadical B.I W x hW
    obtain ⟨hνfin, -, hνc, hνinv⟩ := hν
    have := hνfin
    obtain ⟨hfc, hfinv, -⟩ := hf
    have hae : ∀ᵐ m ∂ν, m ∈ B.I.NA W := mem_ae_iff.2 hνc
    have hbound : ∀ᵐ m ∂ν, ∀ g, ‖phe B d g * f (m * x * g)‖ ≤
        c⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) * |Φ g| := by
      filter_upwards [hae] with m hm g
      have ht : c ≤ tau1 B.I (m * x) := hcle m hm
      have htpos : 0 < tau1 B.I (m * x) := lt_of_lt_of_le hc ht
      have hA : 0 ≤ (tau1 B.I (m * x))⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) :=
        pow_nonneg (inv_nonneg.2 htpos.le) _
      have hpow : (tau1 B.I (m * x))⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) ≤ c⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) :=
        pow_le_pow_left₀ (inv_nonneg.2 htpos.le) (inv_anti₀ hc ht) _
      calc ‖phe B d g * f (m * x * g)‖ ≤ (tau1 B.I (m * x))⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) * Φ g :=
            hbd (m * x) g
        _ ≤ (tau1 B.I (m * x))⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) * |Φ g| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hA
        _ ≤ c⁻¹ ^ (2 * B.I.n ^ 2 * B.I.f) * |Φ g| := mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    obtain ⟨hint, heq⟩ := constTerm_repro (B.I.muA B.μf) ν f (phe B d) hfc
      (continuous_phe B d hd).measurable x _ (hΦ.abs.const_mul _) hbound hrep
    obtain ⟨v⟩ : Nonempty (InfinitePlace B.I.F) := inferInstance
    obtain ⟨Wv, hWv, hWvNA⟩ := GlobalTheory.T.realUnipotentRadical_embeds_adelicRadical B.I W v hW
    obtain ⟨νv, hνv⟩ := GlobalTheory.Dec.exists_isHaarSub_NW (B.I.ε v) Wv
    have hincl : ∀ n : UJ (B.I.ε v), incl B.I v n = (Pi.mulSingle v n, 1) := fun n => rfl
    have hN0 : IsClosed ((GlobalTheory.Dec.nwSub (B.I.ε v) Wv : Subgroup (UJ (B.I.ε v))) : Set (UJ (B.I.ε v))) := by
      rw [GlobalTheory.Dec.coe_nwSub]
      exact GlobalTheory.Dec.isClosed_NW _ _
    have hν0 : IsHaarSub ((GlobalTheory.Dec.nwSub (B.I.ε v) Wv : Subgroup (UJ (B.I.ε v))) : Set (UJ (B.I.ε v))) νv := by
      rw [GlobalTheory.Dec.coe_nwSub]
      exact hνv
    obtain ⟨hcl, hhaar⟩ := isHaarSub_map_emb (incl B.I v) (isClosedEmbedding_incl B.I v) _ hN0 νv hν0
    have hFm : Measurable (fun z : B.I.GA => ∫ m, f (m * z) ∂ν) :=
      ((hfc.comp (continuous_snd.mul continuous_fst)).stronglyMeasurable.integral_prod_right').measurable
    have hφm : Measurable (fun z : B.I.GA => phe B d (x⁻¹ * z)) :=
      ((continuous_phe B d hd).comp (continuous_const_mul x⁻¹)).measurable
    have hinvF : ∀ m ∈ (GlobalTheory.Dec.nwSub (B.I.ε v) Wv).map (incl B.I v), ∀ z,
        (fun z : B.I.GA => ∫ m', f (m' * z) ∂ν) (m * z) = (fun z : B.I.GA => ∫ m', f (m' * z) ∂ν) z := by
      intro m hm z
      obtain ⟨n0, hn0, rfl⟩ := Subgroup.mem_map.mp hm
      have hnw : n0 ∈ NW (B.I.ε v) Wv := by
        have h' : n0 ∈ ((GlobalTheory.Dec.nwSub (B.I.ε v) Wv : Subgroup _) : Set (UJ (B.I.ε v))) := hn0
        rwa [GlobalTheory.Dec.coe_nwSub] at h'
      have hNA : incl B.I v n0 ∈ B.I.NA W := by
        rw [hincl]
        exact hWvNA n0 hnw
      have h3 := hνinv (fun m' => f (m' * z))
        (fun γ hγ w => by simp only [mul_assoc]; exact hfinv γ hγ.1 (w * z)) (incl B.I v n0) hNA
      simpa only [mul_assoc] using h3
    have hfibv : ∀ z, ∫ m, (fun z : B.I.GA => phe B d (x⁻¹ * z)) (m * z) ∂(νv.map (incl B.I v)) = 0 := by
      intro z
      rw [(isClosedEmbedding_incl B.I v).measurableEmbedding.integral_map]
      have h4 := hfib v Wv hWv νv hνv x⁻¹ z
      simp only [hincl, mul_assoc] at h4 ⊢
      exact h4
    have h0 := GlobalTheory.T.weil_integral_vanishing_of_fibre_integrals B.I.GA (B.I.muA B.μf) _ _ hcl hhaar _ _ hFm hφm hinvF hint hfibv
    rw [heq]
    exact h0
  refine ⟨part1, ?_⟩
  intro W hW ν hν
  have hn : 1 ≤ B.I.n := one_le_of_isIsot B.I W hW
  have hbig32 : HBig B 32 h := by
    intro v
    have h1 : (0:ℝ) ≤ (B.I.n : ℝ) ^ 2 * Real.sqrt (rkR (B.I.ε v)) := by positivity
    nlinarith [hbig v, h1]
  obtain ⟨yv, Fc, -, hspan, hFc, -⟩ := GlobalTheory.T.kernelB' B d h hd hn hloc hbig32 hfd T hT
  have key : ∀ z ∈ Submodule.span ℂ (Set.range yv), ∃ g : B.I.GA → ℂ, IsContRep B z g := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact ⟨Fc i, hFc i⟩
    | zero =>
      refine ⟨0, ?_⟩
      unfold GlobalTheory.Dec.IsContRep
      exact ⟨continuous_zero, fun _ _ _ => rfl, Lp.coeFn_zero ..⟩
    | add a b _ _ iha ihb =>
      obtain ⟨ga, hca, hia, hea⟩ := iha
      obtain ⟨gb, hcb, hib, heb⟩ := ihb
      refine ⟨ga + gb, ?_⟩
      unfold GlobalTheory.Dec.IsContRep
      refine ⟨hca.add hcb, fun γ hγ w => ?_, (Lp.coeFn_add a b).trans (hea.add heb)⟩
      simp only [Pi.add_apply, hia γ hγ w, hib γ hγ w]
    | smul r a _ iha =>
      obtain ⟨ga, hca, hia, hea⟩ := iha
      refine ⟨r • ga, ?_⟩
      unfold GlobalTheory.Dec.IsContRep
      refine ⟨hca.const_smul r, fun γ hγ w => ?_, (Lp.coeFn_smul r a).trans (hea.const_smul r)⟩
      simp only [Pi.smul_apply, hia γ hγ w]
  have hz : T y ∈ Submodule.span ℂ (Set.range yv) := by
    rw [hspan]
    exact LinearMap.mem_range_self _ y
  obtain ⟨f, hf⟩ := key (T y) hz
  obtain ⟨-, -, -, hae⟩ := GlobalTheory.ExtContRep.ext_ae_eq_contRep B (T y) f hf
  obtain ⟨hνfin, -⟩ := id hν
  filter_upwards [hae ν hνfin] with x hx
  rw [integral_congr_ae hx]
  exact part1 f hf W hW ν hν x
end GlobalTheory.CuspCore
