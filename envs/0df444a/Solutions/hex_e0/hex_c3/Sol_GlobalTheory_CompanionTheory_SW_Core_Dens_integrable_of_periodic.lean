-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.Dens.integrable_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:41:04.831983+00:00
-- url     : https://prove2.me/submissions/e7d396ab-8245-412c-aa60-08d18e8c0b86

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_2a.hex_e1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DenominatorPowerSummableStatement
import Definitions.hex_dd.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FourierCoefficientGrowthBoundStatement
import Definitions.hex_21.hex_45.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilOperatorIntegralInvarianceStatement
import Definitions.hex_a4.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDualStatement
import Definitions.hex_0f.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PositiveDefiniteDensityStatement
import Definitions.hex_09.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SchurFunctionWhittakerEquivariant
import Theorems.hex_a5.hex_71.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_hs_add
import Theorems.hex_a1.hex_c5.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_hs_neg
import Theorems.hex_6b.hex_46.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_hs_zero
import Theorems.hex_f5.hex_a0.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_hs_alg
import Theorems.hex_ba.hex_89.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_hs_sub_oh
import Theorems.hex_84.hex_4f.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_hs_isOpen
import Theorems.hex_fe.hex_ae.Thm_GlobalTheory_CompanionTheory_SW_Core_Dens_hs_alg_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ba.hex_4d.Thm_GlobalTheory_T_denominator_power_summable
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_T_mem_Oh_iff_and_nat_mul_properties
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
import Theorems.hex_e3.hex_a3.Thm_PI_VolStabS_HasDens_sub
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
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.Dens
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Core.Dens
theorem _root_.solution [MeasurableSpace (A F)] [BorelSpace (A F)] (lf : Measure (A F))
    (hlf : lf.IsAddHaarMeasure) (h1 : lf (Oh F) = 1) (f : A F → ℂ) {N : ℕ} (hN : 0 < N)
    (hper : ∀ x ∈ Oh F, ∀ y, f (y + (N : A F) * x) = f y) {C : ℝ} {M : ℕ} (hM : 3 ≤ M)
    (hdec : ∀ b : F, ‖f (algebraMap F (A F) b)‖ ≤ C * ((den b : ℝ) ^ M)⁻¹) : Integrable f lf := by
  haveI := hlf
  haveI : SecondCountableTopology (A F) := (GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F).2.1
  have hdense : DenseRange (algebraMap F (A F)) := (GlobalTheory.T.mem_Oh_iff_and_nat_mul_properties F).2.2.2.2.2.1
  have hHo : IsOpen (Hs F N) := hs_isOpen hN
  let st := congN F N
  let s : Set F := Set.range (fun q : Quotient st => q.out)
  have hs : ∀ b ∈ s, ∀ b' ∈ s, (∃ r : 𝓞 F, b - b' = (N : F) * (r : F)) → b = b' := by
    rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ h
    have : q = q' := Quotient.out_equiv_out.1 h
    rw [this]
  have hsum := ((GlobalTheory.T.denominator_power_summable F M hM N hN).2.2 s hs)
  have hden0 := (GlobalTheory.T.denominator_power_summable F M hM N hN).2.1
  have hscount : Countable s := by
    have hc := hsum.countable_support
    have : Function.support (fun b : s => ((den (b : F) : ℝ) ^ M)⁻¹) = Set.univ := by
      ext b
      have := hden0 b
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      positivity
    rw [this] at hc
    exact Set.countable_univ_iff.1 hc
  let T : s → Set (A F) := fun b => {y | y - algebraMap F (A F) (b : F) ∈ Hs F N}
  have hTo : ∀ b, IsOpen (T b) := fun b => hHo.preimage (continuous_id.sub continuous_const)
  have hTd : Pairwise (Function.onFun Disjoint T) := by
    intro b b' hne
    refine Set.disjoint_left.2 fun y hy hy' => hne (Subtype.ext ?_)
    have h : algebraMap F (A F) ((b : F) - (b' : F)) ∈ Hs F N := by
      have := hs_add hy' (hs_neg hy)
      convert this using 1
      rw [map_sub]; ring
    exact hs _ b.2 _ b'.2 (hs_alg_iff hN h)
  have hTc : ⋃ b, T b = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    have hW : IsOpen {z : A F | z - y ∈ Hs F N} := hHo.preimage (continuous_id.sub continuous_const)
    obtain ⟨b', hb'⟩ := hdense.exists_mem_open hW ⟨y, by simpa using hs_zero N⟩
    let q : Quotient st := Quotient.mk st b'
    obtain ⟨r, hr⟩ : st.r q.out b' := Quotient.mk_out (s := st) b'
    refine Set.mem_iUnion.2 ⟨⟨q.out, q, rfl⟩, ?_⟩
    have h2 : algebraMap F (A F) ((N : F) * (r : F)) ∈ Hs F N := hs_alg N r
    show y - algebraMap F (A F) q.out ∈ Hs F N
    have h3 : q.out = b' + (N : F) * (r : F) := by rw [← hr]; ring
    have h4 := hs_neg (hs_add hb' h2)
    convert h4 using 1
    rw [h3, map_add]; ring
  have hconst : ∀ b : s, ∀ y ∈ T b, f y = f (algebraMap F (A F) (b : F)) := by
    intro b y hy
    obtain ⟨u, hu, he⟩ := hy
    have : y = algebraMap F (A F) (b : F) + (N : A F) * u := by rw [← he]; ring
    rw [this, hper u hu]
  have hcont : Continuous f := by
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun y => ?_)
    refine ⟨{z | z - y ∈ Hs F N}, hHo.preimage (continuous_id.sub continuous_const), by simpa using hs_zero N, ?_⟩
    intro z hz
    obtain ⟨u, hu, he⟩ := hz
    have : z = y + (N : A F) * u := by rw [← he]; ring
    rw [this, hper u hu]
  have hmeasT : ∀ b, lf (T b) ≤ 1 := by
    intro b
    have : lf (T b) = lf (Hs F N) := by
      have := measure_preimage_add_right lf (-algebraMap F (A F) (b : F)) (Hs F N)
      rw [← this]
      congr 1
      ext y
      simp [T, sub_eq_add_neg]
    rw [this, ← h1]
    exact measure_mono fun x hx => hs_sub_oh hx
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  have hnn : ∀ b : s, 0 ≤ C * ((den (b : F) : ℝ) ^ M)⁻¹ := fun b => (norm_nonneg _).trans (hdec b)
  have hb : ∫⁻ y, ‖f y‖ₑ ∂lf ≤ ENNReal.ofReal (∑' b : s, C * ((den (b : F) : ℝ) ^ M)⁻¹) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hnn (hsum.mul_left C)]
    calc ∫⁻ y, ‖f y‖ₑ ∂lf = ∫⁻ y in ⋃ b, T b, ‖f y‖ₑ ∂lf := by rw [hTc, Measure.restrict_univ]
      _ = ∑' b, ∫⁻ y in T b, ‖f y‖ₑ ∂lf := lintegral_iUnion (fun b => (hTo b).measurableSet) hTd _
      _ ≤ ∑' b : s, ENNReal.ofReal (C * ((den (b : F) : ℝ) ^ M)⁻¹) := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        calc ∫⁻ y in T b, ‖f y‖ₑ ∂lf = ∫⁻ _ in T b, ‖f (algebraMap F (A F) (b : F))‖ₑ ∂lf :=
              setLIntegral_congr_fun (hTo b).measurableSet fun y hy => by rw [hconst b y hy]
          _ = ‖f (algebraMap F (A F) (b : F))‖ₑ * lf (T b) := by rw [setLIntegral_const]
          _ ≤ ‖f (algebraMap F (A F) (b : F))‖ₑ * 1 := by gcongr; exact hmeasT b
          _ ≤ ENNReal.ofReal (C * ((den (b : F) : ℝ) ^ M)⁻¹) := by
              rw [mul_one, ← ofReal_norm_eq_enorm]
              exact ENNReal.ofReal_le_ofReal (hdec b)
  exact lt_of_le_of_lt hb ENNReal.ofReal_lt_top
end GlobalTheory.CompanionTheory.SW.Core.Dens
