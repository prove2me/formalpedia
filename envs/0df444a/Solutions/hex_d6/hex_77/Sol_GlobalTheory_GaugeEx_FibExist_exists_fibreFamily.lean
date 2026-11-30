-- Prove2me | solution 1 for GlobalTheory.GaugeEx.FibExist.exists_fibreFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:41:41.453452+00:00
-- url     : https://prove2.me/submissions/007a42ea-8d5c-4109-b861-e5c346033b31

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_18.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFibreFamilyHermitianLengthInfiniteAdeles
import Theorems.hex_fc.hex_80.Thm_GlobalTheory_GaugeEx_FibExist_isUnit_of_mul_inverse
import Theorems.hex_68.hex_84.Thm_GlobalTheory_GaugeEx_FibExist_isUnit_inv
import Theorems.hex_78.hex_eb.Thm_GlobalTheory_GaugeEx_FibExist_isOpen_isUnit
import Theorems.hex_bd.hex_f0.Thm_GlobalTheory_GaugeEx_FibExist_continuousOn_inverse
import Theorems.hex_6a.hex_15.Thm_GlobalTheory_GaugeEx_FibExist_exists_measurable_eqOn
import Theorems.hex_09.hex_c4.Thm_GlobalTheory_GaugeEx_FibExist_measurable_inverse
import Theorems.hex_b8.hex_8b.Thm_GlobalTheory_GaugeEx_FibExist_exists_compact_pull
import Theorems.hex_a0.hex_dd.Thm_GlobalTheory_GaugeEx_FibExist_exists_avg_const
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_GaugeEx_modu_basic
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.FibExist
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
variable [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R]
  [BorelSpace R]
variable {V : Type} [AddCommGroup V] [Module R V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul R V] [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V]
  [MeasurableSpace V] [BorelSpace V]
namespace GlobalTheory.GaugeEx.FibExist
theorem _root_.solution (hR : Nice R) (μ : Measure V) [μ.IsAddHaarMeasure]
    (ν : Measure R) [hν : ν.IsAddHaarMeasure] (q : V → R) (hq : Continuous q)
    (hq2 : ∀ (c : R) (x : V), q (c • x) = c ^ 2 * q x) (h0 : ∀ᵐ x ∂μ, IsUnit (q x)) :
    ∃ fib : R → Measure V, IsFibreFamily μ q id Set.univ ν {c | IsUnit c} fib := by
  obtain ⟨-, -, ho, U₀, hU₀, h1, s₀, hs₀, -, hss₀⟩ := hR
  have hUn := isOpen_isUnit ho
  have hic := continuousOn_inverse ho
  have him := measurable_inverse ho
  obtain ⟨hm1, -, -, hm4⟩ := modu_basic R

  obtain ⟨U, hU, h1U, hUu, s, hsm, hs, hss⟩ : ∃ U : Set R, IsOpen U ∧ (1 : R) ∈ U ∧
      (∀ u ∈ U, IsUnit u) ∧ ∃ s : R → R, Measurable s ∧ ContinuousOn s U ∧
      ∀ u ∈ U, s u ^ 2 = u := by
    obtain ⟨s, hsm, hs, -⟩ := exists_measurable_eqOn (0 : R) hU₀ hs₀
    refine ⟨U₀ ∩ {a | IsUnit a}, hU₀.inter hUn, ⟨h1, isUnit_one⟩, fun u hu => hu.2, s, hsm,
      (hs₀.congr hs).mono Set.inter_subset_left, fun u hu => ?_⟩
    rw [hs u hu.1, sq, hss₀ u hu.1]
  obtain ⟨S, hS, h1S, hSU⟩ := exists_compact_subset hU h1U
  have hsu : ∀ u ∈ S, IsUnit (s u) := fun u hu =>
    (isUnit_pow_iff two_ne_zero).1 (by rw [hss u (hSU hu)]; exact hUu u (hSU hu))

  obtain ⟨ψ, hψ, hψS, hψ1, hψ0⟩ : ∃ ψ : R → ℝ≥0, Continuous ψ ∧ (∀ u, ψ u ≠ 0 → u ∈ S) ∧
      (∀ u, ψ u ≤ 1) ∧ ψ 1 ≠ 0 := by
    obtain ⟨f, f1, f0, -, f01⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_singleton (x := (1 : R))) (isOpen_interior (s := S)).isClosed_compl
      (Set.disjoint_singleton_left.2 fun h => h h1S)
    refine ⟨fun u => (f u).toNNReal, continuous_real_toNNReal.comp f.continuous, fun u hu => ?_,
      fun u => Real.toNNReal_le_one.2 (f01 u).2, ?_⟩
    · by_contra h
      exact hu (by show (f u).toNNReal = 0; rw [f0 (fun h' => h (interior_subset h'))]; simp)
    · show (f 1).toNNReal ≠ 0
      rw [f1 rfl]; simp

  have hωc : ContinuousOn (fun a : R => modu R (Ring.inverse a)) {a | IsUnit a} :=
    (hm4 ho).comp hic fun a ha => isUnit_inv ha
  obtain ⟨ω, hωm, hω, -⟩ := exists_measurable_eqOn (0 : ℝ≥0) hUn hωc
  have hωc' : ContinuousOn ω {a | IsUnit a} := hωc.congr hω
  obtain ⟨C, hC0, hCt, hC⟩ := exists_avg_const ho μ ν hS hsm (hs.mono hSU) hsu hψ hψS hψ1 hψ0
  let r : R → V → R := fun t x => t * Ring.inverse (q x)
  have hrm : Measurable fun p : R × V => r p.1 p.2 :=
    measurable_fst.mul (him.comp (hq.measurable.comp measurable_snd))
  let k : R → V → ℝ≥0 := fun t x => ψ (r t x) * ω (q x)
  have hkm : Measurable fun p : R × V => k p.1 p.2 :=
    (hψ.measurable.comp hrm).mul (hωm.comp (hq.measurable.comp measurable_snd))
  let g : R → V → V := fun t x => s (r t x) • x
  have hgm : Measurable fun p : R × V => g p.1 p.2 := (hsm.comp hrm).smul measurable_snd
  have hkt : ∀ t, Measurable (k t) := fun t => hkm.comp measurable_prodMk_left
  have hgt : ∀ t, Measurable (g t) := fun t => hgm.comp measurable_prodMk_left
  have hkS : ∀ t x, k t x ≠ 0 → r t x ∈ S := fun t x h => hψS _ (left_ne_zero_of_mul h)
  have hqu : ∀ t x, r t x ∈ S → IsUnit (q x) := fun t x h => isUnit_of_mul_inverse (hUu _ (hSU h))
  have hrq : ∀ t x, r t x ∈ S → r t x * q x = t := fun t x h => by
    simp only [r]
    rw [mul_assoc, Ring.inverse_mul_cancel _ (hqu t x h), mul_one]
  refine ⟨fun t => C⁻¹ • (μ.withDensity fun x => k t x).map (g t), fun t => ?_, fun φ hφ => ?_,
    fun φ hφ hc _ => ?_⟩
  · have hA : MeasurableSet (q ⁻¹' {id t} ∩ Set.univ)ᶜ :=
      (((isClosed_singleton.preimage hq).measurableSet).inter MeasurableSet.univ).compl
    rw [Measure.smul_apply, Measure.map_apply (hgt t) hA, withDensity_apply _ (hgt t hA),
      setLIntegral_congr_fun (g := fun _ => 0) (hgt t hA), lintegral_zero, smul_zero]
    intro x hx
    by_contra h
    have h' := hkS t x (fun h2 => h (by simp [h2]))
    refine hx ⟨?_, trivial⟩
    show q (s (r t x) • x) = t
    rw [hq2, hss _ (hSU h'), hrq t x h']
  · have hj : Measurable fun p : R × V => (k p.1 p.2 : ℝ≥0∞) * φ (g p.1 p.2) :=
      hkm.coe_nnreal_ennreal.mul (hφ.comp hgm)
    have inner : ∀ t, ∫⁻ v, φ v ∂(C⁻¹ • (μ.withDensity fun x => k t x).map (g t)) =
        C⁻¹ * ∫⁻ x, k t x * φ (g t x) ∂μ := fun t => by
      rw [lintegral_smul_measure, lintegral_map hφ (hgt t), smul_eq_mul]
      exact congrArg _
        (lintegral_withDensity_eq_lintegral_mul _ (hkt t).coe_nnreal_ennreal (hφ.comp (hgt t)))
    simp only [inner]
    have hj2 : Measurable fun p : V × R => (ψ p.2 : ℝ≥0∞) * φ (s p.2 • p.1) :=
      (hψ.measurable.comp measurable_snd).coe_nnreal_ennreal.mul
        (hφ.comp ((hsm.comp measurable_snd).smul measurable_fst))
    have step : ∀ᵐ x ∂μ, ∫⁻ t, k t x * φ (g t x) ∂ν = ∫⁻ u, ψ u * φ (s u • x) ∂ν := by
      filter_upwards [h0] with x hx
      have hgx : Measurable fun u => (ψ u : ℝ≥0∞) * φ (s u • x) := hj2.comp measurable_prodMk_left
      have hmul : Measurable fun z : R => Ring.inverse (q x) * z := measurable_const.mul measurable_id
      conv_rhs => rw [(hm1 _ (isUnit_inv hx)).2 ν hν]
      rw [lintegral_smul_measure, lintegral_map hgx hmul, ← hω _ hx, ENNReal.smul_def, smul_eq_mul,
        ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      refine lintegral_congr fun t => ?_
      simp only [k, g, r, mul_comm t, ENNReal.coe_mul]
      ring
    rw [Measure.restrict_univ, lintegral_const_mul _ hj.lintegral_prod_right',
      lintegral_lintegral_swap hj.aemeasurable, lintegral_congr_ae step,
      lintegral_lintegral_swap hj2.aemeasurable]
    have e : ∀ u, ∫⁻ x, ψ u * φ (s u • x) ∂μ = ψ u * ∫⁻ x, φ (s u • x) ∂μ := fun u =>
      lintegral_const_mul _ (hφ.comp (continuous_const_smul (s u)).measurable)
    simp only [e]
    rw [hC φ hφ, ← mul_assoc, ENNReal.inv_mul_cancel hC0 hCt, one_mul]
  · obtain ⟨K, hK, hKp⟩ := exists_compact_pull ho hS (hs.mono hSU) hsu hc.isCompact
    obtain ⟨c, hcb⟩ := hφ.bounded_above_of_compact_support hc
    have hFm : ∀ t, AEStronglyMeasurable (fun x => k t x • φ (g t x)) μ := fun t =>
      ((hkt t).coe_nnreal_real.mul (hφ.measurable.comp (hgt t))).aestronglyMeasurable
    have hbound : ∀ T : Set R, IsCompact T → T ⊆ {a | IsUnit a} →
        ∃ b : V → ℝ, Integrable b μ ∧ ∀ t ∈ T, ∀ x, ‖k t x • φ (g t x)‖ ≤ b x := by
      intro T hT hTu
      have hA : IsCompact ((fun p : R × R => p.1 * p.2) '' ((Ring.inverse '' S) ×ˢ T)) :=
        ((hS.image_of_continuousOn (hic.mono fun u hu => hUu u (hSU hu))).prod hT).image
          continuous_mul
      obtain ⟨B, hB⟩ := (hA.image_of_continuousOn (hωc'.mono (by
        rintro _ ⟨⟨_, t⟩, ⟨⟨u, hu, rfl⟩, ht⟩, rfl⟩
        exact (isUnit_inv (hUu u (hSU hu))).mul (hTu ht)))).bddAbove
      have hc0 : 0 ≤ c := (norm_nonneg _).trans (hcb 0)
      refine ⟨K.indicator fun _ => B * c, ?_, fun t ht x => ?_⟩
      · rw [integrable_indicator_iff hK.measurableSet]
        exact integrableOn_const hK.measure_lt_top.ne
      by_cases hk : k t x = 0
      · rw [hk, zero_smul, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) x
      have h' := hkS t x hk
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, NNReal.smul_def, smul_eq_mul, norm_mul]
        refine mul_le_mul ?_ (hcb _) (norm_nonneg _) B.coe_nonneg
        have hωB : ω (q x) ≤ B := by
          refine hB ⟨_, ⟨(Ring.inverse (r t x), t), ⟨⟨_, h', rfl⟩, ht⟩, ?_⟩, rfl⟩
          show Ring.inverse (r t x) * t = q x
          nth_rewrite 2 [← hrq t x h']
          rw [← mul_assoc, Ring.inverse_mul_cancel _ (hUu _ (hSU h')), one_mul]
        rw [NNReal.norm_eq, NNReal.coe_le_coe, ← one_mul B]
        exact mul_le_mul' (hψ1 _) hωB
      · rw [Set.indicator_of_notMem hx,
          image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hKp _ h' x h))]
        simp
    refine ⟨fun t ht => ?_, fun t₀ ht₀ => ?_⟩
    · refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 hC0)
      rw [integrable_map_measure hφ.aestronglyMeasurable (hgt t).aemeasurable,
        integrable_withDensity_iff_integrable_smul (hkt t)]
      obtain ⟨b, hb, hb'⟩ := hbound {t} isCompact_singleton (Set.singleton_subset_iff.2 ht)
      exact Integrable.mono' hb (hFm t) (Filter.Eventually.of_forall (hb' t rfl))
    · have e : ∀ t, ∫ v, φ v ∂(C⁻¹ • (μ.withDensity fun x => k t x).map (g t)) =
          C⁻¹.toReal * ∫ x, k t x • φ (g t x) ∂μ := fun t => by
        rw [integral_smul_measure, integral_map (hgt t).aemeasurable hφ.aestronglyMeasurable,
          integral_withDensity_eq_integral_smul (hkt t), smul_eq_mul]
      simp only [e]
      obtain ⟨T, hT, htT, hTu⟩ := exists_compact_subset hUn ht₀
      obtain ⟨b, hb, hb'⟩ := hbound T hT hTu
      refine (ContinuousAt.const_mul ?_ _).continuousWithinAt
      refine continuousAt_of_dominated (bound := b) (Filter.Eventually.of_forall hFm) ?_ hb ?_
      · filter_upwards [mem_interior_iff_mem_nhds.1 htT] with t ht
        exact Filter.Eventually.of_forall (hb' t ht)
      · refine Filter.Eventually.of_forall fun x => ?_
        have hcu : Continuous fun u : R => ((ψ u * ω (q x) : ℝ≥0) : ℝ) * φ (s u • x) := by
          refine ContinuousOn.continuous_of_tsupport_subset (s := U) ?_ hU ?_
          · exact (NNReal.continuous_coe.comp (hψ.mul continuous_const)).continuousOn.mul
              (hφ.comp_continuousOn (hs.smul continuousOn_const))
          · refine Set.Subset.trans (closure_minimal (fun u hu => hψS u fun h => ?_) hS.isClosed) hSU
            exact (Function.mem_support.1 hu) (by simp [h])
        exact (hcu.comp (continuous_id.mul continuous_const)).continuousAt
end GlobalTheory.GaugeEx.FibExist
