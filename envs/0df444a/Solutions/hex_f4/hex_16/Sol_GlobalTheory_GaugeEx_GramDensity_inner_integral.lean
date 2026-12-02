-- Prove2me | solution 1 for GlobalTheory.GaugeEx.GramDensity.inner_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:38:22.442087+00:00
-- url     : https://prove2.me/submissions/15bd199b-0bc3-4419-86d2-570a17021798

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_94.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LrActScalar
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetConsColNeZero
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
import Definitions.hex_4b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitProps
import Definitions.hex_88.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompacts
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_4a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonal
import Theorems.hex_ac.hex_02.Thm_GlobalTheory_GaugeEx_GramDensity_lintegral_scale
import Theorems.hex_32.hex_c7.Thm_GlobalTheory_GaugeEx_GramDensity_continuous_pairOf
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_75.hex_66.Thm_Formalism_FN_GjScaling_lintegral_scale
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0a.hex_c4.Thm_GlobalTheory_GaugeEx_FibBasic_fibAt_basic
import Theorems.hex_13.hex_b8.Thm_GlobalTheory_GaugeEx_Polar_polar
import Theorems.hex_46.hex_7d.Thm_GlobalTheory_GaugeEx_Subst_subst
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
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.GramDensity
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R]
namespace GlobalTheory.GaugeEx.GramDensity
theorem _root_.solution (hσ : IsCMExt F E σ) (hR : Nice R) {M : ℕ}
    {J : Matrix (Fin (M + 1)) (Fin (M + 1)) E} {x : Fin 1 → Fin (M + 1) → E} {a : F}
    {B : Matrix (Fin (M + 1)) (Fin M) E} {J' : Matrix (Fin M) (Fin M) E} (hst : StepData σ J x a B J')
    {lam : Measure (R ⊗[F] E)} {ν : Measure R} (hl : lam.IsAddHaarMeasure) (hν : ν.IsAddHaarMeasure)
    {γ : R} (hγ : IsUnit γ) {m' : Measure (Fin 1 → Fin M → (R ⊗[F] E))}
    (hm' : FibAt R σ J' (tupMeas lam 1 M) ν γ m') (hgc : Continuous (gram3 R σ J))
    {n : (R ⊗[F] E) → R}
    (hn : ∀ (g : HA R σ J) (y : Fin 1 → Fin (M + 1) → (R ⊗[F] E)) (y' : Fin 1 → Fin M → (R ⊗[F] E)) (r r' : R) (t : (R ⊗[F] E)),
      g • ratTup (F := F) R x = y →
      gram3 R σ J ![algebraMap R (R ⊗[F] E) r • y 0, t • y 0 + algebraMap R (R ⊗[F] E) r' • pairOf R σ J B y g y' 1] =
        (r * r * algebraMap F R a, algebraMap R (R ⊗[F] E) (r * algebraMap F R a) * t, n t + r' * r' * qR R σ J' (y' 0)))
    {W : Set R} {ρ : R → R} (hW : MeasurableSet W) (hρ : ∀ b ∈ W, IsUnit (ρ b) ∧ ρ b * ρ b * γ = b)
    (φ : (Fin 2 → Fin (M + 1) → (R ⊗[F] E)) → ℝ≥0∞) (hφ : Measurable φ)
    {S : Set (R × (R ⊗[F] E) × R)} (hS : MeasurableSet S) (r b : R) (hb : r * r * algebraMap F R a = b) (u : (R ⊗[F] E))
    (hu : algebraMap R (R ⊗[F] E) (r * algebraMap F R a) * u = 1) (hSW : ∀ t d, (b, t, d) ∈ S → d - n (u * t) ∈ W)
    (g : HA R σ J) (y : Fin 1 → Fin (M + 1) → (R ⊗[F] E)) (hy : g • ratTup (F := F) R x = y) :
    ∫⁻ z, (gram3 R σ J ⁻¹' S).indicator φ ![algebraMap R (R ⊗[F] E) r • y 0, z] ∂(Measure.pi fun _ => lam) =
      (modu (R ⊗[F] E) (inclR R (consCol x B).det) : ℝ≥0∞) * ((modu (R ⊗[F] E) u : ℝ≥0∞) *
      ∫⁻ t, ∫⁻ d, ∫⁻ y', S.indicator 1 (b, t, d) * (wt F E R M (ρ (d - n (u * t))) : ℝ≥0∞) *
        φ (psi (algebraMap R (R ⊗[F] E) r) (u * t) (algebraMap R (R ⊗[F] E) (ρ (d - n (u * t)))) (pairOf R σ J B y g y')) ∂m' ∂ν ∂lam) := by
  have hFi : Measurable ((gram3 R σ J ⁻¹' S).indicator φ) := hφ.indicator (hgc.measurable hS)
  have hc2 : ∀ v : Fin (M + 1) → (R ⊗[F] E), Continuous fun z : Fin (M + 1) → (R ⊗[F] E) => ![v, z] := by
    intro v
    refine continuous_pi fun a => ?_
    fin_cases a
    · exact continuous_const
    · exact continuous_id
  rw [Subst.subst F E σ hσ R hR M J x a B J' hst lam hl g y hy
    (fun z => (gram3 R σ J ⁻¹' S).indicator φ ![algebraMap R (R ⊗[F] E) r • y 0, z]) (hFi.comp (hc2 _).measurable),
    lintegral_scale lam hl (IsUnit.of_mul_eq_one_right _ hu)]
  congr 2
  refine lintegral_congr fun t => ?_
  have hut : algebraMap R (R ⊗[F] E) (r * algebraMap F R a) * (u * t) = t := by rw [← mul_assoc, hu, one_mul]
  rw [Polar.polar F E σ R hR M J' lam ν γ m' hl hν hγ hm' W ρ hW hρ
    (fun y' => (gram3 R σ J ⁻¹' S).indicator φ
      ![algebraMap R (R ⊗[F] E) r • y 0, (u * t) • y 0 + pairOf R σ J B y g y' 1])
    (hFi.comp ((hc2 _).comp (continuous_const.add
      ((continuous_apply 1).comp (continuous_pairOf σ R J B y g)))).measurable) ?_]
  · rw [← lintegral_indicator hW, ← lintegral_sub_right_eq_self _ (n (u * t))]
    refine lintegral_congr fun d => ?_
    by_cases hd : d - n (u * t) ∈ W
    · rw [Set.indicator_of_mem hd, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
      have hq : ∀ᵐ y' ∂m', qR R σ J' (y' 0) = γ :=
        (FibBasic.fibAt_basic F E σ R hR M J' _ ν γ m' hν hγ hm').1
      refine lintegral_congr_ae (hq.mono fun y' hy' => ?_)
      have e1 : pairOf R σ J B y g (algebraMap R (R ⊗[F] E) (ρ (d - n (u * t))) • y') 1 =
          algebraMap R (R ⊗[F] E) (ρ (d - n (u * t))) • pairOf R σ J B y g y' 1 := by
        simp [pairOf, Matrix.mulVec_smul]
      have e2 := hn g y y' r (ρ (d - n (u * t))) (u * t) hy
      rw [hb, hut, hy', (hρ _ hd).2, add_sub_cancel] at e2
      simp only [e1]
      by_cases hm : (b, t, d) ∈ S
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (by rw [Set.mem_preimage, e2]; exact hm)]
        simp only [Pi.one_apply, one_mul]
        rfl
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (by rw [Set.mem_preimage, e2]; exact hm)]
        simp
    · rw [Set.indicator_of_notMem hd, Set.indicator_of_notMem fun hm => hd (hSW t d hm)]
      simp
  · intro y' hy'
    refine Set.indicator_of_notMem (fun hm => hy' ?_) _
    have e2 := hn g y y' r 1 (u * t) hy
    rw [hb, hut, map_one, one_smul, one_mul, one_mul] at e2
    rw [Set.mem_preimage, e2] at hm
    simpa using hSW _ _ hm
end GlobalTheory.GaugeEx.GramDensity
