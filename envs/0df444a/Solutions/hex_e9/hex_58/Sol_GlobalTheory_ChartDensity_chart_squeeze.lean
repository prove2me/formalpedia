-- Prove2me | solution 1 for GlobalTheory.ChartDensity.chart_squeeze
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:18:11.882077+00:00
-- url     : https://prove2.me/submissions/f3ce3d26-59d9-42d1-937a-546a08d222fd

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Theorems.hex_fd.hex_93.Thm_GlobalTheory_ChartDensity_norm_le_of_strict
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.ChartDensity
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory.ChartDensity
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : Set A) (J : V →L[ℝ] A) (P : A →L[ℝ] V) (hP : ∀ x, P (J x) = x)
    (Λ : A → V) (hΛ : HasStrictFDerivAt Λ P 1) (hl : ∀ᶠ x in 𝓝 (0 : V), Λ (NormedSpace.exp (J x)) = x)
    (hr : ∀ᶠ g in 𝓝 (1 : A), g ∈ S → NormedSpace.exp (J (Λ g)) = g)
    (Φ : E → A) (L : E ≃L[ℝ] V) (hΦ0 : Φ 0 = 1) (hΦS : ∀ᶠ x in 𝓝 (0 : E), Φ x ∈ S)
    (hΦ : HasStrictFDerivAt Φ (J.comp (L : E →L[ℝ] V)) 0) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      (fun x => NormedSpace.exp (J x)) '' (L '' Metric.ball 0 ((1 - ε) * r)) ⊆ Φ '' Metric.ball 0 r ∧
      Φ '' Metric.ball 0 r ⊆ (fun x => NormedSpace.exp (J x)) '' (L '' Metric.ball 0 ((1 + ε) * r)) := by
  have L1 : Λ 1 = 0 := by simpa using hl.self_of_nhds
  set ψ : E → E := fun x => L.symm (Λ (Φ x)) with hψ
  have d : HasStrictFDerivAt ψ (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) 0 := by
    have d1 := HasStrictFDerivAt.comp (g := Λ) (f := Φ) (0 : E) (hΦ0 ▸ hΛ) hΦ
    have d2 := (L.symm : V →L[ℝ] E).hasStrictFDerivAt.comp 0 d1
    refine HasStrictFDerivAt.congr_fderiv d2 ?_
    ext x; simp [hP]
  have ψ0 : ψ 0 = 0 := by simp [hψ, hΦ0, L1]
  have di := d.to_localInverse
  have dr := d.eventually_right_inverse
  have i0 := d.localInverse_apply_image
  rw [ψ0] at di dr i0
  have t : Tendsto Φ (𝓝 0) (𝓝 1) := hΦ0 ▸ hΦ.continuousAt.tendsto
  have hE : ∀ᶠ x in 𝓝 (0 : E), NormedSpace.exp (J (L (ψ x))) = Φ x := by
    filter_upwards [t.eventually hr, hΦS] with x a b
    simpa [hψ] using a b
  obtain ⟨δ1, hδ1, k1⟩ := Metric.eventually_nhds_iff_ball.1
    (hE.and ((norm_le_of_strict ψ d ψ0 h0).and (dr.and (norm_le_of_strict _ di i0 h0))))
  filter_upwards [Ioo_mem_nhdsGT hδ1] with r hr
  obtain ⟨r0, r1⟩ := hr
  have er : 0 < ε * r := by positivity
  constructor
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [mem_ball_zero_iff] at hy
    obtain ⟨-, -, a, b⟩ := k1 y (by rw [mem_ball_zero_iff]; linarith)
    have c : (1 + ε) * ‖y‖ < (1 + ε) * ((1 - ε) * r) := by gcongr
    have : 0 < ε * (ε * r) := by positivity
    have hx : ‖d.localInverse ψ _ _ y‖ < r := by nlinarith
    refine ⟨_, mem_ball_zero_iff.2 hx, ?_⟩
    rw [← (k1 _ (by rw [mem_ball_zero_iff]; linarith)).1, a]
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff] at hx
    obtain ⟨a, b, -, -⟩ := k1 x (by rw [mem_ball_zero_iff]; linarith)
    refine ⟨_, ⟨ψ x, ?_, rfl⟩, a⟩
    rw [mem_ball_zero_iff]
    exact b.trans_lt (by gcongr)
end GlobalTheory.ChartDensity
