-- Prove2me | solution 1 for GlobalTheory.FrameMeasureClosed.frameMeas_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:59:01.909019+00:00
-- url     : https://prove2.me/submissions/7ecd3aa8-19b5-4002-878e-c209b15946a2

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_6c.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPf
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_b1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DetOfBlockTriangularInjective
import Definitions.hex_bf.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DetMulStrictLowerEqOne
import Definitions.hex_55.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableAtAdjugate
import Definitions.hex_ec.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ChangeDifferentiableOn
import Definitions.hex_94.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralLeOfSection
import Definitions.hex_2d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LintegralImageLeConst
import Definitions.hex_84.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasurableSetBorSat
import Definitions.hex_e6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MeasureStatements
import Theorems.hex_12.hex_29.Thm_GlobalTheory_FrameLoc_contDiff_lowPart
import Theorems.hex_36.hex_8a.Thm_GlobalTheory_FrameLoc_contDiff_theta
import Theorems.hex_3b.hex_34.Thm_GlobalTheory_FrameLoc_continuous_upPart
import Theorems.hex_67.hex_34.Thm_GlobalTheory_FrameLoc_eq_of_parts
import Theorems.hex_bb.hex_d7.Thm_GlobalTheory_FrameLoc_lintegral_image_le_const
import Theorems.hex_bb.hex_b7.Thm_GlobalTheory_FrameLoc_lowPart_apply
import Theorems.hex_70.hex_e2.Thm_GlobalTheory_FrameLoc_lowPart_glue
import Theorems.hex_5c.hex_5b.Thm_GlobalTheory_FrameLoc_measurableSet_Bor
import Theorems.hex_92.hex_66.Thm_GlobalTheory_FrameLoc_upPart_glue
import Theorems.hex_ce.hex_66.Thm_GlobalTheory_FrameMeas_frameMeas_of_local
import Theorems.hex_2d.hex_de.Thm_GlobalTheory_FrameMeasureClosed_kapGG_holds
import Theorems.hex_80.hex_55.Thm_GlobalTheory_FrameSplit_frameSplit
import Theorems.hex_d2.hex_47.Thm_GlobalTheory_MeasInv_change_differentiableOn
import Theorems.hex_a4.hex_41.Thm_GlobalTheory_MeasInv_change_image
import Theorems.hex_90.hex_67.Thm_GlobalTheory_MeasInv_change_injOn
import Theorems.hex_12.hex_28.Thm_GlobalTheory_MeasInv_densF_change
import Theorems.hex_f6.hex_b7.Thm_GlobalTheory_MeasInv_differentiable_cpt
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_MeasInv_isOpen_overlap
import Theorems.hex_b9.hex_f1.Thm_GlobalTheory_MeasInv_lintegral_muF_overlap
import Theorems.hex_c4.hex_53.Thm_GlobalTheory_NormFactor_nfac_transform
import Theorems.hex_e2.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_luData_of
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_6c.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_orth_mem_dom
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_be.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_cd_cpt
import Theorems.hex_4f.hex_9b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_densF_continuousOn
import Theorems.hex_84.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_densF_pos
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_d0.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_measurable_densF
import Theorems.hex_16.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_lu_holds
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
import Theorems.hex_b1.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalFrameDomain_rmul_mem_dom
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace GlobalTheory
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
  MeasureTheory Topology ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf MeasInv
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem measInv_of_jacobian (hK : KapGGStatement (E := E))
    (hN : NfacRmulStatement (E := E) ∧ NfacLactStatement (E := E) ∧ PnormInvStatement (E := E)) :
    MeasInvStatement (E := E) := by
  intro r X x0 x1 h0 h1 φ hφ hinv
  obtain ⟨D0⟩ := luData_of lu_holds X x0 h0
  obtain ⟨D1⟩ := luData_of lu_holds X x1 h1
  have hmeas : Measurable fun w => ENNReal.ofReal (densF X x1 w) * φ (cpt X x1 w) :=
    (OntoC.measurable_densF X x1).mul (hφ.comp (differentiable_cpt x1).continuous.measurable)
  rw [lintegral_muF_overlap h0 D0 D1, lintegral_muF_overlap h1 D1 D0, ← change_image D0 D1,
    I.cov (nd X) _ _ _ (isOpen_overlap D1) (change_differentiableOn D1) (change_injOn D0 D1) hmeas]
  have hdet := hK r X x0 x1 1 _ _ (fun z => D1.bOf (cpt X x0 z)) (isOpen_overlap D1)
    (change_differentiableOn D1) fun z hz => by
      obtain ⟨-, hb, he⟩ := D1.split _ hz.1 hz.2
      exact ⟨hz.1, hb, by rw [FundSetPf.lact_one]; exact he⟩
  refine setLIntegral_congr_fun (isOpen_overlap D1).measurableSet fun z hz => ?_
  obtain ⟨hw, hb, he⟩ := D1.split _ hz.1 hz.2
  have hd : LinearMap.det (fderiv ℂ (fun z => D1.zOf (cpt X x0 z)) z : V (nd X) →ₗ[ℂ] V (nd X)) =
      bchar (kapW X) (D1.bOf (cpt X x0 z)) := hdet z hz
  have hφe : φ (cpt X x0 z) = φ (cpt X x1 (D1.zOf (cpt X x0 z))) := by
    rw [← hinv _ hw _ hb, ← he]
  beta_reduce
  rw [hd, densF_change hN.1 h0 h1 hz.1 hw hb he, ENNReal.ofReal_mul (by positivity), hφe, mul_assoc]
end GlobalTheory
end
section
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
namespace GlobalTheory.FrameMeasureClosed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem measInv_holds : MeasInvStatement (E := E) :=
  GlobalTheory.measInv_of_jacobian kapGG_holds GlobalTheory.NormFactor.nfac_transform
end GlobalTheory.FrameMeasureClosed
end
section
namespace GlobalTheory
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
  MeasureTheory Topology GlobalTheory.FrameLoc
open scoped ContDiff ENNReal Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem frame_measure_local :
    (∀ (r : ℕ) (X : Data E r) (R : ℝ), ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ g : V (nd X) → ℝ≥0∞, Measurable g → ∫⁻ y in {y : Frame X.Ψ r | ∀ τ a c, ¬ c < a → ‖y τ a c‖ ≤ R}, g (WithLp.toLp 2 fun j => y ((Fintype.equivFin (Ent X)).symm j).1 ((Fintype.equivFin (Ent X)).symm j).2.1.1 ((Fintype.equivFin (Ent X)).symm j).2.1.2) ≤ K * ∫⁻ z, g z) → (∀ (r : ℕ) (X : Data E r) (x1 : Frame X.Ψ r), IsOrth X x1 → ∀ b1 ∈ Bor X.Ψ r, ∃ U ∈ 𝓝 (rmul x1 b1), ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ G : Frame X.Ψ r → ℝ≥0∞, Measurable G → (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, G (rmul x b) = G x) → ∫⁻ x in U, G x ≤ K * ∫⁻ z, G (cpt X x1 z) ∂muF X x1) := by
  intro H r X x1 hx1 b1 hb1
  obtain ⟨Δ, zOf, bOf, hΔ, -, hz, hb, hsplit, huniq⟩ := lu_holds r X x1 hx1
  have h0 : (0 : V (nd X)) ∈ OmF X x1 := IW.zero_mem_OmF X x1 hx1
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, Metric.closedBall (0 : V (nd X)) ρ ⊆ OmF X x1 :=
    Metric.nhds_basis_closedBall.mem_iff.1 ((OntoB.isOpen_OmF X x1).mem_nhds h0)
  obtain ⟨z0, hz0, hmin⟩ := (isCompact_closedBall (0 : V (nd X)) ρ).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hρ.le⟩ (OntoB.densF_continuousOn.mono hball)
  have hc : 0 < densF X x1 z0 := OntoB.densF_pos (hball hz0)
  set R : ℝ := ‖b1‖ + 1 with hR
  set A : Set (Frame X.Ψ r) := {y | ∀ τ a c, ¬ c < a → ‖y τ a c‖ ≤ R} ∩
    (lowPart X ⁻¹' Metric.closedBall 0 ρ ∩ upPart X ⁻¹' Bor X.Ψ r) with hAdef
  have hS : MeasurableSet {y : Frame X.Ψ r | ∀ τ a c, ¬ c < a → ‖y τ a c‖ ≤ R} := by
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun τ => MeasurableSet.iInter fun a => MeasurableSet.iInter fun c =>
      MeasurableSet.iInter fun _ => ?_
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hA : MeasurableSet A :=
    hS.inter (((contDiff_lowPart X).continuous.measurable Metric.isClosed_closedBall.measurableSet).inter
      ((continuous_upPart X).measurable (measurableSet_Bor X)))
  have hM : A ⊆ Metric.closedBall 0 (max R ρ) := by
    rintro y ⟨h1, h2, -⟩
    have hm : 0 ≤ max R ρ := hρ.le.trans (le_max_right _ _)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hm]
    intro τ
    rw [pi_norm_le_iff_of_nonneg hm]
    intro a
    rw [pi_norm_le_iff_of_nonneg hm]
    intro c
    by_cases h : c < a
    · rw [← lowPart_apply X y τ a c h]
      refine le_trans (PiLp.norm_apply_le _ _) (le_trans ?_ (le_max_right _ _))
      exact mem_closedBall_zero_iff.1 h2
    · exact (h1 τ a c h).trans (le_max_left _ _)
  have hinj : Set.InjOn (theta X x1) A := by
    rintro y ⟨-, h2, h3⟩ y' ⟨-, h2', h3'⟩ he
    obtain ⟨-, e1, e2⟩ := huniq _ (hball h2) _ h3
    obtain ⟨-, e1', e2'⟩ := huniq _ (hball h2') _ h3'
    unfold theta at he
    exact eq_of_parts X (by rw [← e1, he, e1']) (by rw [← e2, he, e2'])
  haveI : (volume : Measure (Fin r → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI : (volume : Measure (Fin r → Fin r → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI : (volume : Measure (Frame X.Ψ r)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  obtain ⟨K1, hK1, hG1⟩ := lintegral_image_le_const volume (contDiff_theta X x1) hA hM hinj
  obtain ⟨K2, hK2, hG2⟩ := H r X R
  refine ⟨theta X x1 '' A, ?_, K1 * (K2 * (ENNReal.ofReal (densF X x1 z0))⁻¹), ?_, ?_⟩
  · have hu := huniq 0 h0 b1 hb1
    rw [IW.cpt_zero] at hu
    obtain ⟨u1, u2, u3⟩ := hu
    have hp : rmul x1 b1 ∈ X.dom := OrthogonalFrameDomain.rmul_mem_dom X (IW.orth_mem_dom X x1 hx1) hb1
    have hcell : {x | x ∈ X.dom ∧ Δ x ≠ 0} ∈ 𝓝 (rmul x1 b1) :=
      ((FourierCoefficientDomain.isOpen_dom X).inter (isOpen_ne_fun hΔ.continuous continuous_const)).mem_nhds ⟨hp, u1⟩
    have n1 : zOf ⁻¹' Metric.closedBall 0 ρ ∈ 𝓝 (rmul x1 b1) := by
      refine (hz.continuousOn.continuousAt hcell).preimage_mem_nhds ?_
      rw [u2]; exact Metric.closedBall_mem_nhds _ hρ
    have n2 : bOf ⁻¹' Metric.closedBall b1 1 ∈ 𝓝 (rmul x1 b1) := by
      refine (hb.continuousOn.continuousAt hcell).preimage_mem_nhds ?_
      rw [u3]; exact Metric.closedBall_mem_nhds _ one_pos
    filter_upwards [hcell, n1, n2] with x hx hx1' hx2
    obtain ⟨-, s2, s3⟩ := hsplit x hx.1 hx.2
    refine ⟨glue X (zOf x) (bOf x), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro τ a c h
      have hn : ‖bOf x‖ ≤ R := by
        have : ‖bOf x - b1‖ ≤ 1 := by simpa [dist_eq_norm] using hx2
        have := norm_sub_norm_le (bOf x) b1
        linarith
      simp only [glue]
      rw [dif_neg h]
      exact ((norm_le_pi_norm _ c).trans ((norm_le_pi_norm _ a).trans (norm_le_pi_norm _ τ))).trans hn
    · simpa [lowPart_glue] using hx1'
    · simpa [upPart_glue X _ s2] using s2
    · unfold theta
      rw [lowPart_glue, upPart_glue X _ s2, ← s3]
  · refine ENNReal.mul_lt_top hK1 (ENNReal.mul_lt_top hK2 ?_)
    simpa using hc
  · intro G hG hinv
    set g : V (nd X) → ℝ≥0∞ := (Metric.closedBall 0 ρ).indicator fun z => G (cpt X x1 z) with hg
    have hGc : Measurable fun z => G (cpt X x1 z) := hG.comp (OntoB.cd_cpt X x1).continuous.measurable
    have hgm : Measurable g := hGc.indicator Metric.isClosed_closedBall.measurableSet
    refine (hG1 G).trans ?_
    rw [mul_assoc]
    gcongr
    have e1 : ∫⁻ y in A, G (theta X x1 y) = ∫⁻ y in A, g (lowPart X y) := by
      refine setLIntegral_congr_fun hA ?_
      rintro y ⟨-, h2, h3⟩
      simp only [hg]
      rw [Set.indicator_of_mem (Set.mem_preimage.1 h2)]
      exact hinv _ (hball h2) _ h3
    rw [e1]
    refine (lintegral_mono_set Set.inter_subset_left).trans ((hG2 g hgm).trans ?_)
    rw [mul_assoc]
    gcongr
    have hOm : MeasurableSet (OmF X x1) := (OntoB.isOpen_OmF X x1).measurableSet
    have hd : AEMeasurable (fun z => ENNReal.ofReal (densF X x1 z)) (volume.restrict (OmF X x1)) :=
      ((OntoB.densF_continuousOn (X := X) (x0 := x1)).aemeasurable hOm).ennreal_ofReal
    unfold muF
    rw [lintegral_withDensity_eq_lintegral_mul₀ hd hGc.aemeasurable, hg,
      lintegral_indicator Metric.isClosed_closedBall.measurableSet,
      ← lintegral_const_mul' _ _ (by simpa using hc)]
    refine le_trans ?_ (lintegral_mono_set hball)
    refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun z hz' => ?_
    have hle : ENNReal.ofReal (densF X x1 z0) ≤ ENNReal.ofReal (densF X x1 z) :=
      ENNReal.ofReal_le_ofReal (hmin hz')
    calc G (cpt X x1 z)
        = (ENNReal.ofReal (densF X x1 z0))⁻¹ * (ENNReal.ofReal (densF X x1 z0) * G (cpt X x1 z)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by simpa using hc) ENNReal.ofReal_ne_top, one_mul]
      _ ≤ _ := by
          simp only [Pi.mul_apply]
          gcongr
end GlobalTheory
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FrameMeasureClosed
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution : FrameMeasStatement (E := E) := by
  exact GlobalTheory.FrameMeas.frameMeas_of_local measInv_holds
    (GlobalTheory.frame_measure_local GlobalTheory.FrameSplit.frameSplit)
