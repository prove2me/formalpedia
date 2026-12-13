-- Prove2me | solution 1 for KLP2012.Bridges.classicalLowerValue
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:34:42.662006+00:00
-- url     : https://prove2.me/submissions/919399ea-58a5-4e52-bccd-d62ae82cf879

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_63.Thm_RefractedLevy2010_Bridges_canonicalPathPushforward
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8f.hex_95.Thm_Kyprianou_Ch08_StageB_source_result81_one_sided_passage
import Theorems.hex_83.hex_29.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq_signed
import Theorems.hex_88.hex_aa.Thm_Kyprianou_Ch08_StageB_source_result81_levy_root_domain
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch10.Exercise102Repair
open scoped NNReal ENNReal Topology
noncomputable section

private theorem lowerEq {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    (lower U a ω : WithTop ℝ≥0) = tauMinus U a ω := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, ht0, rfl, ht⟩
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht0,ht⟩)
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    exact sInf_le ⟨t,ht.1,rfl,ht.2⟩

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hX : ¬ (X.BoundedVariation ∧ X.drift ≤ 0))
    (q : ℝ) (hq : 0 < q) (p : ℝ) (hp : IsRoot X.ψ q p)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (x : ℝ) (hx : 0≤x) :
    Measurable (lower X.X (-x)) ∧
      exitValue P q (lower X.X (-x)) Set.univ = Zscale q W x - q/p*W x := by
  let δ := @ite ℝ X.BoundedVariation (Classical.propDecidable _) (X.drift / 2) 1
  have hδ : RefractedLevy2010.Standing X δ := by
    by_cases hB : X.BoundedVariation
    · have hd : 0 < X.drift := lt_of_not_ge (fun h => hX ⟨hB,h⟩)
      simp [Standing,δ,hB,half_pos hd,half_lt_self hd]
    · simp [Standing,δ,hB]
  obtain ⟨θ,hθ,hh⟩ := RefractedLevy2010.Bridges.shiftedExponentCommonTail X δ q hδ hq.le
  have hPos := hq.trans (hh θ le_rfl).2
  obtain ⟨S,mS,Q,G,Y,hY,J,hJ,hQ,hJY⟩ := RefractedLevy2010.Bridges.canonicalPathPushforward X
  letI : MeasurableSpace S := mS
  letI := Y.isProbability
  have hYpos : 0 < Y.ψ θ := by rwa [hY]
  have hNA : ¬ ∀ᵐ w ∂Q, Antitone (fun t => Y.X t w) := by
    intro h
    have hb : ∀ᵐ w ∂Q, Real.exp (θ*Y.X 1 w) ≤ 1 := by
      filter_upwards [h] with w hw
      have he : Y.X 1 w ≤ Y.X 0 w := hw (show (0 : ℝ≥0) ≤ 1 by positivity)
      rw [Y.X_zero w] at he
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hθ) he)
    have he := integral_mono_ae (Y.laplace 1 θ (zero_le_one.trans hθ)).1 (integrable_const _) hb
    rw [(Y.laplace 1 θ (zero_le_one.trans hθ)).2] at he
    have hz : Real.exp (Y.ψ θ) ≤ 1 := by simpa [SpectrallyNegativeLevy.ψ] using he
    exact hYpos.not_ge (Real.exp_le_one_iff.mp hz)
  obtain ⟨D,hD,hLap⟩ := chapter_eight_source_model_of_avram Q G Y
    (avram_source_is_levy_process Q G Y)
    (rightContinuous_measurable_sections_joint_evaluation Y.X
      (fun t => (Y.adapted t).mono (G.le t) le_rfl) Y.rightCont)
    hNA Y.ψ (fun _ _ => rfl)
  have hP : Phi Y.ψ q = p := by
    have H := hp
    rw [← hY] at H
    exact H.csSup_eq
  obtain ⟨W',hW',_⟩ := source_result81_scale_exists_positive S Q D Y.ψ hLap
  have hS := hW' q hq.le
  have hDq := (source_result81_levy_root_domain Y hNA).2 q hq.le
  have hWQ : ∀ x>0,W' q x=W x := by
    apply continuousOn_Ioi_eq_of_laplace_eq_signed _ _ θ
      (hS.2.2.2.1.mono Ioi_subset_Ici_self) (hW.2.2.1.mono Ioi_subset_Ici_self)
    intro a ha
    have ha0 : 0≤a := zero_le_one.trans (hθ.trans ha.le)
    have hqa := (hh a ha.le).2
    have hqa' : q<Y.ψ a := by simpa only [hY]
    have hF := hS.2.2.2.2.2 a ha0 ((hDq.2 a ha0).mpr hqa')
    obtain ⟨hB,hB'⟩ := hW.2.2.2.2 a ha0 hqa
    exact ⟨hF.1,by simpa only [neg_mul] using hB,
      hF.2.trans (by simpa only [hY,neg_mul] using hB'.symm)⟩
  have hWe : W' q=W := by
    funext a
    rcases lt_trichotomy a 0 with h | h | h
    · rw [hS.2.1 a h,hW.1 a h]
    · subst a
      have h1 : Tendsto (W' q) (𝓝[>] (0:ℝ)) (𝓝 (W' q 0)) :=
        (hS.2.2.2.1 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
      have h2 : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 (W 0)) :=
        (hW.2.2.1 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
      haveI : NeBot (𝓝[>] (0:ℝ)) := nhdsWithin_Ioi_neBot le_rfl
      exact tendsto_nhds_unique h1 (h2.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hWQ y hy).symm))
    · exact hWQ a h
  have hT := (source_result81_one_sided_passage S Q D Y.ψ hLap W' hW').1 q x hq
  rw [hD,hP,hWe] at hT
  unfold downExpectation at hT
  have hshift (w : S) : tauMinus (shifted Y.X x) 0 w = tauMinus Y.X (-x) w := by
    unfold tauMinus shifted
    congr 1
    ext z
    constructor <;> rintro ⟨t,ht,he,H⟩ <;> exact ⟨t,ht,he,by linarith⟩
  simp_rw [hshift] at hT
  obtain ⟨_,hYm⟩ := strict_passage_extended_clocks_measurable Y.X (-x)
    (fun t => (Y.adapted t).mono (G.le t) le_rfl) Y.rightCont
  have hclock (ω : Ω) : lower Y.X (-x) (J ω) = lower X.X (-x) ω := by
    simp only [lower,hJY]
  refine ⟨?_,?_⟩
  · have H : lower X.X (-x) = (fun w => tauMinus Y.X (-x) w) ∘ J := by
      funext ω
      exact (hclock ω).symm.trans (lowerEq Y.X (-x) (J ω))
    rw [H]
    exact hYm.comp hJ
  let g (w : S) := if lower Y.X (-x) w < ∞ then
    Real.exp (-q*(lower Y.X (-x) w).toReal) else 0
  have hG : Measurable g := by
    have hE : Measurable (lower Y.X (-x)) := by
      rw [show lower Y.X (-x) = (fun w => tauMinus Y.X (-x) w) from funext (lowerEq Y.X (-x))]
      exact hYm
    exact ((measurable_const.mul hE.ennreal_toReal).exp).ite (measurableSet_lt hE measurable_const)
      measurable_const
  have hEg : (∫ w, discountedAt q (tauMinus Y.X (-x) w) ∂Q) = ∫ w,g w ∂Q := by
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    dsimp only
    rw [← lowerEq Y.X (-x) w]
    change discountedAt q (lower Y.X (-x) w) =
      if lower Y.X (-x) w < ∞ then Real.exp (-q*(lower Y.X (-x) w).toReal) else 0
    by_cases h : lower Y.X (-x) w = ⊤
    · rw [h,if_neg (lt_irrefl _)]
      rfl
    · lift lower Y.X (-x) w to ℝ≥0 using h with u hu
      rw [if_pos ENNReal.coe_lt_top,ENNReal.coe_toReal]
      rfl
  rw [hEg,hQ,integral_map hJ.aemeasurable hG.aestronglyMeasurable] at hT
  rw [←hT]
  unfold exitValue
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  simp only [g,hclock,mem_univ,true_and]
