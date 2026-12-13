-- Prove2me | solution 1 for RefractedLevy2010.Bridges.classicalUpperExitExact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:27:14.061513+00:00
-- url     : https://prove2.me/submissions/b0216b76-5a27-460d-bf05-3934b04ff5a6

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_33.hex_63.Thm_RefractedLevy2010_Bridges_canonicalPathPushforward
import Theorems.hex_d6.hex_51.Thm_RefractedLevy2010_Bridges_shiftedExponentCommonTail
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_16.hex_df.Thm_Kyprianou_Ch08_StageB_source_result81_upper_exit_ratio
import Theorems.hex_88.hex_aa.Thm_Kyprianou_Ch08_StageB_source_result81_levy_root_domain
import Theorems.hex_4a.hex_5b.Thm_Kyprianou_Ch08_StageB_source_result81_scale_exists_positive
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch10.Exercise102Repair
open scoped NNReal ENNReal Topology
noncomputable section

private theorem upperEq {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (a : ℝ) (ω : Ω) :
    (upper U a ω : WithTop ℝ≥0) = tauPlus U a ω := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨t, ht0, rfl, ht⟩
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht0,ht⟩)
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    exact sInf_le ⟨t,ht.1,rfl,ht.2⟩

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
    (q : ℝ) (hq : 0 ≤ q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (a : ℝ) (ha : 0 < a) :
    ∀ x ≤ a, let U := baseProcess X x
      exitValue P q (upper U a) {ω | upper U a ω < lower U 0 ω} = W x / W a := by
  let δ := @ite ℝ X.BoundedVariation (Classical.propDecidable _) (X.drift / 2) 1
  have hδ : RefractedLevy2010.Standing X δ := by
    by_cases hB : X.BoundedVariation
    · have hd : 0 < X.drift := lt_of_not_ge (fun h => hX ⟨hB,h⟩)
      simp [Standing,δ,hB,half_pos hd,half_lt_self hd]
    · simp [Standing,δ,hB]
  obtain ⟨θ,hθ,hh⟩ := RefractedLevy2010.Bridges.shiftedExponentCommonTail X δ q hδ hq
  have hPos := hq.trans_lt (hh θ le_rfl).2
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
  obtain ⟨A,hA,_⟩ := source_result81_scale_exists_positive S Q D Y.ψ hLap
  have hW' : IsScaleFunction Y q W := by simpa only [IsScaleFunction,hY] using hW
  have hDom := (source_result81_levy_root_domain Y hNA).2 q hq
  have hSource : IsQScale Y.ψ q W := (lawScale_iff_published_of_rootDomain Y q W hDom).2 ⟨hq,hW'⟩
  let A' : ℝ → ℝ → ℝ := fun q' => if q'=q then W else A q'
  have hA' : HasSourceScaleFamily Y.ψ A' := by
    intro q' hq'
    by_cases h : q'=q
    · subst q'
      simpa [A'] using hSource
    · simpa [A',h] using hA q' hq'
  intro x hx
  have H := source_result81_upper_exit_ratio S Q D Y.ψ hLap A' hA' q x a hq ha hx
  rw [hD] at H
  simp only [A',if_pos rfl] at H
  let V : ℝ≥0 → S → ℝ := fun t w => x + Y.X t w
  have hV (s : ℝ≥0) : Measurable (V s) :=
    measurable_const.add ((Y.adapted s).mono (G.le s) le_rfl)
  have hrV w t : ContinuousWithinAt (fun s => V s w) (Ici t) t :=
    continuousWithinAt_const.add (Y.rightCont w t)
  obtain ⟨hUclock,_⟩ := strict_passage_extended_clocks_measurable V a hV hrV
  obtain ⟨_,hLclock⟩ := strict_passage_extended_clocks_measurable V 0 hV hrV
  let g : S → ℝ := fun w => if upper V a w < lower V 0 w
      then Real.exp (-q*(upper V a w).toReal) else 0
  have hUg : Measurable (upper V a) := by
    rw [show upper V a = (fun w => tauPlus V a w) from funext (upperEq V a)]
    exact hUclock
  have hLg : Measurable (lower V 0) := by
    rw [show lower V 0 = (fun w => tauMinus V 0 w) from funext (lowerEq V 0)]
    exact hLclock
  have hg : Measurable g :=
    ((measurable_const.mul hUg.ennreal_toReal).exp).ite
      (measurableSet_lt hUg hLg) measurable_const
  have hInt : upBeforeDownExpectation Q Y.X q x a = ∫ w,g w ∂Q := by
    unfold upBeforeDownExpectation
    apply integral_congr_ae
    refine Eventually.of_forall fun w => ?_
    change (if tauPlus V a w < tauMinus V 0 w then discountedAt q (tauPlus V a w) else 0) = _
    have hclock := upperEq V a w
    have hclock' := lowerEq V 0 w
    have hlt : (tauPlus V a w < tauMinus V 0 w) ↔ upper V a w < lower V 0 w := by
      rw [← hclock,← hclock']
      rfl
    by_cases hc : tauPlus V a w < tauMinus V 0 w
    · have hc' := hlt.mp hc
      have hfin : upper V a w ≠ ⊤ := (hc'.trans_le le_top).ne
      simp only [g,if_pos hc,if_pos hc']
      rw [← hclock]
      lift upper V a w to ℝ≥0 using hfin with u hu
      rfl
    · simp only [g,if_neg hc,if_neg (fun h => hc (hlt.mpr h))]
  rw [hInt,hQ,integral_map hJ.aemeasurable hg.aestronglyMeasurable] at H
  rw [← H]
  unfold exitValue
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  have he : ∀ s, V s (J ω) = baseProcess X x s ω := fun s => congrArg (x+·) (hJY s ω)
  have hUp (k : ℝ) : upper V k (J ω) = upper (baseProcess X x) k ω := by simp [upper,he]
  have hDown (k : ℝ) : lower V k (J ω) = lower (baseProcess X x) k ω := by simp [lower,he]
  dsimp only
  simp only [g,hUp,hDown,Set.mem_ofPred_eq]
  by_cases hc : upper (baseProcess X x) a ω < lower (baseProcess X x) 0 ω
  · simp only [if_pos hc,if_pos (show upper (baseProcess X x) a ω <
      lower (baseProcess X x) 0 ω ∧ upper (baseProcess X x) a ω < ⊤ from ⟨hc,hc.trans_le le_top⟩)]
  · simp only [if_neg hc,if_neg (show ¬(upper (baseProcess X x) a ω <
      lower (baseProcess X x) 0 ω ∧ upper (baseProcess X x) a ω < ⊤) from fun h => hc h.1)]
