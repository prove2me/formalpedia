-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceGridAndIntervalOccupationBothOrders
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T14:05:02.407577+00:00
-- url     : https://prove2.me/submissions/4cf83c78-c852-41e5-9a28-8d9ecd1b3f9a

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_4c.hex_2f.Thm_Kyprianou_Ch08_StageB_impulseReserveAndRuinJoint
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_5c.hex_9a.Thm_Kyprianou_Ch08_StageB_jointlyMeasurableWeightedKilledOccupationV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology Classical

private theorem occupation_orders_of_version {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (q c : ℝ)
    (C C' : Ω → WithTop ℝ≥0) (V V' : ℝ≥0 → Ω → ℝ)
    (hC : Measurable C') (hV : Measurable (Function.uncurry V'))
    (hE : ∀ᵐ w ∂P, C' w = C w ∧ ∀ t, V' t w = V t w) :
    let K (C₀ : ℝ≥0∞) (R : ℝ≥0 → ℝ) := ∫⁻ t : ℝ≥0,
      if (t : ℝ≥0∞) < C₀ ∧ c ≤ R t then ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0
      ∂positiveTimeLebesgue
    (∫⁻ w, K (C w) (fun t => V t w) ∂P) =
    ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) *
      P {w | (t : WithTop ℝ≥0) < C w ∧ c ≤ V t w} ∂positiveTimeLebesgue := by
  classical
  intro K
  letI : SFinite positiveTimeLebesgue := by unfold positiveTimeLebesgue; infer_instance
  let k (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-q * (t : ℝ)))
  have hk : Measurable k := (Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_coe_nnreal_real)).ennreal_ofReal
  obtain ⟨M,hM⟩ := jointlyMeasurableWeightedKilledOccupationV1 P positiveTimeLebesgue C' hC V' hV k hk
  obtain ⟨h1,h2⟩ := hM (Ici c) measurableSet_Ici
  calc
    _ = M (Ici c) := by
      rw [h2]
      apply lintegral_congr_ae
      filter_upwards [hE] with w hw
      apply lintegral_congr
      intro t
      have h : ((t : ℝ≥0∞) < C w ∧ c ≤ V t w) ↔
          ((t : WithTop ℝ≥0) < C' w ∧ V' t w ∈ Ici c) := by
        simp only [hw.1,hw.2,mem_Ici] <;> rfl
      by_cases ht : (t : ℝ≥0∞) < C w ∧ c ≤ V t w
      · exact (if_pos ht).trans (if_pos (h.mp ht)).symm
      · exact (if_neg ht).trans (if_neg (ht ∘ h.mpr)).symm
    _ = _ := by
      rw [h1]
      apply lintegral_congr
      intro t
      congr 1
      apply measure_congr
      filter_upwards [hE] with w hw
      change ((t : WithTop ℝ≥0) < C' w ∧ V' t w ∈ Ici c) =
        ((t : WithTop ℝ≥0) < C w ∧ c ≤ V t w)
      simp only [hw.1,hw.2,mem_Ici]

/-- Both the impulse occupation and the pre-reset ordinary occupation are
jointly integrable in either Tonelli order on the original source law. -/
theorem solution (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (q x a d c : ℝ) (hd : 0 < d) :
    let K (C : ℝ≥0∞) (R : ℝ≥0 → ℝ) := ∫⁻ t : ℝ≥0,
      if (t : ℝ≥0∞) < C ∧ c ≤ R t then ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0
      ∂positiveTimeLebesgue
    let B := shifted D.X (a-x)
    let L (w : Ω) := min (tauMinus B 0 w) (tauPlus B (a+d) w)
    let F (w : Ω) := supImpulseRuin D.X x a d w
    let V := supImpulseReserve D.X x a d
    let S (C : Ω → WithTop ℝ≥0) (R : ℝ≥0 → Ω → ℝ) := ∫⁻ t : ℝ≥0,
      ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * P {w | (t : WithTop ℝ≥0) < C w ∧ c ≤ R t w}
      ∂positiveTimeLebesgue
    (∫⁻ w, K (F w) (fun t => V t w) ∂P) = S F V ∧
    (∫⁻ w, K (L w) (fun t => B t w) ∂P) = S L B := by
  intro K B L F V S
  obtain ⟨G,A,hAX,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  have hXm (t : ℝ≥0) : Measurable (A.X t) := A.adapted.measurable
  have hAB (w : Ω) (t : ℝ≥0) : BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = A.X s w} := by
    have hh := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (fun s => A.X s w)
      (fun s => (A.rightCont w s).tendsto) (fun s => by
        by_cases hs : 0 < s
        · exact A.leftLim w s hs
        · have hz : s=0 := le_antisymm (le_of_not_gt hs) zero_le
          subst s
          have ht : Iio (0 : ℝ≥0) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
            (fun t h => (not_lt_of_ge (zero_le : 0 ≤ t)) h)
          exact ⟨0, by simp [ht,nhdsWithin]⟩) t
    obtain ⟨b,hb⟩ := hh
    exact ⟨b,by rintro _ ⟨s,hs,rfl⟩; exact hb ⟨⟨s,zero_le,hs⟩,rfl⟩⟩
  have hgrid := impulseReserveAndRuinJoint A.X x a d hd hXm A.rightCont hAB
  have hr : Measurable (supImpulseRuin A.X x a d : Ω → WithTop ℝ≥0) := hgrid.2
  refine ⟨occupation_orders_of_version P q c F (supImpulseRuin A.X x a d) V
      (supImpulseReserve A.X x a d) hr hgrid.1 (hAX.mono fun w hw => by
        simp [F,V,supImpulseRuin,supImpulseReserve,supImpulsePayments,tauPlus,tauMinus,hw]),?_⟩
  let BA := shifted A.X (a-x)
  have hse (t : ℝ≥0) : Measurable (BA t) := measurable_const.add (hXm t)
  have hrc (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => BA s w) (Ici t) t :=
    continuousWithinAt_const.add (A.rightCont w t)
  have hAm : Measurable (Function.uncurry BA) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation BA hse hrc
  let LA : Ω → WithTop ℝ≥0 := fun w => min (tauMinus BA 0 w) (tauPlus BA (a+d) w)
  have hcA : Measurable LA := ((strict_passage_extended_clocks_measurable BA 0 hse hrc).2).min
    ((strict_passage_extended_clocks_measurable BA (a+d) hse hrc).1)
  exact occupation_orders_of_version P q c L LA B BA hcA hAm (hAX.mono fun w hw => by
    simp [L,LA,BA,B,shifted,tauPlus,tauMinus,hw])
