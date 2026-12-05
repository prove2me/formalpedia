-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_killed_exponential_occupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:40:53.854229+00:00
-- url     : https://prove2.me/submissions/8c02c0c8-769c-42db-ada2-8d21a6bca281

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_5c.hex_34.Thm_Kyprianou_Ch08_StageB_source_result8_7_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_c5.hex_cd.Thm_Kyprianou_Ch08_StageB_nonnegative_killed_occupation_real_reward
import Theorems.hex_c1.hex_e8.Thm_Kyprianou_Ch08_StageB_source_killed_interval_density_nonnegative_all_q
import Theorems.hex_bf.hex_f4.Thm_Kyprianou_Ch08_StageB_killed_density_exponential_integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (q θ r b : ℝ) (hq : 0 ≤ q) (hb : 0 < b) (hr : 0 ≤ r) (hrb : r ≤ b) :
    let τ := fun w => min (tauMinus (shifted D.X r) 0 w) (tauPlus (shifted D.X r) b w)
    let f := fun s : ℝ =>
      ∫ w in {w | (s.toNNReal : WithTop ℝ≥0) < τ w},
        Real.exp (-q * (s.toNNReal : ℝ) + θ * (r + D.X s.toNNReal w)) ∂P
    IntegrableOn f (Ioi (0 : ℝ)) volume ∧
      (∫ s in Ioi (0 : ℝ), f s) =
        ∫ y in (0 : ℝ)..b, Real.exp (θ*y) * killedIntervalDensity (W q) b r y := by
  intro τ f
  obtain ⟨F,A,hAX,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  let Y := shifted A.X r
  let τA : Ω → ℝ≥0∞ := fun w => min (tauMinus Y 0 w) (tauPlus Y b w)
  let C : Set (ℝ≥0 × Ω) := {p | (p.1 : ℝ≥0∞) < τA p.2}
  let k := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
  let R := fun y : ℝ => Real.exp (θ*y)
  have hYm (t : ℝ≥0) : Measurable (Y t) := measurable_const.add A.adapted.measurable
  have hYr (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => Y s w) (Ici t) t :=
    continuousWithinAt_const.add (A.rightCont w t)
  have hJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Y hYm hYr
  have hτA : Measurable τA :=
    ((strict_passage_extended_clocks_measurable Y 0 hYm hYr).2).min
      ((strict_passage_extended_clocks_measurable Y b hYm hYr).1)
  have hC : MeasurableSet C :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst) (hτA.comp measurable_snd)
  have hk : Measurable k := Real.measurable_exp.comp (measurable_const.mul measurable_coe_nnreal_real)
  have hkn : 0 ≤ k := fun _ => Real.exp_nonneg _
  have hRm : Measurable R := Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have hRn : 0 ≤ R := fun _ => Real.exp_nonneg _
  have hG (t : ℝ≥0) (w : Ω) (hw : (t,w) ∈ C) : Y t w ∈ Icc (0 : ℝ) b := by
    change (t : WithTop ℝ≥0) < min (tauMinus Y 0 w) (tauPlus Y b w) at hw
    by_cases ht : t = 0
    · simp [Y,shifted,ht,A.X_zero,hr,hrb]
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
      refine ⟨le_of_not_gt fun hd => (lt_min_iff.mp hw).1.not_ge
          (sInf_le ⟨t,htpos,rfl,hd⟩),
        le_of_not_gt fun hu => (lt_min_iff.mp hw).2.not_ge (sInf_le ⟨t,htpos,rfl,hu⟩)⟩
  have hRB (t : ℝ≥0) (w : Ω) (hw : (t,w) ∈ C) : R (Y t w) ≤ Real.exp (|θ| *b) := by
    have hh := hG t w hw
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self θ) hh.1).trans
      (mul_le_mul_of_nonneg_left hh.2 (abs_nonneg θ)))
  have hτeq : ∀ᵐ w ∂P, min (tauMinus Y 0 w) (tauPlus Y b w) = τ w := hAX.mono fun w hw => by
    simp only [τ,Y,shifted,tauMinus,tauPlus,hw]
  obtain ⟨U,hU,hEq⟩ := source_result8_7_v2 Ω P D ψ W hψ hW q b r hq hb hr hrb
  have hLaw (B : Set ℝ) (hB : MeasurableSet B) :
      U B = ∫⁻ t : ℝ≥0, ENNReal.ofReal (k t) *
        P {w | (t,w) ∈ C ∧ Y t w ∈ B} ∂positiveTimeLebesgue := by
    refine (hU.2.2 B hB).trans (lintegral_congr fun t => ?_)
    apply congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (k t) * z)
    apply measure_congr
    filter_upwards [hAX,hτeq] with w hw htw
    change ((t : WithTop ℝ≥0) < τ w ∧ shifted D.X r t w ∈ B) =
      ((t : WithTop ℝ≥0) < min (tauMinus Y 0 w) (tauPlus Y b w) ∧ Y t w ∈ B)
    rw [htw]
    simp [Y,shifted,hw]
  have hWmono : Monotone (W q) := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · exact (hW q hq).2.2.2.2.1 hx (hx.trans hxy) hxy
    · rw [(hW q hq).2.1 x (lt_of_not_ge hx)]
      exact (hW q hq).2.2.1 y
  obtain ⟨hUR, hUI⟩ := killed_density_exponential_integral (W q) θ r b hr hrb hWmono
    (hW q hq).2.2.1
    (fun y hy => source_killed_interval_density_nonnegative_all_q Ω P D ψ hψ W hW q r b y hq hb hr hrb hy)
    U hEq
  obtain ⟨hi,he⟩ := nonnegative_killed_occupation_real_reward positiveTimeLebesgue P U
    (fun p : ℝ≥0 × Ω => Y p.1 p.2) C k hJ hC hk hkn hLaw R hRm hRn hUR
    (Real.exp (|θ| *b)) (Real.exp_nonneg _) hRB
  let G := fun t : ℝ≥0 => k t * ∫ w in {w | (t,w) ∈ C}, R (Y t w) ∂P
  change Integrable G positiveTimeLebesgue at hi
  change (∫ t, G t ∂positiveTimeLebesgue) = ∫ y, R y ∂U at he
  have hGf (s : ℝ) : G s.toNNReal = f s := by
    let t := s.toNNReal
    change k t * (∫ w in {w | (t,w) ∈ C}, R (Y t w) ∂P) = _
    rw [← integral_const_mul]
    have hs : {w | (t,w) ∈ C} =ᵐ[P] {w | (t : WithTop ℝ≥0) < τ w} := hτeq.mono fun w hw => by
      change ((t : WithTop ℝ≥0) < min (tauMinus Y 0 w) (tauPlus Y b w)) = _
      rw [hw]
      rfl
    rw [setIntegral_congr_set hs]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := {w | (t : WithTop ℝ≥0) < τ w}) hAX] with w hw
    change k t * R (Y t w) = Real.exp (-q * (t : ℝ) + θ * (r + D.X t w))
    simp [k,R,Y,shifted,hw,← Real.exp_add]
  have hMap := hi.aestronglyMeasurable
  rw [positiveTimeLebesgue] at hi hMap he
  have hI := (integrable_map_measure hMap measurable_real_toNNReal.aemeasurable).mp hi
  have hM := integral_map measurable_real_toNNReal.aemeasurable hMap
  simp only [Function.comp_def,hGf] at hI hM
  have hiIci : IntegrableOn f (Ici (0 : ℝ)) volume := hI
  refine ⟨hiIci.mono_set Ioi_subset_Ici_self, ?_⟩
  rw [← integral_Ici_eq_integral_Ioi, ← hM, he]
  exact hUI
