-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_halfline_exponential_occupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:51:51.019744+00:00
-- url     : https://prove2.me/submissions/8399c17f-9d32-4c6b-8ed9-9c33cb02ca93

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_63.hex_fe.Thm_Kyprianou_Ch08_StageB_source_result8_8_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_f0.hex_8c.Thm_Kyprianou_Ch08_StageB_nonnegative_killed_occupation_real_integrable_sections
import Theorems.hex_4c.hex_c4.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2
import Theorems.hex_e4.hex_7f.Thm_Kyprianou_Ch08_StageB_tiltedScale_monotone_of_excursionRepresentationV1
import Theorems.hex_c6.hex_e6.Thm_Kyprianou_Ch08_StageB_killed_halfline_density_exponential_integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (q θ r : ℝ) (hq : 0 ≤ q) (hθ : 0 ≤ θ) (hr : 0 ≤ r) (hθΦ : θ < Phi ψ q) :
    let τ := fun w => tauMinus (shifted D.X r) 0 w
    let f := fun s : ℝ =>
      ∫ w in {w | (s.toNNReal : WithTop ℝ≥0) < τ w},
        Real.exp (-q * (s.toNNReal : ℝ) + θ * (r + D.X s.toNNReal w)) ∂P
    IntegrableOn f (Ioi (0 : ℝ)) volume ∧
      (∫ s in Ioi (0 : ℝ), f s) =
        W q r / (Phi ψ q-θ) -
          Real.exp (θ*r) * ∫ y in (0 : ℝ)..r, Real.exp (-θ*y)*W q y := by
  intro τ f
  obtain ⟨F,A,hAX,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  let Y := shifted A.X r
  let τA : Ω → ℝ≥0∞ := fun w => tauMinus Y 0 w
  let C : Set (ℝ≥0 × Ω) := {p | (p.1 : ℝ≥0∞) < τA p.2}
  let k := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
  let R := fun y : ℝ => Real.exp (θ*y)
  have hYm (t : ℝ≥0) : Measurable (Y t) := measurable_const.add A.adapted.measurable
  have hYr (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => Y s w) (Ici t) t :=
    continuousWithinAt_const.add (A.rightCont w t)
  have hJ := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation Y hYm hYr
  have hτA : Measurable τA := (strict_passage_extended_clocks_measurable Y 0 hYm hYr).2
  have hC : MeasurableSet C :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst) (hτA.comp measurable_snd)
  have hk : Measurable k := Real.measurable_exp.comp (measurable_const.mul measurable_coe_nnreal_real)
  have hkn : 0 ≤ k := fun _ => Real.exp_nonneg _
  have hRm : Measurable R := Real.measurable_exp.comp (measurable_const.mul measurable_id)
  have hRn : 0 ≤ R := fun _ => Real.exp_nonneg _
  have hτeq : ∀ᵐ w ∂P, tauMinus Y 0 w = τ w := hAX.mono fun w hw => by
    simp only [τ,Y,shifted,tauMinus,hw]
  obtain ⟨U,hU,hEq⟩ := source_result8_8_v2 Ω P D ψ W hψ hW q r hq hr
  have hLaw (B : Set ℝ) (hB : MeasurableSet B) :
      U B = ∫⁻ t : ℝ≥0, ENNReal.ofReal (k t) *
        P {w | (t,w) ∈ C ∧ Y t w ∈ B} ∂positiveTimeLebesgue := by
    refine (hU.2 B hB).trans (lintegral_congr fun t => ?_)
    apply congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (k t) * z)
    apply measure_congr
    filter_upwards [hAX,hτeq] with w hw htw
    change ((t : WithTop ℝ≥0) < τ w ∧ shifted D.X r t w ∈ B) =
      ((t : WithTop ℝ≥0) < tauMinus Y 0 w ∧ Y t w ∈ B)
    rw [htw]
    simp [Y,shifted,hw]
  have hWmono : Monotone (W q) := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · exact (hW q hq).2.2.2.2.1 hx (hx.trans hxy) hxy
    · rw [(hW q hq).2.1 x (lt_of_not_ge hx)]
      exact (hW q hq).2.2.1 y
  obtain ⟨m,_,hRep,_,_⟩ := source_result8_2_v2 Ω P D ψ W hψ hW q hq
  have hwt := tiltedScale_monotone_of_excursionRepresentationV1 ψ (W q) q m (hW q hq) hRep
  have hD (y : ℝ) (hy : 0 ≤ y) : 0 ≤ Real.exp (-(Phi ψ q)*y)*W q r - W q (r-y) := by
    by_cases h : 0 ≤ r-y
    · have he := hwt h hr (sub_le_self _ hy)
      unfold tiltedScale at he
      have he' := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (Phi ψ q*(r-y)))
      simp only [← mul_assoc, ← Real.exp_add] at he'
      have hE1 : Phi ψ q*(r-y) + -(Phi ψ q)*(r-y) = 0 := by ring
      have hE2 : Phi ψ q*(r-y) + -(Phi ψ q)*r = -(Phi ψ q)*y := by ring
      rw [hE1,hE2,Real.exp_zero,one_mul] at he'
      exact sub_nonneg.mpr he'
    · rw [(hW q hq).2.1 _ (lt_of_not_ge h), sub_zero]
      exact mul_nonneg (Real.exp_nonneg _) ((hW q hq).2.2.1 _)
  obtain ⟨hUR, hUI⟩ := killed_halfline_density_exponential_integral (W q) θ (Phi ψ q) r hr hθΦ
    hWmono.measurable (hW q hq).2.1 (hW q hq).2.2.2.1 hD U hEq
  have hSI (t : ℝ≥0) : Integrable (fun w => R (Y t w)) P := by
    have he : (fun w => R (Y t w)) =ᵐ[P] (fun w => Real.exp (θ*r) * Real.exp (θ*D.X t w)) := hAX.mono fun w hw => by
      simp only [R,Y,shifted,hw,← Real.exp_add,mul_add]
    by_cases ht : 0 < t
    · exact (((hψ θ t hθ ht).1).const_mul _).congr he.symm
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) bot_le
      simp [R,Y,shifted,ht0,A.X_zero,integrable_const]
  obtain ⟨hi,he⟩ := nonnegative_killed_occupation_real_integrable_sections positiveTimeLebesgue P U
    (fun p : ℝ≥0 × Ω => Y p.1 p.2) C k hJ hC hk hkn hLaw R hRm hRn hUR hSI
  let G := fun t : ℝ≥0 => k t * ∫ w in {w | (t,w) ∈ C}, R (Y t w) ∂P
  change Integrable G positiveTimeLebesgue at hi
  change (∫ t, G t ∂positiveTimeLebesgue) = ∫ y, R y ∂U at he
  have hGf (s : ℝ) : G s.toNNReal = f s := by
    let t := s.toNNReal
    change k t * (∫ w in {w | (t,w) ∈ C}, R (Y t w) ∂P) = _
    rw [← integral_const_mul]
    have hs : {w | (t,w) ∈ C} =ᵐ[P] {w | (t : WithTop ℝ≥0) < τ w} := hτeq.mono fun w hw => by
      change ((t : WithTop ℝ≥0) < tauMinus Y 0 w) = _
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
