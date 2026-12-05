-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_supImpulseStoppedCycles
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:56:47.940098+00:00
-- url     : https://prove2.me/submissions/d03ef6c7-effd-42c2-a4de-7b0c54b06dca

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_28.hex_4d.Thm_Kyprianou_Ch08_StageB_nonnegative_integral_completion
import Theorems.hex_1f.hex_84.Thm_Kyprianou_Ch08_StageB_source_impulse_stage_recurrence_complete
import Theorems.hex_2a.hex_b2.Thm_Kyprianou_Ch08_StageB_sup_impulse_terminal_reward_sum_over_stages
import Theorems.hex_77.hex_1e.Thm_Kyprianou_Ch08_StageB_sup_impulse_stage_reward_measurable
import Theorems.hex_af.hex_87.Thm_Kyprianou_Ch08_StageB_sup_impulse_payoff_measurable
import Theorems.hex_f2.hex_f0.Thm_Kyprianou_Ch08_StageB_strict_cycle_exit_payoffs_measurable
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_dc.hex_3f.Thm_Kyprianou_Ch08_StageB_unit_continuation_forbids_failure_reward
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology

theorem solution : SupImpulseStoppedCyclesObligation := by
  intro Ω m P iP D q θ x a d hq ha hx hxa hd r b p₀ p d₀ D₀
  let E := ENNReal.ofReal (Real.exp (-θ*a))
  let K (y : ℝ) := strictUpperCycleDiscount D.X q (a-y) (a+d)
  let J (y : ℝ) := strictDownTiltedCyclePayoff D.X q θ (a-y) (a+d)
  let M (y : ℝ) (n : ℕ) := ∫⁻ w, impulseStageReward D.X q θ y a d n w ∂P
  let pY (y : ℝ) := ∫⁻ w, ENNReal.ofReal (K y w) ∂P
  let dY (y : ℝ) := ∫⁻ w, ENNReal.ofReal (J y w) ∂P
  obtain ⟨ψ,W,hψ,_,_,_,_,_⟩ := source_result8_1_v2 Ω P D
  obtain ⟨F,A,hAX,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  have hAB (w : Ω) (t : ℝ≥0) : BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = A.X s w} := by
    have hh := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (fun s => A.X s w)
      (fun s => (A.rightCont w s).tendsto) (fun s => by
        by_cases hs : 0 < s
        · exact A.leftLim w s hs
        · have he : s=0 := le_antisymm (le_of_not_gt hs) zero_le
          subst s
          have hzero : Iio (0 : ℝ≥0) = ∅ := Set.eq_empty_iff_forall_notMem.mpr
            (fun u hu => (not_lt_of_ge (zero_le : 0 ≤ u)) hu)
          exact ⟨0,by simp [hzero,nhdsWithin]⟩) t
    obtain ⟨B,hB⟩ := hh
    exact ⟨B,by rintro _ ⟨s,hs,rfl⟩; exact hB ⟨⟨s,zero_le,hs⟩,rfl⟩⟩
  have hStage (y : ℝ) (n : ℕ) :
      impulseStageReward A.X q θ y a d n =ᵐ[P] impulseStageReward D.X q θ y a d n :=
    hAX.mono fun w hw => by
      let Φ := fun g : ℝ≥0 → ℝ => impulseStageReward (fun s (_ : Unit) => g s) q θ y a d n ()
      change Φ (fun t => A.X t w) = Φ (fun t => D.X t w)
      rw [funext hw]
  have hSM (y : ℝ) (n : ℕ) : AEMeasurable (impulseStageReward D.X q θ y a d n) P :=
    (sup_impulse_stage_reward_measurable A.X q θ y a d hd (fun _ => A.adapted.measurable)
      A.rightCont hAB n).aemeasurable.congr (hStage y n)
  have hPay : supImpulsePayoff A.X q θ x a d =ᵐ[P] supImpulsePayoff D.X q θ x a d :=
    hAX.mono fun w hw => by
      simp only [supImpulsePayoff,supImpulseRuin,supImpulseReserve,supImpulsePayments,tauMinus,tauPlus,hw]
  have hPM : AEMeasurable (supImpulsePayoff D.X q θ x a d) P :=
    (sup_impulse_payoff_measurable A.X q θ x a d hd (fun _ => A.adapted.measurable)
      A.rightCont hAB).aemeasurable.congr hPay
  let KA (y : ℝ) := strictUpperCycleDiscount A.X q (a-y) (a+d)
  let JA (y : ℝ) := strictDownTiltedCyclePayoff A.X q θ (a-y) (a+d)
  have hKJ (y : ℝ) : Measurable (KA y) ∧ Measurable (JA y) :=
    strict_cycle_exit_payoffs_measurable A.X q θ (a-y) (a+d) (fun _ => A.adapted.measurable) A.rightCont
  have hKE (y : ℝ) : KA y =ᵐ[P] K y := hAX.mono fun w hw => by
    let H := fun g : ℝ≥0 → ℝ => strictUpperCycleDiscount (fun t (_ : Unit) => g t) q (a-y) (a+d) ()
    change H (fun t => A.X t w) = H (fun t => D.X t w)
    rw [funext hw]
  have hJE (y : ℝ) : JA y =ᵐ[P] J y := hAX.mono fun w hw => by
    let H := fun g : ℝ≥0 → ℝ => strictDownTiltedCyclePayoff (fun t (_ : Unit) => g t) q θ (a-y) (a+d) ()
    change H (fun t => A.X t w) = H (fun t => D.X t w)
    rw [funext hw]
  have hKI (y : ℝ) : Integrable (K y) P := by
    apply (Integrable.of_bound (hKJ y).1.aestronglyMeasurable 1 ?_).congr (hKE y)
    filter_upwards [] with w
    unfold KA strictUpperCycleDiscount
    dsimp only
    split
    · unfold discountedAt
      split
      · simp
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (NNReal.coe_nonneg _))
    · simp
  letI : IsProbabilityMeasure P.completion := ⟨by
    change P (Set.univ : Set Ω) = 1; exact measure_univ⟩
  obtain ⟨Dc,hX,_,_⟩ := sourceSNModelCompletionV1 Ω P D
  have hRec (y : ℝ) (hy : 0 ≤ y) (hya : y ≤ a) :
      M y 0 = E * dY y ∧ ∀ n, M y (n+1) = pY y * M 0 n := by
    have h := source_impulse_stage_recurrence_complete (NullMeasurableSpace Ω P)
      P.completion Dc q θ y a d hy hya ha hd
    rw [hX] at h
    obtain ⟨h0,hs⟩ := h
    change (∫⁻ w, impulseStageReward D.X q θ y a d 0 w ∂P.completion) =
      E * ∫⁻ w, ENNReal.ofReal (J y w) ∂P.completion at h0
    have hKC := nonnegative_integral_completion P _ (hKI y).aemeasurable.ennreal_ofReal
    have hJC := nonnegative_integral_completion P _
      (((hKJ y).2.aemeasurable.congr (hJE y)).ennreal_ofReal)
    rw [nonnegative_integral_completion P _ (hSM y 0),hJC] at h0
    refine ⟨h0, fun n => ?_⟩
    specialize hs n
    change (∫⁻ w, impulseStageReward D.X q θ y a d (n+1) w ∂P.completion) =
      (∫⁻ w, ENNReal.ofReal (K y w) ∂P.completion) *
        ∫⁻ w, impulseStageReward D.X q θ 0 a d n w ∂P.completion at hs
    rw [nonnegative_integral_completion P _ (hSM y (n+1)),hKC,
      nonnegative_integral_completion P _ (hSM 0 n)] at hs
    exact hs
  have hS0 (n : ℕ) : M 0 n = pY 0 ^ n * (E * dY 0) := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using (hRec 0 le_rfl ha.le).1
    | succ n ih => rw [(hRec 0 le_rfl ha.le).2 n,ih,pow_succ']; simp only [mul_assoc]
  have hSum : (fun w => ENNReal.ofReal (supImpulsePayoff D.X q θ x a d w)) =ᵐ[P]
      fun w => ∑' n, impulseStageReward D.X q θ x a d n w := by
    filter_upwards [hPay,ae_all_iff.mpr (hStage x)] with w hw hn
    simp only [← hw,← hn]
    exact (sup_impulse_terminal_reward_sum_over_stages A.X w q θ x a d hd (hAB w)).symm
  have hSumM : (∫⁻ w, ENNReal.ofReal (supImpulsePayoff D.X q θ x a d w) ∂P) =
      E * (dY x + pY x * ((1-pY 0)⁻¹ * dY 0)) := by
    rw [lintegral_congr_ae hSum,lintegral_tsum (fun n => hSM x n)]
    change (∑' n, M x n) = _
    rw [tsum_eq_zero_add' ENNReal.summable,(hRec x hx hxa).1]
    simp_rw [(hRec x hx hxa).2,hS0,ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
    rw [mul_add]
    ac_rfl
  let U : Ω → ℝ≥0∞ := tauPlus (shifted A.X a) (a+d)
  let V : Ω → ℝ≥0∞ := tauMinus (shifted A.X a) 0
  have hm (t : ℝ≥0) : Measurable (shifted A.X a t) := measurable_const.add A.adapted.measurable
  have hr (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (fun s => shifted A.X a s w) (Ici t) t :=
    continuousWithinAt_const.add (A.rightCont w t)
  have hU : @Measurable Ω ℝ≥0∞ _ _ U := (strict_passage_extended_clocks_measurable _ (a+d) hm hr).1
  have hV : @Measurable Ω ℝ≥0∞ _ _ V := (strict_passage_extended_clocks_measurable _ 0 hm hr).2
  have hE : MeasurableSet {w | V w < U w} := measurableSet_lt hV hU
  have hEdgeA := unit_continuation_forbids_failure_reward P
    (fun w => ENNReal.ofReal (KA 0 w)) (fun w => ENNReal.ofReal (JA 0 w)) {w | V w < U w}
    hE ((hKJ 0).1.ennreal_ofReal.aemeasurable)
    (fun w => by
      unfold KA strictUpperCycleDiscount
      simp only [sub_zero]
      split
      · unfold discountedAt
        split
        · simp
        · exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (NNReal.coe_nonneg _)))
      · simp)
    (fun w h => by
      change (tauMinus (shifted A.X a) 0 w) < tauPlus (shifted A.X a) (a+d) w at h
      simp [KA,strictUpperCycleDiscount,U,V,not_lt_of_ge h.le])
    (fun w h => by
      change ¬ tauMinus (shifted A.X a) 0 w < tauPlus (shifted A.X a) (a+d) w at h
      simp [JA,strictDownTiltedCyclePayoff,U,V,h])
  have hfA := lintegral_congr_ae ((hKE 0).mono fun w hw => congrArg ENNReal.ofReal hw)
  have hdA := lintegral_congr_ae ((hJE 0).mono fun w hw => congrArg ENNReal.ofReal hw)
  rw [hfA,hdA] at hEdgeA
  refine ⟨hKI x,by simpa [K] using hKI 0,hPM,by simpa [K,J] using hEdgeA,?_⟩
  simpa only [r,b,p₀,p,d₀,D₀,pY,dY,K,J,sub_zero,E] using hSumM
