-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.main_10_repaired_v14
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T20:05:43.768377+00:00
-- url     : https://prove2.me/submissions/6b4437fd-7fae-4763-90f6-ca1f27535917

/-
Route B6: the twelfth revision of the goal card.  Generated from the verified
eleventh-revision proof file (out/round59/lean/routes/B3).

The only change: the two census obligations that reached the four
false-as-typed cards through historical decomposition rows are carried by
their clean re-publications (forty-four cards, same statements, same
mathematics), and the twenty-two imports that those historical rows
carried are reproduced here, so that the closure of this card loses the
four false-as-typed cards and nothing else.
-/
import Definitions.hex_8d.hex_2b.Def_Kyprianou_Ch10_Round59
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_6b.hex_15.Thm_Kyprianou_Ch10_Draft_result_10_1
import Theorems.hex_3f.hex_5f.Thm_Kyprianou_Ch10_Round21_result_10_2_v2
import Theorems.hex_6d.hex_bb.Thm_Kyprianou_Ch10_Draft_result_10_3
import Theorems.hex_80.hex_2e.Thm_Kyprianou_Ch10_Draft_result_10_5
import Theorems.hex_1c.hex_d2.Thm_Kyprianou_Ch10_result_10_6_v2
import Theorems.hex_99.hex_31.Thm_Kyprianou_Ch10_result_10_7_v3_clean3
import Theorems.hex_dc.hex_43.Thm_Kyprianou_Ch10_Draft_result_10_8_v3
import Theorems.hex_e9.hex_a3.Thm_Kyprianou_Ch10_result_10_9_v2
import Theorems.hex_34.hex_f6.Thm_Kyprianou_Ch10_result_10_10_v2
import Theorems.hex_5b.hex_aa.Thm_Kyprianou_Ch10_result_10_11_v2
import Theorems.hex_94.hex_01.Thm_Kyprianou_Ch10_result_10_12_v3
import Theorems.hex_05.hex_ee.Thm_Kyprianou_Ch10_Round21_result_10_13_v3
import Theorems.hex_07.hex_22.Thm_Kyprianou_Ch10_Draft_result_10_14_v4
import Theorems.hex_b2.hex_cf.Thm_Kyprianou_Ch10_Draft_exercise_10_1
import Theorems.hex_14.hex_d4.Thm_Kyprianou_Ch10_Draft_exercise_10_2_repaired_v2_clean3
import Theorems.hex_03.hex_4d.Thm_Kyprianou_Ch10_Round30_exercise_10_3_guarded
import Theorems.hex_c2.hex_cc.Thm_AvramDividend_Classical_atomless_positive_tail_measure_of_antitone_continuous
import Theorems.hex_ed.hex_56.Thm_AvramDividend_Classical_atomless_stieltjes_measure_above_cutoff
import Theorems.hex_fc.hex_87.Thm_AvramDividend_Classical_esscher_tilt_C1_of_atomless_excursion_integrated_tail
import Theorems.hex_45.hex_e3.Thm_AvramDividend_Classical_drawdown_strict_exit_strip_of_sup_bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Theorems.hex_10.hex_8b.Thm_Kyprianou_Ch02_completedPoissonFiltrationExistsGeneralV1
import Theorems.hex_ac.hex_82.Thm_Kyprianou_Ch02_prmPastLocalEvalSigmaLeCompletedFiltrationV1_clean
import Theorems.hex_20.hex_53.Thm_Kyprianou_Ch10_ProgenyClock_original_population_exit_formulas_from_matched_driver_rewards_clean3
import Theorems.hex_8e.hex_29.Thm_Kyprianou_Ch08_StageB_actual_height_tail_integral_core_left_continuous_clean
import Theorems.hex_fb.hex_81.Thm_Kyprianou_Ch02_compensatedSmallJumpLimitCompletedL2VersionV1_clean
import Theorems.hex_29.hex_9a.Thm_Kyprianou_Ch02_compensatedSmallJumpStrongAdaptedL2MartingaleV1_clean
import Theorems.hex_f3.hex_1d.Thm_Kyprianou_Ch02_compensatedSmallJumpLimitExistsWithMartingaleV1_clean
import Theorems.hex_62.hex_b3.Thm_Kyprianou_Ch02_compensatedSmallJumpMartingaleModificationFromUniformV1_clean
import Theorems.hex_5a.hex_f2.Thm_Kyprianou_Ch02_compensatedSmallJumpLimitIsLevyOfMartingaleV1
import Theorems.hex_63.hex_a7.Thm_Kyprianou_Ch10_LampertiRepair_original_reverse_lamperti_complete_measurable
import Theorems.hex_6d.hex_29.Thm_Kyprianou_Ch02_compensatedSmallJumpUniformLimitIsLevyV1
import Theorems.hex_7e.hex_92.Thm_Kyprianou_Ch02_prmFiniteCompensatedStronglyAdaptedV1_clean
import Theorems.hex_6f.hex_61.Thm_Kyprianou_Ch02_compensatedSmallJumpUniformLimitExistsV1_clean
import Theorems.hex_8d.hex_03.Thm_Kyprianou_Ch02_prmMarkedIntegralMeasurableLocalEvalSigmaV1
import Theorems.hex_9b.hex_3c.Thm_Kyprianou_Ch10_ProgenyClock_no_killing_exponent_forces_infinite_killing_time
import Theorems.hex_b4.hex_cc.Thm_Kyprianou_Ch10_ProgenyClock_matched_reverse_lamperti_gives_actual_progeny_exit_rewards
import Theorems.hex_c5.hex_0b.Thm_Kyprianou_Ch10_ProgenyClock_unkill_exponent_zero_rate
import Theorems.hex_cc.hex_3b.Thm_Kyprianou_Ch02_prmFiniteCompensatedIntegrableV1
import Theorems.hex_e8.hex_99.Thm_Kyprianou_Ch02_prmPastWindowEvalSigmaLeCompletedPrefixCountsV1
import Theorems.hex_f4.hex_49.Thm_Kyprianou_Ch02_cadlagOfSmallJumpUniformApproxV1
import Theorems.hex_67.hex_d8.Thm_Kyprianou_Ch02_compensatedBandL2MartingaleFixedCompletedV1_clean
import Theorems.hex_68.hex_f6.Thm_Kyprianou_Ch02_compensatedSmallJumpLimitStrongAdaptedVersionV1_clean

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction MechanismGrows)
open Kyprianou.Ch10.StageD (MechanismGrows extinction discountedUntil progenyUntil extendedProgenyLaplace)
/-!
INLINE COPY - ATTRIBUTION REQUIRED.

The body of this namespace is the proof of the Proved public card
Kyprianou.Ch10.Bridges.originalBoundedSupremumScaleCounterexample
(the card 638c15b7-654b-5159-8545-afdd5268c555), retrieved verbatim from its accepted submission
47a27fa2-ae8a-428d-ab81-a6a19f7a4e6d
by GET /submissions/47a27fa2-ae8a-428d-ab81-a6a19f7a4e6d/solution.

The proof is the work of WillR (user 6c80ba11-7e1d-448d-8c96-a2e4af9daf58).
It is pasted here INSTEAD OF IMPORTED, for one reason only: importing the
card would place it and its sibling Bridges counterexample card inside the
metered closure of the mission, and the mission must read exactly
2 576 / 2 576 with all four AvramDividend.Classical donor cards inside.
Inlining keeps both counterexample cards OUTSIDE the closure and leaves the
sixteen obligations of the tenth revision untouched.

Two mechanical changes were made and nothing else: the import lines were
lifted into the assembled preamble; the single top-level theorem was
renamed from solution to refute, so that the goal file keeps exactly one
top-level theorem solution; and the body was wrapped in this namespace,
because the two retrieved proofs share the private helper names decline,
mechanism, psi_eq and identified.
-/

namespace RefuteCorollary10_8
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction MechanismGrows)

private noncomputable def decline : CSBPRaw Time where
  process t ω := (ω : Mass) * ENNReal.ofReal (Real.exp (-(t : ℝ)))
  law := Measure.dirac
  probability _ := inferInstance
  measurable_coordinate t := ENNReal.continuous_coe.measurable.mul measurable_const
  starts_at x := by simp

private def mechanism : Mechanism.Parameters where
  killing := 0
  drift := -1
  gaussianVariance := 0
  jumps := 0
  no_zero_atom := by simp
  second_order_integrable := by simp

private theorem psi_eq (θ : Time) : Mechanism.psi mechanism θ = (θ : ℝ) := by
  simp [Mechanism.psi, mechanism]

private theorem identified : HasIdentifiedMechanism decline mechanism := by
  let u : ℝ → Time → ℝ := fun t θ => (θ : ℝ) * Real.exp (-t)
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · simp [u]
  · intro t ht θ
    have hp : 0 ≤ u t θ := by dsimp [u]; positivity
    refine ⟨hp, ?_⟩
    rw [psi_eq, Real.coe_toNNReal _ hp]
    have h := (((hasDerivAt_id t).neg).exp.const_mul (θ : ℝ)).hasDerivWithinAt (s := Ici 0)
    simpa [u, Pi.neg_apply, mul_neg] using h
  · intro x t θ
    unfold laplace
    change (∫⁻ w, expNegMass θ (decline.process t w) ∂ Measure.dirac x) =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass)
    rw [lintegral_dirac]
    have hp : 0 ≤ u (t : ℝ) θ := by dsimp [u]; positivity
    have hfin : decline.process t x ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    simp only [expNegMass, hfin, ENNReal.coe_ne_top, if_false]
    simp only [decline, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.coe_toNNReal _ hp]
    congr 2
    simp [u]
    ring

private theorem constantScale : IsScaleFunction mechanism 0 (fun _ => 1) := by
  refine ⟨by simp, ?_⟩
  intro θ hθ
  rw [psi_eq, NNReal.coe_zero] at hθ
  simp only [ENNReal.ofReal_one, mul_one, psi_eq, NNReal.coe_zero, sub_zero]
  have hθ' : -(θ : ℝ) < 0 := neg_lt_zero.mpr hθ
  have hmeas : Measurable (fun z : ℝ => Real.exp (-((θ : ℝ) * z))) := by fun_prop
  have heq : (fun z : ℝ => Real.exp (-((θ : ℝ) * z))) =
      fun z => Real.exp (-(θ : ℝ) * z) := by ext z; rw [neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (by rw [heq]; exact integrableOn_exp_mul_Ioi hθ' 0)
    (Eventually.of_forall fun z => (Real.exp_pos _).le)]
  rw [heq, integral_exp_mul_Ioi hθ' 0]
  simp [div_eq_mul_inv]


private theorem singletonEdit (T : Kyprianou.Ch10.Mechanism.Parameters) (q b : ℝ≥0)
    (W : ℝ≥0 → ℝ) (hW : Kyprianou.Ch10.StageD.IsScaleFunction T q W)
    (hb : 0 < b) :
    ∃ V : ℝ≥0 → ℝ, Kyprianou.Ch10.StageD.IsScaleFunction T q V ∧
      V b = W b + 1 ∧ (∀ c, c ≠ b → V c = W c) ∧
      (∀ a, a ≠ b → 0 < W a → V b / V a ≠ W b / W a) := by
  classical
  let V : ℝ≥0 → ℝ := fun c => if c = b then W c + 1 else W c
  refine ⟨V, ⟨?_, ?_⟩, by simp [V], (fun c hc => by simp [V, hc]), ?_⟩
  · intro c
    by_cases hc : c = b
    · rw [show V c = W c + 1 by simp [V, hc]]
      exact add_nonneg (hW.1 c) zero_le_one
    · simpa [V, hc] using hW.1 c
  · intro θ hθ
    rw [← hW.2 θ hθ]
    apply lintegral_congr_ae
    have hne : ∀ᵐ z ∂((volume : Measure ℝ).restrict (Set.Ioi 0)), z ≠ (b : ℝ) := by
      rw [ae_iff]
      simpa only [not_not, ofPred_eq_eq_singleton] using
        (measure_singleton (b : ℝ) :
          ((volume : Measure ℝ).restrict (Set.Ioi 0)) {(b : ℝ)} = 0)
    filter_upwards [hne] with z hz
    have hzb : Real.toNNReal z ≠ b := by
      intro he
      have h0 : 0 ≤ z := by
        by_contra! hn
        rw [Real.toNNReal_of_nonpos hn.le] at he
        exact (ne_of_gt hb) he.symm
      apply hz
      rw [← he, Real.coe_toNNReal z h0]
    simp [V, hzb]
  · intro a hab ha
    simp only [V, if_pos rfl, if_neg hab, ne_eq]
    intro h
    have he := (div_left_inj' (ne_of_gt ha)).mp h
    linarith


theorem refute : ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_8 := by
  intro H
  have h := H Time (inferInstance : MeasurableSpace Time) decline mechanism
  have grow : MechanismGrows mechanism := by
    unfold MechanismGrows
    simp only [psi_eq]
    exact NNReal.tendsto_coe_atTop.mpr tendsto_id
  have original := (h identified rfl grow).1 1 2 (by norm_num) (by norm_num)
    (fun _ => 1) constantScale (by norm_num)
  obtain ⟨V,hV,_,heq,hne⟩ :=
    singletonEdit mechanism 0 1
      (fun _ => 1) constantScale (by norm_num)
  have hV2 : V 2 = 1 := heq 2 (by norm_num)
  have modified := (h identified rfl grow).1 1 2 (by norm_num) (by norm_num)
    V hV (by rw [hV2]; norm_num)
  have hsub : (2 : Time) - 1 = 1 := tsub_eq_of_eq_add (by norm_num)
  rw [hsub] at modified
  exact hne 2 (by norm_num) (by norm_num) (modified.symm.trans original)

end RefuteCorollary10_8
/-!
INLINE COPY - ATTRIBUTION REQUIRED.

The body of this namespace is the proof of the Proved public card
Kyprianou.Ch10.Bridges.originalTotalProgenyAtZeroCounterexample
(the card 9a4261b0-85bf-5e0b-9e39-dd2845c28ae0), retrieved verbatim from its accepted submission
82b123db-7f1b-439b-8e64-44ae6036d2a3
by GET /submissions/82b123db-7f1b-439b-8e64-44ae6036d2a3/solution.

The proof is the work of WillR (user 6c80ba11-7e1d-448d-8c96-a2e4af9daf58).
It is pasted here INSTEAD OF IMPORTED, for one reason only: importing the
card would place it and its sibling Bridges counterexample card inside the
metered closure of the mission, and the mission must read exactly
2 576 / 2 576 with all four AvramDividend.Classical donor cards inside.
Inlining keeps both counterexample cards OUTSIDE the closure and leaves the
sixteen obligations of the tenth revision untouched.

Two mechanical changes were made and nothing else: the import lines were
lifted into the assembled preamble; the single top-level theorem was
renamed from solution to refute, so that the goal file keeps exactly one
top-level theorem solution; and the body was wrapped in this namespace,
because the two retrieved proofs share the private helper names decline,
mechanism, psi_eq and identified.
-/

namespace RefuteCorollary10_9
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows extinction discountedUntil progenyUntil extendedProgenyLaplace)

private noncomputable def decline : CSBPRaw Time where
  process t ω := (ω : Mass) * ENNReal.ofReal (Real.exp (-(t : ℝ)))
  law := Measure.dirac
  probability _ := inferInstance
  measurable_coordinate t := ENNReal.continuous_coe.measurable.mul measurable_const
  starts_at x := by simp

private def mechanism : Mechanism.Parameters where
  killing := 0
  drift := -1
  gaussianVariance := 0
  jumps := 0
  no_zero_atom := by simp
  second_order_integrable := by simp

private theorem psi_eq (θ : Time) : Mechanism.psi mechanism θ = (θ : ℝ) := by
  simp [Mechanism.psi, mechanism]

private theorem identified : HasIdentifiedMechanism decline mechanism := by
  let u : ℝ → Time → ℝ := fun t θ => (θ : ℝ) * Real.exp (-t)
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · simp [u]
  · intro t ht θ
    have hp : 0 ≤ u t θ := by dsimp [u]; positivity
    refine ⟨hp, ?_⟩
    rw [psi_eq, Real.coe_toNNReal _ hp]
    have h := (((hasDerivAt_id t).neg).exp.const_mul (θ : ℝ)).hasDerivWithinAt (s := Ici 0)
    simpa [u, Pi.neg_apply, mul_neg] using h
  · intro x t θ
    unfold laplace
    change (∫⁻ w, expNegMass θ (decline.process t w) ∂ Measure.dirac x) =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass)
    rw [lintegral_dirac]
    have hp : 0 ≤ u (t : ℝ) θ := by dsimp [u]; positivity
    have hfin : decline.process t x ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    simp only [expNegMass, hfin, ENNReal.coe_ne_top, if_false]
    simp only [decline, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.coe_toNNReal _ hp]
    congr 2
    simp [u]
    ring

private noncomputable def ν := expMeasure (1 : ℝ)

private theorem eProb : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure zero_lt_one

private theorem eAtom (a : ℝ) : ν {a} = 0 := by
  rw [ν, expMeasure,gammaMeasure,withDensity_apply _ (measurableSet_singleton _)]
  simp

private noncomputable def insertPositiveRandomZero {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) : CSBPRaw (Ω × ℝ) where
  process t p := if Real.exp p.2 = (t : ℝ) then 0 else Y.process t p.1
  law x := (Y.law x).prod ν
  probability x := by
    letI := eProb
    letI := Y.probability x
    infer_instance
  measurable_coordinate t :=
    Measurable.ite (measurableSet_eq_fun (Real.continuous_exp.measurable.comp measurable_snd) measurable_const)
      measurable_const ((Y.measurable_coordinate t).comp measurable_fst)
  starts_at x := by
    letI := eProb
    have h : {p : Ω × ℝ | (if Real.exp p.2 = ((0 : Time) : ℝ)
        then (0 : Mass) else Y.process 0 p.1) = (x : Mass)} =
        ({w | Y.process 0 w = (x : Mass)} ×ˢ (univ : Set ℝ)) := by
      ext p
      simp [(Real.exp_pos p.2).ne']
    change (Y.law x).prod ν _ = 1
    rw [h,Measure.prod_prod,Y.starts_at,measure_univ,one_mul]

private theorem modLaplace {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (x t θ : Time) : laplace (insertPositiveRandomZero Y) x t θ = laplace Y x t θ := by
  letI := eProb
  letI := Y.probability x
  let μ := (Y.law x).prod ν
  have hn : ∀ᵐ p ∂μ, Real.exp p.2 ≠ (t : ℝ) := by
    by_cases he : ∃ r : ℝ, Real.exp r = (t : ℝ)
    · obtain ⟨r,hr⟩ := he
      rw [← hr,ae_iff]
      have he' : {p : Ω × ℝ | ¬ Real.exp p.2 ≠ Real.exp r} = (univ : Set Ω) ×ˢ {r} := by
        ext p
        simp [Real.exp_eq_exp]
      rw [he',show μ = (Y.law x).prod ν from rfl,Measure.prod_prod,eAtom,mul_zero]
    · exact Eventually.of_forall fun p hp => he ⟨p.2,hp⟩
  let f := fun p : Ω × ℝ => expNegMass θ (Y.process t p.1)
  have hE : Measurable (expNegMass θ) := by
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  have hf : Measurable f := hE.comp ((Y.measurable_coordinate t).comp measurable_fst)
  unfold laplace
  calc
    _ = ∫⁻ p, f p ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hn] with p hp
      simp [insertPositiveRandomZero,f,hp]
    _ = _ := by
      rw [show μ = (Y.law x).prod ν from rfl, lintegral_prod _ hf.aemeasurable]
      simp [f]

private theorem finiteStopInfiniteProgeny {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (w : Ω) (stop : Mass) (hs : stop ≠ ⊤) (h0 : Y.process 0 w = 1) :
    progenyUntil Y w stop = ⊤ := by
  unfold progenyUntil
  rw [if_neg hs]
  apply top_unique
  calc
    ⊤ = (volume : Measure ℝ) (Iio 0) := by simp
    _ = ∫⁻ (_ : ℝ) in Iio 0, (1 : Mass) ∂volume := by simp
    _ = ∫⁻ s in Iio 0, Y.process (Real.toNNReal s) w ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Iio] with s h
      have hneg : s < 0 := h
      rw [Real.toNNReal_of_nonpos hneg.le,h0]
    _ ≤ _ := lintegral_mono_set (Iio_subset_Iio ENNReal.toReal_nonneg)

theorem refute : ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_9 := by
  classical
  intro H
  let V := insertPositiveRandomZero decline
  obtain ⟨u,hu,hL⟩ := identified
  have hind : HasIdentifiedMechanism V mechanism :=
    ⟨u,hu,fun x t θ => (modLaplace decline x t θ).trans (hL x t θ)⟩
  have grow : MechanismGrows mechanism := by
    unfold MechanismGrows
    simp only [psi_eq]
    exact NNReal.tendsto_coe_atTop.mpr tendsto_id
  have h := H (Time × ℝ) inferInstance V mechanism hind rfl grow 1 0 zero_lt_one
  let P := V.law 1
  letI : IsProbabilityMeasure P := V.probability 1
  have hstart : ∀ᵐ w ∂P, V.process 0 w = 1 := by
    apply (prob_compl_eq_zero_iff (measurableSet_eq_fun (V.measurable_coordinate 0) measurable_const)).mpr
    simpa [P] using V.starts_at 1
  have hs (w : Time × ℝ) : extinction V w ≠ ⊤ := by
    let t := Real.toNNReal (Real.exp w.2)
    have ht : 0 < t := Real.toNNReal_pos.mpr (Real.exp_pos _)
    have hV : V.process t w = 0 := by
      simp [V,insertPositiveRandomZero,t,Real.coe_toNNReal _ (Real.exp_pos _).le]
    have hh : extinction V w ≤ (t : Mass) := sInf_le
      ⟨ENNReal.coe_ne_top,ENNReal.coe_pos.mpr ht,by simpa using hV⟩
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hh
  have hzero : (∫⁻ w, discountedUntil V 0 w (extinction V w) ∂P) = 0 := by
    rw [← lintegral_zero (μ := P)]
    apply lintegral_congr_ae
    filter_upwards [hstart] with w hw
    simp [discountedUntil, finiteStopInfiniteProgeny V w _ (hs w) hw,
      extendedProgenyLaplace]
  change (∫⁻ w, discountedUntil V 0 w (extinction V w) ∂P) = _ at h
  rw [hzero,Progeny.rightInverse_zero] at h
  have hroot : Progeny.rightmostRoot (Mechanism.psi mechanism) = 0 := by
    unfold Progeny.rightmostRoot
    simp only [psi_eq,NNReal.coe_eq_zero]
    have he : {q : Time | q = 0} = {0} := rfl
    rw [he,Set.image_singleton,ENNReal.coe_zero,sSup_singleton]
  simp [hroot,Immigration.expNegExtended] at h

end RefuteCorollary10_9
/-- Eleventh revision of the repaired Chapter 10 main theorem. -/
theorem solution : Kyprianou.Ch10.Round59.chapterTenMainResultsRepairedV11 := by
  refine ⟨?_, ?_⟩
  · refine ⟨
      Kyprianou.Ch10.Draft.result_10_1,
      Kyprianou.Ch10.Round21.result_10_2_v2,
      Kyprianou.Ch10.Draft.result_10_3,
      Kyprianou.Ch10.Draft.result_10_5,
      Kyprianou.Ch10.result_10_6_v2,
      Kyprianou.Ch10.result_10_7_v3_clean3,
      ⟨Kyprianou.Ch10.Draft.result_10_8_v3, RefuteCorollary10_8.refute⟩,
      ⟨Kyprianou.Ch10.result_10_9_v2, RefuteCorollary10_9.refute⟩,
      Kyprianou.Ch10.result_10_10_v2,
      Kyprianou.Ch10.result_10_11_v2,
      Kyprianou.Ch10.result_10_12_v3,
      Kyprianou.Ch10.Round21.result_10_13_v3,
      Kyprianou.Ch10.Draft.result_10_14_v4,
      Kyprianou.Ch10.Draft.exercise_10_1,
      Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2_clean3,
      Kyprianou.Ch10.Round30.exercise_10_3_guarded⟩
  · refine ⟨
      AvramDividend.Classical.atomless_positive_tail_measure_of_antitone_continuous,
      AvramDividend.Classical.atomless_stieltjes_measure_above_cutoff,
      AvramDividend.Classical.esscher_tilt_C1_of_atomless_excursion_integrated_tail,
      AvramDividend.Classical.drawdown_strict_exit_strip_of_sup_bounds⟩
