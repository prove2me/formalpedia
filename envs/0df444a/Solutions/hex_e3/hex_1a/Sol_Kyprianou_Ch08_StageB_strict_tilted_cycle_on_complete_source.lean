-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strict_tilted_cycle_on_complete_source
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:45:32.366341+00:00
-- url     : https://prove2.me/submissions/dc27a4af-8a01-40dc-8bba-77f20a81f2d9

import Definitions.hex_a8.hex_dd.Def_Kyprianou_Ch08_SupImpulseRenewalCore
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_fe.hex_cc.Thm_Kyprianou_Ch08_StageB_source_tilted_two_sided_terminal_balance
import Theorems.hex_95.hex_db.Thm_Kyprianou_Ch08_StageB_tilted_cycle_reward_from_killed_balance
import Theorems.hex_b4.hex_b3.Thm_Kyprianou_Ch08_StageB_two_sided_terminal_exits_split
import Theorems.hex_f2.hex_f0.Thm_Kyprianou_Ch08_StageB_strict_cycle_exit_payoffs_measurable
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_16.hex_df.Thm_Kyprianou_Ch08_StageB_source_result81_upper_exit_ratio
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

private theorem expScaleOnInterval (W : ℝ → ℝ) (hW : Monotone W) (hWn : 0 ≤ W)
    (θ z b : ℝ) (hb : 0 ≤ b) (hz : z ≤ b) :
    IntervalIntegrable (fun y => Real.exp (θ*y) * W (z-y)) volume 0 b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr
  let ν := volume.restrict (Ioc 0 b)
  have hν : ν univ < ⊤ := by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  letI : IsFiniteMeasure ν := ⟨hν⟩
  have hm : Measurable (fun y => Real.exp (θ*y) * W (z-y)) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (hW.measurable.comp (measurable_const.sub measurable_id))
  apply Integrable.of_bound (μ := ν) hm.aestronglyMeasurable (Real.exp (|θ| *b) * W b)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hWn _))]
  exact mul_le_mul (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self θ) hy.1.le).trans
    (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg θ)))) (hW ((sub_le_self _ hy.1.le).trans hz))
      (hWn _) (Real.exp_nonneg _)

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ) (hψ : IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (q θ r b : ℝ) (hq : 0 ≤ q) (hb : 0 < b) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hθ : Integrable (fun w => Real.exp (θ * D.X 1 w)) P) :
    let G := generalisedZ (q - ψ θ) θ (W q)
    Integrable (strictDownTiltedCyclePayoff D.X q θ r b) P ∧
      (∫ w, strictDownTiltedCyclePayoff D.X q θ r b w ∂P) =
        G r - W q r / W q b * G b := by
  intro G
  let Y := shifted D.X r
  let τ : Ω → ℝ≥0∞ := fun w => min (tauMinus Y 0 w) (tauPlus Y b w)
  let V := fun (t : ℝ≥0) w => Real.exp (-q * (t : ℝ) + θ * Y t w)
  let T := fun w => if τ w = ⊤ then 0 else V (τ w).toNNReal w
  let U := strictUpperCycleDiscount D.X q r b
  let L := strictDownTiltedCyclePayoff D.X q θ r b
  let E := Real.exp (θ*b)
  obtain ⟨F, hF, _, hNull, hPast⟩ := sourceCompletedNaturalGOUFiltrationV1 Ω P D
  haveI : F.IsRightContinuous :=
    Kyprianou.Ch03.completedNaturalLevyFiltrationRightContinuous P D.X D.levy F hF
  have hUst : MeasureTheory.IsStoppingTime F (tauPlus Y b) :=
    strictPassageStoppingTimeWithPastNullSetsV1 P F Y b
      (fun t s ht => measurable_const.add (hPast t s ht)) hNull
      (D.levy.cadlag_ae.mono fun w hw t => continuousWithinAt_const.add (hw t).1)
  let N := fun t w => -Y t w
  have hNeg : tauMinus Y 0 = tauPlus N 0 := by
    funext w
    unfold tauMinus tauPlus
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq,N,neg_pos]
  have hLst : MeasureTheory.IsStoppingTime F (tauMinus Y 0) := by
    rw [hNeg]
    exact strictPassageStoppingTimeWithPastNullSetsV1 P F N 0
      (fun t s ht => (measurable_const.add (hPast t s ht)).neg) hNull
      (D.levy.cadlag_ae.mono fun w hw t => (continuousWithinAt_const.add (hw t).1).neg)
  have hτst : MeasureTheory.IsStoppingTime F (fun w => (τ w : WithTop ℝ≥0)) := hLst.min hUst
  obtain ⟨hTI,hTE⟩ := source_tilted_two_sided_terminal_balance Ω P D F hF
    (fun t => (hPast t t le_rfl).mono (F.le t) le_rfl) ψ hψ W hW q θ r b hq hb hr hrb hθ hτst
  change Integrable T P at hTI
  change (∫ w, T w ∂P) = Real.exp (θ*r) + (ψ θ-q) *
    ∫ y in (0 : ℝ)..b, Real.exp (θ*y) * killedIntervalDensity (W q) b r y at hTE
  obtain ⟨F',A,hAX,_⟩ := source_result81_filtered_avram_model Ω P D ψ hψ.1
  have hSplit : T =ᵐ[P] fun w => L w + E * U w := hAX.mono fun w hw => by
    let A0 := fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) (_ : Unit) => g t
    let Φ := fun g =>
      let Y := shifted (A0 g) r
      let τ : ℝ≥0∞ := min (tauMinus Y 0 ()) (tauPlus Y b ())
      (if τ = ⊤ then 0 else Real.exp (-q*(τ.toNNReal : ℝ) + θ*Y τ.toNNReal ()))
    let Ψ := fun g => strictDownTiltedCyclePayoff (A0 g) q θ r b () +
      E * strictUpperCycleDiscount (A0 g) q r b ()
    have h : Φ (fun t => A.X t w) = Ψ (fun t => A.X t w) :=
      two_sided_terminal_exits_split A q θ r b hr hrb hb w
    rw [funext hw] at h
    exact h
  have hUeq : strictUpperCycleDiscount A.X q r b =ᵐ[P] U := hAX.mono fun w hw => by
    let Φ := fun g : ℝ≥0 → ℝ => strictUpperCycleDiscount (fun t (_ : Unit) => g t) q r b ()
    change Φ (fun t => A.X t w) = Φ (fun t => D.X t w)
    rw [funext hw]
  have hm := (strict_cycle_exit_payoffs_measurable A.X q θ r b
      (fun _ => A.adapted.measurable) A.rightCont).1
  have hUi : Integrable U P := by
    apply (Integrable.of_bound hm.aestronglyMeasurable 1 ?_).congr hUeq
    filter_upwards [] with w
    unfold strictUpperCycleDiscount
    dsimp only
    split
    · unfold discountedAt
      split
      · simp
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (NNReal.coe_nonneg _))
    · simp
  have hLi : Integrable L P := (hTI.sub (hUi.const_mul E)).congr (hSplit.mono
    fun w hw => by simp only [Pi.sub_apply,hw]; ring)
  have hUp : (∫ w, U w ∂P) = W q r / W q b :=
    source_result81_upper_exit_ratio Ω P D ψ hψ.1 W hW q r b hq hb hrb
  rw [integral_congr_ae hSplit, integral_add hLi (hUi.const_mul E), integral_const_mul, hUp] at hTE
  have hWmono : Monotone (W q) := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · exact (hW q hq).2.2.2.2.1 hx (hx.trans hxy) hxy
    · rw [(hW q hq).2.1 x (lt_of_not_ge hx)]
      exact (hW q hq).2.2.1 y
  have hWn : 0 ≤ W q := (hW q hq).2.2.1
  refine ⟨hLi, ?_⟩
  apply tilted_cycle_reward_from_killed_balance (W q) (q - ψ θ) θ r b _
    hr hrb (hW q hq).2.1 (expScaleOnInterval _ hWmono hWn θ b b hb.le le_rfl)
    (expScaleOnInterval _ hWmono hWn θ r b hb.le hrb)
  change (∫ w, L w ∂P) + W q r / W q b * Real.exp (θ*b) =
    Real.exp (θ*r) - (q-ψ θ) * ∫ y in (0 : ℝ)..b, Real.exp (θ*y) * killedIntervalDensity (W q) b r y
  dsimp only [E] at hTE
  linear_combination hTE
