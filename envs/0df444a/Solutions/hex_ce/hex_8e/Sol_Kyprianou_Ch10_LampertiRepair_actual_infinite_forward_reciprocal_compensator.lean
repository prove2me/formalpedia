-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_infinite_forward_reciprocal_compensator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:49:24.290105+00:00
-- url     : https://prove2.me/submissions/88bcf569-e9f8-4a42-b301-f1d180ab7133

import Theorems.hex_63.hex_59.Thm_Kyprianou_Ch10_LampertiRepair_finite_occupation_limit_transports_signed_primitive
import Theorems.hex_1f.hex_d0.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_transport_below_physical_cap
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (w : Ω) (kill : Ω → Mass)
    (hX : Measurable (fun t : Time => X.path t w))
    (hY : Measurable (fun t : Time => lampertiForward X kill w t))
    (u q : Time) (hq : 0 < (q : ℝ))
    (hKill : kill w = ⊤) (hτ : Levy.firstStrictNegative X.path w = ⊤)
    (hB : ∀ t : Time, Clock.reciprocal X.path w t ≤ (u : Mass)) :
    let F (z : Mass) := z.toReal * (expNegMass q z).toReal
    Tendsto (fun t : Time => ∫ r in Ioc (0 : ℝ) (t : ℝ),
      Real.exp (-((q : ℝ)*X.path (Real.toNNReal r) w))) atTop
      (𝓝 (∫ s in Ioc (0 : ℝ) (u : ℝ), F (lampertiForward X kill w (Real.toNNReal s)))) := by
  let A := Clock.reciprocal X.path w
  let F (z : Mass) := z.toReal * (expNegMass q z).toReal
  let K (s : ℝ) := F (lampertiForward X kill w (Real.toNNReal s))
  have hMon : Monotone A := fun _ _ hab =>
    lintegral_mono_set (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hab))
  have hAmax : (⨆ t, A t) ≤ (u : Mass) := iSup_le hB
  have hn : (⨆ t, A t) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hAmax
  have hZero : ∀ r ∈ Ioc (⨆ t, A t).toReal (u : ℝ), K r = 0 := by
    intro r hr
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg.trans hr.1.le
    have hAr : (⨆ t, A t) < (Real.toNNReal r : Mass) :=
      (ENNReal.toReal_lt_toReal hn ENNReal.coe_ne_top).mp (by
        change (⨆ t, A t).toReal < (Real.toNNReal r : ℝ)
        rw [Real.coe_toNNReal _ hr0]
        exact hr.1)
    have hInv : Clock.inverse A (Real.toNNReal r : Mass) = ⊤ := by
      apply top_unique
      apply le_sInf
      intro z hz
      exact False.elim (((le_iSup A z.toNNReal).trans hAr.le).not_gt hz.2)
    have hTop : lampertiForward X kill w (Real.toNNReal r) = ⊤ := by
      unfold lampertiForward
      change (if kill w ≠ ⊤ ∧ kill w ≤ Clock.inverse A (Real.toNNReal r : Mass)
        then ⊤ else _) = _
      simp [hKill,hτ,← show A = Clock.reciprocal X.path w from rfl,hInv]
    simp [K,F,hTop]
  have hKmeas : Measurable K := by
    let Y := fun s : ℝ => lampertiForward X kill w (Real.toNNReal s)
    have hYm : Measurable Y := hY.comp measurable_real_toNNReal
    change Measurable (fun s => (Y s).toReal * (expNegMass q (Y s)).toReal)
    apply hYm.ennreal_toReal.mul
    exact (Measurable.ite (hYm (measurableSet_singleton (⊤ : Mass))) measurable_const
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (hYm.ennreal_toReal.const_mul (q : ℝ)).neg))).ennreal_toReal
  have hKB (s : ℝ) : ‖K s‖ ≤ (q : ℝ)⁻¹ := by
    let z := lampertiForward X kill w (Real.toNNReal s)
    by_cases hz : z = ⊤
    · simp [K,F,z,hz,inv_nonneg.mpr hq.le]
    change ‖z.toReal * (expNegMass q z).toReal‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
    simp only [expNegMass,hz,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    let v := (q : ℝ) * z.toReal
    have hv : v ≤ Real.exp v := (le_add_of_nonneg_right (zero_le_one' ℝ)).trans (Real.add_one_le_exp v)
    have H := mul_le_mul_of_nonneg_right hv (Real.exp_nonneg (-v))
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at H
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hq).mpr
    convert H using 1 <;> dsimp only [v] <;> ring
  have hKi : IntegrableOn K (Ioc (0 : ℝ) (u : ℝ)) := by
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (u : ℝ))) :=
      ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound hKmeas.aestronglyMeasurable (q : ℝ)⁻¹ (Eventually.of_forall hKB)
  have H := Kyprianou.Ch10.LampertiRepair.finite_occupation_limit_transports_signed_primitive A u hMon hB K hKi hZero
  have hEq (t : Time) :
      (∫ r in Ioc (0 : ℝ) (t : ℝ), Real.exp (-((q : ℝ)*X.path (Real.toNNReal r) w))) =
        ∫ s in Ioc (0 : ℝ) (A t).toReal, K s := by
    have hF : A t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (hB t)
    simpa [hKill,K,F,A] using
      Kyprianou.Ch10.LampertiRepair.actual_forward_transport_below_physical_cap X w kill hX t q hF (by rw [hKill]; exact le_top) (by rw [hτ]; exact le_top)
  change Tendsto _ _ (𝓝 (∫ s in Ioc (0 : ℝ) (u : ℝ), K s))
  simpa only [hEq] using H
