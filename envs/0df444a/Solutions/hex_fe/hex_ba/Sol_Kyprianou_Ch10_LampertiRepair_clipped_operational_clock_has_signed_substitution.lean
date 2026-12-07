-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.clipped_operational_clock_has_signed_substitution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:50:09.204953+00:00
-- url     : https://prove2.me/submissions/a3007fcd-b9c4-42ec-ab7a-c648c6e16339

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

private theorem finite_clock_pushes_prefix_mass_to_operational_lebesgue
    (μ : Measure ℝ) (c : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hc : Measurable c) (hcont : ContinuousOn c (Icc 0 b))
    (hstrict : StrictMonoOn c (Icc 0 b)) (hzero : c 0 = 0)
    (hmass : ∀ t ∈ Icc 0 b, μ (Ioc 0 t) = ENNReal.ofReal (c t)) :
    Measure.map c (μ.restrict (Ioc 0 b)) = volume.restrict (Ioc 0 (c b)) := by
  let ν := μ.restrict (Ioc 0 b)
  have hb' : b ∈ Icc (0 : ℝ) b := ⟨hb, le_rfl⟩
  have h0' : (0 : ℝ) ∈ Icc (0 : ℝ) b := ⟨le_rfl, hb⟩
  have hbC : 0 ≤ c b := hzero ▸ hstrict.monotoneOn h0' hb' hb
  have : IsFiniteMeasure ν :=
    ⟨by simp [ν, hmass b hb']⟩
  have : IsFiniteMeasure (Measure.map c ν) := ν.isFiniteMeasure_map c
  apply Measure.ext_of_Iic
  intro u
  rw [Measure.map_apply hc measurableSet_Iic, Measure.restrict_apply (hc measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  by_cases hu : u < 0
  · have hLl : c ⁻¹' Iic u ∩ Ioc 0 b = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro s ⟨hs, hsb⟩
      have hcs := hstrict.monotoneOn h0' ⟨hsb.1.le, hsb.2⟩ hsb.1.le
      exact hu.not_ge ((hzero ▸ hcs).trans hs)
    have hRr : Iic u ∩ Ioc 0 (c b) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro s ⟨hs, hsb⟩
      exact hu.not_ge (hsb.1.le.trans hs)
    simp [hLl, hRr]
  by_cases hUb : c b ≤ u
  · have hLl : c ⁻¹' Iic u ∩ Ioc 0 b = Ioc 0 b := by
      ext s
      constructor
      · exact fun h => h.2
      · intro hs
        exact ⟨(hstrict.monotoneOn ⟨hs.1.le, hs.2⟩ hb' hs.2).trans hUb, hs⟩
    have hRr : Iic u ∩ Ioc 0 (c b) = Ioc 0 (c b) :=
      inter_eq_right.mpr (fun _ hs => hs.2.trans hUb)
    rw [hLl, hRr, hmass b hb', Real.volume_Ioc, sub_zero]
  · have hu' : u ∈ Icc (c 0) (c b) := ⟨hzero.symm ▸ le_of_not_gt hu, (lt_of_not_ge hUb).le⟩
    obtain ⟨v, hv, hcv⟩ := intermediate_value_Icc hb hcont hu'
    have hLl : c ⁻¹' Iic u ∩ Ioc 0 b = Ioc 0 v := by
      ext s
      constructor
      · rintro ⟨hsu, hsb⟩
        refine ⟨hsb.1, le_of_not_gt fun hlt => ?_⟩
        have hcs := hstrict hv ⟨hsb.1.le, hsb.2⟩ hlt
        exact hcs.not_ge (hcv ▸ hsu)
      · intro hs
        have hsb := hs.2.trans hv.2
        exact ⟨hcv ▸ hstrict.monotoneOn ⟨hs.1.le, hsb⟩ hv hs.2, hs.1, hsb⟩
    have hRr : Iic u ∩ Ioc 0 (c b) = Ioc 0 u := by
      ext s
      constructor
      · exact fun ⟨hs, hs'⟩ => ⟨hs'.1, hs⟩
      · exact fun hs => ⟨hs.2, hs.1, hs.2.trans hu'.2⟩
    rw [hLl, hRr, hmass v hv, hcv, Real.volume_Ioc, sub_zero]

private theorem real_reward_transport_at_occupation_clock
    (physical operational : Measure ℝ) (clock inverse : ℝ → ℝ)
    (w : ℝ → ℝ≥0) (f : ℝ → ℝ)
    (hw : Measurable w) (hc : Measurable clock) (hi : Measurable inverse)
    (hf : Measurable f)
    (hmap : Measure.map clock (physical.withDensity (fun r => w r)) = operational)
    (hinv : ∀ᵐ r ∂physical, inverse (clock r) = r) :
    (∫ r, (w r : ℝ) * f r ∂physical) =
      ∫ v, f (inverse v) ∂operational := by
  rw [← hmap]
  rw [integral_map (μ := physical.withDensity (fun r => w r)) (f := fun v => f (inverse v))
    hc.aemeasurable ((hf.comp hi).aestronglyMeasurable)]
  rw [integral_withDensity_eq_integral_smul hw]
  apply integral_congr_ae
  filter_upwards [hinv] with r hr
  rw [hr]
  rfl

private theorem primitive_clock_comparison
    (w : ℝ → ℝ) (hi : ∀ a b, IntervalIntegrable w volume a b)
    (δ : ℝ) (hpos : ∀ r, δ ≤ w r) (x y : ℝ) (hxy : x ≤ y) :
    δ * (y - x) ≤ (∫ r in 0..y, w r) - (∫ r in 0..x, w r) := by
  have hc : δ * (y - x) ≤ ∫ r in x..y, w r := by
    simpa [mul_comm] using (intervalIntegral.integral_mono hxy
      (intervalIntegrable_const (μ := volume) (c := δ)) (hi x y) hpos)
  have heq := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)
  linarith

private theorem primitive_clock_with_positive_lower_bound_has_measurable_inverse
    (w : ℝ → ℝ) (hi : ∀ a b, IntervalIntegrable w volume a b)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ w r) :
    ∃ inv : ℝ → ℝ, Measurable inv ∧ StrictMono inv ∧
        (∀ t, inv (∫ r in 0..t, w r) = t) ∧
        (∀ u, (∫ r in 0..inv u, w r) = u) := by
  let c (t : ℝ) : ℝ := ∫ r in 0..t, w r
  have hc : Continuous c := intervalIntegral.continuous_primitive hi 0
  have hzero : c 0 = 0 := by simp [c]
  have hcmp (x y : ℝ) (hxy : x ≤ y) : δ * (y - x) ≤ c y - c x :=
    primitive_clock_comparison w hi δ hpos x y hxy
  have hmono : StrictMono c := fun x y hxy => by
    have := hcmp x y hxy.le
    linarith [mul_pos hδ (sub_pos.mpr hxy)]
  have hsurj : Function.Surjective c := by
    intro u
    let B := |u| / δ + 1
    have hB : 0 ≤ B := by exact add_nonneg (div_nonneg (abs_nonneg _) hδ.le) zero_le_one
    have hnegB : -B ≤ 0 := neg_nonpos.mpr hB
    have hδB : δ * B = |u| + δ := by dsimp [B]; field_simp
    have hL := hcmp (-B) 0 hnegB
    have hR := hcmp 0 B hB
    simp only [hzero, sub_neg_eq_add, zero_add, sub_zero, zero_sub, hδB] at hL hR
    have hin : u ∈ Icc (c (-B)) (c B) := by
      exact ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
    obtain ⟨v, _, hcv⟩ := intermediate_value_Icc (hnegB.trans hB) hc.continuousOn hin
    exact ⟨v, hcv⟩
  let e := hmono.orderIsoOfSurjective c hsurj
  exact ⟨e.symm, e.symm.monotone.measurable, e.symm.strictMono,
    fun t => e.symm_apply_apply t, fun u => e.apply_symm_apply u⟩

private theorem clipped_positive_occupation_change_of_variables
    (w : ℝ → ℝ≥0) (hw : Measurable w)
    (hi : ∀ a b : ℝ, IntervalIntegrable (fun r => (w r : ℝ)) volume a b)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ (w r : ℝ))
    (inverse f : ℝ → ℝ) (hinv : Measurable inverse) (hf : Measurable f)
    (b : ℝ) (hb : 0 ≤ b)
    (hrecover : ∀ r ∈ Ioc 0 b, inverse (∫ s in 0..r, (w s : ℝ)) = r) :
    (∫ r in Ioc 0 b, (w r : ℝ) * f r) =
      ∫ v in Ioc 0 (∫ s in 0..b, (w s : ℝ)), f (inverse v) := by
  let c (r : ℝ) : ℝ := ∫ s in 0..r, (w s : ℝ)
  let μ : Measure ℝ := volume.withDensity (fun r => w r)
  have hc : Continuous c := intervalIntegral.continuous_primitive hi 0
  have hc0 : c 0 = 0 := by simp [c]
  have hcMono : StrictMono c := by
    intro x y hxy
    have hcomp : δ * (y - x) ≤ ∫ r in x..y, (w r : ℝ) := by
      simpa [mul_comm] using (intervalIntegral.integral_mono hxy.le
        (intervalIntegrable_const (μ := volume) (c := δ)) (hi x y) hpos)
    have hsplit : c x + (∫ r in x..y, (w r : ℝ)) = c y :=
      intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x y)
    linarith [mul_pos hδ (sub_pos.mpr hxy)]
  have hm (r : ℝ) (hr : r ∈ Icc 0 b) : μ (Ioc 0 r) = ENNReal.ofReal (c r) := by
    rw [show μ = volume.withDensity (fun s => w s) from rfl, withDensity_apply _ measurableSet_Ioc]
    rw [show c r = ∫ s in Ioc 0 r, (w s : ℝ) from intervalIntegral.integral_of_le hr.1]
    have hfi := (hi 0 r).1
    have h' := ofReal_integral_eq_lintegral_ofReal hfi
      (Filter.Eventually.of_forall (fun (t : ℝ) => show 0 ≤ (w t : ℝ) by exact NNReal.zero_le_coe))
    simpa only [ENNReal.ofReal_coe_nnreal] using h'.symm
  have hmap := finite_clock_pushes_prefix_mass_to_operational_lebesgue μ c b hb
    hc.measurable hc.continuousOn (hcMono.strictMonoOn _) hc0 hm
  rw [restrict_withDensity measurableSet_Ioc] at hmap
  exact real_reward_transport_at_occupation_clock (volume.restrict (Ioc 0 b))
    (volume.restrict (Ioc 0 (c b))) c inverse w f hw hc.measurable hinv hf hmap
    ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hrecover))

theorem solution
    (w : ℝ → ℝ≥0) (hw : Measurable w)
    (hi : ∀ a b : ℝ, IntervalIntegrable (fun r => (w r : ℝ)) volume a b)
    (δ : ℝ) (hδ : 0 < δ) (hpos : ∀ r, δ ≤ (w r : ℝ)) :
    ∃ inv : ℝ → ℝ, Measurable inv ∧ StrictMono inv ∧
      (∀ t, inv (∫ r in 0..t, (w r : ℝ)) = t) ∧
      (∀ u, (∫ r in 0..inv u, (w r : ℝ)) = u) ∧
      (∀ (f : ℝ → ℝ) (_ : Measurable f) (b : ℝ) (_ : 0 ≤ b),
        (∫ r in Ioc 0 b, (w r : ℝ) * f r) =
          ∫ v in Ioc 0 (∫ s in 0..b, (w s : ℝ)), f (inv v)) := by
  obtain ⟨inv,hmeas,hmono,hleft,hright⟩ :=
    primitive_clock_with_positive_lower_bound_has_measurable_inverse
      (fun r => (w r : ℝ)) hi δ hδ hpos
  refine ⟨inv,hmeas,hmono,hleft,hright,?_⟩
  intro f hf b hb
  exact clipped_positive_occupation_change_of_variables
    w hw hi δ hδ hpos inv f hmeas hf b hb (fun r _ => hleft r)
