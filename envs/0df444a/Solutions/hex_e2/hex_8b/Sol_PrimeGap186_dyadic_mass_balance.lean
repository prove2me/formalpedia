-- Prove2me | solution 1 for PrimeGap186.dyadic_mass_balance
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:12:30.544626+00:00
-- url     : https://prove2.me/submissions/f6a42c0a-1166-4dac-83ae-adba5d98fb5d

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set Filter
open scoped Topology
namespace PrimeGap186
namespace Bands
abbrev A := FiniteMeasure ℝ
noncomputable def cut (n : ℕ) : ℝ := (1/2:ℝ)^n
lemma cutlim : Tendsto cut atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma above (a : A) (ha : (a : Measure ℝ) (Set.Ioi 0) = (a : Measure ℝ) Set.univ) :
    Tendsto (fun n => ((a : Measure ℝ) (Set.Ioi (cut n))).toReal) atTop (𝓝 (a.mass:ℝ)) := by
  have hm : Monotone (fun n => Ioi (cut n)) := fun i j h =>
    Ioi_subset_Ioi (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h)
  have he : (⋃ n, Ioi (cut n)) = Ioi 0 := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact lt_trans (show 0 < cut i by unfold cut; positivity) hi
    · intro hx
      exact (cutlim.eventually (Iio_mem_nhds (show 0 < x from hx))).exists
  have h := tendsto_measure_iUnion_atTop (μ := (a : Measure ℝ)) hm
  rw [he, ha] at h
  have h' := (ENNReal.tendsto_toReal (measure_ne_top (a : Measure ℝ) Set.univ)).comp h
  rw [← FiniteMeasure.ennreal_mass] at h'
  exact h'
end Bands
end PrimeGap186
open PrimeGap186.Bands
open PrimeGap186
theorem solution (μ : Measure (FiniteMeasure ℝ)) [IsFiniteMeasure μ]
    (h k x : ℝ) (hh : 0 < h) (hk : 0 ≤ k) (hc : k*h ≤ 1) (hx : 0 < x)
    (hs : ∀ᵐ (a : FiniteMeasure ℝ) ∂μ, (a : Measure ℝ) (Set.Ioi 0) = (a : Measure ℝ) Set.univ)
    (ht : ∀ᵐ (a : FiniteMeasure ℝ) ∂μ, (a : Measure ℝ) (Set.Ioi (k*h)) = 0) :
    let T := fun a : FiniteMeasure ℝ => (a.mass:ℝ)/h
    let L := fun (n : ℕ) (a : FiniteMeasure ℝ) =>
      if T a < x then ((a : Measure ℝ) (Set.Ioi ((1/2:ℝ)^n))).toReal / h else 0
    let R := fun (n : ℕ) (a : FiniteMeasure ℝ) =>
      max (min k (max (x - T a) 0) - (1/2:ℝ)^n / h) 0
    (∀ n : ℕ, (∫ a, L (n+1) a - L n a ∂μ) = ∫ a, R (n+1) a - R n a ∂μ) →
      (∫ a, (if T a < x then T a else 0) ∂μ) =
      ∫ a, min k (max (x - T a) 0) ∂μ := by
  intro T L R step
  have hm : Measurable T := by
    have e : T = fun a : A => ((a : Measure ℝ) Set.univ).toReal / h := by
      funext a
      rw [← FiniteMeasure.ennreal_mass]
      rfl
    rw [e]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toReal.div_const _
  have ml (n : ℕ) : Measurable (L n) :=
    Measurable.ite (measurableSet_lt hm measurable_const)
      (((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe).ennreal_toReal.div_const _)
      measurable_const
  have mr (n : ℕ) : Measurable (R n) := by unfold R; fun_prop
  have bl (n : ℕ) (a : A) : ‖L n a‖ ≤ x := by
    rw [Real.norm_eq_abs]
    unfold L
    split_ifs with hax
    · rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg hh.le)]
      apply le_trans _ hax.le
      apply div_le_div_of_nonneg_right _ hh.le
      have e := ENNReal.toReal_mono (measure_ne_top (a : Measure ℝ) Set.univ)
        (measure_mono (subset_univ (Set.Ioi ((1/2:ℝ)^n))))
      rw [← FiniteMeasure.ennreal_mass] at e
      exact e
    · simpa using hx.le
  have br (n : ℕ) (a : A) : ‖R n a‖ ≤ k := by
    unfold R
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ (by positivity)).trans (min_le_left _ _)) hk
  have il (n : ℕ) : Integrable (L n) μ :=
    (integrable_const x).mono' (ml n).aestronglyMeasurable (ae_of_all _ (bl n))
  have ir (n : ℕ) : Integrable (R n) μ :=
    (integrable_const k).mono' (mr n).aestronglyMeasurable (ae_of_all _ (br n))
  have E (n : ℕ) : (∫ a, L n a ∂μ) = ∫ a, R n a ∂μ := by
    induction n with
    | zero =>
      apply integral_congr_ae
      filter_upwards [ht] with a ha
      have hz := measure_mono_null (Ioi_subset_Ioi hc) ha
      have hp : k ≤ 1/h := (le_div_iff₀ hh).mpr hc
      have e := sub_nonpos.mpr ((min_le_left k (max (x-T a) 0)).trans hp)
      simp only [L,R,pow_zero,hz,ENNReal.toReal_zero,zero_div,ite_self,max_eq_right e]
    | succ n ih =>
      have e := step n
      rw [integral_sub (il _) (il _), integral_sub (ir _) (ir _), ih] at e
      linarith only [e]
  have tl : Tendsto (fun n => ∫ a, L n a ∂μ) atTop
      (𝓝 (∫ a, (if T a < x then T a else 0) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (F := L) (fun _ => x)
      (fun n => (ml n).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (bl n))
    filter_upwards [hs] with a ha
    by_cases q : T a < x
    · simp only [L,if_pos q]
      exact (above a ha).div_const h
    · simp only [L,if_neg q]
      exact tendsto_const_nhds
  have tr : Tendsto (fun n => ∫ a, R n a ∂μ) atTop
      (𝓝 (∫ a, min k (max (x-T a) 0) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (F := R) (fun _ => k)
      (fun n => (mr n).aestronglyMeasurable) (integrable_const _) (fun n => ae_of_all _ (br n))
    filter_upwards with a
    let v := min k (max (x - T a) 0)
    have hv : 0 ≤ v := le_min hk (le_max_right _ _)
    have z : Tendsto (fun n => max (v - cut n / h) 0) atTop (𝓝 (max (v - 0/h) 0)) :=
      (tendsto_const_nhds.sub (cutlim.div_const h)).max tendsto_const_nhds
    rw [zero_div,sub_zero,max_eq_left hv] at z
    exact z
  rw [show (fun n => ∫ a, L n a ∂μ) = (fun n => ∫ a, R n a ∂μ) from funext E] at tl
  exact tendsto_nhds_unique tl tr
