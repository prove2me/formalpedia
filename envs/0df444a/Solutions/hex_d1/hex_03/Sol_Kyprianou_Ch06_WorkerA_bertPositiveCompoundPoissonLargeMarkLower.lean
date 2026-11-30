-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertPositiveCompoundPoissonLargeMarkLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:03:39.414654+00:00
-- url     : https://prove2.me/submissions/87d0d541-03ce-459c-af6b-e11eb42bee85

import Theorems.hex_26.hex_41.Thm_Kyprianou_Ch06_WorkerA_bertCompoundPoissonIIDMixture
import Theorems.hex_23.hex_6d.Thm_Kyprianou_Ch06_WorkerA_bertPoissonGeometricNonnegativeSeries
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.Real
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

/-- One sufficiently large positive mark guarantees crossing of the fixed level. -/
theorem solution (F : Measure Real) [IsProbabilityMeasure F]
    (hF : ∀ᵐ x ∂F, 0 ≤ x) (r : NNReal) (a : Real) :
    1 - Real.exp (-(r : Real) * (F.real (Ici a))) ≤
      (KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)).real (Ici a) := by
  let C := KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)
  have hC : IsProbabilityMeasure C := by
    rw [show C = _ from Kyprianou.Ch06.WorkerA.bertCompoundPoissonIIDMixture F r]
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp [Measure.smul_apply, Measure.map_apply (by fun_prop : Measurable (fun z : Fin _ → Real => ∑ i, z i)) MeasurableSet.univ]
    have hh := Kyprianou.Ch06.WorkerA.bertPoissonGeometricNonnegativeSeries r 1 (by norm_num)
    simpa using hh
  letI := hC
  have hcell (n : Nat) :
      ((Measure.pi (fun _ : Fin n => F)).map (fun z => ∑ i, z i)) (Iio a) ≤
        (F (Iio a)) ^ n := by
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
    have hp : ∀ᵐ z ∂Measure.pi (fun _ : Fin n => F), ∀ i, 0 ≤ z i := by
      apply ae_all_iff.mpr
      intro i
      exact (measurePreserving_eval (fun _ : Fin n => F) i).quasiMeasurePreserving.ae hF
    have hh : (fun z : Fin n → Real => ∑ i, z i) ⁻¹' Iio a ≤ᵐ[Measure.pi (fun _ : Fin n => F)]
        (univ.pi fun _ : Fin n => Iio a) := by
      filter_upwards [hp] with z hz
      change (∑ i, z i) < a → ∀ i ∈ (univ : Set (Fin n)), z i < a
      intro h
      intro i hi
      exact lt_of_le_of_lt (Finset.single_le_sum (f := z) (fun j _ => hz j) (Finset.mem_univ i)) h
    calc
      _ ≤ _ := measure_mono_ae hh
      _ = _ := by rw [Measure.pi_pi]; simp
  have hupper : C (Iio a) ≤ ENNReal.ofReal (Real.exp (-(r : Real) * F.real (Ici a))) := by
    rw [show C = _ from Kyprianou.Ch06.WorkerA.bertCompoundPoissonIIDMixture F r,
      Measure.sum_apply _ measurableSet_Iio]
    calc
      _ ≤ ∑' n : Nat, poissonMeasure r {n} * (F (Iio a))^n := by
        apply ENNReal.tsum_le_tsum
        intro n
        rw [Measure.smul_apply,smul_eq_mul]
        gcongr
        exact hcell n
      _ = _ := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top F (Iio a))]
        rw [Kyprianou.Ch06.WorkerA.bertPoissonGeometricNonnegativeSeries r _ ENNReal.toReal_nonneg]
        congr 2
        have hh := measureReal_compl (μ := F) measurableSet_Iio (s := Iio a)
        rw [compl_Iio] at hh
        simp [measureReal_def] at hh
        change F.real (Ici a) = 1 - F.real (Iio a) at hh
        rw [hh]
        change (r : Real) * ((F (Iio a)).toReal - 1) = _
        simp only [measureReal_def]
        ring
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at hr
  have hh := measureReal_compl (μ := C) (s := Iio a) measurableSet_Iio
  rw [compl_Iio] at hh
  simp [measureReal_def] at hh
  change C.real (Ici a) = 1 - C.real (Iio a) at hh
  change C.real (Iio a) ≤ _ at hr
  change _ ≤ C.real (Ici a)
  linarith
