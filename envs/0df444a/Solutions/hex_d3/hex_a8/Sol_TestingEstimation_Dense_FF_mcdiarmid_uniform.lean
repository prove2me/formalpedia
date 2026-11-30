-- Prove2me | solution 1 for TestingEstimation.Dense.FF.mcdiarmid_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:56:09.341021+00:00
-- url     : https://prove2.me/submissions/452086e3-ead9-4cb1-9a0d-1216489e93e9

import Theorems.hex_33.hex_20.Thm_RadGauss_RiskBound_mcdiarmid_inequality
import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

open MeasureTheory

namespace G1Mc

open TestingEstimation.Dense

theorem pi_real_singleton {X : Type} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (N : ℕ) (x : Fin N → X) :
    (Measure.pi (fun _ : Fin N => (PMF.uniformOfFintype X).toMeasure)).real {x} =
      1 / (Fintype.card (Fin N → X) : ℝ) := by
  rw [Measure.real, Measure.pi_singleton]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_fun, Fintype.card_fin]
  simp [ENNReal.toReal_inv]

theorem integral_eq_mean {X : Type} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (N : ℕ) (f : (Fin N → X) → ℝ) :
    ∫ x, f x ∂(Measure.pi (fun _ : Fin N => (PMF.uniformOfFintype X).toMeasure)) = mean f := by
  rw [integral_fintype Integrable.of_finite]
  simp only [pi_real_singleton, smul_eq_mul]
  unfold mean
  rw [← Finset.mul_sum]
  ring

theorem measure_eq_mean {X : Type} [Fintype X] [Nonempty X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (N : ℕ) (p : (Fin N → X) → Prop) [DecidablePred p] :
    ((Measure.pi (fun _ : Fin N => (PMF.uniformOfFintype X).toMeasure)) {x | p x}).toReal =
      mean (fun x => if p x then (1:ℝ) else 0) := by
  have hmeas : MeasurableSet {x | p x} := (Set.toFinite _).measurableSet
  rw [← integral_eq_mean N, ← Measure.real, ← integral_indicator_one hmeas]
  congr 1
  funext x
  by_cases hx : p x <;> simp [Set.indicator, hx]

theorem upper_tail {X : Type} [Fintype X] [Nonempty X] (N : ℕ)
    (f : (Fin N → X) → ℝ) (c : ℝ)
    (hc : ∀ (x : Fin N → X) (i : Fin N) (a : X), |f x - f (Function.update x i a)| ≤ c)
    (t : ℝ) (ht : 0 < t) :
    mean (fun x => if t ≤ f x - mean f then (1:ℝ) else 0) ≤
        Real.exp (-2 * t ^ 2 / ((N:ℝ) * c ^ 2)) := by
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have h := RadGauss.RiskBound.mcdiarmid_inequality N
    (fun _ : Fin N => (PMF.uniformOfFintype X).toMeasure) f (measurable_of_countable f)
    (fun _ => c) (fun i x a => hc x i a) t ht
  rw [integral_eq_mean] at h
  have hsum : (∑ _i : Fin N, c ^ 2) = (N:ℝ) * c ^ 2 := by simp
  rw [hsum] at h
  rw [← measure_eq_mean N (fun x => t ≤ f x - mean f)]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h

end G1Mc

open TestingEstimation.Dense

theorem solution {X : Type} [Fintype X] [Nonempty X] (N : ℕ)
    (f : (Fin N → X) → ℝ) (c : ℝ)
    (hc : ∀ (x : Fin N → X) (i : Fin N) (a : X), |f x - f (Function.update x i a)| ≤ c)
    (t : ℝ) (ht : 0 < t) :
    mean (fun x => if t ≤ f x - mean f then (1:ℝ) else 0) ≤
        Real.exp (-2 * t ^ 2 / ((N:ℝ) * c ^ 2)) ∧
    mean (fun x => if t ≤ mean f - f x then (1:ℝ) else 0) ≤
        Real.exp (-2 * t ^ 2 / ((N:ℝ) * c ^ 2)) := by
  refine ⟨G1Mc.upper_tail N f c hc t ht, ?_⟩
  have h := G1Mc.upper_tail N (fun x => - f x) c
    (fun x i a => by rw [show -f x - -f (Function.update x i a) =
      -(f x - f (Function.update x i a)) by ring, abs_neg]; exact hc x i a) t ht
  have hm : mean (fun x => - f x) = - mean f := by
    unfold mean; rw [Finset.sum_neg_distrib, neg_div]
  rw [hm] at h
  convert h using 3 with x
  congr 1
  apply propext
  constructor <;> intro h' <;> linarith

