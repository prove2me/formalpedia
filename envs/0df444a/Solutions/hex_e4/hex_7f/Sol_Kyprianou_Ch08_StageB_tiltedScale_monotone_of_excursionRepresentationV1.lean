-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.tiltedScale_monotone_of_excursionRepresentationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:05:26.547811+00:00
-- url     : https://prove2.me/submissions/cd9de9cc-7095-4522-ae74-540c1eff7317

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution
    (ψ W : ℝ → ℝ) (q : ℝ) (m : Measure ℝ)
    (hW : IsQScale ψ q W) (hRep : HasQExcursionScaleRepresentation ψ q W m) :
    MonotoneOn (tiltedScale (Phi ψ q) W) (Ici (0 : ℝ)) := by
  let c := Phi ψ q
  let V := tiltedScale c W
  have hV (x a : ℝ) (hx : 0 < x) (ha : x < a) : V x ≤ V a := by
    obtain ⟨hInt, hFormula⟩ := hRep.2 x a hx ha
    let f : ℝ → ℝ := fun t => c + (m (Ici t)).toReal
    have hfi : IntervalIntegrable f volume x a := by
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mpr hInt
    have hLower : c*(a-x) ≤ ∫ t in x..a, f t := by
      have hle := intervalIntegral.integral_mono_on ha.le (intervalIntegrable_const (c := c)) hfi
        (fun t _ => by dsimp [f]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg)
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
      exact hle
    have hLe_exp : Real.exp (-c*x + -(∫ t in x..a, f t)) ≤ Real.exp (-c*a) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    change Real.exp (-c * x) * W x ≤ Real.exp (-c * a) * W a
    rw [hFormula, mul_left_comm, ← Real.exp_add, mul_comm (Real.exp (-c*a)) (W a)]
    exact mul_le_mul_of_nonneg_left hLe_exp (hW.2.2.1 a)
  intro x hx a _ hxa
  by_cases hxx : 0 < x
  · rcases eq_or_lt_of_le hxa with h | h
    · rw [h]
    · exact hV x a hxx h
  · have hx0 : x = 0 := le_antisymm (le_of_not_gt hxx) hx
    subst x
    rcases eq_or_lt_of_le hxa with h | ha
    · rw [← h]
    · have hc : ContinuousOn V (Ici (0 : ℝ)) := by
        change ContinuousOn (fun x : ℝ => Real.exp (-c*x) * W x) (Ici 0)
        exact ((Real.continuous_exp.comp ((continuous_const : Continuous (fun _ : ℝ => -c)).mul continuous_id)).continuousOn).mul hW.2.2.2.1
      have hT : Tendsto V (𝓝[>] (0 : ℝ)) (𝓝 (V 0)) :=
        (hc 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
      apply le_of_tendsto hT
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with x hx hxa
      exact hV x a hx hxa
