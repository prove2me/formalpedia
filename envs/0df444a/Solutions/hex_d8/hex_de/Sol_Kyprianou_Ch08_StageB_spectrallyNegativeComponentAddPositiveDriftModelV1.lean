-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.spectrallyNegativeComponentAddPositiveDriftModelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:44:21.449227+00:00
-- url     : https://prove2.me/submissions/6dd9bad7-3bce-4ef9-9a9c-55d6f1ec6373

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_9c.hex_1a.Thm_Kyprianou_Ch08_StageB_levyProcessAddDeterministicLinearDriftV1
import Theorems.hex_f2.hex_58.Thm_Kyprianou_Ch08_StageB_levyTripletLawAddDeterministicLinearDriftV1
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (T : LevyKhintchineTriple)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hNeg : T.levyMeasure (Ici (0 : ℝ)) = 0)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (X t)) ξ =
      Complex.exp (((t : ℝ) : ℂ)*Kyprianou.Ch01.levyTripleExponent T ξ)) :
    ∃ (c : ℝ) (D : SpectrallyNegativeModel Ω P),
      0 ≤ c ∧ D.X = (fun t w => X t w+c*(t : ℝ)) ∧
      D.triplet = {T with drift := T.drift+c} := by
  have hSome : ∃ n : ℕ, P {w | 0 < X 1 w+(n : ℝ)} ≠ 0 := by
    by_contra! h
    have hh (n : ℕ) : ∀ᵐ w ∂P, X 1 w+(n : ℝ) ≤ 0 := by
      rw [ae_iff]
      simpa only [not_le] using h n
    have hFalse : ∀ᵐ w ∂P, False := by
      filter_upwards [ae_all_iff.mpr hh] with w hw
      obtain ⟨n, hn⟩ := exists_nat_gt (-(X 1 w))
      have hp := hw n
      linarith
    exact (NeZero.ne P) (by simpa using hFalse)
  obtain ⟨n, hn⟩ := hSome
  let c : ℝ := n
  let Y : ℝ≥0 → Ω → ℝ := fun t w => X t w+c*(t : ℝ)
  have hY := levyProcessAddDeterministicLinearDriftV1 P X hX c
  have hNon : ¬ (∀ᵐ w ∂P, Antitone (fun t : ℝ≥0 => Y t w)) := by
    intro ha
    have hp : ∀ᵐ w ∂P, X 1 w+(n : ℝ) ≤ 0 := by
      filter_upwards [ha] with w hw
      have hh := hw (show (0 : ℝ≥0) ≤ 1 from zero_le_one)
      simpa [Y,c,hX.start_zero] using hh
    exact hn (by simpa only [not_le] using (ae_iff.mp hp))
  refine ⟨c, {
    X := Y
    levy := hY
    triplet := {T with drift := T.drift+c}
    characteristic := levyTripletLawAddDeterministicLinearDriftV1 P X T hChar c
    negativeJumps := hNeg
    gaussianCoefficient := Real.sqrt (T.gaussianVariance : ℝ)
    gaussianNonnegative := Real.sqrt_nonneg _
    gaussianVarianceMatch := Real.sq_sqrt (NNReal.coe_nonneg _)
    excludesNegativeSubordinator := hNon }, Nat.cast_nonneg _, rfl, rfl⟩
