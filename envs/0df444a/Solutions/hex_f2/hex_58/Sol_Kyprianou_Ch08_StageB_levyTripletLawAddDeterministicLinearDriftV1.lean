-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.levyTripletLawAddDeterministicLinearDriftV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:41:35.274864+00:00
-- url     : https://prove2.me/submissions/a1be782a-61aa-4a83-a6dc-f0ccbc2f7a67

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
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
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (T : LevyKhintchineTriple)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (X t)) ξ =
      Complex.exp (((t : ℝ) : ℂ)*Kyprianou.Ch01.levyTripleExponent T ξ))
    (c : ℝ) (t : ℝ≥0) (ξ : ℝ) :
    charFun (P.map (fun w => X t w + c*(t : ℝ))) ξ =
      Complex.exp (((t : ℝ) : ℂ)*Kyprianou.Ch01.levyTripleExponent {T with drift := T.drift+c} ξ) := by
  have hM : AEMeasurable (X t) P := by
    apply AEMeasurable.of_map_ne_zero
    intro h
    have hf := hChar t 0
    rw [h, charFun_zero] at hf
    have hz : Complex.exp (((t : ℝ) : ℂ)*Kyprianou.Ch01.levyTripleExponent T 0) = 0 := by
      simpa [measureReal_def] using hf.symm
    exact Complex.exp_ne_zero _ hz
  have hm : P.map (fun w => X t w+c*(t : ℝ)) =
      (P.map (X t)).map (fun z : ℝ => z+c*(t : ℝ)) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_id.add measurable_const).aemeasurable hM).symm
  rw [hm,charFun_map_add_const,hChar, ← Complex.exp_add]
  congr 1
  simp only [Kyprianou.Ch01.levyTripleExponent, Real.inner_apply,
    Complex.ofReal_mul, Complex.ofReal_add]
  ring
