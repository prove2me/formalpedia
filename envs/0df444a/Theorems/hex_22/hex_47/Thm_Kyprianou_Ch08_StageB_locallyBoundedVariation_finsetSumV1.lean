-- Prove2me | Theorems.hex_22.hex_47.Thm_Kyprianou_Ch08_StageB_locallyBoundedVariation_finsetSumV1
-- name    : Kyprianou.Ch08.StageB.locallyBoundedVariation_finsetSumV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:44:00.950915+00:00
-- url     : https://prove2.me/theorems/2247651b-b967-5bad-bd3a-02d15a94bbb8
-- title:
--   Locally Bounded Variation_finset Sum
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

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

theorem Kyprianou.Ch08.StageB.locallyBoundedVariation_finsetSumV1 {α ι : Type*} [LinearOrder α] (S : Finset ι) (f : ι → α → ℝ) (s : Set α)
    (hf : ∀ i ∈ S, LocallyBoundedVariationOn (f i) s) :
    LocallyBoundedVariationOn (fun t => ∑ i ∈ S, f i t) s := by sorry
