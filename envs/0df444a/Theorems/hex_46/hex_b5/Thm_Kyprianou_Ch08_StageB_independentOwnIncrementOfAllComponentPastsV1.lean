-- Prove2me | Theorems.hex_46.hex_b5.Thm_Kyprianou_Ch08_StageB_independentOwnIncrementOfAllComponentPastsV1
-- name    : Kyprianou.Ch08.StageB.independentOwnIncrementOfAllComponentPastsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:41:20.260968+00:00
-- url     : https://prove2.me/theorems/46b58579-3e89-5512-a71f-795ff365ae8d
-- title:
--   Independent Own Increment Of All Component Pasts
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

theorem Kyprianou.Ch08.StageB.independentOwnIncrementOfAllComponentPastsV1 {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (i : ι)
    (M G : ι → MeasurableSpace Ω) (Q : MeasurableSpace Ω)
    (hM : ∀ j, M j ≤ mΩ) (hG : ∀ j, G j ≤ M j) (hQ : Q ≤ M i)
    (hI : iIndep M P) (hOwn : Indep Q (G i) P) :
    Indep Q (⨆ j, G j) P := by sorry
