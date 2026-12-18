-- Prove2me | Theorems.hex_14.hex_72.Thm_OAI_NumberTheory_Beal_Pair_Ranges_verified_wheel_7_q852
-- name    : OAI.NumberTheory.Beal.Pair.Ranges.verified_wheel_7_q852
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-18T05:17:28.827513+00:00
-- url     : https://prove2.me/theorems/1472d206-22e9-5b21-a36e-d2db109a0d13
-- title:
--   OAI.NumberTheory.Beal.Pair.Ranges.verified_wheel_7_q852: intermediate lemma from OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Beal.Pair.Ranges.verified_wheel_7` of [lean/OAI/NumberTheory/Beal/Pair/Verify.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Pair/Verify.lean) at commit d8a83e9, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Beal.Pair.Ranges`):
--
--   ```lean
--   theorem verified_wheel_7_q852 :
--       Split (fun r => (exps 7 103).all fun k =>
--         (2^99).ble ((2^15)^k) && scan (fun z => Wheel.check (z^k)) k (2^99) (2^8) 15 (r+1)) 5 224
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Beal.Pair.Ranges.Split`, `OAI.NumberTheory.Beal.Pair.Ranges.exps` and `OAI.NumberTheory.Beal.Pair.Ranges.scan` (definitions bundle `OAIQ852BL002` of this split); `OAI.NumberTheory.Beal.Pair.Wheel.check` (definitions bundle `OAIQ852BL010` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.Beal.Pair.Ranges.verified_wheel_q852` of this split imports it.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); Lean: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Pair/Verify.lean (declaration OAI.NumberTheory.Beal.Pair.Ranges.verified_wheel_7)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
namespace OAI.NumberTheory.Beal.Pair.Ranges

set_option Elab.async false
set_option maxHeartbeats 0

theorem verified_wheel_7_q852 :
    Split (fun r => (exps 7 103).all fun k =>
      (2^99).ble ((2^15)^k) && scan (fun z => Wheel.check (z^k)) k (2^99) (2^8) 15 (r+1)) 5 224 := by
  sorry

end OAI.NumberTheory.Beal.Pair.Ranges
end
end
