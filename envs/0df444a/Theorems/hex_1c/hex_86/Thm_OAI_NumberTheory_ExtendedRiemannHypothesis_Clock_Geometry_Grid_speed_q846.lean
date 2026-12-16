-- Prove2me | Theorems.hex_1c.hex_86.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Grid_speed_q846
-- name    : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.speed_q846
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T15:26:17.548747+00:00
-- url     : https://prove2.me/theorems/1c8693df-fbb0-5785-8f7a-0f2ec4f4cae0
-- title:
--   OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.speed_q846: intermediate lemma from OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.speed` of [lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Motion.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Motion.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid`, with `open OAI.NumberTheory.Transcendence.Tensor (Plane)`):
--
--   ```lean
--   lemma speed_q846 {P Q : Plane} {n : ℕ} {i j : g.Bin} (hn : n < 2 * p.k)
--       (hq : c.Letter Q) (hf : c.Forward n P) (ht : c.Target (n + 1) (Q + P))
--       (hj : P ∈ g.fan.cover j) (hi : Q + P ∈ g.fan.cover i) :
--       (Q 0 ≤ p.a / 4 → g.time i - g.time j < p.a) ∧
--       (4 * p.b ≤ Q 0 → p.b ≤ g.time i - g.time j)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params`, `OAI.NumberTheory.Transcendence.Tensor.Plane`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.b` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.k` (definitions bundle `OAIQ846ER000` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.cover`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Forward`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Letter`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.Target`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.Bin` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.time` (definitions bundle `OAIQ846ER003` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.fan` (definitions bundle `OAIQ846ER013` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.digit_q846` of this split imports it.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Geometry/Motion.lean (declaration OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.speed)

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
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
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.UnitInterval
import Definitions.hex_e0.hex_88.Def_OAIQ846ER013

section

attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

namespace Grid

variable {c : Frame p} (g : Grid c)

lemma speed_q846 {P Q : Plane} {n : ℕ} {i j : g.Bin} (hn : n < 2 * p.k)
    (hq : c.Letter Q) (hf : c.Forward n P) (ht : c.Target (n + 1) (Q + P))
    (hj : P ∈ g.fan.cover j) (hi : Q + P ∈ g.fan.cover i) :
    (Q 0 ≤ p.a / 4 → g.time i - g.time j < p.a) ∧
    (4 * p.b ≤ Q 0 → p.b ≤ g.time i - g.time j) := by
  sorry

end Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end
