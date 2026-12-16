-- Prove2me | Theorems.hex_01.hex_20.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_mul_q846
-- name    : OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.mul_q846
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T14:50:07.250131+00:00
-- url     : https://prove2.me/theorems/01200a9e-fd65-50cf-a6d9-f7440d1df992
-- title:
--   OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.mul_q846: intermediate lemma from OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.mul` of [lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale`):
--
--   ```lean
--   theorem mul_q846 (x y : ℝ) (s : Bool) (n d : Nat) (t : Bool) (p q : Nat)
--       (h : Scale x 1 s n d) (g : Scale y 1 t p q) : Scale (x * y) 1 (s != t) (n * p) (d * q)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale` (definitions bundle `OAIQ846ER001` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.rates_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3954_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3961_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4082_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4083_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4085_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.eventually_margin_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.high_polylog_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.unboundedGain_of_digitCircuits_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Extract.pass_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Kin_slope_q846` of this split import it.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean (declaration OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.mul)

import Lean
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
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
import Definitions.hex_5a.hex_23.Def_OAIQ846ER001

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

section

namespace Scale

theorem mul_q846 (x y : ℝ) (s : Bool) (n d : Nat) (t : Bool) (p q : Nat)
    (h : Scale x 1 s n d) (g : Scale y 1 t p q) : Scale (x * y) 1 (s != t) (n * p) (d * q) := by
  sorry

end Scale

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

end
