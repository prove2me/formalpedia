-- Prove2me | Theorems.hex_11.hex_96.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Upgrade_slack_ok_q846
-- name    : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.slack_ok_q846
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T14:51:29.523552+00:00
-- url     : https://prove2.me/theorems/1196cbc3-1669-54a6-9b7f-98da602ca92b
-- title:
--   OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.slack_ok_q846: intermediate lemma from OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.slack_ok` of [lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade`, with `open NumberField Primes Real`):
--
--   ```lean
--   lemma slack_ok_q846 (Q : DigitPrime K) (sa : ScaleParams) (C B₀ : ℕ) :
--       ∀ᶠ b : ℕ in Filter.atTop, ∀ m : ℕ, m = b ^ sa.J →
--         B₀ ≤ slack C m ∧
--         Q.q ≤ slack C m ∧
--         (slack C m) ^ 500 ≤ b ∧
--         (m : ℝ) ≤ exp (slack C m) ∧
--         (m : ℝ) ^ C ≤ exp (slack C m) ∧
--         (log m) ^ C ≤ slack C m ∧
--         Q.C ≤ slack C m ∧
--         1 / (slack C m : ℝ) ≤ Q.c
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams` (definitions bundle `OAIQ846ER000` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.slack` (definitions bundle `OAIQ846ER002` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.eventually_size_q846` of this split imports it.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean (declaration OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.slack_ok)

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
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
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_2a.hex_6c.Def_OAIQ846ER000
import Definitions.hex_27.hex_ee.Def_OAIQ846ER002

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Primes Real

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma slack_ok_q846 (Q : DigitPrime K) (sa : ScaleParams) (C B₀ : ℕ) :
    ∀ᶠ b : ℕ in Filter.atTop, ∀ m : ℕ, m = b ^ sa.J →
      B₀ ≤ slack C m ∧
      Q.q ≤ slack C m ∧
      (slack C m) ^ 500 ≤ b ∧
      (m : ℝ) ≤ exp (slack C m) ∧
      (m : ℝ) ^ C ≤ exp (slack C m) ∧
      (log m) ^ C ≤ slack C m ∧
      Q.C ≤ slack C m ∧
      1 / (slack C m : ℝ) ≤ Q.c := by
  sorry

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end
