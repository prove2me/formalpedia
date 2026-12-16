-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Effective.Tactic.unpackSome_s844
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T18:06:22.384477+00:00
-- url     : https://prove2.me/submissions/d81c298f-6cc1-44ac-9f02-8817b475e24d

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
import Mathlib.Computability.PartrecCode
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
import Definitions.hex_a4.hex_37.Def_OAIQ844VE027

section
-- module Solutions.OAIQ844VE.Transcendence_Eff_Steps
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The eff tactics: synthesis steps

Expression builders for basic steps, shared between automatic search and
manual tactics.

An Evidence consists of a program e and a proof that it solves the task A
at environment s, i.e. `Solves A (e.run s)`. We can manipulate this pair as
a unit.

For manual tactics we also have an interface to Lean goals: these are of
type `Runs s e A` (a wrapper), with e a metavariable in the uniformity
context. That is, all program holes are created in a common outer context;
later when a tactic produces a program to assign to a hole, it must make
sense in that outer context.
-/

section

/-! # Individual steps for eff manual proofs -/


namespace OAI.NumberTheory.Transcendence.Effective.Tactic

universe u

theorem unpackSome_s844_oai (s : EEnv) (e : EProg) (C : Prop) (α : Sort u) (A : α → ETask)
    (k : ∀ x, Runs s e (A x) → C) : Runs s e (eSome A) → C :=
  fun h => Exists.elim h.unwrap fun x hx => k x (.wrap hx)

open Lean Meta Elab Lean.Elab.Tactic


end OAI.NumberTheory.Transcendence.Effective.Tactic
end
end

theorem solution.{u} : type_of% @OAI.NumberTheory.Transcendence.Effective.Tactic.unpackSome_s844_oai.{u} := @OAI.NumberTheory.Transcendence.Effective.Tactic.unpackSome_s844_oai.{u}
