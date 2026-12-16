-- Prove2me | Theorems.hex_44.hex_fa.Thm_OAI_NumberTheory_EffectiveVojta_HerbrandSearch_eff_goal_s844
-- name    : OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal_s844
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T19:17:48.856305+00:00
-- url     : https://prove2.me/theorems/44faaa39-b844-55e2-8736-6d20853d5e0b
-- title:
--   OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal_s844: intermediate lemma from OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal` of [lean/OAI/NumberTheory/EffectiveVojta/HerbrandSearch/Computability.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HerbrandSearch/Computability.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.EffectiveVojta.HerbrandSearch`, with `open OAI.NumberTheory.Transcendence.Effective`, `open Herbrand`):
--
--   ```lean
--   theorem eff_goal_s844 (c : Clock) (φ ψ : Fm) : Eff (goal c φ ψ)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Fm` (definitions bundle `OAIQ844VE002` of this split); `OAI.NumberTheory.Transcendence.Effective.Eff`, `OAI.NumberTheory.Transcendence.Effective.repFun` and `OAI.NumberTheory.Transcendence.Effective.repNat` (definitions bundle `OAIQ844VE006` of this split); `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.Test` (definitions bundle `OAIQ844VE007` of this split); `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Clock`, `OAI.NumberTheory.Transcendence.Effective.repProd` and `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Herbrand.goal` (definitions bundle `OAIQ844VE028` of this split); `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest` (definitions bundle `OAIQ844VE247` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.EffectiveVojta.prescribed_correct_s844` and `OAI.NumberTheory.EffectiveVojta.solve_correct_s844` of this split import it.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/HerbrandSearch/Computability.lean (declaration OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal)

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Computability.Partrec
import Mathlib.Computability.PartrecCode
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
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
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_5c.hex_b5.Def_OAIQ844VE247

section

attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.EffectiveVojta.HerbrandSearch

open OAI.NumberTheory.Transcendence.Effective
open Herbrand

attribute [local instance] OAI.NumberTheory.EffectiveVojta.HerbrandSearch.instERepTest
set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem eff_goal_s844 (c : Clock) (φ ψ : Fm) : Eff (goal c φ ψ) := by
  sorry

end OAI.NumberTheory.EffectiveVojta.HerbrandSearch
end
