-- Prove2me | Theorems.hex_38.hex_ca.Thm_OAI_NumberTheory_Transcendence_Effective_can_enum_cover_s844
-- name    : OAI.NumberTheory.Transcendence.Effective.can_enum_cover_s844
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T18:05:07.41785+00:00
-- url     : https://prove2.me/theorems/38ca176b-db9d-5e9b-82d2-faa530cf1255
-- title:
--   OAI.NumberTheory.Transcendence.Effective.can_enum_cover_s844: intermediate lemma from OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Effective.can_enum_cover` of [lean/OAI/NumberTheory/Transcendence/Eff/Search.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/Search.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Effective`, with `open Nat.Partrec (Code)`):
--
--   ```lean
--   theorem can_enum_cover_s844 :
--       Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst) (@OAI.NumberTheory.Transcendence.Effective.eSome (Type u) fun (β : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eSome (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.eSome (β → α) fun (f : β → α) ↦ OAI.NumberTheory.Transcendence.Effective.ensureE (@Function.Surjective β α f) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.enumerate β inst_1) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.indexable β inst_1) (@OAI.NumberTheory.Transcendence.Effective.getE (β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ α) inst_1 fun (x : β) ↦ inst) f))))))
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Effective.Can`, `OAI.NumberTheory.Transcendence.Effective.ERep`, `OAI.NumberTheory.Transcendence.Effective.eAll`, `OAI.NumberTheory.Transcendence.Effective.eArrow`, `OAI.NumberTheory.Transcendence.Effective.eBoth`, `OAI.NumberTheory.Transcendence.Effective.eSome`, `OAI.NumberTheory.Transcendence.Effective.ensureE`, `OAI.NumberTheory.Transcendence.Effective.getE` and `OAI.NumberTheory.Transcendence.Effective.repFun` (definitions bundle `OAIQ844VE006` of this split); `OAI.NumberTheory.Transcendence.Effective.enumerate` (definitions bundle `OAIQ844VE028` of this split); `OAI.NumberTheory.Transcendence.Effective.indexable` (definitions bundle `OAIQ844VE054` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.Transcendence.Effective.can_enum_sigma_s844` of this split imports it.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/Search.lean (declaration OAI.NumberTheory.Transcendence.Effective.can_enum_cover)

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
import Definitions.hex_7e.hex_c8.Def_OAIQ844VE054

section

attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

open Nat.Partrec (Code)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_enum_cover_s844 :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (@OAI.NumberTheory.Transcendence.Effective.enumerate α inst) (@OAI.NumberTheory.Transcendence.Effective.eSome (Type u) fun (β : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eSome (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.eSome (β → α) fun (f : β → α) ↦ OAI.NumberTheory.Transcendence.Effective.ensureE (@Function.Surjective β α f) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.enumerate β inst_1) (OAI.NumberTheory.Transcendence.Effective.eBoth (@OAI.NumberTheory.Transcendence.Effective.indexable β inst_1) (@OAI.NumberTheory.Transcendence.Effective.getE (β → α) (@OAI.NumberTheory.Transcendence.Effective.repFun β (fun (a : β) ↦ α) inst_1 fun (x : β) ↦ inst) f)))))) := by
  sorry

end OAI.NumberTheory.Transcendence.Effective
end
end
