-- Prove2me | Theorems.hex_15.hex_44.Thm_OAI_NumberTheory_Transcendence_Curves_RCost_Short_Joint_along_q847
-- name    : OAI.NumberTheory.Transcendence.Curves.RCost.Short.Joint.along_q847
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T22:26:20.700088+00:00
-- url     : https://prove2.me/theorems/15444eaa-0ad9-560a-a73f-4dcd9c1a593e
-- title:
--   OAI.NumberTheory.Transcendence.Curves.RCost.Short.Joint.along_q847: intermediate lemma from OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Curves.RCost.Short.Joint.along` of [lean/OAI/NumberTheory/Transcendence/Curves/RCost/Height.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Curves/RCost/Height.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Curves.RCost.Short.Joint`, with `open Cover`, `open LaurentSeries Arith Arith.Gauge`, `open Real`, `open Module Function`, `open scoped TensorProduct`):
--
--   ```lean
--   theorem along_q847 (hf : Splits f) :
--       costOf (gtw A T c (B L)) ≤
--         costOf (gtw A T c (pred L)) + A.deg * base T c + 54 * err E (cap A * cap T)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.instIsAlgClosureRatSubtypeComplexMemIntermediateFieldQbar`, `OAI.NumberTheory.Transcendence.qbar` and `OAI.NumberTheory.Transcendence.Curves.Cover.deg` (definitions bundle `OAIQ847CP000` of this split); `OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemEmb` (definitions bundle `OAIQ847CP001` of this split); `OAI.NumberTheory.Transcendence.Curves.Cover.Splits` and `OAI.NumberTheory.Transcendence.Curves.Cover.W` (definitions bundle `OAIQ847CP005` of this split); `OAI.NumberTheory.Transcendence.Curves.RCost.Short.B`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.Joint`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.Place`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.TW`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.base`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.cap`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.costOf`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.err`, `OAI.NumberTheory.Transcendence.Curves.RCost.Short.gtw` and `OAI.NumberTheory.Transcendence.Curves.RCost.Short.pred` (definitions bundle `OAIQ847CP012` of this split); `OAI.NumberTheory.Transcendence.Curves.Cover`, `OAI.NumberTheory.Transcendence.Curves.Line`, `OAI.NumberTheory.Transcendence.Curves.Line.R` and `OAI.NumberTheory.Transcendence.Curves.Line.instCommRingR` (definitions bundle `OAIQ847CP058` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.Transcendence.Curves.RCost.DetCost.assembled_q847` of this split imports it.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Curves/RCost/Height.lean (declaration OAI.NumberTheory.Transcendence.Curves.RCost.Short.Joint.along)

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Polynomial.GaussNorm
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Trace.Defs
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Basic
import Definitions.hex_4d.hex_61.Def_OAIQ847CP012

section

attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instIsAnalyticCurve _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBPR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.Pair.instIsScalarTowerCarrierBQR _root_.OAI.NumberTheory.Transcendence.Curves.Projection.instAwaySCarrierB _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instAlgebraRComplexA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instCommRingA _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFiniteTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveCarrier _root_.OAI.NumberTheory.Transcendence.Curves.instSmoothCurveR _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_qPart _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

namespace RCost
open Cover

namespace Short

open LaurentSeries Arith Arith.Gauge
attribute [local instance low] HahnSeries.powerSeriesAlgebra

variable {L : Line qbar} {A : Cover L} {c : qbar}

variable {z : Option qbar} {e : ℕ+} {j : ℤ}

open Real

variable {E : Place → ℝ} {n : ℕ}

open Module Function
open scoped TensorProduct

set_option maxSynthPendingDepth 8

namespace Joint

variable {T : Cover L} {f : Fin A.deg → A →ₐ[L.R] T}
variable (b : Joint A T c E)
include b

theorem along_q847 (hf : Splits f) :
    costOf (gtw A T c (B L)) ≤
      costOf (gtw A T c (pred L)) + A.deg * base T c + 54 * err E (cap A * cap T) := by
  sorry

end Joint

end Short
end RCost
end OAI.NumberTheory.Transcendence.Curves
end
end
end
