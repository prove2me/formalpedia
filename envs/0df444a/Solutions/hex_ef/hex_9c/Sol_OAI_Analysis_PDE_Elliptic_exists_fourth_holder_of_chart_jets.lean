-- Prove2me | solution 1 for OAI.Analysis.PDE.Elliptic.exists_fourth_holder_of_chart_jets
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T15:39:24.469264+00:00
-- url     : https://prove2.me/submissions/52dec054-e6f0-4a98-bef4-5f9b7be274d4

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UnitInterval
import Definitions.hex_fe.hex_c1.Def_OAIQ538LSB009
import Theorems.hex_51.hex_1d.Thm_OAI_Analysis_PDE_Elliptic_exists_quadrilinear_holder_of_coordinates
import Theorems.hex_66.hex_34.Thm_OAI_Analysis_PDE_Elliptic_fourth_fderiv_comp
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_CommutatorHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform Hölder bounds for the lower-order commutator. The coefficient
and solution enter only through their existing C^α first and second jets. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder InnerProductSpace

variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

omit [FiniteDimensional ℝ E] in
theorem holderEvaluate_norm_le (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] F) α) {v : E} (hv : ‖v‖ ≤ 1) :
    ‖holderEvaluate A v‖ ≤ ‖A‖ := by
  have hb : ‖ContinuousLinearMap.apply ℝ F v‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L
    exact (L.le_opNorm v).trans (by nlinarith [norm_nonneg L])
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le _ A).trans (by nlinarith [norm_nonneg A])

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HolderActions
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E F : Type*} [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsThirdSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsFourthGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.actionsFourthSpace
theorem holderAction_bound (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] F) α)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {R N : ℝ} (hR : 0 ≤ R) (_ : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα A a‖ ≤ 2*R*N := by
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα A a).trans (by gcongr)

theorem holderAction₂_bound (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] F) α)
    (a b : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {R N : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) :
    ‖holderAction₂ hα A a b‖ ≤ (2*N)^2*R := by
  apply (holderAction_bound hα _ b (by positivity) hN
    (holderAction_bound hα A a hR hN hA ha) hb).trans
  exact le_of_eq (by ring)

theorem holderAction₃_bound (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {R N : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) :
    ‖holderAction₃ hα A a b c‖ ≤ (2*N)^3*R := by
  apply (holderAction_bound hα _ c (by positivity) hN
    (holderAction₂_bound hα A a b hR hN hA ha hb) hc).trans
  exact le_of_eq (by ring)

theorem holderAction₄_bound (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α)
    (a b c d : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {R N : ℝ} (hR : 0 ≤ R) (hN : 0 ≤ N)
    (hA : ‖A‖ ≤ R) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) (hd : ‖d‖ ≤ N) :
    ‖holderAction₄ hα A a b c d‖ ≤ (2*N)^4*R := by
  apply (holderAction_bound hα _ d (by positivity) hN
    (holderAction₃_bound hα A a b c hR hN hA ha hb hc) hd).trans
  exact le_of_eq (by ring)

theorem holder_action_power_mono {N R : ℝ} (hN : 1 ≤ N) (hR : 0 ≤ R)
    {k : ℕ} (hk : k ≤ 4) : (2*N)^k*R ≤ (2*N)^4*R :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 2*N) hk) hR

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_CompositionHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar4Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField4Space
omit [FiniteDimensional ℝ E] in
theorem holderFourthComposeTerms_bound (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    {R N : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hD : ‖D‖ ≤ R) (hH : ‖H‖ ≤ R) (hT : ‖T‖ ≤ R) (hQ : ‖Q‖ ≤ R)
    (hJ : ‖J‖ ≤ N) (hK : ‖K‖ ≤ N) (hL : ‖L‖ ≤ N) (hV : ‖V‖ ≤ N)
    {q v w z : E} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (i : Fin 15) :
    ‖holderFourthComposeTerms hα D H T Q J K L V q v w z i‖ ≤ (2*N)^4*R := by
  have hN₀ : 0 ≤ N := le_trans zero_le_one hN
  have hj (a : E) (ha : ‖a‖ ≤ 1) : ‖holderEvaluate J a‖ ≤ N :=
    (holderEvaluate_norm_le J ha).trans hJ
  have hk (a b : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      ‖holderEvaluate (holderEvaluate K a) b‖ ≤ N :=
    (holderEvaluate_norm_le _ hb).trans ((holderEvaluate_norm_le K ha).trans hK)
  have hl (a b c : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
      ‖holderEvaluate (holderEvaluate (holderEvaluate L a) b) c‖ ≤ N :=
    (holderEvaluate_norm_le _ hc).trans
      ((holderEvaluate_norm_le _ hb).trans ((holderEvaluate_norm_le L ha).trans hL))
  have hvv (a b c d : E) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
      ‖holderEvaluate (holderEvaluate (holderEvaluate (holderEvaluate V a) b) c) d‖ ≤ N :=
    (holderEvaluate_norm_le _ hd).trans ((holderEvaluate_norm_le _ hc).trans
      ((holderEvaluate_norm_le _ hb).trans ((holderEvaluate_norm_le V ha).trans hV)))
  have h1 (a : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (ha : ‖a‖ ≤ N) :
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D a‖ ≤ (2*N)^4*R := by
    calc
      _ ≤ 2*R*N := holderAction_bound hα D a hR hN₀ hD ha
      _ = (2*N)^1*R := by ring
      _ ≤ _ := holder_action_power_mono hN hR (by norm_num)
  have h2 (a b : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) :
      ‖holderAction₂ hα H a b‖ ≤ (2*N)^4*R :=
    (holderAction₂_bound hα H a b hR hN₀ hH ha hb).trans
      (holder_action_power_mono hN hR (by norm_num))
  have h3 (a b c : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) :
      ‖holderAction₃ hα T a b c‖ ≤ (2*N)^4*R :=
    (holderAction₃_bound hα T a b c hR hN₀ hT ha hb hc).trans
      (holder_action_power_mono hN hR (by norm_num))
  have h4 (a b c d : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (ha : ‖a‖ ≤ N) (hb : ‖b‖ ≤ N) (hc : ‖c‖ ≤ N) (hd : ‖d‖ ≤ N) :
      ‖holderAction₄ hα Q a b c d‖ ≤ (2*N)^4*R :=
    holderAction₄_bound hα Q a b c d hR hN₀ hQ ha hb hc hd
  fin_cases i
  · exact h4 _ _ _ _ (hj q hq) (hj v hv) (hj w hw) (hj z hz)
  · exact h3 _ _ _ (hk q v hq hv) (hj w hw) (hj z hz)
  · exact h3 _ _ _ (hj v hv) (hk q w hq hw) (hj z hz)
  · exact h3 _ _ _ (hj v hv) (hj w hw) (hk q z hq hz)
  · exact h3 _ _ _ (hj q hq) (hk v w hv hw) (hj z hz)
  · exact h2 _ _ (hl q v w hq hv hw) (hj z hz)
  · exact h2 _ _ (hk v w hv hw) (hk q z hq hz)
  · exact h3 _ _ _ (hj q hq) (hj w hw) (hk v z hv hz)
  · exact h2 _ _ (hk q w hq hw) (hk v z hv hz)
  · exact h2 _ _ (hj w hw) (hl q v z hq hv hz)
  · exact h3 _ _ _ (hj q hq) (hj v hv) (hk w z hw hz)
  · exact h2 _ _ (hk q v hq hv) (hk w z hw hz)
  · exact h2 _ _ (hj v hv) (hl q w z hq hw hz)
  · exact h2 _ _ (hj q hq) (hl v w z hv hw hz)
  · exact h1 _ (hvv q v w z hq hv hw hz)


end OAI.Analysis.PDE.Elliptic
end
end


section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_CompositionHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeScalar4Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeField4Space
omit [FiniteDimensional ℝ E] in
theorem holderFourthComposeComponent_bound (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    {R N : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hD : ‖D‖ ≤ R) (hH : ‖H‖ ≤ R) (hT : ‖T‖ ≤ R) (hQ : ‖Q‖ ≤ R)
    (hJ : ‖J‖ ≤ N) (hK : ‖K‖ ≤ N) (hL : ‖L‖ ≤ N) (hV : ‖V‖ ≤ N)
    {q v w z : E} (hq : ‖q‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    ‖holderFourthComposeComponent hα D H T Q J K L V q v w z‖ ≤ 15*((2*N)^4*R) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 15, (2*N)^4*R := Finset.sum_le_sum (fun i _ =>
      holderFourthComposeTerms_bound hα D H T Q J K L V hR hN hD hH hT hQ hJ hK hL hV hq hv hw hz i)
    _ = _ := by simp


omit [FiniteDimensional ℝ E] in
theorem value_holderFourthComposeComponent (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (q v w z : E) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderFourthComposeComponent hα D H T Q J K L V q v w z) x =
      fourthChainValue (OAI.Analysis.Normed.Function.Holder.HolderMap.value D x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value H x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value T x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value L x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value V x) q v w z := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM (holderFourthComposeComponent hα D H T Q J K L V q v w z) x = _
  simp [holderFourthComposeComponent, holderFourthComposeTerms, Fin.sum_univ_succ,
    OAI.Analysis.Normed.Function.Holder.HolderMap.value_add, holderAction₂, holderAction₃, holderAction₄, fourthChainValue, add_assoc]


end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_ComposeTensor
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype I]

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeTensor1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeTensor1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeTensor2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeTensor2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeTensor3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeTensor3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeTensor4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeTensor4Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeMap1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeMap1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeMap2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeMap2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeMap3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeMap3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeMap4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthComposeMap4Space
omit [FiniteDimensional ℝ E] in
/-- Quantitative fourth-order coordinate transport, linear in the outer
jet bound; only the fixed chart contributes the fourth-power factor. -/
theorem exists_composed_fourth_holder
    (b : OrthonormalBasis I ℝ E) {S : Set E} {α : ℝ} (hα : 0 ≤ α)
    {u : E → ℝ} {G : E → E} (hu : ContDiff ℝ 4 u) (hG : ContDiff ℝ 4 G)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] ℝ) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (Q : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
    (L : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (hD : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u (G x))
    (hH : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) (G x))
    (hT : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (G x))
    (hQ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) (G x))
    (hJ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hL : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value L x = fderiv ℝ (fderiv ℝ (fderiv ℝ G)) x)
    (hV : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ G))) x)
    {R N : ℝ} (hR : 0 ≤ R) (hN : 1 ≤ N)
    (hDn : ‖D‖ ≤ R) (hHn : ‖H‖ ≤ R) (hTn : ‖T‖ ≤ R) (hQn : ‖Q‖ ≤ R)
    (hJn : ‖J‖ ≤ N) (hKn : ‖K‖ ≤ N) (hLn : ‖L‖ ≤ N) (hVn : ‖V‖ ≤ N) :
    HasFourthHolderBound S α (fun y => u (G y)) ((Fintype.card I : ℝ)^4*(15*((2*N)^4*R))) := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ (fun y => u (G y))) := (hu.comp hG).fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y))))) :=
    h₂.fderiv_right (by norm_num)
  apply exists_quadrilinear_holder_of_coordinates b hα (by positivity) _
    ((h₃.continuous_fderiv one_ne_zero).comp continuous_subtype_val)
    (fun i j k l => holderFourthComposeComponent hα D H T Q J K L V (b i) (b j) (b k) (b l))
  · intro i j k l
    exact holderFourthComposeComponent_bound hα D H T Q J K L V hR hN
      hDn hHn hTn hQn hJn hKn hLn hVn
      (b.norm_eq_one i).le (b.norm_eq_one j).le (b.norm_eq_one k).le (b.norm_eq_one l).le
  · intro i j k l x
    rw [value_holderFourthComposeComponent, hD, hH, hT, hQ, hJ, hK, hL, hV]
    exact (fourth_fderiv_comp hu.contDiffAt hG.contDiffAt (b i) (b j) (b k) (b l)).symm


end OAI.Analysis.PDE.Elliptic
end
end


section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_HolderPullback
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative Hölder pullback by a fixed Lipschitz coordinate map. -/

noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {X Y F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

theorem exists_holder_lipschitz_pullback (hα : 0 ≤ α)
    (f : HolderMap Y F α) (g : X → Y) (hg : Continuous g)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, dist (g x) (g y) ≤ L*dist x y) :
    ∃ P : HolderMap X F α,
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x)) ∧
      ‖P‖ ≤ max 1 (L^α)*‖f‖ := by
  let b : X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x)) ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).continuous.comp hg)
    ‖f‖ (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x))
  have hh (x y : X) : ‖b x-b y‖ ≤ (L^α*‖f‖)*dist x y^α := by
    calc
      _ ≤ ‖f‖*dist (g x) (g y)^α := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y)
      _ ≤ ‖f‖*(L*dist x y)^α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hLip x y) hα) (norm_nonneg f)
      _ = _ := by rw [Real.mul_rpow hL dist_nonneg]; ring
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hh, fun _ => rfl, ?_⟩
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b (by positivity) hh).trans
  have hbn : ‖b‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg f) _
  exact (max_le_max hbn le_rfl).trans_eq
    (by rw [max_mul_of_nonneg _ _ (norm_nonneg f), one_mul])

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_LowerJetHolder
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual local derivative bounds as Hölder fields. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
theorem exists_holder_field_of_bounds {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : E → F) (hf : ContinuousOn f S)
    (hn : ∀ x ∈ S, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ S, ∀ y ∈ S, ‖f x-f y‖ ≤ M*‖x-y‖^α) :
    ∃ P : HolderMap S F α, (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = f x) ∧ ‖P‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) hf.domRestrict M (fun x => hn x x.property)
  have hb (x y : S) : ‖b x-b y‖ ≤ M*dist x y^α := by
    change ‖f x-f y‖ ≤ M*dist x y^α
    simpa only [Subtype.dist_eq, dist_eq_norm] using hh x x.property y y.property
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hb, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b hM hb).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM _) le_rfl)

attribute [local instance] OAI.Analysis.Normed.Function.Holder.lowerHolderFirstGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.lowerHolderFirstSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.lowerHolderSecondGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.lowerHolderSecondSpace
theorem exists_lower_jet_holder {S : Set E} {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hb : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α M) :
    ∃ (D : HolderMap S (E →L[ℝ] ℝ) α) (H : HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ u) x) ∧
      ‖D‖ ≤ M ∧ ‖H‖ ≤ M := by
  obtain ⟨D, hD, hDn⟩ := exists_holder_field_of_bounds hα hM (fderiv ℝ u)
    (hu.continuous_fderiv (by norm_num)).continuousOn hb.first hb.first_sub
  have h₁ : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  obtain ⟨H, hH, hHn⟩ := exists_holder_field_of_bounds hα hM (fderiv ℝ (fderiv ℝ u))
    (h₁.continuous_fderiv one_ne_zero).continuousOn hb.second hb.second_sub
  exact ⟨D, H, hD, hH, hDn, hHn⟩

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_ComposeTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The complete third tensor, with a quantitative Hölder norm, under a
fixed nonlinear boundary chart. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorThirdSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFieldGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFieldSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFieldSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFieldSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFieldThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.composeTensorFieldThirdSpace
omit [DecidableEq I] in
theorem continuous_third_composition {u : E → ℝ} {G : E → E}
    (hu : ContDiff ℝ 3 u) (hG : ContDiff ℝ 3 G) :
    Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y))))) := by
  have h₁ : ContDiff ℝ 2 (fderiv ℝ (fun y => u (G y))) := (hu.comp hG).fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fun y => u (G y)))) := h₁.fderiv_right (by norm_num)
  exact h₂.continuous_fderiv one_ne_zero

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InverseThirdHolder
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Returning a third-order boundary estimate to physical coordinates,
with constants independent of the solution. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseThirdFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseThirdFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseThirdSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseThirdSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseThirdThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseThirdThirdSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseThirdFieldGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseThirdFieldSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseThirdFieldSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseThirdFieldSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseThirdFieldThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseThirdFieldThirdSpace
omit [DecidableEq I] in
theorem exists_pulledback_jet_holders {S K : Set E} {α L N M : ℝ}
    (hα : 0 ≤ α) (hL : 0 ≤ L) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (p : S → K) (hp : Continuous p) (hpl : ∀ x y, dist (p x) (p y) ≤ L*dist x y)
    (v : E → ℝ) (hv : ContDiff ℝ 3 v) (hvb : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N)
    (hvn : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ M)
    (hvh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤ M*‖x-y‖^α) :
    ∃ (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] ℝ) α)
      (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α)
      (T : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α),
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ v (p x)) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ v) (p x)) ∧
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) (p x)) ∧
      ‖D‖ ≤ max 1 (L^α)*N ∧ ‖H‖ ≤ max 1 (L^α)*N ∧ ‖T‖ ≤ max 1 (L^α)*M := by
  obtain ⟨D, H, hD, hH, hDn, hHn⟩ := OAI.Analysis.Normed.Function.Holder.exists_lower_jet_holder hα hN v (hv.of_le (by norm_num)) hvb
  have hvc : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) :=
    continuous_third_composition hv (contDiff_id : ContDiff ℝ 3 (id : E → E))
  obtain ⟨T, hT, hTn⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_field_of_bounds hα hM _ hvc.continuousOn hvn hvh
  obtain ⟨D', hD', hD'n⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα D p hp hL hpl
  obtain ⟨H', hH', hH'n⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα H p hp hL hpl
  obtain ⟨T', hT', hT'n⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα T p hp hL hpl
  have hB : 0 ≤ max 1 (L^α) := le_trans (by norm_num) (le_max_left _ _)
  exact ⟨D', H', T', fun x => (hD' x).trans (hD _), fun x => (hH' x).trans (hH _),
    fun x => (hT' x).trans (hT _),
    hD'n.trans (mul_le_mul_of_nonneg_left hDn hB),
    hH'n.trans (mul_le_mul_of_nonneg_left hHn hB),
    hT'n.trans (mul_le_mul_of_nonneg_left hTn hB)⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Fourth_Pullback
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPull1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPull1Space
local instance fourthPull2Group_rde315a_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPull2Space
local instance fourthPull3Group_rde315a_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPull3Space_rde315a_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPull4Group_rde315a_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance fourthPull4Space_rde315a_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap1Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap1Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap2Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap2Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap3Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap3Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap4Group
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap4Space
attribute [local instance] OAI.Analysis.PDE.Elliptic.fourthPullMap4Norm
omit [DecidableEq I] in
theorem exists_fourth_holder_of_chart_jets_oai
    {S K : Set E} {α A L : ℝ} (hα : 0 ≤ α) (hA : 1 ≤ A) (hL : 0 ≤ L)
    {P : E → E} (hP : ContDiff ℝ 4 P) (hPK : MapsTo P S K)
    (hpl : ∀ x y : S, dist (P x) (P y) ≤ L*dist x y)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (J₂ : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E) α)
    (J₃ : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (J₄ : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] E) α)
    (hJ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ P x)
    (hJ₂ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J₂ x = fderiv ℝ (fderiv ℝ P) x)
    (hJ₃ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J₃ x = fderiv ℝ (fderiv ℝ (fderiv ℝ P)) x)
    (hJ₄ : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J₄ x = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ P))) x)
    (hJn : ‖J‖ ≤ A) (hJ₂n : ‖J₂‖ ≤ A) (hJ₃n : ‖J₃‖ ≤ A) (hJ₄n : ‖J₄‖ ≤ A)
    (v : E → ℝ) (hv : ContDiff ℝ 4 v) {N M : ℝ} (hN : 0 ≤ N) (hM : 0 ≤ M)
    (hvb : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N)
    (hvn : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ N)
    (hvh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤ N*‖x-y‖^α)
    (hvfour : HasFourthHolderBound K α v M) :
    HasFourthHolderBound S α (fun y => v (P y))
      ((Fintype.card I : ℝ)^4*(15*((2*A)^4*(max 1 (L^α)*(N+M))))) := by
  let B := max 1 (L^α)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  let p : S → K := fun x => ⟨P x,hPK x.property⟩
  have hp : Continuous p := (hP.continuous.comp continuous_subtype_val).subtype_mk _
  obtain ⟨D',H',T',hD',hH',hT',hD'n,hH'n,hT'n⟩ :=
    exists_pulledback_jet_holders hα hL hN hN p hp hpl v (hv.of_le (by norm_num)) hvb hvn hvh
  obtain ⟨Q,hQ,hQn⟩ := hvfour
  obtain ⟨Q',hQ',hQ'n⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα Q p hp hL hpl
  have hNlarge : B*N ≤ B*(N+M) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM) hB
  have hMlarge : B*M ≤ B*(N+M) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN) hB
  have hqval (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value Q' x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) (P x) := (hQ' x).trans (hQ (p x))
  have hqnorm : ‖Q'‖ ≤ B*(N+M) :=
    hQ'n.trans ((mul_le_mul_of_nonneg_left hQn hB).trans hMlarge)
  exact exists_composed_fourth_holder (EuclideanSpace.basisFun I ℝ) hα hv hP
    D' H' T' Q' J J₂ J₃ J₄ hD' hH' hT' hqval hJ hJ₂ hJ₃ hJ₄
    (mul_nonneg hB (add_nonneg hN hM)) hA
    (hD'n.trans hNlarge) (hH'n.trans hNlarge) (hT'n.trans hNlarge) hqnorm hJn hJ₂n hJ₃n hJ₄n

end OAI.Analysis.PDE.Elliptic
end
end

theorem solution.{u_1} : type_of% @OAI.Analysis.PDE.Elliptic.exists_fourth_holder_of_chart_jets_oai.{u_1} := @OAI.Analysis.PDE.Elliptic.exists_fourth_holder_of_chart_jets_oai.{u_1}
