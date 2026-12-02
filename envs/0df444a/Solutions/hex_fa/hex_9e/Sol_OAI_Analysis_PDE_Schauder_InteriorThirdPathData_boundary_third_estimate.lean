-- Prove2me | solution 1 for OAI.Analysis.PDE.Schauder.InteriorThirdPathData.boundary_third_estimate
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T14:03:47.736496+00:00
-- url     : https://prove2.me/submissions/fd6dc72e-1597-4130-bfb1-1c42145c5c37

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
import Mathlib.Analysis.Calculus.Deriv.Abs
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
import Definitions.hex_aa.hex_e1.Def_OAIQ538LSB011
import Theorems.hex_0e.hex_a2.Thm_OAI_Analysis_PDE_Elliptic_exists_inverse_chart_third_holder
import Theorems.hex_e0.hex_b1.Thm_OAI_Analysis_PDE_Elliptic_exists_uniform_subtracted_flat_holder
import Theorems.hex_ef.hex_14.Thm_OAI_Analysis_PDE_Elliptic_nonlinear_boundary_third_estimate

section
-- module Solutions.OAIQ538LS.Moore_Boundary
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Nonnegativity at singular positive semidefinite matrices, obtained by
positive regularization and continuity of the actual determinant polynomial. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology

theorem continuous_skewComplexify_entry {n : ℕ} (i j : Fin n × Fin 2) :
    Continuous (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).continuous.comp
    ((continuous_apply j.1).comp (continuous_apply i.1))

theorem continuous_mooreDet (n : ℕ) : Continuous (mooreDet n) := by
  unfold mooreDet pfaffian
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact continuous_skewComplexify_entry (σ (i, 0)) (σ (i, 1))

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Continuity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem continuous_realHessian {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) : Continuous (realHessian f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  unfold realHessian
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (h2.continuous.clm_apply continuous_const).clm_apply continuous_const

theorem continuous_quaternionHessian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (quaternionHessian e f) := by
  have hH := continuous_realHessian hf
  unfold quaternionHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  apply continuous_pi
  intro a
  apply continuous_pi
  intro b
  apply continuous_finsetSum
  intro α _
  apply continuous_finsetSum
  intro β _
  exact (((continuous_apply (b, β)).comp ((continuous_apply (a, α)).comp hH))).smul continuous_const

theorem continuous_mooreHessian {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (fun x ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian e f x)) :=
  (OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp (continuous_quaternionHessian e hf)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Derivative
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

section Directional
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_directionalDerivative {f : E → F} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m (directionalDerivative f v) :=
  (hf.fderiv_right hmn).clm_apply contDiff_const

theorem directionalDerivative_twice {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold directionalDerivative
  rw [fderiv_clm_apply (hD x) (differentiableAt_const w)]
  simp

theorem directionalDerivative_comm {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      directionalDerivative (directionalDerivative f v) w x := by
  rw [directionalDerivative_twice hf, directionalDerivative_twice hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

theorem directionalDerivative_triple_comm {f : E → F} (hf : ContDiff ℝ 3 f) (v i j x : E) :
    directionalDerivative (directionalDerivative (directionalDerivative f j) i) v x =
      directionalDerivative (directionalDerivative (directionalDerivative f v) j) i x := by
  have hj : ContDiff ℝ 2 (directionalDerivative f j) := contDiff_directionalDerivative hf (by norm_num) j
  rw [directionalDerivative_comm hj]
  have heq : directionalDerivative (directionalDerivative f j) v =
      directionalDerivative (directionalDerivative f v) j := by
    funext y
    exact directionalDerivative_comm (hf.of_le (by norm_num)) v j y
  rw [heq]

end Directional

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderBanach
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace C2Holder

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedSpace
theorem norm_firstDerivative_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.firstDerivative f‖ ≤ ‖f‖ := (le_max_left _ _).trans (le_max_right _ _)

theorem secondDerivative_holder (f : C2Holder (F := F) hΩK α) (x y : K) :
    ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ ‖f‖ * (dist x y) ^ α := by
  have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f.val.2.2 x y
  exact hh.trans (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg dist_nonneg _))

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_PotentialDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differentiation of the Newtonian convolution on the compact smooth data. -/

noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

theorem fderiv_apply_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → E →L[ℝ] F) (x v w : E) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => g y v) x w = fderiv ℝ g x w v := by
  rw [fderiv_clm_apply hg (differentiableAt_const v)]
  simp

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Composition
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_sub _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_sub _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F G : Type*} [MetricSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {α : ℝ}

/-- A smooth finite-dimensional coefficient function takes bounded Hölder
fields to bounded Hölder fields. The norm control is uniform on each ball. -/
theorem exists_compose_contDiff_bound {f : F → G} (hf : ContDiff ℝ 1 f)
    (hα : 0 ≤ α) {R : ℝ} (_ : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : HolderMap X F α, ‖a‖ ≤ R →
      ∃ b : HolderMap X G α,
        (∀ x, HolderMap.value b x = f (HolderMap.value a x)) ∧ ‖b‖ ≤ C * (1 + ‖a‖) := by
  obtain ⟨L, hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : F) R) (isCompact_closedBall (0 : F) R)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : F) R).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  let C : ℝ := max M 0 + L
  have hC : 0 ≤ C := add_nonneg (le_max_right _ _) L.coe_nonneg
  refine ⟨C, hC, ?_⟩
  intro a ha
  have haR (x : X) : HolderMap.value a x ∈ closedBall (0 : F) R := by
    rw [mem_closedBall, dist_zero_right]
    exact (HolderMap.norm_value_le a x).trans ha
  let v : X →ᵇ G := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x ↦ f (HolderMap.value a x)) (hf.continuous.comp (HolderMap.value a).continuous) (max M 0)
    (fun x ↦ (hM _ (haR x)).trans (le_max_left _ _))
  have hv (x y : X) : ‖v x - v y‖ ≤ ((L : ℝ) * ‖a‖) * (dist x y) ^ α := by
    calc
      ‖v x - v y‖ = dist (f (HolderMap.value a x)) (f (HolderMap.value a y)) := (dist_eq_norm _ _).symm
      _ ≤ L * dist (HolderMap.value a x) (HolderMap.value a y) := hL.dist_le_mul _ (haR x) _ (haR y)
      _ ≤ L * (‖a‖ * (dist x y) ^ α) := by
        rw [dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (HolderMap.norm_sub_le a x y) L.coe_nonneg
      _ = _ := by ring
  let b : HolderMap X G α := HolderMap.ofBounded hα v hv
  refine ⟨b, fun _ ↦ rfl, ?_⟩
  apply HolderMap.norm_le_of_bounds hα (mul_nonneg hC (by positivity))
  · intro x
    have hx : ‖HolderMap.value b x‖ ≤ max M 0 := (hM _ (haR x)).trans (le_max_left _ _)
    have hMC : max M 0 ≤ C := le_add_of_nonneg_right L.coe_nonneg
    exact hx.trans (hMC.trans (le_mul_of_one_le_right hC (by linarith [norm_nonneg a])))
  · intro x y
    have hLC : (L : ℝ) ≤ C := le_add_of_nonneg_left (le_max_right _ _)
    have hnorm : (L : ℝ) * ‖a‖ ≤ C * (1 + ‖a‖) :=
      (mul_le_mul_of_nonneg_right hLC (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC)
    exact (hv x y).trans (mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LatticeHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- Shift both points by the same lattice element before using a local
Hölder estimate. Independently reducing the two points to a cell would
not preserve their distance and would be insufficient at cell faces. -/
theorem lattice_holder_of_thickened_cell {E P V F J ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hr : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (g : J → E → F) (hg : ∀ p, LatticePeriodic e b (g p))
    {α C M : ℝ} (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hnorm : ∀ p x, r x ≤ 0 → ‖g p x‖ ≤ M)
    (hholder : ∀ p x, x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} →
      ∀ y, y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} →
        ‖g p x - g p y‖ ≤ C * (dist x y) ^ α) :
    ∀ p x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖g p x - g p y‖ ≤ (C + 2 * M) * (dist x y) ^ α := by
  intro p x hx y hy
  by_cases hxy : dist x y ≤ 1
  · let l : Submodule.span ℤ (Set.range b) := -ZSpan.floor b (e x).1
    let t : E := e.symm ((l : P), 0)
    have hrep : t + x = latticeRepresentative e b x := by
      change e.symm ((l : P), 0) + x = _
      rw [← lattice_translate_eq]
      simp only [l, latticeRepresentative, ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg]
    have hcell : t + x ∈ latticeSublevelCell e b K r := by
      rw [hrep]
      exact latticeRepresentative_mem_sublevelCell e b hr hbounded hx
    have hshift (z : E) : g p (t + z) = g p z := by
      simpa only [lattice_translate_eq, t] using hg p z l
    have hrshift (z : E) : r (t + z) = r z := by
      simpa only [lattice_translate_eq, t] using hr z l
    have hball : closedBall (t + x) 1 ⊆ cthickening 1 (latticeSublevelCell e b K r) :=
      (closedBall_subset_cthickening_singleton _ _).trans
        (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hcell))
    have hx' : t + x ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} :=
      ⟨hball (by simp), by change r (t + x) ≤ 0; rwa [hrshift]⟩
    have hy' : t + y ∈ cthickening 1 (latticeSublevelCell e b K r) ∩ {z | r z ≤ 0} := by
      refine ⟨hball ?_, by change r (t + y) ≤ 0; rwa [hrshift]⟩
      simpa only [mem_closedBall, dist_add_left, dist_comm y x] using hxy
    have hh := hholder p (t + x) hx' (t + y) hy'
    rw [hshift, hshift, dist_add_left] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
  · have hdist : 1 ≤ (dist x y) ^ α := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hα
    calc
      ‖g p x - g p y‖ ≤ ‖g p x‖ + ‖g p y‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hnorm p x hx, hnorm p y hy]
      _ ≤ C + 2 * M := by linarith
      _ ≤ (C + 2 * M) * (dist x y) ^ α := le_mul_of_one_le_right (by positivity) hdist

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Coefficients_Lattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet

variable {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [Fintype ι]

theorem periodic_global_bound_holder_of_compact_bounds
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} {r : E → ℝ}
    (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : ℕ → E → F) (hu : ∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (u j))
    {α : ℝ} (hα : 0 ≤ α)
    (hb : ∀ S : Set E, IsCompact S → ∃ C : ℝ, 0 < C ∧
      (∀ j x, x ∈ S → ‖u j x‖ ≤ C) ∧
      (∀ j x, x ∈ S → ∀ y, y ∈ S → ‖u j x-u j y‖ ≤ C*dist x y^α)) :
    ∃ C : ℝ, 0 < C ∧
      (∀ j x, r x ≤ 0 → ‖u j x‖ ≤ C) ∧
      (∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖u j x-u j y‖ ≤ C*dist x y^α) := by
  let S := OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r
  have hS : IsCompact S := OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr
  obtain ⟨C,hC,hCB,hCH⟩ := hb (cthickening 1 S) hS.cthickening
  have hsub : S ⊆ cthickening 1 S := by
    intro x hx
    exact ((closedBall_subset_cthickening_singleton x 1).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hx))) (by simp)
  have hB j x (hx : r x ≤ 0) : ‖u j x‖ ≤ C := by
    rw [← (hu j).representative x]
    exact hCB j _ (hsub (OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx))
  have hH := OAI.Analysis.PDE.Dirichlet.lattice_holder_of_thickened_cell e b hrp hbounded u hu hα hC.le hC.le hB
    (fun j x hx y hy ↦ hCH j x hx.1 y hy.1)
  refine ⟨C+2*C,by positivity,?_,hH⟩
  intro j x hx
  exact (hB j x hx).trans (by linarith)

end OAI.Analysis.Calculus.Coefficients
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_ThirdDerivatives
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual third Fréchet derivatives and the derivative of the quaternionic Hessian. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.Analysis.PDE.Dirichlet
open scoped Matrix Matrix.Norms.Elementwise

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

theorem fderiv_second_apply (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp

end General

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Moore_Smooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of the signed determinant, its differential, and its cofactor,
including at singular matrices. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_skewComplexify_entry {n : ℕ} (k : ℕ∞ω) (i j : Fin n × Fin 2) :
    ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ skewComplexify A i j) := by
  exact (skewQuaternionEntryCLM i.2 j.2).contDiff.comp
    (contDiff_apply_apply ℝ (Quaternion ℝ) i.1 j.1)

theorem contDiff_mooreDet (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (mooreDet n) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    pfaffian n (skewComplexify A))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold pfaffian
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact contDiff_skewComplexify_entry k (σ (i, 0)) (σ (i, 1))

theorem contDiff_mooreDifferential_left (n : ℕ) (k : ℕ∞ω)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    ContDiff ℝ k (fun A ↦ mooreDifferential n A D) := by
  change ContDiff ℝ k (Complex.reCLM ∘ fun A : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    pfaffianDifferential n (skewComplexify A) (skewComplexify D))
  apply (Complex.reCLM.contDiff : ContDiff ℝ k Complex.reCLM).comp
  unfold pfaffianDifferential
  apply contDiff_const.mul
  apply ContDiff.sum
  intro σ _
  apply contDiff_const.mul
  apply ContDiff.sum
  intro i _
  apply ContDiff.mul _ contDiff_const
  apply contDiff_prod
  intro j _
  exact contDiff_skewComplexify_entry k (σ (j, 0)) (σ (j, 1))

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderOperator
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorFirstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorFirstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.coefficientNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.coefficientNormedSpace
theorem norm_hessianCLM_apply_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.hessianCLM f‖ ≤ ‖f‖ := (le_max_right _ _).trans (le_max_right _ _)

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_HessianTrace
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The derivative of the gradient is the Riesz representative of the
genuine second Fréchet derivative. -/
theorem inner_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x (hf₂ x).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_RealOperator
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

theorem contDiff_detRealOperator (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (detRealOperator (n := n)) := by
  unfold detRealOperator OAI.Analysis.PDE.Elliptic.symmetricTraceDual
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro i _
  change ContDiff ℝ k (fun A : Matrix (Fin n) (Fin n) Q ↦
    (OAI.LinearAlgebra.Moore.mooreDifferential n A
      (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix
        (rankOne ℝ ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) i)
          ((EuclideanSpace.basisFun (Fin n × Fin 4) ℝ) j)))) / 2) • _)
  exact ((OAI.LinearAlgebra.Moore.contDiff_mooreDifferential_left n k _).div_const 2).smul contDiff_const

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_LogCoefficient
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform Hölder bounds for the true logarithmic Moore coefficient.
The only denominator bound is the actual positive determinant bound; it
is also derived here from a uniform positive Hessian lower bound. -/

noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction MatrixOrder ComplexOrder

namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X : Type*} [MetricSpace X] {α : ℝ}

theorem exists_positive_reciprocal (hα : 0 ≤ α) (f : HolderMap X ℝ α)
    {μ : ℝ} (hμ : 0 < μ) (hf : ∀ x, μ ≤ HolderMap.value f x) :
    ∃ g : HolderMap X ℝ α, (∀ x, HolderMap.value g x = (HolderMap.value f x)⁻¹) ∧
      ‖g‖ ≤ μ⁻¹ + (μ*μ)⁻¹ * ‖f‖ := by
  have hp (x : X) : 0 < HolderMap.value f x := hμ.trans_le (hf x)
  let g : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => (HolderMap.value f x)⁻¹)
    ((HolderMap.value f).continuous.inv₀ (fun x => (hp x).ne')) μ⁻¹ (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp x))]
      exact inv_anti₀ hμ (hf x))
  have hg : ∀ x y, ‖g x-g y‖ ≤ ((μ*μ)⁻¹ * ‖f‖) * (dist x y)^α := by
    intro x y
    have hxy : 0 < HolderMap.value f x * HolderMap.value f y := mul_pos (hp x) (hp y)
    have hprod : μ*μ ≤ HolderMap.value f x * HolderMap.value f y := mul_le_mul (hf x) (hf y) hμ.le (hp x).le
    have hi : (HolderMap.value f x)⁻¹-(HolderMap.value f y)⁻¹ =
        (HolderMap.value f y-HolderMap.value f x)/(HolderMap.value f x*HolderMap.value f y) := by
      field_simp [(hp x).ne', (hp y).ne']
    change ‖(HolderMap.value f x)⁻¹-(HolderMap.value f y)⁻¹‖ ≤ _
    rw [hi, norm_div, Real.norm_of_nonneg hxy.le, norm_sub_rev]
    calc
      _ ≤ (‖f‖*(dist x y)^α)/(μ*μ) :=
        div_le_div₀ (by positivity) (HolderMap.norm_sub_le f x y) (mul_pos hμ hμ) hprod
      _ = _ := by ring
  refine ⟨HolderMap.ofBounded hα g hg, fun x => rfl, ?_⟩
  have hgn : ‖g‖ ≤ μ⁻¹ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (inv_nonneg.mpr hμ.le) _
  apply (HolderMap.norm_ofBounded_le hα g (by positivity) hg).trans
  exact max_le ((hgn.trans (le_add_of_nonneg_right (by positivity))))
    (le_add_of_nonneg_left (by positivity))

end OAI.Analysis.Normed.Function.Holder.HolderMap
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

attribute [local instance] OAI.Analysis.PDE.Dirichlet.logCoefficientEndGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.logCoefficientEndSpace
local instance logCoefficientEndEndGroup_r8ea614_1 (n : ℕ) :
    NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ]
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.logCoefficientEndEndSpace
theorem logRealOperator_eq_smul_detRealOperator {n : ℕ}
    (A : Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) :
    OAI.Analysis.PDE.Dirichlet.logRealOperator A = (OAI.LinearAlgebra.Moore.mooreDet n A)⁻¹ • OAI.Analysis.PDE.Dirichlet.detRealOperator A := by
  unfold OAI.Analysis.PDE.Dirichlet.logRealOperator OAI.Analysis.PDE.Dirichlet.detRealOperator OAI.Analysis.PDE.Elliptic.symmetricTraceDual
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul]
  congr 1
  change ((OAI.LinearAlgebra.Moore.mooreDet n A)⁻¹ * OAI.Analysis.PDE.Dirichlet.detOperatorFunctional A _) / 2 = _
  ring

/-- The constants are chosen before the field and its base metric space
points. No derivatives of the Hessian field enter this estimate. -/
theorem exists_logRealOperator_holder_bound {X : Type*} [MetricSpace X]
    (n : ℕ) {α R μ : ℝ} (hα : 0 ≤ α) (hR : 0 ≤ R) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ A : HolderMap X (Matrix (Fin n) (Fin n) OAI.Analysis.PDE.Dirichlet.Q) α, ‖A‖ ≤ R →
      (∀ x, μ ≤ OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x)) →
      ∃ B : HolderMap X (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x)) ∧ ‖B‖ ≤ C := by
  obtain ⟨Cd, hCd, hd⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := X) (OAI.LinearAlgebra.Moore.contDiff_mooreDet n 1) hα hR
  obtain ⟨Ca, hCa, ha⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := X) (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1) hα hR
  let L : ℝ →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ]
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) := ContinuousLinearMap.lsmul ℝ ℝ
  let C := (2*‖L‖) * (μ⁻¹+(μ*μ)⁻¹*(Cd*(1+R))) * (Ca*(1+R))
  refine ⟨C, by dsimp only [C] <;> positivity, ?_⟩
  intro A hA hdet
  obtain ⟨d, hed, hdn⟩ := hd A hA
  obtain ⟨a, hea, han⟩ := ha A hA
  obtain ⟨dI, heI, hIn⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_positive_reciprocal hα d hμ
    (fun x => by rw [hed]; exact hdet x)
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα L dI a, ?_, ?_⟩
  · intro x
    rw [OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear, heI, hed, hea, OAI.Analysis.PDE.Dirichlet.logRealOperator_eq_smul_detRealOperator]
    rfl
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_bilinear_le hα L dI a).trans
    have hd' : ‖d‖ ≤ Cd*(1+R) := hdn.trans (mul_le_mul_of_nonneg_left (by linarith) hCd)
    have ha' : ‖a‖ ≤ Ca*(1+R) := han.trans (mul_le_mul_of_nonneg_left (by linarith) hCa)
    have hi' : ‖dI‖ ≤ μ⁻¹+(μ*μ)⁻¹*(Cd*(1+R)) := hIn.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd'
        (inv_nonneg.mpr (mul_nonneg hμ.le hμ.le))))
    dsimp only [C]
    gcongr

/-- Banach-space form used by the nonlinear boundary bootstrap.  The
constant is uniform over the entire bounded family of potentials. -/
theorem exists_logRealCoefficient_bound {n : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α R μ : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) (hμ : 0 < μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ R →
      (∀ x : K, μ ≤ OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots U) x)) →
      ∃ B : HolderMap K (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α,
        (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots U) x)) ∧
        ‖B‖ ≤ C := by
  let J := OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots
  obtain ⟨C, hC, hc⟩ := OAI.Analysis.PDE.Dirichlet.exists_logRealOperator_holder_bound (X := K) n hα
    (mul_nonneg (norm_nonneg J) hR) hμ
  refine ⟨C, hC, fun U hU hdet => hc (J U) ?_ hdet⟩
  exact (J.le_opNorm U).trans (mul_le_mul_of_nonneg_left hU (norm_nonneg J))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LevelSet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem real_linear_form_range_top (g : E →L[ℝ] ℝ) (hg : g ≠ 0) : g.range = ⊤ := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative g hg
  apply LinearMap.range_eq_top.mpr
  intro t
  refine ⟨(t / g w) • w, ?_⟩
  change g ((t / g w) • w) = t
  simp only [map_smul, smul_eq_mul]
  exact div_mul_cancel₀ _ hw.ne

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Flattening
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine boundary-flattening chart obtained from the inverse function
theorem.  Its differential at the base point is the identity. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem flatteningMap_base (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    flatteningMap r x g w x = 0 := by simp [flatteningMap]

theorem flatteningMap_level (r : E → ℝ) (x : E) (g : E →L[ℝ] ℝ) (w : E)
    (hw : g w = 1) (y : E) : g (flatteningMap r x g w y) = r y - r x := by
  simp only [flatteningMap, map_add, map_smul, hw, smul_eq_mul, mul_one]
  ring

theorem contDiff_flatteningMap {r : E → ℝ} {n : WithTop ℕ∞}
    (hr : ContDiff ℝ n r) (x : E) (g : E →L[ℝ] ℝ) (w : E) :
    ContDiff ℝ n (flatteningMap r x g w) := by
  exact (contDiff_id.sub contDiff_const).add
    (((hr.sub contDiff_const).sub (g.contDiff.comp (contDiff_id.sub contDiff_const))).smul contDiff_const)

theorem hasFDerivAt_flatteningMap {r : E → ℝ} {x : E} {g : E →L[ℝ] ℝ}
    (hr : HasFDerivAt r g x) (w : E) :
    HasFDerivAt (flatteningMap r x g w) (ContinuousLinearMap.id ℝ E) x := by
  have hid : HasFDerivAt (fun y : E => y - x) (ContinuousLinearMap.id ℝ E) x := by
    simpa using (hasFDerivAt_id x).sub_const x
  have hg : HasFDerivAt (fun y : E => g (y - x)) g x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using g.hasFDerivAt.comp x hid
  have hz : HasFDerivAt (fun y => r y - r x - g (y - x)) (0 : E →L[ℝ] ℝ) x := by
    simpa using! (hr.sub_const (r x)).sub hg
  have h := hid.add (hz.smul_const w)
  change HasFDerivAt (flatteningMap r x g w)
    (ContinuousLinearMap.id ℝ E + (0 : E →L[ℝ] ℝ).smulRight w) x at h
  simpa using h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ChainRule
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter
open scoped Topology

theorem second_fderiv_comp
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → F} {f : F → G} {x : E}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => f (g y))) x v w =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) +
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hfg : (fun y => fderiv ℝ (fun z => f (g z)) y) =ᶠ[𝓝 x]
      (fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y)) := by
    filter_upwards [hg.eventually (by norm_num),
      hg.continuousAt.tendsto.eventually (hf.eventually (by norm_num))] with y hgy hfy
    exact fderiv_fun_comp y (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  have h1 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.comp x
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hd := h1.clm_comp h2
  have he := hfg.fderiv_eq.trans hd.fderiv
  have hh := congrArg (fun L => L v w) he
  simpa [ContinuousLinearMap.comp_apply, add_comm] using hh

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Pullback
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact second-order chain rule in the real Hessian-operator form. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem inner_fderiv_gradient_at {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    inner ℝ (fderiv ℝ (gradient f) x v) w = fderiv ℝ (fderiv ℝ f) x v w := by
  have hd : fderiv ℝ (gradient f) x =
      (toDual ℝ E).symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) := by
    exact ((toDual ℝ E).symm.hasFDerivAt.comp x
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [hd]
  change ((toDual ℝ E) ((toDual ℝ E).symm (fderiv ℝ (fderiv ℝ f) x v))) w = _
  rw [LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] in
theorem second_fderiv_linear_comp (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => L (g y))) x v w = L (fderiv ℝ (fderiv ℝ g) x v w) := by
  have hL : fderiv ℝ (L : E → ℝ) = fun _ => L := funext (fun _ => L.fderiv)
  have hz : fderiv ℝ (fun _ : E => L) (g x) = 0 := by
    simp
  simpa only [hL, hz, zero_apply, zero_add] using!
    second_fderiv_comp L.contDiff.contDiffAt hg v w

theorem hessianOperator_comp {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (gradient (fun y => u (g y))) x =
      (fderiv ℝ g x).adjoint.comp ((fderiv ℝ (gradient u) (g x)).comp (fderiv ℝ g x)) +
      fderiv ℝ (gradient (fun y => fderiv ℝ u (g x) (g y))) x := by
  have hcomp : ContDiffAt ℝ 2 (fun y => u (g y)) x := hu.comp x hg
  have hlin : ContDiffAt ℝ 2 (fun y => fderiv ℝ u (g x) (g y)) x :=
    (fderiv ℝ u (g x)).contDiff.contDiffAt.comp x hg
  ext v
  apply ext_inner_right ℝ
  intro w
  simp only [add_apply, ContinuousLinearMap.comp_apply, inner_add_left]
  rw [inner_fderiv_gradient_at hcomp,
    ContinuousLinearMap.adjoint_inner_left, inner_fderiv_gradient_at hu,
    inner_fderiv_gradient_at hlin,
    second_fderiv_linear_comp _ hg]
  exact second_fderiv_comp hu hg v w

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_PullbackBounds
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem second_fderiv_norm_bound {g : E → E} (x v w : E) :
    ‖fderiv ℝ (fderiv ℝ g) x v w‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖ * ‖w‖ := by
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh

theorem hessian_linear_comp_norm (L : E →L[ℝ] ℝ) {g : E → E} {x : E}
    (hg : ContDiffAt ℝ 2 g x) :
    ‖fderiv ℝ (gradient (fun y => L (g y))) x‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ := by
  let H := fderiv ℝ (gradient (fun y => L (g y))) x
  have hk : ContDiffAt ℝ 2 (fun y => L (g y)) x := L.contDiff.contDiffAt.comp x hg
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change ‖H v‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 g x‖ * ‖v‖
  by_cases hz : H v = 0
  · rw [hz, norm_zero]; positivity
  have hp : 0 < ‖H v‖ := norm_pos_iff.mpr hz
  have he : ‖H v‖ ^ 2 = L (fderiv ℝ (fderiv ℝ g) x v (H v)) := by
    rw [← real_inner_self_eq_norm_sq]
    change inner ℝ (fderiv ℝ (gradient (fun y => L (g y))) x v) (H v) = _
    rw [inner_fderiv_gradient_at hk, second_fderiv_linear_comp L hg]
  have hb := (L.le_opNorm (fderiv ℝ (fderiv ℝ g) x v (H v))).trans
    (mul_le_mul_of_nonneg_left (second_fderiv_norm_bound x v (H v)) (norm_nonneg L))
  rw [Real.norm_eq_abs, ← he, abs_of_nonneg (sq_nonneg _)] at hb
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Normal
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_inward_unit_normal (g : E →L[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (v : E) (c : ℝ), ‖v‖ = 1 ∧ 0 < c ∧ ∀ y, g y = -c * inner ℝ v y := by
  let ξ := (toDual ℝ E).symm g
  have hξ : ξ ≠ 0 := by
    intro hz
    have h := congrArg (toDual ℝ E) hz
    apply hg
    simpa [ξ] using h
  have hp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let v := -(‖ξ‖⁻¹ : ℝ) • ξ
  refine ⟨v, ‖ξ‖, ?_, hp, ?_⟩
  · simp [v, norm_smul, hp.ne']
  · intro y
    have he : inner ℝ ξ y = g y := by
      change ((toDual ℝ E) ((toDual ℝ E).symm g)) y = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [v, real_inner_smul_left, he]
    field_simp

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Recovery
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Normal-normal recovery is stable under a bounded inverse chart and an
explicit lower-order change-of-coordinate error. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hessianCongruence_norm (Q H : E →L[ℝ] E) :
    ‖hessianCongruence Q H‖ ≤ ‖Q‖ ^ 2 * ‖H‖ := by
  apply (Q.adjoint.opNorm_comp_le (H.comp Q)).trans
  rw [ContinuousLinearMap.adjoint.norm_map]
  have hh := mul_le_mul_of_nonneg_left (H.opNorm_comp_le Q) (norm_nonneg Q)
  nlinarith

theorem hessianCongruence_sub (Q H K : E →L[ℝ] E) :
    hessianCongruence Q (H - K) = hessianCongruence Q H - hessianCongruence Q K := by
  ext x; simp [hessianCongruence]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InversePullback
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem clm_left_inverse_comm (D J : E →L[ℝ] E)
    (hJD : J.comp D = ContinuousLinearMap.id ℝ E) : D.comp J = ContinuousLinearMap.id ℝ E := by
  have hleft : Function.LeftInverse J D := fun v => congrArg (fun T : E →L[ℝ] E => T v) hJD
  have hsurj : Function.Surjective D := LinearMap.surjective_of_injective (f := D.toLinearMap) hleft.injective
  ext v
  obtain ⟨w, rfl⟩ := hsurj v
  change D (J (D w)) = D w
  rw [hleft w]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_HessianNorm
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem toDual_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x v : E) :
    toDual ℝ E (fderiv ℝ (gradient f) x v) = fderiv ℝ (fderiv ℝ f) x v := by
  ext w
  exact inner_fderiv_gradient hf x v w

theorem norm_fderiv_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (gradient f) x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  rw [← toDual_fderiv_gradient hf x v]
  exact ((toDual ℝ E).norm_map _).symm

theorem norm_fderiv_gradient_sub {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x y : E) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ =
      ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ := by
  apply ContinuousLinearMap.opNorm_ext
  intro v
  simp only [sub_apply]
  rw [← toDual_fderiv_gradient hf x v, ← toDual_fderiv_gradient hf y v, ← map_sub]
  exact ((toDual ℝ E).norm_map _).symm

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Correction
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The lower-order term in a tangent-field normal derivative is genuinely
Lipschitz under the already available C² bounds. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

section Norms
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem second_fderiv_norm_le_iterated {g : E → F} (x : E) :
    ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ‖iteratedFDeriv ℝ 2 g x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _)
  intro v w
  have hh := (iteratedFDeriv ℝ 2 g x).le_opNorm ![v, w]
  simpa [iteratedFDeriv_two_apply, Fin.prod_univ_two, mul_assoc] using hh

end Norms

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Curvature
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The curvature term in the Hessian chain rule is Lipschitz using only
two derivatives of the solution and three derivatives of the fixed chart. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem operator_norm_le_of_inner_unit (A : E →L[ℝ] E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v w, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |inner ℝ (A v) w| ≤ C) : ‖A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hv
  by_cases hz : A v = 0
  · simpa [hz] using hC
  have hp : 0 < ‖A v‖ := norm_pos_iff.mpr hz
  let w := ‖A v‖⁻¹ • A v
  have hw : ‖w‖ ≤ 1 := by simp [w, norm_smul, hp.ne']
  have hi : inner ℝ (A v) w = ‖A v‖ := by
    simp only [w, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  simpa only [hi, abs_of_nonneg (norm_nonneg _)] using h v w hv.le hw

theorem chartCurvature_inner {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z v w : E) :
    inner ℝ (chartCurvature u G z v) w =
      fderiv ℝ u (G z) (fderiv ℝ (fderiv ℝ G) z v w) := by
  have hL : ContDiff ℝ 2 (fun y => fderiv ℝ u (G z) (G y)) := (fderiv ℝ u (G z)).contDiff.comp hG
  rw [chartCurvature, inner_fderiv_gradient_at hL.contDiffAt,
    second_fderiv_linear_comp _ hG.contDiffAt]

theorem chartCurvature_difference {G : E → E} (hG : ContDiff ℝ 2 G)
    (u : E → ℝ) (z z' : E) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤
      ‖fderiv ℝ u (G z) - fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z‖ +
      ‖fderiv ℝ u (G z')‖ * ‖fderiv ℝ (fderiv ℝ G) z - fderiv ℝ (fderiv ℝ G) z'‖ := by
  apply operator_norm_le_of_inner_unit _ (by positivity)
  intro v w hv hw
  simp only [sub_apply, inner_sub_left, chartCurvature_inner hG]
  let L := fderiv ℝ u (G z)
  let L' := fderiv ℝ u (G z')
  let B := fderiv ℝ (fderiv ℝ G) z
  let B' := fderiv ℝ (fderiv ℝ G) z'
  have hid : L (B v w) - L' (B' v w) = (L - L') (B v w) + L' ((B - B') v w) := by
    simp only [sub_apply, map_sub]
    ring
  change |L (B v w) - L' (B' v w)| ≤ _
  rw [hid]
  have hb : ‖B v w‖ ≤ ‖B‖ := by
    exact (B.le_opNorm₂ v w).trans (by nlinarith [norm_nonneg B, mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  have hb' : ‖(B - B') v w‖ ≤ ‖B - B'‖ := by
    exact ((B - B').le_opNorm₂ v w).trans
      (by nlinarith [norm_nonneg (B - B'), mul_le_mul hv hw (norm_nonneg _) zero_le_one])
  apply (abs_add_le _ _).trans
  apply add_le_add
  · exact ((L - L').le_opNorm (B v w)).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  · exact (L'.le_opNorm ((B - B') v w)).trans (mul_le_mul_of_nonneg_left hb' (norm_nonneg _))

attribute [local instance] OAI.Analysis.PDE.Elliptic.instNormedAddCommGroupContinuousLinearMapRealId_solutions
attribute [local instance] OAI.Analysis.PDE.Elliptic.instNormedSpaceRealContinuousLinearMapId_solutions
attribute [local instance] OAI.Analysis.PDE.Elliptic.instNormedAddCommGroupContinuousLinearMapRealId_solutions_1
attribute [local instance] OAI.Analysis.PDE.Elliptic.instNormedSpaceRealContinuousLinearMapId_solutions_1
omit [FiniteDimensional ℝ E] in
theorem third_fderiv_norm_le_iterated {G : E → E} (z : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ G)) z‖ ≤ ‖iteratedFDeriv ℝ 3 G z‖ := by
  have h := second_fderiv_norm_le_iterated (g := fderiv ℝ G) z
  simpa only [norm_iteratedFDeriv_fderiv] using h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Error
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hessianCongruence_variation (J K A : E →L[ℝ] E) :
    ‖hessianCongruence J A - hessianCongruence K A‖ ≤
      ‖J - K‖ * ‖A‖ * ‖J‖ + ‖K‖ * ‖A‖ * ‖J - K‖ := by
  have hid : hessianCongruence J A - hessianCongruence K A =
      (J.adjoint - K.adjoint) * A * J + K.adjoint * A * (J - K) := by
    change J.adjoint * (A * J) - K.adjoint * (A * K) = _
    noncomm_ring
  rw [hid]
  have h1 := (norm_mul_le ((J.adjoint - K.adjoint) * A) J).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le (J.adjoint - K.adjoint) A) (norm_nonneg _))
  have h2 := (norm_mul_le (K.adjoint * A) (J - K)).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le K.adjoint A) (norm_nonneg _))
  have hn : ‖J.adjoint - K.adjoint‖ = ‖J - K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simpa only [hn, ContinuousLinearMap.adjoint.norm_map] using
    (norm_add_le _ _).trans (add_le_add h1 h2)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Constants
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_C3_derivative_bounds {f : E → F} (hf : ContDiff ℝ 3 f)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 3 f x‖ ≤ C := by
  have hc (j : ℕ) (hj : j ≤ 3) : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hf.contDiffAt.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hc 1 (by norm_num)).continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (hc 2 (by norm_num)).continuousOn
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn (hc 3 (by norm_num)).continuousOn
  let C := max 1 (max C1 (max C2 C3))
  have h1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C2 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : C3 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ f x‖ ≤ C1).trans h1
  · exact (by simpa using hC2 x hx : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2).trans h2
  · exact (by simpa using hC3 x hx : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3).trans h3

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_jacobians_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : DifferentiableAt ℝ G z)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ G z).comp (fderiv ℝ P (G z)) = ContinuousLinearMap.id ℝ E := by
  have hd := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ G) z = fderiv ℝ id z at hd
  rw [(hP.hasFDerivAt.comp z hG.hasFDerivAt).fderiv] at hd
  have hleft : (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E := by
    simpa using hd
  exact ⟨hleft, clm_left_inverse_comm (fderiv ℝ G z) (fderiv ℝ P (G z)) hleft⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FixedChart
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform ellipticity in boundary coordinates is derived from the actual
inverse Jacobians. Only the original physical operator bounds are inputs. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

theorem pullbackEllipticOperator_norm_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T A : E →L[ℝ] E) :
    ‖pullbackEllipticOperator T A‖ ≤ ‖T‖ ^ 2 * ‖A‖ := by
  simpa only [hessianCongruence, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.adjoint.norm_map] using hessianCongruence_norm T.adjoint A

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Coefficient
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem pullbackEllipticOperator_variation (J K A B : E →L[ℝ] E) :
    ‖pullbackEllipticOperator J A - pullbackEllipticOperator K B‖ ≤
      ‖J‖^2 * ‖A-B‖ + ‖J-K‖ * ‖B‖ * ‖J‖ + ‖K‖ * ‖B‖ * ‖J-K‖ := by
  have hid : pullbackEllipticOperator J A - pullbackEllipticOperator K B =
      hessianCongruence J.adjoint (A-B) +
        (hessianCongruence J.adjoint B - hessianCongruence K.adjoint B) := by
    rw [hessianCongruence_sub]
    simp only [hessianCongruence, pullbackEllipticOperator, ContinuousLinearMap.adjoint_adjoint]
    abel
  rw [hid]
  have h1 := hessianCongruence_norm J.adjoint (A-B)
  have h2 := hessianCongruence_variation J.adjoint K.adjoint B
  have hJK : ‖J.adjoint-K.adjoint‖ = ‖J-K‖ := by
    rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
  simp only [ContinuousLinearMap.adjoint.norm_map, hJK] at h1 h2
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Curvature
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.schauderCurvatureSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.schauderCurvatureSecondSpace
local instance schauderCurvatureHessianGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance schauderCurvatureHessianSpace_r8ea614_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
/-- The lower-order Hessian chart error is linear in the solution's
lower-jet bound; the chart constants are kept separate. -/
theorem chartCurvature_lipschitz_linear
    {u : E → ℝ} {G : E → E} {S : Set E} {L N : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L)
    {z z' : E} (hz : z ∈ S) (hz' : z' ∈ S) :
    ‖chartCurvature u G z - chartCurvature u G z'‖ ≤ (L^2 + L) * N * ‖z-z'‖ := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD2G : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) := hDG.fderiv_right (by norm_num)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hda (y) : DifferentiableAt ℝ (fun y => fderiv ℝ u (G y)) y :=
    (hDu.differentiable (by norm_num) (G y)).comp y (hG.differentiable (by norm_num) y)
  have hba (y) (hy : y ∈ S) : ‖fderiv ℝ (fun y => fderiv ℝ u (G y)) y‖ ≤ N*L := by
    rw [show fderiv ℝ (fun y => fderiv ℝ u (G y)) y =
        (fderiv ℝ (fderiv ℝ u) (G y)).comp (fderiv ℝ G y) from
        ((hDu.differentiable (by norm_num) (G y)).hasFDerivAt.comp y
          (hG.differentiable (by norm_num) y).hasFDerivAt).fderiv]
    have hh := (fderiv ℝ (fderiv ℝ u) (G y)).opNorm_comp_le (fderiv ℝ G y)
    rw [← norm_fderiv_gradient hu] at hh
    exact hh.trans (mul_le_mul (hu2 y hy) (hG1 y hy) (norm_nonneg _) hN)
  have ha := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y (_ : y ∈ S) => hda y) hba hS hz' hz
  have hb := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y (_ : y ∈ S) => hD2G.differentiable (by norm_num) y)
    (fun y hy => (third_fderiv_norm_le_iterated y).trans (hG3 y hy)) hS hz' hz
  apply (chartCurvature_difference (hG.of_le (by norm_num)) u z z').trans
  have h1 := mul_le_mul ha ((second_fderiv_norm_le_iterated z).trans (hG2 z hz))
    (norm_nonneg _) (show 0 ≤ N*L*‖z-z'‖ by positivity)
  have h2 := mul_le_mul (hu1 z' hz') hb (norm_nonneg _) hN
  nlinarith

theorem chartCurvature_norm_linear
    {u : E → ℝ} {G : E → E} {z : E} {L N : ℝ}
    (hG : ContDiffAt ℝ 2 G z) (hN : 0 ≤ N)
    (hu1 : ‖fderiv ℝ u (G z)‖ ≤ N) (hG2 : ‖iteratedFDeriv ℝ 2 G z‖ ≤ L) :
    ‖chartCurvature u G z‖ ≤ L*N := by
  exact (hessian_linear_comp_norm _ hG).trans
    ((mul_le_mul hu1 hG2 (norm_nonneg _) hN).trans_eq (mul_comm _ _))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationCurvature
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chart estimate on any bounded convex set. `D` records only the
fixed conversion from Lipschitz differences to exponent `α`. -/
theorem chart_hessian_holder_bounded
    {u : E → ℝ} {G : E → E} {S : Set E} {L N D α : ℝ}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) (hS : Convex ℝ S)
    (hL : 0 ≤ L) (hN : 0 ≤ N) (hD : 0 ≤ D) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (hu1 : ∀ z ∈ S, ‖fderiv ℝ u (G z)‖ ≤ N)
    (hu2 : ∀ z ∈ S, ‖fderiv ℝ (gradient u) (G z)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ z ∈ S, ‖fderiv ℝ G z‖ ≤ L)
    (hG2 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 2 G z‖ ≤ L)
    (hG3 : ∀ z ∈ S, ‖iteratedFDeriv ℝ 3 G z‖ ≤ L) :
    (∀ x ∈ S, ‖fderiv ℝ (gradient (fun y ↦ u (G y))) x‖ ≤ (L^2+L)*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient (fun z ↦ u (G z))) x-
        fderiv ℝ (gradient (fun z ↦ u (G z))) y‖ ≤
          (L^2*L^α+(3*L^2+L)*D)*N*‖x-y‖^α) := by
  let J := fun x ↦ (fderiv ℝ G x).adjoint
  let A := fderiv ℝ (gradient u)
  let B := fun x ↦ OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (J x) (A (G x))
  have hJn x (hx : x ∈ S) : ‖J x‖ ≤ L := by
    simpa only [J,ContinuousLinearMap.adjoint.norm_map] using hG1 x hx
  have hJh x (hx : x ∈ S) y (hy : y ∈ S) : ‖J x-J y‖ ≤ L*‖x-y‖ := by
    change ‖(fderiv ℝ G x).adjoint-(fderiv ℝ G y).adjoint‖ ≤ _
    rw [← map_sub,ContinuousLinearMap.adjoint.norm_map]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hG.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num) z)
      (fun z hz ↦ (OAI.Analysis.PDE.Elliptic.second_fderiv_norm_le_iterated z).trans (hG2 z hz)) hS hy hx
  have hGh x (hx : x ∈ S) y (hy : y ∈ S) : ‖G x-G y‖ ≤ L*‖x-y‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hG.differentiable (by norm_num) z) hG1 hS hy hx
  have hBn x (hx : x ∈ S) : ‖B x‖ ≤ L^2*N := by
    apply (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x),hJn x hx]) (hu2 x hx)
      (norm_nonneg _) (sq_nonneg L)
  have hBh x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖B x-B y‖ ≤ (L^2*L^α+2*L^2*D)*N*‖x-y‖^α := by
    have hJxy : ‖J x-J y‖ ≤ L*D*‖x-y‖^α :=
      (hJh x hx y hy).trans ((mul_le_mul_of_nonneg_left (hscale x hx y hy) hL).trans_eq (by ring))
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N*L^α*‖x-y‖^α := by
      calc
        _ ≤ N*‖G x-G y‖^α := huα x hx y hy
        _ ≤ N*(L*‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2*‖A (G x)-A (G y)‖ + ‖J x-J y‖*‖A (G y)‖*‖J x‖ +
          ‖J y‖*‖A (G y)‖*‖J x-J y‖ := OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2*(N*L^α*‖x-y‖^α) + (L*D*‖x-y‖^α)*N*L +
          L*N*(L*D*‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hu2 y hy
      _ = _ := by ring
  have he x : fderiv ℝ (gradient (fun y ↦ u (G y))) x = B x+OAI.Analysis.PDE.Elliptic.chartCurvature u G x := by
    simpa only [B,J,A,OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator,ContinuousLinearMap.adjoint_adjoint,
      OAI.Analysis.PDE.Elliptic.chartCurvature] using OAI.Analysis.PDE.Elliptic.hessianOperator_comp hu.contDiffAt (hG.of_le (by norm_num)).contDiffAt
  constructor
  · intro x hx
    rw [he]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_norm_linear (hG.of_le (by norm_num)).contDiffAt hN (hu1 x hx) (hG2 x hx)
    exact (norm_add_le _ _).trans ((add_le_add (hBn x hx) hc).trans_eq (by ring))
  · intro x hx y hy
    rw [he x,he y]
    have hid : (B x+OAI.Analysis.PDE.Elliptic.chartCurvature u G x)-(B y+OAI.Analysis.PDE.Elliptic.chartCurvature u G y) =
        (B x-B y)+(OAI.Analysis.PDE.Elliptic.chartCurvature u G x-OAI.Analysis.PDE.Elliptic.chartCurvature u G y) := by abel
    rw [hid]
    have hc := OAI.Analysis.PDE.Elliptic.chartCurvature_lipschitz_linear hu hG hS hL hN hu1 hu2 hG1 hG2 hG3 hx hy
    have hc' := hc.trans (mul_le_mul_of_nonneg_left (hscale x hx y hy)
      (show 0 ≤ (L^2+L)*N by positivity))
    exact (norm_add_le _ _).trans ((add_le_add (hBh x hx y hy) hc').trans_eq (by ring))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Data
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Continuous periodic data are uniformly bounded on a domain with compact
transverse closure. Continuity only on the closed physical domain suffices. -/
theorem exists_lattice_norm_bound {W : Type*} [SeminormedAddCommGroup W]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    {f : E → W} (hf : ContinuousOn f {x | r x ≤ 0}) (hfper : LatticePeriodic e lat f) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, r x ≤ 0 → ‖f x‖ ≤ M := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hf.mono hKD).norm
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  intro x hx
  have hrep : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hm : ‖f (latticeRepresentative e lat x)‖ ≤ M := hM (mem_image_of_mem _ hrep)
  rw [hfper.representative] at hm
  exact hm.trans (by linarith [le_max_left M 0])

theorem exists_lattice_positive_lower
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C) (hne : {x | r x ≤ 0}.Nonempty)
    {f : E → ℝ} (hf : ContinuousOn f {x | r x ≤ 0}) (hfper : LatticePeriodic e lat f)
    (hpos : ∀ x, r x ≤ 0 → 0 < f x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, r x ≤ 0 → m ≤ f x := by
  let K := latticeSublevelCell e lat C r
  have hK : IsCompact K := isCompact_latticeSublevelCell e lat hC hr
  have hKD : K ⊆ {x | r x ≤ 0} := inter_subset_right
  have hrep (x) (hx : r x ≤ 0) : latticeRepresentative e lat x ∈ K :=
    latticeRepresentative_mem_sublevelCell e lat hrper hbounded hx
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨_, hrep x hx⟩
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne (hf.mono hKD)
  refine ⟨f y, hpos y (hKD hy), ?_⟩
  intro x hx
  have hm : f y ≤ f (latticeRepresentative e lat x) := hmin (hrep x hx)
  rwa [hfper.representative] at hm

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SmoothJetBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A C¹ map has a finite Hölder bound of every exponent at most one on
each compact set, without assuming the compact set is convex. -/
theorem smooth_jet_compact_holder_bound
    (f : E → F) (hf : ContDiff ℝ 1 f) {K : Set E} (hK : IsCompact K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ K, ‖f x‖ ≤ C) ∧
      ∀ x ∈ K, ∀ y ∈ K, ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  have hsub : K ⊆ closedBall (0 : E) R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right,id_eq] using hR x hx
  obtain ⟨L,hL⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : E) R) (isCompact_closedBall (0 : E) R)
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  let U := max M 0
  have hU : 0 ≤ U := le_max_right _ _
  have hU' x (hx : x ∈ K) : ‖f x‖ ≤ U := (hM x hx).trans (le_max_left _ _)
  refine ⟨(L : ℝ)+2*U+1,by positivity,?_,?_⟩
  · intro x hx
    exact (hU' x hx).trans (by nlinarith [L.coe_nonneg])
  · intro x hx y hy
    by_cases hd : dist x y ≤ 1
    · have hp := Real.self_le_rpow_of_le_one dist_nonneg hd hα1
      have hxy : ‖f x-f y‖ ≤ (L : ℝ)*dist x y := by
        simpa only [dist_eq_norm] using hL.dist_le_mul x (hsub hx) y (hsub hy)
      exact hxy.trans ((mul_le_mul_of_nonneg_left hp L.coe_nonneg).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hp : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hd) hα
      have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hU' x hx,hU' y hy])
      calc
        _ ≤ 2*U := hb
        _ ≤ 2*U*(dist x y)^α := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [L.coe_nonneg]) (Real.rpow_nonneg dist_nonneg α)

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

theorem periodic_smooth_jet_holder_bound
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfp : LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ (∀ x, r x ≤ 0 → ‖f x‖ ≤ C) ∧
      ∀ x, r x ≤ 0 → ∀ y, r y ≤ 0 → ‖f x-f y‖ ≤ C*dist x y^α := by
  obtain ⟨C,hC,hCB,hCH⟩ := OAI.Analysis.Calculus.Coefficients.periodic_global_bound_holder_of_compact_bounds
    e b hK hr hrp hbounded (fun _ : ℕ ↦ f) (fun _ ↦ hfp) hα (by
      intro S hS
      obtain ⟨M,hM,hMB,hMH⟩ := smooth_jet_compact_holder_bound f hf hS hα hα1
      exact ⟨M,hM,fun _ ↦ hMB,fun _ ↦ hMH⟩)
  exact ⟨C,hC,hCB 0,hCH 0⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationJets
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.chartJetsFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.chartJetsFirstSpace
local instance chartJetsSecondGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance chartJetsSecondSpace_r8ea614_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_smooth_jet_holder_bounds
    (η : E → ℝ) (hη : ContDiff ℝ 3 η) {S : Set E} (hS : IsCompact S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ A : ℝ, 0 < A ∧ C2JetHolderBoundsOn η S α A := by
  obtain ⟨A₀,hA₀,ha₀,hh₀⟩ := smooth_jet_compact_holder_bound η (hη.of_le (by norm_num)) hS hα hα1
  have hD : ContDiff ℝ 2 (fderiv ℝ η) := hη.fderiv_right (by norm_num)
  obtain ⟨A₁,hA₁,ha₁,hh₁⟩ := smooth_jet_compact_holder_bound (fderiv ℝ η)
    (hD.of_le (by norm_num)) hS hα hα1
  obtain ⟨A₂,hA₂,ha₂,hh₂⟩ := smooth_jet_compact_holder_bound (fderiv ℝ (fderiv ℝ η))
    (hD.fderiv_right (by norm_num)) hS hα hα1
  refine ⟨A₀+A₁+A₂,by positivity,?_,?_,?_,?_,?_,?_⟩
  · exact fun x hx ↦ (ha₀ x hx).trans (by linarith)
  · exact fun x hx ↦ (ha₁ x hx).trans (by linarith)
  · exact fun x hx ↦ (ha₂ x hx).trans (by linarith)
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₀
    exact (hh₀ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₁
    exact (hh₁ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    simp_rw [dist_eq_norm] at hh₂
    exact (hh₂ x hx y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))

theorem le_bounded_rpow {d R α : ℝ} (hd : 0 ≤ d) (hR : 0 ≤ R) (hdR : d ≤ R)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) : d ≤ (1+R)*d^α := by
  have hp := Real.rpow_nonneg hd α
  by_cases hsmall : d ≤ 1
  · have hh := Real.self_le_rpow_of_le_one hd hsmall hα1
    nlinarith
  · have hh : 1 ≤ d^α := Real.one_le_rpow (by linarith) hα
    nlinarith

omit [FiniteDimensional ℝ E] in
/-- Uniform first-derivative control for a composition. -/
theorem chart_first_derivative_bound {u : E → ℝ} {G : E → E}
    (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G) {x : E} {L N : ℝ}
    (hN : 0 ≤ N) (hu1 : ‖fderiv ℝ u (G x)‖ ≤ N)
    (hG1 : ‖fderiv ℝ G x‖ ≤ L) :
    ‖fderiv ℝ (fun z ↦ u (G z)) x‖ ≤ L*N := by
  have heq : fderiv ℝ (fun z ↦ u (G z)) x =
      (fderiv ℝ u (G x)).comp (fderiv ℝ G x) :=
    fderiv_comp x (hu.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _)
  rw [heq]
  exact ((fderiv ℝ u (G x)).opNorm_comp_le (fderiv ℝ G x)).trans
    ((mul_le_mul hu1 hG1 (norm_nonneg _) hN).trans_eq (mul_comm _ _))

theorem chartJetConstant_pos {L D α : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) :
    0 < chartJetConstant L D α := by unfold chartJetConstant; positivity

/-- Analytic chart estimate before any closed-domain jet is supplied. -/
theorem chart_jet_holder_bounds_explicit
    {u : E → ℝ} {G : E → E} (hu : ContDiff ℝ 2 u) (hG : ContDiff ℝ 3 G)
    {S : Set E} (hconv : Convex ℝ S) {L D N α : ℝ}
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hn : 0 ≤ N) (hα : 0 ≤ α)
    (hscale : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ D*‖x-y‖^α)
    (huv : ∀ x ∈ S, ‖u (G x)‖ ≤ N)
    (hu1 : ∀ x ∈ S, ‖fderiv ℝ u (G x)‖ ≤ N)
    (hu2 : ∀ x ∈ S, ‖fderiv ℝ (gradient u) (G x)‖ ≤ N)
    (huα : ∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (gradient u) (G x)-fderiv ℝ (gradient u) (G y)‖ ≤ N*‖G x-G y‖^α)
    (hG1 : ∀ x ∈ S, ‖fderiv ℝ G x‖ ≤ L)
    (hG2 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 2 G x‖ ≤ L)
    (hG3 : ∀ x ∈ S, ‖iteratedFDeriv ℝ 3 G x‖ ≤ L) :
    C2JetHolderBoundsOn (fun x ↦ u (G x)) S α (chartJetConstant L D α*N) := by
  let T := L^2+L
  let H := L^2*L^α+(3*L^2+L)*D
  have hT : 0 ≤ T := by dsimp [T] <;> positivity
  have hH : 0 ≤ H := by dsimp [H] <;> positivity
  let B := 1+L+T+H+L*D+T*D
  have hB : 0 < B := by dsimp [B] <;> positivity
  have hb₀ : 1 ≤ B := by dsimp [B] <;> nlinarith
  have hb₁ : L ≤ B := by dsimp [B] <;> nlinarith
  have hb₂ : T ≤ B := by dsimp [B] <;> nlinarith
  have hbH : H ≤ B := by dsimp [B] <;> nlinarith
  have hbD₁ : L*D ≤ B := by dsimp [B] <;> nlinarith
  have hbD₂ : T*D ≤ B := by dsimp [B] <;> nlinarith
  obtain ⟨hvn,hvh⟩ := chart_hessian_holder_bounded hu hG hconv hL hn hD hα hscale
    hu1 hu2 huα hG1 hG2 hG3
  let v := fun x ↦ u (G x)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hv1 x (hx : x ∈ S) : ‖fderiv ℝ v x‖ ≤ L*N :=
    chart_first_derivative_bound hu hG hn (hu1 x hx) (hG1 x hx)
  have hv2 x (hx : x ∈ S) : ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ T*N := by
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hv]
    exact hvn x hx
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (huv x hx).trans
    change N ≤ B*N
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb₀ hn
  · exact fun x hx ↦ (hv1 x hx).trans (mul_le_mul_of_nonneg_right hb₁ hn)
  · exact fun x hx ↦ (hv2 x hx).trans (mul_le_mul_of_nonneg_right hb₂ hn)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hv.differentiable (by norm_num) z) hv1 hconv hy hx
    apply h.trans
    calc
      _ ≤ (L*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (L*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₁ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z) hv2 hconv hy hx
    apply h.trans
    calc
      _ ≤ (T*N)*(D*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hscale x hx y hy) (by positivity)
      _ = (T*D)*N*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbD₂ hn)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    rw [← OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hv]
    exact (hvh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbH hn) (Real.rpow_nonneg (norm_nonneg _) _))

/-- A fixed C³ chart sends exact closed-domain jets to bounded local
Hölder jets. The constant is chosen before the solution or its norm. -/
theorem exists_chart_jet_holder_bound
    (G : E → E) (hG : ContDiff ℝ 3 G) {S Ω K : Set E}
    (hS : IsCompact S) (hconv : Convex ℝ S) (himage : MapsTo G S K)
    {hΩK : Ω ⊆ K} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      C2JetHolderBoundsOn (fun x ↦ u (G x)) S α (B*‖U‖) := by
  have hDG : ContDiff ℝ 2 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  obtain ⟨L₁,hL₁⟩ := hS.exists_bound_of_continuousOn hDG.continuous.continuousOn
  obtain ⟨L₂,hL₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (2 : ℕ∞ω) ≤ 3)).continuousOn
  obtain ⟨L₃,hL₃⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (by norm_num : (3 : ℕ∞ω) ≤ 3)).continuousOn
  let L := max L₁ 0+max L₂ 0+max L₃ 0+1
  have hL : 0 ≤ L := by dsimp [L] <;> positivity
  have hG1 x (hx : x ∈ S) : ‖fderiv ℝ G x‖ ≤ L := (hL₁ x hx).trans (by dsimp [L] <;> linarith [le_max_left L₁ 0,le_max_right L₂ 0,le_max_right L₃ 0])
  have hG2 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 2 G x‖ ≤ L := (hL₂ x hx).trans (by dsimp [L] <;> linarith [le_max_right L₁ 0,le_max_left L₂ 0,le_max_right L₃ 0])
  have hG3 x (hx : x ∈ S) : ‖iteratedFDeriv ℝ 3 G x‖ ≤ L := (hL₃ x hx).trans (by dsimp [L] <;> linarith [le_max_right L₁ 0,le_max_right L₂ 0,le_max_left L₃ 0])
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  let D := 1+2*max R 0
  have hD : 0 ≤ D := by dsimp [D] <;> positivity
  have hscale x (hx : x ∈ S) y (hy : y ∈ S) : ‖x-y‖ ≤ D*‖x-y‖^α := by
    apply le_bounded_rpow (norm_nonneg _) (by positivity) _ hα hα1
    exact (norm_sub_le x y).trans (by
      have hx' : ‖x‖ ≤ R := hR x hx
      have hy' : ‖y‖ ≤ R := hR y hy
      linarith [le_max_left R 0])
  refine ⟨chartJetConstant L D α,chartJetConstant_pos hL hD,?_⟩
  intro u hu U hU₀ hU₁ hU₂
  apply chart_jet_holder_bounds_explicit hu hG hconv hL hD (norm_nonneg U) hα hscale
  · intro x hx
    rw [← hU₀ ⟨G x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  · intro x hx
    rw [← hU₁ ⟨G x,himage hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  · intro x hx
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient hu,← hU₂ ⟨G x,himage hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM U) _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le U)
  · intro x hx y hy
    rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub hu,← hU₂ ⟨G x,himage hx⟩,← hU₂ ⟨G y,himage hy⟩]
    simpa only [Subtype.dist_eq,dist_eq_norm] using
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U ⟨G x,himage hx⟩ ⟨G y,himage hy⟩
  · exact hG1
  · exact hG2
  · exact hG3

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_LowerJetHolder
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

theorem exists_fixed_holder_on_compact [ProperSpace E] {S : Set E}
    (hS : IsCompact S) (f : E → F) (hf : ContDiff ℝ 1 f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ P : HolderMap S F α, ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = f x := by
  obtain ⟨C, hC, hn, hh⟩ := OAI.Analysis.PDE.Dirichlet.smooth_jet_compact_holder_bound f hf hS hα hα1
  obtain ⟨P, hP, _⟩ := exists_holder_field_of_bounds hα hC.le f hf.continuous.continuousOn hn
    (fun x hx y hy => by simpa only [dist_eq_norm] using hh x hx y hy)
  exact ⟨P, hP⟩

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CoordinateTransport
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

theorem second_fderiv_comp_between {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] F) (x v w : E) :
    fderiv ℝ (fderiv ℝ (u ∘ L)) x v w =
      fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ L)) :=
    (hu.comp L.contDiff).fderiv_right (by norm_num)
  have he : (fun y ↦ fderiv ℝ (u ∘ L) y w) = fun y ↦ fderiv ℝ u (L y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) L.differentiableAt, L.fderiv]
    rfl
  rw [← OAI.Analysis.PDE.Schauder.fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y ↦ fderiv ℝ u (L y) (L w)) = (fun y ↦ fderiv ℝ u y (L w)) ∘ L := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    L.differentiableAt, L.fderiv, ContinuousLinearMap.comp_apply,
    OAI.Analysis.PDE.Schauder.fderiv_apply_const _ (L x) (L w) (L v) (hD.differentiable one_ne_zero _)]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_DensityPath
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- Uniform lower/upper and first-derivative bounds for the complete path.
All constants precede the path parameter. -/
theorem densityPath_uniform_bounds_lattice
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : E → ℝ} (hr : Continuous r)
    (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    {F₀ F₁ : E → ℝ} (h₀ : ContDiff ℝ 2 F₀) (h₁ : ContDiff ℝ 2 F₁)
    (hp₀ : LatticePeriodic e lat F₀) (hp₁ : LatticePeriodic e lat F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∃ m U L : ℝ, 0 < m ∧ 0 < U ∧ 0 < L ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, r x ≤ 0 →
      m ≤ densityPath F₀ F₁ t x ∧ densityPath F₀ F₁ t x ≤ U ∧
      ‖fderiv ℝ (densityPath F₀ F₁ t) x‖ ≤ L := by
  obtain ⟨m₀, hm₀, hmin₀⟩ := exists_lattice_positive_lower e lat hK hr hrper hbounded hne
    h₀.continuous.continuousOn hp₀ hpos₀
  obtain ⟨m₁, hm₁, hmin₁⟩ := exists_lattice_positive_lower e lat hK hr hrper hbounded hne
    h₁.continuous.continuousOn hp₁ hpos₁
  obtain ⟨U₀, hU₀, hmax₀⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    h₀.continuous.continuousOn hp₀
  obtain ⟨U₁, hU₁, hmax₁⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    h₁.continuous.continuousOn hp₁
  obtain ⟨L₀, hL₀, hD₀⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    (h₀.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn hp₀.fderiv
  obtain ⟨L₁, hL₁, hD₁⟩ := exists_lattice_norm_bound e lat hK hr hrper hbounded
    (h₁.fderiv_right (m := 1) (by norm_num)).continuous.continuousOn hp₁.fderiv
  refine ⟨min m₀ m₁, U₀ + U₁, L₀ + L₁, lt_min hm₀ hm₁, by positivity, by positivity, ?_⟩
  intro t ht x hx
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hl₀ := (min_le_left m₀ m₁).trans (hmin₀ x hx)
  have hl₁ := (min_le_right m₀ m₁).trans (hmin₁ x hx)
  have hu₀ : F₀ x ≤ U₀ := (le_abs_self _).trans (hmax₀ x hx)
  have hu₁ : F₁ x ≤ U₁ := (le_abs_self _).trans (hmax₁ x hx)
  refine ⟨?_, ?_, ?_⟩
  · dsimp [densityPath]
    nlinarith [mul_le_mul_of_nonneg_left hl₀ ht', mul_le_mul_of_nonneg_left hl₁ ht.1]
  · dsimp [densityPath]
    nlinarith [mul_le_mul_of_nonneg_left hu₀ ht', mul_le_mul_of_nonneg_left hu₁ ht.1,
      mul_nonneg ht.1 hU₀.le, mul_nonneg ht' hU₁.le]
  · have hd := (((h₀.differentiable (by norm_num) x).hasFDerivAt.const_smul (1 - t)).add
        ((h₁.differentiable (by norm_num) x).hasFDerivAt.const_smul t)).fderiv
    change fderiv ℝ (densityPath F₀ F₁ t) x = _ at hd
    rw [hd]
    calc
      _ ≤ ‖(1 - t) • fderiv ℝ F₀ x‖ + ‖t • fderiv ℝ F₁ x‖ := norm_add_le _ _
      _ = (1 - t) * ‖fderiv ℝ F₀ x‖ + t * ‖fderiv ℝ F₁ x‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht', abs_of_nonneg ht.1]
      _ ≤ (1 - t) * L₀ + t * L₁ := add_le_add
        (mul_le_mul_of_nonneg_left (hD₀ x hx) ht') (mul_le_mul_of_nonneg_left (hD₁ x hx) ht.1)
      _ ≤ L₀ + L₁ := by nlinarith [mul_nonneg ht.1 hL₀.le, mul_nonneg ht' hL₁.le]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SublevelClosure
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem mem_interior_sublevel_of_neg {E : Type*} [TopologicalSpace E]
    {r : E → ℝ} (hr : Continuous r) {x : E} (hx : r x < 0) :
    x ∈ interior {y | r y ≤ 0} := by
  apply mem_interior.mpr
  exact ⟨{y | r y < 0}, fun y (hy : r y < 0) ↦ hy.le, isOpen_lt hr continuous_const, hx⟩

theorem sublevel_subset_closure_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) :
    {x | r x ≤ 0} ⊆ closure (interior {x | r x ≤ 0}) := by
  intro x hx
  by_cases hz : r x = 0
  · obtain ⟨v, hv⟩ := linear_form_exists_negative (fderiv ℝ r x) (hreg x hz)
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
    have hr' : DifferentiableAt ℝ r (x + (0 : ℝ) • v) := by
      simpa using hr.differentiable (by norm_num) x
    have hslope : Tendsto (fun t : ℝ ↦ r (x + t • v) / t) (𝓝[>] 0)
        (𝓝 (fderiv ℝ r x v)) := by
      simpa [hz, div_eq_inv_mul] using
        (hr'.hasFDerivAt.comp_hasDerivAt 0 hline).tendsto_slope_zero_right
    have hpoint : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
      simpa using hline.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ interior {x | r x ≤ 0} := by
      filter_upwards [hslope.eventually (eventually_lt_nhds hv), self_mem_nhdsWithin] with t ht htp
      apply mem_interior_sublevel_of_neg hr.continuous
      simpa using (div_lt_iff₀ (show 0 < t from htp)).mp ht
    exact mem_closure_of_tendsto hpoint hnear
  · exact subset_closure (mem_interior_sublevel_of_neg hr.continuous (lt_of_le_of_ne hx hz))

theorem equality_on_regular_sublevel_of_interior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r f g : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x ∈ interior {x | r x ≤ 0}, f x = g x) :
    ∀ x, r x ≤ 0 → f x = g x := by
  intro x hx
  exact closure_minimal heq (isClosed_eq hf hg) (sublevel_subset_closure_interior hr hreg hx)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Domain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

theorem neg_of_mem_interior_regular_sublevel {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : E → ℝ}
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) {x : E}
    (hx : x ∈ interior {y | r y ≤ 0}) : r x < 0 := by
  have hle : r x ≤ 0 := interior_subset (s := {y | r y ≤ 0}) hx
  by_contra hn
  have hz : r x = 0 := le_antisymm hle (le_of_not_gt hn)
  have hmax : IsLocalMax r x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    simpa only [hz] using hy
  exact hreg x hz hmax.fderiv_eq_zero

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_HigherJet
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Every smooth periodic field supplies a genuine closed-domain Hölder
field; no quantitative bound is required as input. -/
theorem exists_periodic_holder_field
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 1 f) (hfp : LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = f x := by
  obtain ⟨C, _, hn, hh⟩ := periodic_smooth_jet_holder_bound e b hK hr hrp hbounded f hf hfp hα hα1
  let f₀ : {x | r x ≤ 0} →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) (hf.continuous.comp continuous_subtype_val) C (fun x => hn x x.property)
  have hholder : ∀ x y, ‖f₀ x-f₀ y‖ ≤ C*dist x y^α :=
    fun x y => hh x x.property y y.property
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα f₀ hholder, fun _ => rfl⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SchauderIsometry
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x v : E) :
    fderiv ℝ (u ∘ e) x v = fderiv ℝ u (e x) (e v) := by
  have hd := ((hu (e x)).hasFDerivAt.comp x
    e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hd

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Coverage
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The normalized IFT charts cover genuine physical neighborhoods, and
their inverse coordinates are Lipschitz there. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem chart_local_left_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : ContDiff ℝ 3 G)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fun y => G (P y)) =ᶠ[𝓝 (G z)] id := by
  have hJ := chart_jacobians_inverse hP (hG.differentiable (by norm_num) z) hinv
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ G z) (fderiv ℝ P (G z))
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.1)
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.2)
  have ha : HasStrictFDerivAt G (A : E →L[ℝ] E) z :=
    hG.hasStrictFDerivAt (by norm_num)
  have heq := ha.localInverse_unique hinv
  filter_upwards [heq, ha.eventually_right_inverse] with y hy hy'
  rw [hy]
  exact hy'

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HalfPatch
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Closed half-chart geometry and extension of the actual interior equation.
No equation on the flat boundary is assumed. -/

noncomputable section
open Set Metric InnerProductSpace
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {m : ℕ}

theorem isCompact_closedCoordinateHalfPatch (k : Fin m) (x₀ : EuclideanSpace ℝ (Fin m))
    (ρ : ℝ) : IsCompact (closedCoordinateHalfPatch k x₀ ρ) :=
  (isCompact_closedBall x₀ ρ).inter_right (isClosed_le continuous_const (by fun_prop))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HalfPatchClosure
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The full closed half-ball, including its spherical edge, is the
closure of the positive open half-ball. -/

noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic

variable {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)

theorem isOpen_positiveCoordinateHalfPatch (k : Fin m) :
    IsOpen (positiveCoordinateHalfPatch k) :=
  isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))

theorem convex_positiveCoordinateHalfPatch (k : Fin m) :
    Convex ℝ (positiveCoordinateHalfPatch k) := by
  apply (convex_ball (0 : X) (1/2)).inter
  intro x hx y hy a b ha hb hab
  change 0 < a*x k+b*y k
  have hp : 0 < a ∨ 0 < b := by
    rcases eq_or_lt_of_le ha with h | h
    · right
      linarith
    · exact Or.inl h
  rcases hp with hp | hp
  · exact add_pos_of_pos_of_nonneg (mul_pos hp hx) (mul_nonneg hb hy.le)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hp hy)

theorem closure_positiveCoordinateHalfPatch (k : Fin m) :
    closure (positiveCoordinateHalfPatch k) = closedCoordinateHalfPatch k 0 (1/2) := by
  apply Subset.antisymm
  · apply closure_minimal
    · intro x hx
      exact ⟨ball_subset_closedBall hx.1, (show 0 < x k from hx.2).le⟩
    · exact (isCompact_closedCoordinateHalfPatch k 0 (1/2)).isClosed
  · intro x hx
    have hxnorm : ‖x‖ ≤ (1/2 : ℝ) := by simpa only [mem_closedBall, dist_zero_right] using hx.1
    have hxk : 0 ≤ x k := hx.2
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let t : ℝ := min (ε/2) (1/2)
    have ht : 0 < t := lt_min (by positivity) (by norm_num)
    have ht1 : t ≤ (1/2 : ℝ) := min_le_right _ _
    have hte : t ≤ ε/2 := min_le_left _ _
    have ht0 : 0 ≤ 1-t := by linarith
    let q : X := (1/4 : ℝ) • EuclideanSpace.single k (1 : ℝ)
    have hq : ‖q‖ = (1/4 : ℝ) := by simp [q, norm_smul]
    have hqk : q k = (1/4 : ℝ) := by simp [q]
    let y : X := (1-t) • x+t • q
    have hynorm : ‖y‖ < (1/2 : ℝ) := by
      calc
        ‖y‖ ≤ ‖(1-t) • x‖+‖t • q‖ := norm_add_le _ _
        _ = (1-t)*‖x‖+t*(1/4) := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_pos ht, hq]
        _ ≤ (1-t)*(1/2)+t*(1/4) := by gcongr
        _ < 1/2 := by linarith
    have hyk : 0 < y k := by
      change 0 < (1-t)*x k+t*q k
      rw [hqk]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht0 hxk) (mul_pos ht (by norm_num))
    have hdiff : y-x = t • (q-x) := by dsimp only [y]; module
    have hdist : dist x y < ε := by
      rw [dist_comm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      calc
        t*‖q-x‖ ≤ t*(‖q‖+‖x‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le
        _ ≤ t*((1/4)+(1/2)) := by rw [hq]; gcongr
        _ < ε := by linarith
    exact ⟨y, ⟨by simpa only [mem_ball, dist_zero_right] using hynorm, hyk⟩, hdist⟩

section Isometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem isOpen_positiveIsometryHalfPatch (e : X ≃ₗᵢ[ℝ] E) (k : Fin m) :
    IsOpen (positiveIsometryHalfPatch e k) :=
  (isOpen_positiveCoordinateHalfPatch k).preimage e.symm.continuous

theorem convex_positiveIsometryHalfPatch (e : X ≃ₗᵢ[ℝ] E) (k : Fin m) :
    Convex ℝ (positiveIsometryHalfPatch e k) := by
  intro x hx y hy a b ha hb hab
  change e.symm (a • x+b • y) ∈ positiveCoordinateHalfPatch k
  rw [map_add, map_smul, map_smul]
  exact convex_positiveCoordinateHalfPatch k hx hy ha hb hab

theorem closure_positiveIsometryHalfPatch (e : X ≃ₗᵢ[ℝ] E) (k : Fin m) :
    closure (positiveIsometryHalfPatch e k) = e.symm ⁻¹' closedCoordinateHalfPatch k 0 (1/2) := by
  have h := e.symm.toHomeomorph.preimage_closure (positiveCoordinateHalfPatch k)
  change e.symm ⁻¹' closure (positiveCoordinateHalfPatch k) =
    closure (e.symm ⁻¹' positiveCoordinateHalfPatch k) at h
  rw [positiveIsometryHalfPatch, ← h, closure_positiveCoordinateHalfPatch]

theorem isCompact_closure_positiveIsometryHalfPatch (e : X ≃ₗᵢ[ℝ] E) (k : Fin m) :
    IsCompact (closure (positiveIsometryHalfPatch e k)) := by
  rw [closure_positiveIsometryHalfPatch]
  have heq : e.symm ⁻¹' closedCoordinateHalfPatch k 0 (1/2) =
      e '' closedCoordinateHalfPatch k 0 (1/2) := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [mem_preimage, e.symm_apply_apply] using hy
  rw [heq]
  exact (isCompact_closedCoordinateHalfPatch k 0 (1/2)).image e.continuous

theorem diameter_positiveIsometryHalfPatch (e : X ≃ₗᵢ[ℝ] E) (k : Fin m) :
    ∀ x ∈ closure (positiveIsometryHalfPatch e k),
      ∀ y ∈ closure (positiveIsometryHalfPatch e k), ‖x-y‖ ≤ 1 := by
  intro x hx y hy
  rw [closure_positiveIsometryHalfPatch] at hx hy
  have hxnorm : ‖x‖ ≤ (1/2 : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hx.1
  have hynorm : ‖y‖ ≤ (1/2 : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hy.1
  exact (norm_sub_le x y).trans (by linarith)

theorem halfPatch_subset_isometry_closure (e : X ≃ₗᵢ[ℝ] E) (k : Fin m) :
    closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure (positiveIsometryHalfPatch e k) := by
  intro x hx
  rw [mem_preimage, closure_positiveIsometryHalfPatch, mem_preimage, e.symm_apply_apply]
  exact hx

theorem positive_halfBall_mem_isometry_patch (e : X ≃ₗᵢ[ℝ] E) (k : Fin m)
    {x : X} (hx : x ∈ ball 0 (1/8)) (hxk : 0 < x k) :
    e x ∈ positiveIsometryHalfPatch e k := by
  change e.symm (e x) ∈ positiveCoordinateHalfPatch k
  rw [e.symm_apply_apply]
  exact ⟨ball_subset_ball (by norm_num) hx, hxk⟩

end Isometry
end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Nonlinear_HolderComponents
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Finite directional Hölder estimates control the full derivative tensor. -/

noncomputable section
open Set Metric
open scoped Topology ComplexOrder
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet

theorem third_derivative_directional_hessian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v = fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x := by
  ext i j
  have he : OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u j) i =
      fun y => fderiv ℝ (fderiv ℝ u) y i j := by
    funext y
    exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (hu.of_le (by norm_num)) i j y
  have ht := OAI.Analysis.PDE.Dirichlet.directionalDerivative_triple_comm hu v i j x
  rw [he, OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) v)] at ht
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y i j) x v = _ at ht
  rwa [OAI.Analysis.Calculus.Quaternion.fderiv_second_apply hu.contDiffAt v i j] at ht

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Subtract
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Subtracting the fixed boundary datum at third order. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSubFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSubFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSubSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSubSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSubThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSubThirdSpace
theorem exists_fixed_third_holder [ProperSpace E] {K : Set E} (hK : IsCompact K)
    (u : E → ℝ) (hu : ContDiff ℝ 4 u) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x := by
  have h₁ : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := h₁.fderiv_right (by norm_num)
  have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) := h₂.fderiv_right (by norm_num)
  exact OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact hK _ h₃ hα hα1

theorem third_fderiv_sub {u v : E → ℝ} (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v) (x : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x := by
  have hu₁ : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hv₁ : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hu₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hu₁.fderiv_right (by norm_num)
  have hv₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ v)) := hv₁.fderiv_right (by norm_num)
  have h₁ : fderiv ℝ (fun y => u y-v y) = fun y => fderiv ℝ u y-fderiv ℝ v y := by
    funext y
    exact fderiv_sub (hu.differentiable (by norm_num) y) (hv.differentiable (by norm_num) y)
  have h₂ : fderiv ℝ (fun y => fderiv ℝ u y-fderiv ℝ v y) =
      fun y => fderiv ℝ (fderiv ℝ u) y-fderiv ℝ (fderiv ℝ v) y := by
    funext y
    exact fderiv_sub (hu₁.differentiable (by norm_num) y) (hv₁.differentiable (by norm_num) y)
  rw [h₁, h₂]
  exact fderiv_sub (hu₂.differentiable one_ne_zero x) (hv₂.differentiable one_ne_zero x)

theorem exists_restored_third_holder {K : Set E} {α : ℝ} {u v : E → ℝ}
    (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (T B : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u y-v y))) x)
    (hB : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x) :
    ∃ P : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
      ‖P‖ ≤ ‖T‖+‖B‖ := by
  refine ⟨T+B, ?_, norm_add_le T B⟩
  intro x
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value T x+OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = _
  rw [hT, hB, third_fderiv_sub hu hv]
  exact sub_add_cancel _ _

theorem third_background_bound {C q R S p : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hp : p ≤ C*(R+S)) :
    p+q ≤ (C+q+1)*(1+R+S) := by
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_InverseSubtractedHolder
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Restoring the fixed boundary datum after returning a local estimate
through the inverse chart. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseSubFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseSubFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseSubSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseSubSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseSubThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.inverseSubThirdSpace
theorem exists_inverse_subtracted_third_holder {S : Set E} (hS : IsCompact S)
    {P : E → E} (hP : ContDiff ℝ 4 P) (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ K : Set E, MapsTo P S K → ∀ v u : E → ℝ,
      ContDiff ℝ 3 v → ContDiff ℝ 3 u →
      (∀ x ∈ S, (fun y => v (P y)) =ᶠ[𝓝 x] (fun y => u y-B₀ y)) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M → OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn v K α N →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x‖ ≤ M) →
      (∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ v)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ v)) y‖ ≤
          M*‖x-y‖^α) →
      ∃ U : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖U‖ ≤ C*(1+N+M) := by
  obtain ⟨C₀, hC₀, hreturn⟩ := exists_inverse_chart_third_holder hS hP hα hα1
  obtain ⟨Q, hQ⟩ := exists_fixed_third_holder hS B₀ hB₀ hα hα1
  refine ⟨C₀+‖Q‖+1, by positivity, ?_⟩
  intro K hPK v u hv hu heq N M hN hM hvb hvn hvh
  obtain ⟨T, hT, hTn⟩ := hreturn K hPK v (fun y => u y-B₀ y) hv heq N M hN hM hvb hvn hvh
  obtain ⟨V, hV, hn⟩ := exists_restored_third_holder hu (hB₀.of_le (by norm_num)) T Q hT hQ
  exact ⟨V, hV, hn.trans (third_background_bound hC₀.le (norm_nonneg Q) hN hM hTn)⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_SmoothInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuinely smooth inverse chart on a fixed neighborhood.  Smoothness
at the base point alone is not used as a substitute for this assertion. -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

theorem exists_smooth_inverse_chart
    (P : E → E) (hP : ContDiff ℝ ∞ P) (x : E) (hPx : P x = 0)
    (hd : HasFDerivAt P (ContinuousLinearMap.id ℝ E) x) :
    ∃ (G : E → E) (R : ℝ) (V : Set E),
      ContDiff ℝ ∞ G ∧ 0 < R ∧ IsOpen V ∧ Bornology.IsBounded V ∧ x ∈ V ∧ G 0 = x ∧
      MapsTo G (ball 0 R) V ∧ MapsTo P V (ball 0 R) ∧
      (∀ y ∈ ball 0 R, P (G y) = y) ∧ (∀ z ∈ V, G (P z) = z) := by
  have hd' : HasFDerivAt P (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) x := hd
  let e := hP.contDiffAt.toOpenPartialHomeomorph P hd' (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hex : x ∈ e.source := hP.contDiffAt.mem_toOpenPartialHomeomorph_source hd' (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have he0 : (0 : E) ∈ e.target := by
    simpa only [hPx] using hP.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd' (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have ecoe : (e : E → E) = P := rfl
  have heinv : e.symm 0 = x := by
    rw [← hPx]
    exact e.left_inv hex
  have hDP : Continuous (fderiv ℝ P) :=
    (hP.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) : ContDiff ℝ 1 P).continuous_fderiv one_ne_zero
  have hdeq : fderiv ℝ P x = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := hd.fderiv
  have hgoodx : {z : E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P z} ∈ 𝓝 x := by
    change (fderiv ℝ P) ⁻¹' {T : E →L[ℝ] E | ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = T} ∈ 𝓝 x
    apply hDP.continuousAt.preimage_mem_nhds
    rw [hdeq]
    exact (ContinuousLinearEquiv.refl ℝ E).nhds
  have hcont : ContinuousAt e.symm (0 : E) := e.symm.continuousAt he0
  have hgood : ∀ᶠ y in 𝓝 (0 : E), y ∈ e.target ∧
      ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = fderiv ℝ P (e.symm y) := by
    have hh := hcont.preimage_mem_nhds (by simpa [heinv] using hgoodx)
    exact Filter.Eventually.and (e.open_target.mem_nhds he0) hh
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  have hF : ContDiffOn ℝ ∞ e.symm (ball 0 ε) := by
    intro y hy
    obtain ⟨hyt, L, hL⟩ := heps hy
    apply ContDiffAt.contDiffWithinAt
    apply e.contDiffAt_symm hyt
    · change HasFDerivAt P (L : E →L[ℝ] E) (e.symm y)
      rw [hL]
      exact (hP.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) _).hasFDerivAt
    · change ContDiffAt ℝ ∞ P (e.symm y)
      exact hP.contDiffAt
  obtain ⟨χ, hχ, _, hχone, hχzero⟩ := OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact
    (isCompact_closedBall (0 : E) (ε / 2)) (isOpen_ball : IsOpen (ball (0 : E) ε))
    (closedBall_subset_ball (by linarith)) (k := ⊤)
  let G : E → E := fun y => χ y • e.symm y
  have hG : ContDiff ℝ ∞ G := OAI.Analysis.PDE.Green.contDiff_cutoff_smul isOpen_ball hχ hχzero hF
  have hGeq (y) (hy : y ∈ closedBall (0 : E) (ε / 2)) : G y = e.symm y := by
    change χ y • e.symm y = e.symm y
    rw [(hχone y hy).eq_of_nhds, one_smul]
  let V : Set E := e.source ∩ P ⁻¹' ball 0 (ε / 2)
  have hV : IsOpen V := e.open_source.inter (isOpen_ball.preimage hP.continuous)
  have hVimage : V ⊆ G '' closedBall 0 (ε / 2) := by
    intro z hz
    refine ⟨P z, ball_subset_closedBall hz.2, ?_⟩
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1
  refine ⟨G, ε / 2, V, hG, by positivity, hV,
    ((isCompact_closedBall (0 : E) (ε / 2)).image hG.continuous).isBounded.subset hVimage,
    ⟨hex, by change P x ∈ ball 0 (ε / 2); rw [hPx]; exact mem_ball_self (by positivity)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGeq _ (mem_closedBall_self (by positivity)), heinv]
  · intro y hy
    have hyε : y ∈ ball (0 : E) ε := ball_subset_ball (by linarith) hy
    have hyt := (heps hyε).1
    rw [hGeq _ (ball_subset_closedBall hy)]
    refine ⟨e.map_target hyt, ?_⟩
    change P (e.symm y) ∈ ball 0 (ε / 2)
    rw [← ecoe, e.right_inv hyt]
    exact hy
  · exact fun z hz => hz.2
  · intro y hy
    rw [hGeq _ (ball_subset_closedBall hy)]
    exact e.right_inv (heps (ball_subset_ball (by linarith) hy)).1
  · intro z hz
    rw [hGeq _ (ball_subset_closedBall hz.2)]
    exact e.left_inv hz.1

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_SmoothNormalizedChart
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Smooth doubled boundary chart. Scaling takes place inside a genuine
smooth inverse neighborhood, so global C∞ regularity is retained. -/
theorem exists_smooth_doubled_boundary_chart {r : E → ℝ} (hr : ContDiff ℝ ∞ r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧
      ∀ z ∈ closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z)-r x = -c*inner ℝ v z := by
  let g := fderiv ℝ r x
  obtain ⟨v,c₀,hv,hc₀,hnormal⟩ := exists_inward_unit_normal g hg
  obtain ⟨w,hw⟩ := LinearMap.range_eq_top.mp (OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top g hg) 1
  let P₀ := flatteningMap r x g w
  have hP₀ : ContDiff ℝ ∞ P₀ := contDiff_flatteningMap hr x g w
  have hP₀x : P₀ x = 0 := flatteningMap_base r x g w
  have hdP₀ : HasFDerivAt P₀ (ContinuousLinearMap.id ℝ E) x :=
    hasFDerivAt_flatteningMap (hr.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt w
  obtain ⟨G₀,R,W,hG₀,hR,hW,hWb,hxW,hG₀0,hG₀W,hP₀W,hPG,hGP⟩ :=
    exists_smooth_inverse_chart P₀ hP₀ x hP₀x hdP₀
  have hGU : ∀ᶠ y in 𝓝 (0:E), G₀ y ∈ U :=
    hG₀.continuous.continuousAt.tendsto.eventually (hU.mem_nhds (by simpa only [hG₀0] using hxU))
  have hgood : ∀ᶠ y in 𝓝 (0:E), y ∈ ball 0 R ∧ G₀ y ∈ U :=
    Filter.Eventually.and (ball_mem_nhds (0:E) hR) hGU
  obtain ⟨ε,hε,hεgood⟩ := Metric.mem_nhds_iff.mp hgood
  let ρ := ε/8
  have hρ : 0 < ρ := by dsimp only [ρ] <;> positivity
  let G : E → E := fun z => G₀ (ρ • z)
  let P : E → E := fun y => ρ⁻¹ • P₀ y
  have hscaled z (hz : ‖z‖ ≤ 4) : ρ • z ∈ ball (0:E) ε := by
    simp only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    dsimp only [ρ]
    nlinarith
  have hin z (hz : ‖z‖ ≤ 4) : ρ • z ∈ ball (0:E) R := (hεgood (hscaled z hz)).1
  refine ⟨v,ρ*c₀,G,P,hv,mul_pos hρ hc₀,
    hG₀.comp (contDiff_const.smul contDiff_id),contDiff_const.smul hP₀,?_,?_⟩
  · simpa only [G,smul_zero] using hG₀0
  · intro z hz
    have hz2 : ‖z‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hz
    refine ⟨(hεgood (hscaled z (by linarith))).2,?_,?_⟩
    · filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:E) 4 by
        simpa only [mem_ball,dist_zero_right] using (show ‖z‖ < 4 by linarith))] with y hy
      have hyn : ‖y‖ ≤ 4 := (show ‖y‖ < 4 by simpa only [mem_ball,dist_zero_right] using hy).le
      change ρ⁻¹ • P₀ (G₀ (ρ • y)) = y
      rw [hPG _ (hin y hyn),smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
    · have he := flatteningMap_level r x g w hw (G₀ (ρ • z))
      change g (P₀ (G₀ (ρ • z))) = r (G z)-r x at he
      rw [hPG _ (hin z (by linarith)),map_smul,hnormal] at he
      change ρ * (-c₀ * inner ℝ v z) = _ at he
      rw [← he]
      ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_SmoothCoordinateChart
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic

theorem compact_C4_derivative_bounds {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 4 f) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧
      ‖iteratedFDeriv ℝ 3 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 4 f x‖ ≤ C := by
  obtain ⟨A,hA,hAjet⟩ := compact_C3_derivative_bounds (hf.of_le (by norm_num)) hK
  have hc : Continuous (iteratedFDeriv ℝ 4 f) := continuous_iff_continuousAt.mpr
    (fun x => hf.contDiffAt.continuousAt_iteratedFDeriv (by norm_num))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := hAjet x hx
  exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
    (hB x hx).trans (le_max_right _ _)⟩

/-- C∞ version of the bounded normalized coordinate chart. Its first
eight conclusions match the C³ chart; fixed fourth-derivative control
is added for both the chart and its inverse. -/
theorem exists_smooth_bounded_coordinate_chart {m : ℕ} (k : Fin m)
    {r : EuclideanSpace ℝ (Fin m) → ℝ} (hr : ContDiff ℝ ∞ r)
    (x : EuclideanSpace ℝ (Fin m)) (hg : fderiv ℝ r x ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (c C : ℝ) (G P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < c ∧ 1 ≤ C ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧ G 0 = x ∧
      ∀ z ∈ closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z)-r x = -c*z k ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 4 G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 P (G z)‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 P (G z)‖ ≤ C ∧ ‖iteratedFDeriv ℝ 4 P (G z)‖ ≤ C := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨v,c,G₀,P₀,hv,hc,hG₀,hP₀,hGzero,hchart⟩ :=
    exists_smooth_doubled_boundary_chart hr x hg hU hxU
  let e : E := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by
    change ‖(EuclideanSpace.single k (1:ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1
    simp
  let Q := Submodule.reflection (ℝ ∙ (e-v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  let G := fun y : E => G₀ (Q y)
  let P := fun y : E => Q.symm (P₀ y)
  have hG : ContDiff ℝ ∞ G := hG₀.comp Q.contDiff
  have hP : ContDiff ℝ ∞ P := Q.symm.contDiff.comp hP₀
  obtain ⟨C₁,hC₁,hB₁⟩ := compact_C4_derivative_bounds (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (isCompact_closedBall (0:E) 2)
  obtain ⟨C₂,hC₂,hB₂⟩ := compact_C4_derivative_bounds (hP.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    ((isCompact_closedBall (0:E) 2).image hG.continuous)
  refine ⟨c,max C₁ C₂,G,P,hc,hC₁.trans (le_max_left _ _),hG,hP,?_,?_⟩
  · simpa only [G,map_zero] using hGzero
  · intro z hz
    have hzQ : Q z ∈ closedBall 0 2 := by
      simpa only [mem_closedBall,dist_zero_right,Q.norm_map] using hz
    have hch := hchart (Q z) hzQ
    have hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id := by
      have hh := hch.2.1.comp_tendsto (Q.continuous.tendsto z)
      filter_upwards [hh] with y hy
      change Q.symm (P₀ (G₀ (Q y))) = y
      change P₀ (G₀ (Q y)) = Q y at hy
      rw [hy,Q.symm_apply_apply]
    have hnormal : inner ℝ v (Q z) = z k := by
      rw [← hQ,Q.inner_map_map]
      change inner ℝ (EuclideanSpace.single k (1:ℝ)) z = z k
      simp only [EuclideanSpace.inner_single_left,map_one,one_mul]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hB₁ z hz
    obtain ⟨hP₁,hP₂,hP₃,hP₄⟩ := hB₂ (G z) ⟨z,hz,rfl⟩
    exact ⟨hch.1,hinv,hch.2.2.trans (congrArg (fun t : ℝ => -c*t) hnormal),
      h₁.trans (le_max_left _ _),h₂.trans (le_max_left _ _),h₃.trans (le_max_left _ _),
      hP₁.trans (le_max_right _ _),h₄.trans (le_max_left _ _),hP₂.trans (le_max_right _ _),
      hP₃.trans (le_max_right _ _),hP₄.trans (le_max_right _ _)⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_PhysicalSmoothChart
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth normalized boundary charts in the original coordinate space,
with a separately chosen Euclidean indexing isometry. -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Elliptic

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "X" => EuclideanSpace ℝ (Fin m)

theorem exists_physical_smooth_coordinate_chart (e : X ≃ₗᵢ[ℝ] E) (k : Fin m)
    {r : E → ℝ} (hr : ContDiff ℝ ∞ r) (a : E) (hg : fderiv ℝ r a ≠ 0) :
    ∃ (c : ℝ) (G P : E → E), 0 < c ∧ ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ P ∧
      G 0 = a ∧ ∀ z ∈ closedBall 0 2,
        (fun y => P (G y)) =ᶠ[𝓝 z] id ∧ r (G z)-r a = -c*(e.symm z) k := by
  have hd : fderiv ℝ (r ∘ e) (e.symm a) =
      (fderiv ℝ r a).comp e.toContinuousLinearEquiv.toContinuousLinearMap := by
    have h := ((hr.differentiable (by simp) (e (e.symm a))).hasFDerivAt.comp
      (e.symm a) e.toContinuousLinearEquiv.hasFDerivAt).fderiv
    simpa only [e.apply_symm_apply] using h
  have hne : fderiv ℝ (r ∘ e) (e.symm a) ≠ 0 := by
    intro hz
    apply hg
    ext v
    have heq := congrArg (fun L : X →L[ℝ] ℝ => L (e.symm v)) hz
    rw [hd] at heq
    change (fderiv ℝ r a) (e (e.symm v)) = 0 at heq
    change (fderiv ℝ r a) v = 0
    simpa only [e.apply_symm_apply] using heq
  obtain ⟨c, _, G₀, P₀, hc, _, hG₀, hP₀, hGzero, hchart⟩ :=
    exists_smooth_bounded_coordinate_chart k (hr.comp e.contDiff) (e.symm a) hne
      isOpen_univ (mem_univ _)
  let G : E → E := fun z => e (G₀ (e.symm z))
  let P : E → E := fun z => e (P₀ (e.symm z))
  refine ⟨c, G, P, hc, e.contDiff.comp (hG₀.comp e.symm.contDiff),
    e.contDiff.comp (hP₀.comp e.symm.contDiff), ?_, ?_⟩
  · simp only [G, map_zero, hGzero, e.apply_symm_apply]
  · intro z hz
    have hb : e.symm z ∈ closedBall 0 2 := by
      simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hz
    have hch := hchart (e.symm z) hb
    constructor
    · have h := hch.2.1.comp_tendsto (e.symm.continuous.tendsto z)
      filter_upwards [h] with y hy
      change e (P₀ (e.symm (e (G₀ (e.symm y))))) = y
      change P₀ (G₀ (e.symm y)) = e.symm y at hy
      rw [e.symm_apply_apply, hy, e.apply_symm_apply]
    · simpa only [G, Function.comp_apply, e.apply_symm_apply] using hch.2.2.1

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_PeriodicChartCoverage
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Physical neighborhoods covered by a fixed coordinate chart.  The
right-inverse identity is derived from the chart's left-inverse germ. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A left-inverse chart germ gives a genuine open physical neighborhood,
with inverse coordinates in any prescribed ball. -/
theorem exists_inverse_chart_neighborhood {P G : E → E} {a : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    {δ : ℝ} (hδ : 0 < δ) :
    P a = 0 ∧ ∃ R : ℝ, 0 < R ∧ ∃ V : Set E,
      IsOpen V ∧ a ∈ V ∧ Metric.closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧ MapsTo P V (Metric.ball 0 δ) := by
  have hPa : P a = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
    simpa only [hG0] using
      chart_local_left_inverse (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ x in 𝓝 a, ‖P x‖ < δ := by
    have hc : ContinuousAt (fun x => ‖P x‖) a := hP.continuous.continuousAt.norm
    exact hc.tendsto.eventually
      (eventually_lt_nhds (by simpa only [hPa, norm_zero] using hδ))
  have hgood : ∀ᶠ x in 𝓝 a, G (P x) = x ∧ ‖P x‖ < δ := by
    filter_upwards [hleft, hsmall] with x hx hs
    exact ⟨hx, hs⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨hPa, ε / 2, by positivity, Metric.ball a ε,
    Metric.isOpen_ball, Metric.mem_ball_self hε,
    Metric.closedBall_subset_ball (by linarith), ?_, ?_⟩
  · intro x hx
    exact (heps hx).1
  · intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using (heps hx).2

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Coverage
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A fixed physical neighborhood for the third-order boundary estimate.
The inverse germ, coverage, and restoration of boundary data are all derived
from the original smooth chart. -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

omit [DecidableEq I] in
theorem exists_level_chart_coverage {P G : E → E} {a : E}
    {r ℓ : E → ℝ} {c : ℝ} (hc : 0 < c)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*ℓ z)
    (hra : r a = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R > 0, ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧
      MapsTo P (closedBall a R ∩ {x | r x ≤ 0}) (ball 0 δ ∩ {z | 0 ≤ ℓ z}) := by
  obtain ⟨_, R, hR, V, hV, haV, hRV, hleft, hPV⟩ :=
    exists_inverse_chart_neighborhood hP hG hG0 hinv (lt_min hδ zero_lt_one)
  refine ⟨R, hR, V, hV, haV, hRV, hleft, ?_⟩
  intro x hx
  have hxV := hRV hx.1
  have hsmall := hPV hxV
  have hb : P x ∈ closedBall 0 2 := by
    apply ball_subset_closedBall
    exact ball_subset_ball (by exact (min_le_right δ 1).trans (by norm_num)) hsmall
  have heq : r x = -c*ℓ (P x) := by
    simpa only [hleft x hxV, hra, sub_zero] using hlevel (P x) hb
  refine ⟨ball_subset_ball (min_le_left δ 1) hsmall, ?_⟩
  have hrx : r x ≤ 0 := hx.2
  change 0 ≤ ℓ (P x)
  rw [heq] at hrx
  nlinarith

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdCoverFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdCoverFirstSpace
local instance thirdCoverSecondGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdCoverSecondSpace
local instance thirdCoverThirdGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdCoverThirdSpace_r8ea614_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem exists_physical_third_return {P G : E → E} {a : E}
    {r ℓ : E → ℝ} {c : ℝ} (hc : 0 < c) (hr : Continuous r)
    (hP : ContDiff ℝ 4 P) (hG : ContDiff ℝ 4 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*ℓ z)
    (hra : r a = 0) (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ : 0 < δ) :
    ∃ R > 0, ∃ C > 0, ∀ u : E → ℝ, ContDiff ℝ 3 u →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun z => u (G z)-B₀ (G z))
        (ball 0 δ ∩ {z | 0 ≤ ℓ z}) α N →
      (∀ z ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z},
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) z‖ ≤ M) →
      (∀ z ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z}, ∀ w ∈ ball 0 δ ∩ {z | 0 ≤ ℓ z},
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) z-
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => u (G y)-B₀ (G y)))) w‖ ≤
            M*‖z-w‖^α) →
      (∀ x ∈ closedBall a R, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C*(1+N+M)) ∧
      (∀ x ∈ closedBall a R, r x ≤ 0 → ∀ y ∈ closedBall a R, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ C*(1+N+M)*‖x-y‖^α) := by
  obtain ⟨R, hR, V, hV, _, hRV, hleft, hmaps⟩ := exists_level_chart_coverage hc
    (hP.of_le (by norm_num)) (hG.of_le (by norm_num)) hG0 hinv hlevel hra hδ
  have hcompact : IsCompact (closedBall a R ∩ {x | r x ≤ 0}) :=
    (isCompact_closedBall a R).inter_right (isClosed_le hr continuous_const)
  obtain ⟨C, hC, hreturn⟩ := exists_inverse_subtracted_third_holder hcompact hP B₀ hB₀ hα hα1
  refine ⟨R, hR, C, hC, ?_⟩
  intro u hu N M hN hM hb hn hh
  have heq (x) (hx : x ∈ closedBall a R ∩ {x | r x ≤ 0}) :
      (fun y => u (G (P y))-B₀ (G (P y))) =ᶠ[𝓝 x] (fun y => u y-B₀ y) := by
    filter_upwards [hV.mem_nhds (hRV hx.1)] with y hy
    rw [hleft y hy]
  obtain ⟨T, hT, hTn⟩ := hreturn _ hmaps _ u
    ((hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num)))
    hu heq N M hN hM hb hn hh
  constructor
  · intro x hx hrx
    rw [← hT ⟨x, hx, hrx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hTn
  · intro x hx hrx y hy hry
    rw [← hT ⟨x, hx, hrx⟩, ← hT ⟨y, hy, hry⟩]
    have hbound := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T ⟨x, hx, hrx⟩ ⟨y, hy, hry⟩
    exact hbound.trans (mul_le_mul_of_nonneg_right hTn (by positivity))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_LowerJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.lowerJetsFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.lowerJetsFirstSpace
local instance lowerJetsSecondGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance lowerJetsSecondSpace_r8ea614_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem second_fderiv_sub_fun (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) : fderiv ℝ (fderiv ℝ (fun y => f y-g y)) x =
      fderiv ℝ (fderiv ℝ f) x-fderiv ℝ (fderiv ℝ g) x := by
  have hd : fderiv ℝ (fun y => f y-g y) = fun y => fderiv ℝ f y-fderiv ℝ g y := by
    funext y
    exact fderiv_sub (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  rw [hd]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_RemainderJets
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem norm_remainder_difference_le {F : Type*} [SeminormedAddCommGroup F] (a b c d : F) :
    ‖(a-b)-(c-d)‖ ≤ ‖a-c‖+‖b-d‖ := by
  rw [show (a-b)-(c-d) = (a-c)-(b-d) by abel]
  exact norm_sub_le _ _

attribute [local instance] OAI.Analysis.PDE.Elliptic.remainderJetsFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.remainderJetsFirstSpace
local instance remainderJetsSecondGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance remainderJetsSecondSpace_r8ea614_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [FiniteDimensional ℝ E] in
theorem c2JetHolderBoundsOn_sub {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {S : Set E} {α A B : ℝ} (hfb : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn f S α A)
    (hgb : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn g S α B) :
    OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun x => f x-g x) S α (A+B) := by
  have hd x : fderiv ℝ (fun y => f y-g y) x = fderiv ℝ f x-fderiv ℝ g x :=
    fderiv_sub (hf.differentiable (by norm_num) _) (hg.differentiable (by norm_num) _)
  have hd₂ x := second_fderiv_sub_fun f g hf hg x
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact (norm_sub_le _ _).trans (add_le_add (hfb.value x hx) (hgb.value x hx))
  · intro x hx
    rw [hd]
    exact (norm_sub_le _ _).trans (add_le_add (hfb.first x hx) (hgb.first x hx))
  · intro x hx
    rw [hd₂]
    exact (norm_sub_le _ _).trans (add_le_add (hfb.second x hx) (hgb.second x hx))
  · intro x hx y hy
    exact (norm_remainder_difference_le _ _ _ _).trans
      ((add_le_add (hfb.value_sub x hx y hy) (hgb.value_sub x hx y hy)).trans_eq (add_mul _ _ _).symm)
  · intro x hx y hy
    rw [hd,hd]
    exact (norm_remainder_difference_le _ _ _ _).trans
      ((add_le_add (hfb.first_sub x hx y hy) (hgb.first_sub x hx y hy)).trans_eq (add_mul _ _ _).symm)
  · intro x hx y hy
    rw [hd₂,hd₂]
    exact (norm_remainder_difference_le _ _ _ _).trans
      ((add_le_add (hfb.second_sub x hx y hy) (hgb.second_sub x hx y hy)).trans_eq (add_mul _ _ _).symm)

omit [FiniteDimensional ℝ E] in
theorem c2JetHolderBoundsOn_mono {f : E → ℝ} {S : Set E} {α A B : ℝ}
    (h : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn f S α A) (hAB : A ≤ B) : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn f S α B := by
  refine ⟨fun x hx => (h.value x hx).trans hAB,
    fun x hx => (h.first x hx).trans hAB, fun x hx => (h.second x hx).trans hAB,?_,?_,?_⟩
  · intro x hx y hy
    exact (h.value_sub x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    exact (h.first_sub x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    exact (h.second_sub x hx y hy).trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg (norm_nonneg _) _))

/-- All six lower-jet bounds of a fixed-chart boundary remainder, with
one uniform constant chosen before the solution and its stored jet. -/
theorem exists_chart_remainder_jet_bound
    (G : E → E) (hG : ContDiff ℝ 3 G) (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 3 B₀)
    {S Ω K : Set E} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K}
    {α R : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R) :
    ∃ V > 0, ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn ((fun x => u x-B₀ x) ∘ G) S α V := by
  obtain ⟨C,hC,hjet⟩ := OAI.Analysis.PDE.Dirichlet.exists_chart_jet_holder_bound G hG hS hconv hGK
    (hΩK := hΩK) hα hα1
  obtain ⟨B,hB,hbackground⟩ := OAI.Analysis.PDE.Dirichlet.exists_smooth_jet_holder_bounds (B₀ ∘ G) (hB₀.comp hG) hS hα hα1
  refine ⟨C*R+B,by positivity,?_⟩
  intro u hu U hUn hU0 hU1 hU2
  apply c2JetHolderBoundsOn_mono (c2JetHolderBoundsOn_sub
    (hu.comp (hG.of_le (by norm_num))) ((hB₀.comp hG).of_le (by norm_num))
    (hjet u hu U hU0 hU1 hU2) hbackground)
  exact add_le_add (mul_le_mul_of_nonneg_left hUn hC.le) le_rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_MooreEquation
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem directional_isometry_comp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : Differentiable ℝ u) (v : E) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ e) v = (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (e v)) ∘ e := by
  funext x
  exact OAI.Analysis.PDE.Dirichlet.fderiv_isometry_comp e u hu x v

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_ThirdIsometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

attribute [local instance] OAI.Analysis.PDE.Schauder.isoFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.isoFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.isoSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.isoSecondSpace
local instance isoThirdGroup_r8ea614_1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance isoThirdSpace_r8ea614_1 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem trilinear_norm_le_of_apply (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ v w z, ‖T v w z‖ ≤ C*‖v‖*‖w‖*‖z‖) : ‖T‖ ≤ C := by
  apply T.opNorm_le_bound hC
  intro v
  apply (T v).opNorm_le_bound (mul_nonneg hC (norm_nonneg _))
  intro w
  exact (T v w).opNorm_le_bound (by positivity) (h v w)

theorem trilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w z, T v w z = U (e v) (e w) (e z)) : ‖T‖ ≤ ‖U‖ := by
  apply trilinear_norm_le_of_apply T (norm_nonneg _)
  intro v w z
  rw [h]
  calc
    _ ≤ ‖U (e v) (e w)‖*‖e z‖ := (U (e v) (e w)).le_opNorm (e z)
    _ ≤ (‖U (e v)‖*‖e w‖)*‖e z‖ :=
      mul_le_mul_of_nonneg_right ((U (e v)).le_opNorm (e w)) (norm_nonneg _)
    _ ≤ ((‖U‖*‖e v‖)*‖e w‖)*‖e z‖ := by
      gcongr
      exact U.le_opNorm (e v)
    _ = _ := by simp only [e.norm_map]

theorem trilinear_norm_eq_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (T : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (U : F →L[ℝ] F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w z, T v w z = U (e v) (e w) (e z)) : ‖T‖ = ‖U‖ := by
  apply le_antisymm (trilinear_norm_le_isometric_pullback e T U h)
  apply trilinear_norm_le_isometric_pullback e.symm U T
  intro v w z
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (e.symm v) (e.symm w) (e.symm z)).symm

theorem third_fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 3 u) (x v w z : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x v w z =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x) (e v) (e w) (e z) := by
  rw [OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian _ (hu.comp e.contDiff),
    directional_isometry_comp e u (hu.differentiable (by norm_num)) v]
  have hh := OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between _
    (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) (e v))
    e.toContinuousLinearEquiv.toContinuousLinearMap x w z
  simpa only [OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu] using! hh

theorem norm_third_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 3 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x)‖ :=
  trilinear_norm_eq_isometric_pullback e _ _ (third_fderiv_isometry_comp e u hu x)

theorem norm_third_sub_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 3 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x-
      fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) y‖ =
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e x)-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (e y)‖ := by
  apply trilinear_norm_eq_isometric_pullback e
  intro v w z
  simp only [sub_apply,third_fderiv_isometry_comp e u hu]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_ThirdReturn
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdReturnFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdReturnFirstSpace
local instance thirdReturnSecondGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdReturnSecondSpace
local instance thirdReturnThirdGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance thirdReturnThirdSpace_r8ea614_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
/-- Returning the flat estimate through the indexing isometry loses no
constant, either in the third derivative or its Hölder seminorm. -/
theorem third_halfball_estimate_isometry_return
    (e : X ≃ₗᵢ[ℝ] E) (k : Fin m) (u : E → ℝ) (hu : ContDiff ℝ 3 u)
    {δ C α : ℝ}
    (hn : ∀ x ∈ ball 0 δ, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x‖ ≤ C)
    (hh : ∀ x ∈ ball 0 δ, 0 ≤ x k → ∀ y ∈ ball 0 δ, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ e))) y‖ ≤ C*‖x-y‖^α) :
    (∀ x ∈ ball 0 δ, 0 ≤ e.symm x k → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C) ∧
    ∀ x ∈ ball 0 δ, 0 ≤ e.symm x k → ∀ y ∈ ball 0 δ, 0 ≤ e.symm y k →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ C*‖x-y‖^α := by
  have hi (x : E) (hx : x ∈ ball 0 δ) : e.symm x ∈ ball 0 δ := by
    simpa only [mem_ball,dist_zero_right,e.symm.norm_map] using hx
  constructor
  · intro x hx hxk
    have h := hn (e.symm x) (hi x hx) hxk
    simpa only [OAI.Analysis.PDE.Schauder.norm_third_isometry_comp e u hu,e.apply_symm_apply] using h
  · intro x hx hxk y hy hyk
    have h := hh (e.symm x) (hi x hx) hxk (e.symm y) (hi y hy) hyk
    simpa only [OAI.Analysis.PDE.Schauder.norm_third_sub_isometry_comp e u hu,e.apply_symm_apply,← map_sub,e.symm.norm_map] using h

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Absorption
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Returning the nonlinear boundary estimate to physical coordinates.
The physical radius is fixed before the absorption parameter, and every
constant is fixed before the solution. -/

noncomputable section
open Set Filter Metric
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

attribute [local instance] OAI.Analysis.PDE.Elliptic.boundGenericFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundGenericFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundGenericSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundGenericSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundGenericThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundGenericThirdSpace
theorem ThirdDerivativeBound.mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : F → ℝ} {S : Set F} {α M N : ℝ} (h : ThirdDerivativeBound u S α M)
    (hMN : M ≤ N) : ThirdDerivativeBound u S α N :=
  ⟨fun x hx => (h.1 x hx).trans hMN, fun x hx y hy => (h.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right hMN (by positivity))⟩

theorem third_return_small_error {C A ε R V D T Y : ℝ}
    (hC : 0 < C) (hA : 0 < A) (hε : 0 < ε) (hY : Y ≤ A*(1+R+T)) :
    C*(1+V+(ε/(C*A)*Y+D)) ≤ ε*T+C*(1+V+ε/(C*A)*A*(1+R)+D) := by
  have hμ : 0 ≤ ε/(C*A) := by positivity
  calc
    _ ≤ C*(1+V+(ε/(C*A)*(A*(1+R+T))+D)) := by gcongr
    _ = (C*(ε/(C*A))*A)*T+C*(1+V+ε/(C*A)*A*(1+R)+D) := by ring
    _ = _ := by congr 2; field_simp

variable {m n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Elliptic.physicalThirdFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.physicalThirdFirstSpace
local instance physicalThirdSecondGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.physicalThirdSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.physicalThirdThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.physicalThirdThirdSpace
theorem small_halfball_subset_chart_closure (e : X ≃ₗᵢ[ℝ] E) (k : Fin m)
    {S : Set E} (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    {δ : ℝ} (hδ : δ ≤ 1/2) :
    ball (0 : E) δ ∩ {z | 0 ≤ e.symm z k} ⊆ closure S := by
  intro z hz
  have hb : e.symm z ∈ closedCoordinateHalfPatch k 0 (1/2) := by
    refine ⟨?_, hz.2⟩
    have hn : ‖z‖ < δ := by simpa only [mem_ball, dist_zero_right] using hz.1
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hn.le.trans hδ
  simpa only [mem_preimage, e.apply_symm_apply] using hinclude hb

theorem restrict_third_lower_jets {S K : Set E} (hSK : S ⊆ K)
    {u : E → ℝ} {α M : ℝ} (h : OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u K α M) :
    OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn u S α M :=
  ⟨fun x hx => h.value x (hSK hx), fun x hx => h.first x (hSK hx),
    fun x hx => h.second x (hSK hx),
    fun x hx y hy => h.value_sub x (hSK hx) y (hSK hy),
    fun x hx y hy => h.first_sub x (hSK hx) y (hSK hy),
    fun x hx y hy => h.second_sub x (hSK hx) y (hSK hy)⟩

attribute [local instance] OAI.Analysis.PDE.Elliptic.physicalThirdFlatFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.physicalThirdFlatFirstSpace
local instance physicalThirdFlatSecondGroup_r8ea614_1 : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Elliptic.physicalThirdFlatSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.physicalThirdFlatThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.physicalThirdFlatThirdSpace
theorem exists_flat_to_physical_third_return (e : X ≃ₗᵢ[ℝ] E) (k : Fin m)
    (r : E → ℝ) (hr : Continuous r) (a : E) (hra : r a = 0)
    {S : Set E} (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (G P : E → E) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hG0 : G 0 = a) (hinv0 : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    {c : ℝ} (hc : 0 < c)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e.symm z) k)
    (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α δ₀ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hδ₀ : 0 < δ₀) :
    ∃ ρ > 0, ∃ C > 0, ∀ u : E → ℝ, ContDiff ℝ 3 u →
      ∀ V M : ℝ, 0 ≤ V → 0 ≤ M →
      OAI.Analysis.PDE.Dirichlet.C2JetHolderBoundsOn (fun z => u (G z)-B₀ (G z)) (closure S) α V →
      ThirdDerivativeBound (((fun z => u z-B₀ z) ∘ G) ∘ e)
        (ball 0 δ₀ ∩ {z | 0 ≤ z k}) α M →
      ThirdDerivativeBound u (closedBall a ρ ∩ {x | r x ≤ 0}) α (C*(1+V+M)) := by
  let δ := min δ₀ (1/2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hsub := small_halfball_subset_chart_closure e k hinclude (min_le_right δ₀ (1/2))
  obtain ⟨ρ,hρ,C,hC,hreturn⟩ := exists_physical_third_return hc hr hP hG hG0
    hinv0 hlevel hra B₀ hB₀ hα hα1 hδ
  refine ⟨ρ,hρ,C,hC,?_⟩
  intro u hu V M hV hM hlo hflat
  let v : E → ℝ := fun z => u (G z)-B₀ (G z)
  have hv : ContDiff ℝ 3 v := (hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num))
  obtain ⟨hn,hh⟩ := third_halfball_estimate_isometry_return e k v hv
    (fun x hx hk => hflat.1 x ⟨hx,hk⟩)
    (fun x hx hk y hy hj => hflat.2 x ⟨hx,hk⟩ y ⟨hy,hj⟩)
  obtain ⟨hpn,hph⟩ := hreturn u hu V M hV hM (restrict_third_lower_jets hsub hlo)
    (fun z hz => hn z (ball_subset_ball (min_le_left δ₀ (1/2)) hz.1) hz.2)
    (fun z hz w hw => hh z (ball_subset_ball (min_le_left δ₀ (1/2)) hz.1) hz.2
      w (ball_subset_ball (min_le_left δ₀ (1/2)) hw.1) hw.2)
  exact ⟨fun x hx => hpn x hx.1 hx.2, fun x hx y hy => hph x hx.1 hx.2 y hy.1 hy.2⟩

theorem nonlinear_physical_boundary_third_estimate
    (hm : 3 ≤ m) (e : X ≃ₗᵢ[ℝ] E) (k : Fin m)
    (r : E → ℝ) (hr : Continuous r) (a : E) (hra : r a = 0)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    {S : Set E} (hS : IsOpen S) (hconv : Convex ℝ S)
    (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (hinterior : ∀ x ∈ ball (0 : X) (1/8), 0 < x k → e x ∈ S)
    (G P : E → E) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hG0 : G 0 = a) (hinv0 : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (hGK : MapsTo G (closure S) {x | r x ≤ 0}) (hGΩ : MapsTo G S {x | r x < 0})
    (hinv : ∀ x ∈ closure S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    {c : ℝ} (hc : 0 < c)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e.symm z) k)
    (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ ρ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ,
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) x) →
      (∀ x ∈ closedBall a ρ, r x ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) x‖ ≤ ε*‖T‖+D) ∧
      (∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ p.u)) y‖ ≤
          (ε*‖T‖+D)*‖x-y‖^α) := by
  obtain ⟨V, hV, hlower⟩ := exists_chart_remainder_jet_bound G (hG.of_le (by norm_num))
    B₀ (hB₀.of_le (by norm_num)) hcompact hconv.closure hGK hα.le hα1.le hR
  obtain ⟨A, hA, hforward⟩ := exists_uniform_subtracted_flat_holder e hΩK hS hconv
    hcompact hdiam G hG hGK hGΩ B₀ hB₀ hα.le hα1.le
  obtain ⟨δ₀, hδ₀, hflat⟩ := nonlinear_boundary_third_estimate hm e k hΩK
    (isOpen_lt hr continuous_const) hS hconv hcompact hdiam hinclude hinterior
    G P hG hP hGK hGΩ hinv B₀ hB₀ hα hα1 hR hN hZ hell hΛ
  obtain ⟨ρ,hρ,C,hC,hreturn⟩ := exists_flat_to_physical_third_return e k r hr a hra
    hinclude G P hG hP hG0 hinv0 hc hlevel B₀ hB₀ hα.le hα1.le hδ₀
  refine ⟨ρ, hρ, ?_⟩
  intro ε hε
  let μ := ε/(C*A)
  have hμ : 0 < μ := by positivity
  obtain ⟨D₀, hD₀, hestimate⟩ := hflat μ hμ
  let D := C*(1+V+μ*A*(1+R)+D₀)
  refine ⟨D, by dsimp only [D] <;> positivity, ?_⟩
  intro p T hT
  obtain ⟨Qf, hQn, hQf⟩ := hforward p.u p.smooth p.U
    p.first_U p.second_U T hT
  obtain ⟨hn, hh⟩ := hestimate p Qf hQf
  let M := μ*‖Qf‖+D₀
  have hM : 0 ≤ M := by dsimp only [M] <;> positivity
  have hlo := hlower p.u (p.smooth.of_le (by norm_num)) p.U p.norm_U
    p.value_U p.first_U p.second_U
  have hp := hreturn p.u (p.smooth.of_le (by norm_num)) V M hV.le hM hlo
    ⟨fun x hx => hn x hx.1 hx.2, fun x hx y hy => hh x hx.1 hx.2 y hy.1 hy.2⟩
  have hQbound : ‖Qf‖ ≤ A*(1+R+‖T‖) := hQn.trans (by gcongr; exact p.norm_U)
  have hbound : C*(1+V+M) ≤ ε*‖T‖+D := third_return_small_error hC hA hε hQbound
  have hfinal := hp.mono hbound
  exact ⟨fun x hx hrx => hfinal.1 x ⟨hx,hrx⟩,
    fun x hx hrx y hy hry => hfinal.2 x ⟨hx,hrx⟩ y ⟨hy,hry⟩⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_LogCoefficient
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

attribute [local instance] OAI.Analysis.PDE.Elliptic.actualLogEndGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.actualLogEndSpace
/-- The actual logarithmic linearization, uniformly bounded using only
the original C²,α norm and the positive density lower bound. -/
theorem exists_actual_log_coefficient_bound {n : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α R μ : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) (hμ : 0 < μ) :
    ∃ N ≥ 0, ∀ (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α),
      ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x ∈ K, μ ≤ OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) →
      ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap K (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α,
        ‖A‖ ≤ N ∧ ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) := by
  obtain ⟨N,hN,hfield⟩ := OAI.Analysis.PDE.Dirichlet.exists_logRealCoefficient_bound (hΩK := hΩK) hα hR hμ
  refine ⟨N,hN,?_⟩
  intro u U hUn hU₂ hdet
  have hH (x : K) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots U) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x := by
    change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j => OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x
      (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
    rw [hU₂]
    rfl
  obtain ⟨A,hA,hAn⟩ := hfield U hUn (fun x => by rw [hH]; exact hdet x x.property)
  exact ⟨A,hAn,fun x => (hA x).trans (congrArg OAI.Analysis.PDE.Dirichlet.logRealOperator (hH x))⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_DensityGradientHolder
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_densityPath (f g : E → ℝ) (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (t : ℝ) (x : E) :
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath f g t) x = (1-t) • fderiv ℝ f x+t • fderiv ℝ g x := by
  exact (((hf x).hasFDerivAt.const_smul (1-t)).add
    ((hg x).hasFDerivAt.const_smul t)).fderiv

theorem norm_affine_segment_le_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : F} {C D t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ D) : ‖(1-t) • x+t • y‖ ≤ C+D := by
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  calc
    _ ≤ ‖(1-t) • x‖+‖t • y‖ := norm_add_le _ _
    _ = (1-t)*‖x‖+t*‖y‖ := by
      simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht',abs_of_nonneg ht.1]
    _ ≤ (1-t)*C+t*D := add_le_add
      (mul_le_mul_of_nonneg_left hx ht') (mul_le_mul_of_nonneg_left hy ht.1)
    _ ≤ C+D := by nlinarith [mul_nonneg ht.1 hC,mul_nonneg ht' hD]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_PathBounds
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

theorem InteriorThirdPathData.closed_coefficient_bounds
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁)
    (x : E) (hx : r x ≤ 0) (v : E) :
    d.lower*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v) ≤ d.upper*‖v‖^2 := by
  let f := fun x : E => inner ℝ v
    (OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) v)
  have hcA : Continuous (fun x : E => OAI.Analysis.PDE.Dirichlet.detRealOperator
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)) :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1).continuous.comp
      (OAI.Analysis.PDE.Dirichlet.continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ((hB₀.add s.smooth).of_le (by norm_num)))
  have hcf : Continuous f := continuous_const.inner (hcA.clm_apply continuous_const)
  have hi : interior {x | r x ≤ 0} ⊆ {x | d.lower*‖v‖^2 ≤ f x ∧ f x ≤ d.upper*‖v‖^2} := by
    intro y hy
    exact d.coefficient_bounds s y (OAI.Analysis.PDE.Dirichlet.neg_of_mem_interior_regular_sublevel hreg hy) v
  exact closure_minimal hi ((isClosed_le continuous_const hcf).inter (isClosed_le hcf continuous_const))
    (OAI.Analysis.PDE.Dirichlet.sublevel_subset_closure_interior hr hreg hx)

theorem path_equation_on_closed_sublevel
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :
    ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) =
      OAI.Analysis.PDE.Dirichlet.densityPath F₀ F₁ s.t x := by
  exact OAI.Analysis.PDE.Dirichlet.equality_on_regular_sublevel_of_interior hr hreg
    (OAI.Analysis.PDE.Dirichlet.continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots ((hB₀.add s.smooth).of_le (by norm_num)))
    (OAI.Analysis.PDE.Dirichlet.contDiff_densityPath hF₀ hF₁ s.t).continuous
    (fun x hx => s.equation x (OAI.Analysis.PDE.Dirichlet.neg_of_mem_interior_regular_sublevel hreg hx))

theorem log_bounds_of_determinant_bounds
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    {a b c C : ℝ} (ha : 0 < a) (_ : 0 < b) (hc : 0 ≤ c) (_ : 0 ≤ C)
    (hdet : a ≤ OAI.LinearAlgebra.Moore.mooreDet n A ∧ OAI.LinearAlgebra.Moore.mooreDet n A ≤ b)
    (hcoeff : ∀ v : E, c*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A v) ∧
      inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A v) ≤ C*‖v‖^2) (v : E) :
    (c/b)*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator A v) ∧
    inner ℝ v (OAI.Analysis.PDE.Dirichlet.logRealOperator A v) ≤ (C/a)*‖v‖^2 := by
  have hd : 0 < OAI.LinearAlgebra.Moore.mooreDet n A := ha.trans_le hdet.1
  rw [OAI.Analysis.PDE.Dirichlet.logRealOperator_eq_smul_detRealOperator,smul_apply,real_inner_smul_right]
  constructor
  · calc
      (c/b)*‖v‖^2 = b⁻¹*(c*‖v‖^2) := by ring
      _ ≤ (OAI.LinearAlgebra.Moore.mooreDet n A)⁻¹*inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A v) :=
        mul_le_mul (inv_anti₀ hd hdet.2) (hcoeff v).1 (by positivity) (by positivity)
  · calc
      (OAI.LinearAlgebra.Moore.mooreDet n A)⁻¹*inner ℝ v (OAI.Analysis.PDE.Dirichlet.detRealOperator A v) ≤ a⁻¹*(C*‖v‖^2) :=
        mul_le_mul (inv_anti₀ ha hdet.1) (hcoeff v).2
          (le_trans (by positivity) (hcoeff v).1) (by positivity)
      _ = (C/a)*‖v‖^2 := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_DensityLogGradient
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianFunctionalNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

attribute [local instance] OAI.Analysis.PDE.Schauder.logDensityDualGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.logDensityDualSpace
/-- The positive density path has a uniformly bounded actual logarithmic
gradient in the same Hölder exponent, including its closed boundary. -/
theorem densityPath_uniform_log_gradient_holder
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (hgp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g)
    (hfpos : ∀ x, r x ≤ 0 → 0 < f x) (hgpos : ∀ x, r x ≤ 0 → 0 < g x)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ t ∈ Icc (0:ℝ) 1,
      ∃ W : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] ℝ) α, ‖W‖ ≤ C ∧
        ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x =
          (OAI.Analysis.PDE.Dirichlet.densityPath f g t x)⁻¹ • fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath f g t) x := by
  obtain ⟨p₀,hp₀⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded f
    (hf.of_le (by norm_num)) hfp hα hα1
  obtain ⟨p₁,hp₁⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded g
    (hg.of_le (by norm_num)) hgp hα hα1
  obtain ⟨q₀,hq₀⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded (fderiv ℝ f)
    (hf.fderiv_right (by norm_num)) hfp.fderiv hα hα1
  obtain ⟨q₁,hq₁⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded (fderiv ℝ g)
    (hg.fderiv_right (by norm_num)) hgp.fderiv hα hα1
  obtain ⟨μ,_,_,hμ,_,_,hbound⟩ := OAI.Analysis.PDE.Dirichlet.densityPath_uniform_bounds_lattice e b hK hr hrp
    hbounded hne hf hg hfp hgp hfpos hgpos
  let L : ℝ →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := ContinuousLinearMap.lsmul ℝ ℝ
  let C := 2*‖L‖*(μ⁻¹+(μ*μ)⁻¹*(‖p₀‖+‖p₁‖))*(‖q₀‖+‖q₁‖)+1
  refine ⟨C, by dsimp only [C] <;> positivity, ?_⟩
  intro t ht
  let p := (1-t) • p₀+t • p₁
  let q := (1-t) • q₀+t • q₁
  have hp (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value p x = OAI.Analysis.PDE.Dirichlet.densityPath f g t x := by
    change (1-t)*OAI.Analysis.Normed.Function.Holder.HolderMap.value p₀ x+t*OAI.Analysis.Normed.Function.Holder.HolderMap.value p₁ x = _
    rw [hp₀,hp₁]; rfl
  have hq (x) : OAI.Analysis.Normed.Function.Holder.HolderMap.value q x = fderiv ℝ (OAI.Analysis.PDE.Dirichlet.densityPath f g t) x := by
    change (1-t) • OAI.Analysis.Normed.Function.Holder.HolderMap.value q₀ x+t • OAI.Analysis.Normed.Function.Holder.HolderMap.value q₁ x = _
    rw [hq₀,hq₁,fderiv_densityPath f g (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
  have hpn : ‖p‖ ≤ ‖p₀‖+‖p₁‖ := norm_affine_segment_le_sum ht
    (norm_nonneg _) (norm_nonneg _) le_rfl le_rfl
  have hqn : ‖q‖ ≤ ‖q₀‖+‖q₁‖ := norm_affine_segment_le_sum ht
    (norm_nonneg _) (norm_nonneg _) le_rfl le_rfl
  obtain ⟨pi,hpi,hpin⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_positive_reciprocal hα p hμ (fun x => by
    rw [hp]; exact (hbound t ht x x.property).1)
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.bilinear hα L pi q, ?_, ?_⟩
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_bilinear_le hα L pi q).trans
    have hin : ‖pi‖ ≤ μ⁻¹+(μ*μ)⁻¹*(‖p₀‖+‖p₁‖) := hpin.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpn (by positivity)))
    dsimp only [C]
    apply le_trans _ (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    gcongr
  · intro x
    rw [OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear,hpi,hp,hq]
    rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_PathData
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryPathFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryPathFirstSpace
local instance boundaryPathSecondGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryPathSecondSpace_r8ea614_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryPathEndGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryPathEndSpace
theorem nonempty_boundaryThirdPathData
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK)
    (hr : ContDiff ℝ 1 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r) (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    Nonempty (BoundaryThirdPathData d) := by
  obtain ⟨a,b,_,ha,hb,_,hden⟩ := OAI.Analysis.PDE.Dirichlet.densityPath_uniform_bounds_lattice e lat hK hr.continuous
    hrper hbounded hne hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁
  obtain ⟨N,hN,hcoefficient⟩ := OAI.Analysis.PDE.Elliptic.exists_actual_log_coefficient_bound (hΩK := hΩK)
    d.exponent_pos.le d.normBound_pos.le ha
  have hd (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) (x : E) (hx : r x ≤ 0) :
      a ≤ OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) ∧
      OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) ≤ b := by
    rw [path_equation_on_closed_sublevel hr hreg hB₀ hF₀ hF₁ s x hx]
    exact ⟨(hden s.t s.parameter x hx).1,(hden s.t s.parameter x hx).2.1⟩
  have haField (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) :=
    hcoefficient (fun y => B₀ y+s.u y) (d.jets s) (d.jet_norm s) (d.jet_second s)
      (fun x hx => (hd s x hx).1)
  choose A hAn hA using haField
  obtain ⟨Z,hZ,hgradient⟩ := densityPath_uniform_log_gradient_holder e lat hK hr.continuous
    hrper hbounded hne F₀ F₁ hF₀ hF₁ hp₀ hp₁ hpos₀ hpos₁ d.exponent_pos.le d.exponent_lt_one.le
  have hwField (s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁) := hgradient s.t s.parameter
  choose W hWn hW using hwField
  refine ⟨{
    coefficientBound := N
    coefficientBound_nonneg := hN
    gradientBound := Z
    gradientBound_pos := hZ
    lower := d.lower/b
    lower_pos := div_pos d.lower_pos hb
    upper := d.upper/a
    upper_nonneg := div_nonneg d.upper_nonneg ha.le
    coefficients := A
    gradients := W
    coefficient_norm := hAn
    gradient_norm := hWn
    coefficient_value := hA
    gradient_value := hW
    ellipticity := ?_ }⟩
  intro s x hx v
  exact log_bounds_of_determinant_bounds _ ha hb d.lower_pos.le d.upper_nonneg
    (hd s x hx) (d.closed_coefficient_bounds hr hreg hB₀ s x hx) v

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_PathThird
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The boundary third-order estimate for actual nonlinear density-path
solutions. Its chart, forcing, lower jets, and original third-jet field
are all constructed from the fixed data. -/

noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local notation "X" => EuclideanSpace ℝ (Fin (n*4))

local instance boundaryPathThirdFirstGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdFirstSpace_r8ea614_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdSecondGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdSecondSpace_r8ea614_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdThirdGroup_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance boundaryPathThirdThirdSpace_r8ea614_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
private theorem physical_positive_chart_properties (e₀ : X ≃ₗᵢ[ℝ] E) (k : Fin (n*4))
    {r : E → ℝ} {a : E} (hra : r a = 0) {c : ℝ} (hc : 0 < c) (G : E → E)
    (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = -c*(e₀.symm z) k) :
    (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k) ⊆ closedBall 0 2) ∧
    MapsTo G (closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) {x | r x ≤ 0} ∧
    MapsTo G (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k) {x | r x < 0} ∧
    (∀ x ∈ ball (0 : X) (1/2), x k = 0 → r (G (e₀ x)) = 0) := by
  have hclosed (z : E) (hz : z ∈ closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) :
      e₀.symm z ∈ OAI.Analysis.PDE.Elliptic.closedCoordinateHalfPatch k 0 (1/2) := by
    rw [OAI.Analysis.PDE.Elliptic.closure_positiveIsometryHalfPatch] at hz
    exact hz
  have hball (z : E) (hz : z ∈ closure (OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k)) : z ∈ closedBall 0 2 := by
    have hnz : ‖z‖ ≤ (1/2 : ℝ) := by
      simpa only [mem_closedBall, dist_zero_right, e₀.symm.norm_map] using (hclosed z hz).1
    simpa only [mem_closedBall, dist_zero_right] using hnz.trans (by norm_num)
  refine ⟨fun z hz => hball z hz, ?_, ?_, ?_⟩
  · intro z hz
    have h := hlevel z (hball z hz)
    have hp : 0 ≤ e₀.symm z k := (hclosed z hz).2
    change r (G z) ≤ 0
    rw [hra, sub_zero] at h
    nlinarith
  · intro z hz
    have hp : 0 < e₀.symm z k := hz.2
    have h := hlevel z (hball z (subset_closure hz))
    change r (G z) < 0
    rw [hra, sub_zero] at h
    nlinarith
  · intro x hx hxk
    have hxnorm : ‖x‖ < (1/2 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hx
    have hb : e₀ x ∈ closedBall 0 2 := by
      simpa only [mem_closedBall, dist_zero_right, e₀.norm_map] using
        hxnorm.le.trans (by norm_num : (1/2 : ℝ) ≤ 2)
    simpa only [hra, sub_zero, e₀.symm_apply_apply, hxk, mul_zero] using hlevel (e₀ x) hb

theorem BoundaryThirdPathData.boundary_estimate
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    {d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK} (b : BoundaryThirdPathData d)
    (hn : 3 ≤ n*4) (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) : BoundaryThirdPathEstimate d := by
  intro a hra
  let e₀ : X ≃ₗᵢ[ℝ] E := (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n).symm
  let k : Fin (n*4) := ⟨0, by omega⟩
  obtain ⟨c,G,Q,hc,hG,hQ,hG0,hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_physical_smooth_coordinate_chart e₀ k hr a (hreg a hra)
  let S : Set E := OAI.Analysis.PDE.Elliptic.positiveIsometryHalfPatch e₀ k
  have hSC : IsCompact (closure S) := OAI.Analysis.PDE.Elliptic.isCompact_closure_positiveIsometryHalfPatch e₀ k
  obtain ⟨hball,hGK,hGΩ,hboundary⟩ := physical_positive_chart_properties e₀ k hra hc G
    (fun z hz => (hchart z hz).2)
  obtain ⟨ρ,hρ,hestimate⟩ := OAI.Analysis.PDE.Elliptic.nonlinear_physical_boundary_third_estimate hn e₀ k r hr.continuous a hra
    hΩK (OAI.Analysis.PDE.Elliptic.isOpen_positiveIsometryHalfPatch e₀ k) (OAI.Analysis.PDE.Elliptic.convex_positiveIsometryHalfPatch e₀ k)
    hSC (OAI.Analysis.PDE.Elliptic.diameter_positiveIsometryHalfPatch e₀ k) (OAI.Analysis.PDE.Elliptic.halfPatch_subset_isometry_closure e₀ k)
    (fun x hx hxk => OAI.Analysis.PDE.Elliptic.positive_halfBall_mem_isometry_patch e₀ k hx hxk)
    G Q (hG.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) (hQ.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hG0
    (hchart 0 (mem_closedBall_self (by norm_num))).1 hGK hGΩ
    (fun z hz => (hchart z (hball hz)).1) hc (fun z hz => (hchart z hz).2)
    B₀ hB₀ d.exponent_pos d.exponent_lt_one d.normBound_pos.le b.coefficientBound_nonneg
    b.gradientBound_pos.le b.lower_pos b.upper_nonneg
  refine ⟨ρ,hρ,?_⟩
  intro ε hε
  obtain ⟨D,hD,hbound⟩ := hestimate ε hε
  refine ⟨D,hD,?_⟩
  intro s T hT
  let p := b.toBoundaryLogSolution hr.continuous hB₀ hF₀ hF₁ e₀ k S G hGΩ hboundary s
  have hpu : p.u = fun y => B₀ y+s.u y := rfl
  obtain ⟨hval,hholder⟩ := hbound p T hT
  exact ⟨hval, fun x hx hrx y hy hry => by
    simpa only [hpu, dist_eq_norm] using hholder x hx hrx y hy hry⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_UniformThirdRegularity
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Schauder.uniformThird1Group
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformThird1Space
local instance uniformThird2Group_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformThird2Space
local instance uniformThird3Group_r8ea614_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance uniformThird3Space_r8ea614_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
/-- Discharge the boundary input using the original fixed densities and
the actual nonlinear path, at the exponent already chosen by the C² estimate. -/
theorem InteriorThirdPathData.boundary_third_estimate_oai
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) (hn : 3 ≤ n*4)
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    (hp₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₀) (hp₁ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    BoundaryThirdPathEstimate d := by
  obtain ⟨b⟩ := nonempty_boundaryThirdPathData e lat hK d (hr.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hB₀ hF₀ hF₁
    hrper hp₀ hp₁ hbounded hne hreg hpos₀ hpos₁
  exact b.boundary_estimate hn hr hB₀ hF₀ hF₁ hreg

end OAI.Analysis.PDE.Schauder
end
end

theorem solution.{u_1, u_2, u_3} : type_of% @OAI.Analysis.PDE.Schauder.InteriorThirdPathData.boundary_third_estimate_oai.{u_1, u_2, u_3} := @OAI.Analysis.PDE.Schauder.InteriorThirdPathData.boundary_third_estimate_oai.{u_1, u_2, u_3}
