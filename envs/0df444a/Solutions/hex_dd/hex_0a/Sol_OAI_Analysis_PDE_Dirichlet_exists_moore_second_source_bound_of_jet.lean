-- Prove2me | solution 1 for OAI.Analysis.PDE.Dirichlet.exists_moore_second_source_bound_of_jet
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T13:59:51.413117+00:00
-- url     : https://prove2.me/submissions/d9707e11-e0e0-46fa-b871-6e9f934f01a6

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
import Definitions.hex_ad.hex_0d.Def_OAIQ538LSB004
import Definitions.hex_81.hex_1f.Def_OAIQ538LSB005
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006

section
-- module Solutions.OAIQ538LS.Moore_Smooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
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

theorem quaternionDualVector_eq (L : Quaternion ℝ →ₗ[ℝ] ℝ) :
    quaternionDualVector L = L 1 • (1 : Quaternion ℝ) +
      L qeI • qeI +
      L qeJ • qeJ +
      L qeK • qeK := by
  ext <;> simp [quaternionDualVector, qeI, qeJ, qeK] <;> rfl

theorem contDiff_rawCofactor (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (rawCofactor n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [rawCofactor, quaternionDualVector_eq]
  apply quaternionStarCLM.contDiff.comp
  change ContDiff ℝ k (fun A ↦
    mooreDifferential n A (single j i 1) • (1 : Quaternion ℝ) +
      mooreDifferential n A (single j i qeI) • qeI +
      mooreDifferential n A (single j i qeJ) • qeJ +
      mooreDifferential n A (single j i qeK) • qeK)
  exact (((contDiff_mooreDifferential_left n k _).smul contDiff_const).add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const) |>.add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const)).add
    ((contDiff_mooreDifferential_left n k _).smul contDiff_const)

theorem contDiff_mooreCofactor (n : ℕ) (k : ℕ∞ω) : ContDiff ℝ k (mooreCofactor n) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  change ContDiff ℝ k (fun A ↦ (1 / 2 : ℝ) •
    (rawCofactor n A i j + star (rawCofactor n A j i)))
  have h₁ := (contDiff_pi.mp (contDiff_pi.mp (contDiff_rawCofactor n k) i)) j
  have h₂ := quaternionStarCLM.contDiff.comp
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_rawCofactor n k) j)) i)
  exact (contDiff_const : ContDiff ℝ k (fun _ : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦
    (1 / 2 : ℝ))).smul (h₁.add h₂)

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Composition
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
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
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Derivative
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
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

theorem directionalDerivative_twice {f : E → F} (hf : ContDiff ℝ 2 f) (v w x : E) :
    directionalDerivative (directionalDerivative f w) v x =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold directionalDerivative
  rw [fderiv_clm_apply (hD x) (differentiableAt_const w)]
  simp

end Directional

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenCofactor
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual quaternionic cofactor Green identity for compactly supported tests. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem contDiff_quaternionHessian_one {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 1 (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) :=
    (hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
  have hH : ContDiff ℝ 1 (OAI.Analysis.PDE.Dirichlet.realHessian ψ) := by
    apply contDiff_pi.mpr
    intro p
    apply contDiff_pi.mpr
    intro q
    exact (hD.clm_apply contDiff_const).clm_apply contDiff_const
  exact (OAI.Analysis.Calculus.Quaternion.hessianCLM e).contDiff.comp hH

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Moore_Matrix
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter InnerProductSpace
open scoped Topology Matrix Matrix.Norms.Elementwise MatrixOrder ComplexOrder ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.Normed.Function.Holder

theorem contDiff_mooreRealMatrix (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreRealMatrix (n := n)) := by
  apply contDiff_pi.mpr
  intro p
  apply contDiff_pi.mpr
  intro q
  exact (OAI.Analysis.PDE.Green.realCoefficientCLM OAI.Analysis.Calculus.Quaternion.fourSlots p q).contDiff.comp (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n k)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FieldCalculus
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.PDE.Dirichlet.firstFieldExpression_jet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact second-order commutator for a variable tangent vector field. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet InnerProductSpace

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_fieldDerivative {u : E → ℝ} {T : E → E} {m n : WithTop ENat}
    (hu : ContDiff ℝ n u) (hT : ContDiff ℝ m T) (hmn : m + 1 ≤ n) :
    ContDiff ℝ m (fieldDerivative u T) :=
  (hu.fderiv_right hmn).clm_apply hT

theorem directionalDerivative_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 2 u) (hT : Differentiable ℝ T) (v x : E) :
    OAI.Analysis.PDE.Dirichlet.directionalDerivative (fieldDerivative u T) v x =
      fderiv ℝ u x (fderiv ℝ T x v) + fderiv ℝ (fderiv ℝ u) x v (T x) := by
  unfold OAI.Analysis.PDE.Dirichlet.directionalDerivative fieldDerivative
  rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x) (hT x)]
  rfl

theorem hessian_fieldDerivative {u : E → ℝ} {T : E → E}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) (v w x : E) :
    fderiv ℝ (fderiv ℝ (fieldDerivative u T)) x v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v w (T x) +
      fderiv ℝ (fderiv ℝ u) x v (fderiv ℝ T x w) +
      fderiv ℝ (fderiv ℝ u) x w (fderiv ℝ T x v) +
      fderiv ℝ u x (fderiv ℝ (fderiv ℝ T) x v w) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hf : ContDiff ℝ 2 (fieldDerivative u T) := contDiff_fieldDerivative hu hT (by norm_num)
  have hD1 := (hu.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hDT := (hT.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y => fderiv ℝ T y w) :=
    hDT.clm_apply (differentiable_const w)
  have hfirst : OAI.Analysis.PDE.Dirichlet.directionalDerivative (fieldDerivative u T) w =
      fun y => fderiv ℝ u y (fderiv ℝ T y w) + fderiv ℝ (fderiv ℝ u) y w (T y) :=
    funext (directionalDerivative_fieldDerivative hu2 (hT.differentiable (by norm_num)) w)
  have hconst : fderiv ℝ (fun _ : E => w) x = 0 := by
    simp
  rw [← OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hf v w x, hfirst]
  unfold OAI.Analysis.PDE.Dirichlet.directionalDerivative
  have hadd : fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w) +
      fderiv ℝ (fderiv ℝ u) y w (T y)) x =
      fderiv ℝ (fun y => fderiv ℝ u y (fderiv ℝ T y w)) x +
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y w (T y)) x :=
    (((hD1 x).clm_apply (hQ x)).hasFDerivAt.add
      ((hP x).clm_apply (hT.differentiable (by norm_num) x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (hQ x), fderiv_clm_apply (hP x) (hT.differentiable (by norm_num) x),
    fderiv_clm_apply (hDT x) (differentiableAt_const w),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [hconst, ContinuousLinearMap.comp_zero, zero_add, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm, add_assoc]

end Calculus

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_SourceJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The first differentiated equation is a smooth function of an explicit
finite jet. Its derivative uses only the third jet of the unknown. -/
noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder

private theorem hasFDerivAt_seven
    {V A B C D F G H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a : V → A} {b : V → B} {c : V → C} {d : V → D}
    {f : V → F} {g : V → G} {h : V → H}
    {a' : V →L[ℝ] A} {b' : V →L[ℝ] B} {c' : V →L[ℝ] C} {d' : V →L[ℝ] D}
    {f' : V →L[ℝ] F} {g' : V →L[ℝ] G} {h' : V →L[ℝ] H} {x : V}
    (ha : HasFDerivAt a a' x) (hb : HasFDerivAt b b' x) (hc : HasFDerivAt c c' x)
    (hd : HasFDerivAt d d' x) (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hh : HasFDerivAt h h' x) :
    HasFDerivAt (fun y => (((a y, b y), (c y, d y)), ((f y, g y), h y)))
      (((a'.prod b').prod (c'.prod d')).prod ((f'.prod g').prod h')) x :=
  ((ha.prodMk hb).prodMk (hc.prodMk hd)).prodMk ((hf.prodMk hg).prodMk hh)

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetCLMGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetCLMSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetCLMAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetCLMModule
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetEuclideanAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetEuclideanModule
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetScalar1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetScalar1Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetScalar2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetScalar2Space
local instance sourceJetScalar3Group_r16c8dd_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceJetScalar3Space_r16c8dd_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetVector1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetVector1Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetVector2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetVector2Space
local instance sourceJetVector3Group_r16c8dd_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceJetVector3Space_r16c8dd_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetScalarFirstAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetScalarSecondAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetVectorFirstAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetVectorSecondAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetLeftAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetRightAdd
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetLeftGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetLeftSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetRightGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetRightSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetFullGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceJetFullSpace
theorem contDiff_firstFieldExpression (k : WithTop ℕ∞) :
    ContDiff ℝ k (firstFieldExpression (I := I)) := by
  unfold firstFieldExpression
  fun_prop

omit [DecidableEq I] in
theorem hasFDerivAt_firstFieldJet (A : E → Matrix I I ℝ) (u f : E → ℝ)
    (T : E → E) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T) (x : E) :
    HasFDerivAt (firstFieldJet A u f T) (firstFieldJetDifferential A u f T x) x := by
  have hu1 : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hu2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hu1.fderiv_right (by norm_num)
  have hT1 : ContDiff ℝ 2 (fderiv ℝ T) := hT.fderiv_right (by norm_num)
  have hT2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ T)) := hT1.fderiv_right (by norm_num)
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact hasFDerivAt_seven (hA.differentiable one_ne_zero x).hasFDerivAt
    (hu1.differentiable (by norm_num) x).hasFDerivAt
    (hu2.differentiable one_ne_zero x).hasFDerivAt
    (hT.differentiable (by norm_num) x).hasFDerivAt
    (hT1.differentiable (by norm_num) x).hasFDerivAt
    (hT2.differentiable one_ne_zero x).hasFDerivAt
    (hf1.differentiable one_ne_zero x).hasFDerivAt

theorem first_field_source_derivative (A : E → Matrix I I ℝ) (u f : E → ℝ)
    (T S : E → E) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T) (x : E) :
    OAI.Analysis.PDE.Elliptic.fieldDerivative (fun y => OAI.Analysis.PDE.Elliptic.fieldDerivative f T y + indexedFieldCorrection A u T y) S x =
      fderiv ℝ firstFieldExpression (firstFieldJet A u f T x)
        (firstFieldJetDifferential A u f T x (S x)) := by
  have h := ((contDiff_firstFieldExpression (I := I) 1).differentiable one_ne_zero
    (firstFieldJet A u f T x)).hasFDerivAt.comp x
      (hasFDerivAt_firstFieldJet A u f T hA hu hf hT x)
  exact congrArg (fun L : E →L[ℝ] ℝ => L (S x)) h.fderiv

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_SourceExpression
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! An explicit lower-jet expression for the twice differentiated source. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Green

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I

attribute [local instance] OAI.Analysis.PDE.Dirichlet.secondSourceCLMGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.secondSourceCLMSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprMatrixValueGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprMatrixValueSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprScalar1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprScalar1Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprScalar2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprScalar2Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprScalar3Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprScalar3Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprVector1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprVector1Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprVector2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprVector2Space
local instance sourceExprVector3Group_r16c8dd_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceExprVector3Space_r16c8dd_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprMatrixSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprFirstDualGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprFirstDualSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprRestGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprRestSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprFullGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceExprFullSpace
theorem contDiff_secondFieldExpression (k : WithTop ℕ∞) :
    ContDiff ℝ k (secondFieldExpression (I := I)) := by
  have hD : ContDiff ℝ k (fderiv ℝ (firstFieldExpression (I := I))) :=
    (contDiff_firstFieldExpression (I := I) (k + 1)).fderiv_right (m := k) le_rfl
  unfold secondFieldExpression
  apply ContDiff.add
  · exact (hD.comp (contDiff_fst.comp contDiff_fst)).clm_apply
      (contDiff_snd.comp contDiff_fst)
  · exact contDiff_fieldCommutatorExpression (contDiff_fst.comp contDiff_fst) contDiff_snd

theorem fieldCommutatorExpression_jet (A : E → Matrix I I ℝ) (u f : E → ℝ)
    (T S : E → E) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hT : ContDiff ℝ 2 T) (x : E) :
    fieldCommutatorExpression (firstFieldJet A u f T x) (secondFieldRestJet A u S x) =
      indexedFieldCommutator A (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S x := by
  have hAe (i j : I) :
      fderiv ℝ (fun y => A y i j) x (S x) = (fderiv ℝ A x (S x)) i j := by
    rw [fderiv_apply ((contDiff_pi.mp hA i).differentiable one_ne_zero x) j,
      fderiv_apply (hA.differentiable one_ne_zero x) i]
    rfl
  unfold fieldCommutatorExpression indexedFieldCommutator indexedFieldCorrection
    indexedNondivergenceOperator
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [OAI.Analysis.PDE.Elliptic.hessian_fieldDerivative hu hT, OAI.Analysis.PDE.Elliptic.hessian_fieldDerivative hu hT]
    have h1 := OAI.Analysis.PDE.Elliptic.directionalDerivative_fieldDerivative (hu.of_le (by norm_num))
      (hT.differentiable (by norm_num))
      (fderiv ℝ (fderiv ℝ S) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x
    exact congrArg (fun z => A x i j *
      (fieldSecondExpression (firstFieldJet A u f T x)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) (EuclideanSpace.single i 1)
        (fderiv ℝ S x (EuclideanSpace.single j 1)) +
      fieldSecondExpression (firstFieldJet A u f T x)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) (EuclideanSpace.single j 1)
        (fderiv ℝ S x (EuclideanSpace.single i 1)) + z)) h1.symm
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [OAI.Analysis.PDE.Elliptic.hessian_fieldDerivative hu hT]
    change (fderiv ℝ A x (S x)) i j * _ = fderiv ℝ (fun y => A y i j) x (S x) * _
    rw [hAe]
    rfl

theorem secondFieldExpression_jet (A : E → Matrix I I ℝ) (u f : E → ℝ)
    (T S : E → E) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T) (x : E) :
    secondFieldExpression (secondFieldSourceJet A u f T S x) =
      OAI.Analysis.PDE.Elliptic.fieldDerivative (fun y => OAI.Analysis.PDE.Elliptic.fieldDerivative f T y + indexedFieldCorrection A u T y) S x +
        indexedFieldCommutator A (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S x := by
  change fderiv ℝ firstFieldExpression (firstFieldJet A u f T x)
    (firstFieldJetDifferential A u f T x (S x)) +
    fieldCommutatorExpression (firstFieldJet A u f T x) (secondFieldRestJet A u S x) = _
  rw [← first_field_source_derivative A u f T S hA hu hf hT,
    fieldCommutatorExpression_jet A u f T S hA hu (hT.of_le (by norm_num))]

theorem mooreSecondFieldForcing_eq_expression {n : ℕ}
    (u f : CoordinateSpace n 4 → ℝ) (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T)
    (x : CoordinateSpace n 4) :
    mooreSecondFieldForcing u f T S x = secondFieldExpression
      (secondFieldSourceJet (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
        u f T S x) := by
  exact (secondFieldExpression_jet _ u f T S
    ((contDiff_mooreRealMatrix n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hu))
    hu hf hT x).symm

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_SourceBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform bounds for the twice-tangential source from bounded lower jets. -/
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {I X : Type} [Fintype I] [DecidableEq I] [MetricSpace X] {α : ℝ}
local notation "E" => EuclideanSpace ℝ I
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundMatrixValueGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundMatrixValueSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar1Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar2Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar3Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundScalar3Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector1Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector1Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector2Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector3Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundVector3Space
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundMatrixSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundRestGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundRestSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundFullGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.sourceBoundFullSpace
local instance sourceBoundScalar1Proper : ProperSpace (E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar2Proper : ProperSpace (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundScalar3Proper : ProperSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance sourceBoundVector1Proper : ProperSpace (E →L[ℝ] E) := inferInstance
local instance sourceBoundVector2Proper : ProperSpace (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance sourceBoundMatrixProper : ProperSpace (E →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (ProperSpace (E →L[ℝ] (I → I → ℝ)))
local instance sourceBoundFirstProper : ProperSpace (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
local instance sourceBoundRestProper : ProperSpace (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
local instance sourceBoundFullProper : ProperSpace (SecondFieldSourceJet I) := inferInstance

theorem exists_secondFieldExpression_holder_bound (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : OAI.Analysis.Normed.Function.Holder.HolderMap X (SecondFieldSourceJet I) α, ‖J‖ ≤ R →
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = secondFieldExpression (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := @OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound X (SecondFieldSourceJet I) ℝ
    _ sourceBoundFullGroup sourceBoundFullSpace sourceBoundFullProper _ _ α
    (secondFieldExpression (I := I)) (contDiff_secondFieldExpression (I := I) 1) hα R hR
  refine ⟨C * (1 + R), by positivity, ?_⟩
  intro J hJ
  obtain ⟨F, hF, hFn⟩ := hbound J hJ
  exact ⟨F, hF, hFn.trans (mul_le_mul_of_nonneg_left (by linarith) hC)⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Fourth_SourceActual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {I X : Type} [Fintype I] [DecidableEq I] [MetricSpace X] {α : ℝ}
attribute [local instance] sourceBoundMatrixValueGroup sourceBoundMatrixValueSpace
  sourceBoundScalar1Group sourceBoundScalar1Space sourceBoundScalar2Group sourceBoundScalar2Space
  sourceBoundScalar3Group sourceBoundScalar3Space sourceBoundVector1Group sourceBoundVector1Space
  sourceBoundVector2Group sourceBoundVector2Space sourceBoundVector3Group sourceBoundVector3Space
  sourceBoundMatrixGroup sourceBoundMatrixSpace sourceBoundFirstGroup sourceBoundFirstSpace
  sourceBoundRestGroup sourceBoundRestSpace sourceBoundFullGroup sourceBoundFullSpace

/-- A uniform bound for the actual twice-tangential Moore forcing. The input
jet is exactly the lower-jet bundle constructed above, not an assumed source
estimate; in particular it has no fourth derivative of the potential. -/
theorem exists_moore_second_source_bound_of_jet_oai {n : ℕ}
    (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u f : CoordinateSpace n 4 → ℝ)
        (T S : CoordinateSpace n 4 → CoordinateSpace n 4),
        ContDiff ℝ 3 u → ContDiff ℝ 2 f → ContDiff ℝ 3 T →
        ∀ (ι : X → CoordinateSpace n 4)
          (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (SecondFieldSourceJet (Fin n × Fin 4)) α), ‖J‖ ≤ R →
          (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = secondFieldSourceJet
            (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
              u f T S (ι x)) →
          ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α,
            (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = mooreSecondFieldForcing u f T S (ι x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_secondFieldExpression_holder_bound
    (I := Fin n × Fin 4) (X := X) hα hR
  refine ⟨C, hC, ?_⟩
  intro u f T S hu hf hT ι J hJ hval
  obtain ⟨F, hF, hFn⟩ := hbound J hJ
  refine ⟨F, ?_, hFn⟩
  intro x
  rw [hF x, hval x, ← mooreSecondFieldForcing_eq_expression u f T S hu hf hT]

end OAI.Analysis.PDE.Dirichlet
end
end

theorem solution : type_of% @OAI.Analysis.PDE.Dirichlet.exists_moore_second_source_bound_of_jet_oai := @OAI.Analysis.PDE.Dirichlet.exists_moore_second_source_bound_of_jet_oai
