-- Prove2me | solution 1 for OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.rough_continuation
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T14:00:27.471983+00:00
-- url     : https://prove2.me/submissions/8b7015c7-44cc-4158-88fb-d6dbaadf80ac

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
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
import Mathlib.Analysis.Calculus.Deriv.Star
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
import Mathlib.Analysis.Convex.Integral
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
import Mathlib.Data.Pi.Interval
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
import Mathlib.MeasureTheory.Function.Floor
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
import Definitions.hex_91.hex_82.Def_OAIQ538LSB008
import Theorems.hex_d7.hex_f1.Thm_OAI_Analysis_PDE_Dirichlet_fderiv_periodicMooreDirichletOperator_bijective_of_uniform_schauder
import Theorems.hex_13.hex_01.Thm_OAI_Analysis_PDE_Dirichlet_uniform_periodic_moore_schauder

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Hessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix

theorem quaternionHessian_isHermitian {m s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiffAt ℝ 2 f x) :
    (quaternionHessian e f x).IsHermitian :=
  OAI.Analysis.Calculus.Quaternion.hessianMap_isHermitian e _ (realHessian_isSymm hf)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Moore_Boundary
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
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

theorem complexify_add_pos_identity {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) {t : ℝ} (ht : 0 < t) :
    (complexify (A + t • 1)).PosDef := by
  rw [complexify_add, complexify_real_smul, complexify_one]
  exact Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul ht)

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
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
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
-- module Solutions.OAIQ538LS.Moore_Square
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The determinant-square identity on the positive quaternionic cone. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Set
open scoped MatrixOrder ComplexOrder

theorem hasDerivAt_complexDet_invertible {I : Type*} [Fintype I] [DecidableEq I]
    (M : ℝ → Matrix I I ℂ) (N : Matrix I I ℂ) (t : ℝ)
    (hdet : (M t).det ≠ 0)
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (N i j) t) :
    HasDerivAt (fun s ↦ (M s).det) ((M t).det * ((M t)⁻¹ * N).trace) t := by
  let F : ℝ → Matrix I I ℂ := fun s ↦ (M t)⁻¹ * M s
  have hF : F t = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)
  have hdF (i j : I) : HasDerivAt (fun s ↦ F s i j) (((M t)⁻¹ * N) i j) t := by
    simpa only [F, Matrix.mul_apply] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun k _ ↦ (h k j).const_mul ((M t)⁻¹ i k))
  have hd := (hasDerivAt_complexDet_identity F _ t hF hdF).const_mul (M t).det
  have he (s : ℝ) : (M t).det * (F s).det = (M s).det := by
    rw [← Matrix.det_mul]
    simp only [F, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  simpa only [he] using hd

/-- A direct differential proof, starting at the identity, fixes the sign of
the Moore determinant and identifies its square with the complex determinant. -/
theorem mooreDet_sq_eq_complexify_det_of_posDef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosDef) :
    mooreDet n A ^ 2 = (complexify A).det.re := by
  let D := A - 1
  let B : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun t ↦ 1 + t • D
  have hD : D.IsHermitian := (isHermitian_of_complexify hA.isHermitian).sub isHermitian_one
  have hBform (t : ℝ) : complexify (B t) =
      (1 - t) • (1 : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) + t • complexify A := by
    simp only [B, D, complexify_add, complexify_real_smul, complexify_sub, complexify_one,
      smul_sub, sub_smul, one_smul]
    abel
  have hBpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (complexify (B t)).PosDef := by
    rw [hBform]
    exact complex_posDef_segment_identity hA ht
  let f : ℝ → ℝ := fun t ↦ mooreDet n (B t) ^ 2 / (complexify (B t)).det.re
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f 0 t := by
    have hm : HasDerivAt (fun s ↦ mooreDet n (B s))
        (mooreDet n (B t) * (((complexify (B t))⁻¹ * complexify D).trace.re / 2)) t := by
      convert! hasDerivAt_mooreDet_affine 1 D t using 1
      all_goals try with_reducible_and_instances rfl
      exact (mooreDifferential_eq_complex_inverse (B t) D (hBpos t ht) hD).symm
    have he (i j : Fin n × Fin 2) :
        HasDerivAt (fun s ↦ complexify (B s) i j) (complexify D i j) t := by
      simp only [B, complexify_add, complexify_real_smul, Matrix.add_apply, Matrix.smul_apply]
      convert! (hasDerivAt_const t (complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) i j)).add
        ((hasDerivAt_id t).smul_const (complexify D i j)) using 1
      all_goals try with_reducible_and_instances rfl
      simp
    have hc := hasDerivAt_complexDet_invertible (fun s ↦ complexify (B s))
      (complexify D) t (hBpos t ht).det_pos.ne' he
    have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
    change HasDerivAt (fun s ↦ (complexify (B s)).det.re)
      ((complexify (B t)).det * ((complexify (B t))⁻¹ * complexify D).trace).re t at hr
    rw [Complex.mul_re, complexify_det_real, zero_mul, sub_zero] at hr
    have hden : (complexify (B t)).det.re ≠ 0 := (hBpos t ht).det_pos.1.ne'
    change HasDerivAt (fun s ↦ mooreDet n (B s) ^ 2 / (complexify (B s)).det.re) 0 t
    convert! (hm.pow 2).div hr hden using 1
    all_goals try with_reducible_and_instances rfl
    simp only [Pi.pow_apply]
    field_simp
    ; ring
  have hnorm := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (x := 0) (y := 1)
    (fun t ht ↦ (hf t ht).hasDerivWithinAt)
    (C := 0) (fun _ _ ↦ by simp) (by simp) (by simp)
  have h10 : f 1 = f 0 := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa using hnorm) (norm_nonneg _)))
  have hratio : mooreDet n A ^ 2 / (complexify A).det.re = 1 := by
    simpa [f, B, D, mooreDet_identity, complexify_one] using h10
  exact (div_eq_one_iff_eq (hA.det_pos.1.ne')).mp hratio

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_PositiveDeterminant
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Matrix ComplexOrder Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem mooreDet_sq_eq_complexify_det_of_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q) (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef) :
    OAI.LinearAlgebra.Moore.mooreDet n A ^ 2 = (OAI.LinearAlgebra.Moore.complexify A).det.re := by
  have hline : Continuous (fun t : ℝ ↦ A + t • (1 : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hleft : Continuous (fun t : ℝ ↦ OAI.LinearAlgebra.Moore.mooreDet n (A + t • 1) ^ 2) :=
    ((OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp hline).pow 2
  have hright : Continuous (fun t : ℝ ↦ (OAI.LinearAlgebra.Moore.complexify (A + t • 1)).det.re) := by
    apply Complex.continuous_re.comp
    apply Continuous.matrix_det
    simp only [OAI.LinearAlgebra.Moore.complexify_add, OAI.LinearAlgebra.Moore.complexify_real_smul, OAI.LinearAlgebra.Moore.complexify_one]
    fun_prop
  have hclosed := isClosed_eq hleft hright
  have hsub : Ioi (0 : ℝ) ⊆ {t | OAI.LinearAlgebra.Moore.mooreDet n (A + t • 1) ^ 2 = (OAI.LinearAlgebra.Moore.complexify (A + t • 1)).det.re} := by
    intro t ht
    exact OAI.LinearAlgebra.Moore.mooreDet_sq_eq_complexify_det_of_posDef _ (OAI.LinearAlgebra.Moore.complexify_add_pos_identity A hA ht)
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by simp
  have heq : OAI.LinearAlgebra.Moore.mooreDet n (A + (0 : ℝ) • 1) ^ 2 = (OAI.LinearAlgebra.Moore.complexify (A + (0 : ℝ) • 1)).det.re :=
    closure_minimal hsub hclosed hzero
  simpa only [zero_smul, add_zero] using heq

theorem complex_posDef_of_posSemidef_det_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.PosSemidef) (hdet : 0 < A.det.re) : A.PosDef := by
  have hd : A.det.re = ∏ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod]
    rfl
  rw [hd] at hdet
  apply hA.isHermitian.posDef_iff_eigenvalues_pos.mpr
  intro i
  have hi : hA.isHermitian.eigenvalues i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hdet.ne') i (Finset.mem_univ i)
  exact lt_of_le_of_ne (hA.eigenvalues_nonneg i) hi.symm

/-- A positive Moore determinant excludes every singular positive-semidefinite
boundary limit. This is used for data-uniform ellipticity. -/
theorem complexify_posDef_of_posSemidef_mooreDet_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) OAI.Analysis.Calculus.Quaternion.Q) (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef)
    (hdet : 0 < OAI.LinearAlgebra.Moore.mooreDet n A) : (OAI.LinearAlgebra.Moore.complexify A).PosDef := by
  apply complex_posDef_of_posSemidef_det_pos _ hA
  rw [← mooreDet_sq_eq_complexify_det_of_posSemidef A hA]
  positivity

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderRegularity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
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

theorem contDiffOn_two_of_derivative_fields {Ω : Set E} (hΩ : IsOpen Ω)
    {v : E → F} {G : E → E →L[ℝ] F} {H : E → E →L[ℝ] E →L[ℝ] F}
    (hv : ∀ x ∈ Ω, HasFDerivAt v (G x) x)
    (hG : ∀ x ∈ Ω, HasFDerivAt G (H x) x)
    (hH : ContinuousOn H Ω) : ContDiffOn ℝ 2 v Ω := by
  have hGcont : ContDiffOn ℝ 1 G Ω := by
    change ContDiffOn ℝ (0 + 1) G Ω
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun x hx ↦ (hG x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hH.congr (fun x hx ↦ (hG x hx).fderiv)
  change ContDiffOn ℝ (1 + 1) v Ω
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  exact ⟨fun x hx ↦ (hv x hx).differentiableAt.differentiableWithinAt, by simp,
    hGcont.congr (fun x hx ↦ (hv x hx).fderiv)⟩

namespace C2Holder

variable {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

/-- Membership in the complete graph space implies genuine C² regularity. -/
theorem contDiffOn_value (hΩ : IsOpen Ω) (f : C2Holder (F := F) hΩK α) :
    ContDiffOn ℝ 2 (boundedZeroExtension (C2Holder.value f)) Ω :=
  contDiffOn_two_of_derivative_fields hΩ
    (fun _ hx ↦ C2Holder.hasFDerivAt_value_extension f hx)
    (fun _ hx ↦ C2Holder.hasFDerivAt_first_extension f hx)
    ((continuousOn_boundedZeroExtension (F := E →L[ℝ] E →L[ℝ] F)
      (C2Holder.secondDerivative f)).mono hΩK)

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderNorm
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

namespace C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.normFirstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.normFirstDerivativeNormedSpace
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.normSecondDerivativeNormedGroup
local instance normSecondDerivativeNormedSpace_r16ccfd_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
/-- Uniform bounds on the actual jet and the Hessian's Hölder differences
control the Banach norm, in particular for differences of approximating solutions. -/
theorem norm_le_of_bounds (hα : 0 ≤ α) {C : ℝ} (hC : 0 ≤ C)
    (f : C2Holder (F := F) hΩK α)
    (h₀ : ∀ x, ‖C2Holder.value f x‖ ≤ C)
    (h₁ : ∀ x, ‖C2Holder.firstDerivative f x‖ ≤ C)
    (h₂ : ∀ x, ‖C2Holder.secondDerivative f x‖ ≤ C)
    (hh : ∀ x y, ‖C2Holder.secondDerivative f x - C2Holder.secondDerivative f y‖ ≤ C * (dist x y) ^ α) :
    ‖f‖ ≤ C := by
  have hb₀ : ‖f.val.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₀
  have hb₁ : ‖f.val.2.1‖ ≤ C := (BoundedContinuousFunction.norm_le hC).mpr h₁
  have hb₂ : ‖f.val.2.2‖ ≤ C := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα hC _ h₂ hh
  exact max_le hb₀ (max_le hb₁ hb₂)

end C2Holder
end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderDirichlet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.dirichletFirstDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.dirichletFirstDerivativeNormedSpace
local instance dirichletSecondDerivativeNormedGroup_r16ccfd_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  inferInstance
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.dirichletSecondDerivativeNormedSpace
theorem isClosed_zeroTrace :
    IsClosed (C2Holder.zeroTrace (F := F) (hΩK := hΩK) (α := α) : Set (C2Holder (F := F) hΩK α)) := by
  change IsClosed {f : C2Holder (F := F) hΩK α | ∀ x : K, x.val ∉ Ω → C2Holder.value f x = 0}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro hx
  exact isClosed_eq ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
    (C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := α)).continuous) continuous_const

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderLattice
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

omit [NormedSpace ℝ E] in
theorem continuous_zeroExtension_evaluation (x : E) :
    Continuous (fun f : K →ᵇ ℝ ↦ boundedZeroExtension f x) := by
  by_cases hx : x ∈ K
  · simp only [boundedZeroExtension_apply _ hx]
    exact (BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : K)).continuous
  · have heq : (fun f : K →ᵇ ℝ ↦ boundedZeroExtension f x) = fun _ ↦ 0 := by
      funext f
      simp [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, hx]
    rw [heq]
    exact continuous_const

omit [Fintype ι] in
theorem isClosed_latticeBCF (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (latticeBCF (K := K) e b : Set (K →ᵇ ℝ)) := by
  change IsClosed {f : K →ᵇ ℝ | ∀ (x : E) (l : Submodule.span ℤ (Set.range b)),
    boundedZeroExtension f (e.symm ((e x).1 + (l : P), (e x).2)) = boundedZeroExtension f x}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro l
  exact isClosed_eq (continuous_zeroExtension_evaluation _) (continuous_zeroExtension_evaluation x)

omit [Fintype ι] in
theorem isClosed_latticeHolder (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (latticeHolder (K := K) (α := α) e b : Set (HolderMap K ℝ α)) :=
  (isClosed_latticeBCF e b).preimage OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous

instance instCompleteSpaceLatticeHolderSpace (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    CompleteSpace (LatticeHolderSpace (K := K) (α := α) e b) :=
  (isClosed_latticeHolder (K := K) (α := α) e b).isComplete.completeSpace_coe

namespace C2Holder

omit [Fintype ι] in
theorem isClosed_latticeDirichlet (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    IsClosed (C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b : Set (C2Holder (F := ℝ) hΩK α)) :=
  C2Holder.isClosed_zeroTrace.inter ((isClosed_latticeBCF e b).preimage C2Holder.valueCLM.continuous)

instance instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen [Fact (IsOpen Ω)] (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) :
    CompleteSpace (C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :=
  (C2Holder.isClosed_latticeDirichlet (hΩK := hΩK) (α := α) e b).isComplete.completeSpace_coe

end C2Holder
end OAI.Analysis.Normed.Function.Holder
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
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Bilinear
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F G H : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {α : ℝ}

/-- Polynomial operations on Hölder fields are smooth in the Banach norm. -/
theorem contDiff_bilinear (hα : 0 ≤ α) (L : F →L[ℝ] G →L[ℝ] H) (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : HolderMap X F α × HolderMap X G α ↦ HolderMap.bilinear hα L p.1 p.2) :=
  (HolderMap.bilinearCLM hα L).isBoundedBilinearMap.contDiff

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Banach_Polynomial
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped BoundedContinuousFunction ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}

section ComplexProducts

variable {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem contDiff_listProduct (hα : 0 ≤ α) (l : List ι) (n : ℕ∞ω)
    {f : ι → Y → HolderMap X ℂ α} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y ↦ HolderMap.listProduct hα l (fun i ↦ f i y)) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    have hp : ContDiff ℝ n (fun y : Y ↦ (f i y, HolderMap.listProduct hα l (fun j ↦ f j y))) :=
      (hf i).prodMk ih
    change ContDiff ℝ n ((fun p : HolderMap X ℂ α × HolderMap X ℂ α ↦
      HolderMap.bilinear hα (ContinuousLinearMap.mul ℝ ℂ) p.1 p.2) ∘
      (fun y : Y ↦ (f i y, HolderMap.listProduct hα l (fun j ↦ f j y))))
    exact (HolderMap.contDiff_bilinear (X := X) hα (ContinuousLinearMap.mul ℝ ℂ) n).comp hp

theorem contDiff_finiteProduct (hα : 0 ≤ α) (s : Finset ι) (n : ℕ∞ω)
    {f : ι → Y → HolderMap X ℂ α} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun y ↦ HolderMap.finiteProduct hα s (fun i ↦ f i y)) :=
  HolderMap.contDiff_listProduct hα s.toList n hf

end ComplexProducts
end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderEquationLimit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

theorem quaternionHessianField_eq_of_secondDerivative_eq {n s : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} {hΩK : Ω ⊆ K} {α : ℝ} (slots : Fin s → OAI.Analysis.PDE.Dirichlet.Q)
    (g : C2Holder (F := ℝ) hΩK α) (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : K)
    (h : OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x = fderiv ℝ (fderiv ℝ f) x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots g) x = OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x := by
  change OAI.Analysis.Calculus.Quaternion.hessianMap slots (fun i j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x
    (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
  rw [h]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderUniformConstruct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.Analysis.PDE.Dirichlet

theorem latticePeriodic_of_value_eq {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (hK : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x ↦ x ∈ K))
    (u : C2Holder (F := F) hΩK α) (f : E → F)
    (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f) (hu : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value u x = f x) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u)) := by
  intro x l
  let y := e.symm ((e x).1 + (l : P), (e x).2)
  have hy : y ∈ K ↔ x ∈ K := Iff.of_eq (hK x l)
  by_cases hx : x ∈ K
  · change boundedZeroExtension _ y = boundedZeroExtension _ x
    rw [boundedZeroExtension_apply _ (hy.mpr hx), boundedZeroExtension_apply _ hx, hu, hu]
    exact hf x l
  · have hy' : y ∉ K := fun h ↦ hx (hy.mp h)
    change boundedZeroExtension _ y = boundedZeroExtension _ x
    simp only [boundedZeroExtension, OAI.Analysis.PDE.Dirichlet.zeroExtend, dite_eq_right hx, dite_eq_right hy']

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Moore
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.LinearAlgebra.Moore

variable {X : Type*} [MetricSpace X] {α : ℝ}

theorem contDiff_pfaffianField (hα : 0 ≤ α) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (pfaffianField (X := X) hα n) := by
  unfold pfaffianField
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (ContinuousLinearMap.mul ℝ ℂ ((2 ^ n * (n.factorial : ℂ))⁻¹))).contDiff.comp
  apply ContDiff.sum
  intro σ hσ
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (ContinuousLinearMap.mul ℝ ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ)))).contDiff.comp
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.contDiff_finiteProduct hα Finset.univ k (fun i ↦
    (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (skewEntryCLM n (σ (i, 0)) (σ (i, 1)))).contDiff)

theorem contDiff_mooreDetField (hα : 0 ≤ α) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreDetField (X := X) hα n) :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM Complex.reCLM).contDiff.comp (contDiff_pfaffianField hα n k)

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Operator_ClosedSubspace_Smooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness can be checked after the isometric inclusion of a complete linear
subspace.  Closedness enters through limits of difference quotients, not through
any assumed differentiability of a choice of inverse. -/

open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace OAI.Analysis.Normed.Operator.ClosedSubspace

universe u

variable {E F G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem hasFDerivAt_of_isometry (e : F →ₗᵢ[ℝ] G) {f : E → F}
    {L : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt (fun y ↦ e (f y)) (e.toContinuousLinearMap.comp L) x) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_tendsto] at h ⊢
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ← map_sub, LinearIsometry.norm_map] using h

theorem exists_hasFDerivAt_of_isometry [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F} {D : E →L[ℝ] G} {x : E}
    (h : HasFDerivAt (fun y ↦ e (f y)) D x) :
    ∃ L : E →L[ℝ] F, HasFDerivAt f L x ∧ e.toContinuousLinearMap.comp L = D := by
  have hclosed : IsClosed (Set.range e) := e.isometry.isClosedEmbedding.isClosed_range
  have hmem (v : E) : D v ∈ e.toLinearMap.range := by
    apply hclosed.mem_of_tendsto (h.lim v tendsto_norm_atTop_atTop)
    exact Filter.Eventually.of_forall fun t : ℝ ↦
      ⟨t • (f (x + t⁻¹ • v) - f x), by simp⟩
  let L : E →L[ℝ] F := e.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (D.codRestrict e.toLinearMap.range hmem)
  have heq : e.toContinuousLinearMap.comp L = D := by
    apply ContinuousLinearMap.ext
    intro v
    have hv := e.equivRange.apply_symm_apply ⟨D v, hmem v⟩
    exact congrArg Subtype.val hv
  exact ⟨L, hasFDerivAt_of_isometry e (heq.symm ▸ h), heq⟩

theorem contDiff_nat_of_isometry [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F} (n : ℕ)
    (h : ContDiff ℝ n (fun x ↦ e (f x))) : ContDiff ℝ n f := by
  induction n generalizing F G with
  | zero =>
    exact contDiff_zero.mpr (e.isometry.isEmbedding.continuous_iff.mpr h.continuous)
  | succ n ih =>
    obtain ⟨D, hD, hd⟩ := contDiff_succ_iff_hasFDerivAt.mp h
    choose L hL heq using fun x ↦ exists_hasFDerivAt_of_isometry e (hd x)
    apply contDiff_succ_iff_hasFDerivAt.mpr
    refine ⟨L, ?_, hL⟩
    apply ih (postcompIsometry e)
    simpa only [postcompIsometry_apply, heq] using hD

theorem contDiff_infty_of_isometry [CompleteSpace F]
    (e : F →ₗᵢ[ℝ] G) {f : E → F}
    (h : ContDiff ℝ ∞ (fun x ↦ e (f x))) : ContDiff ℝ ∞ f := by
  rw [contDiff_infty] at h ⊢
  exact fun n ↦ contDiff_nat_of_isometry e n (h n)

end OAI.Analysis.Normed.Operator.ClosedSubspace
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderQuaternionPeriodicity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

/-- The genuine continuous boundary Hessian, not a boundary derivative of
the zero extension, inherits the lattice periodicity of the potential. -/
theorem quaternionHessianField_latticePeriodic {n s : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    {Ω K : Set (CoordinateSpace n s)} {hΩK : Ω ⊆ K} {α : ℝ}
    {e : CoordinateSpace n s ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (slots : Fin s → Q) (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f))) :
    LatticePeriodic e b
      (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α slots f))) := by
  apply OAI.Analysis.Normed.Function.Holder.latticePeriodic_boundary_field hΩK hKΩ hΩper hKper (hf.quaternionHessian slots)
  intro x hx
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hx)]
  exact quaternionHessianField_eq hΩ hΩK α slots f hx

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderNonlinear
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m s : ℕ} {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Dirichlet.nonlinearC2NormedGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.nonlinearC2NormedSpace
local instance nonlinearC2Module_r16ccfd_1 : Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := inferInstance
local instance nonlinearC2BoundedSMul_r16ccfd_1 : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance nonlinearC2ContinuousSMul_r16ccfd_1 : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
theorem contDiff_mooreDirichletOperator (hα : 0 ≤ α) (e : Fin s → Q) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreDirichletOperator (hΩK := hΩK) hα e) :=
  (OAI.Analysis.Normed.Function.Holder.contDiff_mooreDetField hα m k).comp (quaternionHessianField hΩK α e).contDiff

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderPeriodicSmooth
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}

attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicC2NormedGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicC2NormedSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.periodicC2Module
local instance periodicC2BoundedSMul_r16ccfd_1 : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
local instance periodicC2ContinuousSMul_r16ccfd_1 : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul
omit [Fintype ι] in
/-- The actual periodic nonlinear operator is smooth into the closed periodic
Hölder space, not merely after forgetting periodicity. -/
theorem contDiff_periodicMooreDirichletOperator
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v))) :
    ContDiff ℝ ∞ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) := by
  apply OAI.Analysis.Normed.Operator.ClosedSubspace.contDiff_infty_of_isometry
    (OAI.Analysis.Normed.Function.Holder.latticeHolder (K := K) (α := α) e b).subtypeₗᵢ
  change ContDiff ℝ ∞ (fun u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace
    (hΩK := hΩK) (α := α) e b ↦ mooreDirichletOperator hα slots (v + u.val))
  let inclusion : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  have hin : ContDiff ℝ ∞ (fun u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace
      (hΩK := hΩK) (α := α) e b ↦ v + inclusion u) :=
    contDiff_const.add inclusion.contDiff
  exact (contDiff_mooreDirichletOperator hα slots ∞).comp hin

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_C2HolderHermitian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

/-- The boundary Hessian stored in the genuine C²,α space is Hermitian as
well: it is the continuous limit of the actual interior Hessian. -/
theorem quaternionHessianField_isHermitian {n s : ℕ}
    {Ω K : Set (CoordinateSpace n s)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω) (e : Fin s → Q)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (x : K) :
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α e f) x).IsHermitian := by
  let a := OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α e f)
  have hc := OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension a
  have hstar : Continuous (fun A : Matrix (Fin n) (Fin n) Q ↦ Aᴴ) := by fun_prop
  have hi : EqOn (fun y ↦ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension a y)ᴴ) (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension a) Ω := by
    intro y hy
    change (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension a y)ᴴ = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension a y
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply a (hΩK hy)]
    have hH := quaternionHessian_isHermitian e
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ f).contDiffAt (hΩ.mem_nhds hy))
    simpa only [a, quaternionHessianField_eq hΩ hΩK α e f hy, Matrix.IsHermitian] using hH
  have hk := hi.of_subset_closure (hstar.comp_continuousOn hc) hc hΩK hKΩ
  change (a x)ᴴ = a x
  simpa only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply a x.property] using hk x.property

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Coercivity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem quaternionForm_smul_vector {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r : ℝ) (g : Fin n → Quaternion ℝ) :
    quaternionForm C (r • g) = r ^ 2 • quaternionForm C g := by
  simp [quaternionForm, Pi.smul_apply, smul_smul, Finset.smul_sum, pow_two]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_NormalBounded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix ComplexOrder MatrixOrder Topology Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem continuous_quaternionForm_re {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) Q} {z : X → Fin n → Q}
    (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ (quaternionForm (A x) (z x)).re) := by
  apply Quaternion.continuous_re.comp
  unfold quaternionForm
  fun_prop

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_PositiveOpen
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.instCompleteSpaceLatticeDirichletSpaceOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceLatticeHolderSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

theorem isOpen_positive_compact_family {Z P : Type*} [TopologicalSpace Z]
    [TopologicalSpace P] [CompactSpace P] (q : Z → P → ℝ)
    (hq : Continuous (fun p : Z × P ↦ q p.1 p.2)) :
    IsOpen {z | ∀ p, 0 < q z p} := by
  classical
  have hc : IsClosed (Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le hq continuous_const)
  have he : {z | ∀ p, 0 < q z p} =
      (Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0})ᶜ := by
    ext z
    change (∀ p, 0 < q z p) ↔ ¬ z ∈ Prod.fst '' {p : Z × P | q p.1 p.2 ≤ 0}
    constructor
    · intro hz ⟨⟨z', p⟩, hp, heq⟩
      change z' = z at heq
      subst z'
      exact (not_le_of_gt (hz p)) hp
    · intro hz p
      apply lt_of_not_ge
      intro hp
      exact hz ⟨(z, p), hp, rfl⟩
  rw [he]
  exact hc.isOpen_compl

theorem complexify_posDef_iff_unit_sphere {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Q) (hA : A.IsHermitian) :
    (OAI.LinearAlgebra.Moore.complexify A).PosDef ↔
      ∀ z ∈ sphere (0 : Fin n → Q) 1, 0 < (quaternionForm A z).re := by
  rw [OAI.LinearAlgebra.Moore.complexify_posDef_iff hA]
  constructor
  · intro h z hz
    apply h z
    intro hzero
    simp [hzero] at hz
  · intro h z hz
    let u : Fin n → Q := ‖z‖⁻¹ • z
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hz]
    have hzu : ‖z‖ • u = z := by simp [u, smul_smul, norm_ne_zero_iff.mpr hz]
    have hpos : 0 < (quaternionForm A u).re := h u (by simpa [mem_sphere, dist_zero_right] using hu)
    have hs := congrArg (fun q : Q ↦ q.re) (quaternionForm_smul_vector A ‖z‖ u)
    rw [hzu] at hs
    change (quaternionForm A z).re = ‖z‖ ^ 2 * (quaternionForm A u).re at hs
    rw [hs]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hz) 2) hpos

/-- Strict quaternionic Hessian positivity is open in the actual C²,α
norm on every compact part of the closed domain. For periodic problems
the compact set can be chosen to be a fundamental cell. -/
theorem isOpen_positive_hessian_on_compact {n : ℕ}
    {Ω K S : Set (CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω) (hS : IsCompact S) (hSK : S ⊆ K) :
    IsOpen {f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α | ∀ x : S,
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f)
        ⟨x, hSK x.property⟩)).PosDef} := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (sphere (0 : Fin n → Q) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let J := (OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM (X := K) (F := Matrix (Fin n) (Fin n) Q) (α := α)).comp
    (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots)
  let q : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α → (S × sphere (0 : Fin n → Q) 1) → ℝ :=
    fun f p ↦ (quaternionForm (J f ⟨p.1, hSK p.1.property⟩) p.2).re
  have hq : Continuous (fun p : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α ×
      (S × sphere (0 : Fin n → Q) 1) ↦ q p.1 p.2) := by
    have hJ : Continuous (fun p : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α ×
        (S × sphere (0 : Fin n → Q) 1) ↦ J p.1 ⟨p.2.1, hSK p.2.1.property⟩) :=
      continuous_eval.comp ((J.continuous.comp continuous_fst).prodMk (by fun_prop))
    exact continuous_quaternionForm_re hJ (by fun_prop)
  have hopen := isOpen_positive_compact_family q hq
  have he : {f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α | ∀ x : S,
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f)
        ⟨x, hSK x.property⟩)).PosDef} = {f | ∀ p, 0 < q f p} := by
    ext f
    constructor
    · intro hf p
      exact (complexify_posDef_iff_unit_sphere _
        (quaternionHessianField_isHermitian hΩ hKΩ OAI.Analysis.Calculus.Quaternion.fourSlots f _)).mp (hf p.1)
          p.2 p.2.property
    · intro hf x
      apply (complexify_posDef_iff_unit_sphere _
        (quaternionHessianField_isHermitian hΩ hKΩ OAI.Analysis.Calculus.Quaternion.fourSlots f _)).mpr
      intro z hz
      exact hf (x, ⟨z, hz⟩)
  rw [he]
  exact hopen

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_PositiveLattice
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω : Set (CoordinateSpace n 4)} {r : CoordinateSpace n 4 → ℝ}
  {hΩK : Ω ⊆ {x | r x ≤ 0}} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P} {C : Set V}

/-- Positivity on the compact lattice cell is equivalent to positivity
on the entire closed periodic domain, including its physical boundary. -/
theorem positive_hessian_iff_latticeCell
    (hΩ : IsOpen Ω) (hKΩ : {x | r x ≤ 0} ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hrper : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (f : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hf : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value f))) :
    (∀ x : {x | r x ≤ 0},
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f) x)).PosDef) ↔
    (∀ x : latticeSublevelCell e b C r,
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots f)
        ⟨x, x.property.2⟩)).PosDef) := by
  constructor
  · exact fun h x ↦ h ⟨x, x.property.2⟩
  · intro h x
    let y := latticeRepresentative e b x
    have hy : y ∈ latticeSublevelCell e b C r :=
      latticeRepresentative_mem_sublevelCell e b hrper hbounded x.property
    have heq := (quaternionHessianField_latticePeriodic hΩ hKΩ hΩper
      (hrper.comp (fun t ↦ t ≤ 0)) OAI.Analysis.Calculus.Quaternion.fourSlots f hf).representative x
    change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension _ y =
      OAI.Analysis.Normed.Function.Holder.boundedZeroExtension _ (x : CoordinateSpace n 4) at heq
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ hy.2, OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property] at heq
    rw [← heq]
    exact h ⟨y, hy⟩

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Boundary_Invertibility
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

section General
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Invertibility persists near the smooth base in the Banach topology.
No spatial smoothness of nearby points is involved. -/
theorem isOpen_derivative_invertible {F : X → Y} (hF : ContDiff ℝ 2 F) :
    IsOpen {x | (fderiv ℝ F x).IsInvertible} := by
  exact (show IsOpen {T : X →L[ℝ] Y | T.IsInvertible} from ContinuousLinearEquiv.isOpen).preimage
    (hF.fderiv_right (m := 0) (by norm_num)).continuous

theorem eventually_derivative_invertible {F : X → Y} (hF : ContDiff ℝ 2 F)
    {x : X} (hx : (fderiv ℝ F x).IsInvertible) :
    ∀ᶠ y in 𝓝 x, (fderiv ℝ F y).IsInvertible :=
  (isOpen_derivative_invertible hF).eventually_mem hx

theorem inverse_branch_eventually_invertible {F : X → Y} (hF : ContDiff ℝ 2 F)
    {x : X} (hx : (fderiv ℝ F x).IsInvertible) {G : Y → X}
    (hG : ContinuousAt G (F x)) (hGx : G (F x) = x)
    (hr : ∀ᶠ y in 𝓝 (F x), F (G y) = y) :
    ∀ᶠ y in 𝓝 (F x), F (G y) = y ∧ (fderiv ℝ F (G y)).IsInvertible := by
  have ht : Tendsto G (𝓝 (F x)) (𝓝 x) := by
    simpa only [ContinuousAt,hGx] using hG
  exact hr.and (ht.eventually (eventually_derivative_invertible hF hx))

theorem smooth_localInverse_with_invertible_derivative
    {F : X → Y} (hF : ContDiff ℝ ∞ F) (x : X) (L : X ≃L[ℝ] Y)
    (hL : fderiv ℝ F x = L.toContinuousLinearMap) :
    ∃ G : Y → X, ContDiffAt ℝ ∞ G (F x) ∧ G (F x) = x ∧
      (∀ᶠ y in 𝓝 (F x), F (G y) = y ∧ (fderiv ℝ F (G y)).IsInvertible) ∧
      (∀ᶠ z in 𝓝 x, G (F z) = z) := by
  have hd : HasFDerivAt F L.toContinuousLinearMap x := by
    rw [← hL]
    exact (hF.differentiable (by simp) x).hasFDerivAt
  have hs := hF.contDiffAt.hasStrictFDerivAt' hd (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  let G := hF.contDiffAt.localInverse hd (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hG : ContDiffAt ℝ ∞ G (F x) := hF.contDiffAt.to_localInverse hd (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hGx : G (F x) = x := hF.contDiffAt.localInverse_apply_image hd (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hi : (fderiv ℝ F x).IsInvertible := by
    rw [hL]
    exact ⟨L,rfl⟩
  exact ⟨G,hG,hGx,inverse_branch_eventually_invertible (hF.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    hi hG.continuousAt hGx hs.eventually_right_inverse,hs.eventually_left_inverse⟩

end General

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Data
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup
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
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_SmoothJet
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

attribute [local instance] OAI.Analysis.PDE.Dirichlet.jetFirstNormedGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.jetFirstNormedSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.jetSecondNormedGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.jetSecondNormedSpace
/-- A global periodic C³ function determines an actual closed-domain
C²,α Banach jet. All bounds are derived, not supplied as assumptions. -/
theorem exists_periodic_C2Holder_jet
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (hup : LatticePeriodic e b u)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) ∧
      LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)) := by
  have hD : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hD₂ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hD.fderiv_right (by norm_num)
  obtain ⟨M₀,hM₀,hm₀⟩ := exists_lattice_norm_bound e b hK hr hrp hbounded hu.continuous.continuousOn hup
  obtain ⟨M₁,hM₁,hm₁⟩ := exists_lattice_norm_bound e b hK hr hrp hbounded hD.continuous.continuousOn hup.fderiv
  obtain ⟨M₂,hM₂,hm₂,hh⟩ := periodic_smooth_jet_holder_bound e b hK hr hrp hbounded
    (fderiv ℝ (fderiv ℝ u)) hD₂ hup.fderiv.fderiv hα hα1
  let v := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff (isOpen_lt hr continuous_const) hΩD hα u
    (hu.of_le (by norm_num)) hm₀ hm₁ hm₂ hh
  have hv (x : {x | r x ≤ 0}) : OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x := rfl
  refine ⟨v,M₀+M₁+M₂,by positivity,?_,hv,fun _ ↦ rfl,fun _ ↦ rfl,?_⟩
  · apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (by positivity)
    · intro x
      exact (hm₀ x x.property).trans (by linarith)
    · intro x
      exact (hm₁ x x.property).trans (by linarith)
    · intro x
      exact (hm₂ x x.property).trans (by linarith)
    · intro x y
      exact (hh x x.property y y.property).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α))
  · exact OAI.Analysis.Normed.Function.Holder.latticePeriodic_of_value_eq (hrp.comp (fun t ↦ t ≤ 0)) v u hup hv

/-- Zero values on the actual level-set boundary place this genuine jet
in the closed periodic Dirichlet subspace. -/
theorem exists_periodic_dirichlet_C2Holder_jet
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (hup : LatticePeriodic e b u)
    (hu0 : ∀ x, r x = 0 → u x = 0)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ∃ C : ℝ, 0 < C ∧ ‖v‖ ≤ C ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v x = u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative v x = fderiv ℝ u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v x = fderiv ℝ (fderiv ℝ u) x) ∧
      v ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e b := by
  obtain ⟨v,C,hC,hv,hv₀,hv₁,hv₂,hvp⟩ := exists_periodic_C2Holder_jet e b hK hr hrp hbounded
    (hΩD := hΩD) u hu hup hα hα1
  refine ⟨v,C,hC,hv,hv₀,hv₁,hv₂,?_,hvp⟩
  intro x hx
  rw [hv₀]
  exact hu0 x (le_antisymm x.property (not_lt.mp hx))

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Moore_Equiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ P] in
/-- An actual continuous linear inverse for the periodic derivative. Its
existence is derived from the rough-data solver and maximum principle, not
assumed as an anonymous inverse in the continuity method. -/
theorem exists_periodicMooreDirichlet_derivative_equiv_of_uniform_schauder
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1)
    (hschauder : UniformPeriodicMooreSchauderEstimate e lat hΩD α)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hH : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :
    ∃ L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
        OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      fderiv ℝ (periodicMooreDirichletOperator
        (isOpen_lt hr.continuous continuous_const) hclosure
        (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u =
          L.toContinuousLinearMap := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr.continuous continuous_const⟩
  let X := OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat
  let Y := OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat
  let T : X →L[ℝ] Y := fderiv ℝ (periodicMooreDirichletOperator
    (isOpen_lt hr.continuous continuous_const) hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u
  have hbij : Function.Bijective T :=
    fderiv_periodicMooreDirichletOperator_bijective_of_uniform_schauder
      hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1 hschauder ψ hψ hψp hψpos v hv u hH
  let L : X ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective
    (E := X) (F := Y) (σ := RingHom.id ℝ) (σ' := RingHom.id ℝ) T
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  refine ⟨L, ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_UnconditionalLinear
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ P] in
/-- The actual derivative of the nonlinear periodic Moore map is a Banach
isomorphism at a positive C³ potential. No inverse or estimate is assumed. -/
theorem exists_periodicMooreDirichlet_derivative_equiv_unconditional
    (hn : 1 ≤ n) (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (ψ : CoordinateSpace n 4 → ℝ) (hψ : ContDiff ℝ 3 ψ) (hψp : LatticePeriodic e lat ψ)
    (hψpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hH : ∀ x : {x | r x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) :
    ∃ L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
        OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      fderiv ℝ (periodicMooreDirichletOperator
        (isOpen_lt hr.continuous continuous_const) hclosure
        (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u =
          L.toContinuousLinearMap := by
  exact exists_periodicMooreDirichlet_derivative_equiv_of_uniform_schauder
    hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1.le
    (uniform_periodic_moore_schauder hn e lat hK r (hr.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      hrp hbounded hreg hα hα1) ψ hψ hψp hψpos v hv u hH

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Continuity_Inverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

theorem smooth_invertible_image_mem_nhds
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} (hF : ContDiff ℝ ∞ F) (u : X) (L : X ≃L[ℝ] Y)
    (hL : fderiv ℝ F u = L.toContinuousLinearMap)
    {O : Set X} (hO : IsOpen O) (hu : u ∈ O) :
    ∀ᶠ f in 𝓝 (F u), ∃ w ∈ O, F w = f ∧ (fderiv ℝ F w).IsInvertible := by
  obtain ⟨G,hG,hGu,hbranch,_⟩ := smooth_localInverse_with_invertible_derivative hF u L hL
  have hGt : Tendsto G (𝓝 (F u)) (𝓝 u) := by
    simpa only [ContinuousAt,hGu] using hG.continuousAt
  filter_upwards [hbranch,hGt.eventually (hO.mem_nhds hu)] with f hf hp
  exact ⟨G f,hp,hf⟩

private theorem continuousAdd_of_normed (X : Type*) [NormedAddCommGroup X] :
    ContinuousAdd X := inferInstance

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4
attribute [local instance] OAI.Analysis.PDE.Dirichlet.continuityInverseFirstGroup
local instance continuityInverseFirstSpace_r16ccfd_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance continuityInverseSecondGroup_r16ccfd_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance continuityInverseSecondSpace_r16ccfd_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.continuityInverseC2Group
attribute [local instance] OAI.Analysis.PDE.Dirichlet.continuityInverseC2Space
local instance continuityInverseC2Module_r16ccfd_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance continuityInverseC2Bounded_r16ccfd_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := NormedSpace.toIsBoundedSMul
local instance continuityInverseC2Continuous_r16ccfd_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := IsBoundedSMul.continuousSMul
local instance continuityInverseC2Add {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    ContinuousAdd (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := continuousAdd_of_normed _

/-- One local inverse branch simultaneously preserves positivity and
invertibility of the derivative at its possibly rough solutions. -/
theorem periodicMooreDirichlet_positive_invertible_continuation
    {Ω : Set E} {r : E → ℝ} {hΩD : Ω ⊆ {x | r x ≤ 0}} {α : ℝ}
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V}
    (hΩ : IsOpen Ω) (hclosure : {x | r x ≤ 0} ⊆ closure Ω)
    (hΩp : LatticePeriodic e lat (fun x => x ∈ Ω))
    (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hK : IsCompact K) (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hvp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat)
    (hpos : ∀ x : {x | r x ≤ 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v+u.val)) x)).PosDef)
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure hΩp
      (hrp.comp (fun t => t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hvp) u = L.toContinuousLinearMap) :
    PositiveInvertibleMooreNeighborhood e lat hΩ hclosure hΩp
      (hrp.comp (fun t => t ≤ 0)) hα v hvp u := by
  let : Fact (IsOpen Ω) := ⟨hΩ⟩
  let F := periodicMooreDirichletOperator hΩ hclosure hΩp
    (hrp.comp (fun t => t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hvp
  let O : Set (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat) :=
    {w | ∀ x : latticeSublevelCell e lat K r, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (v+w.val)) ⟨x,x.property.2⟩)).PosDef}
  have hO : IsOpen O := (isOpen_positive_hessian_on_compact
    (hΩK := hΩD) (α := α) hΩ hclosure
    (isCompact_latticeSublevelCell e lat hK hr) inter_subset_right).preimage
      (continuous_const.add continuous_subtype_val)
  have huO : u ∈ O := fun x => hpos ⟨x,x.property.2⟩
  have hF : ContDiff ℝ ∞ F := contDiff_periodicMooreDirichletOperator
    hΩ hclosure hΩp (hrp.comp (fun t => t ≤ 0)) hα OAI.Analysis.Calculus.Quaternion.fourSlots v hvp
  have he := smooth_invertible_image_mem_nhds hF u L hL hO huO
  filter_upwards [he] with f hf
  obtain ⟨w,hp,hf⟩ := hf
  refine ⟨w,?_,hf⟩
  apply (positive_hessian_iff_latticeCell hΩ hclosure hΩp hrp hbounded (v+w.val) ?_).mpr hp
  change LatticePeriodic e lat
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v+OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val))
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_add]
  exact hvp.add w.property.2

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SublevelClosure
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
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

theorem quaternionHessian_posSemidef_on_regular_sublevel {n : ℕ}
    {r ψ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 1 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0) (hψ : ContDiff ℝ 2 ψ)
    (hpos : ∀ x ∈ interior {x | r x ≤ 0}, (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) :
    ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosSemidef := by
  intro x hx
  apply (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt)).mpr
  intro z
  have hc : Continuous (fun y ↦ (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) z).re) :=
    continuous_quaternionForm_re (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ) continuous_const
  have hsub : interior {y | r y ≤ 0} ⊆
      {y | 0 ≤ (quaternionForm (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) z).re} := by
    intro y hy
    exact (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt)).mp
      (hpos y hy).posSemidef z
  exact closure_minimal hsub (isClosed_le continuous_const hc)
    (sublevel_subset_closure_interior hr hreg hx)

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
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Closed_Admissible
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

/-- Positivity propagates to the physical boundary from the actual equation
and positive continuous right hand side. -/
theorem quaternionHessian_posDef_on_regular_sublevel {n : ℕ}
    {r ψ F : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hF : Continuous F)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    (hpos : ∀ x, r x < 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x < 0 → OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) :
    ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef := by
  have hpsd := quaternionHessian_posSemidef_on_regular_sublevel hr hreg hψ
    (fun x hx ↦ hpos x (neg_of_mem_interior_regular_sublevel hreg hx))
  have hclosed := equality_on_regular_sublevel_of_interior hr hreg
    (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots hψ) hF
    (fun x hx ↦ heq x (neg_of_mem_interior_regular_sublevel hreg hx))
  intro x hx
  apply complexify_posDef_of_posSemidef_mooreDet_pos _ (hpsd x hx)
  rw [hclosed x hx]
  exact hFpos x hx

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Tangential
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem second_fderiv_add {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) : fderiv ℝ (fderiv ℝ (fun y ↦ f y + g y)) x =
      fderiv ℝ (fderiv ℝ f) x + fderiv ℝ (fderiv ℝ g) x := by
  have heq : fderiv ℝ (fun y ↦ f y + g y) = fun y ↦ fderiv ℝ f y + fderiv ℝ g y := by
    funext y
    exact fderiv_add (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)
  rw [heq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_DensityPath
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

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem densityPath_pos {F₀ F₁ : E → ℝ} {x : E} {t : ℝ}
    (h₀ : 0 < F₀ x) (h₁ : 0 < F₁ x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < densityPath F₀ F₁ t x := by
  dsimp [densityPath]
  by_cases h : t = 1
  · simpa [h] using h₁
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 h)) h₀) (mul_nonneg ht.1 h₁.le)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Continuity_Base
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4

local instance continuityBaseFirstGroup_r16ccfd_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance continuityBaseFirstSpace_r16ccfd_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance continuityBaseSecondGroup_r16ccfd_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance continuityBaseSecondSpace_r16ccfd_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
theorem SmoothPathSolution.closed_equation
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : E → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 2 B₀) (hF₀ : Continuous F₀) (hF₁ : Continuous F₁) :
    ∀ x, r x ≤ 0 → OAI.LinearAlgebra.Moore.mooreDet n
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x) = densityPath F₀ F₁ s.t x := by
  apply equality_on_regular_sublevel_of_interior hr hreg
    (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots (hB₀.add (s.smooth.of_le (by norm_num))))
    ((continuous_const.mul hF₀).add (continuous_const.mul hF₁))
  intro x hx
  exact s.equation x (neg_of_mem_interior_regular_sublevel hreg hx)

theorem SmoothPathSolution.closed_positive
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : E → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 2 B₀) (hF₀ : Continuous F₀) (hF₁ : Continuous F₁)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x) :
    ∀ x, r x ≤ 0 →
      (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)).PosDef :=
  quaternionHessian_posDef_on_regular_sublevel hr hreg
    (hB₀.add (s.smooth.of_le (by norm_num)))
    ((continuous_const.mul hF₀).add (continuous_const.mul hF₁))
    (fun x hx => densityPath_pos (hpos₀ x hx) (hpos₁ x hx) s.parameter) s.positive s.equation

theorem SmoothPathSolution.exists_banach_base
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hB₀ : ContDiff ℝ 2 B₀) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (B : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hB₂ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e lat,
      IsPathBanachBase e lat B s u := by
  obtain ⟨U,_,_,_,_,_,hU₂,hU⟩ := exists_periodic_dirichlet_C2Holder_jet e lat hK hr hrp hbounded
    s.u (s.smooth.of_le (by norm_num)) s.periodic s.zero hα hα1
  refine ⟨⟨U,hU⟩,?_⟩
  intro x
  apply quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (B+U) _ x
  change OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x+OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = _
  rw [hB₂,hU₂]
  exact (second_fderiv_add hB₀ (s.smooth.of_le (by norm_num)) x).symm

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_HigherJet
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
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Continuity_Density
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

private theorem continuityDensityAdd (X : Type*) [NormedAddCommGroup X] :
    ContinuousAdd X := inferInstance
private theorem continuityDensitySMul (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ContinuousSMul ℝ X := inferInstance

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

local instance densityLatticeAdd {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} :
    ContinuousAdd (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) :=
  continuityDensityAdd (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
local instance densityLatticeSMul {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P} :
    ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) :=
  continuityDensitySMul (OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)

theorem exists_lattice_holder_field
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (hfp : LatticePeriodic e lat f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ T : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value T.val x = f x := by
  obtain ⟨T,hT⟩ := exists_periodic_holder_field e lat hK hr hrp hbounded f hf hfp hα hα1
  refine ⟨⟨T,?_⟩,hT⟩
  intro x l
  let y := e.symm ((e x).1+(l : P),(e x).2)
  have hy : r y = r x := hrp x l
  by_cases hx : r x ≤ 0
  · have hy' : r y ≤ 0 := hy ▸ hx
    change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) y = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T) x
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)
      (show y ∈ {x | r x ≤ 0} from hy'),OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)
      (show x ∈ {x | r x ≤ 0} from hx),hT,hT]
    exact hfp x l
  · have hy' : ¬ r y ≤ 0 := hy ▸ hx
    change OAI.Analysis.Normed.Function.Holder.boundedZeroExtension _ y = OAI.Analysis.Normed.Function.Holder.boundedZeroExtension _ x
    simp only [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension,zeroExtend,Set.mem_ofPred_eq,dite_eq_right hx,dite_eq_right hy']

omit [ProperSpace E] [Fintype ι] in
theorem continuous_densityPathLattice {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    (F₀ F₁ : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat) :
    Continuous (densityPathLattice F₀ F₁) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

omit [ProperSpace E] [Fintype ι] in
theorem densityPathLattice_value {D : Set E} {α : ℝ}
    {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    (F₀ F₁ : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := D) (α := α) e lat)
    {f₀ f₁ : E → ℝ} (h₀ : ∀ x : D, OAI.Analysis.Normed.Function.Holder.HolderMap.value F₀.val x = f₀ x)
    (h₁ : ∀ x : D, OAI.Analysis.Normed.Function.Holder.HolderMap.value F₁.val x = f₁ x) (t : ℝ) (x : D) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (densityPathLattice F₀ F₁ t).val x = densityPath f₀ f₁ t x := by
  change (1-t)*OAI.Analysis.Normed.Function.Holder.HolderMap.value F₀.val x+t*OAI.Analysis.Normed.Function.Holder.HolderMap.value F₁.val x = _
  rw [h₀,h₁]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Continuity_Step
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.LinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
local notation "E" => CoordinateSpace n 4

local instance continuityStepFirstGroup_r16ccfd_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance continuityStepFirstSpace_r16ccfd_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance continuityStepSecondGroup_r16ccfd_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance continuityStepSecondSpace_r16ccfd_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
attribute [local instance] OAI.Analysis.PDE.Dirichlet.continuityStepC2Group
local instance continuityStepC2Space_r16ccfd_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
local instance continuityStepC2Module_r16ccfd_1 {Ω D : Set E} (hΩD : Ω ⊆ D) (α : ℝ) :
    Module ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α) := inferInstance
theorem SmoothPathSolution.rough_continuation_oai
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
    (hn : 1 ≤ n) (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : E → ℝ} {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 1 F₀) (hF₁ : ContDiff ℝ 1 F₁)
    (hrp : LatticePeriodic e lat r) (hB₀p : LatticePeriodic e lat B₀)
    (hF₀p : LatticePeriodic e lat F₀) (hF₁p : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.LinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hα : 0 < α) (hα1 : α < 1) (B : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α)
    (hBp : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B)))
    (hB₂ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁) :
    ∀ᶠ t in 𝓝 s.t, ∃ u, IsRoughPathPoint e lat hΩ hclosure hrp hα.le B hBp F₀ F₁ t u := by
  obtain ⟨u,hu⟩ := s.exists_banach_base e lat hK hr.continuous hrp hbounded
    (hB₀.of_le (by norm_num)) hα.le hα1.le B hB₂
  have hψ : ContDiff ℝ 3 (fun y => B₀ y+s.u y) := (hB₀.add s.smooth).of_le (by norm_num)
  have hp := s.closed_positive (hr.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hreg (hB₀.of_le (by norm_num))
    hF₀.continuous hF₁.continuous hpos₀ hpos₁
  obtain ⟨L,hL⟩ := exists_periodicMooreDirichlet_derivative_equiv_unconditional
    (hΩD := hΩD) hn e lat hK hr hrp hbounded hreg hrpos hclosure hα hα1
    (fun y => B₀ y+s.u y) hψ (hB₀p.add s.periodic) hp B hBp u hu
  have hpu : ∀ x : {x | r x ≤ 0}, (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (quaternionHessianField hΩD α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x)).PosDef := by
    intro x
    rw [hu x]
    exact hp x x.property
  have he := periodicMooreDirichlet_positive_invertible_continuation
    e lat hΩ hclosure (hrp.comp (fun t => t < 0)) hr.continuous hrp hK hbounded hα.le B hBp u hpu L hL
  obtain ⟨f₀,hf₀⟩ := exists_lattice_holder_field e lat hK hr.continuous hrp hbounded F₀ hF₀ hF₀p hα.le hα1.le
  obtain ⟨f₁,hf₁⟩ := exists_lattice_holder_field e lat hK hr.continuous hrp hbounded F₁ hF₁ hF₁p hα.le hα1.le
  let F := periodicMooreDirichletOperator hΩ hclosure (hrp.comp (fun t => t < 0))
    (hrp.comp (fun t => t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots B hBp
  have hFu : F u = densityPathLattice f₀ f₁ s.t := by
    apply Subtype.ext
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDirichletOperator hα.le OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x = _
    rw [mooreDirichletOperator,OAI.Analysis.Normed.Function.Holder.value_mooreDetField,hu x,densityPathLattice_value f₀ f₁ hf₀ hf₁]
    exact s.closed_equation (hr.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hreg (hB₀.of_le (by norm_num))
      hF₀.continuous hF₁.continuous x x.property
  have ht : Tendsto (densityPathLattice f₀ f₁) (𝓝 s.t) (𝓝 (F u)) := by
    rw [hFu]
    exact (continuous_densityPathLattice f₀ f₁).tendsto s.t
  filter_upwards [ht.eventually he] with t ht
  obtain ⟨w,hwp,hwF,hwi⟩ := ht
  refine ⟨w,hwp,?_,hwi⟩
  intro x
  have hx := congrArg (fun f => OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x) hwF
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDirichletOperator hα.le OAI.Analysis.Calculus.Quaternion.fourSlots (B+w.val)) x = _ at hx
  rw [mooreDirichletOperator,OAI.Analysis.Normed.Function.Holder.value_mooreDetField] at hx
  exact hx.trans (densityPathLattice_value f₀ f₁ hf₀ hf₁ t x)

end OAI.Analysis.PDE.Dirichlet
end
end

theorem solution.{u_1, u_2, u_3} : type_of% @OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.rough_continuation_oai.{u_1, u_2, u_3} := @OAI.Analysis.PDE.Dirichlet.SmoothPathSolution.rough_continuation_oai.{u_1, u_2, u_3}
