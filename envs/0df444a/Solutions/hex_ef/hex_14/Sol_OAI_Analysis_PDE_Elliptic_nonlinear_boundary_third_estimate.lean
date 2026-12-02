-- Prove2me | solution 1 for OAI.Analysis.PDE.Elliptic.nonlinear_boundary_third_estimate
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T15:18:44.730603+00:00
-- url     : https://prove2.me/submissions/63ae1e9c-6357-4521-9880-bb84c0c07138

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
import Theorems.hex_cc.hex_21.Thm_OAI_Analysis_PDE_Elliptic_uniform_boundary_third_schauder

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_ThirdDerivatives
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
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Derivative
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

theorem hasDerivAt_directional_path {f : E → F} (hf : Differentiable ℝ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (directionalDerivative f v (x + t • v)) t := by
  have hl : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using (((hasDerivAt_id t).smul_const v).const_add x)
  exact (hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t hl

end Directional

theorem realHessian_eq_directional {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n s) (i j : Fin n × Fin s) :
    realHessian f x i j = directionalDerivative
      (directionalDerivative f (coordinateVector j)) (coordinateVector i) x :=
  (directionalDerivative_twice hf _ _ _).symm

theorem hasDerivAt_realHessian_path {n s : ℕ} {f : CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n s) (t : ℝ) (i j : Fin n × Fin s) :
    HasDerivAt (fun a : ℝ ↦ realHessian f (x + a • v) i j)
      (realHessian (directionalDerivative f v) (x + t • v) i j) t := by
  have hj : ContDiff ℝ 2 (directionalDerivative f (coordinateVector j)) :=
    contDiff_directionalDerivative hf (by norm_num) _
  have hji : ContDiff ℝ 1 (directionalDerivative (directionalDerivative f (coordinateVector j)) (coordinateVector i)) :=
    contDiff_directionalDerivative hj (by norm_num) _
  have hpath := hasDerivAt_directional_path (hji.differentiable (by norm_num)) x v t
  rw [directionalDerivative_triple_comm hf] at hpath
  have hv : ContDiff ℝ 2 (directionalDerivative f v) := contDiff_directionalDerivative hf (by norm_num) v
  simpa only [realHessian_eq_directional (hf.of_le (by norm_num)), realHessian_eq_directional hv] using hpath

theorem hasDerivAt_quaternionHessian_path {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n s)
    (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun a : ℝ ↦ quaternionHessian e f (x + a • v) i j)
      (quaternionHessian e (directionalDerivative f v) (x + t • v) i j) t := by
  unfold quaternionHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  convert HasDerivAt.sum
    (u := Finset.univ) (fun α _ ↦ HasDerivAt.sum (u := Finset.univ)
      (fun β _ ↦ (hasDerivAt_realHessian_path hf x v t (i, α) (j, β)).smul_const (e α * star (e β)))) using 1
  all_goals try with_reducible_and_instances rfl
  funext a
  simp only [Finset.sum_apply]

theorem hasDerivAt_mooreHessian_path {n : ℕ} {f : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) (x v : CoordinateSpace n 4) (t : ℝ) :
    HasDerivAt (fun a : ℝ ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f (x + a • v)))
      (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) (directionalDerivative f v) (x + t • v)) t :=
  OAI.LinearAlgebra.Moore.hasDerivAt_mooreDet_path n _ _ t (hasDerivAt_quaternionHessian_path OAI.Analysis.Calculus.Quaternion.fourSlots hf x v t)

/-- Differentiating an actual local Monge–Ampère equation gives its actual
linearized equation, including commutation of the third derivatives. -/
theorem mooreLinearization_directional_eq {n : ℕ} {f F : CoordinateSpace n 4 → ℝ}
    (hf : ContDiff ℝ 3 f) {x : CoordinateSpace n 4} (v : CoordinateSpace n 4)
    (hF : DifferentiableAt ℝ F x)
    (heq : (fun y ↦ OAI.LinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f y)) =ᶠ[𝓝 x] F) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots f) (directionalDerivative f v) x =
      directionalDerivative F v x := by
  have hc : Continuous (fun a : ℝ ↦ x + a • v) := by fun_prop
  have ht : Tendsto (fun a : ℝ ↦ x + a • v) (𝓝 0) (𝓝 x) := by
    simpa using hc.tendsto 0
  have hD := (hasDerivAt_mooreHessian_path hf x v 0).congr_of_eventuallyEq (heq.comp_tendsto ht).symm
  have hFx : DifferentiableAt ℝ F (x + (0 : ℝ) • v) := by simpa using hF
  have hl : HasDerivAt (fun a : ℝ ↦ x + a • v) v 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hFD := hFx.hasFDerivAt.comp_hasDerivAt 0 hl
  simpa only [zero_smul, add_zero, directionalDerivative] using hD.unique hFD

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_AffineField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

section Calculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiff_affineDerivative {f : E → ℝ} {m n : WithTop ENat}
    (hf : ContDiff ℝ n f) (hmn : m + 1 ≤ n) (e : E) (A : E →L[ℝ] E) :
    ContDiff ℝ m (affineDerivative f e A) :=
  (hf.fderiv_right hmn).clm_apply (contDiff_const.add A.contDiff)

theorem directionalDerivative_affineDerivative {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) (e : E) (A : E →L[ℝ] E) (v x : E) :
    directionalDerivative (affineDerivative f e A) v x =
      fderiv ℝ f x (A v) + (fderiv ℝ (fderiv ℝ f) x v) (e + A x) := by
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  unfold directionalDerivative affineDerivative
  rw [fderiv_clm_apply (hD x) (hX x)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

/-- The exact second-derivative commutator for a local affine vector field.
This is the calculus input to the rigid-motion mixed boundary estimate. -/
theorem hessian_affineDerivative {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e : E) (A : E →L[ℝ] E) (v w x : E) :
    (fderiv ℝ (fderiv ℝ (affineDerivative f e A)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) (e + A x) +
        (fderiv ℝ (fderiv ℝ f) x v) (A w) +
        (fderiv ℝ (fderiv ℝ f) x w) (A v) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hXf : ContDiff ℝ 2 (affineDerivative f e A) := contDiff_affineDerivative hf (by norm_num) e A
  have hD1 := (hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)
  have hD2 := ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
    (m := 1) (by norm_num)).differentiable (by norm_num)
  have hP : Differentiable ℝ (fun y ↦ fderiv ℝ (fderiv ℝ f) y w) :=
    hD2.clm_apply (differentiable_const w)
  have hQ : Differentiable ℝ (fun y ↦ fderiv ℝ f y (A w)) :=
    hD1.clm_apply (differentiable_const (A w))
  have hX : Differentiable ℝ (fun y : E ↦ e + A y) := (differentiable_const e).add A.differentiable
  have hfirst : directionalDerivative (affineDerivative f e A) w =
      fun y ↦ fderiv ℝ f y (A w) + (fderiv ℝ (fderiv ℝ f) y w) (e + A y) := by
    funext y
    exact directionalDerivative_affineDerivative hf2 e A w y
  rw [← directionalDerivative_twice hXf v w x, hfirst]
  unfold directionalDerivative
  have hadd : fderiv ℝ (fun y ↦ fderiv ℝ f y (A w) +
      (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (A w)) x +
        fderiv ℝ (fun y ↦ (fderiv ℝ (fderiv ℝ f) y w) (e + A y)) x :=
    ((hQ x).hasFDerivAt.add ((hP x).clm_apply (hX x)).hasFDerivAt).fderiv
  rw [hadd,
    fderiv_clm_apply (hD1 x) (differentiableAt_const (A w)),
    fderiv_clm_apply (hP x) (hX x),
    fderiv_clm_apply (hD2 x) (differentiableAt_const w)]
  simp only [fderiv_const_add, ContinuousLinearMap.fderiv,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply]
  simp [add_comm, add_left_comm]

/-- Constant-direction differentiation is the zero-linear-part case. -/
theorem hessian_directionalDerivative {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    (e v w x : E) :
    (fderiv ℝ (fderiv ℝ (directionalDerivative f e)) x v) w =
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v w) e := by
  have heq : affineDerivative f e 0 = directionalDerivative f e := by
    funext y
    simp [affineDerivative, directionalDerivative]
  have h := hessian_affineDerivative hf e 0 v w x
  rw [heq] at h
  simpa using h

end Calculus
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderBanach
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderRegularity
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
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ContinuousJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Boundary differentiation of continuous jets.  Derivatives on the closed
domain are derived from their interior limits, not postulated separately. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuous_jet_hasFDerivWithinAt {S : Set E} (hS : IsOpen S) (hconv : Convex ℝ S)
    {f : E → F} {D : E → E →L[ℝ] F}
    (hf : ContinuousOn f (closure S)) (hD : ContinuousOn D (closure S))
    (hd : ∀ y ∈ S, HasFDerivAt f (D y) y) {x : E} (hx : x ∈ closure S) :
    HasFDerivWithinAt f (D x) (closure S) x := by
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt) hconv hS
    (fun y hy => (hf y hy).mono subset_closure)
  apply ((hD x hx).mono subset_closure).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hd y hy).fderiv.symm

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_ChartJets
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The first and second stored jets are genuinely Hölder on a closed
half-chart.  The first-jet bound is derived from the second jet by the
mean-value theorem up to the boundary, not assumed as additional data. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.chartJetFirstGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.chartJetFirstSpace
theorem norm_secondDerivative_le (U : C2Holder (F := F) hΩK α) :
    ‖C2Holder.secondDerivative U‖ ≤ ‖U‖ :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.value_norm_le _).trans ((le_max_right _ _).trans (le_max_right _ _))

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.chartJetSecondGroup
set_option maxHeartbeats 2000000 in
theorem hasFDerivWithinAt_chart_first (U : C2Holder (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {x : E} (hx : x ∈ closure S) :
    HasFDerivWithinAt (fun y => boundedZeroExtension (C2Holder.firstDerivative U) (G y))
      ((boundedZeroExtension (C2Holder.secondDerivative U) (G x)).comp (fderiv ℝ G x))
      (closure S) x := by
  apply OAI.Analysis.PDE.Elliptic.continuous_jet_hasFDerivWithinAt hS hconv
    ((continuousOn_boundedZeroExtension (C2Holder.firstDerivative U)).comp
      hG.continuous.continuousOn hGK)
    (D := fun y => (boundedZeroExtension (C2Holder.secondDerivative U) (G y)).comp (fderiv ℝ G y))
  · exact ((continuousOn_boundedZeroExtension (C2Holder.secondDerivative U)).comp
      hG.continuous.continuousOn hGK).clm_comp (hG.continuous_fderiv one_ne_zero).continuousOn
  · intro y hy
    exact (U.hasFDerivAt_first_extension (hGΩ hy)).comp y
      (hG.differentiable one_ne_zero y).hasFDerivAt
  · exact hx

theorem chart_first_lipschitz (U : C2Holder (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (_ : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    {x y : E} (hx : x ∈ closure S) (hy : y ∈ closure S) :
    ‖C2Holder.firstDerivative U ⟨G x, hGK hx⟩ - C2Holder.firstDerivative U ⟨G y, hGK hy⟩‖ ≤
      L * ‖U‖ * ‖x-y‖ := by
  have hb : ∀ z ∈ closure S,
      ‖(boundedZeroExtension (C2Holder.secondDerivative U) (G z)).comp (fderiv ℝ G z)‖ ≤ L * ‖U‖ := by
    intro z hz
    rw [boundedZeroExtension_apply _ (hGK hz)]
    calc
      _ ≤ ‖C2Holder.secondDerivative U ⟨G z, hGK hz⟩‖ * ‖fderiv ℝ G z‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖U‖ * L := mul_le_mul
        (((C2Holder.secondDerivative U).norm_coe_le_norm _).trans U.norm_secondDerivative_le)
        (hDG z hz) (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hh := hconv.closure.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => U.hasFDerivWithinAt_chart_first hS hconv hG hGK hGΩ hz) hb hy hx
  simpa only [boundedZeroExtension_apply _ (hGK hx),
    boundedZeroExtension_apply _ (hGK hy)] using hh

/-- The original (unpulled-back) first jet has a uniform C^α representative
on a closed chart, with no boundary differentiability assumption. -/
theorem exists_chart_first_holder (U : C2Holder (F := F) hΩK α)
    (hS : IsOpen S) (hconv : Convex ℝ S) {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1) :
    ∃ D : HolderMap (closure S) (E →L[ℝ] F) α,
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = C2Holder.firstDerivative U ⟨G x, hGK x.property⟩) ∧
      ‖D‖ ≤ max 1 L * ‖U‖ := by
  let f : closure S →ᵇ (E →L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => C2Holder.firstDerivative U ⟨G x, hGK x.property⟩)
      ((C2Holder.firstDerivative U).continuous.comp
        ((hG.continuous.comp continuous_subtype_val).subtype_mk (fun x => hGK x.property)))
      ‖U‖ (fun x => ((C2Holder.firstDerivative U).norm_coe_le_norm _).trans U.norm_firstDerivative_le)
  have hf : ∀ x y : closure S, ‖f x-f y‖ ≤ (L*‖U‖)*(dist x y)^α := by
    intro x y
    have hd : ‖(x:E)-(y:E)‖ ≤ ‖(x:E)-(y:E)‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam _ x.property _ y.property) hα1
    exact (U.chart_first_lipschitz hS hconv hG hGK hGΩ hL hDG x.property y.property).trans
      (by simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_left hd (show 0 ≤ L*‖U‖ by positivity))
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα f hf, fun x => rfl, ?_⟩
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα f (by positivity) hf).trans
  have hfn : ‖f‖ ≤ ‖U‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg U) _
  exact (max_le_max hfn le_rfl).trans_eq (by rw [max_mul_of_nonneg _ _ (norm_nonneg U), one_mul])

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.chartJetSecondSpace
/-- The existing Hölder second jet remains Hölder after the fixed chart,
with precisely the expected L^α dependence. -/
theorem exists_chart_second_holder (U : C2Holder (F := F) hΩK α)
    {G : E → E} (hG : Continuous G) (hGK : MapsTo G (closure S) K)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ L*‖x-y‖)
    (hα : 0 ≤ α) :
    ∃ H : HolderMap (closure S) (E →L[ℝ] E →L[ℝ] F) α,
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = C2Holder.secondDerivative U ⟨G x, hGK x.property⟩) ∧
      ‖H‖ ≤ max 1 (L^α) * ‖U‖ := by
  let f : closure S →ᵇ (E →L[ℝ] E →L[ℝ] F) :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => C2Holder.secondDerivative U ⟨G x, hGK x.property⟩)
      ((C2Holder.secondDerivative U).continuous.comp
        ((hG.comp continuous_subtype_val).subtype_mk (fun x => hGK x.property)))
      ‖U‖ (fun x => ((C2Holder.secondDerivative U).norm_coe_le_norm _).trans U.norm_secondDerivative_le)
  have hf : ∀ x y : closure S, ‖f x-f y‖ ≤ (L^α*‖U‖)*(dist x y)^α := by
    intro x y
    have hh := U.secondDerivative_holder ⟨G x, hGK x.property⟩ ⟨G y, hGK y.property⟩
    calc
      _ ≤ ‖U‖ * ‖G x-G y‖^α := by
        change ‖C2Holder.secondDerivative U _ - C2Holder.secondDerivative U _‖ ≤ _
        simpa only [Subtype.dist_eq, dist_eq_norm] using hh
      _ ≤ ‖U‖ * (L*‖(x:E)-(y:E)‖)^α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hLip _ x.property _ y.property) hα) (norm_nonneg _)
      _ = _ := by rw [Real.mul_rpow hL (norm_nonneg _), Subtype.dist_eq, dist_eq_norm]; ring
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα f hf, fun x => rfl, ?_⟩
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα f (by positivity) hf).trans
  have hfn : ‖f‖ ≤ ‖U‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg U) _
  exact (max_le_max hfn le_rfl).trans_eq (by rw [max_mul_of_nonneg _ _ (norm_nonneg U), one_mul])

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_FixedHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Fixed smooth chart fields give genuine bounded Hölder fields on the
closed convex chart patch. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_fixed_holder_on_compact_convex {S : Set E}
    (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (f : E → F) (hf : ContDiff ℝ 1 f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ P : HolderMap S F α, ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = f x := by
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  let M := max 0 (max M₀ M₁)
  have hM : 0 ≤ M := le_max_left _ _
  have h₀ : M₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) (hf.continuous.comp continuous_subtype_val) M
    (fun x => (hM₀ x x.property).trans h₀)
  have hh (x y : S) : ‖b x-b y‖ ≤ M*dist x y^α := by
    have hl : ‖f x-f y‖ ≤ M*‖(x:E)-(y:E)‖ :=
      hSc.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf.differentiable one_ne_zero z)
        (fun z hz => (hM₁ z hz).trans h₁) y.property x.property
    have hp : ‖(x:E)-(y:E)‖ ≤ ‖(x:E)-(y:E)‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x x.property y y.property) hα1
    exact hl.trans (by simpa only [Subtype.dist_eq, dist_eq_norm] using
      mul_le_mul_of_nonneg_left hp hM)
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hh, fun _ => rfl⟩

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_HolderPullback
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderNorm
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.normFirstDerivativeNormedSpace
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
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Linear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Real linear changes of variables for the actual Hessian and the elliptic operator. -/

noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

theorem bilinear_norm_le_pullback {m : ℕ}
    (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : ∀ v w, A v w = B (L v) (L w)) :
    ‖A‖ ≤ ‖B‖ * ‖L‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [h]
  calc
    _ ≤ ‖B (L v)‖ * ‖L w‖ := (B (L v)).le_opNorm _
    _ ≤ (‖B‖ * ‖L v‖) * ‖L w‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ ≤ (‖B‖ * (‖L‖ * ‖v‖)) * (‖L‖ * ‖w‖) := by gcongr <;> exact L.le_opNorm _
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CoordinateTransport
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
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderIsometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

attribute [local instance] OAI.Analysis.Normed.Function.Holder.isometryFirstFNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.isometryFirstFNormedSpace
theorem bilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [h]
  calc
    _ ≤ ‖B (e v)‖ * ‖e w‖ := (B (e v)).le_opNorm _
    _ ≤ (‖B‖ * ‖e v‖) * ‖e w‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [e.norm_map, e.norm_map]

end OAI.Analysis.Normed.Function.Holder
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderOperator
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedGroup
attribute [local instance] OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedSpace
theorem norm_hessianCLM_apply_le (f : C2Holder (F := F) hΩK α) :
    ‖C2Holder.hessianCLM f‖ ≤ ‖f‖ := (le_max_right _ _).trans (le_max_right _ _)

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_HessianTrace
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

theorem fderiv_gradient_isSymmetric {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    (fderiv ℝ (gradient f) x).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (fderiv ℝ (gradient f) x v) w = inner ℝ v (fderiv ℝ (gradient f) x w)
  rw [real_inner_comm (fderiv ℝ (gradient f) x w) v,
    inner_fderiv_gradient hf, inner_fderiv_gradient hf]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_RankOneFrame
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem operator_rankOne_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, rankOne ℝ (A (b j)) (b j) := by
  ext x
  simp only [sum_apply, rankOne_apply]
  calc
    A x = A (∑ j, inner ℝ (b j) x • b j) := by rw [b.sum_repr']
    _ = ∑ j, inner ℝ (b j) x • A (b j) := by simp only [map_sum, map_smul]

omit [FiniteDimensional ℝ E] in
theorem operator_rankOne_double_basis {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (A : E →L[ℝ] E) :
    A = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • rankOne ℝ (b i) (b j) := by
  ext x
  simp only [sum_apply, smul_apply, rankOne_apply]
  calc
    A x = ∑ j, inner ℝ (b j) x • A (b j) := by
      have h := congrArg (fun T : E →L[ℝ] E ↦ T x) (operator_rankOne_basis b A)
      simpa only [sum_apply, rankOne_apply] using h
    _ = ∑ j, ∑ i, inner ℝ (b i) (A (b j)) • (inner ℝ (b j) x • b i) := by
      apply Finset.sum_congr rfl
      intro j _
      conv_lhs => rw [← b.sum_repr' (A (b j))]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, smul_smul, mul_comm]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_TraceDual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem traceRight_rankOne (H : E →L[ℝ] E) (u v : E) :
    traceRight H (rankOne ℝ u v) = inner ℝ v (H u) := by
  change LinearMap.trace ℝ E ((rankOne ℝ u v).toLinearMap * H.toLinearMap) = _
  rw [LinearMap.trace_mul_comm]
  have heq : H.comp (rankOne ℝ u v) = rankOne ℝ (H u) v := by
    ext x
    simp [rankOne_apply]
  change LinearMap.trace ℝ E (H.comp (rankOne ℝ u v)).toLinearMap = _
  rw [heq, trace_rankOne]

omit [FiniteDimensional ℝ E] in
theorem symmetricTraceDual_isSymmetric {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ) :
    (symmetricTraceDual b L).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (symmetricTraceDual b L x) y =
    inner ℝ x (symmetricTraceDual b L y)
  simp only [symmetricTraceDual, sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, add_apply,
    rankOne_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, starRingEnd_apply, star_trivial]
  rw [real_inner_comm x (b j), real_inner_comm x (b i)]
  ring

theorem symmetricTraceDual_represents {I : Type*} [Fintype I]
    (b : OrthonormalBasis I ℝ E) (L : (E →L[ℝ] E) →ₗ[ℝ] ℝ)
    (H : E →L[ℝ] E) (hH : H.toLinearMap.IsSymmetric) :
    traceRight H (symmetricTraceDual b L) = L H := by
  conv_rhs => rw [operator_rankOne_double_basis b H]
  simp only [symmetricTraceDual, map_sum, map_smul, map_add,
    traceRight_rankOne, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have hs : inner ℝ (b j) (H (b i)) = inner ℝ (b i) (H (b j)) := by
    exact (hH (b j) (b i)).symm.trans (real_inner_comm _ _)
  rw [hs]
  ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_RealOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
open scoped Matrix
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

theorem operatorCoordinateMatrix_fderiv_gradient {n s : ℕ}
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n s) :
    operatorCoordinateMatrix (fderiv ℝ (gradient f) x) = realHessian f x := by
  ext i j
  exact OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hf x (coordinateVector i) (coordinateVector j)

theorem logOperatorFunctional_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) Q)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) :
    logOperatorFunctional A H =
      OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix H)) /
        OAI.LinearAlgebra.Moore.mooreDet n A := by
  change (OAI.LinearAlgebra.Moore.mooreDet n A)⁻¹ *
    OAI.LinearAlgebra.Moore.mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (operatorCoordinateMatrix H)) = _
  ring

theorem logRealOperator_isSymmetric {n : ℕ} (A : Matrix (Fin n) (Fin n) Q) :
    (logRealOperator A).toLinearMap.IsSymmetric :=
  OAI.Analysis.PDE.Elliptic.symmetricTraceDual_isSymmetric _ _

theorem logRealOperator_linearization {n : ℕ}
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 2 f) (x : CoordinateSpace n 4) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ logRealOperator (A y)) f x =
      mooreLinearization A f x / OAI.LinearAlgebra.Moore.mooreDet n (A x) := by
  change OAI.Analysis.PDE.Elliptic.traceRight (fderiv ℝ (gradient f) x)
    (OAI.Analysis.PDE.Elliptic.symmetricTraceDual _ (logOperatorFunctional (A x))) = _
  rw [OAI.Analysis.PDE.Elliptic.symmetricTraceDual_represents _ _ _ (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hf x),
    logOperatorFunctional_apply, operatorCoordinateMatrix_fderiv_gradient hf]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_PullbackEllipticity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem pullbackEllipticOperator_form (T A : E →L[ℝ] E) (v : E) :
    inner ℝ v (pullbackEllipticOperator T A v) = inner ℝ (T.adjoint v) (A (T.adjoint v)) := by
  exact (T.adjoint_inner_left (A (T.adjoint v)) v).symm

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ChainRule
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
-- module Solutions.OAIQ538LS.PDE_Elliptic_LinearCalculus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem differentiable_gradient {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) :=
  (toDual ℝ E).symm.differentiable.comp
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))

theorem gradient_add_smul {f g : E → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (c : ℝ) (x : E) :
    gradient (fun y ↦ f y + c • g y) x = gradient f x + c • gradient g x := by
  have hD : fderiv ℝ (fun y ↦ f y + c • g y) x =
      fderiv ℝ f x + c • fderiv ℝ g x :=
    ((hf x).hasFDerivAt.add ((hg x).hasFDerivAt.const_smul c)).fderiv
  simp only [gradient, hD, map_add, map_smul]

theorem ellipticTrace_add_smul (A : E → E →L[ℝ] E) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (c : ℝ) (x : E) :
    ellipticTrace A (fun y ↦ f y + c • g y) x =
      ellipticTrace A f x + c * ellipticTrace A g x := by
  have hgrad : gradient (fun y ↦ f y + c • g y) =
      fun y ↦ gradient f y + c • gradient g y :=
    funext (gradient_add_smul (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) c)
  have hD : fderiv ℝ (gradient (fun y ↦ f y + c • g y)) x =
      fderiv ℝ (gradient f) x + c • fderiv ℝ (gradient g) x := by
    rw [hgrad]
    exact ((differentiable_gradient hf x).hasFDerivAt.add
      ((differentiable_gradient hg x).hasFDerivAt.const_smul c)).fderiv
  unfold ellipticTrace
  rw [hD, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul]
  rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Pullback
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

/-- The principal part transforms by Jacobian congruence; the remaining
term is exactly the old operator applied to the frozen differential of u
acting on the coordinate map. -/
theorem ellipticTrace_comp (A : E → E →L[ℝ] E) {u : E → ℝ} {g : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (g x)) (hg : ContDiffAt ℝ 2 g x) :
    ellipticTrace A (fun y => u (g y)) x =
      ellipticTrace (fun _ => pullbackEllipticOperator (fderiv ℝ g x) (A x)) u (g x) +
      ellipticTrace A (fun y => fderiv ℝ u (g x) (g y)) x := by
  unfold ellipticTrace
  rw [hessianOperator_comp hu hg, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add]
  congr 1
  let a := (A x).toLinearMap
  let t := (fderiv ℝ g x).toLinearMap
  let s := (fderiv ℝ g x).adjoint.toLinearMap
  let h := (fderiv ℝ (gradient u) (g x)).toLinearMap
  change LinearMap.trace ℝ E (a * (s * (h * t))) = LinearMap.trace ℝ E ((t * (a * s)) * h)
  simpa only [mul_assoc] using LinearMap.trace_mul_comm ℝ (a * s * h) t

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_PullbackBounds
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
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Recovery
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

theorem inverse_jacobian_of_local_right_inverse {P F : E → E} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : DifferentiableAt ℝ F y)
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    (fderiv ℝ F y).comp (fderiv ℝ P (F y)) = ContinuousLinearMap.id ℝ E := by
  apply clm_left_inverse_comm
  have hcomp := (hP.hasFDerivAt.comp y hF.hasFDerivAt).fderiv
  have he := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ F) y = fderiv ℝ id y at he
  rw [hcomp] at he
  simpa using he

theorem pullbackEllipticOperator_comp (D J A : E →L[ℝ] E) :
    pullbackEllipticOperator D (pullbackEllipticOperator J A) =
      pullbackEllipticOperator (D.comp J) A := by
  ext v
  simp [pullbackEllipticOperator, ContinuousLinearMap.adjoint_comp]

theorem pullbackEllipticOperator_inverse (D J A : E →L[ℝ] E)
    (hDJ : D.comp J = ContinuousLinearMap.id ℝ E) :
    pullbackEllipticOperator D (pullbackEllipticOperator J A) = A := by
  rw [pullbackEllipticOperator_comp, hDJ]
  simp [pullbackEllipticOperator, ContinuousLinearMap.adjoint_id]

theorem ellipticTrace_inverse_pullback (A : E → E →L[ℝ] E) {P F : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (F y)) (hF : ContDiffAt ℝ 2 F y) (hu : ContDiffAt ℝ 2 u (F y))
    (hinv : (fun z => P (F z)) =ᶠ[𝓝 y] id) :
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
      (fun z => u (F z)) y =
    ellipticTrace A u (F y) +
      ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (F z)) (A (F z)))
        (fun z => fderiv ℝ u (F y) (F z)) y := by
  rw [ellipticTrace_comp _ hu hF]
  rw [pullbackEllipticOperator_inverse _ _ _
    (inverse_jacobian_of_local_right_inverse hP (hF.differentiableAt (by norm_num)) hinv)]
  rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_LocalExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Localization of the boundary estimate. No extension of a solution or its
equation through the artificial outer edge of a chart is assumed. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem ellipticTrace_congr_germ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E → E →L[ℝ] E) {f g : E → ℝ} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) : ellipticTrace A f x = ellipticTrace A g x := by
  have hgrad : gradient f =ᶠ[𝓝 x] gradient g := by
    filter_upwards [hfg.eventuallyEq_nhds] with y hy
    exact congrArg ((toDual ℝ E).symm) (hy.fderiv_eq (𝕜 := ℝ))
  simp only [ellipticTrace, hgrad.fderiv_eq (𝕜 := ℝ)]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FieldCalculus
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
-- module Solutions.OAIQ538LS.PDE_Elliptic_HessianNorm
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
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FieldRemainder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The prescribed nonzero boundary data contribute a fixed smooth forcing
term; they are subtracted explicitly from the differentiated equation. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Filter Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem ellipticTrace_sub (A : E → E →L[ℝ] E) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    ellipticTrace A (fun y => f y - g y) x = ellipticTrace A f x - ellipticTrace A g x := by
  simpa only [neg_one_smul, sub_eq_add_neg, neg_one_mul] using ellipticTrace_add_smul A hf hg (-1) x

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Fields
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coordinate tangent fields are pushed forward by the genuine boundary chart.
Their differentiated scalar fields are exactly mixed derivatives in flat coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem contDiff_chartTangentField {F P : E → E}
    (hF : ContDiff ℝ 3 F) (hP : ContDiff ℝ 3 P) (e : E) :
    ContDiff ℝ 2 (chartTangentField F P e) := by
  have hDF : ContDiff ℝ 2 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  exact (hDF.comp (hP.of_le (by norm_num))).clm_apply contDiff_const

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FixedChart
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

/-- A fixed smooth coordinate change preserves the original Hölder
exponent and the linear size of the coefficient norm. -/
theorem pullback_coefficient_holder_on_unit_diameter
    (A : E → E →L[ℝ] E) (G : E → E) (J : E → E →L[ℝ] E)
    {S : Set E} {L N α : ℝ} (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hAn : ∀ x ∈ S, ‖A (G x)‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L * ‖x-y‖)
    (hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L * ‖x-y‖) :
    (∀ x ∈ S, ‖pullbackEllipticOperator (J x) (A (G x))‖ ≤ L^2*N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖pullbackEllipticOperator (J x) (A (G x)) -
        pullbackEllipticOperator (J y) (A (G y))‖ ≤
          (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    apply (pullbackEllipticOperator_norm_bound _ _).trans
    exact mul_le_mul (by nlinarith [norm_nonneg (J x), hJn x hx]) (hAn x hx)
      (norm_nonneg _) (sq_nonneg L)
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy : ‖J x-J y‖ ≤ L * ‖x-y‖^α :=
      (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hAxy : ‖A (G x)-A (G y)‖ ≤ N * L^α * ‖x-y‖^α := by
      calc
        _ ≤ N * ‖G x-G y‖^α := hAh x hx y hy
        _ ≤ N * (L * ‖x-y‖)^α := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hGh x hx y hy) hα) hN
        _ = N * L^α * ‖x-y‖^α := by rw [Real.mul_rpow hL (norm_nonneg _)]; ring
    calc
      _ ≤ ‖J x‖^2 * ‖A (G x)-A (G y)‖ + ‖J x-J y‖ * ‖A (G y)‖ * ‖J x‖ +
          ‖J y‖ * ‖A (G y)‖ * ‖J x-J y‖ := pullbackEllipticOperator_variation _ _ _ _
      _ ≤ L^2 * (N * L^α * ‖x-y‖^α) + (L * ‖x-y‖^α) * N * L +
          L * N * (L * ‖x-y‖^α) := by
        gcongr
        all_goals first | exact hJn x hx | exact hJn y hy | exact hAn y hy
      _ = (L^2 * L^α + 2*L^2) * N * ‖x-y‖^α := by ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Curvature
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
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem localization_norm_smul_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : ℝ) (v w : F) :
    ‖a • v-b • w‖ ≤ ‖a‖*‖v-w‖ + ‖a-b‖*‖w‖ := by
  have he : a • v-b • w = a • (v-w)+(a-b) • w := by module
  rw [he]
  simpa only [norm_smul] using norm_add_le (a • (v-w)) ((a-b) • w)

attribute [local instance] OAI.Analysis.PDE.Dirichlet.localizationFirstSpace
theorem localization_norm_smulRight_sub (a b v w : E →L[ℝ] ℝ) :
    ‖a.smulRight v-b.smulRight w‖ ≤ ‖a‖*‖v-w‖ + ‖a-b‖*‖w‖ := by
  have he : a.smulRight v-b.smulRight w = a.smulRight (v-w)+(a-b).smulRight w := by
    ext x y
    simp only [add_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul]
    ring
  rw [he]
  simpa only [ContinuousLinearMap.norm_smulRight_apply] using
    norm_add_le (a.smulRight (v-w)) ((a-b).smulRight w)

attribute [local instance] OAI.Analysis.PDE.Dirichlet.localizationFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.localizationSecondGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.localizationSecondSpace
theorem cutoff_hessian_bounds_on
    (η u : E → ℝ) (hη : ContDiff ℝ 2 η) (hu : ContDiff ℝ 2 u)
    {S : Set E} {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hηb : C2JetHolderBoundsOn η S α A) (hub : C2JetHolderBoundsOn u S α B) :
    (∀ x ∈ S, ‖fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x‖ ≤ 4*A*B) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x-
        fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) y‖ ≤ 8*A*B*‖x-y‖^α) := by
  let F₁ x := η x • fderiv ℝ (fderiv ℝ u) x
  let F₂ x := u x • fderiv ℝ (fderiv ℝ η) x
  let F₃ x := (fderiv ℝ η x).smulRight (fderiv ℝ u x)
  let F₄ x := (fderiv ℝ u x).smulRight (fderiv ℝ η x)
  have he x : fderiv ℝ (fderiv ℝ (fun y ↦ η y*u y)) x =
      F₁ x + (F₂ x+F₃ x+F₄ x) :=
    OAI.Analysis.PDE.Nonlinear.cutoff_hessian η u hη hu x
  have hnorm x (hx : x ∈ S) :
      ‖F₁ x‖ ≤ A*B ∧ ‖F₂ x‖ ≤ A*B ∧ ‖F₃ x‖ ≤ A*B ∧ ‖F₄ x‖ ≤ A*B := by
    dsimp [F₁,F₂,F₃,F₄]
    simp only [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    refine ⟨mul_le_mul (hηb.value x hx) (hub.second x hx) (norm_nonneg _) hA,
      ?_,mul_le_mul (hηb.first x hx) (hub.first x hx) (norm_nonneg _) hA,?_⟩
    · exact (mul_le_mul (hub.value x hx) (hηb.second x hx) (norm_nonneg _) hB).trans_eq (mul_comm B A)
    · exact (mul_le_mul (hub.first x hx) (hηb.first x hx) (norm_nonneg _) hB).trans_eq (mul_comm B A)
  have hdiff x (hx : x ∈ S) y (hy : y ∈ S) :
      ‖F₁ x-F₁ y‖ ≤ 2*A*B*‖x-y‖^α ∧ ‖F₂ x-F₂ y‖ ≤ 2*A*B*‖x-y‖^α ∧
      ‖F₃ x-F₃ y‖ ≤ 2*A*B*‖x-y‖^α ∧ ‖F₄ x-F₄ y‖ ≤ 2*A*B*‖x-y‖^α := by
    have hd : 0 ≤ ‖x-y‖^α := Real.rpow_nonneg (norm_nonneg _) _
    refine ⟨?_,?_,?_,?_⟩
    · dsimp only [F₁]
      apply (localization_norm_smul_sub _ _ _ _).trans
      have h1 := mul_le_mul (hηb.value x hx) (hub.second_sub x hx y hy) (norm_nonneg _) hA
      have h2 := mul_le_mul (hηb.value_sub x hx y hy) (hub.second y hy) (norm_nonneg _) (mul_nonneg hA hd)
      nlinarith
    · dsimp only [F₂]
      apply (localization_norm_smul_sub _ _ _ _).trans
      have h1 := mul_le_mul (hub.value x hx) (hηb.second_sub x hx y hy) (norm_nonneg _) hB
      have h2 := mul_le_mul (hub.value_sub x hx y hy) (hηb.second y hy) (norm_nonneg _) (mul_nonneg hB hd)
      nlinarith
    · apply (localization_norm_smulRight_sub _ _ _ _).trans
      have h1 := mul_le_mul (hηb.first x hx) (hub.first_sub x hx y hy) (norm_nonneg _) hA
      have h2 := mul_le_mul (hηb.first_sub x hx y hy) (hub.first y hy) (norm_nonneg _) (mul_nonneg hA hd)
      nlinarith
    · apply (localization_norm_smulRight_sub _ _ _ _).trans
      have h1 := mul_le_mul (hub.first x hx) (hηb.first_sub x hx y hy) (norm_nonneg _) hB
      have h2 := mul_le_mul (hub.first_sub x hx y hy) (hηb.first y hy) (norm_nonneg _) (mul_nonneg hB hd)
      nlinarith
  constructor
  · intro x hx
    rw [he]
    have hn := hnorm x hx
    have ht := norm_add_le (F₁ x) (F₂ x+F₃ x+F₄ x)
    have ht' := norm_add_le (F₂ x+F₃ x) (F₄ x)
    have ht'' := norm_add_le (F₂ x) (F₃ x)
    linarith
  · intro x hx y hy
    rw [he,he]
    have hid : F₁ x+(F₂ x+F₃ x+F₄ x)-(F₁ y+(F₂ y+F₃ y+F₄ y)) =
        (F₁ x-F₁ y)+((F₂ x-F₂ y)+(F₃ x-F₃ y)+(F₄ x-F₄ y)) := by abel
    rw [hid]
    have hn := hdiff x hx y hy
    have ht := norm_add_le (F₁ x-F₁ y) ((F₂ x-F₂ y)+(F₃ x-F₃ y)+(F₄ x-F₄ y))
    have ht' := norm_add_le ((F₂ x-F₂ y)+(F₃ x-F₃ y)) (F₄ x-F₄ y)
    have ht'' := norm_add_le (F₂ x-F₂ y) (F₃ x-F₃ y)
    linarith

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationCurvature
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

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationJets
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
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ConvexExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Norm-preserving Hölder extension from a closed convex half-chart.
The nonexpansive retraction is constructed from the Hilbert projection
theorem, so the extension applies equally to scalar and matrix fields. -/

noncomputable section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_nonexpansive_convex_retraction {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K) :
    ∃ p : E → K, LipschitzWith 1 p ∧ ∀ x : K, p x = x := by
  choose p hp hmin using exists_norm_eq_iInf_of_complete_convex hne hc hconv
  have hchar (x : E) : ∀ y ∈ K, inner ℝ (x-p x) (y-p x) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hconv (hp x)).mp (hmin x)
  have hdist (x y : E) : ‖p x-p y‖ ≤ ‖x-y‖ := by
    let d := p x-p y
    have hx := hchar x (p y) (hp y)
    have hy := hchar y (p x) (hp x)
    have hx' : 0 ≤ inner ℝ (x-p x) d := by
      have hd : p y-p x = -d := by dsimp only [d]; abel
      rw [hd, inner_neg_right] at hx
      linarith
    have hy' : inner ℝ (y-p y) d ≤ 0 := hy
    have hid : (x-p x)-(y-p y) = (x-y)-d := by dsimp only [d]; abel
    have hh : ‖d‖^2 ≤ inner ℝ (x-y) d := by
      have hh : 0 ≤ inner ℝ ((x-p x)-(y-p y)) d := by
        rw [inner_sub_left]
        linarith
      rw [hid, inner_sub_left, real_inner_self_eq_norm_sq] at hh
      linarith
    have hCS := real_inner_le_norm (x-y) d
    by_cases hd : ‖d‖ = 0
    · simpa only [d, hd] using norm_nonneg (x-y)
    · have hdp : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      apply (mul_le_mul_iff_right₀ hdp).mp
      nlinarith
  have hfix (x : K) : p x = (x : E) := by
    have h := hchar x x x.property
    rw [real_inner_self_eq_norm_sq] at h
    have hn : ‖(x:E)-p x‖ = 0 := by nlinarith [norm_nonneg ((x:E)-p x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  refine ⟨fun x => ⟨p x, hp x⟩, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] using hdist x y
  · intro x
    exact Subtype.ext (hfix x)

/-- Any bounded C^α field on a nonempty complete convex Hilbert subset
has a global C^α extension with no increase in the Hölder norm. -/
theorem exists_convex_holder_extension {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K)
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap K F α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f x) ∧ ‖g‖ ≤ ‖f‖ := by
  obtain ⟨p, hp, hfix⟩ := exists_nonexpansive_convex_retraction hne hc hconv
  let v : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.value f (p x)) ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).continuous.comp hp.continuous)
    ‖f‖ (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (p x))
  have hv : ∀ x y, ‖v x-v y‖ ≤ ‖f‖*(dist x y)^α := by
    intro x y
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (p x) (p y)).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact Real.rpow_le_rpow dist_nonneg (by simpa using hp.dist_le_mul x y) hα
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hv, ?_, ?_⟩
  · intro x
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value f (p x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f x
    rw [hfix]
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v (norm_nonneg f) hv).trans
    apply max_le
    · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg f) _
    · exact le_rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The coefficient bound for a fixed smooth chart is chosen before the
coefficient field. In particular it requires only its Hölder norm, not
derivatives or smoothness of the field. -/
theorem exists_chart_coefficient_holder_constant
    (G P : E → E) (hG : ContDiff ℝ 2 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x)) -
          pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y))‖ ≤ C*N*‖x-y‖^α) := by
  let J := fun x => fderiv ℝ P (G x)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ M₂))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hGh : ∀ x ∈ S, ∀ y ∈ S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) (fun z hz => (hM₂ z hz).trans h₂) hSc hy hx
  let C := L^2 + (L^2 * L^α + 2*L^2) + 1
  have hC : 0 < C := by dsimp [C] <;> positivity
  have hnorm : L^2 ≤ C := by
    dsimp [C]
    nlinarith [mul_nonneg (sq_nonneg L) (Real.rpow_nonneg hL.le α), sq_nonneg L]
  have hhold : L^2 * L^α + 2*L^2 ≤ C := by dsimp [C] <;> nlinarith [sq_nonneg L]
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hn, hh⟩ := pullback_coefficient_holder_on_unit_diameter A G J hL.le hN hα hα1
    hdiam hAn hAh hJn hJh hGh
  constructor
  · intro x hx
    exact (hn x hx).trans (mul_le_mul_of_nonneg_right hnorm hN)
  · intro x hx y hy
    exact (hh x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhold hN) (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Drift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem ellipticTrace_linear_chart (A : E → E →L[ℝ] E) (P : E → E)
    (L : E →L[ℝ] ℝ) (x : E) (hP : ContDiffAt ℝ 2 P x) :
    ellipticTrace A (fun y => L (P y)) x = L (chartDrift A P x) := by
  let b := stdOrthonormalBasis ℝ E
  have hLP : ContDiffAt ℝ 2 (fun y => L (P y)) x := L.contDiff.contDiffAt.comp x hP
  change LinearMap.trace ℝ E ((A x).toLinearMap *
    (fderiv ℝ (gradient (fun y => L (P y))) x).toLinearMap) = _
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  simp only [chartDrift, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (fderiv ℝ (gradient (fun y => L (P y))) x (A x (b i))) = _
  rw [real_inner_comm, inner_fderiv_gradient_at hLP, second_fderiv_linear_comp L hP]

/-- The transformed nondivergence equation has a genuine first-order
drift whose coefficients involve no derivatives of the original A. -/
theorem ellipticTrace_inverse_chart_with_drift
    (A : E → E →L[ℝ] E) {G P : E → E} {u : E → ℝ} {y : E}
    (hP : DifferentiableAt ℝ P (G y)) (hG : ContDiffAt ℝ 2 G y)
    (hu : ContDiffAt ℝ 2 u (G y))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id) :
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z)))
      (fun z => u (G z)) y = ellipticTrace A u (G y) +
        fderiv ℝ (fun z => u (G z)) y (inverseChartDrift A G P y) := by
  rw [ellipticTrace_inverse_pullback A hP hG hu hinv,
    ellipticTrace_linear_chart _ _ _ _ hG]
  congr 1
  have hd := (hu.differentiableAt (by norm_num)).hasFDerivAt.comp y
    (hG.differentiableAt (by norm_num)).hasFDerivAt
  have hde : fderiv ℝ (fun z => u (G z)) y =
      (fderiv ℝ u (G y)).comp (fderiv ℝ G y) := hd.fderiv
  rw [hde]
  simp only [ContinuousLinearMap.comp_apply, inverseChartDrift]
  have hJ := inverse_jacobian_of_local_right_inverse hP (hG.differentiableAt (by norm_num)) hinv
  have he := congrArg (fun T : E →L[ℝ] E => T (chartDrift
    (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) G y)) hJ
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
    congrArg (fderiv ℝ u (G y)) he.symm

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_Trace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem secondTrace_norm (D : E →L[ℝ] E →L[ℝ] E) (A : E →L[ℝ] E) :
    ‖secondTrace D A‖ ≤ Module.finrank ℝ E * ‖D‖ * ‖A‖ := by
  let b := stdOrthonormalBasis ℝ E
  apply (norm_sum_le _ _).trans
  calc
    (∑ i, ‖D (A (b i)) (b i)‖) ≤
        ∑ _i : Fin (Module.finrank ℝ E), ‖D‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hn : ‖b i‖ = 1 := b.norm_eq_one i
      have hA := A.le_opNorm (b i)
      have hD := D.le_opNorm (A (b i))
      have hB := (D (A (b i))).le_opNorm (b i)
      rw [hn, mul_one] at hA hB
      exact hB.trans (hD.trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _)))
    _ = Module.finrank ℝ E * ‖D‖ * ‖A‖ := by simp <;> ring

theorem secondTrace_sub (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    secondTrace D A - secondTrace H B = secondTrace D (A-B) + secondTrace (D-H) B := by
  simp only [secondTrace, sub_apply, map_sub, Finset.sum_sub_distrib]
  abel

theorem secondTrace_variation (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖secondTrace D A - secondTrace H B‖ ≤
      Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖ := by
  rw [secondTrace_sub]
  exact (norm_add_le _ _).trans (add_le_add (secondTrace_norm _ _) (secondTrace_norm _ _))

theorem composed_secondTrace_variation
    (J K : E →L[ℝ] E) (D H : E →L[ℝ] E →L[ℝ] E) (A B : E →L[ℝ] E) :
    ‖J (secondTrace D A) - K (secondTrace H B)‖ ≤
      ‖J‖ * (Module.finrank ℝ E * ‖D‖ * ‖A-B‖ + Module.finrank ℝ E * ‖D-H‖ * ‖B‖) +
        ‖J-K‖ * (Module.finrank ℝ E * ‖H‖ * ‖B‖) := by
  have hid : J (secondTrace D A) - K (secondTrace H B) =
      J (secondTrace D A - secondTrace H B) + (J-K) (secondTrace H B) := by
    simp only [map_sub, sub_apply]
    abel
  rw [hid]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (J.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_variation D H A B) (norm_nonneg _))
  · exact ((J-K).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_norm H B) (norm_nonneg _))

/-- A quantitative C^α bound for the first-order chart drift, using
only C^α control of the principal coefficient and Lipschitz fixed tensors. -/
theorem secondTrace_holder_bound
    (J : E → E →L[ℝ] E) (D : E → E →L[ℝ] E →L[ℝ] E)
    (A : E → E →L[ℝ] E) {S : Set E} {L N α : ℝ}
    (hL : 0 ≤ L) (_ : 0 ≤ N) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hJn : ∀ x ∈ S, ‖J x‖ ≤ L) (hDn : ∀ x ∈ S, ‖D x‖ ≤ L)
    (hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖)
    (hDh : ∀ x ∈ S, ∀ y ∈ S, ‖D x-D y‖ ≤ L*‖x-y‖)
    (hAn : ∀ x ∈ S, ‖A x‖ ≤ N)
    (hAh : ∀ x ∈ S, ∀ y ∈ S, ‖A x-A y‖ ≤ N*‖x-y‖^α) :
    (∀ x ∈ S, ‖J x (secondTrace (D x) (A x))‖ ≤ Module.finrank ℝ E * L^2 * N) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      ‖J x (secondTrace (D x) (A x)) - J y (secondTrace (D y) (A y))‖ ≤
        3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α) := by
  constructor
  · intro x hx
    have hb := ((J x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (secondTrace_norm (D x) (A x)) (norm_nonneg _))
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x‖) := hb
      _ ≤ L * (Module.finrank ℝ E * L * N) := by gcongr; exacts [hJn x hx, hDn x hx, hAn x hx]
      _ = Module.finrank ℝ E * L^2 * N := by ring
  · intro x hx y hy
    have hd : ‖x-y‖ ≤ ‖x-y‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x hx y hy) hα1
    have hJxy := (hJh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    have hDxy := (hDh x hx y hy).trans (mul_le_mul_of_nonneg_left hd hL)
    calc
      _ ≤ ‖J x‖ * (Module.finrank ℝ E * ‖D x‖ * ‖A x-A y‖ +
          Module.finrank ℝ E * ‖D x-D y‖ * ‖A y‖) +
          ‖J x-J y‖ * (Module.finrank ℝ E * ‖D y‖ * ‖A y‖) :=
        composed_secondTrace_variation _ _ _ _ _ _
      _ ≤ L * (Module.finrank ℝ E * L * (N*‖x-y‖^α) +
          Module.finrank ℝ E * (L*‖x-y‖^α) * N) +
          (L*‖x-y‖^α) * (Module.finrank ℝ E * L * N) := by
        gcongr
        all_goals first | exact hJn x hx | exact hDn x hx | exact hDn y hy |
          exact hAn y hy | exact hAh x hx y hy
      _ = 3 * Module.finrank ℝ E * L^2 * N * ‖x-y‖^α := by ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Schauder_DriftHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] OAI.Analysis.PDE.Elliptic.driftHolderSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.driftHolderSecondSpace
/-- The first-order term created by flattening a smooth boundary has a
uniform C^α bound linear in the original C^α coefficient norm. No
derivatives of the coefficient enter the bound. -/
theorem exists_inverseChartDrift_holder_constant
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : E → E →L[ℝ] E) (N : ℝ), 0 ≤ N →
      (∀ x ∈ S, ‖A (G x)‖ ≤ N) →
      (∀ x ∈ S, ∀ y ∈ S, ‖A (G x)-A (G y)‖ ≤ N * ‖G x-G y‖^α) →
      (∀ x ∈ S, ‖inverseChartDrift A G P x‖ ≤ C*N) ∧
      (∀ x ∈ S, ∀ y ∈ S,
        ‖inverseChartDrift A G P x - inverseChartDrift A G P y‖ ≤ C*N*‖x-y‖^α) := by
  obtain ⟨C₀, hC₀, hcoefficient⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  let J := fun x => fderiv ℝ P (G x)
  let H := fderiv ℝ (fderiv ℝ G)
  have hJ : ContDiff ℝ 1 J := (hP.fderiv_right (by norm_num)).comp (hG.of_le (by norm_num))
  have hH : ContDiff ℝ 1 H := (hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hJ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hJ.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₂, hM₂raw⟩ := hS.exists_bound_of_continuousOn hH.continuous.norm.continuousOn
  have hM₂ : ∀ x ∈ S, ‖H x‖ ≤ M₂ := by
    intro x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hM₂raw x hx
  obtain ⟨M₃, hM₃⟩ := hS.exists_bound_of_continuousOn
    (hH.continuous_fderiv (by norm_num)).continuousOn
  let L := max 1 (max M₀ (max M₁ (max M₂ M₃)))
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h₀ : M₀ ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h₂ : M₂ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have h₃ : M₃ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))
  have hJn : ∀ x ∈ S, ‖J x‖ ≤ L := fun x hx => (hM₀ x hx).trans h₀
  have hHn : ∀ x ∈ S, ‖H x‖ ≤ L := fun x hx => (hM₂ x hx).trans h₂
  have hJh : ∀ x ∈ S, ∀ y ∈ S, ‖J x-J y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hJ.differentiable one_ne_zero z) (fun z hz => (hM₁ z hz).trans h₁) hSc hy hx
  have hHh : ∀ x ∈ S, ∀ y ∈ S, ‖H x-H y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hH.differentiable one_ne_zero z) (fun z hz => (hM₃ z hz).trans h₃) hSc hy hx
  let C := 3 * Module.finrank ℝ E * L^2 * C₀ + 1
  have hC : 0 < C := by dsimp [C] <;> positivity
  have hnorm : Module.finrank ℝ E * L^2 * C₀ ≤ C := by
    have hp : 0 ≤ (Module.finrank ℝ E : ℝ) * L^2 * C₀ := by positivity
    dsimp [C] <;> nlinarith
  have hhold : 3 * Module.finrank ℝ E * L^2 * C₀ ≤ C := by dsimp [C] <;> linarith
  refine ⟨C, hC, ?_⟩
  intro A N hN hAn hAh
  obtain ⟨hBn, hBh⟩ := hcoefficient A N hN hAn hAh
  let B := fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))
  obtain ⟨hn, hh⟩ := secondTrace_holder_bound J H B hL.le (mul_nonneg hC₀.le hN)
    hα1 hdiam hJn hHn hJh hHh hBn hBh
  constructor
  · intro x hx
    change ‖J x (secondTrace (H x) (B x))‖ ≤ C*N
    exact (hn x hx).trans (by nlinarith [mul_le_mul_of_nonneg_right hnorm hN])
  · intro x hx y hy
    change ‖J x (secondTrace (H x) (B x)) - J y (secondTrace (H y) (B y))‖ ≤ C*N*‖x-y‖^α
    exact (hh x hx y hy).trans (by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhold hN)
        (Real.rpow_nonneg (norm_nonneg (x-y)) α)
      nlinarith)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_DirichletChartHolderFields
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Norm and difference bounds on a closed convex patch give an actual
global Hölder field agreeing there, with no extra extension hypothesis. -/
theorem exists_convex_holder_extension_of_bounds {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hconv : Convex ℝ K)
    {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M) (f : K → F) (hf : Continuous f)
    (hn : ∀ x, ‖f x‖ ≤ M)
    (hh : ∀ x y, ‖f x - f y‖ ≤ M * dist x y ^ α) :
    ∃ g : OAI.Analysis.Normed.Function.Holder.HolderMap E F α, (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value g x = f x) ∧ ‖g‖ ≤ M := by
  let v : K →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hn
  let U := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  obtain ⟨g, hg, hgn⟩ := exists_convex_holder_extension hne hc hconv hα U
  refine ⟨g, hg, hgn.trans ?_⟩
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα v hM hh).trans
  exact max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hM hn) le_rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Nonlinear_Matrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The real coordinate matrix represents exactly the same elliptic operator. -/

noncomputable section
open Set InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Elliptic

theorem trace_comp_eq_coordinate_contraction
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E) (A G : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    LinearMap.trace ℝ E (A.comp G).toLinearMap =
      ∑ i, ∑ j, inner ℝ (A (b i)) (b j) * inner ℝ (G (b i)) (b j) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (A (G (b i))) = _
  have hs : inner ℝ (A (b i)) (G (b i)) = inner ℝ (b i) (A (G (b i))) :=
    hA (b i) (G (b i))
  rw [← hs]
  have hh := b.sum_inner_mul_inner (A (b i)) (G (b i))
  simpa only [real_inner_comm (b _) (G (b i))] using hh.symm

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_EuclideanCoefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem euclideanCoefficientMatrix_eq_toMatrix (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    euclideanCoefficientMatrix A = A.toLinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis := by
  ext i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.basisFun_apply]
  exact hA _ _

theorem euclideanCoefficientMatrix_posDef (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x) :
    (euclideanCoefficientMatrix A).PosDef := by
  have hn (x) : 0 ≤ inner ℝ (A x) x := by
    by_cases hx : x = 0
    · simp only [hx, map_zero, inner_zero_left]
      exact le_rfl
    · exact (hpos x hx).le
  have hps : (euclideanCoefficientMatrix A).PosSemidef := by
    rw [euclideanCoefficientMatrix_eq_toMatrix A hA]
    exact (LinearMap.posSemidef_toMatrix_iff _).mpr ⟨hA, hn⟩
  apply hps.posDef_iff_isUnit.mpr
  rw [euclideanCoefficientMatrix_eq_toMatrix A hA, LinearMap.isUnit_toMatrix_iff,
    LinearMap.isUnit_iff_ker_eq_bot]
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hne
  have hp := hpos x hne
  change A x = 0 at hx
  rw [hx, inner_zero_left] at hp
  exact (lt_irrefl 0) hp

theorem ellipticTrace_eq_nondivergenceOperator
    (A : E → E →L[ℝ] E) (u : E → ℝ) (hu : ContDiff ℝ 2 u) (x : E)
    (hA : (A x).toLinearMap.IsSymmetric) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace A u x =
      nondivergenceOperator (fun y => euclideanCoefficientMatrix (A y)) u x := by
  rw [OAI.Analysis.PDE.Elliptic.ellipticTrace, OAI.Analysis.PDE.Nonlinear.trace_comp_eq_coordinate_contraction
    (EuclideanSpace.basisFun _ _) _ _ hA]
  unfold nondivergenceOperator
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [EuclideanSpace.basisFun_apply]
  rw [OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hu]
  rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_EuclideanChartEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem toEuclideanCLM_euclideanCoefficientMatrix (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanCoefficientMatrix A) = A := by
  apply ContinuousLinearMap.ext
  intro x
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hrepr := A.toLinearMap.toMatrix_mulVec_repr b b x
  have hmul : (euclideanCoefficientMatrix A).mulVec (x : Fin m → ℝ) = (A x : Fin m → ℝ) := by
    rw [euclideanCoefficientMatrix_eq_toMatrix A hA]
    exact hrepr
  ext i
  exact (congrFun (Matrix.ofLp_toEuclideanCLM (euclideanCoefficientMatrix A) x) i).trans
    (congrFun hmul i)

/-- Symmetry is preserved by the actual Jacobian congruence. -/
theorem pullback_coefficient_isSymmetric (J A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (J (A (J.adjoint x))) y = inner ℝ x (J (A (J.adjoint y)))
  rw [← J.adjoint_inner_right, ← J.adjoint_inner_left]
  exact hA _ _

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_DirichletChartEllipticity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Quantitative ellipticity under a fixed chart. Both Jacobians enter
only through their uniform norm bounds. -/
theorem pullbackEllipticOperator_uniform_bounds (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    {C ell Λ : ℝ} (hC : 0 < C) (hJ : ‖J‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hell : 0 ≤ ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v : E, ell * ‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : E, inner ℝ v (A v) ≤ Λ * ‖v‖^2) (v : E) :
    (ell / C^2) * ‖v‖^2 ≤ inner ℝ v (pullbackEllipticOperator J A v) ∧
      inner ℝ v (pullbackEllipticOperator J A v) ≤ (Λ * C^2) * ‖v‖^2 := by
  have hadj : D.adjoint.comp J.adjoint = ContinuousLinearMap.id ℝ E := by
    rw [← ContinuousLinearMap.adjoint_comp, hinv, ContinuousLinearMap.adjoint_id]
  have hnormlo : ‖v‖ ≤ C * ‖J.adjoint v‖ := by
    have he : D.adjoint (J.adjoint v) = v :=
      congrArg (fun T : E →L[ℝ] E => T v) hadj
    calc
      _ = ‖D.adjoint (J.adjoint v)‖ := congrArg norm he.symm
      _ ≤ ‖D.adjoint‖ * ‖J.adjoint v‖ := D.adjoint.le_opNorm _
      _ ≤ C * ‖J.adjoint v‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; gcongr
  have hnormhi : ‖J.adjoint v‖ ≤ C * ‖v‖ := by
    apply (J.adjoint.le_opNorm v).trans
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact mul_le_mul_of_nonneg_right hJ (norm_nonneg v)
  have hslo : ‖v‖^2 ≤ C^2 * ‖J.adjoint v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg v) hnormlo]
  have hshi : ‖J.adjoint v‖^2 ≤ C^2 * ‖v‖^2 := by
    nlinarith [mul_self_le_mul_self (norm_nonneg (J.adjoint v)) hnormhi]
  rw [pullbackEllipticOperator_form]
  constructor
  · calc
      _ = (ell * ‖v‖^2) / C^2 := by ring
      _ ≤ ell * ‖J.adjoint v‖^2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hC)).mpr
        nlinarith [mul_le_mul_of_nonneg_left hslo hell]
      _ ≤ _ := hlo _
  · exact (hhi _).trans ((mul_le_mul_of_nonneg_left hshi hΛ).trans_eq (by ring))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_ChartData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem chart_matrix_ellipticity (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    (hA : A.toLinearMap.IsSymmetric) {C ell Λ : ℝ}
    (hC : 0 < C) (hJ : ‖J‖ ≤ C) (hD : ‖D‖ ≤ C)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v : E, ell * ‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v : E, inner ℝ v (A v) ≤ Λ * ‖v‖^2) :
    (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)).PosDef ∧
      (∀ v : E, (ell / C^2) * ‖v‖^2 ≤ inner ℝ v
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)) v)) ∧
      (∀ v : E, inner ℝ v
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)) v) ≤
          (Λ * C^2) * ‖v‖^2) := by
  have hs := OAI.Analysis.PDE.Schauder.pullback_coefficient_isSymmetric J A hA
  have hb := OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator_uniform_bounds J D A hinv hC hJ hD hell.le hΛ hlo hhi
  have hp : (OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A)).PosDef := by
    apply OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix_posDef _ hs
    intro v hv
    rw [real_inner_comm]
    exact (mul_pos (div_pos hell (sq_pos_of_pos hC))
      (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hb v).1
  refine ⟨hp, ?_, ?_⟩
  · intro v
    rw [OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ hs]
    exact (hb v).1
  · intro v
    rw [OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ hs]
    exact (hb v).2

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SchauderIsometry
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

theorem norm_fderiv_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x : E) :
    ‖fderiv ℝ (u ∘ e) x‖ ≤ ‖fderiv ℝ u (e x)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [fderiv_isometry_comp e u hu]
  simpa only [e.norm_map] using (fderiv ℝ u (e x)).le_opNorm (e v)

attribute [local instance] OAI.Analysis.PDE.Dirichlet.instNormedSpaceRealContinuousLinearMapId_solutions_2
theorem bilinear_norm_eq_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ = ‖B‖ := by
  apply le_antisymm (OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e A B h)
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e.symm B A
  intro v w
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (e.symm v) (e.symm w)).symm

theorem norm_fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x : E) :
    ‖fderiv ℝ (u ∘ e) x‖ = ‖fderiv ℝ u (e x)‖ := by
  apply le_antisymm (norm_fderiv_isometry_comp_le e u hu x)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := (fderiv ℝ (u ∘ e) x).le_opNorm (e.symm v)
  simpa only [fderiv_isometry_comp e u hu, LinearIsometryEquiv.apply_symm_apply,
    e.symm.norm_map] using h

theorem norm_second_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ = ‖fderiv ℝ (fderiv ℝ u) (e x)‖ := by
  apply bilinear_norm_eq_isometric_pullback e
  intro v w
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_SchauderIsometryEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_isometryConjugate_le (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖isometryConjugate e A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [isometryConjugate_apply, e.symm.norm_map, e.norm_map] using A.le_opNorm (e v)

@[simp] theorem norm_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖isometryConjugate e A‖ = ‖A‖ := by
  apply le_antisymm (norm_isometryConjugate_le e A)
  simpa only [isometryConjugate_symm] using norm_isometryConjugate_le e.symm (isometryConjugate e A)

theorem inner_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (v w : E) :
    inner ℝ (isometryConjugate e A v) w = inner ℝ (A (e v)) (e w) := by
  rw [← e.inner_map_map]
  simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]

theorem isometryConjugate_isSymmetric (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F)
    (hA : A.toLinearMap.IsSymmetric) : (isometryConjugate e A).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (isometryConjugate e A v) w = inner ℝ v (isometryConjugate e A w)
  have hr : inner ℝ v (isometryConjugate e A w) = inner ℝ (e v) (A (e w)) := by
    rw [← e.inner_map_map]
    simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [inner_isometryConjugate, hr]
  exact hA (e v) (e w)

section FiniteDimensional
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The genuine Hessian operator transforms by the same isometric conjugation. -/
theorem hessianOperator_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    fderiv ℝ (gradient (u ∘ e)) x =
      isometryConjugate e (fderiv ℝ (gradient u) (e x)) := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [inner_isometryConjugate]
  rw [OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient_at (hu.comp e.contDiff).contDiffAt,
    OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient_at hu.contDiffAt]
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem isometryConjugate_comp (e : E ≃ₗᵢ[ℝ] F) (A B : F →L[ℝ] F) :
    (isometryConjugate e A).comp (isometryConjugate e B) = isometryConjugate e (A.comp B) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, isometryConjugate_apply,
    LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem trace_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    LinearMap.trace ℝ E (isometryConjugate e A).toLinearMap =
      LinearMap.trace ℝ F A.toLinearMap := by
  change LinearMap.trace ℝ E (e.symm.toLinearEquiv.conj A.toLinearMap) = _
  exact LinearMap.trace_conj' _ _

/-- Exact transport of the actual nondivergence elliptic equation. -/
theorem ellipticTrace_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) (A : F → F →L[ℝ] F)
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (x : E) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ isometryConjugate e (A (e y))) (u ∘ e) x =
      OAI.Analysis.PDE.Elliptic.ellipticTrace A u (e x) := by
  unfold OAI.Analysis.PDE.Elliptic.ellipticTrace
  rw [hessianOperator_isometry_pullback e u hu, isometryConjugate_comp,
    trace_isometryConjugate]

end FiniteDimensional
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_CalculusBoundaryIsometry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

theorem isometryConjugate_adjoint (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    (isometryConjugate e A).adjoint = isometryConjugate e A.adjoint := by
  ext v
  apply ext_inner_right ℝ
  intro w
  calc
    inner ℝ ((isometryConjugate e A).adjoint v) w = inner ℝ v (isometryConjugate e A w) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℝ (e v) (A (e w)) := by
      rw [← e.inner_map_map]
      simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]
    _ = inner ℝ (A.adjoint (e v)) (e w) := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = inner ℝ (isometryConjugate e A.adjoint v) w := (inner_isometryConjugate e A.adjoint v w).symm

theorem isometryConjugate_pullback (e : E ≃ₗᵢ[ℝ] F) (J A : F →L[ℝ] F) :
    isometryConjugate e (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A) =
      OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (isometryConjugate e J) (isometryConjugate e A) := by
  unfold OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator
  rw [isometryConjugate_adjoint]
  ext v
  simp only [ContinuousLinearMap.comp_apply, isometryConjugate_apply,
    LinearIsometryEquiv.apply_symm_apply]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

/-- The separated-support Hölder extension estimate restricted to an
arbitrary set, notably a closed halfspace. No off-set bound is needed. -/
theorem holder_on_of_support_separated
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (T : Set E) (x₀ : E) {r R α C M : ℝ}
    (hrR : r < R) (hα : 0 ≤ α) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hs : ∀ x ∈ T, x ∉ closedBall x₀ r → f x = 0)
    (hb : ∀ x ∈ T, ‖f x‖ ≤ M)
    (hh : ∀ x ∈ T ∩ closedBall x₀ R, ∀ y ∈ T ∩ closedBall x₀ R,
      ‖f x-f y‖ ≤ C*‖x-y‖^α) :
    ∀ x ∈ T, ∀ y ∈ T,
      ‖f x-f y‖ ≤ (C+2*M/(R-r)^α)*‖x-y‖^α := by
  have hgap : 0 < (R-r)^α := Real.rpow_pos_of_pos (sub_pos.mpr hrR) _
  have hcoef : 0 ≤ C+2*M/(R-r)^α := by positivity
  have hout (x y : E) (hxT : x ∈ T) (hyT : y ∈ T) (hx : x ∉ closedBall x₀ R) :
      ‖f x-f y‖ ≤ (C+2*M/(R-r)^α)*‖x-y‖^α := by
    have hxr : x ∉ closedBall x₀ r := fun h ↦ hx (closedBall_subset_closedBall hrR.le h)
    rw [hs x hxT hxr]
    by_cases hy : y ∈ closedBall x₀ r
    · have hd : R-r ≤ ‖x-y‖ := by
        have hx' : R < dist x x₀ := lt_of_not_ge hx
        have ht := dist_triangle x y x₀
        have hy' : dist y x₀ ≤ r := hy
        rw [dist_eq_norm x y] at ht
        linarith only [hx',ht,hy']
      have hp := Real.rpow_le_rpow (sub_nonneg.mpr hrR.le) hd hα
      have hratio : 2*M ≤ (2*M/(R-r)^α)*‖x-y‖^α := by
        calc
          _ = (2*M/(R-r)^α)*(R-r)^α := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
      simp only [zero_sub,norm_neg]
      calc
        ‖f y‖ ≤ M := hb y hyT
        _ ≤ 2*M := by linarith only [hM]
        _ ≤ (2*M/(R-r)^α)*‖x-y‖^α := hratio
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC])
          (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [hs y hyT hy,sub_zero,norm_zero]
      positivity
  intro x hxT y hyT
  by_cases hx : x ∈ closedBall x₀ R
  · by_cases hy : y ∈ closedBall x₀ R
    · exact (hh x ⟨hxT,hx⟩ y ⟨hyT,hy⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _))
    · simpa only [norm_sub_rev] using hout y x hyT hxT hy
  · exact hout x y hxT hyT hx

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_SupportBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! On a fixed compact support, the halfspace Hölder seminorm controls Hessian size. -/

noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem hessian_zero_outside_support {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (x : E) (hx : x ∉ tsupport u) : fderiv ℝ (fderiv ℝ u) x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hh
  exact hx ((tsupport_fderiv_subset ℝ) ((tsupport_fderiv_subset ℝ) hh))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Affine
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Affine changes of variables for genuine derivatives and Hölder data. -/

noncomputable section
open Set Metric
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem second_fderiv_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 2 u) (L : E →L[ℝ] E) (x₀ x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => u (x₀ + L y))) x v w =
      fderiv ℝ (fderiv ℝ u) (x₀ + L x) (L v) (L w) := by
  let φ := fun y => x₀ + L y
  have hφ (y) : HasFDerivAt φ L y := by
    simpa only [zero_add] using (L.hasFDerivAt (x := y)).const_add x₀
  have hφc : ContDiff ℝ 2 φ := contDiff_const.add L.contDiff
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDcomp : ContDiff ℝ 1 (fderiv ℝ (u ∘ φ)) := (hu.comp hφc).fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (u ∘ φ) y w) = fun y => fderiv ℝ u (φ y) (L w) := by
    funext y
    rw [fderiv_comp y (hu.differentiable (by norm_num) _) (hφ y).differentiableAt, (hφ y).fderiv]
    rfl
  change fderiv ℝ (fderiv ℝ (u ∘ φ)) x v w = _
  rw [← fderiv_apply_const _ x w v (hDcomp.differentiable one_ne_zero x), he]
  have hfun : (fun y => fderiv ℝ u (φ y) (L w)) = (fun y => fderiv ℝ u y (L w)) ∘ φ := rfl
  rw [hfun, fderiv_comp x ((hD.clm_apply contDiff_const).differentiable one_ne_zero _)
    (hφ x).differentiableAt, (hφ x).fderiv, ContinuousLinearMap.comp_apply,
    fderiv_apply_const _ (φ x) (L w) (L v) (hD.differentiable one_ne_zero _)]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_ScaledEquiv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative affine geometry for normalized boundary balls. -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem tsupport_radialCutoff_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : tsupport (radialCutoff (E := E) r) ⊆ closedBall 0 (2 * r) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (radialCutoff_zero hr (le_of_lt (lt_of_not_ge hn)))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationUniformCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformCutoffFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformCutoffFirstSpace
attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformCutoffSecondGroup
/-- One fixed cutoff converts jet bounds on the halfball of radius two
into Hessian bounds on the entire closed halfspace. -/
theorem exists_halfspace_radial_cutoff_jet_bound (k : Fin m)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E → ℝ, ContDiff ℝ 2 v → ∀ N : ℝ, 0 ≤ N →
      C2JetHolderBoundsOn v ({x | 0 ≤ x k} ∩ closedBall 0 2) α N →
      (∀ x, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) x‖ ≤ C*N) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*v z)) y‖ ≤ C*N*‖x-y‖^α) := by
  let T : Set E := {x | 0 ≤ x k}
  let S := T ∩ closedBall (0 : E) 2
  let η : E → ℝ := OAI.Analysis.PDE.Schauder.radialCutoff (1/2)
  have hTc : IsClosed T := isClosed_le continuous_const (by fun_prop)
  have hSc : IsCompact S := (isCompact_closedBall (0 : E) 2).inter_left hTc
  have hη : ContDiff ℝ 3 η := (OAI.Analysis.PDE.Schauder.contDiff_radialCutoff _).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hs : tsupport η ⊆ closedBall (0 : E) 1 := by
    have hh : tsupport (OAI.Analysis.PDE.Schauder.radialCutoff (1/2) : E → ℝ) ⊆ closedBall 0 (2*(1/2)) :=
      OAI.Analysis.PDE.Schauder.tsupport_radialCutoff_subset (by norm_num)
    simpa only [show (2:ℝ)*(1/2)=1 by norm_num] using hh
  obtain ⟨A,hA,hηA⟩ := exists_smooth_jet_holder_bounds η hη hSc hα hα1
  refine ⟨16*A,by positivity,?_⟩
  intro v hv N hN hvN
  let f := fun z ↦ η z*v z
  let F := fderiv ℝ (fderiv ℝ f)
  obtain ⟨hFn,hFh⟩ := cutoff_hessian_bounds_on η v (hη.of_le (by norm_num)) hv
    hA.le hN hηA hvN
  have hFzero x (hx : x ∉ closedBall (0 : E) 1) : F x = 0 := by
    apply OAI.Analysis.PDE.Schauder.hessian_zero_outside_support f x
    exact fun h ↦ hx (hs (tsupport_mul_subset_left h))
  have hFnT x (hxT : x ∈ T) : ‖F x‖ ≤ 4*A*N := by
    by_cases hx : x ∈ closedBall (0 : E) 2
    · exact hFn x ⟨hxT,hx⟩
    · rw [hFzero x (fun h ↦ hx (closedBall_subset_closedBall (by norm_num : (1:ℝ)≤2) h)),norm_zero]
      positivity
  have hFhT := holder_on_of_support_separated F T 0 (r := 1) (R := 2) (by norm_num) hα
    (C := 8*A*N) (M := 4*A*N) (by positivity) (by positivity)
    (fun x _ hx ↦ hFzero x hx) hFnT hFh
  constructor
  · intro x hx
    exact (hFnT x hx).trans (by nlinarith [mul_nonneg hA.le hN])
  · intro x hx y hy
    have hh := hFhT x hx y hy
    norm_num only [show (2:ℝ)-1=1 by norm_num, Real.one_rpow, div_one] at hh
    exact hh.trans_eq (by ring)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationUniformLinear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem localization_affine_first (v : E → ℝ) (hv : ContDiff ℝ 2 v)
    (A : E →L[ℝ] E) (b x : E) :
    fderiv ℝ (fun z ↦ v (b+A z)) x = (fderiv ℝ v (b+A x)).comp A := by
  have ha : HasFDerivAt (fun z ↦ b+A z) A x := by
    simpa only [zero_add] using A.hasFDerivAt.const_add b
  exact ((hv.differentiable (by norm_num) _).hasFDerivAt.comp x ha).fderiv

attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformLinearFirstSpace
theorem localization_affine_second_norm (v : E → ℝ) (hv : ContDiff ℝ 2 v)
    (A : E →L[ℝ] E) (b x : E) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ v) (b+A x)‖*‖A‖^2 := by
  apply OAI.Analysis.PDE.Schauder.bilinear_norm_le_pullback
  exact OAI.Analysis.PDE.Schauder.second_fderiv_comp_affine v hv A b x

theorem localization_affine_second_sub_norm (v : E → ℝ) (hv : ContDiff ℝ 2 v)
    (A : E →L[ℝ] E) (b x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) x-
      fderiv ℝ (fderiv ℝ (fun z ↦ v (b+A z))) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ v) (b+A x)-fderiv ℝ (fderiv ℝ v) (b+A y)‖*‖A‖^2 := by
  apply OAI.Analysis.PDE.Schauder.bilinear_norm_le_pullback
  intro a c
  simp only [sub_apply, OAI.Analysis.PDE.Schauder.second_fderiv_comp_affine v hv A]

theorem affineJetConstant_bounds {P α : ℝ} (hP : 0 ≤ P) :
    0 < affineJetConstant P α ∧ 1 ≤ affineJetConstant P α ∧
    P ≤ affineJetConstant P α ∧ P^2 ≤ affineJetConstant P α ∧
    P^α ≤ affineJetConstant P α ∧ P^α*P ≤ affineJetConstant P α ∧
    P^α*P^2 ≤ affineJetConstant P α := by
  have hpow := Real.rpow_nonneg hP α
  have hsq := sq_nonneg P
  have h1 := mul_nonneg hpow hP
  have h2 := mul_nonneg hpow hsq
  unfold affineJetConstant
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem localization_affine_rpow (A : E →L[ℝ] E) (b x y : E)
    {P α : ℝ} (hP : 0 ≤ P) (hA : ‖A‖ ≤ P) (hα : 0 ≤ α) :
    ‖(b+A x)-(b+A y)‖^α ≤ P^α*‖x-y‖^α := by
  have he : (b+A x)-(b+A y) = A (x-y) := by rw [map_sub]; abel
  rw [he, ← Real.mul_rpow hP (norm_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) hα

/-- Bounded affine precomposition preserves all three Hölder jet bounds,
with a constant depending only on the upper bound for the linear part. -/
theorem C2JetHolderBoundsOn.affine_uniform
    {v : E → ℝ} (hv : ContDiff ℝ 2 v) {S T : Set E} {α N P : ℝ}
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hα : 0 ≤ α)
    (hb : C2JetHolderBoundsOn v S α N) (A : E →L[ℝ] E) (b : E)
    (hA : ‖A‖ ≤ P) (himage : MapsTo (fun z ↦ b+A z) T S) :
    C2JetHolderBoundsOn (fun z ↦ v (b+A z)) T α (affineJetConstant P α*N) := by
  obtain ⟨_,hq0,hq1,hq2,hqa,hqa1,hqa2⟩ := affineJetConstant_bounds (α := α) hP
  have hA2 : ‖A‖^2 ≤ P^2 := pow_le_pow_left₀ (norm_nonneg _) hA 2
  have hd x y := localization_affine_rpow A b x y hP hA hα
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    apply (hb.value _ (himage hx)).trans
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hq0 hN)
  · intro x hx
    rw [localization_affine_first v hv A]
    calc
      _ ≤ ‖fderiv ℝ v (b+A x)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ N*P := mul_le_mul (hb.first _ (himage hx)) hA (norm_nonneg _) hN
      _ = P*N := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq1 hN
  · intro x hx
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) (b+A x)‖*‖A‖^2 := localization_affine_second_norm v hv A b x
      _ ≤ N*P^2 := mul_le_mul (hb.second _ (himage hx)) hA2 (sq_nonneg _) hN
      _ = P^2*N := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hq2 hN
  · intro x hx y hy
    calc
      _ ≤ N*‖(b+A x)-(b+A y)‖^α := hb.value_sub _ (himage hx) _ (himage hy)
      _ ≤ N*(P^α*‖x-y‖^α) := mul_le_mul_of_nonneg_left (hd x y) hN
      _ = (P^α*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    rw [localization_affine_first v hv A,localization_affine_first v hv A]
    have he : (fderiv ℝ v (b+A x)).comp A-(fderiv ℝ v (b+A y)).comp A =
        (fderiv ℝ v (b+A x)-fderiv ℝ v (b+A y)).comp A := by ext z; rfl
    rw [he]
    calc
      _ ≤ ‖fderiv ℝ v (b+A x)-fderiv ℝ v (b+A y)‖*‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (N*‖(b+A x)-(b+A y)‖^α)*P := mul_le_mul
        (hb.first_sub _ (himage hx) _ (himage hy)) hA (norm_nonneg _)
        (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (N*(P^α*‖x-y‖^α))*P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd x y) hN) hP
      _ = (P^α*P*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa1 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx y hy
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) (b+A x)-fderiv ℝ (fderiv ℝ v) (b+A y)‖*‖A‖^2 :=
        localization_affine_second_sub_norm v hv A b x y
      _ ≤ (N*‖(b+A x)-(b+A y)‖^α)*P^2 := mul_le_mul
        (hb.second_sub _ (himage hx) _ (himage hy)) hA2 (sq_nonneg _)
        (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ (N*(P^α*‖x-y‖^α))*P^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hd x y) hN) (sq_nonneg _)
      _ = (P^α*P^2*N)*‖x-y‖^α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hqa2 hN)
        (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Periodic_Chart_LocalizationUniform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem normalized_linear_mapsTo_halfball (k : Fin m) (L : E →L[ℝ] E)
    {r K R : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hL : ‖L‖ ≤ K)
    (hrK : r*K < R/2) (hp : MapsTo L {x | 0 ≤ x k} {x | 0 ≤ x k}) :
    MapsTo (fun z ↦ L (r • z)) ({x | 0 ≤ x k} ∩ closedBall 0 2)
      ({x | 0 ≤ x k} ∩ closedBall 0 R) := by
  intro x hx
  constructor
  · apply hp
    change 0 ≤ (r • x) k
    simp only [PiLp.smul_apply,smul_eq_mul]
    exact mul_nonneg hr hx.1
  · have hxnorm : ‖x‖ ≤ 2 := by simpa only [mem_closedBall,dist_zero_right] using hx.2
    rw [mem_closedBall,dist_zero_right]
    calc
      _ ≤ ‖L‖*‖r • x‖ := L.le_opNorm _
      _ = ‖L‖*(r*‖x‖) := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
      _ ≤ K*(r*2) := mul_le_mul hL (mul_le_mul_of_nonneg_left hxnorm hr)
        (mul_nonneg hr (norm_nonneg _)) hK
      _ ≤ R := by nlinarith

attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformChartFirstGroup
attribute [local instance] OAI.Analysis.PDE.Dirichlet.uniformChartFirstSpace
/-- Uniform localization for every bounded halfspace-preserving linear
change of variables. The constant precedes the linear map and solution. -/
theorem exists_uniform_halfspace_chart_hessian_bound
    (k : Fin m) (G : E → E) (hG : ContDiff ℝ 3 G)
    {R r K : ℝ} (_ : 0 < R) (hr : 0 < r) (hK : 0 ≤ K) (hrK : r*K < R/2)
    {Ω Kset : Set E} (himage : MapsTo G ({x | 0 ≤ x k} ∩ closedBall 0 R) Kset)
    {hΩK : Ω ⊆ Kset} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : E →L[ℝ] E, ‖L‖ ≤ K →
      MapsTo L {x | 0 ≤ x k} {x | 0 ≤ x k} →
      ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) x‖ ≤ C*‖U‖) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  let S : Set E := {x | 0 ≤ x k} ∩ closedBall 0 R
  have hHc : IsClosed ({x : E | 0 ≤ x k}) := isClosed_le continuous_const (by fun_prop)
  have hHv : Convex ℝ ({x : E | 0 ≤ x k}) := by
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x+b • y) k
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hSc : IsCompact S := (isCompact_closedBall (0 : E) R).inter_left hHc
  have hSv : Convex ℝ S := hHv.inter (convex_closedBall 0 R)
  obtain ⟨B,hB,hGB⟩ := exists_chart_jet_holder_bound G hG hSc hSv himage
    (hΩK := hΩK) hα hα1
  obtain ⟨D,hD,hcut⟩ := exists_halfspace_radial_cutoff_jet_bound k hα hα1
  let P := r*K
  have hP : 0 ≤ P := mul_nonneg hr.le hK
  let Q := affineJetConstant P α
  have hQ : 0 < Q := (affineJetConstant_bounds (α := α) hP).1
  refine ⟨D*(Q*B),by positivity,?_⟩
  intro L hL hp u hu U hU₀ hU₁ hU₂
  let A : E →L[ℝ] E := r • L
  have hA : ‖A‖ ≤ P := by
    dsimp [A,P]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hL hr.le
  have hmap : MapsTo (fun z ↦ (0 : E)+A z) ({x | 0 ≤ x k} ∩ closedBall 0 2) S := by
    simpa only [zero_add,A,smul_apply,map_smul] using
      normalized_linear_mapsTo_halfball k L hr.le hK hL hrK hp
  let v := fun z ↦ u (G z)
  have hv : ContDiff ℝ 2 v := hu.comp (hG.of_le (by norm_num))
  have hbase : C2JetHolderBoundsOn v S α (B*‖U‖) := hGB u hu U hU₀ hU₁ hU₂
  have hpull := hbase.affine_uniform hv (mul_nonneg hB.le (norm_nonneg U)) hP hα A 0 hA hmap
  have hvc : ContDiff ℝ 2 (fun z ↦ v ((0:E)+A z)) := hv.comp (contDiff_const.add A.contDiff)
  have hh := hcut (fun z ↦ v ((0:E)+A z)) hvc (Q*(B*‖U‖)) (by positivity) hpull
  simpa only [v,zero_add,A,smul_apply,map_smul,mul_assoc] using hh

/-- Coordinate-preserving equivalences used in boundary normalization
are covered by the same uniform constant; no inverse norm is required. -/
theorem exists_uniform_halfspace_equiv_chart_hessian_bound
    (k : Fin m) (G : E → E) (hG : ContDiff ℝ 3 G)
    {R r K : ℝ} (hR : 0 < R) (hr : 0 < r) (hK : 0 ≤ K) (hrK : r*K < R/2)
    {Ω Kset : Set E} (himage : MapsTo G ({x | 0 ≤ x k} ∩ closedBall 0 R) Kset)
    {hΩK : Ω ⊆ Kset} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : E ≃L[ℝ] E, ‖L.toContinuousLinearMap‖ ≤ K →
      (∃ c : ℝ, 0 < c ∧ ∀ z : E, (L z) k = c*z k) →
      ∀ u : E → ℝ, ContDiff ℝ 2 u → ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α,
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : Kset, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      (∀ x, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) x‖ ≤ C*‖U‖) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) x-
          fderiv ℝ (fderiv ℝ (fun z ↦ OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z*u (G (L (r • z))))) y‖ ≤ C*‖U‖*‖x-y‖^α) := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_halfspace_chart_hessian_bound k G hG hR hr hK hrK
    himage (hΩK := hΩK) hα hα1
  refine ⟨C,hC,?_⟩
  intro L hL ⟨c,hc,he⟩
  apply hbound L.toContinuousLinearMap hL
  intro z hz
  change 0 ≤ (L z) k
  rw [he]
  exact mul_nonneg hc.le hz

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_VectorField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact differentiation by a variable vector field.  Unlike a rigid-motion
commutator, this retains the curvature terms needed for a boundary chart. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet InnerProductSpace Filter
open scoped Topology

section Elliptic
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem ellipticTrace_eq_hessian_sum (A : E → E →L[ℝ] E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    ellipticTrace A f x = ∑ i, fderiv ℝ (fderiv ℝ f) x
      (A x (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E i) := by
  let b := stdOrthonormalBasis ℝ E
  change LinearMap.trace ℝ E ((A x).toLinearMap * (fderiv ℝ (gradient f) x).toLinearMap) = _
  rw [LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (fderiv ℝ (gradient f) x (A x (b i))) = _
  rw [real_inner_comm, inner_fderiv_gradient_at hf]

theorem ellipticTrace_fieldDerivative (A : E → E →L[ℝ] E) {f : E → ℝ} {T : E → E}
    (hf : ContDiff ℝ 3 f) (hT : ContDiff ℝ 2 T) (x : E) :
    ellipticTrace A (fieldDerivative f T) x =
      ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative f (T x)) x + fieldCommutator A f T x := by
  rw [ellipticTrace_eq_hessian_sum A
      (contDiff_fieldDerivative hf hT (by norm_num)).contDiffAt,
    ellipticTrace_eq_hessian_sum A
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hf (by norm_num : (2 : WithTop ENat) + 1 ≤ 3) (T x)).contDiffAt]
  simp only [hessian_fieldDerivative hf hT, OAI.Analysis.PDE.Dirichlet.hessian_directionalDerivative hf, fieldCommutator,
    Finset.sum_add_distrib]
  ring

end Elliptic

/-- Exact differentiated log-Moore equation, with no third derivative on
the right side. -/
theorem log_equation_fieldDerivative_eq {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hu : ContDiff ℝ 3 u) (hT : ContDiff ℝ 2 T) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      =ᶠ[𝓝 x] f) :
    ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (fieldDerivative u T) x = fderiv ℝ f x (T x) / f x +
        fieldCommutator (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) u T x := by
  rw [ellipticTrace_fieldDerivative _ hu hT,
    OAI.Analysis.PDE.Dirichlet.logRealOperator_linearization _ (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) _),
    OAI.Analysis.PDE.Dirichlet.mooreLinearization_directional_eq hu (T x) hf heq, heq.eq_of_nhds]
  rfl

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_CommutatorHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

section Commutator

attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorFieldGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorFieldSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorFieldSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.commutatorFieldSecondSpace
theorem value_holderFieldCommutator (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (A J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderFieldCommutator hα D H A J K) x =
      ∑ i, let b := stdOrthonormalBasis ℝ E i
        OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x b) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x b) +
        OAI.Analysis.Normed.Function.Holder.HolderMap.value H x b (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x b)) +
        OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x b) b) := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM (holderFieldCommutator hα D H A J K) x = _
  simp [holderFieldCommutator, map_sum, OAI.Analysis.Normed.Function.Holder.HolderMap.value_add]

theorem holderFieldCommutator_norm_le (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (A J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α) :
    ‖holderFieldCommutator hα D H A J K‖ ≤
      Module.finrank ℝ E * (8 * ‖H‖ * ‖A‖ * ‖J‖ + 4 * ‖D‖ * ‖A‖ * ‖K‖) := by
  unfold holderFieldCommutator
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E),
        (8 * ‖H‖ * ‖A‖ * ‖J‖ + 4 * ‖D‖ * ‖A‖ * ‖K‖) := by
      apply Finset.sum_le_sum
      intro i _
      let b := stdOrthonormalBasis ℝ E i
      have hb : ‖b‖ ≤ 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i |>.le
      have h1 : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα H (holderEvaluate A b))
          (holderEvaluate J b)‖ ≤ 4 * ‖H‖ * ‖A‖ * ‖J‖ := by
        apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
        calc
          _ ≤ 2 * (2 * ‖H‖ * ‖A‖) * ‖J‖ := by
            gcongr
            · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
                (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hb) (by positivity))
            · exact holderEvaluate_norm_le J hb
          _ = _ := by ring
      have h2 : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (holderEvaluate H b)
          (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα J (holderEvaluate A b))‖ ≤ 4 * ‖H‖ * ‖A‖ * ‖J‖ := by
        apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
        calc
          _ ≤ 2 * ‖H‖ * (2 * ‖J‖ * ‖A‖) := by
            gcongr
            · exact holderEvaluate_norm_le H hb
            · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
                (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hb) (by positivity))
          _ = _ := by ring
      have h3 : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D
          (holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα K (holderEvaluate A b)) b)‖ ≤
          4 * ‖D‖ * ‖A‖ * ‖K‖ := by
        apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
        calc
          _ ≤ 2 * ‖D‖ * (2 * ‖K‖ * ‖A‖) := by
            gcongr
            exact (holderEvaluate_norm_le _ hb).trans
              ((OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
                (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hb) (by positivity)))
          _ = _ := by ring
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Commutator
end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_Source
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The genuine vector-field commutator has a uniformly controlled
Hölder extension to a closed chart for every bounded C²,α potential.
No third derivatives of the potential occur in the bound. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω K S : Set E} {hΩK : Ω ⊆ K} {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.sourceFieldGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.sourceFieldSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.sourceFieldSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.sourceFieldSecondSpace
theorem exists_chart_commutator_holder_interior (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΩ : IsOpen Ω) (hS : IsOpen S) (hconv : Convex ℝ S)
    {G : E → E} (hG : ContDiff ℝ 1 G)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (A J : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E) α)
    (T₂ : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E →L[ℝ] E) α)
    (a : E → E →L[ℝ] E) (T : E → E)
    (hA : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A ⟨x, subset_closure hx⟩ = a (G x))
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ T (G x))
    (hT₂ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T₂ x = fderiv ℝ (fderiv ℝ T) (G x)) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x : E, ∀ hx : x ∈ S,
        OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩ =
          fieldCommutator a (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) T (G x)) ∧
      ‖R‖ ≤ Module.finrank ℝ E *
        (8 * (max 1 (L^α) * ‖U‖) * ‖A‖ * ‖J‖ +
          4 * (max 1 L * ‖U‖) * ‖A‖ * ‖T₂‖) := by
  obtain ⟨D, hD, hnD⟩ := U.exists_chart_first_holder hS hconv hG hGK hGΩ
    hL hDG hα hα1 hdiam
  have hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable one_ne_zero z) hDG hconv.closure hy hx
  obtain ⟨H, hH, hnH⟩ := U.exists_chart_second_holder hG.continuous hGK hL hLip hα
  refine ⟨holderFieldCommutator hα D H A J T₂, ?_, ?_⟩
  · intro x hx
    rw [value_holderFieldCommutator]
    have hj := U.genuine_derivatives hΩ (hGΩ hx)
    simp only [hD, hH, hA x hx, hJ, hT₂, fieldCommutator, hj.1, hj.2]
  · apply (holderFieldCommutator_norm_le hα D H A J T₂).trans
    gcongr

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Chart_DriftSource
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The drift in a differentiated curved-chart equation is controlled by
the original C²,α jets. It does not cost a third derivative. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceEndGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceEndSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceEndSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.chartDriftSourceEndSecondSpace
omit [FiniteDimensional ℝ E] in
theorem value_holderChartDirectionalDrift (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (e : E) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderChartDirectionalDrift hα D H J K V e) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x (OAI.Analysis.Normed.Function.Holder.HolderMap.value V x)) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x e) +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value K x (OAI.Analysis.Normed.Function.Holder.HolderMap.value V x) e) := rfl

omit [FiniteDimensional ℝ E] in
theorem holderChartDirectionalDrift_norm_le (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (K : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {e : E} (he : ‖e‖ ≤ 1) :
    ‖holderChartDirectionalDrift hα D H J K V e‖ ≤
      8 * ‖H‖ * ‖J‖^2 * ‖V‖ + 4 * ‖D‖ * ‖K‖ * ‖V‖ := by
  unfold holderChartDirectionalDrift
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2 * (2 * ‖H‖ * (2 * ‖J‖ * ‖V‖)) * ‖J‖ := by
        gcongr
        · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
            (mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα J V) (by positivity))
        · exact holderEvaluate_norm_le J he
      _ = _ := by ring
  · apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    calc
      _ ≤ 2 * ‖D‖ * (2 * ‖K‖ * ‖V‖) := by
        gcongr
        exact (holderEvaluate_norm_le _ he).trans (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα K V)
      _ = _ := by ring

omit [FiniteDimensional ℝ E] in
theorem chart_directional_drift_formula {u : E → ℝ} {G : E → E} {x : E}
    (hu : ContDiffAt ℝ 2 u (G x)) (hG : ContDiffAt ℝ 2 G x) (e v : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun y => u (G y)) z e) x v =
      fderiv ℝ (fderiv ℝ u) (G x) (fderiv ℝ G x v) (fderiv ℝ G x e) +
      fderiv ℝ u (G x) (fderiv ℝ (fderiv ℝ G) x v e) := by
  have hh : ContDiffAt ℝ 2 (fun y => u (G y)) x := hu.comp x hG
  have hd := ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const e x)
  rw [hd.fderiv]
  simpa using
    second_fderiv_comp hu hG v e

omit [FiniteDimensional ℝ E] in
theorem exists_chart_directional_drift_holder_interior {Ω K₀ S : Set E} {hΩK : Ω ⊆ K₀}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (hS : IsOpen S) (hconv : Convex ℝ S)
    {G : E → E} (hG : ContDiff ℝ 2 G)
    (hGK : MapsTo G (closure S) K₀) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E) α)
    (K : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (E →L[ℝ] E →L[ℝ] E) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) E α) (v : E → E)
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ G x)
    (hK : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value K x = fderiv ℝ (fderiv ℝ G) x)
    (hV : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V ⟨x, subset_closure hx⟩ = v x)
    {e : E} (he : ‖e‖ ≤ 1) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x : E, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩ =
        fderiv ℝ (fun z => fderiv ℝ (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) z e) x (v x)) ∧
      ‖R‖ ≤ 8 * (max 1 (L^α) * ‖U‖) * ‖J‖^2 * ‖V‖ +
        4 * (max 1 L * ‖U‖) * ‖K‖ * ‖V‖ := by
  obtain ⟨D, hD, hnD⟩ := U.exists_chart_first_holder hS hconv (hG.of_le (by norm_num))
    hGK hGΩ hL hDG hα hα1 hdiam
  have hLip : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖G x-G y‖ ≤ L*‖x-y‖ := by
    intro x hx y hy
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hG.differentiable (by norm_num) z) hDG hconv.closure hy hx
  obtain ⟨H, hH, hnH⟩ := U.exists_chart_second_holder hG.continuous hGK hL hLip hα
  refine ⟨holderChartDirectionalDrift hα D H J K V e, ?_, ?_⟩
  · intro x hx
    have hu := (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ U).contDiffAt (hΩ.mem_nhds (hGΩ hx))
    rw [value_holderChartDirectionalDrift, chart_directional_drift_formula hu hG.contDiffAt]
    have hj := U.genuine_derivatives hΩ (hGΩ hx)
    simp only [hD, hH, hJ, hK, hV x hx, hj.1, hj.2]
  · apply (holderChartDirectionalDrift_norm_le hα D H J K V he).trans
    gcongr

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_DifferentiatedOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact differentiation of the real elliptic equation used in the
second boundary bootstrap. All derivatives are actual Fréchet derivatives. -/

noncomputable section
open Filter Set
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Tangential differentiation preserves homogeneous Dirichlet data in
flat coordinates. This supplies the boundary condition at each bootstrap. -/
theorem directionalDerivative_zero_on_hyperplane
    {u : EuclideanSpace ℝ I → ℝ} {U : Set (EuclideanSpace ℝ I)}
    (hU : IsOpen U) (ell : EuclideanSpace ℝ I →L[ℝ] ℝ) (c : ℝ)
    (hz : ∀ z ∈ U, ell z = c → u z = 0)
    {x v : EuclideanSpace ℝ I} (hx : x ∈ U) (hxc : ell x = c)
    (hv : ell v = 0) (hu : DifferentiableAt ℝ u x) : OAI.Analysis.PDE.Dirichlet.directionalDerivative u v x = 0 := by
  have hp : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hd : HasDerivAt (fun t : ℝ => u (x+t • v)) (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v x) 0 :=
    hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp (by simp)
  have he : (fun t : ℝ => u (x+t • v)) =ᶠ[𝓝 0] (fun _ => (0 : ℝ)) := by
    have hpn : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
      simpa using hp.continuousAt.tendsto
    filter_upwards [hpn.eventually (hU.mem_nhds hx)] with t ht
    exact hz _ ht (by simp only [map_add, map_smul, hv, smul_zero, add_zero, hxc])
  exact hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he)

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
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_ThirdJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

attribute [local instance] OAI.Analysis.PDE.Schauder.thirdJetFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.thirdJetFirstSpace
theorem norm_fderiv_directional_le (u : E → ℝ) (hu : ContDiff ℝ 2 u) (v x : E) :
    ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x‖ ≤ ‖fderiv ℝ (fderiv ℝ u) x‖*‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  change ‖OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) z x‖ ≤ _
  rw [OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hu]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ u) x z‖*‖v‖ := (fderiv ℝ (fderiv ℝ u) x z).le_opNorm v
    _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖*‖z‖)*‖v‖ :=
      mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ u) x).le_opNorm z) (norm_nonneg _)
    _ = _ := by ring

attribute [local instance] OAI.Analysis.PDE.Schauder.thirdJetSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.thirdJetSecondSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.thirdJetThirdGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.thirdJetThirdSpace
/-- A directional derivative's actual C²,α jet is controlled by the lower
jets of the original function and its actual third-derivative Hölder field.
The third-order norm is not assumed uniformly bounded. -/
theorem exists_directional_C2Holder {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    {α Q : ℝ} (hα : 0 ≤ α) (hQ : 0 ≤ Q) (u : E → ℝ) (hu : ContDiff ℝ 3 u)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)
    (h₁ : ∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ Q)
    (h₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Q)
    (v : E) (hv : ‖v‖ ≤ 1) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ Q+‖T‖ ∧
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = OAI.Analysis.PDE.Dirichlet.directionalDerivative u v x) ∧
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x) ∧
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x) := by
  let w := OAI.Analysis.PDE.Dirichlet.directionalDerivative u v
  have hw : ContDiff ℝ 2 w := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) v
  have hw₀ : ∀ x ∈ K, ‖w x‖ ≤ Q := by
    intro x hx
    exact ((fderiv ℝ u x).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by simpa only [mul_one] using h₁ x hx))
  have hw₁ : ∀ x ∈ K, ‖fderiv ℝ w x‖ ≤ Q := by
    intro x hx
    exact (norm_fderiv_directional_le u (hu.of_le (by norm_num)) v x).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by simpa only [mul_one] using h₂ x hx))
  have hw₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ ‖T‖ := by
    intro x hx
    rw [← OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu, ← hT ⟨x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨x,hx⟩).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
        (by simpa only [mul_one] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T ⟨x,hx⟩))
  have hwh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ w) x-fderiv ℝ (fderiv ℝ w) y‖ ≤ ‖T‖*(dist x y)^α := by
    intro x hx y hy
    rw [← OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu, ← OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu,
      ← hT ⟨x,hx⟩, ← hT ⟨y,hy⟩, ← sub_apply]
    exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨x,hx⟩-OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨y,hy⟩).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
        (by simpa only [mul_one, Subtype.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T ⟨x,hx⟩ ⟨y,hy⟩))
  let U := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff hΩ hΩK hα w hw hw₀ hw₁ hw₂ hwh
  refine ⟨U, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (add_nonneg hQ (norm_nonneg _))
  · intro x
    exact (hw₀ x x.property).trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro x
    exact (hw₁ x x.property).trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro x
    exact (hw₂ x x.property).trans (le_add_of_nonneg_left hQ)
  · intro x y
    exact (hwh x x.property y y.property).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hQ) (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_NormSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The boundary third-order estimate with the actual global third-jet norm
as its small error. The artificial cutoff seminorm has been eliminated. -/

noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdNormFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdNormThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdNormThirdSpace
theorem exists_third_directional_cutoff (k : Fin m)
    {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ K)
    {α r M : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hr : 0 < r) (hM : 0 ≤ M)
    (hrM : r*M < (1/2 : ℝ)/2) :
    ∃ CH > 0, ∀ L : E ≃L[ℝ] E, ‖L.toContinuousLinearMap‖ ≤ M →
      (∃ c > 0, ∀ z : E, L z k = c*z k) →
      ∀ u : E → ℝ, ContDiff ℝ 3 u → ∀ V, 0 ≤ V →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V) →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V) →
      ∀ i : Fin m, ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
            OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (L (r • z)))) x -
          fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
            OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (L (r • z)))) y‖ ≤
              (CH*(V+‖T‖))*‖x-y‖^α := by
  have himage : MapsTo (id : E → E) ({x | 0 ≤ x k} ∩ closedBall 0 (1/2)) K := by
    intro x hx
    exact hinclude ⟨hx.2, hx.1⟩
  obtain ⟨CH, hCH, hcutoff⟩ := OAI.Analysis.PDE.Dirichlet.exists_uniform_halfspace_equiv_chart_hessian_bound
    k (id : E → E) contDiff_id (by norm_num : (0 : ℝ) < 1/2) hr hM
      hrM himage (hΩK := hΩK) hα hα1
  refine ⟨CH, hCH, ?_⟩
  intro L hL hLplane u hu V hV T hT hDu hD₂u i
  obtain ⟨U, hUn, hU0, hU1, hU2⟩ := OAI.Analysis.PDE.Schauder.exists_directional_C2Holder hΩ hΩK hα hV
    u hu T hT hDu hD₂u (EuclideanSpace.single i 1) (by simp)
  have hw : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) _
  have hh := (hcutoff L hL hLplane _ hw U hU0 hU1 hU2).2
  intro x hx y hy
  apply (show _ ≤ CH*‖U‖*‖x-y‖^α by simpa only [id_eq] using hh x hx y hy).trans
  gcongr

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdNormFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdNormSecondSpace
theorem boundary_third_norm_schauder (hm : 3 ≤ m) (k : Fin m)
    {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ K)
    {α ell Λ N μ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hμ : 0 < μ) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α, ‖A‖ ≤ N →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0).PosDef →
      (∀ v : E, ell*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0) v)) →
      (∀ v : E, inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0) v) ≤ Λ*‖v‖^2) →
      (∀ x ∈ ball 0 (1/8), 0 ≤ x k → μ ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value A x k k) →
      ∀ u : E → ℝ, ContDiff ℝ 4 u →
      (∀ i, i ≠ k → ∀ x ∈ ball 0 (1/8), x k = 0 →
        OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x = 0) →
      ∀ F : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α, ∀ B V, 0 ≤ B → 0 ≤ V →
      (∀ i, ‖F i‖ ≤ B) →
      (∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ V) →
      (∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ V) →
      (∀ i, ∀ x ∈ ball 0 (1/8), 0 < x k →
        OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A)
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x) →
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) →
      (∀ x ∈ ball 0 δ, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ ε*‖T‖+D*(B+V)) ∧
      ∀ x ∈ ball 0 δ, 0 ≤ x k → ∀ y ∈ ball 0 δ, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
          (ε*‖T‖+D*(B+V))*‖x-y‖^α := by
  obtain ⟨r, hr, hrone, hrnear, δ, hδ, hlocal⟩ :=
    uniform_boundary_third_schauder hm k hα hα1 hell hΛ hN hμ (by norm_num : (0 : ℝ) < 1/8)
  have hrK : r*Real.sqrt Λ < (1/2 : ℝ)/2 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < Real.sqrt Λ+1)).mp hrnear
    nlinarith
  obtain ⟨CH, hCH, hcutoff⟩ := exists_third_directional_cutoff k hΩ hΩK hinclude
    hα.le hα1.le hr (Real.sqrt_nonneg Λ) hrK
  refine ⟨δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hlocal⟩ := hlocal (ε/(CH+1)) (div_pos hε (by positivity))
  refine ⟨D₀+ε+1, by positivity, ?_⟩
  intro A hAn hA hlo hhi hdiag u hu hz F B V hB hV hFn hDu hD₂u he T hT
  obtain ⟨L, hLplane, hL, hLi, hestimate⟩ :=
    hlocal A hAn 0 (by simp) hA hlo hhi hdiag
  have hsmallK (x : E) (hx : x ∈ ball 0 (1/8)) (hxk : 0 ≤ x k) : x ∈ K :=
    hinclude ⟨(closedBall_subset_closedBall (by norm_num)) (ball_subset_closedBall hx), hxk⟩
  have hcut (i : Fin m) : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
          OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (0+L (r • z)))) x -
        fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
          OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (0+L (r • z)))) y‖ ≤
            (CH*(V+‖T‖))*‖x-y‖^α := by
    simpa only [zero_add] using
      hcutoff L hL hLplane u (hu.of_le (by norm_num)) V hV T hT hDu hD₂u i
  have hbound (i) (hi : i ≠ k) (x : E) (hx : x ∈ ball 0 (1/8)) (hxk : 0 ≤ x k) :
      |OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x| ≤ V := by
    have hh := (fderiv ℝ u x).le_opNorm (EuclideanSpace.single i 1)
    have hh' : |OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x| ≤ ‖fderiv ℝ u x‖ := by
      simpa only [OAI.Analysis.PDE.Dirichlet.directionalDerivative, Real.norm_eq_abs,
        PiLp.norm_single, abs_one, mul_one] using hh
    exact hh'.trans (hDu x (hsmallK x hx hxk))
  obtain ⟨hpoint, hholder⟩ := hestimate u hu hz F (CH*(V+‖T‖)) V B
    (by positivity) hV hB hFn hbound he (fun i _ => hcut i)
  have hbudget : ε/(CH+1)*(CH*(V+‖T‖))+D₀*(B+V) ≤ ε*‖T‖+(D₀+ε+1)*(B+V) := by
    have hc : CH/(CH+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hs : ε/(CH+1)*(CH*(V+‖T‖)) ≤ ε*(V+‖T‖) := by
      calc
        _ = (CH/(CH+1))*(ε*(V+‖T‖)) := by ring
        _ ≤ 1*(ε*(V+‖T‖)) := mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := one_mul _
    nlinarith
  constructor
  · intro x hx hxk
    exact (hpoint x hx hxk).trans hbudget
  · intro x hx hxk y hy hyk
    exact (hholder x hx hxk y hy hyk).trans
      (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) α))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_VectorFieldLocal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Filter Set
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

theorem fieldDerivative_congr_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {T R : E → E} {x : E}
    (hu : u =ᶠ[𝓝 x] v) (hT : T =ᶠ[𝓝 x] R) :
    fieldDerivative u T =ᶠ[𝓝 x] fieldDerivative v R := by
  filter_upwards [hu.fderiv (𝕜 := ℝ), hT] with y hy hz
  simp only [fieldDerivative, hy, hz]

/-- The exact equation only requires C³ at the interior point. -/
theorem log_equation_fieldDerivative_eq_at {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} (hu : ContDiffAt ℝ 3 u x) (hT : ContDiffAt ℝ 2 T x)
    (hf : DifferentiableAt ℝ f x)
    (heq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f) :
    ellipticTrace (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (fieldDerivative u T) x = fderiv ℝ f x (T x) / f x +
        fieldCommutator (fun y => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) u T x := by
  obtain ⟨v, hv, hvu⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hu
  obtain ⟨R, hR, hRT⟩ := exists_contDiff_extension_near_compact
    (K := {x}) isCompact_singleton (fun y hy => by simpa using (mem_singleton_iff.mp hy) ▸ hT)
  have hRT := hRT x (mem_singleton x)
  have hHv := OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hvu
  have hveq : (fun y => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v y)) =ᶠ[𝓝 x] f := by
    filter_upwards [hvu.eventuallyEq_nhds, heq] with y hy hz
    rwa [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hy]
  have h := log_equation_fieldDerivative_eq hv hR hf hveq
  rw [ellipticTrace_congr_germ _ (fieldDerivative_congr_germ hvu hRT)] at h
  have hD := hvu.fderiv_eq (𝕜 := ℝ)
  have hDD := (hvu.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  have hDT := hRT.fderiv_eq (𝕜 := ℝ)
  have hDDT := (hRT.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simpa only [ellipticTrace, fieldCommutator, hHv, hD, hDD, hDT, hDDT, hRT.eq_of_nhds] using h

/-- The tangent derivative in flat coordinates is the pullback of an actual
variable-field derivative in the physical coordinates. -/
theorem chart_field_comp_germ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {G P : E → E} {u : E → ℝ} {y : E} (e : E)
    (hG : Differentiable ℝ G) (hu : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u (G z))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id) :
    (fun z => fieldDerivative u (chartTangentField G P e) (G z)) =ᶠ[𝓝 y]
      (fun z => fderiv ℝ (fun q => u (G q)) z e) := by
  filter_upwards [hu, hinv] with z hz hi
  have hd : fderiv ℝ (fun q => u (G q)) z =
      (fderiv ℝ u (G z)).comp (fderiv ℝ G z) :=
    (hz.hasFDerivAt.comp z (hG z).hasFDerivAt).fderiv
  simp only [hd, fieldDerivative, chartTangentField, hi, id_eq, ContinuousLinearMap.comp_apply]

/-- The differentiated nonlinear equation in the genuine curved-boundary
chart. Its second-order operator has the transformed coefficient, and the
only additional first-order term is the explicitly computed chart drift. -/
theorem log_equation_chart_tangent {n : ℕ}
    {u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {G P : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P) (e y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hu : ContDiffAt ℝ 3 u (G y)) (hf : DifferentiableAt ℝ f (G y))
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 y] id)
    (heq : (fun z => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G y)] f) :
    let A := fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)
    let w := fun z => fderiv ℝ (fun q => u (G q)) z e
    ellipticTrace (fun z => pullbackEllipticOperator (fderiv ℝ P (G z)) (A (G z))) w y =
      fderiv ℝ f (G y) (fderiv ℝ G y e) / f (G y) +
      fieldCommutator A u (chartTangentField G P e) (G y) +
      fderiv ℝ w y (inverseChartDrift A G P y) := by
  dsimp only
  let T := chartTangentField G P e
  let A := fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)
  have hT : ContDiff ℝ 2 T := contDiff_chartTangentField hG hP e
  have hW : ContDiffAt ℝ 2 (fieldDerivative u T) (G y) :=
    (hu.fderiv_right (by norm_num)).clm_apply hT.contDiffAt
  have hUn : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ u (G z) := by
    have hn : ∀ᶠ z in 𝓝 (G y), ContDiffAt ℝ 3 u z := hu.eventually (by norm_num)
    filter_upwards [hG.continuous.continuousAt.tendsto.eventually hn] with z hz
    exact hz.differentiableAt (by norm_num)
  have hw := chart_field_comp_germ e (hG.differentiable (by norm_num)) hUn hinv
  have hchange := ellipticTrace_inverse_chart_with_drift A
    (hP.differentiable (by norm_num) (G y)) (hG.of_le (by norm_num)).contDiffAt hW hinv
  rw [ellipticTrace_congr_germ _ hw, hw.fderiv_eq (𝕜 := ℝ)] at hchange
  rw [log_equation_fieldDerivative_eq_at hu hT.contDiffAt hf heq] at hchange
  have hTy : T (G y) = fderiv ℝ G y e := by
    simp only [T, chartTangentField, hinv.eq_of_nhds, id_eq]
  simpa only [hTy, T, A] using hchange

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_TraceHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The prescribed boundary extension contributes an explicit controlled
Hölder source when subtracted from a differentiated chart equation. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryTraceHolderSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryTraceHolderSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryTraceHolderEndGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryTraceHolderEndSpace
theorem value_holderEllipticTrace (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderEllipticTrace hα A H) x =
      ∑ i, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x (stdOrthonormalBasis ℝ E i))
        (stdOrthonormalBasis ℝ E i) := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM (holderEllipticTrace hα A H) x = _
  simp [holderEllipticTrace, map_sum]

theorem holderEllipticTrace_norm_le (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α) :
    ‖holderEllipticTrace hα A H‖ ≤ (Module.finrank ℝ E : ℝ) * (2 * ‖H‖ * ‖A‖) := by
  unfold holderEllipticTrace
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), 2 * ‖H‖ * ‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hi : ‖stdOrthonormalBasis ℝ E i‖ ≤ 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i |>.le
      exact (holderEvaluate_norm_le _ hi).trans ((OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
        (mul_le_mul_of_nonneg_left (holderEvaluate_norm_le A hi) (by positivity)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem ellipticTrace_sub_at (A : E → E →L[ℝ] E) {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ellipticTrace A (fun y => u y-v y) x = ellipticTrace A u x-ellipticTrace A v x := by
  obtain ⟨u', hu', heu⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hu
  obtain ⟨v', hv', hev⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hv
  have hsub : (fun y => u' y-v' y) =ᶠ[nhds x] (fun y => u y-v y) := heu.sub hev
  have hs := ellipticTrace_sub A hu' hv' x
  rw [ellipticTrace_congr_germ A hsub, ellipticTrace_congr_germ A heu,
    ellipticTrace_congr_germ A hev] at hs
  exact hs

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_ActualSource
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The differentiated chart equation for the actual potential, rather
than an arbitrary extension of its stored jet. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

theorem chart_remainder_source {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {α : ℝ} (hα : 0 ≤ α) (A : E → E →L[ℝ] E)
    (G : E → E) (f g : E → ℝ) (hf : ContDiff ℝ 3 f)
    (hg : ContDiff ℝ 3 g) (hG : ContDiff ℝ 3 G) (v : E)
    (a : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (ha : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x)
    (hH : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (g ∘ G) v)) x)
    (x : S) (heq : ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative (f ∘ G) v) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    ellipticTrace A (OAI.Analysis.PDE.Dirichlet.directionalDerivative ((fun y => f y-g y) ∘ G) v) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (R-holderEllipticTrace hα a H) x := by
  have he : OAI.Analysis.PDE.Dirichlet.directionalDerivative ((fun y => f y-g y) ∘ G) v =
      fun y => OAI.Analysis.PDE.Dirichlet.directionalDerivative (f ∘ G) v y-OAI.Analysis.PDE.Dirichlet.directionalDerivative (g ∘ G) v y := by
    funext y
    exact congrArg (fun L : E →L[ℝ] ℝ => L v)
      (fderiv_sub ((hf.comp hG).differentiable (by norm_num) y)
        ((hg.comp hG).differentiable (by norm_num) y))
  have hdf : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative (f ∘ G) v) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative (hf.comp hG) (by norm_num) v
  have hdg : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative (g ∘ G) v) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative (hg.comp hG) (by norm_num) v
  rw [he, ellipticTrace_sub_at _ hdf.contDiffAt hdg.contDiffAt, heq]
  change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x-OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderEllipticTrace hα a H) x
  rw [ellipticTrace_eq_hessian_sum _ hdg.contDiffAt,value_holderEllipticTrace]
  simp only [ha,hH]

theorem actual_value_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (u : E → ℝ)
    (hU : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) {x : E} (hx : x ∈ Ω) :
    OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) =ᶠ[𝓝 x] u := by
  filter_upwards [hΩ.mem_nhds hx] with y hy
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hy), hU]

theorem exists_actual_log_chart_tangent_source {n : ℕ}
    {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) {G P : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {L : ℝ} (hL : 0 ≤ L) (hDG : ∀ x ∈ closure S, ‖fderiv ℝ G x‖ ≤ L)
    (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (he : ‖e‖ ≤ 1)
    (A J B : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α)
    (C D : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S)
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) α) (Q : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α)
    (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hu : ContDiff ℝ 3 u)
    (hU : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (hA : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value A ⟨x, subset_closure hx⟩ =
      OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G x)))
    (hJ : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ (chartTangentField G P e) (G x))
    (hC : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value C x =
      fderiv ℝ (fderiv ℝ (chartTangentField G P e)) (G x))
    (hB : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ G x)
    (hD : ∀ x : closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ G) x)
    (hV : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V ⟨x, subset_closure hx⟩ = inverseChartDrift
      (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) G P x)
    (hQ : ∀ x, ∀ hx : x ∈ S, OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, subset_closure hx⟩ =
      fderiv ℝ f (G x) (fderiv ℝ G x e) / f (G x))
    (hf : ∀ x ∈ S, DifferentiableAt ℝ f (G x))
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (heq : ∀ x ∈ S,
      (fun z => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α,
      (∀ x, ∀ hx : x ∈ S, ellipticTrace
        (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))))
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) e) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R ⟨x, subset_closure hx⟩) ∧
      ‖R‖ ≤ ‖Q‖ + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) *
        (8 * (max 1 (L^α) * ‖U‖) * ‖A‖ * ‖J‖ + 4 * (max 1 L * ‖U‖) * ‖A‖ * ‖C‖) +
        (8 * (max 1 (L^α) * ‖U‖) * ‖B‖^2 * ‖V‖ + 4 * (max 1 L * ‖U‖) * ‖D‖ * ‖V‖) := by
  obtain ⟨R₁,hR₁,hn₁⟩ := exists_chart_commutator_holder_interior U hΩ hS hconv
    (hG.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam A J C
    (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z))
    (chartTangentField G P e) hA hJ hC
  obtain ⟨R₂,hR₂,hn₂⟩ := exists_chart_directional_drift_holder_interior U hΩ hS hconv
    (hG.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam B D V
    (inverseChartDrift (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) G P) hB hD hV he
  refine ⟨Q+R₁+R₂, ?_, ?_⟩
  · intro x hx
    have hw := actual_value_germ U hΩ u hU (hGΩ hx)
    have hc : (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) =ᶠ[𝓝 x] u ∘ G :=
      hG.continuous.continuousAt.tendsto.eventually hw
    have hd : (fun z => fderiv ℝ (fun y => OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U) (G y)) z e)
        =ᶠ[𝓝 x] OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) e := by
      filter_upwards [hc.fderiv (𝕜 := ℝ)] with z hz
      exact congrArg (fun T => T e) hz
    have hr₁ := hR₁ x hx
    simp only [fieldCommutator, hw.fderiv_eq (𝕜 := ℝ), (hw.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)] at hr₁
    have hr₂ := hR₂ x hx
    rw [hd.fderiv_eq (𝕜 := ℝ)] at hr₂
    change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, subset_closure hx⟩ +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value R₁ ⟨x, subset_closure hx⟩ + OAI.Analysis.Normed.Function.Holder.HolderMap.value R₂ ⟨x, subset_closure hx⟩
    rw [hQ x hx, hr₁, hr₂]
    exact log_equation_chart_tangent hG hP e x hu.contDiffAt (hf x hx) (hinv x hx) (heq x hx)
  · exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl hn₁)) hn₂)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_ChartFields
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Chart coefficient fields from an actual Hölder coefficient on the
physical closed domain. No continuity off that domain is assumed. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem exists_holder_on_of_bounds {S : Set E} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α M : ℝ}
    (hα : 0 ≤ α) (hM : 0 ≤ M) (f : S → F) (hf : Continuous f)
    (hn : ∀ x, ‖f x‖ ≤ M) (hh : ∀ x y, ‖f x-f y‖ ≤ M*dist x y^α) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap S F α, (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x = f x) ∧ ‖H‖ ≤ M := by
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup f hf M hn
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b hM hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hM hn) le_rfl)

attribute [local instance] OAI.Analysis.PDE.Elliptic.sourceChartEndGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.sourceChartEndSpace
theorem exists_chart_holder_fields_on
    (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hS : IsCompact S) (hSc : Convex ℝ S)
    (hGK : MapsTo G S K)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (A : E → E →L[ℝ] E)
      (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) →
      ∃ (B : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E) α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α),
        ‖B‖ ≤ C*‖a‖ ∧ ‖V‖ ≤ C*‖a‖ ∧
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          pullbackEllipticOperator (fderiv ℝ P (G x)) (A (G x))) ∧
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) := by
  obtain ⟨C₁,hC₁,hprincipal⟩ := exists_chart_coefficient_holder_constant G P
    (hG.of_le (by norm_num)) hP hS hSc hdiam hα hα1
  obtain ⟨C₂,hC₂,hdrift⟩ := exists_inverseChartDrift_holder_constant G P
    hG hP hS hSc hdiam hα hα1
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro A a ha
  have hn (x) (hx : x ∈ S) : ‖A (G x)‖ ≤ ‖a‖ := by
    rw [← ha ⟨G x,hGK hx⟩]; exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le a _
  have hh (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖A (G x)-A (G y)‖ ≤ ‖a‖*‖G x-G y‖^α := by
    rw [← ha ⟨G x,hGK hx⟩, ← ha ⟨G y,hGK hy⟩]
    simpa only [Subtype.dist_eq, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le a ⟨G x,hGK hx⟩ ⟨G y,hGK hy⟩
  obtain ⟨hBn,hBh⟩ := hprincipal A ‖a‖ (norm_nonneg a) hn hh
  obtain ⟨hVn,hVh⟩ := hdrift A ‖a‖ (norm_nonneg a) hn hh
  let J : S → E →L[ℝ] E := fun x => fderiv ℝ P (G x)
  have hJ : Continuous J := (hP.continuous_fderiv (by norm_num)).comp
    (hG.continuous.comp continuous_subtype_val)
  have hAg : Continuous (fun x : S => A (G x)) := by
    have hi : Continuous (fun x : S => (⟨G x,hGK x.property⟩ : K)) := by fun_prop
    exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.value a).continuous.comp hi).congr
      (fun x => ha ⟨G x,hGK x.property⟩)
  have hB : Continuous (fun x : S => pullbackEllipticOperator (J x) (A (G x))) :=
    hJ.clm_comp (hAg.clm_comp (ContinuousLinearMap.adjoint.continuous.comp hJ))
  have hH : Continuous (fun x : S => fderiv ℝ (fderiv ℝ G) x) :=
    (((hG.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).continuous).comp continuous_subtype_val
  have hV : Continuous (fun x : S => inverseChartDrift A G P x) := by
    apply hJ.clm_apply
    apply continuous_finsetSum
    intro i _
    exact (hH.clm_apply (hB.clm_apply continuous_const)).clm_apply continuous_const
  obtain ⟨B,hBval,hBnorm⟩ := exists_holder_on_of_bounds hα (mul_nonneg hC₁.le (norm_nonneg a))
    _ hB (fun x => hBn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hBh x x.property y y.property)
  obtain ⟨V,hVval,hVnorm⟩ := exists_holder_on_of_bounds hα (mul_nonneg hC₂.le (norm_nonneg a))
    _ hV (fun x => hVn x x.property) (by
      intro x y
      simpa only [Subtype.dist_eq, dist_eq_norm] using hVh x x.property y y.property)
  exact ⟨B,V,hBnorm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg a)),
    hVnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg a)),hBval,hVval⟩

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_UniformSource
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform forcing for the true differentiated nonlinear equation in a
fixed smooth chart. All constants precede the varying potential. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

variable {n : ℕ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

private theorem source_budget_le (d p l j t b d₂ h c R N Z : ℝ)
    (hd : 0 ≤ d) (hp : 0 ≤ p) (hl : 0 ≤ l) (hj : 0 ≤ j) (ht : 0 ≤ t)
    (_ : 0 ≤ b) (hd₂ : 0 ≤ d₂) (hh : 0 ≤ h) (_ : 0 ≤ c)
    (hR : 0 ≤ R) (_ : 0 ≤ N) (_ : 0 ≤ Z)
    {u a v bb q : ℝ} (_ : 0 ≤ u) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (_ : 0 ≤ bb) (huR : u ≤ R) (haN : a ≤ p*N) (hvN : v ≤ c*N)
    (hbbN : bb ≤ c*N) (hq : q ≤ 2*(p*Z)*b) :
    q+d*(8*(p*u)*a*j+4*(l*u)*a*t)+
      (8*(p*u)*b^2*v+4*(l*u)*d₂*v)+d*(2*h*bb) ≤
    2*(p*Z)*b+d*(8*(p*R)*(p*N)*j+4*(l*R)*(p*N)*t)+
      (8*(p*R)*b^2*(c*N)+4*(l*R)*d₂*(c*N))+d*(2*h*(c*N)) := by
  gcongr

attribute [local instance] OAI.Analysis.PDE.Elliptic.uniformSourceFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.uniformSourceFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.uniformSourceSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.uniformSourceSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.uniformSourceEndGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.uniformSourceEndSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.uniformSourceEndSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.uniformSourceEndSecondSpace
set_option maxHeartbeats 1000000 in
theorem exists_uniform_log_chart_source
    {Ω K S : Set E} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (G P : E → E) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 4 B₀) (v : E) (hv : ‖v‖ ≤ 1)
    {α R N Z : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) :
    ∃ C > 0, ∀ (u f : E → ℝ) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α),
      ContDiff ℝ 3 u → ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α) (W : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] ℝ) α),
      ‖A‖ ≤ N → ‖W‖ ≤ Z →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x) →
      (∀ x ∈ S, DifferentiableAt ℝ f (G x)) →
      (∀ x ∈ S, (fun z => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f) →
      ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap (closure S) ℝ α, ‖Q‖ ≤ C ∧
        ∀ x, ∀ hx : x ∈ S, ellipticTrace
          (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
            (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))))
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative ((fun y => u y-B₀ y) ∘ G) v) x =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x,subset_closure hx⟩ := by
  have hDG₃ : ContDiff ℝ 3 (fderiv ℝ G) := hG.fderiv_right (by norm_num)
  have hD₂G : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ G)) := hDG₃.fderiv_right (by norm_num)
  have hT : ContDiff ℝ 3 (chartTangentField G P v) :=
    (hDG₃.comp (hP.of_le (by norm_num))).clm_apply contDiff_const
  have hDT : ContDiff ℝ 2 (fderiv ℝ (chartTangentField G P v)) := hT.fderiv_right (by norm_num)
  have hD₂T : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (chartTangentField G P v))) := hDT.fderiv_right (by norm_num)
  obtain ⟨J,hJ⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    ((hDT.of_le (by norm_num)).comp (hG.of_le (by norm_num))) hα hα1
  obtain ⟨T,hTval⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    (hD₂T.comp (hG.of_le (by norm_num))) hα hα1
  obtain ⟨D,hD⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    (hDG₃.of_le (by norm_num)) hα hα1
  obtain ⟨D₂,hD₂⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _
    (hD₂G.of_le (by norm_num)) hα hα1
  have hback : ContDiff ℝ 3 (OAI.Analysis.PDE.Dirichlet.directionalDerivative (B₀ ∘ G) v) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative (hB₀.comp hG) (by norm_num) v
  have hHback : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (B₀ ∘ G) v))) :=
    (hback.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H,hH⟩ := OAI.Analysis.Normed.Function.Holder.exists_fixed_holder_on_compact_convex hcompact hconv.closure hdiam _ hHback hα hα1
  obtain ⟨C₀,hC₀,hfields⟩ := exists_chart_holder_fields_on G P (hG.of_le (by norm_num))
    (hP.of_le (by norm_num)) hcompact hconv.closure hGK hdiam hα hα1
  let L := max 1 ‖D‖
  have hL : 0 ≤ L := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hDG x (hx : x ∈ closure S) : ‖fderiv ℝ G x‖ ≤ L := by
    rw [← hD ⟨x,hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le D _).trans (le_max_right _ _)
  let g : closure S → K := fun x => ⟨G x,hGK x.property⟩
  have hg : Continuous g := by fun_prop
  have hLip (x y : closure S) : dist (g x) (g y) ≤ L*dist x y := by
    simpa only [g, Subtype.dist_eq, dist_eq_norm] using
      hconv.closure.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hG.differentiable (by norm_num) z) hDG y.property x.property
  let p := max 1 (L^α)
  let C := 2*(p*Z)*‖D‖ + (Module.finrank ℝ E : ℝ)*
      (8*(p*R)*(p*N)*‖J‖+4*(max 1 L*R)*(p*N)*‖T‖) +
      (8*(p*R)*‖D‖^2*(C₀*N)+4*(max 1 L*R)*‖D₂‖*(C₀*N)) +
      (Module.finrank ℝ E : ℝ)*(2*‖H‖*(C₀*N)) + 1
  have hp : 0 ≤ p := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  refine ⟨C, by dsimp only [C] <;> positivity, ?_⟩
  intro u f U hu hUn hU A W hAn hWn hA hW hf heq
  obtain ⟨a,ha,han⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα A g hg hL hLip
  obtain ⟨w,hw,hwn⟩ := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα W g hg hL hLip
  obtain ⟨b,V,hbn,hVn,hb,hV⟩ := hfields
    (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) A hA
  let q := OAI.Analysis.Normed.Function.Holder.HolderMap.action hα w (holderEvaluate D v)
  have hq x (hx : x ∈ S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value q ⟨x,subset_closure hx⟩ =
      fderiv ℝ f (G x) (fderiv ℝ G x v) / f (G x) := by
    simp only [q, OAI.Analysis.Normed.Function.Holder.HolderMap.value_action, value_holderEvaluate, hw, hD, hW,
      smul_apply, smul_eq_mul]
    dsimp only [g]
    ring
  have hqn : ‖q‖ ≤ 2*(p*Z)*‖D‖ := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα _ _).trans
    have hw' : ‖w‖ ≤ p*Z := hwn.trans (mul_le_mul_of_nonneg_left hWn hp)
    have hd' := holderEvaluate_norm_le D hv
    gcongr
  obtain ⟨q₀,hq₀,hq₀n⟩ := exists_actual_log_chart_tangent_source U hΩ hS hconv
    (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hGK hGΩ hL hDG hα hα1 hdiam v hv
    a J D T D₂ V q u f hu hU
    (fun x hx => (ha _).trans (hA _)) hJ hTval hD hD₂
    (fun x hx => hV _) hq hf hinv heq
  refine ⟨q₀-holderEllipticTrace hα b H, ?_, ?_⟩
  · apply (norm_sub_le _ _).trans
    apply (add_le_add hq₀n (holderEllipticTrace_norm_le hα b H)).trans
    have ha' : ‖a‖ ≤ p*N := han.trans (mul_le_mul_of_nonneg_left hAn hp)
    have hb' : ‖b‖ ≤ C₀*N := hbn.trans (mul_le_mul_of_nonneg_left hAn hC₀.le)
    have hv' : ‖V‖ ≤ C₀*N := hVn.trans (mul_le_mul_of_nonneg_left hAn hC₀.le)
    exact (source_budget_le (Module.finrank ℝ E) p (max 1 L) ‖J‖ ‖T‖ ‖D‖ ‖D₂‖ ‖H‖ C₀ R N Z
      (Nat.cast_nonneg _) hp (le_trans zero_le_one (le_max_left _ _))
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      hC₀.le hR hN hZ (norm_nonneg U) (norm_nonneg a) (norm_nonneg V) (norm_nonneg b)
      hUn ha' hv' hb' hqn).trans (le_add_of_nonneg_right (by norm_num))
  · intro x hx
    exact chart_remainder_source hα _ G u B₀ hu (hB₀.of_le (by norm_num))
      (hG.of_le (by norm_num)) v b H q₀ hb hH ⟨x,subset_closure hx⟩ (hq₀ x hx)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Interior_MooreEquation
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
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_CoordinateSource
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Simultaneously controlled forcing in all flat coordinate directions,
including the normal direction required by the normal-jet recovery. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {n m : ℕ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local notation "X" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Elliptic.coordinateSourceFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.coordinateSourceFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.coordinateSourceEndGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.coordinateSourceEndSpace
theorem exists_uniform_coordinate_log_chart_sources
    (e : X ≃ₗᵢ[ℝ] E)
    {Ω K S : Set E} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (G P : E → E) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) :
    ∃ C > 0, ∀ (u f : E → ℝ) (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α),
      ContDiff ℝ 3 u → ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α) (W : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] ℝ) α),
      ‖A‖ ≤ N → ‖W‖ ≤ Z →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value W x = (f x)⁻¹ • fderiv ℝ f x) →
      (∀ x ∈ S, DifferentiableAt ℝ f (G x)) →
      (∀ x ∈ S, (fun z => OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u z)) =ᶠ[𝓝 (G x)] f) →
      ∃ Q : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' closure S) ℝ α,
        (∀ i, ‖Q i‖ ≤ C) ∧
        ∀ i x, ∀ hx : e x ∈ S, ellipticTrace
          (fun z => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (fderiv ℝ P (G (e z)))
            (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G (e z))))))
          (OAI.Analysis.PDE.Dirichlet.directionalDerivative (((fun y => u y-B₀ y) ∘ G) ∘ e)
            (EuclideanSpace.single i 1)) x =
            OAI.Analysis.Normed.Function.Holder.HolderMap.value (Q i) ⟨x,subset_closure hx⟩ := by
  have hall (i : Fin m) := exists_uniform_log_chart_source hΩK hΩ hS hconv hcompact hdiam
    G P hG hP hGK hGΩ hinv B₀ hB₀ (e (EuclideanSpace.single i 1))
    (by rw [e.norm_map, PiLp.norm_single]; norm_num) hα hα1 hR hN hZ
  choose c hc hs using hall
  let C := (∑ i, c i)+1
  have hci (i : Fin m) : c i ≤ C := by
    have hsum : c i ≤ ∑ j, c j := Finset.single_le_sum (fun j _ => (hc j).le) (Finset.mem_univ i)
    exact hsum.trans (le_add_of_nonneg_right (by norm_num))
  have hcs : 0 ≤ ∑ i, c i := Finset.sum_nonneg (fun i _ => (hc i).le)
  refine ⟨C, by dsimp only [C] <;> linarith, ?_⟩
  intro u f U hu hUn hU A W hAn hWn hA hW hf heq
  have hq (i : Fin m) := hs i u f U hu hUn hU A W hAn hWn hA hW hf heq
  choose q hqn hqeq using hq
  let g : (e ⁻¹' closure S) → closure S := fun x => ⟨e x,x.property⟩
  have hg : Continuous g := by fun_prop
  have hgLip (x y : e ⁻¹' closure S) : dist (g x) (g y) ≤ (1:ℝ)*dist x y := by
    simpa only [g, Subtype.dist_eq, one_mul] using (e.isometry.dist_eq x y).le
  have hp (i : Fin m) := OAI.Analysis.Normed.Function.Holder.exists_holder_lipschitz_pullback hα (q i) g hg (by norm_num : (0:ℝ) ≤ 1) hgLip
  choose Q hQ hQn using hp
  refine ⟨Q, ?_, ?_⟩
  · intro i
    exact (hQn i).trans (by simpa only [Real.one_rpow, max_self, one_mul] using (hqn i).trans (hci i))
  · intro i x hx
    have hψ : ContDiff ℝ 3 ((fun y => u y-B₀ y) ∘ G) :=
      (hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num))
    rw [OAI.Analysis.PDE.Schauder.directional_isometry_comp e _ (hψ.differentiable (by norm_num)),
      OAI.Analysis.PDE.Dirichlet.ellipticTrace_isometry_pullback e
        (fun z => pullbackEllipticOperator (fderiv ℝ P (G z))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)))) _
        (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hψ (by norm_num) _) x,
      hqeq i (e x) hx, hQ]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_GlobalMatrix
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine globally Hölder matrix representative of the transformed
coefficient on a closed convex chart patch. -/

noncomputable section
open Set
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)

theorem exists_global_chart_matrix
    (e : X ≃ₗᵢ[ℝ] E) (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hne : S.Nonempty) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (A : E → E →L[ℝ] E) (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) →
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin m) (Fin m) ℝ) α,
        ‖B‖ ≤ C*‖a‖ ∧ ∀ x, e x ∈ S → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x =
          OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e
            (pullbackEllipticOperator (fderiv ℝ P (G (e x))) (A (G (e x))))) := by
  obtain ⟨C,hC,hfield⟩ := exists_chart_holder_fields_on G P hG hP hS hconv hGK hdiam hα hα1
  refine ⟨C,hC,?_⟩
  intro A a ha
  obtain ⟨b,_,hbn,_,hb,_⟩ := hfield A a ha
  let T := e ⁻¹' S
  let ι : T → S := fun x => ⟨e x,x.property⟩
  have hι : Continuous ι := by fun_prop
  let f : T → Matrix (Fin m) (Fin m) ℝ := fun x =>
    OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (ι x)))
  have hf : Continuous f := by
    apply OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrixCLM.continuous.comp
    exact continuous_const.clm_comp (((OAI.Analysis.Normed.Function.Holder.HolderMap.value b).continuous.comp hι).clm_comp continuous_const)
  have hn (x : T) : ‖f x‖ ≤ ‖b‖ := by
    apply (OAI.Analysis.PDE.Schauder.norm_euclideanCoefficientMatrix_le _).trans
    rw [OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate]
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le b _
  have hh (x y : T) : ‖f x-f y‖ ≤ ‖b‖*dist x y^α := by
    change ‖OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix _-OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix _‖ ≤ _
    rw [← map_sub]
    apply (OAI.Analysis.PDE.Schauder.norm_euclideanCoefficientMatrix_le _).trans
    rw [← OAI.Analysis.PDE.Dirichlet.isometryConjugate_sub,OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate]
    simpa only [ι, Subtype.dist_eq, e.isometry.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le b (ι x) (ι y)
  have hTne : T.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨e.symm x,by simpa only [T,mem_preimage,e.apply_symm_apply] using hx⟩
  have hTc : IsComplete T := (hS.isClosed.preimage e.continuous).isComplete
  have hTconv : Convex ℝ T := hconv.linear_preimage e.toLinearEquiv.toLinearMap
  obtain ⟨B,hB,hBn⟩ := exists_convex_holder_extension_of_bounds hTne hTc hTconv hα
    (norm_nonneg b) f hf hn hh
  refine ⟨B,hBn.trans hbn,?_⟩
  intro x hx
  exact (hB ⟨x,hx⟩).trans (congrArg (fun D => OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e D))
    (hb (ι ⟨x,hx⟩)))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_GlobalElliptic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)

theorem chart_conjugate_ellipticity (e : X ≃ₗᵢ[ℝ] E) (J D A : E →L[ℝ] E)
    (hinv : J.comp D = ContinuousLinearMap.id ℝ E)
    (hA : A.toLinearMap.IsSymmetric) {M ell Λ : ℝ}
    (hM : 0 < M) (hJ : ‖J‖ ≤ M) (hD : ‖D‖ ≤ M) (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlo : ∀ v, ell*‖v‖^2 ≤ inner ℝ v (A v))
    (hhi : ∀ v, inner ℝ v (A v) ≤ Λ*‖v‖^2) :
    let B := OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator J A))
    B.PosDef ∧
      (∀ v : X, (ell/M^2)*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) B v)) ∧
      (∀ v : X, inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) B v) ≤ (Λ*M^2)*‖v‖^2) ∧
      (∀ k : Fin m, ell/M^2 ≤ B k k) := by
  dsimp only
  rw [OAI.Analysis.PDE.Dirichlet.isometryConjugate_pullback]
  have hi : (OAI.Analysis.PDE.Dirichlet.isometryConjugate e J).comp (OAI.Analysis.PDE.Dirichlet.isometryConjugate e D) = ContinuousLinearMap.id ℝ X := by
    rw [OAI.Analysis.PDE.Dirichlet.isometryConjugate_comp,hinv]
    ext v
    simp only [OAI.Analysis.PDE.Dirichlet.isometryConjugate_apply,ContinuousLinearMap.id_apply,e.symm_apply_apply]
  have hl (v : X) : ell*‖v‖^2 ≤ inner ℝ v (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A v) := by
    rw [real_inner_comm,OAI.Analysis.PDE.Dirichlet.inner_isometryConjugate,real_inner_comm]
    simpa only [e.norm_map] using hlo (e v)
  have hh (v : X) : inner ℝ v (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A v) ≤ Λ*‖v‖^2 := by
    rw [real_inner_comm,OAI.Analysis.PDE.Dirichlet.inner_isometryConjugate,real_inner_comm]
    simpa only [e.norm_map] using hhi (e v)
  obtain ⟨hp,hlo',hhi'⟩ := OAI.Analysis.PDE.Dirichlet.chart_matrix_ellipticity (OAI.Analysis.PDE.Dirichlet.isometryConjugate e J)
    (OAI.Analysis.PDE.Dirichlet.isometryConjugate e D) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A) hi (OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e A hA)
    hM (by simpa only [OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate] using hJ)
    (by simpa only [OAI.Analysis.PDE.Dirichlet.norm_isometryConjugate] using hD) hell hΛ hl hh
  refine ⟨hp,hlo',hhi',?_⟩
  intro k
  have hs := OAI.Analysis.PDE.Schauder.pullback_coefficient_isSymmetric (OAI.Analysis.PDE.Dirichlet.isometryConjugate e J) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A)
    (OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e A hA)
  have h := hlo' (EuclideanSpace.single k 1)
  rw [OAI.Analysis.PDE.Schauder.toEuclideanCLM_euclideanCoefficientMatrix _ hs] at h
  change ell/M^2 ≤ inner ℝ
    (pullbackEllipticOperator (OAI.Analysis.PDE.Dirichlet.isometryConjugate e J) (OAI.Analysis.PDE.Dirichlet.isometryConjugate e A)
      (EuclideanSpace.single k 1)) (EuclideanSpace.single k 1)
  rw [real_inner_comm]
  simpa only [PiLp.norm_single,norm_one,one_pow,mul_one] using h

/-- One global matrix field and quantitative ellipticity on the entire
closed patch, with all constants chosen before the varying coefficient. -/
theorem exists_global_elliptic_chart_matrix
    (e : X ≃ₗᵢ[ℝ] E) (G P : E → E) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 2 P)
    {S K : Set E} (hne : S.Nonempty) (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (hinv : ∀ x ∈ S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    {α ell Λ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ C M, 0 < C ∧ 0 < M ∧ ∀ (A : E → E →L[ℝ] E) (a : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E) α),
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value a x = A x) →
      (∀ x ∈ K, (A x).toLinearMap.IsSymmetric) →
      (∀ x ∈ K, ∀ v, ell*‖v‖^2 ≤ inner ℝ v (A x v)) →
      (∀ x ∈ K, ∀ v, inner ℝ v (A x v) ≤ Λ*‖v‖^2) →
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin m) (Fin m) ℝ) α,
        ‖B‖ ≤ C*‖a‖ ∧
        (∀ x, e x ∈ S → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix
          (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (fderiv ℝ P (G (e x))) (A (G (e x)))))) ∧
        ∀ x, e x ∈ S → (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x).PosDef ∧
          (∀ v : X, (ell/M^2)*‖v‖^2 ≤ inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) v)) ∧
          (∀ v : X, inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) v) ≤ (Λ*M^2)*‖v‖^2) ∧
          (∀ k : Fin m, ell/M^2 ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value B x k k) := by
  obtain ⟨C,hC,hfield⟩ := exists_global_chart_matrix e G P hG hP hne hS hconv hGK hdiam hα hα1
  obtain ⟨M₀,hM₀⟩ := hS.exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₁,hM₁⟩ := hS.exists_bound_of_continuousOn
    (((hP.continuous_fderiv (by norm_num)).comp hG.continuous).continuousOn)
  let M := max 1 (max M₀ M₁)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD x (hx : x ∈ S) : ‖fderiv ℝ G x‖ ≤ M :=
    (hM₀ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hJ x (hx : x ∈ S) : ‖fderiv ℝ P (G x)‖ ≤ M :=
    (hM₁ x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,M,hC,hM,?_⟩
  intro A a ha hs hl hh
  obtain ⟨B,hBn,hB⟩ := hfield A a ha
  refine ⟨B,hBn,hB,?_⟩
  intro x hx
  rw [hB x hx]
  have hi : (fderiv ℝ P (G (e x))).comp (fderiv ℝ G (e x)) = ContinuousLinearMap.id ℝ E :=
    clm_left_inverse_comm _ _ (inverse_jacobian_of_local_right_inverse
      (hP.differentiable (by norm_num) _) (hG.differentiable (by norm_num) _) (hinv (e x) hx))
  exact chart_conjugate_ellipticity e _ _ _ hi (hs _ (hGK hx)) hM (hJ _ hx) (hD _ hx)
    hell hΛ (hl _ (hGK hx)) (hh _ (hGK hx))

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
local notation "X" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Elliptic.lowerJetsFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.lowerJetsFirstSpace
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

/-- Lower jets after a fixed chart and fixed boundary lift use only the
original second-order norm, not the third derivative being estimated. -/
theorem exists_chart_remainder_lower_bound
    (e : X ≃ₗᵢ[ℝ] E) (G : E → E) (hG : ContDiff ℝ 3 G)
    (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 3 B₀)
    {S Ω K : Set E} (hS : IsCompact S) (hconv : Convex ℝ S)
    (hGK : MapsTo G S K) {hΩK : Ω ⊆ K}
    {α R : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R) :
    ∃ V > 0, ∀ u : E → ℝ, ContDiff ℝ 2 u →
      ∀ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ R →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x) →
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) →
      ∀ x, e x ∈ S →
        ‖fderiv ℝ (((fun y => u y-B₀ y) ∘ G) ∘ e) x‖ ≤ V ∧
        ‖fderiv ℝ (fderiv ℝ (((fun y => u y-B₀ y) ∘ G) ∘ e)) x‖ ≤ V := by
  obtain ⟨C,hC,hjet⟩ := OAI.Analysis.PDE.Dirichlet.exists_chart_jet_holder_bound G hG hS hconv hGK
    (hΩK := hΩK) hα hα1
  obtain ⟨B,hB,hbackground⟩ := OAI.Analysis.PDE.Dirichlet.exists_smooth_jet_holder_bounds (B₀ ∘ G) (hB₀.comp hG) hS hα hα1
  refine ⟨C*R+B,by positivity,?_⟩
  intro u hu U hUn hU0 hU1 hU2 x hx
  have hj := hjet u hu U hU0 hU1 hU2
  have huc : ContDiff ℝ 2 (u ∘ G) := hu.comp (hG.of_le (by norm_num))
  have hbc : ContDiff ℝ 2 (B₀ ∘ G) := (hB₀.comp hG).of_le (by norm_num)
  have hrc : ContDiff ℝ 2 ((fun y => u y-B₀ y) ∘ G) :=
    (hu.sub (hB₀.of_le (by norm_num))).comp (hG.of_le (by norm_num))
  constructor
  · rw [OAI.Analysis.PDE.Dirichlet.norm_fderiv_isometry_comp e _ (hrc.differentiable (by norm_num))]
    change ‖fderiv ℝ (fun y => (u ∘ G) y-(B₀ ∘ G) y) (e x)‖ ≤ _
    have hd : fderiv ℝ (fun y => (u ∘ G) y-(B₀ ∘ G) y) (e x) =
        fderiv ℝ (u ∘ G) (e x)-fderiv ℝ (B₀ ∘ G) (e x) :=
      fderiv_sub (huc.differentiable (by norm_num) _) (hbc.differentiable (by norm_num) _)
    rw [hd]
    exact (norm_sub_le _ _).trans (add_le_add
      ((hj.first _ hx).trans (mul_le_mul_of_nonneg_left hUn hC.le)) (hbackground.first _ hx))
  · rw [OAI.Analysis.PDE.Dirichlet.norm_second_isometry_comp e _ hrc]
    change ‖fderiv ℝ (fderiv ℝ (fun y => (u ∘ G) y-(B₀ ∘ G) y)) (e x)‖ ≤ _
    rw [second_fderiv_sub_fun _ _ huc hbc]
    exact (norm_sub_le _ _).trans (add_le_add
      ((hj.second _ hx).trans (mul_le_mul_of_nonneg_left hUn hC.le)) (hbackground.second _ hx))

theorem coordinate_tangent_zero_of_trace (k : Fin m) (u : X → ℝ)
    (hu : ContDiff ℝ 1 u)
    (hz : ∀ x ∈ ball 0 (1/2 : ℝ), x k = 0 → u x = 0) :
    ∀ i, i ≠ k → ∀ x ∈ ball 0 (1/8 : ℝ), x k = 0 →
      OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x = 0 := by
  intro i hi x hx hxk
  let ell : X →L[ℝ] ℝ := (EuclideanSpace.proj k)
  apply directionalDerivative_zero_on_hyperplane isOpen_ball ell 0 hz
    ((ball_subset_ball (by norm_num)) hx) hxk _ (hu.differentiable one_ne_zero x)
  simp [ell, Ne.symm hi]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_Solution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Explicit varying data for the nonlinear boundary third-derivative
estimate. No third-derivative norm or differentiated PDE is assumed. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {n m : ℕ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

namespace BoundaryLogSolution

variable {e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {k : Fin m}
  {Ω K S : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {hΩK : Ω ⊆ K}
  {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {B₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {α R N Z ell Λ : ℝ}

attribute [local instance] OAI.Analysis.PDE.Elliptic.boundarySolutionFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundarySolutionFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundarySolutionEndGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundarySolutionEndSpace
theorem flatFunction_contDiff (p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ)
    (hG : ContDiff ℝ 4 G) (hB₀ : ContDiff ℝ 4 B₀) :
    ContDiff ℝ 4 p.flatFunction :=
  ((p.smooth.sub hB₀).comp hG).comp e.contDiff

end BoundaryLogSolution
end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_ThirdData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {m n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

theorem isometry_chart_nondivergence_eq {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (e : X ≃ₗᵢ[ℝ] Y)
    (J A : X → Y →L[ℝ] Y) (b : X → Matrix (Fin m) (Fin m) ℝ)
    (u : X → ℝ) (hu : ContDiff ℝ 2 u) (x : X)
    (hA : (A x).toLinearMap.IsSymmetric)
    (hb : b x = OAI.Analysis.PDE.Schauder.euclideanCoefficientMatrix (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (J x) (A x)))) :
    OAI.Analysis.PDE.Schauder.nondivergenceOperator b u x = ellipticTrace
      (fun z => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (J z) (A z))) u x := by
  have hs : (OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (J x) (A x))).toLinearMap.IsSymmetric := by
    rw [OAI.Analysis.PDE.Dirichlet.isometryConjugate_pullback]
    exact OAI.Analysis.PDE.Schauder.pullback_coefficient_isSymmetric _ _ (OAI.Analysis.PDE.Dirichlet.isometryConjugate_isSymmetric e _ hA)
  have he := OAI.Analysis.PDE.Schauder.ellipticTrace_eq_nondivergenceOperator
    (fun z => OAI.Analysis.PDE.Dirichlet.isometryConjugate e (pullbackEllipticOperator (J z) (A z))) u hu x hs
  apply Eq.trans _ he.symm
  simp only [OAI.Analysis.PDE.Schauder.nondivergenceOperator,hb]

/-- All flat Schauder inputs, uniformly before the nonlinear solution.
The source and coefficient fields are genuine global Hölder extensions.
Only the original C²,α, log-coefficient, and log-density-gradient bounds
enter their constants. -/
theorem exists_uniform_flat_third_equation
    (e : X ≃ₗᵢ[ℝ] E) (k : Fin m)
    {Ω K S : Set E} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (hinterior : ∀ x ∈ ball (0 : X) (1/8), 0 < x k → e x ∈ S)
    (G P : E → E) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ closure S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ ell' Λ' N' B V, 0 < ell' ∧ 0 ≤ Λ' ∧ 0 ≤ N' ∧ 0 < B ∧ 0 < V ∧
      ∀ p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ,
        Nonempty (FlatThirdEquation k (e ⁻¹' closure S) α ell' Λ' N' B V p.flatFunction) := by
  have hz : e (0 : X) ∈ closure S := hinclude ⟨by simp,by simp⟩
  have hne : (closure S).Nonempty := ⟨e 0,hz⟩
  obtain ⟨C,M,hC,hM,hcoefficient⟩ := exists_global_elliptic_chart_matrix e G P
    (hG.of_le (by norm_num)) (hP.of_le (by norm_num)) hne hcompact hconv.closure hGK hdiam hinv
    hα.le hα1.le hell hΛ
  obtain ⟨B,hB,hsource⟩ := exists_uniform_coordinate_log_chart_sources e hΩK hΩ hS
    hconv hcompact hdiam G P hG hP hGK hGΩ (fun x hx => hinv x (subset_closure hx))
    B₀ hB₀ hα.le hα1.le hR hN hZ
  obtain ⟨V,hV,hlower⟩ := exists_chart_remainder_lower_bound e G (hG.of_le (by norm_num))
    B₀ (hB₀.of_le (by norm_num)) hcompact hconv.closure hGK (hΩK := hΩK) hα.le hα1.le hR
  refine ⟨ell/M^2,Λ*M^2,C*N,B,V,by positivity,by positivity,by positivity,hB,hV,?_⟩
  intro p
  obtain ⟨a,han,ha,hap⟩ := hcoefficient
    (fun x => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots p.u x)) p.A p.value_A
    (fun _ _ => OAI.Analysis.PDE.Dirichlet.logRealOperator_isSymmetric _) p.lower p.upper
  obtain ⟨Q,hQn,hQ⟩ := hsource p.u p.f p.U (p.smooth.of_le (by norm_num)) p.norm_U p.value_U
    p.A p.W p.norm_A p.norm_W p.value_A p.value_W p.source_differentiable p.equation
  have hflatne : (e ⁻¹' closure S).Nonempty := ⟨0,hz⟩
  have hcomplete : IsComplete (e ⁻¹' closure S) := (isClosed_closure.preimage e.continuous).isComplete
  have hflatconv : Convex ℝ (e ⁻¹' closure S) := hconv.closure.linear_preimage e.toLinearEquiv.toLinearMap
  have hext (i : Fin m) := exists_convex_holder_extension hflatne hcomplete hflatconv hα.le (Q i)
  choose F hF hFn using hext
  have hp := hap 0 hz
  have hv := hlower p.u (p.smooth.of_le (by norm_num)) p.U p.norm_U p.value_U p.first_U p.second_U
  have hψ := p.flatFunction_contDiff hG hB₀
  refine ⟨{
    coefficient := a
    source := F
    norm_coefficient := han.trans (mul_le_mul_of_nonneg_left p.norm_A hC.le)
    norm_source := fun i => (hFn i).trans (hQn i)
    positive := hp.1
    lower := hp.2.1
    upper := hp.2.2.1
    diagonal := ?_
    trace := ?_
    first := ?_
    second := ?_
    equation := ?_ }⟩
  · intro x hx hxk
    exact (hap x (hinclude ⟨(closedBall_subset_closedBall (by norm_num))
      (ball_subset_closedBall hx),hxk⟩)).2.2.2 k
  · apply coordinate_tangent_zero_of_trace k p.flatFunction (hψ.of_le (by norm_num))
    intro x hx hxk
    exact sub_eq_zero.mpr (p.trace x hx hxk)
  · intro x hx
    exact (hv x hx).1
  · intro x hx
    exact (hv x hx).2
  · intro i x hx hxk
    have hxs := hinterior x hx hxk
    rw [isometry_chart_nondivergence_eq e
      (fun z => fderiv ℝ P (G (e z)))
      (fun z => OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots p.u (G (e z))))
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value a) _
      (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hψ (m := 2) (by norm_num) _)
      x (OAI.Analysis.PDE.Dirichlet.logRealOperator_isSymmetric _) (ha x (subset_closure hxs))]
    exact (hQ i x hxs).trans (hF i ⟨x,subset_closure hxs⟩).symm

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Calculus_Boundary_ThirdEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The local full third-order estimate at a flattened boundary for the
actual nonlinear Moore equation. All derivative equations and global
Hölder extensions are constructed in `CalculusBoundaryThirdData`. -/

noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Schauder

variable {m n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdEstimateFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdEstimateFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdEstimateSecondSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdEstimateThirdGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdEstimateThirdSpace
theorem nonlinear_boundary_third_estimate_oai
    (hm : 3 ≤ m) (e : X ≃ₗᵢ[ℝ] E) (k : Fin m)
    {Ω K S : Set E} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω) (hS : IsOpen S)
    (hconv : Convex ℝ S) (hcompact : IsCompact (closure S))
    (hdiam : ∀ x ∈ closure S, ∀ y ∈ closure S, ‖x-y‖ ≤ 1)
    (hinclude : closedCoordinateHalfPatch k 0 (1/2) ⊆ e ⁻¹' closure S)
    (hinterior : ∀ x ∈ ball (0 : X) (1/8), 0 < x k → e x ∈ S)
    (G P : E → E) (hG : ContDiff ℝ 4 G) (hP : ContDiff ℝ 4 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    (hinv : ∀ x ∈ closure S, (fun z => P (G z)) =ᶠ[𝓝 x] id)
    (B₀ : E → ℝ) (hB₀ : ContDiff ℝ 4 B₀)
    {α R N Z ell Λ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) (hN : 0 ≤ N) (hZ : 0 ≤ Z) (hell : 0 < ell) (hΛ : 0 ≤ Λ) :
    ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ p : BoundaryLogSolution e k hΩK S G B₀ α R N Z ell Λ,
      ∀ T : OAI.Analysis.Normed.Function.Holder.HolderMap (e ⁻¹' closure S) (X →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ) α,
      (∀ x : e ⁻¹' closure S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x =
        fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) x) →
      (∀ x ∈ ball 0 δ, 0 ≤ x k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) x‖ ≤ ε*‖T‖+D) ∧
      ∀ x ∈ ball 0 δ, 0 ≤ x k → ∀ y ∈ ball 0 δ, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) x-
          fderiv ℝ (fderiv ℝ (fderiv ℝ p.flatFunction)) y‖ ≤
            (ε*‖T‖+D)*‖x-y‖^α := by
  obtain ⟨ell',Λ',N',B,V,hell',hΛ',hN',hB,hV,hdata⟩ :=
    exists_uniform_flat_third_equation e k hΩK hΩ hS hconv hcompact hdiam hinclude hinterior
      G P hG hP hGK hGΩ hinv B₀ hB₀ hα hα1 hR hN hZ hell hΛ
  obtain ⟨δ,hδ,hestimate⟩ := boundary_third_norm_schauder hm k
    (isOpen_empty : IsOpen (∅ : Set X)) (empty_subset (e ⁻¹' closure S)) hinclude
    hα hα1 hell' hΛ' hN' hell'
  refine ⟨δ,hδ,?_⟩
  intro ε hε
  obtain ⟨D,hD,he⟩ := hestimate ε hε
  refine ⟨D*(B+V),by positivity,?_⟩
  intro p T hT
  obtain ⟨d⟩ := hdata p
  exact he d.coefficient d.norm_coefficient d.positive d.lower d.upper d.diagonal
    p.flatFunction (p.flatFunction_contDiff hG hB₀) d.trace d.source B V hB.le hV.le
    d.norm_source d.first d.second d.equation T hT

end OAI.Analysis.PDE.Elliptic
end
end

theorem solution : type_of% @OAI.Analysis.PDE.Elliptic.nonlinear_boundary_third_estimate_oai := @OAI.Analysis.PDE.Elliptic.nonlinear_boundary_third_estimate_oai
