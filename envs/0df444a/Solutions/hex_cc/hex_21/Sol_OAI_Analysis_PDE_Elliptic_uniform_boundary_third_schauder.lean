-- Prove2me | solution 1 for OAI.Analysis.PDE.Elliptic.uniform_boundary_third_schauder
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T15:18:38.383312+00:00
-- url     : https://prove2.me/submissions/40556ee5-4186-422f-96b2-167c158e327c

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

end Directional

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
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Normal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem linear_form_factor_of_kernel (f g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (hker : ∀ v, g v = 0 → f v = 0) : ∃ a : ℝ, f = a • g := by
  have he : ∃ w, g w ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    ext w
    exact h w
  obtain ⟨w, hw⟩ := he
  refine ⟨f w / g w, ?_⟩
  ext v
  have hz : g (v - (g v / g w) • w) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  have hfz := hker _ hz
  simp only [map_sub, map_smul, smul_eq_mul] at hfz
  change f v = (f w / g w) * g v
  calc
    f v = (g v / g w) * f w := sub_eq_zero.mp hfz
    _ = _ := by ring

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Normed_Function_Holder_Boundary_LogCoefficient
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_RadialIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact scaling of the integrable radial majorants used in the Schauder estimates. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Pointwise
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rieszBallMass_nonneg (μ : Measure E) (α : ℝ) : 0 ≤ rieszBallMass μ α :=
  integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg y) _

theorem integrableOn_riesz_majorant (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 ≤ Module.finrank ℝ E) {α : ℝ} (hα : 0 < α) (R : ℝ) :
    IntegrableOn (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ))) (ball 0 R) μ := by
  apply integrableOn_ball_of_norm_le_rpow hd (C := 1)
    (α := (Module.finrank ℝ E : ℝ) - α) (by linarith)
  · filter_upwards with y
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _),
      neg_sub, one_mul]
    exact le_rfl
  · exact (by fun_prop : Measurable (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)))).aestronglyMeasurable

theorem integral_riesz_majorant_ball (μ : Measure E) [μ.IsAddHaarMeasure]
    (α : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ y in ball (0 : E) R, ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)) ∂μ) =
      R ^ α * rieszBallMass μ α := by
  have he := μ.setIntegral_comp_smul_of_pos
    (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ))) (ball (0 : E) 1) hR
  have himage : R • ball (0 : E) 1 = ball 0 R := by
    rw [_root_.smul_ball hR.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hR, mul_one]
  have hf (y : E) : ‖R • y‖ ^ (α - (Module.finrank ℝ E : ℝ)) =
      R ^ (α - (Module.finrank ℝ E : ℝ)) * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg y)]
  simp only [himage, hf, integral_const_mul, smul_eq_mul] at he
  have hp : R ^ Module.finrank ℝ E * R ^ (α - (Module.finrank ℝ E : ℝ)) = R ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
    ring
  have hh := congrArg (fun t : ℝ => R ^ Module.finrank ℝ E * t) he
  rw [← mul_assoc, hp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul] at hh
  exact hh.symm

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_TailIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Integrability and exact scaling of the far-field radial majorant. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Pointwise
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem rieszTailMass_nonneg (μ : Measure E) (α : ℝ) : 0 ≤ rieszTailMass μ α :=
  integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg y) _

theorem integrableOn_riesz_tail (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 1 ≤ Module.finrank ℝ E) {α R : ℝ} (hα : α < 1) (hR : 0 < R) :
    IntegrableOn (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1))
      {y : E | R < ‖y‖} μ := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let g : ℝ → ℝ := (Ioi R).indicator (fun r => r ^ (α - (Module.finrank ℝ E : ℝ) - 1))
  have hscalar : IntegrableOn
      (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) * r ^ (α - (Module.finrank ℝ E : ℝ) - 1))
      (Ioi R) := by
    apply (integrableOn_Ioi_rpow_of_lt (show α - 2 < -1 by linarith) hR).congr_fun _ measurableSet_Ioi
    intro r hr
    have hr0 : 0 < r := hR.trans hr
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
    congr 1
    rw [Nat.cast_sub hd]
    push_cast
    ring
  have hwhole := hscalar.integrable_indicator measurableSet_Ioi
  have heq (r : ℝ) : r ^ (Module.finrank ℝ E - 1) • g r =
      (Ioi R).indicator
        (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) * r ^ (α - (Module.finrank ℝ E : ℝ) - 1)) r := by
    by_cases hr : R < r <;> simp [g, hr, smul_eq_mul]
  have hnorm : Integrable (fun y : E => g ‖y‖) μ := by
    apply (integrable_fun_norm_addHaar μ).mpr
    simpa only [heq, IntegrableOn] using! hwhole.restrict (s := Ioi (0 : ℝ))
  rw [← integrable_indicator_iff (measurableSet_lt measurable_const continuous_norm.measurable)]
  simpa [g, Set.indicator] using! hnorm

theorem integral_riesz_tail (μ : Measure E) [μ.IsAddHaarMeasure]
    (α : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ y in {y : E | R < ‖y‖}, ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1) ∂μ) =
      R ^ (α - 1) * rieszTailMass μ α := by
  have he := μ.setIntegral_comp_smul_of_pos
    (fun y : E => ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1)) {y : E | 1 < ‖y‖} hR
  have himage : R • {y : E | 1 < ‖y‖} = {y : E | R < ‖y‖} := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
    rw [← div_eq_inv_mul, lt_div_iff₀ hR, one_mul]
  have hf (y : E) : ‖R • y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1) =
      R ^ (α - (Module.finrank ℝ E : ℝ) - 1) * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, Real.mul_rpow hR.le (norm_nonneg y)]
  simp only [himage, hf, integral_const_mul, smul_eq_mul] at he
  have hp : R ^ Module.finrank ℝ E * R ^ (α - (Module.finrank ℝ E : ℝ) - 1) = R ^ (α - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hR]
    congr 1
    ring
  have hh := congrArg (fun t : ℝ => R ^ Module.finrank ℝ E * t) he
  rw [← mul_assoc, hp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul] at hh
  exact hh.symm

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Kernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differential formulas for the radial powers underlying the Newtonian kernel.
All derivatives below are actual real Fréchet derivatives. -/

noncomputable section
open scoped RealInnerProductSpace Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiffAt_radialPower (p : ℝ) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (radialPower p) x :=
  (contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

theorem hasFDerivAt_radialPower (p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radialPower p) (radialPowerGradient p x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at h
  have hc : (p * (‖x‖ ^ 2) ^ (p - 1)) * 2 = 2 * p * (‖x‖ ^ 2) ^ (p - 1) := by ring
  simpa only [radialPower, radialPowerGradient, smul_smul, Nat.cast_ofNat, hc] using! h

theorem radialPowerHessian_apply (p : ℝ) (x v w : E) :
    radialPowerHessian p x v w =
      2 * p * (‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2) * ⟪x, v⟫ * ⟪x, w⟫ := by
  simp [radialPowerHessian, smul_eq_mul, mul_assoc]

theorem hasFDerivAt_radialPowerGradient (p : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (radialPowerGradient p) (radialPowerHessian p x) x := by
  have hp := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (p := p - 1) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)))
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hp
  have h := (hp.const_mul (2 * p)).smul (realInnerBilinear (E := E)).hasFDerivAt
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  ext v w
  change 2 * p * (‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2) * (⟪x, v⟫ * ⟪x, w⟫) =
    2 * p * (‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      (2 * p * (((p - 1) * (‖x‖ ^ 2) ^ (p - 1 - 1) * 2) * ⟪x, v⟫)) * ⟪x, w⟫
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

theorem fderiv_radialPower (p : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (radialPower p) x = radialPowerGradient p x :=
  (hasFDerivAt_radialPower p hx).fderiv

theorem second_fderiv_radialPower (p : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (fderiv ℝ (radialPower p)) x = radialPowerHessian p x := by
  have hne : ∀ᶠ y in 𝓝 x, y ≠ (0 : E) := (isOpen_compl_singleton.mem_nhds hx)
  have he : fderiv ℝ (radialPower p) =ᶠ[𝓝 x] radialPowerGradient p :=
    hne.mono fun y hy => fderiv_radialPower p hy
  rw [he.fderiv_eq]
  exact (hasFDerivAt_radialPowerGradient p hx).fderiv

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Newtonian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Harmonicity and size estimates for the actual Newtonian kernel away from its pole. -/

noncomputable section
open scoped RealInnerProductSpace Topology
open InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem radial_rpow_step (p : ℝ) {x : E} (hx : x ≠ 0) :
    (‖x‖ ^ 2) ^ (p - 2) * ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ (p - 1) := by
  rw [← Real.rpow_add_one (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]
  congr 1
  ring

theorem radialPowerHessian_apply_bound (p : ℝ) (x v w : E) :
    ‖radialPowerHessian p x v w‖ ≤ (|2 * p * (‖x‖ ^ 2) ^ (p - 1)| +
      |4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)| * ‖x‖ ^ 2) * ‖v‖ * ‖w‖ := by
  let A := 2 * p * (‖x‖ ^ 2) ^ (p - 1)
  let B := 4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)
  rw [radialPowerHessian_apply, Real.norm_eq_abs]
  change |A * ⟪v, w⟫ + B * ⟪x, v⟫ * ⟪x, w⟫| ≤ (|A| + |B| * ‖x‖ ^ 2) * ‖v‖ * ‖w‖
  calc
    _ ≤ |A * ⟪v, w⟫| + |B * ⟪x, v⟫ * ⟪x, w⟫| := abs_add_le _ _
    _ = |A| * |⟪v, w⟫| + |B| * |⟪x, v⟫| * |⟪x, w⟫| := by simp only [abs_mul]
    _ ≤ |A| * (‖v‖ * ‖w‖) + |B| * (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) := by
      gcongr <;> exact abs_real_inner_le_norm _ _
    _ = _ := by ring

theorem radialPowerHessian_norm_le_raw (p : ℝ) (x : E) :
    ‖radialPowerHessian p x‖ ≤ |2 * p * (‖x‖ ^ 2) ^ (p - 1)| +
      |4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)| * ‖x‖ ^ 2 := by
  apply (radialPowerHessian p x).opNorm_le_bound (by positivity)
  intro v
  apply (radialPowerHessian p x v).opNorm_le_bound (by positivity)
  intro w
  exact radialPowerHessian_apply_bound p x v w

theorem radialPowerHessian_norm_le (p : ℝ) {x : E} (hx : x ≠ 0) :
    ‖radialPowerHessian p x‖ ≤
      (|2 * p| + |4 * p * (p - 1)|) * (‖x‖ ^ 2) ^ (p - 1) := by
  have h := radialPowerHessian_norm_le_raw p x
  rw [abs_mul (2 * p), abs_mul (4 * p * (p - 1)),
    abs_of_nonneg (Real.rpow_nonneg (sq_nonneg ‖x‖) (p - 1)),
    abs_of_nonneg (Real.rpow_nonneg (sq_nonneg ‖x‖) (p - 2)),
    mul_assoc _ ((‖x‖ ^ 2) ^ (p - 2)), radial_rpow_step p hx, ← add_mul] at h
  exact h

theorem laplacian_radialPower [FiniteDimensional ℝ E] (p : ℝ) {x : E} (hx : x ≠ 0) :
    (laplacian (radialPower p : E → ℝ) : E → ℝ) x =
      2 * p * ((Module.finrank ℝ E : ℝ) + 2 * (p - 1)) * (‖x‖ ^ 2) ^ (p - 1) := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (radialPower p) b]
  have hterm (i : Fin (Module.finrank ℝ E)) :
      iteratedFDeriv ℝ 2 (radialPower p) x ![b i, b i] =
        2 * p * (‖x‖ ^ 2) ^ (p - 1) +
        (4 * p * (p - 1) * (‖x‖ ^ 2) ^ (p - 2)) * ⟪x, b i⟫ ^ 2 := by
    rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
    change (fderiv ℝ (fderiv ℝ (radialPower p)) x) (b i) (b i) = _
    rw [second_fderiv_radialPower p hx]
    rw [radialPowerHessian_apply, b.inner_eq_one]
    ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, b.sum_sq_inner_left]
  rw [mul_assoc _ ((‖x‖ ^ 2) ^ (p - 2)), radial_rpow_step p hx]
  ring

omit [InnerProductSpace ℝ E] in
theorem newtonianKernel_eq_norm_rpow (m : ℕ) (x : E) :
    newtonianKernel m x = ‖x‖ ^ (2 - (m : ℝ)) := by
  unfold newtonianKernel radialPower
  rw [← Real.rpow_natCast_mul (norm_nonneg x)]
  congr 1
  push_cast
  ring

theorem laplacian_newtonianKernel [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0) :
    (laplacian (newtonianKernel (Module.finrank ℝ E) : E → ℝ) : E → ℝ) x = 0 := by
  change (laplacian (radialPower (1 - (Module.finrank ℝ E : ℝ) / 2) : E → ℝ) : E → ℝ) x = 0
  rw [laplacian_radialPower _ hx]
  have he : (Module.finrank ℝ E : ℝ) + 2 * (1 - (Module.finrank ℝ E : ℝ) / 2 - 1) = 0 := by ring
  rw [he, mul_zero, zero_mul]

theorem newtonianKernel_second_fderiv_norm_le (m : ℕ) {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (fderiv ℝ (newtonianKernel m)) x‖ ≤
      (|2 - (m : ℝ)| + |(m : ℝ) * ((m : ℝ) - 2)|) * ‖x‖ ^ (-(m : ℝ)) := by
  change ‖fderiv ℝ (fderiv ℝ (radialPower (1 - (m : ℝ) / 2))) x‖ ≤ _
  rw [second_fderiv_radialPower _ hx]
  have hc1 : 2 * (1 - (m : ℝ) / 2) = 2 - (m : ℝ) := by ring
  have hc2 : 4 * (1 - (m : ℝ) / 2) * (1 - (m : ℝ) / 2 - 1) =
      (m : ℝ) * ((m : ℝ) - 2) := by ring
  have hp : (‖x‖ ^ 2) ^ (1 - (m : ℝ) / 2 - 1) = ‖x‖ ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 1
    push_cast
    ring
  simpa only [hc1, hc2, hp] using radialPowerHessian_norm_le (1 - (m : ℝ) / 2) hx

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Singular
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The Hölder cancellation that makes the Newtonian second-derivative kernel integrable. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem newtonianSizeConstant_nonneg (m : ℕ) : 0 ≤ newtonianSizeConstant m :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem newtonianEntry_bound (m : ℕ) {y : E} (hy : y ≠ 0) (v w : E) :
    |newtonianSecond m y v w| ≤ newtonianSizeConstant m * ‖y‖ ^ (-(m : ℝ)) * ‖v‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ‖newtonianSecond m y v‖ * ‖w‖ := (newtonianSecond m y v).le_opNorm w
    _ ≤ (‖newtonianSecond m y‖ * ‖v‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right ((newtonianSecond m y).le_opNorm v) (norm_nonneg w)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (newtonianKernel_second_fderiv_norm_le m hy) (norm_nonneg v))
      (norm_nonneg w)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem compensatedNewtonianEntry_bound (f : E → ℝ) (x v w : E) {H α : ℝ}
    (hH : 0 ≤ H) (hf : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α)
    {y : E} (hy : y ≠ 0) :
    ‖compensatedNewtonianEntry f x v w y‖ ≤ H * newtonianSizeConstant (Module.finrank ℝ E) * ‖v‖ * ‖w‖ *
      ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ)) := by
  have hK := newtonianEntry_bound (Module.finrank ℝ E) hy v w
  rw [compensatedNewtonianEntry, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (H * ‖y‖ ^ α) *
        (newtonianSizeConstant (Module.finrank ℝ E) * ‖y‖ ^ (-(Module.finrank ℝ E : ℝ)) * ‖v‖ * ‖w‖) :=
      mul_le_mul (hf y) hK (abs_nonneg _) (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by
      rw [show α - (Module.finrank ℝ E : ℝ) = α + -(Module.finrank ℝ E : ℝ) by ring,
        Real.rpow_add (norm_pos_iff.mpr hy)]
      ring

omit [FiniteDimensional ℝ E] in
theorem measurable_newtonianSecond (m : ℕ) : Measurable (newtonianSecond (E := E) m) :=
  measurable_fderiv ℝ _

theorem measurable_compensatedNewtonianEntry (f : E → ℝ) (hf : Measurable f) (x v w : E) :
    Measurable (compensatedNewtonianEntry f x v w) :=
  ((hf.comp (measurable_const.sub measurable_id)).sub measurable_const).mul
    ((ContinuousLinearMap.measurable_apply w).comp
      ((ContinuousLinearMap.measurable_apply v).comp (measurable_newtonianSecond _)))

/-- This statement supplies the genuine Bochner integrability needed before differentiating a
Newtonian potential. The only regularity premise on the data is its stated Hölder increment bound. -/
theorem locallyIntegrable_compensatedNewtonianEntry (f : E → ℝ) (x v w : E)
    (hd : 1 ≤ Module.finrank ℝ E) (hf : Measurable f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrable (compensatedNewtonianEntry f x v w) μ := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  apply locallyIntegrable_of_norm_le_rpow hd
    (α := (Module.finrank ℝ E : ℝ) - α)
    (C := H * newtonianSizeConstant (Module.finrank ℝ E) * ‖v‖ * ‖w‖) (by linarith)
  · have hzero : ∀ᵐ y ∂μ, y ≠ (0 : E) := by rw [ae_iff]; simp
    filter_upwards [hzero] with y hy
    simpa only [neg_sub] using compensatedNewtonianEntry_bound f x v w hH hholder hy
  · exact (measurable_compensatedNewtonianEntry f hf x v w).aestronglyMeasurable

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_KernelScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Homogeneity and smoothness of the actual Newtonian Hessian entries. -/

noncomputable section
open scoped RealInnerProductSpace Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiffAt_newtonianEntry (m : ℕ) (v w : E) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ⊤ (newtonianEntry m v w) x := by
  have h : ContDiffAt ℝ ⊤ (newtonianKernel m : E → ℝ) x :=
    contDiffAt_radialPower _ hx
  have h1 : ContDiffAt ℝ ⊤ (fderiv ℝ (newtonianKernel m : E → ℝ)) x :=
    h.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ ⊤ (fderiv ℝ (fderiv ℝ (newtonianKernel m : E → ℝ))) x :=
    h1.fderiv_right (by norm_num)
  exact (h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const

theorem newtonianEntry_formula (m : ℕ) (v w : E) {x : E} (hx : x ≠ 0) :
    newtonianEntry m v w x =
      (2 - (m : ℝ)) * ‖x‖ ^ (-(m : ℝ)) * ⟪v, w⟫ +
      (m : ℝ) * ((m : ℝ) - 2) * ‖x‖ ^ (-(m : ℝ) - 2) * ⟪x, v⟫ * ⟪x, w⟫ := by
  change (fderiv ℝ (fderiv ℝ (radialPower (1 - (m : ℝ) / 2))) x) v w = _
  rw [second_fderiv_radialPower _ hx, radialPowerHessian_apply]
  have hc1 : 2 * (1 - (m : ℝ) / 2) = 2 - (m : ℝ) := by ring
  have hc2 : 4 * (1 - (m : ℝ) / 2) * (1 - (m : ℝ) / 2 - 1) =
      (m : ℝ) * ((m : ℝ) - 2) := by ring
  have hp1 : (‖x‖ ^ 2) ^ (1 - (m : ℝ) / 2 - 1) = ‖x‖ ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 1
    push_cast
    ring
  have hp2 : (‖x‖ ^ 2) ^ (1 - (m : ℝ) / 2 - 2) = ‖x‖ ^ (-(m : ℝ) - 2) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 1
    push_cast
    ring
  rw [hc1, hc2, hp1, hp2]

theorem newtonianEntry_smul (m : ℕ) (v w : E) {x : E} (hx : x ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    newtonianEntry m v w (c • x) = c ^ (-(m : ℝ)) * newtonianEntry m v w x := by
  have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
  rw [newtonianEntry_formula m v w hcx, newtonianEntry_formula m v w hx,
    norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  simp only [Real.mul_rpow hc.le (norm_nonneg x), real_inner_smul_left]
  have hp : c ^ (-(m : ℝ) - 2) * c ^ 2 = c ^ (-(m : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_add hc]
    congr 1
    ring
  calc
    _ = c ^ (-(m : ℝ)) * ((2 - (m : ℝ)) * ‖x‖ ^ (-(m : ℝ)) * ⟪v, w⟫) +
        (c ^ (-(m : ℝ) - 2) * c ^ 2) *
          ((m : ℝ) * ((m : ℝ) - 2) * ‖x‖ ^ (-(m : ℝ) - 2) * ⟪x, v⟫ * ⟪x, w⟫) := by ring
    _ = _ := by rw [hp]; ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_KernelDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Decay of the derivative of the actual Newtonian Hessian kernel. -/

noncomputable section
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem fderiv_smul_of_eventual_scaling (f : E → ℝ) (c a : ℝ) (x : E)
    (hc : c ≠ 0) (hf : DifferentiableAt ℝ f x)
    (hfc : DifferentiableAt ℝ f (c • x))
    (hh : ∀ᶠ y in 𝓝 x, f (c • y) = a * f y) :
    fderiv ℝ f (c • x) = (a / c) • fderiv ℝ f x := by
  have hl := hfc.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  have hr : HasFDerivAt (fun y => f (c • y)) (a • fderiv ℝ f x) x :=
    (hf.hasFDerivAt.const_mul a).congr_of_eventuallyEq hh
  have he := hl.unique hr
  ext v
  have hev := congrArg (fun L : E →L[ℝ] ℝ => L v) he
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_eq_mul] at hev
  change (fderiv ℝ f (c • x)) v = (a / c) * (fderiv ℝ f x) v
  apply (mul_left_cancel₀ hc)
  calc
    c * (fderiv ℝ f (c • x)) v = a * (fderiv ℝ f x) v := hev
    _ = c * ((a / c) * (fderiv ℝ f x) v) := by field_simp

theorem fderiv_newtonianEntry_smul (m : ℕ) (v w : E) {x : E} (hx : x ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    fderiv ℝ (newtonianEntry m v w) (c • x) =
      c ^ (-(m : ℝ) - 1) • fderiv ℝ (newtonianEntry m v w) x := by
  have hh : ∀ᶠ y in 𝓝 x,
      newtonianEntry m v w (c • y) = c ^ (-(m : ℝ)) * newtonianEntry m v w y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact newtonianEntry_smul m v w hy hc
  have h := fderiv_smul_of_eventual_scaling (newtonianEntry m v w) c (c ^ (-(m : ℝ))) x
    hc.ne' ((contDiffAt_newtonianEntry m v w hx).differentiableAt (by norm_num))
    ((contDiffAt_newtonianEntry m v w (smul_ne_zero hc.ne' hx)).differentiableAt (by norm_num)) hh
  rwa [← Real.rpow_sub_one hc.ne'] at h

theorem newtonianEntry_fderiv_decay [FiniteDimensional ℝ E] (m : ℕ) (v w : E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E, x ≠ 0 →
      ‖fderiv ℝ (newtonianEntry m v w) x‖ ≤ C * ‖x‖ ^ (-(m : ℝ) - 1) := by
  have hc : ContinuousOn (fun x => ‖fderiv ℝ (newtonianEntry m v w) x‖)
      (Metric.sphere (0 : E) 1) := by
    intro x hx
    have hx0 : x ≠ 0 := by intro he; simp [he] at hx
    exact ((contDiffAt_newtonianEntry m v w hx0).continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn hc
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro x hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let q := ‖x‖⁻¹ • x
  have hq : q ∈ Metric.sphere (0 : E) 1 := by
    simp [q, norm_smul, hn.ne']
  have hq0 : q ≠ 0 := by intro he; simp [he] at hq
  have hs := fderiv_newtonianEntry_smul m v w hq0 hn
  have he : ‖x‖ • q = x := smul_inv_smul₀ hn.ne' x
  rw [he] at hs
  have hb : ‖fderiv ℝ (newtonianEntry m v w) q‖ ≤ |B| + 1 := by
    have hb' := hB q hq
    simp only [Real.norm_eq_abs, abs_norm] at hb'
    exact hb'.trans (by linarith [le_abs_self B])
  rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn _)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb
    (Real.rpow_nonneg hn.le (-(m : ℝ) - 1))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_RadialMoments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Radial second moments and the symmetry behind Newtonian kernel cancellation. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder

theorem radialMoment_offDiagonal {m : ℕ} (ρ : ℝ → ℝ) (i j : Fin m) (hij : i ≠ j) :
    radialMoment ρ i j = 0 := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = -y i := by simp [e]
  have hej (y : EuclideanSpace ℝ (Fin m)) : e y j = y j := by simp [e, hij.symm]
  have he := MeasureTheory.integral_comp e
    (fun y : EuclideanSpace ℝ (Fin m) => ρ ‖y‖ * y i * y j)
  simp only [e.norm_map, hei, hej] at he
  have hf : (fun y : EuclideanSpace ℝ (Fin m) => ρ ‖y‖ * -y i * y j) =
      fun y => -(ρ ‖y‖ * y i * y j) := by funext y; ring
  rw [hf, integral_neg] at he
  dsimp [radialMoment]
  linarith

theorem radialMoment_diagonal_eq {m : ℕ} (ρ : ℝ → ℝ) (i j : Fin m) :
    radialMoment ρ i i = radialMoment ρ j j := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = y j := by
    simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have he := MeasureTheory.integral_comp e
    (fun y : EuclideanSpace ℝ (Fin m) => ρ ‖y‖ * y i * y i)
  simp only [e.norm_map, hei] at he
  exact he.symm

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Cancellation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact cancellation of the actual Newtonian Hessian on concentric annuli. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder

theorem newtonianEntry_coordinate {m : ℕ} (i j : Fin m)
    (y : EuclideanSpace ℝ (Fin m)) (hy : y ≠ 0) :
    newtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y =
      (2 - (m : ℝ)) * ‖y‖ ^ (-(m : ℝ)) * (if i = j then 1 else 0) +
        (m : ℝ) * (m - 2) * ‖y‖ ^ (-(m : ℝ) - 2) * y i * y j := by
  rw [newtonianEntry_formula m _ _ hy]
  by_cases hij : i = j
  · subst j
    simp [EuclideanSpace.inner_single_right]
  · simp [EuclideanSpace.inner_single_right, hij, Ne.symm hij]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_NearField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The quantitative near-field estimate for the Newtonian Hessian singular integral. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrableOn_compensatedNewtonianEntry (f : E → ℝ) (x v w : E)
    (hd : 1 ≤ Module.finrank ℝ E) (hf : Measurable f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α)
    (μ : Measure E) [μ.IsAddHaarMeasure] (R : ℝ) :
    IntegrableOn (compensatedNewtonianEntry f x v w) (ball 0 R) μ :=
  ((locallyIntegrable_compensatedNewtonianEntry f x v w hd hf hH hα hholder μ).integrableOn_isCompact
    (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Potential
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual Newtonian convolution and its classical derivatives for smooth compact data. -/

noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

theorem locallyIntegrable_newtonianKernel {m : ℕ} (hm : 1 ≤ m) :
    LocallyIntegrable (newtonianKernel (E := EuclideanSpace ℝ (Fin m)) m) := by
  apply locallyIntegrable_of_norm_le_rpow (by simpa using hm)
    (α := (m : ℝ) - 2) (C := 1) (by simp only [finrank_euclideanSpace_fin] <;> linarith)
  · filter_upwards [] with y
    rw [newtonianKernel_eq_norm_rpow, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), one_mul]
    simp only [neg_sub]
    exact le_rfl
  · have he : newtonianKernel (E := EuclideanSpace ℝ (Fin m)) m =
        fun y => ‖y‖ ^ (2 - (m : ℝ)) := funext (newtonianKernel_eq_norm_rpow m)
    rw [he]
    exact (measurable_norm.pow_const _).aestronglyMeasurable

theorem newtonianPotential_eq_convolution {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    newtonianPotential f =
      newtonianKernel m ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f := rfl

theorem newtonianPotential_integrable {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y => newtonianKernel m y * f (x - y)) :=
  hfc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_newtonianKernel hm) hf x

theorem contDiff_newtonianPotential {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) {k : ℕ∞} (hf : ContDiff ℝ k f)
    (hfc : HasCompactSupport f) : ContDiff ℝ k (newtonianPotential f) := by
  rw [newtonianPotential_eq_convolution]
  exact hfc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_newtonianKernel hm) hf

theorem hasFDerivAt_newtonianPotential {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (newtonianPotential f)
      ((newtonianKernel m ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR
        (EuclideanSpace ℝ (Fin m)), volume] fderiv ℝ f) x) x := by
  rw [newtonianPotential_eq_convolution]
  exact hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (locallyIntegrable_newtonianKernel hm) hf x

end OAI.Analysis.PDE.Schauder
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

theorem fderiv_newtonianPotential_apply {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (newtonianPotential f) x v = newtonianPotential (fun y => fderiv ℝ f y v) x := by
  have hi := (hfc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m)))
    (locallyIntegrable_newtonianKernel hm) (hf.continuous_fderiv one_ne_zero) x
  rw [(hasFDerivAt_newtonianPotential hm f hf hfc x).fderiv]
  change (∫ y, (ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m))
    (newtonianKernel m y) (fderiv ℝ f (x - y))) v = _
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

theorem fderiv_apply_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → E →L[ℝ] F) (x v w : E) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => g y v) x w = fderiv ℝ g x w v := by
  rw [fderiv_clm_apply hg (differentiableAt_const v)]
  simp

theorem second_fderiv_newtonianPotential_apply {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x v w =
      newtonianPotential (fun y => fderiv ℝ (fderiv ℝ f) y v w) x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 (fun y => fderiv ℝ f y w) := hDf.clm_apply contDiff_const
  have hU : ContDiff ℝ 2 (newtonianPotential f) := contDiff_newtonianPotential hm f hf hfc
  have hDU : ContDiff ℝ 1 (fderiv ℝ (newtonianPotential f)) := hU.fderiv_right (by norm_num)
  have he : (fun y => fderiv ℝ (newtonianPotential f) y w) =
      newtonianPotential (fun y => fderiv ℝ f y w) :=
    funext (fun y => fderiv_newtonianPotential_apply hm f hf1 hfc y w)
  rw [← fderiv_apply_const _ x w v (hDU.differentiable one_ne_zero x), he,
    fderiv_newtonianPotential_apply hm _ hg (hfc.fderiv_apply ℝ w)]
  congr 1
  funext y
  exact fderiv_apply_const _ y w v (hDf.differentiable one_ne_zero y)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Regularized
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth regularizations of the Newtonian kernel and their actual Hessians. -/

noncomputable section
open scoped RealInnerProductSpace Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiff_shiftedRadialPower (p : ℝ) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ⊤ (shiftedRadialPower (E := E) p s) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((contDiff_const.add (contDiff_norm_sq ℝ)).contDiffAt).rpow_const_of_ne
    (ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg ‖x‖)))

theorem hasFDerivAt_shiftedRadialPower (p : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    HasFDerivAt (shiftedRadialPower p s) (shiftedRadialGradient p s x) x := by
  have h := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add s).rpow_const
    (p := p) (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg ‖x‖))))
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at h
  have hc : (p * (s + ‖x‖ ^ 2) ^ (p - 1)) * 2 = 2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) := by ring
  simpa only [shiftedRadialPower, shiftedRadialGradient, smul_smul, Nat.cast_ofNat, hc] using! h

theorem shiftedRadialHessian_apply (p s : ℝ) (x v w : E) :
    shiftedRadialHessian p s x v w =
      2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2) * ⟪x, v⟫ * ⟪x, w⟫ := by
  simp [shiftedRadialHessian, smul_eq_mul, mul_assoc]

theorem hasFDerivAt_shiftedRadialGradient (p : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    HasFDerivAt (shiftedRadialGradient p s) (shiftedRadialHessian p s x) x := by
  have hp := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add s).rpow_const
    (p := p - 1) (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg ‖x‖))))
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hp
  have h := (hp.const_mul (2 * p)).smul (realInnerBilinear (E := E)).hasFDerivAt
  convert! h using 1
  all_goals try with_reducible_and_instances rfl
  ext v w
  change 2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2) * (⟪x, v⟫ * ⟪x, w⟫) =
    2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      (2 * p * (((p - 1) * (s + ‖x‖ ^ 2) ^ (p - 1 - 1) * 2) * ⟪x, v⟫)) * ⟪x, w⟫
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

theorem fderiv_shiftedRadialPower (p : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    fderiv ℝ (shiftedRadialPower p s) x = shiftedRadialGradient p s x :=
  (hasFDerivAt_shiftedRadialPower p hs x).fderiv

theorem second_fderiv_shiftedRadialPower (p : ℝ) {s : ℝ} (hs : 0 < s) (x : E) :
    fderiv ℝ (fderiv ℝ (shiftedRadialPower p s)) x = shiftedRadialHessian p s x := by
  have he : fderiv ℝ (shiftedRadialPower (E := E) p s) = shiftedRadialGradient p s :=
    funext (fderiv_shiftedRadialPower p hs)
  rw [he]
  exact (hasFDerivAt_shiftedRadialGradient p hs x).fderiv

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_RegularizedBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform singular majorants for the smooth Newtonian regularizations. -/

noncomputable section
open scoped RealInnerProductSpace Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem shiftedRadialHessian_apply_bound (p s : ℝ) (x v w : E) :
    ‖shiftedRadialHessian p s x v w‖ ≤ (|2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)| +
      |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)| * ‖x‖ ^ 2) * ‖v‖ * ‖w‖ := by
  rw [shiftedRadialHessian_apply, Real.norm_eq_abs]
  calc
    _ ≤ |2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫| +
        |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2) * ⟪x, v⟫ * ⟪x, w⟫| := abs_add_le _ _
    _ = |2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)| * |⟪v, w⟫| +
        |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)| * |⟪x, v⟫| * |⟪x, w⟫| := by
      simp only [abs_mul]
    _ ≤ |2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)| * (‖v‖ * ‖w‖) +
        |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)| * (‖x‖ * ‖v‖) * (‖x‖ * ‖w‖) := by
      gcongr <;> exact abs_real_inner_le_norm _ _
    _ = _ := by ring

theorem shiftedRadialHessian_apply_le_singular {p s : ℝ} (hp : p ≤ 1) (hs : 0 ≤ s)
    {x : E} (hx : x ≠ 0) (v w : E) :
    ‖shiftedRadialHessian p s x v w‖ ≤
      (|2 * p| + |4 * p * (p - 1)|) * (‖x‖ ^ 2) ^ (p - 1) * ‖v‖ * ‖w‖ := by
  have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hsx : 0 < s + ‖x‖ ^ 2 := add_pos_of_nonneg_of_pos hs hx2
  have hrad : (s + ‖x‖ ^ 2) ^ (p - 2) * ‖x‖ ^ 2 ≤ (s + ‖x‖ ^ 2) ^ (p - 1) := by
    calc
      _ ≤ (s + ‖x‖ ^ 2) ^ (p - 2) * (s + ‖x‖ ^ 2) := by gcongr; linarith
      _ = _ := by rw [← Real.rpow_add_one hsx.ne']; congr 1; ring
  have hpow : (s + ‖x‖ ^ 2) ^ (p - 1) ≤ (‖x‖ ^ 2) ^ (p - 1) :=
    Real.rpow_le_rpow_of_nonpos hx2 (by linarith) (by linarith)
  have hc : |2 * p * (s + ‖x‖ ^ 2) ^ (p - 1)| +
      |4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2)| * ‖x‖ ^ 2 ≤
        (|2 * p| + |4 * p * (p - 1)|) * (‖x‖ ^ 2) ^ (p - 1) := by
    rw [abs_mul (2 * p), abs_mul (4 * p * (p - 1)),
      abs_of_nonneg (Real.rpow_nonneg hsx.le _), abs_of_nonneg (Real.rpow_nonneg hsx.le _)]
    have h1 := mul_le_mul_of_nonneg_left hrad (abs_nonneg (4 * p * (p - 1)))
    have h2 := mul_le_mul_of_nonneg_left hpow (add_nonneg (abs_nonneg (2 * p)) (abs_nonneg (4 * p * (p - 1))))
    nlinarith
  exact (shiftedRadialHessian_apply_bound p s x v w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg v)) (norm_nonneg w))

theorem shiftedNewtonianHessian_bound (m : ℕ) {s : ℝ} (hs : 0 ≤ s)
    {x : E} (hx : x ≠ 0) (v w : E) :
    ‖shiftedRadialHessian (1 - (m : ℝ) / 2) s x v w‖ ≤
      newtonianSizeConstant m * ‖x‖ ^ (-(m : ℝ)) * ‖v‖ * ‖w‖ := by
  have h := shiftedRadialHessian_apply_le_singular (p := 1 - (m : ℝ) / 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) hs hx v w
  have hc1 : 2 * (1 - (m : ℝ) / 2) = 2 - (m : ℝ) := by ring
  have hc2 : 4 * (1 - (m : ℝ) / 2) * (1 - (m : ℝ) / 2 - 1) = (m : ℝ) * (m - 2) := by ring
  have hp : (‖x‖ ^ 2) ^ (1 - (m : ℝ) / 2 - 1) = ‖x‖ ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg x)]
    congr 1
    norm_num
    ring
  simpa only [hc1, hc2, hp, newtonianSizeConstant] using h

theorem tendsto_shiftedRadialHessian (p : ℝ) {x : E} (hx : x ≠ 0) (v w : E) :
    Filter.Tendsto (fun s : ℝ => shiftedRadialHessian p s x v w) (𝓝 0)
      (𝓝 (radialPowerHessian p x v w)) := by
  have hbase : ContinuousAt (fun s : ℝ => s + ‖x‖ ^ 2) 0 := by fun_prop
  have hne : (0 : ℝ) + ‖x‖ ^ 2 ≠ 0 := by simpa using pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h1 := hbase.rpow_const (p := p - 1) (Or.inl hne)
  have h2 := hbase.rpow_const (p := p - 2) (Or.inl hne)
  have ht : ContinuousAt (fun s : ℝ =>
      2 * p * (s + ‖x‖ ^ 2) ^ (p - 1) * ⟪v, w⟫ +
      4 * p * (p - 1) * (s + ‖x‖ ^ 2) ^ (p - 2) * ⟪x, v⟫ * ⟪x, w⟫) 0 :=
    ((continuousAt_const.mul h1).mul continuousAt_const).add
      (((continuousAt_const.mul h2).mul continuousAt_const).mul continuousAt_const)
  simpa only [shiftedRadialHessian_apply, radialPowerHessian_apply, zero_add] using ht.tendsto

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_PolarBall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Polar integration on a Euclidean ball, with its exact volume normalization. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem integral_ball_radial {m : ℕ} (hm : 1 ≤ m) (g : ℝ → ℝ) (R : ℝ) :
    (∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) R, g ‖y‖) =
      (m : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        ∫ t in Ioo (0 : ℝ) R, t ^ (m - 1) * g t := by
  let E := EuclideanSpace ℝ (Fin m)
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by
    change 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin m))
    simpa using (show 0 < m by omega))
  have he := integral_fun_norm_addHaar (volume : Measure E) ((Iio R).indicator g)
  have hspace : (fun y : E => (Iio R).indicator g ‖y‖) = (ball (0 : E) R).indicator (fun y => g ‖y‖) := by
    funext y
    by_cases hy : ‖y‖ < R <;> simp [hy]
  have hscalar (t : ℝ) : t ^ (m - 1) • (Iio R).indicator g t =
      (Iio R).indicator (fun t => t ^ (m - 1) * g t) t := by
    by_cases ht : t < R <;> simp [ht, smul_eq_mul]
  rw [hspace, integral_indicator measurableSet_ball] at he
  simp only [E, finrank_euclideanSpace_fin, hscalar, nsmul_eq_mul, smul_eq_mul] at he
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio] at he
  simpa only [mul_assoc] using he

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_RadialFlux
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact one-dimensional flux integral for a smooth radial power. -/

noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder

theorem hasDerivAt_radialFlux {m : ℕ} (hm : 1 ≤ m) (p : ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (radialFlux m p s) (t ^ (m - 1) * radialTrace m p s t) t := by
  have hb := (((hasDerivAt_id t).pow 2).const_add s).rpow_const
    (p := p - 1) (Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg t))))
  have h := (((hasDerivAt_id t).pow m).mul hb).const_mul (2 * p)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    dsimp [radialFlux]
    ring
  · have ht : t ^ m = t ^ (m - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    dsimp [radialTrace]
    rw [ht, show p - 1 - 1 = p - 2 by ring]
    ring

theorem continuous_radialTrace (m : ℕ) (p : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (radialTrace m p s) := by
  have hb : Continuous (fun t : ℝ => s + t ^ 2) := by fun_prop
  have hn (t : ℝ) : s + t ^ 2 ≠ 0 := ne_of_gt (add_pos_of_pos_of_nonneg hs (sq_nonneg t))
  have h1 : Continuous (fun t : ℝ => (s + t ^ 2) ^ (p - 1)) := hb.rpow_const (fun t => Or.inl (hn t))
  have h2 : Continuous (fun t : ℝ => (s + t ^ 2) ^ (p - 2)) := hb.rpow_const (fun t => Or.inl (hn t))
  exact ((continuous_const.mul h1).add ((continuous_const.mul h2).mul (continuous_id.pow 2)))

theorem integral_radialTrace {m : ℕ} (hm : 1 ≤ m) (p : ℝ) {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) :
    (∫ t in Ioo (0 : ℝ) R, t ^ (m - 1) * radialTrace m p s t) =
      2 * p * R ^ m * (s + R ^ 2) ^ (p - 1) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (m - 1) * radialTrace m p s t) volume 0 R :=
    ((continuous_id.pow _).mul (continuous_radialTrace m p hs)).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_radialFlux hm p hs t) hi
  rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo] at he
  simpa [radialFlux, show m ≠ 0 by omega] using he

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_BallMoments
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Radial quadratic moments on a ball. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {m : ℕ}

theorem ballWeight_integral (ρ : ℝ → ℝ) (R : ℝ) (f : EuclideanSpace ℝ (Fin m) → ℝ) :
    (∫ y, ballWeight ρ R ‖y‖ * f y) = ∫ y in ball 0 R, ρ ‖y‖ * f y := by
  rw [← integral_indicator measurableSet_ball]
  congr 1
  funext y
  by_cases hy : ‖y‖ < R <;> simp [ballWeight, hy]

theorem ballMoment_offDiagonal (ρ : ℝ → ℝ) (R : ℝ) (i j : Fin m) (hij : i ≠ j) :
    (∫ y in ball 0 R, ρ ‖y‖ * (y : EuclideanSpace ℝ (Fin m)) i * y j) = 0 := by
  have h := radialMoment_offDiagonal (ballWeight ρ R) i j hij
  simpa only [radialMoment, mul_assoc, ballWeight_integral] using h

theorem ballMoment_diagonal_eq (ρ : ℝ → ℝ) (R : ℝ) (i j : Fin m) :
    (∫ y in ball 0 R, ρ ‖y‖ * (y : EuclideanSpace ℝ (Fin m)) i * y i) =
      ∫ y in ball 0 R, ρ ‖y‖ * (y : EuclideanSpace ℝ (Fin m)) j * y j := by
  have h := radialMoment_diagonal_eq (ballWeight ρ R) i j
  simpa only [radialMoment, mul_assoc, ballWeight_integral] using h

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_RegularizedMass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exact Hessian mass of a smooth radial regularization on a ball. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped RealInnerProductSpace BigOperators
namespace OAI.Analysis.PDE.Schauder

theorem continuous_shiftedRadialHessian_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ) {s : ℝ} (hs : 0 < s) (v w : E) :
    Continuous (fun x => shiftedRadialHessian p s x v w) := by
  have h1 := (contDiff_shiftedRadialPower (E := E) (p - 1) hs).continuous
  have h2 := (contDiff_shiftedRadialPower (E := E) (p - 2) hs).continuous
  have he : (fun x => shiftedRadialHessian p s x v w) = fun x =>
      2 * p * shiftedRadialPower (p - 1) s x * ⟪v, w⟫ +
      4 * p * (p - 1) * shiftedRadialPower (p - 2) s x * ⟪x, v⟫ * ⟪x, w⟫ := by
    funext x
    exact shiftedRadialHessian_apply p s x v w
  rw [he]
  exact ((continuous_const.mul h1).mul continuous_const).add
    (((continuous_const.mul h2).mul (continuous_id.inner continuous_const)).mul
      (continuous_id.inner continuous_const))

theorem integrableOn_continuous_ball {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : Continuous f) (R : ℝ) : IntegrableOn f (ball 0 R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall

theorem shiftedRadialHessian_coordinate {m : ℕ} (p s : ℝ) (i j : Fin m)
    (y : EuclideanSpace ℝ (Fin m)) :
    shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      2 * p * (s + ‖y‖ ^ 2) ^ (p - 1) * (if i = j then 1 else 0) +
      4 * p * (p - 1) * (s + ‖y‖ ^ 2) ^ (p - 2) * y i * y j := by
  rw [shiftedRadialHessian_apply]
  by_cases hij : i = j
  · subst j
    simp [EuclideanSpace.inner_single_right]
  · simp [EuclideanSpace.inner_single_right, hij, Ne.symm hij]

theorem shiftedRadialHessian_ball_diag_eq {m : ℕ} (p : ℝ) {s : ℝ} (hs : 0 < s)
    (R : ℝ) (i j : Fin m) :
    (∫ y in ball 0 R, shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))) =
    ∫ y in ball 0 R, shiftedRadialHessian p s y (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) := by
  have hA := integrableOn_continuous_ball
    (fun y : EuclideanSpace ℝ (Fin m) => 2 * p * (s + ‖y‖ ^ 2) ^ (p - 1))
    ((contDiff_shiftedRadialPower (p - 1) hs).continuous.const_mul _) R
  have hB (i : Fin m) := integrableOn_continuous_ball
    (fun y : EuclideanSpace ℝ (Fin m) => 4 * p * (p - 1) * (s + ‖y‖ ^ 2) ^ (p - 2) * y i * y i)
    ((((contDiff_shiftedRadialPower (p - 2) hs).continuous.const_mul _).mul
      (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i)).mul
        (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i)) R
  simp_rw [shiftedRadialHessian_coordinate, ite_true, mul_one]
  rw [integral_add hA (hB i), integral_add hA (hB j)]
  congr 1
  exact ballMoment_diagonal_eq (fun t => 4 * p * (p - 1) * (s + t ^ 2) ^ (p - 2)) R i j

theorem shiftedRadialHessian_ball_offDiagonal {m : ℕ} (p s R : ℝ) (i j : Fin m) (hij : i ≠ j) :
    (∫ y in ball 0 R, shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))) = 0 := by
  simp_rw [shiftedRadialHessian_coordinate, ite_eq_right hij, mul_zero, zero_add]
  exact ballMoment_offDiagonal (fun t => 4 * p * (p - 1) * (s + t ^ 2) ^ (p - 2)) R i j hij

theorem shiftedRadialHessian_trace {m : ℕ} (p s : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin m, shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))) = radialTrace m p s ‖y‖ := by
  simp_rw [shiftedRadialHessian_coordinate, ite_true, mul_one]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : (∑ i : Fin m, 4 * p * (p - 1) * (s + ‖y‖ ^ 2) ^ (p - 2) * y i * y i) =
      4 * p * (p - 1) * (s + ‖y‖ ^ 2) ^ (p - 2) * ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  dsimp [radialTrace]
  ring

theorem shiftedRadialHessian_ball_mass {m : ℕ} (hm : 1 ≤ m) (p : ℝ) {s R : ℝ}
    (hs : 0 < s) (hR : 0 ≤ R) (i : Fin m) :
    (∫ y in ball 0 R, shiftedRadialHessian p s y (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))) =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        (2 * p * R ^ m * (s + R ^ 2) ^ (p - 1)) := by
  apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by exact_mod_cast (show m ≠ 0 by omega))
  calc
    _ = ∑ j : Fin m, ∫ y in ball 0 R, shiftedRadialHessian p s y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
      simp_rw [shiftedRadialHessian_ball_diag_eq p hs R _ i]
      simp
    _ = ∫ y in ball 0 R, ∑ j : Fin m, shiftedRadialHessian p s y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
      exact (MeasureTheory.integral_finsetSum Finset.univ fun j _ =>
        integrableOn_continuous_ball _ (continuous_shiftedRadialHessian_apply p hs _ _) R).symm
    _ = ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) R, radialTrace m p s ‖y‖ := by
      simp only [shiftedRadialHessian_trace]
    _ = _ := by rw [integral_ball_radial hm, integral_radialTrace hm p hs hR]; ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Green
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Twice integrating smooth kernels against compactly supported data by parts. -/

noncomputable section
open _root_.MeasureTheory
namespace OAI.Analysis.PDE.Schauder

theorem integral_mul_fderiv_compact {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (v : EuclideanSpace ℝ (Fin m)) :
    (∫ y, K y * fderiv ℝ f y v) = -∫ y, fderiv ℝ K y v * f y := by
  have hDK : Continuous (fun y => fderiv ℝ K y v) :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDf : Continuous (fun y => fderiv ℝ f y v) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hDK.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    ((hK.continuous.mul hDf).integrable_of_hasCompactSupport (hfc.fderiv_apply ℝ v).mul_left)
    ((hK.continuous.mul hf.continuous).integrable_of_hasCompactSupport hfc.mul_left)
    (fun y _ => hK.differentiable one_ne_zero y) (fun y _ => hf.differentiable one_ne_zero y)

theorem integral_mul_second_fderiv_compact {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 2 K) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (v w : EuclideanSpace ℝ (Fin m)) :
    (∫ y, K y * fderiv ℝ (fderiv ℝ f) y v w) =
      ∫ y, fderiv ℝ (fderiv ℝ K) y w v * f y := by
  have hDK : ContDiff ℝ 1 (fderiv ℝ K) := hK.fderiv_right (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hKv : ContDiff ℝ 1 (fun y => fderiv ℝ K y v) := hDK.clm_apply contDiff_const
  have hfw : ContDiff ℝ 1 (fun y => fderiv ℝ f y w) := hDf.clm_apply contDiff_const
  calc
    _ = ∫ y, K y * fderiv ℝ (fun z => fderiv ℝ f z w) y v := by
      congr 1
      funext y
      rw [fderiv_apply_const _ y w v (hDf.differentiable one_ne_zero y)]
    _ = -∫ y, fderiv ℝ K y v * fderiv ℝ f y w :=
      integral_mul_fderiv_compact K _ (hK.of_le (by norm_num)) hfw (hfc.fderiv_apply ℝ w) v
    _ = ∫ y, fderiv ℝ (fun z => fderiv ℝ K z v) y w * f y := by
      rw [integral_mul_fderiv_compact _ f hKv (hf.of_le (by norm_num)) hfc w, neg_neg]
    _ = _ := by
      congr 1
      funext y
      rw [fderiv_apply_const _ y v w (hDK.differentiable one_ne_zero y)]

theorem shiftedRadialHessian_green {m : ℕ} (p : ℝ) {s : ℝ} (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (v w : EuclideanSpace ℝ (Fin m)) :
    (∫ y, shiftedRadialPower p s y * fderiv ℝ (fderiv ℝ f) y v w) =
      ∫ y, shiftedRadialHessian p s y v w * f y := by
  rw [integral_mul_second_fderiv_compact _ f
    ((contDiff_shiftedRadialPower p hs).of_le (by norm_num)) hf hfc v w]
  congr 1
  funext y
  rw [second_fderiv_shiftedRadialPower p hs y]
  congr 1
  simp only [shiftedRadialHessian_apply, real_inner_comm w v]
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Reflection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Translation and reflection identities for actual Fréchet derivatives. -/

noncomputable section
namespace OAI.Analysis.PDE.Schauder

theorem fderiv_reflect_translate {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (hf : Differentiable ℝ f) (x y : E) :
    fderiv ℝ (fun z => f (x - z)) y = -fderiv ℝ f (x - y) := by
  have hg : HasFDerivAt (fun z : E => x - z) (-ContinuousLinearMap.id ℝ E) y := by
    simpa using! (hasFDerivAt_const x y).sub (hasFDerivAt_id y)
  simpa using! ((hf (x - y)).hasFDerivAt.comp y hg).fderiv

theorem second_fderiv_reflect_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x y v w : E) :
    fderiv ℝ (fderiv ℝ (fun z => f (x - z))) y v w =
      fderiv ℝ (fderiv ℝ f) (x - y) v w := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he : fderiv ℝ (fun z => f (x - z)) = fun z => -fderiv ℝ f (x - z) := by
    funext z
    exact fderiv_reflect_translate f (hf.differentiable (by norm_num)) x z
  rw [he]
  change (fderiv ℝ (-(fun z => fderiv ℝ f (x - z))) y) v w = _
  rw [fderiv_neg, fderiv_reflect_translate (fderiv ℝ f) (hDf.differentiable one_ne_zero) x y, neg_neg]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth even radial cutoffs for the sharp near/far Schauder decomposition. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem radialCutoff_neg (r : ℝ) (y : E) : radialCutoff r (-y) = radialCutoff r y := by
  simp [radialCutoff]

theorem radialCutoff_one {r : ℝ} (hr : 0 < r) {y : E} (hy : ‖y‖ ≤ r) : radialCutoff r y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have he : ‖r⁻¹ • y‖ = ‖y‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    ring
  rw [he]
  have hq : ‖y‖ / r ≤ 1 := (div_le_one hr).mpr hy
  have hq0 : 0 ≤ ‖y‖ / r := div_nonneg (norm_nonneg _) hr.le
  nlinarith

theorem radialCutoff_unit_rescale (r : ℝ) (y : E) : radialCutoff r y = radialCutoff 1 (r⁻¹ • y) := by
  simp [radialCutoff]

theorem radialCutoff_fderiv_zero_outside {r : ℝ} (hr : 0 < r) {y : E} (hy : 2 * r < ‖y‖) :
    fderiv ℝ (radialCutoff (E := E) r) y = 0 := by
  have he : radialCutoff (E := E) r =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [((isOpen_lt continuous_const continuous_norm).mem_nhds hy)] with z hz
    exact radialCutoff_zero hr hz.le
  rw [he.fderiv_eq]
  simp

theorem radialCutoff_fderiv_scale {r : ℝ} (y : E) :
    fderiv ℝ (radialCutoff (E := E) r) y =
      (fderiv ℝ (radialCutoff (E := E) 1) (r⁻¹ • y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ E) := by
  have hlin : HasFDerivAt (fun z : E => r⁻¹ • z) (r⁻¹ • ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id y).const_smul _
  have h := ((contDiff_radialCutoff (E := E) 1).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (r⁻¹ • y)).hasFDerivAt.comp y hlin
  have he : radialCutoff (E := E) r = (radialCutoff (E := E) 1) ∘ (fun z : E => r⁻¹ • z) :=
    funext (radialCutoff_unit_rescale r)
  rw [he]
  exact h.fderiv

theorem radialCutoff_fderiv_bound [FiniteDimensional ℝ E] :
    ∃ C > 0, ∀ (r : ℝ), 0 < r → ∀ y : E, ‖fderiv ℝ (radialCutoff r) y‖ ≤ C / r := by
  obtain ⟨C, hC⟩ := ((hasCompactSupport_radialCutoff (E := E) zero_lt_one).fderiv ℝ).exists_bound_of_continuous
    ((contDiff_radialCutoff 1).continuous_fderiv (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro r hr y
  rw [radialCutoff_fderiv_scale]
  calc
    _ ≤ ‖fderiv ℝ (radialCutoff 1) (r⁻¹ • y)‖ * ‖r⁻¹ • ContinuousLinearMap.id ℝ E‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (max C 0 + 1) * (r⁻¹ * 1) := by
      apply mul_le_mul (le_trans (hC _) (by linarith [le_max_left C 0]))
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
        exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (inv_nonneg.mpr hr.le)
      · positivity
      · positivity
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Truncation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Globally smooth, even far-field Newtonian kernels and their odd derivatives. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem newtonianEntry_neg (m : ℕ) (v w y : E) : newtonianEntry m v w (-y) = newtonianEntry m v w y := by
  by_cases hy : y = 0
  · simp [hy]
  · rw [newtonianEntry_formula m v w (neg_ne_zero.mpr hy), newtonianEntry_formula m v w hy]
    simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_zero (m : ℕ) (v w : E) {r : ℝ} (hr : 0 < r)
    {y : E} (hy : ‖y‖ ≤ r) : truncatedNewtonianEntry m v w r y = 0 := by
  simp [truncatedNewtonianEntry, radialCutoff_one hr hy]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_eventually_zero (m : ℕ) (v w : E) {r : ℝ} (hr : 0 < r)
    {y : E} (hy : ‖y‖ < r) : truncatedNewtonianEntry m v w r =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
  exact truncatedNewtonianEntry_zero m v w hr hz.le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_truncatedNewtonianEntry (m : ℕ) (v w : E) {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (truncatedNewtonianEntry m v w r) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    exact contDiffAt_const.congr_of_eventuallyEq
      (truncatedNewtonianEntry_eventually_zero m v w hr (by simpa using hr))
  · exact (contDiffAt_const.sub (contDiff_radialCutoff r).contDiffAt).mul
      ((contDiffAt_newtonianEntry m v w hy).of_le le_top)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_neg (m : ℕ) (v w y : E) (r : ℝ) :
    truncatedNewtonianEntry m v w r (-y) = truncatedNewtonianEntry m v w r y := by
  simp only [truncatedNewtonianEntry, radialCutoff_neg, newtonianEntry_neg]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_fderiv_neg (m : ℕ) (v w y : E) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (truncatedNewtonianEntry m v w r) (-y) =
      -fderiv ℝ (truncatedNewtonianEntry m v w r) y := by
  have hdiff := (contDiff_truncatedNewtonianEntry m v w hr).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have h := fderiv_reflect_translate (truncatedNewtonianEntry m v w r) hdiff 0 y
  have he : (fun z : E => truncatedNewtonianEntry m v w r (0 - z)) = truncatedNewtonianEntry m v w r := by
    funext z
    simp only [zero_sub, truncatedNewtonianEntry_neg]
  rw [he, zero_sub] at h
  exact (neg_eq_iff_eq_neg.mpr h).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_fderiv_zero (m : ℕ) (v w : E) {r : ℝ} (hr : 0 < r)
    {y : E} (hy : ‖y‖ < r) : fderiv ℝ (truncatedNewtonianEntry m v w r) y = 0 := by
  rw [(truncatedNewtonianEntry_eventually_zero m v w hr hy).fderiv_eq]
  simp

theorem truncatedNewtonianEntry_fderiv_integral_zero (m : ℕ) (v w u : E) {r : ℝ} (hr : 0 < r)
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    (∫ y, fderiv ℝ (truncatedNewtonianEntry m v w r) y u ∂μ) = 0 := by
  have h := integral_neg_eq_self (fun y : E => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) μ
  simp only [truncatedNewtonianEntry_fderiv_neg m v w _ hr, neg_apply, integral_neg] at h
  linarith

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_TruncationBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Scale-uniform first derivative estimates for the far-field kernel. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem radialCutoff_fderiv_weighted_bound :
    ∃ C > 0, ∀ (r : ℝ), 0 < r → ∀ y : E, y ≠ 0 → ‖fderiv ℝ (radialCutoff r) y‖ ≤ C / ‖y‖ := by
  obtain ⟨C, hC, hbound⟩ := radialCutoff_fderiv_bound (E := E)
  refine ⟨2 * C, by positivity, ?_⟩
  intro r hr y hy
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  by_cases hh : ‖y‖ ≤ 2 * r
  · exact (hbound r hr y).trans ((div_le_div_iff₀ hr hn).mpr (by nlinarith))
  · rw [radialCutoff_fderiv_zero_outside hr (lt_of_not_ge hh), norm_zero]
    positivity

omit [MeasurableSpace E] [BorelSpace E] in
theorem truncatedNewtonianEntry_fderiv_bound (m : ℕ) (v w : E) :
    ∃ C > 0, ∀ (r : ℝ), 0 < r → ∀ y : E, y ≠ 0 →
      ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ ≤ C * ‖y‖ ^ (-(m : ℝ) - 1) := by
  obtain ⟨C, hC, hK⟩ := newtonianEntry_fderiv_decay m v w
  obtain ⟨B, hB, hcut⟩ := radialCutoff_fderiv_weighted_bound (E := E)
  let A : ℝ := newtonianSizeConstant m * ‖v‖ * ‖w‖
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg (newtonianSizeConstant_nonneg m) (norm_nonneg _)) (norm_nonneg _)
  refine ⟨C + A * B, by positivity, ?_⟩
  intro r hr y hy
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hφ := (contDiff_radialCutoff (E := E) r).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) y
  have h1φ : DifferentiableAt ℝ (fun z : E => 1 - radialCutoff r z) y := by
    simpa using! (differentiableAt_const (1 : ℝ)).sub hφ
  have hk := (contDiffAt_newtonianEntry m v w hy).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hentry : ‖newtonianEntry m v w y‖ ≤ A * ‖y‖ ^ (-(m : ℝ)) := by
    have h := newtonianEntry_bound m hy v w
    simpa only [newtonianEntry, Real.norm_eq_abs, A, mul_assoc, mul_left_comm, mul_comm] using h
  have hφsize : ‖1 - radialCutoff r y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one r y))]
    linarith [radialCutoff_nonneg r y]
  change ‖fderiv ℝ (fun z => (1 - radialCutoff r z) * newtonianEntry m v w z) y‖ ≤ _
  rw [fderiv_fun_mul h1φ hk, fderiv_const_sub]
  calc
    _ ≤ ‖(1 - radialCutoff r y) • fderiv ℝ (newtonianEntry m v w) y‖ +
        ‖newtonianEntry m v w y • -fderiv ℝ (radialCutoff r) y‖ := norm_add_le _ _
    _ = ‖1 - radialCutoff r y‖ * ‖fderiv ℝ (newtonianEntry m v w) y‖ +
        ‖newtonianEntry m v w y‖ * ‖fderiv ℝ (radialCutoff r) y‖ := by rw [norm_smul, norm_smul, norm_neg]
    _ ≤ 1 * (C * ‖y‖ ^ (-(m : ℝ) - 1)) + (A * ‖y‖ ^ (-(m : ℝ))) * (B / ‖y‖) :=
      add_le_add (mul_le_mul hφsize (hK y hy) (norm_nonneg _) zero_le_one)
        (mul_le_mul hentry (hcut r hr y hy) (norm_nonneg _) (by positivity))
    _ = _ := by rw [Real.rpow_sub hn, Real.rpow_one]; ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_TruncationIntegral
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The weighted L¹ derivative bound for smooth far-field kernels. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem truncatedNewtonianEntry_weighted_fderiv (v w : E) :
    ∃ C > 0, ∀ (r α : ℝ) (μ : Measure E), μ.IsAddHaarMeasure →
      1 ≤ Module.finrank ℝ E → 0 < r → α < 1 →
      Integrable (fun y => ‖fderiv ℝ (truncatedNewtonianEntry (Module.finrank ℝ E) v w r) y‖ * ‖y‖ ^ α) μ ∧
      (∫ y, ‖fderiv ℝ (truncatedNewtonianEntry (Module.finrank ℝ E) v w r) y‖ * ‖y‖ ^ α ∂μ) ≤
        C * (r / 2) ^ (α - 1) * rieszTailMass μ α := by
  obtain ⟨C, hC, hbound⟩ := truncatedNewtonianEntry_fderiv_bound (Module.finrank ℝ E) v w
  refine ⟨C, hC, ?_⟩
  intro r α μ hμ hd hr hα
  let := hμ
  let S : Set E := {y | r / 2 < ‖y‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  let M : E → ℝ := S.indicator (fun y => C * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1))
  have hM : Integrable M μ := by
    exact (integrable_indicator_iff hS).mpr
      ((integrableOn_riesz_tail μ hd hα (by positivity : 0 < r / 2)).const_mul C)
  let F : E → ℝ := fun y => ‖fderiv ℝ (truncatedNewtonianEntry (Module.finrank ℝ E) v w r) y‖ * ‖y‖ ^ α
  have hFmeas : Measurable F := by
    dsimp [F]
    fun_prop
  have hFpos (y : E) : 0 ≤ F y := by dsimp [F] <;> positivity
  have hFM (y : E) : F y ≤ M y := by
    by_cases hy : y ∈ S
    · have hn : 0 < ‖y‖ := lt_trans (by positivity : 0 < r / 2) hy
      have hy0 := norm_pos_iff.mp hn
      simp only [M, Set.indicator_of_mem hy]
      calc
        F y ≤ (C * ‖y‖ ^ (-(Module.finrank ℝ E : ℝ) - 1)) * ‖y‖ ^ α :=
          mul_le_mul_of_nonneg_right (hbound r hr y hy0) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = _ := by
          rw [show α - (Module.finrank ℝ E : ℝ) - 1 = (-(Module.finrank ℝ E : ℝ) - 1) + α by ring,
            Real.rpow_add hn]
          ring
    · have hn : ‖y‖ < r := by
        have : ‖y‖ ≤ r / 2 := le_of_not_gt hy
        linarith
      simp [F, M, hy, truncatedNewtonianEntry_fderiv_zero _ v w hr hn]
  have hi : Integrable F μ := hM.mono' hFmeas.aestronglyMeasurable (by
    filter_upwards [] with y
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hFpos y)] using hFM y)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y, M y ∂μ := integral_mono_ae hi hM (Filter.Eventually.of_forall hFM)
    _ = _ := by
      rw [show M = S.indicator (fun y => C * ‖y‖ ^ (α - (Module.finrank ℝ E : ℝ) - 1)) from rfl,
        integral_indicator hS, integral_const_mul, integral_riesz_tail μ α (by positivity : 0 < r / 2)]
      ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Convolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differentiating a scalar convolution on either its compact data or its smooth kernel. -/

noncomputable section
open _root_.MeasureTheory
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

theorem contDiff_scalarConvolution {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : LocallyIntegrable K) {k : ℕ∞} (hf : ContDiff ℝ k f) (hfc : HasCompactSupport f) :
    ContDiff ℝ k (scalarConvolution K f) :=
  hfc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK hf

theorem fderiv_scalarConvolution_data {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : LocallyIntegrable K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (scalarConvolution K f) x u = ∫ y, K y * fderiv ℝ f (x - y) u := by
  have hi := (hfc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m)))
    hK (hf.continuous_fderiv one_ne_zero) x
  change fderiv ℝ (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) x u = _
  rw [(hfc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hK hf x).fderiv]
  change (∫ y, (ContinuousLinearMap.mul ℝ ℝ).precompR (EuclideanSpace ℝ (Fin m))
    (K y) (fderiv ℝ f (x - y))) u = _
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

theorem integral_convolution_fderiv_transfer {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    (∫ y, K y * fderiv ℝ f (x - y) u) = ∫ y, fderiv ℝ K y u * f (x - y) := by
  have hg : ContDiff ℝ 1 (fun y => f (x - y)) := hf.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have h := integral_mul_fderiv_compact K (fun y => f (x - y)) hK hg hgc u
  simp only [fderiv_reflect_translate f (hf.differentiable one_ne_zero),
    neg_apply, mul_neg, integral_neg] at h
  linarith

theorem fderiv_scalarConvolution_kernel {m : ℕ} (K f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hK : ContDiff ℝ 1 K) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (scalarConvolution K f) x u = ∫ y, fderiv ℝ K y u * f (x - y) := by
  rw [fderiv_scalarConvolution_data K f hK.continuous.locallyIntegrable hf hfc x u,
    integral_convolution_fderiv_transfer K f hK hf hfc x u]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_NearCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The near contribution with a smooth cutoff has the expected r^α bound. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem integrable_nearSingularPart {m : ℕ} (hm : 1 ≤ m) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hf : Measurable f) (x v w : EuclideanSpace ℝ (Fin m)) {r H α : ℝ}
    (hr : 0 < r) (hH : 0 ≤ H) (hα : 0 < α) (hh : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) :
    Integrable (fun y => radialCutoff r y * compensatedNewtonianEntry f x v w y) := by
  have hloc := locallyIntegrable_compensatedNewtonianEntry f x v w (by simpa using hm) hf hH hα hh volume
  simpa only [smul_eq_mul] using hloc.integrable_smul_left_of_hasCompactSupport
    (contDiff_radialCutoff r).continuous (hasCompactSupport_radialCutoff hr)

theorem nearSingularPart_bound {m : ℕ} (hm : 1 ≤ m) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin m)) {r H α : ℝ}
    (hr : 0 < r) (hH : 0 ≤ H) (hα : 0 < α) (hh : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) :
    |nearSingularPart f v w r x| ≤ H * newtonianSizeConstant m *
      rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * (3 * r) ^ α * ‖v‖ * ‖w‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have he : nearSingularPart f v w r x =
      ∫ y in ball 0 (3 * r), radialCutoff r y * compensatedNewtonianEntry f x v w y := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hn : 2 * r ≤ ‖y‖ := by
      have : 3 * r ≤ ‖y‖ := le_of_not_gt (by simpa using hy)
      linarith
    rw [radialCutoff_zero hr hn, zero_mul]
  rw [he, ← Real.norm_eq_abs]
  have hi := (integrableOn_riesz_majorant (volume : Measure (EuclideanSpace ℝ (Fin m)))
    (by simpa using hm) hα (3 * r)).const_mul
    (H * newtonianSizeConstant m * ‖v‖ * ‖w‖)
  have hz : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 (3 * r)), y ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]; simp
  have hb : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 (3 * r)),
      ‖radialCutoff r y * compensatedNewtonianEntry f x v w y‖ ≤
      (H * newtonianSizeConstant m * ‖v‖ * ‖w‖) * ‖y‖ ^ (α - (m : ℝ)) := by
    filter_upwards [hz] with y hy
    calc
      _ = radialCutoff r y * ‖compensatedNewtonianEntry f x v w y‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (radialCutoff_nonneg r y)]
      _ ≤ 1 * ‖compensatedNewtonianEntry f x v w y‖ :=
        mul_le_mul_of_nonneg_right (radialCutoff_le_one r y) (norm_nonneg _)
      _ ≤ _ := by simpa using compensatedNewtonianEntry_bound f x v w hH hh hy
  have h := norm_integral_le_of_norm_le hi (by simpa only [finrank_euclideanSpace_fin] using hb)
  rw [integral_const_mul, integral_riesz_majorant_ball volume α (by positivity : 0 < 3 * r)] at h
  simpa only [finrank_euclideanSpace_fin, mul_assoc, mul_comm, mul_left_comm] using h

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_RegularizedLimit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Dominated convergence for smooth Newtonian regularizations. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem tendsto_shiftedNewtonian_integral {m : ℕ} (hm : 2 ≤ m)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun s : ℝ => ∫ y, shiftedRadialPower (1 - (m : ℝ) / 2) s y * g y)
      (𝓝[>] 0) (𝓝 (∫ y, newtonianKernel m y * g y)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hzero : ∀ᵐ y : EuclideanSpace ℝ (Fin m), y ≠ 0 := by rw [ae_iff]; simp
  have hi : Integrable (fun y => newtonianKernel m y * ‖g y‖) := by
    simpa only [smul_eq_mul] using
      (locallyIntegrable_newtonianKernel (show 1 ≤ m by omega)).integrable_smul_right_of_hasCompactSupport
        hg.norm hgc.norm
  apply tendsto_integral_filter_of_dominated_convergence (fun y => newtonianKernel m y * ‖g y‖)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (((contDiff_shiftedRadialPower _ hs).continuous).mul hg).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hzero] with y hy
    have hs' : 0 < s := hs
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hp : 1 - (m : ℝ) / 2 ≤ 0 := by linarith
    have hn : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [shiftedRadialPower, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos hn (by linarith) hp
  · exact hi
  · filter_upwards [hzero] with y hy
    have hn : ‖y‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hy))
    have ht : ContinuousAt (fun s : ℝ => (s + ‖y‖ ^ 2) ^ (1 - (m : ℝ) / 2)) 0 :=
      (continuousAt_id.add continuousAt_const).rpow_const (Or.inl (by simpa using hn))
    simpa only [shiftedRadialPower, newtonianKernel, radialPower, zero_add] using
      (ht.tendsto.mono_left nhdsWithin_le_nhds).mul_const (g y)

theorem shiftedNewtonian_compensated_bound {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin m)) {H α s : ℝ} (hH : 0 ≤ H) (hs : 0 ≤ s)
    (hf : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    ‖(f (x - y) - f x) * shiftedRadialHessian (1 - (m : ℝ) / 2) s y v w‖ ≤
      H * newtonianSizeConstant m * ‖v‖ * ‖w‖ * ‖y‖ ^ (α - (m : ℝ)) := by
  rw [norm_mul, Real.norm_eq_abs (f (x - y) - f x)]
  calc
    _ ≤ (H * ‖y‖ ^ α) * (newtonianSizeConstant m * ‖y‖ ^ (-(m : ℝ)) * ‖v‖ * ‖w‖) :=
      mul_le_mul (hf y) (shiftedNewtonianHessian_bound m hs hy v w) (norm_nonneg _)
        (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _))
    _ = _ := by
      rw [show α - (m : ℝ) = α + -(m : ℝ) by ring, Real.rpow_add (norm_pos_iff.mpr hy)]
      ring

theorem tendsto_shiftedNewtonian_compensated {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Measurable f)
    (x v w : EuclideanSpace ℝ (Fin m)) {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) (R : ℝ) :
    Tendsto (fun s : ℝ => ∫ y in ball 0 R,
      (f (x - y) - f x) * shiftedRadialHessian (1 - (m : ℝ) / 2) s y v w)
      (𝓝[>] 0) (𝓝 (∫ y in ball 0 R, compensatedNewtonianEntry f x v w y)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by simpa using hm
  have hzero : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 R), y ≠ 0 := by
    apply ae_restrict_of_ae
    rw [ae_iff]; simp
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y => H * newtonianSizeConstant m * ‖v‖ * ‖w‖ * ‖y‖ ^ (α - (m : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (((hf.comp (measurable_const.sub measurable_id)).sub measurable_const).mul
      (continuous_shiftedRadialHessian_apply _ hs v w).measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [hzero] with y hy
    exact shiftedNewtonian_compensated_bound f x v w hH (le_of_lt hs) hholder hy
  · simpa only [finrank_euclideanSpace_fin] using
      (integrableOn_riesz_majorant volume hd hα R).const_mul
        (H * newtonianSizeConstant m * ‖v‖ * ‖w‖)
  · filter_upwards [hzero] with y hy
    have ht := (tendsto_shiftedRadialHessian (1 - (m : ℝ) / 2) hy v w).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have he : newtonianSecond m y = radialPowerHessian (1 - (m : ℝ) / 2) y := by
      exact second_fderiv_radialPower _ hy
    simpa only [compensatedNewtonianEntry, finrank_euclideanSpace_fin, he] using
      ht.const_mul (f (x - y) - f x)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_DeltaMass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The point-mass coefficient in the distributional Newtonian Hessian. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem newtonian_radial_flux_at_zero (m : ℕ) {R : ℝ} (hR : 0 < R) :
    2 * (1 - (m : ℝ) / 2) * R ^ m * (R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1) = 2 - m := by
  have he : (R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1) = R ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
    congr 1
    push_cast
    ring
  rw [he, ← Real.rpow_natCast R m]
  calc
    _ = 2 * (1 - (m : ℝ) / 2) * (R ^ (m : ℝ) * R ^ (-(m : ℝ))) := by ring
    _ = 2 * (1 - (m : ℝ) / 2) * 1 := by
      rw [← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero]
    _ = _ := by ring

theorem tendsto_shiftedNewtonian_mass {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (i j : Fin m) :
    Tendsto (fun s : ℝ => ∫ y in ball 0 R,
      shiftedRadialHessian (1 - (m : ℝ) / 2) s y
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) (𝓝[>] 0)
      (𝓝 (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0)) := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true, if_true]
    have hp : ContinuousAt (fun s : ℝ => (s + R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1)) 0 :=
      (continuousAt_id.add continuousAt_const).rpow_const
        (Or.inl (by simpa using (sq_pos_of_pos hR).ne'))
    have hc : ContinuousAt (fun s : ℝ => volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        (2 * (1 - (m : ℝ) / 2) * R ^ m * (s + R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1))) 0 :=
      continuousAt_const.mul (continuousAt_const.mul hp)
    have ht := hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have ht' : Tendsto (fun s : ℝ => volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) *
        (2 * (1 - (m : ℝ) / 2) * R ^ m * (s + R ^ 2) ^ ((1 - (m : ℝ) / 2) - 1)))
        (𝓝[>] 0) (𝓝 (volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m))) := by
      simpa only [zero_add, newtonian_radial_flux_at_zero m hR] using ht
    apply ht'.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (shiftedRadialHessian_ball_mass hm _ hs hR.le i).symm
  · simp only [ite_eq_right hij]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun s => (shiftedRadialHessian_ball_offDiagonal _ s R i j hij).symm

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Distribution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual distributional Hessian of the Newtonian kernel, with its delta term. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem shiftedRadialHessian_test_split {m : ℕ} (p : ℝ) {s : ℝ} (hs : 0 < s)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) (R : ℝ)
    (hsp : Function.support f ⊆ ball 0 R) (v w : EuclideanSpace ℝ (Fin m)) :
    (∫ y, shiftedRadialHessian p s y v w * f y) =
      (∫ y in ball 0 R, (f y - f 0) * shiftedRadialHessian p s y v w) +
        f 0 * ∫ y in ball 0 R, shiftedRadialHessian p s y v w := by
  have hK := continuous_shiftedRadialHessian_apply p hs v w
  have hi1 : IntegrableOn (fun y => (f y - f 0) * shiftedRadialHessian p s y v w) (ball 0 R) :=
    integrableOn_continuous_ball _ ((hf.sub continuous_const).mul hK) R
  have hi2 : IntegrableOn (fun y => f 0 * shiftedRadialHessian p s y v w) (ball 0 R) :=
    integrableOn_continuous_ball _ (continuous_const.mul hK) R
  calc
    _ = ∫ y in ball 0 R, shiftedRadialHessian p s y v w * f y := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hz : f y = 0 := by contrapose! hy; exact hsp hy
      simp [hz]
    _ = ∫ y in ball 0 R, (f y - f 0) * shiftedRadialHessian p s y v w +
        f 0 * shiftedRadialHessian p s y v w := by
      congr 1
      funext y
      ring
    _ = _ := by rw [integral_add hi1 hi2, integral_const_mul]

theorem tendsto_shiftedNewtonian_test {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Measurable f)
    (v w : EuclideanSpace ℝ (Fin m)) {H α : ℝ} (hH : 0 ≤ H) (hα : 0 < α)
    (hholder : ∀ y, |f y - f 0| ≤ H * ‖y‖ ^ α) (R : ℝ) :
    Tendsto (fun s : ℝ => ∫ y in ball 0 R,
      (f y - f 0) * shiftedRadialHessian (1 - (m : ℝ) / 2) s y v w)
      (𝓝[>] 0) (𝓝 (∫ y in ball 0 R, (f y - f 0) * newtonianEntry m v w y)) := by
  have hh : ∀ y, |(fun z => f (-z)) (0 - y) - (fun z => f (-z)) 0| ≤ H * ‖y‖ ^ α := by
    simpa using hholder
  simpa only [zero_sub, neg_neg, neg_zero, compensatedNewtonianEntry,
    finrank_euclideanSpace_fin, newtonianEntry] using
      tendsto_shiftedNewtonian_compensated hm (fun z => f (-z))
        (hf.comp measurable_neg) 0 v w hH hα hh R

theorem tendsto_shiftedNewtonian_hessian_test {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f)
    {H α R : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hR : 0 < R)
    (hholder : ∀ y, |f y - f 0| ≤ H * ‖y‖ ^ α) (hsp : Function.support f ⊆ ball 0 R)
    (i j : Fin m) :
    Tendsto (fun s : ℝ => ∫ y, shiftedRadialHessian (1 - (m : ℝ) / 2) s y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) * f y) (𝓝[>] 0)
      (𝓝 ((∫ y in ball 0 R, (f y - f 0) * newtonianEntry m
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f 0 * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0))) := by
  have hT := tendsto_shiftedNewtonian_test hm f hf.measurable
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) hH hα hholder R
  have hM := (tendsto_shiftedNewtonian_mass hm hR i j).const_mul (f 0)
  apply (hT.add hM).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (shiftedRadialHessian_test_split _ hs f hf R hsp _ _).symm

theorem newtonian_distribution_hessian_of_holder {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {H α R : ℝ} (hH : 0 ≤ H) (hα : 0 < α) (hR : 0 < R)
    (hholder : ∀ y, |f y - f 0| ≤ H * ‖y‖ ^ α) (hsp : Function.support f ⊆ ball 0 R)
    (i j : Fin m) :
    (∫ y, newtonianKernel m y * fderiv ℝ (fderiv ℝ f) y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
      (∫ y in ball 0 R, (f y - f 0) * newtonianEntry m
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f 0 * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hc : Continuous (fun y => fderiv ℝ (fderiv ℝ f) y v w) :=
    ((hDf.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  have hcompact : HasCompactSupport (fun y => fderiv ℝ (fderiv ℝ f) y v w) :=
    ((hfc.fderiv ℝ).fderiv_apply ℝ v).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L w) (by simp)
  have hL := tendsto_shiftedNewtonian_integral hm (fun y => fderiv ℝ (fderiv ℝ f) y v w) hc hcompact
  have hR' := tendsto_shiftedNewtonian_hessian_test (show 1 ≤ m by omega) f hf.continuous
    hH hα hR hholder hsp i j
  apply tendsto_nhds_unique hL
  apply hR'.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (shiftedRadialHessian_green _ hs f hf hfc v w).symm

theorem newtonian_distribution_hessian {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    {R : ℝ} (hR : 0 < R) (hsp : Function.support f ⊆ ball 0 R) (i j : Fin m) :
    (∫ y, newtonianKernel m y * fderiv ℝ (fderiv ℝ f) y
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) =
      (∫ y in ball 0 R, (f y - f 0) * newtonianEntry m
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f 0 * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by norm_num)
  apply newtonian_distribution_hessian_of_holder hm f hf hfc C.coe_nonneg zero_lt_one hR ?_ hsp i j
  intro y
  simpa [Real.rpow_one, dist_eq_norm] using hC.dist_le_mul y 0

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_PotentialHessian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Identification of the actual Newtonian potential Hessian, including its point-mass term. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem newtonianPotential_hessian {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) {R : ℝ} (hR : 0 < R)
    (hsp : Function.support (fun y => f (x - y)) ⊆ ball 0 R) (i j : Fin m) :
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      (∫ y in ball 0 R, compensatedNewtonianEntry f x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) +
      f x * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  have hg : ContDiff ℝ 2 (fun y => f (x - y)) := hf.comp (contDiff_const.sub contDiff_id)
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have h := newtonian_distribution_hessian hm (fun y => f (x - y)) hg hgc hR hsp i j
  rw [second_fderiv_newtonianPotential_apply (show 1 ≤ m by omega) f hf hfc]
  simpa only [newtonianPotential, second_fderiv_reflect_translate f hf,
    compensatedNewtonianEntry, finrank_euclideanSpace_fin, newtonianEntry, sub_zero] using h

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Poisson
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The Newtonian potential genuinely solves the Poisson equation. -/

noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder

theorem laplacian_coordinate {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    (laplacian f : EuclideanSpace ℝ (Fin m) → ℝ) x =
      ∑ i : Fin m, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ)) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin m) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  simp only [EuclideanSpace.basisFun_apply]
  rfl

theorem newtonianEntry_trace {m : ℕ} {y : EuclideanSpace ℝ (Fin m)} (hy : y ≠ 0) :
    (∑ i : Fin m, newtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) y) = 0 := by
  have h := laplacian_newtonianKernel hy
  simpa only [finrank_euclideanSpace_fin, laplacian_coordinate, newtonianEntry, newtonianSecond] using h

theorem laplacian_newtonianPotential {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) :
    (laplacian (newtonianPotential f) : EuclideanSpace ℝ (Fin m) → ℝ) x =
      (m : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) * f x := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨R, hR, hsp⟩ := hgc.isCompact.isBounded.subset_ball_lt 0 0
  have hsp' : Function.support (fun y => f (x - y)) ⊆ ball 0 R := subset_closure.trans hsp
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by norm_num)
  have hh : ∀ y, |f (x - y) - f x| ≤ (C : ℝ) * ‖y‖ ^ (1 : ℝ) := by
    intro y
    have he : x - y - x = -y := by abel
    simpa [dist_eq_norm, he] using hC.dist_le_mul (x - y) x
  have hi (i : Fin m) : IntegrableOn (compensatedNewtonianEntry f x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) (ball 0 R) :=
    integrableOn_compensatedNewtonianEntry f x _ _ (by simpa using (show 1 ≤ m by omega))
      hf.continuous.measurable C.coe_nonneg zero_lt_one hh volume R
  have hz : (∫ y in ball 0 R, ∑ i : Fin m, compensatedNewtonianEntry f x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) y) = 0 := by
    apply integral_eq_zero_of_ae
    have hzero : ∀ᵐ y : EuclideanSpace ℝ (Fin m) ∂volume.restrict (ball 0 R), y ≠ 0 := by
      apply ae_restrict_of_ae
      rw [ae_iff]; simp
    filter_upwards [hzero] with y hy
    simp only [compensatedNewtonianEntry, finrank_euclideanSpace_fin, ← Finset.mul_sum]
    change (f (x - y) - f x) * (∑ i : Fin m, newtonianEntry m
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) y) = 0
    rw [newtonianEntry_trace hy, mul_zero]
  rw [laplacian_coordinate]
  simp_rw [newtonianPotential_hessian hm f hf hfc x hR hsp', ite_true]
  rw [Finset.sum_add_distrib, ← MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hi i), hz]
  simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_TruncationCancellation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The radially truncated Newtonian Hessian still has zero mean on every centered ball. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped BigOperators
namespace OAI.Analysis.PDE.Schauder

theorem radialCutoff_eq_of_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) : radialCutoff r x = radialCutoff r y := by
  simp only [radialCutoff, norm_smul, h]

theorem truncatedNewtonianEntry_coordinate {m : ℕ} (i j : Fin m) {r : ℝ} (hr : 0 < r)
    (y : EuclideanSpace ℝ (Fin m)) :
    truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r y =
      (1 - radialCutoff r y) * ((2 - (m : ℝ)) * ‖y‖ ^ (-(m : ℝ)) * (if i = j then 1 else 0) +
        (m : ℝ) * (m - 2) * ‖y‖ ^ (-(m : ℝ) - 2) * y i * y j) := by
  by_cases hy : y = 0
  · subst y
    simp [truncatedNewtonianEntry,
      radialCutoff_one hr (by simpa using hr.le : ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ r)]
  · rw [truncatedNewtonianEntry, newtonianEntry_coordinate i j y hy]

theorem truncatedNewtonianEntry_ball_offDiagonal {m : ℕ} (i j : Fin m) (hij : i ≠ j)
    {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) r y) = 0 := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun k =>
      if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let K := truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = -y i := by simp [e]
  have hej (y : EuclideanSpace ℝ (Fin m)) : e y j = y j := by simp [e, Ne.symm hij]
  have hK (y : EuclideanSpace ℝ (Fin m)) : K (e y) = -K y := by
    dsimp [K]
    rw [truncatedNewtonianEntry_coordinate i j hr, truncatedNewtonianEntry_coordinate i j hr,
      radialCutoff_eq_of_norm_eq r (e.norm_map y), e.norm_map, hei, hej, ite_eq_right hij]
    ring
  have he := MeasureTheory.integral_comp e ((ball 0 R).indicator K)
  have heq : (fun y => (ball 0 R).indicator K (e y)) = fun y => -((ball 0 R).indicator K y) := by
    funext y
    by_cases hy : ‖y‖ < R <;> simp [Set.indicator, e.norm_map, hy, hK]
  rw [heq, integral_neg, integral_indicator measurableSet_ball] at he
  change (∫ y in ball 0 R, K y) = 0
  linarith

theorem truncatedNewtonianEntry_ball_diag_eq {m : ℕ} (i j : Fin m) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) r y) =
    ∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) r y := by
  let e : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  let K (i : Fin m) := truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) r
  have hei (y : EuclideanSpace ℝ (Fin m)) : e y i = y j := by
    simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have hK (y : EuclideanSpace ℝ (Fin m)) : K i (e y) = K j y := by
    dsimp [K]
    rw [truncatedNewtonianEntry_coordinate i i hr, truncatedNewtonianEntry_coordinate j j hr,
      radialCutoff_eq_of_norm_eq r (e.norm_map y), e.norm_map, hei]
    simp only [ite_true, if_true]
  have he := MeasureTheory.integral_comp e ((ball 0 R).indicator (K i))
  have heq : (fun y => (ball 0 R).indicator (K i) (e y)) = (ball 0 R).indicator (K j) := by
    funext y
    by_cases hy : ‖y‖ < R <;> simp [Set.indicator, e.norm_map, hy, hK]
  rw [heq, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball] at he
  exact he.symm

theorem truncatedNewtonianEntry_ball {m : ℕ} (i j : Fin m) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    (∫ y in ball 0 R, truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) r y) = 0 := by
  by_cases hij : i = j
  · subst j
    let K (j : Fin m) := truncatedNewtonianEntry m (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r
    have hi (j : Fin m) : IntegrableOn (K j) (ball 0 R) :=
      integrableOn_continuous_ball _ (contDiff_truncatedNewtonianEntry m _ _ hr).continuous R
    have htrace (y : EuclideanSpace ℝ (Fin m)) : ∑ j, K j y = 0 := by
      by_cases hy : y = 0
      · subst y
        simp [K, truncatedNewtonianEntry,
          radialCutoff_one hr (by simpa using hr.le : ‖(0 : EuclideanSpace ℝ (Fin m))‖ ≤ r)]
      · dsimp [K, truncatedNewtonianEntry]
        rw [← Finset.mul_sum, newtonianEntry_trace hy, mul_zero]
    have hsum : (m : ℝ) * (∫ y in ball 0 R, K i y) = 0 := by
      calc
        _ = ∑ j : Fin m, ∫ y in ball 0 R, K j y := by
          dsimp [K]
          simp_rw [truncatedNewtonianEntry_ball_diag_eq _ i hr R]
          simp
        _ = ∫ y in ball 0 R, ∑ j : Fin m, K j y :=
          (MeasureTheory.integral_finsetSum Finset.univ fun j _ => hi j).symm
        _ = 0 := by simp [htrace]
    exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast (show m ≠ 0 by have := i.isLt; omega))
  · exact truncatedNewtonianEntry_ball_offDiagonal i j hij hr R

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Decomposition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact near/far decomposition of the actual Newtonian Hessian. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem compensated_ball_split {m : ℕ} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) {r R : ℝ} (hr : 0 < r) (hR : 2 * r ≤ R)
    (hsp : Function.support (fun y => f (x - y)) ⊆ ball 0 R) :
    (∫ y in ball 0 R, compensatedNewtonianEntry f x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) y) =
      nearSingularPart f (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r x +
      scalarConvolution (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) r) f x := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  let N := fun y => radialCutoff r y * compensatedNewtonianEntry f x v w y
  let K := truncatedNewtonianEntry m v w r
  let F := fun y => K y * f (x - y)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf one_ne_zero
  have hh : ∀ y, |f (x - y) - f x| ≤ (C : ℝ) * ‖y‖ ^ (1 : ℝ) := by
    intro y
    have he : x - y - x = -y := by abel
    simpa [dist_eq_norm, he] using hC.dist_le_mul (x - y) x
  have hN : Integrable N := integrable_nearSingularPart hm f hf.continuous.measurable x v w hr C.coe_nonneg zero_lt_one hh
  have hK : Continuous K := (contDiff_truncatedNewtonianEntry m v w hr).continuous
  have hFc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have hF : Integrable F := (hK.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hFc.mul_left
  have hKi : IntegrableOn K (ball 0 R) := integrableOn_continuous_ball K hK R
  have he : compensatedNewtonianEntry f x v w = fun y => N y + F y - f x * K y := by
    funext y
    simp only [N, F, K, truncatedNewtonianEntry, compensatedNewtonianEntry,
      finrank_euclideanSpace_fin, newtonianEntry]
    ring
  have hNball : (∫ y in ball 0 R, N y) = nearSingularPart f v w r x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hn : 2 * r ≤ ‖y‖ := hR.trans (le_of_not_gt (by simpa using hy))
    simp only [N, radialCutoff_zero hr hn, zero_mul]
  have hFball : (∫ y in ball 0 R, F y) = scalarConvolution K f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : f (x - y) = 0 := by contrapose! hy; exact hsp hy
    simp [F, hz]
  change (∫ y in ball 0 R, compensatedNewtonianEntry f x v w y) = _
  have hNF : IntegrableOn (fun y => N y + F y) (ball 0 R) := hN.integrableOn.add hF.integrableOn
  have hconst : IntegrableOn (fun y => f x * K y) (ball 0 R) := hKi.const_mul _
  rw [he, integral_sub hNF hconst,
    integral_add hN.integrableOn hF.integrableOn, integral_const_mul, hNball, hFball]
  have hz : (∫ y in ball 0 R, K y) = 0 := truncatedNewtonianEntry_ball i j hr R
  rw [hz, mul_zero, sub_zero]

theorem newtonianPotential_hessian_near_far {m : ℕ} (hm : 2 ≤ m)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x : EuclideanSpace ℝ (Fin m)) (i j : Fin m) {r : ℝ} (hr : 0 < r) :
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      nearSingularPart f (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) r x +
      scalarConvolution (truncatedNewtonianEntry m (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) r) f x +
      f x * (if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0) := by
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  obtain ⟨R, hR, hsp⟩ := hgc.isCompact.isBounded.subset_ball_lt (2 * r) 0
  have hsp' : Function.support (fun y => f (x - y)) ⊆ ball 0 R := subset_closure.trans hsp
  rw [newtonianPotential_hessian hm f hf hfc x (by linarith) hsp',
    compensated_ball_split (show 1 ≤ m by omega) f (hf.of_le (by norm_num)) hfc x i j hr hR.le hsp']

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_FarConvolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Cancellation in the derivative of the smooth far-field convolution. -/

noncomputable section
open _root_.MeasureTheory
namespace OAI.Analysis.PDE.Schauder

theorem integrable_truncated_fderiv {m : ℕ} (hm : 1 ≤ m)
    (v w u : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) := by
  obtain ⟨C, hC, hbound⟩ := truncatedNewtonianEntry_weighted_fderiv v w
  have hi : Integrable (fun y => ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖) := by
    simpa using (hbound r 0 volume inferInstance (by simpa using hm) hr zero_lt_one).1
  have hc : Continuous (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) :=
    ((contDiff_truncatedNewtonianEntry m v w hr).continuous_fderiv (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).clm_apply continuous_const
  exact (hi.mul_const ‖u‖).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (fderiv ℝ (truncatedNewtonianEntry m v w r) y).le_opNorm u)

theorem fderiv_farConvolution_compensated {m : ℕ} (hm : 1 ≤ m)
    (v w : EuclideanSpace ℝ (Fin m)) {r : ℝ} (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x u : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (scalarConvolution (truncatedNewtonianEntry m v w r) f) x u =
      ∫ y, fderiv ℝ (truncatedNewtonianEntry m v w r) y u * (f (x - y) - f x) := by
  have hK : ContDiff ℝ 1 (truncatedNewtonianEntry m v w r) :=
    (contDiff_truncatedNewtonianEntry m v w hr).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hc : Continuous (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u) :=
    (hK.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgc : HasCompactSupport (fun y => f (x - y)) := hfc.comp_homeomorph (Homeomorph.subLeft x)
  have hi1 : Integrable (fun y => fderiv ℝ (truncatedNewtonianEntry m v w r) y u * f (x - y)) :=
    (hc.mul (hf.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hgc.mul_left
  have hi2 := (integrable_truncated_fderiv hm v w u hr).mul_const (f x)
  rw [fderiv_scalarConvolution_kernel _ f hK hf hfc x u]
  simp_rw [mul_sub]
  rw [integral_sub hi1 hi2, integral_mul_const, truncatedNewtonianEntry_fderiv_integral_zero m v w u hr volume,
    zero_mul, sub_zero]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_FarDerivative
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exponent-preserving derivative estimate for the far convolution. -/

noncomputable section
open _root_.MeasureTheory
namespace OAI.Analysis.PDE.Schauder

theorem farConvolution_fderiv_bound {m : ℕ} (hm : 1 ≤ m) (v w : EuclideanSpace ℝ (Fin m)) :
    ∃ C > 0, ∀ (r α H : ℝ), 0 < r → α < 1 → 0 ≤ H →
      ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      ∀ x, (∀ y, |f (x - y) - f x| ≤ H * ‖y‖ ^ α) →
      ‖fderiv ℝ (scalarConvolution (truncatedNewtonianEntry m v w r) f) x‖ ≤
        H * C * (r / 2) ^ (α - 1) * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α := by
  obtain ⟨C, hC, hbound⟩ := truncatedNewtonianEntry_weighted_fderiv v w
  refine ⟨C, hC, ?_⟩
  intro r α H hr hα hH f hf hfc x hh
  have hi0 := hbound r α volume inferInstance (by simpa using hm) hr hα
  simp only [finrank_euclideanSpace_fin] at hi0
  have hT := rieszTailMass_nonneg (volume : Measure (EuclideanSpace ℝ (Fin m))) α
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [fderiv_farConvolution_compensated hm v w hr f hf hfc x u]
  have hb : ∀ y, ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y u * (f (x - y) - f x)‖ ≤
      (H * ‖u‖) * (‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖y‖ ^ α) := by
    intro y
    rw [norm_mul, Real.norm_eq_abs (f (x - y) - f x)]
    calc
      _ ≤ (‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖u‖) * (H * ‖y‖ ^ α) :=
        mul_le_mul ((fderiv ℝ (truncatedNewtonianEntry m v w r) y).le_opNorm u)
          (hh y) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∫ y, (H * ‖u‖) * (‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖y‖ ^ α) :=
      norm_integral_le_of_norm_le (hi0.1.const_mul _) (Filter.Eventually.of_forall hb)
    _ = (H * ‖u‖) * ∫ y, ‖fderiv ℝ (truncatedNewtonianEntry m v w r) y‖ * ‖y‖ ^ α :=
      integral_const_mul _ _
    _ ≤ (H * ‖u‖) * (C * (r / 2) ^ (α - 1) * rieszTailMass volume α) :=
      mul_le_mul_of_nonneg_left hi0.2 (by positivity)
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_FarLipschitz
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The smooth far contribution is Lipschitz at the scale r^(α−1). -/

noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder

theorem farConvolution_difference_bound {m : ℕ} (hm : 1 ≤ m) (v w : EuclideanSpace ℝ (Fin m)) :
    ∃ C > 0, ∀ (r α H : ℝ), 0 < r → α < 1 → 0 ≤ H →
      ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 1 f → HasCompactSupport f →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      |scalarConvolution (truncatedNewtonianEntry m v w r) f z -
        scalarConvolution (truncatedNewtonianEntry m v w r) f x| ≤
        (H * C * (r / 2) ^ (α - 1) * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α) * ‖z - x‖ := by
  obtain ⟨C, hC, hbound⟩ := farConvolution_fderiv_bound hm v w
  refine ⟨C, hC, ?_⟩
  intro r α H hr hα hH f hf hfc hh x z
  have hF : ContDiff ℝ 1 (scalarConvolution (truncatedNewtonianEntry m v w r) f) :=
    contDiff_scalarConvolution _ f (contDiff_truncatedNewtonianEntry m v w hr).continuous.locallyIntegrable hf hfc
  have hb (a : EuclideanSpace ℝ (Fin m)) (_ha : a ∈ (univ : Set (EuclideanSpace ℝ (Fin m)))) :
      ‖fderiv ℝ (scalarConvolution (truncatedNewtonianEntry m v w r) f) a‖ ≤
        H * C * (r / 2) ^ (α - 1) * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α := by
    apply hbound r α H hr hα hH f hf hfc a
    intro y
    have he : a - y - a = -y := by abel
    simpa only [he, norm_neg] using hh (a - y) a
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun a _ => hF.differentiable one_ne_zero a) hb (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin m))))
    (mem_univ x) (mem_univ z)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Sharp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exponent-preserving Newtonian Schauder estimate for compact C² data.
The estimate is on the actual second Fréchet derivative, not a formal singular integral. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem schauder_scale_identity {r : ℝ} (hr : 0 < r) (α : ℝ) :
    (r / 2) ^ (α - 1) * r = (1 / 2 : ℝ) ^ (α - 1) * r ^ α := by
  rw [show r / 2 = (1 / 2 : ℝ) * r by ring,
    Real.mul_rpow (by positivity) hr.le, mul_assoc,
    ← Real.rpow_add_one hr.ne', sub_add_cancel]

theorem newtonianPotential_hessian_entry_holder {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (i j : Fin m) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      |fderiv ℝ (fderiv ℝ (newtonianPotential f)) z
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) x
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
        C * H * ‖z - x‖ ^ α := by
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
  let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
  obtain ⟨B, hB, hfar⟩ := farConvolution_difference_bound (show 1 ≤ m by omega) v w
  let N : ℝ := newtonianSizeConstant m *
    rieszBallMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α * (3 : ℝ) ^ α
  let F : ℝ := B * (1 / 2 : ℝ) ^ (α - 1) *
    rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α
  let D : ℝ := if i = j then volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) * (2 - m) else 0
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (newtonianSizeConstant_nonneg m)
    (rieszBallMass_nonneg _ _)) (Real.rpow_nonneg (by norm_num) _)
  have hF : 0 ≤ F := mul_nonneg (mul_nonneg hB.le (Real.rpow_nonneg (by norm_num) _))
    (rieszTailMass_nonneg _ _)
  refine ⟨2 * N + F + |D| + 1, by positivity, ?_⟩
  intro f hf hfc H hH hh x z
  by_cases hxz : z = x
  · simp [hxz, Real.zero_rpow hα.ne']
  have hr : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxz)
  let r := ‖z - x‖
  have hinc (a : EuclideanSpace ℝ (Fin m)) : ∀ y, |f (a - y) - f a| ≤ H * ‖y‖ ^ α := by
    intro y
    have he : a - y - a = -y := by abel
    simpa only [he, norm_neg] using hh (a - y) a
  have hnear (a : EuclideanSpace ℝ (Fin m)) : |nearSingularPart f v w r a| ≤ N * H * r ^ α := by
    have hn := nearSingularPart_bound (show 1 ≤ m by omega) f a v w hr hH hα (hinc a)
    have hv : ‖v‖ = 1 := by simp [v]
    have hw : ‖w‖ = 1 := by simp [w]
    rw [hv, hw, mul_one, mul_one, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le] at hn
    simpa only [N, mul_assoc, mul_comm, mul_left_comm] using hn
  have hfd : |scalarConvolution (truncatedNewtonianEntry m v w r) f z -
      scalarConvolution (truncatedNewtonianEntry m v w r) f x| ≤ F * H * r ^ α := by
    have ht := hfar r α H hr hα1 hH f (hf.of_le (by norm_num)) hfc hh x z
    have he : (H * B * (r / 2) ^ (α - 1) * rieszTailMass
        (volume : Measure (EuclideanSpace ℝ (Fin m))) α) * r = F * H * r ^ α := by
      calc
        _ = H * B * rieszTailMass (volume : Measure (EuclideanSpace ℝ (Fin m))) α *
            ((r / 2) ^ (α - 1) * r) := by ring
        _ = _ := by rw [schauder_scale_identity hr]; dsimp [F] <;> ring
    exact he ▸ ht
  have hd : |(f z - f x) * D| ≤ |D| * H * r ^ α := by
    rw [abs_mul]
    calc
      _ ≤ (H * r ^ α) * |D| := mul_le_mul_of_nonneg_right (hh z x) (abs_nonneg D)
      _ = _ := by ring
  change |fderiv ℝ (fderiv ℝ (newtonianPotential f)) z v w -
    fderiv ℝ (fderiv ℝ (newtonianPotential f)) x v w| ≤ _
  rw [newtonianPotential_hessian_near_far hm f hf hfc z i j hr,
    newtonianPotential_hessian_near_far hm f hf hfc x i j hr]
  change |nearSingularPart f v w r z + scalarConvolution (truncatedNewtonianEntry m v w r) f z + f z * D -
    (nearSingularPart f v w r x + scalarConvolution (truncatedNewtonianEntry m v w r) f x + f x * D)| ≤ _
  calc
    _ = |(nearSingularPart f v w r z - nearSingularPart f v w r x) +
        (scalarConvolution (truncatedNewtonianEntry m v w r) f z -
          scalarConvolution (truncatedNewtonianEntry m v w r) f x) + (f z - f x) * D| := by congr 1; ring
    _ ≤ (|nearSingularPart f v w r z| + |nearSingularPart f v w r x|) +
        |scalarConvolution (truncatedNewtonianEntry m v w r) f z -
          scalarConvolution (truncatedNewtonianEntry m v w r) f x| + |(f z - f x) * D| := by
      have h1 := abs_add_le
        (nearSingularPart f v w r z - nearSingularPart f v w r x +
          (scalarConvolution (truncatedNewtonianEntry m v w r) f z -
            scalarConvolution (truncatedNewtonianEntry m v w r) f x)) ((f z - f x) * D)
      have h2 := abs_add_le (nearSingularPart f v w r z - nearSingularPart f v w r x)
        (scalarConvolution (truncatedNewtonianEntry m v w r) f z -
          scalarConvolution (truncatedNewtonianEntry m v w r) f x)
      have h3 := abs_sub (nearSingularPart f v w r z) (nearSingularPart f v w r x)
      linarith only [h1, h2, h3]
    _ ≤ (2 * N + F + |D|) * H * r ^ α := by linarith [hnear z, hnear x]
    _ ≤ (2 * N + F + |D| + 1) * H * ‖z - x‖ ^ α := by
      dsimp [r]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hH)
        (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Bilinear
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coordinate estimates imply a genuine operator-norm Schauder estimate. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem euclidean_bilinear_expansion {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin m)) :
    A v w = ∑ i : Fin m, ∑ j : Fin m, (v i * w j) *
      A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  have hv : (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v
  have hw : (∑ j : Fin m, w j • EuclideanSpace.single j (1 : ℝ)) = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr w
  calc
    _ = A (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ))
        (∑ j : Fin m, w j • EuclideanSpace.single j (1 : ℝ)) := by rw [hv, hw]
    _ = _ := by
      simp only [map_sum, map_smul, sum_apply,
        smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem euclidean_bilinear_norm_le_sum {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
    ‖A‖ ≤ ∑ i : Fin m, ∑ j : Fin m,
      |A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [euclidean_bilinear_expansion, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |(v i * w j) * A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| * ‖v‖ * ‖w‖ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_mul]
      have hv : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      have hw : |w j| ≤ ‖w‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w j
      nlinarith [mul_le_mul hv hw (abs_nonneg (w j)) (norm_nonneg v),
        abs_nonneg (A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))]
    _ = _ := by simp only [Finset.sum_mul]

theorem newtonianPotential_hessian_holder {m : ℕ} (hm : 2 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ (newtonianPotential f)) z -
        fderiv ℝ (fderiv ℝ (newtonianPotential f)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  choose C hC hbound using newtonianPotential_hessian_entry_holder hm hα hα1
  have hsum : 0 ≤ ∑ i, ∑ j, C i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hC i j).le
  refine ⟨(∑ i, ∑ j, C i j) + 1, by linarith, ?_⟩
  intro f hf hfc H hH hh x z
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m,
        |(fderiv ℝ (fderiv ℝ (newtonianPotential f)) z -
          fderiv ℝ (fderiv ℝ (newtonianPotential f)) x)
          (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| :=
      euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, C i j * H * ‖z - x‖ ^ α := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      simpa using hbound i j f hf hfc H hH hh x z
    _ = (∑ i, ∑ j, C i j) * H * ‖z - x‖ ^ α := by simp only [Finset.sum_mul]
    _ ≤ ((∑ i, ∑ j, C i j) + 1) * H * ‖z - x‖ ^ α := by
      gcongr
      linarith

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Mollification
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Positive mollification preserves the Hölder constant, with a quantitative approximation error. -/

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped Convolution
namespace OAI.Analysis.PDE.Schauder

theorem contDiff_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothData φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    φ.contDiff_normed hf.locallyIntegrable

theorem hasCompactSupport_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hfc : HasCompactSupport f) :
    HasCompactSupport (smoothData φ f) :=
  φ.hasCompactSupport_normed.convolution (ContinuousLinearMap.mul ℝ ℝ) hfc

theorem smoothData_holder {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hh : ∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) (x z : EuclideanSpace ℝ (Fin m)) :
    |smoothData φ f x - smoothData φ f z| ≤ H * ‖x - z‖ ^ α := by
  have hi (a : EuclideanSpace ℝ (Fin m)) : Integrable (fun y => φ.normed volume y * f (a - y)) :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      φ.continuous_normed hf.locallyIntegrable a
  change |(∫ y, φ.normed volume y * f (x - y)) - (∫ y, φ.normed volume y * f (z - y))| ≤ _
  rw [← integral_sub (hi x) (hi z), ← Real.norm_eq_abs]
  have hbound : ∀ᵐ y, ‖φ.normed volume y * f (x - y) - φ.normed volume y * f (z - y)‖ ≤
      φ.normed volume y * (H * ‖x - z‖ ^ α) := by
    filter_upwards with y
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed y), Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed y)
    have he : x - y - (z - y) = x - z := by abel
    simpa only [he] using hh (x - y) (z - y)
  have hb := norm_integral_le_of_norm_le (φ.integrable_normed.mul_const (H * ‖x - z‖ ^ α)) hbound
  simpa only [integral_mul_const, φ.integral_normed, one_mul] using hb

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_MollificationDerivatives
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual derivative commutation and convergence for the positive mollifiers. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology Convolution
namespace OAI.Analysis.PDE.Schauder

theorem standardMollifier_radius_tendsto (m : ℕ) :
    Tendsto (fun k => (standardMollifier m k).rOut) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem fderiv_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (x v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (smoothData φ f) x v = smoothData φ (fun y => fderiv ℝ f y v) x :=
  fderiv_scalarConvolution_data _ f φ.continuous_normed.locallyIntegrable hf hfc x v

theorem second_fderiv_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (smoothData φ f)) x v w =
      smoothData φ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 1 (fun y => fderiv ℝ f y w) := hDf.clm_apply contDiff_const
  have hDU : ContDiff ℝ 1 (fderiv ℝ (smoothData φ f)) :=
    (contDiff_smoothData φ f hf.continuous).fderiv_right (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have he : (fun y => fderiv ℝ (smoothData φ f) y w) = smoothData φ (fun y => fderiv ℝ f y w) :=
    funext (fun y => fderiv_smoothData φ f hf1 hfc y w)
  rw [← fderiv_apply_const _ x w v (hDU.differentiable one_ne_zero x), he,
    fderiv_smoothData φ _ hg (hfc.fderiv_apply ℝ w)]
  congr 1
  funext y
  exact fderiv_apply_const _ y w v (hDf.differentiable one_ne_zero y)

theorem smoothData_tendsto {m : ℕ} (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun k => smoothData (standardMollifier m k) f x) atTop (𝓝 (f x)) := by
  exact ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    (standardMollifier_radius_tendsto m) hf x

theorem second_fderiv_smoothData_tendsto {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun k => fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) f)) x v w)
      atTop (𝓝 (fderiv ℝ (fderiv ℝ f) x v w)) := by
  simp_rw [second_fderiv_smoothData _ f hf hfc]
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact smoothData_tendsto _ ((hDf.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const) x

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_PoissonInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A normalized, genuine inverse of the Euclidean Laplacian on compact smooth data. -/

noncomputable section
open _root_.MeasureTheory Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

theorem poissonNormalization_ne_zero {m : ℕ} (hm : 3 ≤ m) : poissonNormalization m ≠ 0 := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hV : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  exact mul_ne_zero (mul_ne_zero (by linarith) hV.ne') (by linarith)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_PoissonSharp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exponent-preserving Schauder estimate for the genuine inverse Laplacian. -/

noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

theorem second_fderiv_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 2 f) (c : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (c • f)) x = c • fderiv ℝ (fderiv ℝ f) x := by
  have hDf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have he : fderiv ℝ (c • f) = c • fderiv ℝ f := by
    funext y
    exact fderiv_const_smul (hf.differentiable (by norm_num) y) c
  rw [he]
  exact fderiv_const_smul (hDf.differentiable one_ne_zero x) c

theorem poissonPotential_hessian_holder {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (f : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 f → HasCompactSupport f → ∀ H, 0 ≤ H →
      (∀ x y, |f x - f y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ (poissonPotential f)) z -
        fderiv ℝ (fderiv ℝ (poissonPotential f)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := newtonianPotential_hessian_holder (show 2 ≤ m by omega) hα hα1
  have hn : 0 < |(poissonNormalization m)⁻¹| := abs_pos.mpr (inv_ne_zero (poissonNormalization_ne_zero hm))
  refine ⟨|(poissonNormalization m)⁻¹| * C, mul_pos hn hC, ?_⟩
  intro f hf hfc H hH hh x z
  have hu := contDiff_newtonianPotential (show 1 ≤ m by omega) f hf hfc
  simp only [poissonPotential, second_fderiv_const_smul _ hu]
  have h := mul_le_mul_of_nonneg_left (hb f hf hfc H hH hh x z) hn.le
  have hs (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      ‖(poissonNormalization m)⁻¹ • A‖ ≤ |(poissonNormalization m)⁻¹| * ‖A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    change ‖(poissonNormalization m)⁻¹ * A v w‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs]
    calc
      _ ≤ |(poissonNormalization m)⁻¹| * (‖A v‖ * ‖w‖) :=
        mul_le_mul_of_nonneg_left ((A v).le_opNorm w) (abs_nonneg _)
      _ ≤ |(poissonNormalization m)⁻¹| * ((‖A‖ * ‖v‖) * ‖w‖) := by
        gcongr
        exact A.le_opNorm v
      _ = _ := by ring
  have hsub (A B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) :
      (poissonNormalization m)⁻¹ • A - (poissonNormalization m)⁻¹ • B =
        (poissonNormalization m)⁻¹ • (A - B) := by
    ext v w
    change (poissonNormalization m)⁻¹ * A v w - (poissonNormalization m)⁻¹ * B v w =
      (poissonNormalization m)⁻¹ * (A v w - B v w)
    ring
  rw [hsub]
  exact (hs _).trans (by simpa only [mul_assoc] using h)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Representation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The Newtonian inverse is also a left inverse on compactly supported C² functions. -/

noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

theorem newtonianPotential_laplacian {m : ℕ} (hm : 2 ≤ m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (x : EuclideanSpace ℝ (Fin m)) :
    newtonianPotential (laplacian u) x = poissonNormalization m * u x := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD.continuous_fderiv one_ne_zero
  have hi (i : Fin m) : Integrable (fun y => newtonianKernel m y *
      fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) := by
    apply newtonianPotential_integrable (show 1 ≤ m by omega)
      (fun y => fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) _ _ x
    · exact (hDD.clm_apply continuous_const).clm_apply continuous_const
    · exact ((huc.fderiv ℝ).fderiv_apply ℝ (EuclideanSpace.single i (1 : ℝ))).comp_left
        (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) (by simp)
  calc
    _ = ∫ y, ∑ i : Fin m, newtonianKernel m y *
        fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) := by
      simp only [newtonianPotential, laplacian_coordinate, Finset.mul_sum]
    _ = ∑ i : Fin m, newtonianPotential (fun y => fderiv ℝ (fderiv ℝ u) y
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) x :=
      integral_finsetSum _ (fun i _ => hi i)
    _ = laplacian (newtonianPotential u) x := by
      rw [laplacian_coordinate]
      apply Finset.sum_congr rfl
      intro i hi
      exact (second_fderiv_newtonianPotential_apply (show 1 ≤ m by omega) u hu huc x _ _).symm
    _ = _ := laplacian_newtonianPotential hm u hu huc x

theorem poissonPotential_laplacian {m : ℕ} (hm : 3 ≤ m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    poissonPotential (laplacian u) = u := by
  funext x
  change (poissonNormalization m)⁻¹ * newtonianPotential (laplacian u) x = u x
  rw [newtonianPotential_laplacian (show 2 ≤ m by omega) u hu huc,
    ← mul_assoc, inv_mul_cancel₀ (poissonNormalization_ne_zero hm), one_mul]

theorem contDiff_laplacian_of_four {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ContDiff ℝ 4 u) : ContDiff ℝ 2 (laplacian u) := by
  have hD : ContDiff ℝ 3 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ u)) := hD.fderiv_right (by norm_num)
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact ContDiff.sum fun i _ => (hDD.clm_apply contDiff_const).clm_apply contDiff_const

theorem hasCompactSupport_laplacian {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (huc : HasCompactSupport u) : HasCompactSupport (laplacian u) := by
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact ((huc.fderiv ℝ).fderiv ℝ).comp_left
    (g := fun A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ =>
      ∑ i : Fin m, A (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) (by simp)

theorem compact_schauder_estimate {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 4 u → HasCompactSupport u → ∀ H, 0 ≤ H →
      (∀ x y, |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := poissonPotential_hessian_holder hm hα hα1
  refine ⟨C, hC, ?_⟩
  intro u hu huc H hH hh x z
  have h := hb (laplacian u) (contDiff_laplacian_of_four u hu) (hasCompactSupport_laplacian u huc) H hH hh x z
  rw [poissonPotential_laplacian hm u (hu.of_le (by norm_num)) huc] at h
  exact h

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Compact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The sharp compact-support Schauder estimate requires only C² of the solution. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem continuous_laplacian_of_two {m : ℕ} (u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hu : ContDiff ℝ 2 u) : Continuous (laplacian u) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have he : laplacian u = fun x => ∑ i : Fin m, fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) := funext (laplacian_coordinate u)
  rw [he]
  exact continuous_finsetSum _ fun i _ =>
    ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const

theorem laplacian_smoothData {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    laplacian (smoothData φ u) = smoothData φ (laplacian u) := by
  funext x
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD.continuous_fderiv one_ne_zero
  have hi (i : Fin m) : Integrable (fun y => φ.normed volume y *
      fderiv ℝ (fderiv ℝ u) (x - y) (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i (1 : ℝ))) :=
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ)
      φ.continuous_normed ((hDD.clm_apply continuous_const).clm_apply continuous_const).locallyIntegrable x
  rw [laplacian_coordinate]
  simp_rw [second_fderiv_smoothData φ u hu huc]
  simp only [smoothData, scalarConvolution]
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [laplacian_coordinate, Finset.mul_sum]

theorem compact_schauder_estimate_C2 {m : ℕ} (hm : 3 ≤ m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → HasCompactSupport u → ∀ H, 0 ≤ H →
      (∀ x y, |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) → ∀ x z,
      ‖fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x‖ ≤ C * H * ‖z - x‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := compact_schauder_estimate hm hα hα1
  refine ⟨(m : ℝ) * m * C + 1, by positivity, ?_⟩
  intro u hu huc H hH hh x z
  have hk (k : ℕ) : ‖fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) z -
      fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) x‖ ≤ C * H * ‖z - x‖ ^ α := by
    apply hb _ ((contDiff_smoothData _ u hu.continuous).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
      (hasCompactSupport_smoothData _ u huc) H hH
    intro a b
    rw [laplacian_smoothData _ u hu huc]
    exact smoothData_holder _ _ (continuous_laplacian_of_two u hu) hh a b
  have he (i j : Fin m) : |(fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ C * H * ‖z - x‖ ^ α := by
    have ht := ((second_fderiv_smoothData_tendsto u hu huc z
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).sub
      (second_fderiv_smoothData_tendsto u hu huc x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)))).abs
    have hb' (k : ℕ) := (euclidean_bilinear_entry_le_norm
      (fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) z -
       fderiv ℝ (fderiv ℝ (smoothData (standardMollifier m k) u)) x) i j).trans (hk k)
    simpa using le_of_tendsto ht (Eventually.of_forall fun k => by simpa using hb' k)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |(fderiv ℝ (fderiv ℝ u) z - fderiv ℝ (fderiv ℝ u) x)
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, C * H * ‖z - x‖ ^ α :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ = (m : ℝ) * m * C * H * ‖z - x‖ ^ α := by simp <;> ring
    _ ≤ ((m : ℝ) * m * C + 1) * H * ‖z - x‖ ^ α := by gcongr; linarith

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
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Interpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Lower-order interpolation obtained by differentiating a positive mollifier. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem smoothData_hessian_kernel {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    (x v w : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fderiv ℝ (smoothData φ u)) x v w =
      ∫ y, fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v * u (x - y) := by
  rw [second_fderiv_smoothData φ u hu huc]
  have hg : ContDiff ℝ 2 (fun y => u (x - y)) := hu.comp (contDiff_const.sub contDiff_id)
  have hgc := huc.comp_homeomorph (Homeomorph.subLeft x)
  have h := integral_mul_second_fderiv_compact (φ.normed volume) (fun y => u (x - y))
    φ.contDiff_normed hg hgc v w
  simpa only [smoothData, scalarConvolution, second_fderiv_reflect_translate u hu] using h

theorem mollifier_hessian_integrable {m : ℕ} (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (v w : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y => fderiv ℝ (fderiv ℝ (φ.normed volume)) y v w) := by
  have hK : ContDiff ℝ 2 (φ.normed volume) := φ.contDiff_normed
  have hD : ContDiff ℝ 1 (fderiv ℝ (φ.normed volume)) := hK.fderiv_right (by norm_num)
  exact ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const).integrable_of_hasCompactSupport
    (((φ.hasCompactSupport_normed.fderiv ℝ).fderiv_apply ℝ v).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => L w) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Perturbation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The quantitative frozen-coefficient perturbation estimate. -/

noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

theorem laplacian_sub_nondivergenceOperator {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    laplacian u x - nondivergenceOperator A u x =
      ∑ i : Fin m, ∑ j : Fin m, ((if i = j then 1 else 0) - A x i j) *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  simp [nondivergenceOperator, laplacian_coordinate]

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

theorem fullValue_eq_extension (u : FullSpaceC2 E α) :
    fullValue u = boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u) := by
  funext x
  exact (boundedZeroExtension_apply _ (mem_univ x)).symm

theorem contDiff_fullValue (u : FullSpaceC2 E α) : ContDiff ℝ 2 (fullValue u) := by
  rw [fullValue_eq_extension]
  exact contDiffOn_univ.mp (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value isOpen_univ u)

theorem fullValue_second (u : FullSpaceC2 E α) (x : E) :
    fderiv ℝ (fderiv ℝ (fullValue u)) x = OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u ⟨x, mem_univ x⟩ := by
  rw [fullValue_eq_extension]
  exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives isOpen_univ u (mem_univ x)).2

attribute [local instance] OAI.Analysis.Normed.Function.Holder.isometryFirstFNormedSpace
theorem fullValue_second_holder (u : FullSpaceC2 E α) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fullValue u)) x - fderiv ℝ (fderiv ℝ (fullValue u)) y‖ ≤
      ‖u‖ * (dist x y) ^ α := by
  rw [fullValue_second, fullValue_second]
  exact OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder u ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩

end OAI.Analysis.Normed.Function.Holder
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

/-- The derivative of a function vanishing on a regular level set kills every
tangent vector. The tangent parametrization is supplied by the implicit
function theorem, rather than assumed. -/
theorem level_set_derivative_zero [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} {r' : E →L[ℝ] ℝ} {f : E → F} {f' : E →L[ℝ] F} {x v : E}
    (hr : HasStrictFDerivAt r r' x) (hrne : r' ≠ 0)
    (hf : HasFDerivAt f f' x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → f y = 0) (hv : r' v = 0) : f' v = 0 := by
  let hsurj := real_linear_form_range_top r' hrne
  let I : r'.ker → E := hr.implicitFunction r r' hsurj (r x)
  have hIx : I 0 = x := hr.implicitFunction_apply_image hsurj
  have hI : HasFDerivAt I r'.ker.subtypeL 0 := (hr.to_implicitFunction hsurj).hasFDerivAt
  have hIt : Tendsto I (𝓝 0) (𝓝 x) := hIx ▸ hI.continuousAt.tendsto
  have hp : Tendsto (fun z : r'.ker ↦ (r x, z)) (𝓝 0) (𝓝 (r x, 0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hlevel : ∀ᶠ z : r'.ker in 𝓝 0, r (I z) = r x :=
    hp.eventually (hr.map_implicitFunction_eq hsurj)
  have heq : (fun z : r'.ker ↦ f (I z)) =ᶠ[𝓝 0] (fun _ ↦ (0 : F)) := by
    filter_upwards [hIt.eventually hzero, hlevel] with z hz hl
    exact hz hl
  have hfI : HasFDerivAt f f' (I 0) := by simpa only [hIx] using hf
  have hcomp : HasFDerivAt (fun z ↦ f (I z)) (f'.comp r'.ker.subtypeL) 0 := hfI.comp 0 hI
  have hder : f'.comp r'.ker.subtypeL = 0 := by
    rw [← hcomp.fderiv, heq.fderiv_eq]
    simp
  have heval := congrArg (fun L : r'.ker →L[ℝ] F ↦ L ⟨v, hv⟩) hder
  simpa using heval

theorem level_set_gradient_factor [CompleteSpace E]
    {r u : E → ℝ} {x : E}
    (hr : HasStrictFDerivAt r (fderiv ℝ r x) x) (hrne : fderiv ℝ r x ≠ 0)
    (hu : DifferentiableAt ℝ u x)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0) :
    ∃ a : ℝ, fderiv ℝ u x = a • fderiv ℝ r x := by
  apply linear_form_factor_of_kernel _ _ hrne
  intro v hv
  exact level_set_derivative_zero hr hrne hu.hasFDerivAt hzero hv

/-- On the tangent space of a regular zero boundary, the real Hessians obey
the same proportionality as the gradients. No boundary chart is an input. -/
theorem level_set_tangent_hessian [CompleteSpace E]
    {r u : E → ℝ} {x v z : E} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x)
    (hv : fderiv ℝ r x v = 0) (hz : fderiv ℝ r x z = 0) :
    fderiv ℝ (fderiv ℝ u) x v z = a * fderiv ℝ (fderiv ℝ r) x v z := by
  obtain ⟨w, hw⟩ := linear_form_exists_negative (fderiv ℝ r x) hrne
  have hDr (q : E) : ContDiff ℝ 1 (directionalDerivative r q) :=
    contDiff_directionalDerivative hr (by norm_num) q
  have hDu (q : E) : ContDiff ℝ 1 (directionalDerivative u q) :=
    contDiff_directionalDerivative hu (by norm_num) q
  have hlocal : ∀ᶠ y in 𝓝 x, ∀ᶠ p in 𝓝 y, r p = r x → u p = 0 := by
    obtain ⟨U, hU, hUopen, hxU⟩ := mem_nhds_iff.mp hzero
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact Filter.mem_of_superset (hUopen.mem_nhds hy) hU
  have hnonzero : ∀ᶠ y in 𝓝 x, directionalDerivative r w y ≠ 0 :=
    ((hDr w).continuous.tendsto x).eventually (eventually_ne_nhds hw.ne)
  have hcross : ∀ᶠ y in 𝓝 x, r y = r x →
      directionalDerivative r w y * directionalDerivative u z y -
        directionalDerivative u w y * directionalDerivative r z y = 0 := by
    filter_upwards [hlocal, hnonzero] with y hy hyn
    intro hry
    have hyrne : fderiv ℝ r y ≠ 0 := by
      intro heq
      exact hyn (by simp [directionalDerivative, heq])
    have hzy : ∀ᶠ p in 𝓝 y, r p = r y → u p = 0 := by
      simpa only [hry] using hy
    obtain ⟨c, hc⟩ := level_set_gradient_factor (hr.hasStrictFDerivAt (by norm_num))
      hyrne ((hu.differentiable (by norm_num)) y) hzy
    simp only [directionalDerivative, hc, smul_apply, smul_eq_mul]
    ring
  have hprod := (((hDr w).differentiable (by norm_num) x).hasFDerivAt.mul
    ((hDu z).differentiable (by norm_num) x).hasFDerivAt).sub
    (((hDu w).differentiable (by norm_num) x).hasFDerivAt.mul
      ((hDr z).differentiable (by norm_num) x).hasFDerivAt)
  have hd := level_set_derivative_zero (hr.hasStrictFDerivAt (by norm_num))
    hrne hprod hcross hv
  have hrr (p q : E) : fderiv ℝ (directionalDerivative r q) x p =
      fderiv ℝ (fderiv ℝ r) x p q := directionalDerivative_twice hr p q x
  have huu (p q : E) : fderiv ℝ (directionalDerivative u q) x p =
      fderiv ℝ (fderiv ℝ u) x p q := directionalDerivative_twice hu p q x
  have huz : directionalDerivative u z x = 0 := by
    simp only [directionalDerivative, hfactor, smul_apply, smul_eq_mul, hz, mul_zero]
  have huw : directionalDerivative u w x = a * fderiv ℝ r x w := by
    simp only [directionalDerivative, hfactor, smul_apply, smul_eq_mul]
  simp only [sub_apply, add_apply, smul_apply,
    smul_eq_mul, hrr, huu] at hd
  rw [huz, huw] at hd
  simp only [directionalDerivative, hz, zero_mul, add_zero] at hd
  have heq : fderiv ℝ r x w * (fderiv ℝ (fderiv ℝ u) x v z -
      a * fderiv ℝ (fderiv ℝ r) x v z) = 0 := by nlinarith [hd]
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hw.ne)

end OAI.Analysis.PDE.Dirichlet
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

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_FlatJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Vanishing boundary values annihilate the tangential first and second jets
in actual flat coordinates, not merely in a supplied boundary chart model. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem flat_boundary_first_jet_of_local_zero {u : E → ℝ} {z : E} (hu : DifferentiableAt ℝ u z)
    {v e : E} (hv : ‖v‖ = 1) (hvz : inner ℝ v z = 0) (he : inner ℝ v e = 0)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z e = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ v
  have hell : ell ≠ 0 := by
    intro hh
    have hvv := congrArg (fun L : E →L[ℝ] ℝ => L v) hh
    have hn : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hvv))
  apply OAI.Analysis.PDE.Dirichlet.level_set_derivative_zero ell.hasStrictFDerivAt hell hu.hasFDerivAt _ he
  filter_upwards [hzero] with y hy hlevel
  exact hy (hlevel.trans hvz)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_HalfPatch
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

theorem mem_closure_positive_coordinate_patch (k : Fin m)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ U) (hxk : 0 ≤ x k) :
    x ∈ closure (U ∩ {y | 0 < y k}) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x hx
  let t := min ε δ / 2
  have ht : 0 < t := half_pos (lt_min hε hδ)
  have htε : t < ε := by dsimp only [t] <;> linarith [min_le_left ε δ]
  have htδ : t < δ := by dsimp only [t] <;> linarith [min_le_right ε δ]
  let y := x + t • EuclideanSpace.single k (1 : ℝ)
  have hdist : dist y x = t := by
    simp [y, dist_eq_norm, norm_smul, abs_of_pos ht]
  refine ⟨y, ⟨hδU (by simpa only [mem_ball, hdist] using htδ), ?_⟩, ?_⟩
  · change 0 < x k + t * (EuclideanSpace.single k (1 : ℝ)) k
    simpa using add_pos_of_nonneg_of_pos hxk ht
  · simpa only [dist_comm x y, hdist] using htε

theorem equation_on_nonnegative_coordinate_patch
    {F : Type*} [TopologicalSpace F] [T2Space F]
    (k : Fin m) {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin m) → F} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x ∈ U, 0 < x k → f x = g x) :
    ∀ x ∈ U, 0 ≤ x k → f x = g x := by
  intro x hx hxk
  exact (show EqOn f g (U ∩ {y | 0 < y k}) from fun y hy => he y hy.1 hy.2).closure
    hf hg (mem_closure_positive_coordinate_patch k hU hx hxk)

theorem continuous_nondivergenceOperator
    {A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ}
    (hA : Continuous A) {u : EuclideanSpace ℝ (Fin m) → ℝ}
    (hu : ContDiff ℝ 2 u) : Continuous (OAI.Analysis.PDE.Schauder.nondivergenceOperator A u) := by
  have hD₁ : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hD : Continuous (fderiv ℝ (fderiv ℝ u)) := hD₁.continuous_fderiv (by norm_num)
  unfold OAI.Analysis.PDE.Schauder.nondivergenceOperator
  fun_prop

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_NormalJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The boundary slope is the actual full differential of a function with
zero trace. Thus the interpolation estimate controls the difference of
actual differentials, not merely an independently supplied normal slope. -/

noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem flat_boundary_fderiv_eq_normal {u : E → ℝ} {z v : E}
    (hu : DifferentiableAt ℝ u z) (hv : ‖v‖ = 1) (hz : inner ℝ v z = 0)
    (hzero : ∀ᶠ y in 𝓝 z, inner ℝ v y = 0 → u y = 0) :
    fderiv ℝ u z = (fderiv ℝ u z v) • innerSL ℝ v := by
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  ext w
  let e := w - (inner ℝ v w) • v
  have he : inner ℝ v e = 0 := by
    simp only [e, inner_sub_right, real_inner_smul_right, hvv, mul_one, sub_self]
  have hde := flat_boundary_first_jet_of_local_zero hu hv hz he hzero
  change fderiv ℝ u z (w - (inner ℝ v w) • v) = 0 at hde
  rw [map_sub, map_smul] at hde
  change fderiv ℝ u z w = fderiv ℝ u z v * inner ℝ v w
  change fderiv ℝ u z w - inner ℝ v w * fderiv ℝ u z v = 0 at hde
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_NormalRecovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Recovery of the missing pure-normal third derivative from the actual
elliptic equation. Every other third derivative is a derivative of a
tangential first derivative, by the proved Schwarz identities. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet

theorem hessian_directional_cycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ 3 u) (v w e x : E) :
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u e)) x v w =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x w e := by
  have h := OAI.Analysis.PDE.Dirichlet.directionalDerivative_triple_comm hu v w e x
  rw [OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) e),
    OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) v)] at h
  exact h

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem normal_directional_hessian_entry {u : EuclideanSpace ℝ I → ℝ}
    (hu : ContDiff ℝ 3 u) (k i j : I) (x : EuclideanSpace ℝ I) :
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = tangentThirdEntry u k i j x := by
  by_cases hi : i = k
  · subst i
    simp only [tangentThirdEntry]
    exact (hessian_directional_cycle hu (EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) x).symm
  · simp only [tangentThirdEntry, ite_eq_right hi]
    exact hessian_directional_cycle hu _ _ _ _

omit [Fintype I] in
theorem tangentThirdEntry_uses_tangent (k i j : I) (h : (i, j) ≠ (k, k)) :
    (if i = k then j else i) ≠ k := by
  split_ifs with hi
  · intro hj
    exact h (Prod.ext hi hj)
  · exact hi

/-- Solving the normal differentiated equation uses only a nonzero normal
coefficient. In the elliptic application that coefficient is positive. -/
theorem pure_normal_third_eq {u : EuclideanSpace ℝ I → ℝ}
    (hu : ContDiff ℝ 3 u) (A : EuclideanSpace ℝ I → Matrix I I ℝ)
    (k : I) (x : EuclideanSpace ℝ I) (R : ℝ) (hA : A x k k ≠ 0)
    (heq : OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator A
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = R) :
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
      (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) =
      (R - ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k, k),
        A x p.1 p.2 * tangentThirdEntry u k p.1 p.2 x) / A x k k := by
  let H := fun p : I × I => A x p.1 p.2 *
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
      (EuclideanSpace.single p.1 1) (EuclideanSpace.single p.2 1)
  have hs : (∑ p : I × I, H p) = R := by
    simpa only [H, Fintype.sum_prod_type, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator] using heq
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (I × I)) H
    (Finset.mem_univ (k, k))
  have hknown : (∑ p ∈ (Finset.univ : Finset (I × I)).erase (k, k), H p) =
      ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k, k),
        A x p.1 p.2 * tangentThirdEntry u k p.1 p.2 x := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [H, normal_directional_hessian_entry hu]
  rw [hs, hknown] at hsplit
  apply (eq_div_iff hA).mpr
  dsimp only [H] at hsplit
  nlinarith

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Holder
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative recovery of the missing pure-normal third derivative.
The recovered field is a genuine Hölder extension of the derivative of
the smooth solution, not an independently postulated normal jet. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {X : Type*} [MetricSpace X] {α : ℝ}

theorem scalarHolderMul_norm_le (hα : 0 ≤ α) (f g : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α) :
    ‖scalarHolderMul hα f g‖ ≤ 2 * ‖f‖ * ‖g‖ := by
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_bilinear_le hα (ContinuousLinearMap.lsmul ℝ ℝ) f g).trans
  gcongr
  simp

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem exists_pure_normal_third_holder
    {S : Set (EuclideanSpace ℝ I)} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A T : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (hA : ∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2)
    (hT : ∀ p, p ≠ (k,k) → ∀ x : S,
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (T p) x = tangentThirdEntry u k p.1 p.2 x)
    {μ : ℝ} (hμ : 0 < μ) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value H x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)) ∧
      ‖H‖ ≤ 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
        (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * ‖T p‖) := by
  obtain ⟨aI, haI, hnI⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_positive_reciprocal hα (A (k,k)) hμ
    (fun x => by rw [hA]; exact hpos x)
  let U := R - ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), scalarHolderMul hα (A p) (T p)
  have hU : ‖U‖ ≤ ‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * ‖T p‖ := by
    apply (norm_sub_le _ _).trans
    apply add_le_add le_rfl
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => scalarHolderMul_norm_le hα (A p) (T p)))
  refine ⟨scalarHolderMul hα aI U, ?_, ?_⟩
  · intro x
    have hneq : a x k k ≠ 0 := (hμ.trans_le (hpos x)).ne'
    rw [value_scalarHolderMul, haI, hA, pure_normal_third_eq hu a k x _ hneq (heq x)]
    have hUv : OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x -
        ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k),
          a x p.1 p.2 * tangentThirdEntry u k p.1 p.2 x := by
      change OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM U x = _
      simp only [U, map_sub, map_sum, BoundedContinuousFunction.sub_apply,
        BoundedContinuousFunction.sum_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro p hp
      exact congrArg₂ (fun a b : ℝ => a*b) (hA p x) (hT p (Finset.mem_erase.mp hp).1 x)
    rw [hUv]
    ring
  · exact (scalarHolderMul_norm_le hα aI U).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hnI (by norm_num)) hU (norm_nonneg _)
        (by positivity))

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_HolderPullback
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Isometric pullback of the actual Hölder Banach spaces. -/

noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X Y F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

theorem norm_holderIsometricPullback_le (hα : 0 ≤ α) (g : X → Y) (hg : Isometry g)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap Y F α) : ‖holderIsometricPullback hα g hg f‖ ≤ ‖f‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg f)
  · intro x
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x)
  · intro x y
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g y)‖ ≤ _
    simpa only [hg.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Stability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative stability of the actual Newtonian solution and its first two derivatives. -/

noncomputable section
open _root_.MeasureTheory Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem second_fderiv_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y => f y - g y)) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y - g y) = fun y => fderiv ℝ f y - fderiv ℝ g y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.sub
      (hg.differentiable (by norm_num) y).hasFDerivAt).fderiv
  rw [he]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt.sub
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt).fderiv

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Normalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Positive definite real matrices admit the actual Euclidean linear normalization
used to freeze a uniformly elliptic operator. -/

noncomputable section
open _root_.MeasureTheory Set Metric InnerProductSpace Laplacian Matrix
open scoped MatrixOrder RealInnerProductSpace
namespace OAI.Analysis.PDE.Schauder

theorem toEuclideanCLM_single {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin m) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single j (1 : ℝ)) i = A i j := by
  change (A *ᵥ Pi.single j 1) i = A i j
  simp

theorem linearEllipticMatrix_toEuclideanCLM {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) :
    linearEllipticMatrix (Matrix.toEuclideanCLM (𝕜 := ℝ) A) = A * A.transpose := by
  ext i j
  simp only [linearEllipticMatrix, toEuclideanCLM_single, Matrix.mul_apply, Matrix.transpose_apply]

theorem exists_elliptic_normalization {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      linearEllipticMatrix L.toContinuousLinearMap = A ∧
      ∀ x, ‖L x‖ ^ 2 = ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ := by
  let S := CFC.sqrt A
  have hS : S.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hSunit : IsUnit S := (CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit
  have hunit : IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) S) :=
    hSunit.map (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ))
  obtain ⟨U, hU⟩ := hunit
  let L := ContinuousLinearEquiv.unitsEquiv ℝ (EuclideanSpace ℝ (Fin m)) U
  have hL : L.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
    exact hU
  have hsym : S.transpose = S := by
    have he : S.conjTranspose = S := hS.isHermitian
    simpa using he
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  refine ⟨L, ?_, ?_⟩
  · rw [hL, linearEllipticMatrix_toEuclideanCLM, hsym, hsq]
  · intro x
    change ‖L.toContinuousLinearMap x‖ ^ 2 = _
    rw [hL]
    have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).adjoint = Matrix.toEuclideanCLM (𝕜 := ℝ) S := by
      change star (Matrix.toEuclideanCLM (𝕜 := ℝ) S) = Matrix.toEuclideanCLM (𝕜 := ℝ) S
      rw [← map_star]
      congr 1
    have hcomp : (Matrix.toEuclideanCLM (𝕜 := ℝ) S).adjoint.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) S) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
      rw [hadj]
      change Matrix.toEuclideanCLM (𝕜 := ℝ) S * Matrix.toEuclideanCLM (𝕜 := ℝ) S = _
      rw [← map_mul, hsq]
    simpa only [hcomp, RCLike.re_to_real] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) S).apply_norm_sq_eq_inner_adjoint_right x

theorem exists_elliptic_normalization_bounded {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤ ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫)
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m), ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ ≤ Λ * ‖x‖ ^ 2) :
    ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      linearEllipticMatrix L.toContinuousLinearMap = A ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L, hL, henergy⟩ := exists_elliptic_normalization A hA
  refine ⟨L, hL, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Λ)
    intro x
    have he := (henergy x).trans_le (hupper x)
    have hs := Real.sq_sqrt hΛ
    have hx : ‖L x‖ ≤ Real.sqrt Λ * ‖x‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg Λ) (norm_nonneg _))).mp
      nlinarith
    exact hx
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg ell))
    intro x
    have he := hlower (L.symm x)
    rw [← henergy, L.apply_symm_apply] at he
    have hs := Real.sq_sqrt hell.le
    have hsp : 0 < Real.sqrt ell := Real.sqrt_pos.mpr hell
    have hx : Real.sqrt ell * ‖L.symm x‖ ≤ ‖x‖ := by
      apply (sq_le_sq₀ (mul_nonneg hsp.le (norm_nonneg _)) (norm_nonneg _)).mp
      nlinarith
    change ‖L.symm x‖ ≤ _
    calc
      ‖L.symm x‖ ≤ ‖x‖ / Real.sqrt ell := (le_div_iff₀ hsp).mpr (by nlinarith)
      _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_CutoffEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual cutoff equation has Hölder forcing using only C² regularity of the solution. -/

noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem cutoff_hessian_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ u : E → ℝ) (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (v w x : E) :
    fderiv ℝ (fderiv ℝ (fun y => χ y * u y)) x v w =
      χ x * fderiv ℝ (fderiv ℝ u) x v w + cutoffCommutatorEntry χ u v w x := by
  rw [OAI.Analysis.PDE.Dirichlet.hessian_mul hχ hu]
  simp only [cutoffCommutatorEntry]
  ring

theorem nondivergence_cutoff {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ)
    (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator A (fun y => χ y * u y) x =
      χ x * nondivergenceOperator A u x +
        ∑ i, ∑ j, A x i j * cutoffCommutatorEntry χ u
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) x := by
  unfold nondivergenceOperator
  simp_rw [cutoff_hessian_entry χ u hχ hu, mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_CutoffHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative Hölder bounds for localization; the coefficient seminorm shrinks under dilation. -/

noncomputable section
open Set Metric
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem cutoff_holder_product {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : E → ℝ) (g : E → F) {α H K M : ℝ}
    (hH : 0 ≤ H) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχh : ∀ x y, |χ x - χ y| ≤ K * ‖x - y‖ ^ α)
    (hgh : ∀ x y, ‖g x - g y‖ ≤ H * ‖x - y‖ ^ α)
    (hgm : ∀ x, χ x ≠ 0 → ‖g x‖ ≤ M) :
    (∀ x, ‖χ x • g x‖ ≤ M) ∧
    (∀ x y, ‖χ x • g x - χ y • g y‖ ≤ (H + K * M) * ‖x - y‖ ^ α) := by
  have hone (x) : |χ x| ≤ 1 := by rw [abs_of_nonneg (hχ x).1]; exact (hχ x).2
  have hb (x y) (hx : χ x ≠ 0) :
      ‖χ x • g x - χ y • g y‖ ≤ (H + K * M) * ‖x - y‖ ^ α := by
    have he : χ x • g x - χ y • g y =
        χ y • (g x - g y) + (χ x - χ y) • g x := by
      simp only [smul_sub, sub_smul]
      abel
    rw [he]
    calc
      _ ≤ ‖χ y • (g x - g y)‖ + ‖(χ x - χ y) • g x‖ := norm_add_le _ _
      _ = |χ y| * ‖g x - g y‖ + |χ x - χ y| * ‖g x‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (H * ‖x - y‖ ^ α) + (K * ‖x - y‖ ^ α) * M := by
        apply add_le_add
        · exact mul_le_mul (hone y) (hgh x y) (norm_nonneg _) (by norm_num)
        · exact mul_le_mul (hχh x y) (hgm x hx) (norm_nonneg _)
            (mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _))
      _ = _ := by ring
  constructor
  · intro x
    by_cases hx : χ x = 0
    · simpa only [hx, zero_smul, norm_zero] using hM
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hone x) (hgm x hx) (norm_nonneg _) (by norm_num)).trans_eq (one_mul M)
  · intro x y
    by_cases hx : χ x = 0
    · by_cases hy : χ y = 0
      · simp only [hx, hy, zero_smul, sub_self, norm_zero]
        positivity
      · simpa only [norm_sub_rev] using hb y x hy
    · exact hb x y hx

theorem dilatedDifference_holder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α r : ℝ}
    (hr : 0 ≤ r) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ x y : E) :
    ‖dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x - dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r y‖ ≤
      (‖f‖ * r ^ α) * ‖x - y‖ ^ α := by
  have he : x₀ + r • x - (x₀ + r • y) = r • (x - y) := by
    rw [smul_sub]
    abel
  have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + r • x) (x₀ + r • y)
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    Real.mul_rpow hr (norm_nonneg _)] at h
  have he' : dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x -
      dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r y =
      -(OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • y)) := by
    unfold dilatedDifference
    abel
  rw [he', norm_neg]
  exact h.trans_eq (by ring)

theorem dilatedDifference_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α r : ℝ}
    (hr : 0 ≤ r) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ x : E) :
    ‖dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x‖ ≤ (‖f‖ * r ^ α) * ‖x‖ ^ α := by
  simpa only [dilatedDifference, smul_zero, add_zero, sub_self, sub_zero] using
    dilatedDifference_holder hr f x₀ x 0

theorem exists_localized_difference_holder
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ C > 0, ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (r : ℝ), 0 ≤ r →
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = radialCutoff 1 x •
          dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x) ∧
        ‖B‖ ≤ C * ‖f‖ * r ^ α ∧
        (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨K, hK, hχsup, hχholder⟩ := compact_C1_holder (radialCutoff (E := E) 1)
    ((contDiff_radialCutoff 1).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (hasCompactSupport_radialCutoff zero_lt_one) hα hα1
  let C := (1 + K) * (1 + (2 : ℝ) ^ α)
  have hp : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 < C := by dsimp [C] <;> positivity
  have hC₁ : (2 : ℝ) ^ α ≤ C := by dsimp [C] <;> nlinarith
  have hC₂ : 1 + K * (2 : ℝ) ^ α ≤ C := by dsimp [C] <;> nlinarith
  refine ⟨C, hC, ?_⟩
  intro f x₀ r hr
  let H := ‖f‖ * r ^ α
  have hH : 0 ≤ H := mul_nonneg (norm_nonneg f) (Real.rpow_nonneg hr _)
  let g := dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r
  have hgm : ∀ x, radialCutoff 1 x ≠ 0 → ‖g x‖ ≤ H * (2 : ℝ) ^ α := by
    intro x hx
    have hx2 : ‖x‖ ≤ 2 := by
      by_contra hh
      exact hx (radialCutoff_zero zero_lt_one (by linarith [lt_of_not_ge hh]))
    exact (dilatedDifference_bound hr f x₀ x).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hx2 hα) hH)
  have hprod := cutoff_holder_product (radialCutoff (E := E) 1) g hH hK.le
    (mul_nonneg hH hp.le) (fun x => ⟨radialCutoff_nonneg 1 x, radialCutoff_le_one 1 x⟩)
    (by simpa only [Real.norm_eq_abs] using hχholder)
    (dilatedDifference_holder hr f x₀) hgm
  have hsup : ∀ x, ‖radialCutoff 1 x • g x‖ ≤ C * H := by
    intro x
    exact (hprod.1 x).trans (by nlinarith [mul_le_mul_of_nonneg_right hC₁ hH])
  have hholder : ∀ x y, ‖radialCutoff 1 x • g x - radialCutoff 1 y • g y‖ ≤
      (C * H) * (dist x y) ^ α := by
    intro x y
    rw [dist_eq_norm]
    apply (hprod.2 x y).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    nlinarith [mul_le_mul_of_nonneg_right hC₂ hH]
  have hg : Continuous g := by
    exact continuous_const.sub (f.val.1.continuous.comp
      (continuous_const.add (continuous_const.smul continuous_id)))
  let b : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => radialCutoff 1 x • g x) ((contDiff_radialCutoff 1).continuous.smul hg) (C * H) hsup
  let B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hholder
  refine ⟨B, (fun x => rfl), ?_, ?_⟩
  · have hb : ‖b‖ ≤ C * H :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (mul_nonneg hC.le hH) hsup
    calc
      ‖B‖ ≤ max ‖b‖ (C * H) := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b (mul_nonneg hC.le hH) hholder
      _ ≤ C * H := max_le hb le_rfl
      _ = _ := by dsimp [H] <;> ring
  · intro x hx
    change radialCutoff 1 x • g x = 0
    have hx2 : 2 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
    rw [radialCutoff_zero zero_lt_one (by linarith), zero_smul]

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

theorem nondivergence_dilate {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (x₀ x : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    nondivergenceOperator (fun y => A (x₀ + r • y)) (fun y => u (x₀ + r • y)) x =
      r ^ 2 * nondivergenceOperator A u (x₀ + r • x) := by
  have hD (v w : EuclideanSpace ℝ (Fin m)) :=
    second_fderiv_comp_affine u hu (r • ContinuousLinearMap.id ℝ _) x₀ x v w
  simp only [smul_apply, ContinuousLinearMap.id_apply] at hD
  unfold nondivergenceOperator
  simp_rw [hD]
  simp only [map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Freeze
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Small supported coefficient fields obtained by actual freezing and dilation. -/

noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem exists_small_positive_rpow_mul {α K ε ρ : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧ K * r ^ α < ε := by
  obtain ⟨t, ht, hKt⟩ := exists_pos_mul_lt hε K
  let r := min ρ (t ^ α⁻¹) / 2
  have hroot : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht _
  have hr : 0 < r := by dsimp [r] <;> positivity
  have hrρ : r < ρ := by dsimp [r] <;> linarith [min_le_left ρ (t ^ α⁻¹)]
  have hrt : r < t ^ α⁻¹ := by dsimp [r] <;> linarith [min_le_right ρ (t ^ α⁻¹)]
  have hrpow : r ^ α < t := by
    have hh := Real.rpow_lt_rpow hr.le hrt hα
    rw [Real.rpow_inv_rpow ht.le hα.ne'] at hh
    exact hh
  exact ⟨r, hr, hrρ, lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrpow.le hK) (by nlinarith)⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_Congruence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Constant real matrix congruences of the nondivergence operator. -/

noncomputable section
open Set Matrix
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

theorem sum_four_exchange {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ι → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem bilinear_matrix_congruence {m : ℕ}
    (H : EuclideanHessian m) (A P : Matrix (Fin m) (Fin m) ℝ) :
    (∑ i, ∑ j, A i j * H
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single i 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single j 1))) =
      ∑ k, ∑ l, (P * A * P.transpose) k l *
        H (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
  have he : (∑ i, ∑ j, A i j * H
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single i 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single j 1))) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * (P k i * P l j *
        H (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [euclidean_bilinear_expansion H]
    simp only [toEuclideanCLM_single, Finset.mul_sum]
  rw [he, sum_four_exchange]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem nondivergence_comp_affine_matrix {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (P : Matrix (Fin m) (Fin m) ℝ) (x₀ x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator A (fun y => u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y)) x =
      ∑ k, ∑ l, (P * A x * P.transpose) k l *
        fderiv ℝ (fderiv ℝ u) (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P x)
          (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
  unfold nondivergenceOperator
  simp_rw [second_fderiv_comp_affine u hu]
  exact bilinear_matrix_congruence _ _ _

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_AffineHolder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Hölder fields under arbitrary affine coordinate changes. -/

noncomputable section
open Set Metric Matrix
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem matrix_congruence_cancel {m : ℕ} (P Q A : Matrix (Fin m) (Fin m) ℝ)
    (hPQ : P * Q = 1) : P * (Q * A * Q.transpose) * P.transpose = A := by
  calc
    _ = (P * Q) * A * (P * Q).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A := by rw [hPQ, Matrix.transpose_one, one_mul, mul_one]

theorem nondivergence_conjugated_affine {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (P Q : Matrix (Fin m) (Fin m) ℝ) (hPQ : P * Q = 1)
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator
      (fun y => Q * A (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y) * Q.transpose)
      (fun y => u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y)) x =
      nondivergenceOperator A u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P x) := by
  rw [nondivergence_comp_affine_matrix _ u hu P]
  simp only [matrix_congruence_cancel P Q _ hPQ, nondivergenceOperator]

end OAI.Analysis.PDE.Schauder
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

theorem clm_norm_le_sum_basis {I E F : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis I ℝ E) (L : E →L[ℝ] F) :
    ‖L‖ ≤ ∑ i, ‖L (b i)‖ := by
  classical
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro x
  have he : L x = ∑ i, inner ℝ (b i) x • L (b i) := by
    conv_lhs => rw [← b.sum_repr' x]
    simp only [map_sum, map_smul]
  rw [he]
  calc
    _ ≤ ∑ i, ‖inner ℝ (b i) x • L (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖x‖ * ‖L (b i)‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [b.norm_eq_one, one_mul] using norm_inner_le_norm (b i) x
    _ = _ := by rw [← Finset.mul_sum]; ring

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
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Tensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Tangential third derivatives and the recovered pure-normal entry
control the complete third derivative tensor, including its oscillation. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear

variable {I : Type*} [Fintype I] [DecidableEq I]

attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryThirdTensorFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryThirdTensorFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryThirdTensorSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.boundaryThirdTensorSecondSpace
theorem trilinear_norm_le_of_coordinate_bound
    (T : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ)
    {M : ℝ}
    (h : ∀ i j k, |T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1)| ≤ M) :
    ‖T‖ ≤ (Fintype.card I : ℝ)^3 * M := by
  calc
    ‖T‖ ≤ ∑ i, ‖T (EuclideanSpace.single i 1)‖ := by
      simpa only [EuclideanSpace.basisFun_apply] using
        OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis (EuclideanSpace.basisFun I ℝ) T
    _ ≤ ∑ _i : I, ∑ _j : I, ∑ _k : I, M := by
      apply Finset.sum_le_sum
      intro i _
      have h₁ := OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis (EuclideanSpace.basisFun I ℝ) (T (EuclideanSpace.single i 1))
      simp only [EuclideanSpace.basisFun_apply] at h₁
      apply h₁.trans
      apply Finset.sum_le_sum
      intro j _
      have h₂ := OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis (EuclideanSpace.basisFun I ℝ)
        (T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      simp only [EuclideanSpace.basisFun_apply] at h₂
      apply h₂.trans
      apply Finset.sum_le_sum
      intro k _
      simpa only [EuclideanSpace.basisFun_apply, Real.norm_eq_abs] using h i j k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] <;> ring

theorem third_difference_le_of_tangential_and_normal
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u)
    (k : I) (x y : EuclideanSpace ℝ I) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (htan : ∀ i, i ≠ k →
      ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x -
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) y‖ ≤ M)
    (hnormal : |fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) -
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) y
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤ N) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
      (Fintype.card I : ℝ)^3 * (M+N) := by
  have hentry (i) (hi : i ≠ k) (a b : I) :
      |fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ M := by
    let D := fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x -
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) y
    have hD := (D (EuclideanSpace.single a 1)).le_opNorm (EuclideanSpace.single b 1)
    have hD' := D.le_opNorm (EuclideanSpace.single a 1)
    have he : ‖D (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖ ≤ ‖D‖ := by
      simpa using hD.trans (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))
    exact (show _ ≤ ‖D‖ from he).trans (htan i hi)
  apply trilinear_norm_le_of_coordinate_bound
  intro i a b
  simp only [sub_apply, OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu]
  by_cases hi : i = k
  · subst i
    by_cases ha : a = k
    · subst a
      by_cases hb : b = k
      · subst b
        exact hnormal.trans (le_add_of_nonneg_left hM)
      · rw [hessian_directional_cycle hu (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
            (EuclideanSpace.single b 1) x |>.symm,
          hessian_directional_cycle hu (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
            (EuclideanSpace.single b 1) y |>.symm]
        exact (hentry b hb k k).trans (le_add_of_nonneg_right hN)
    · rw [hessian_directional_cycle hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
          (EuclideanSpace.single k 1) x,
        hessian_directional_cycle hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
          (EuclideanSpace.single k 1) y]
      exact (hentry a ha b k).trans (le_add_of_nonneg_right hN)
  · exact (hentry i hi a b).trans (le_add_of_nonneg_right hN)

theorem third_norm_le_of_tangential_and_normal
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u)
    (k : I) (x : EuclideanSpace ℝ I) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (htan : ∀ i, i ≠ k →
      ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x‖ ≤ M)
    (hnormal : |fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤ N) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ (Fintype.card I : ℝ)^3 * (M+N) := by
  have hentry (i) (hi : i ≠ k) (a b : I) :
      |fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ M := by
    let D := fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x
    have hD := (D (EuclideanSpace.single a 1)).le_opNorm (EuclideanSpace.single b 1)
    have hD' := D.le_opNorm (EuclideanSpace.single a 1)
    have he : ‖D (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖ ≤ ‖D‖ := by
      simpa using hD.trans (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))
    exact (show _ ≤ ‖D‖ from he).trans (htan i hi)
  apply trilinear_norm_le_of_coordinate_bound
  intro i a b
  simp only [OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu]
  by_cases hi : i = k
  · subst i
    by_cases ha : a = k
    · subst a
      by_cases hb : b = k
      · subst b
        exact hnormal.trans (le_add_of_nonneg_left hM)
      · rw [hessian_directional_cycle hu (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
            (EuclideanSpace.single b 1) x |>.symm]
        exact (hentry b hb k k).trans (le_add_of_nonneg_right hN)
    · rw [hessian_directional_cycle hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
          (EuclideanSpace.single k 1) x]
      exact (hentry a ha b k).trans (le_add_of_nonneg_right hN)
  · exact (hentry i hi a b).trans (le_add_of_nonneg_right hN)

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Schauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Closing the normal component of the third-order Schauder estimate.
The full tensor bound is linear in the tangential Hessian bounds and the
known normal differentiated source. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSchauderFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSchauderFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSchauderSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdSchauderSecondSpace
theorem third_holder_of_tangent_and_equation
    {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (B : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α)
    (hA : ∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2)
    (hB : ∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hBn : ∀ i, i ≠ k → ‖B i‖ ≤ M) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
      (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
    ∀ x y : S,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        (Fintype.card I : ℝ)^3 * (M+N) * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
  classical
  dsimp only
  let T (p : I × I) : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α :=
    holderEvaluate (holderEvaluate (B (if p.1 = k then p.2 else p.1))
      (EuclideanSpace.single (if p.1 = k then k else p.2) 1)) (EuclideanSpace.single k 1)
  have hT (p) (hp : p ≠ (k,k)) (x : S) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (T p) x = tangentThirdEntry u k p.1 p.2 x := by
    have hi := tangentThirdEntry_uses_tangent k p.1 p.2 hp
    simp only [T, value_holderEvaluate, hB _ hi, tangentThirdEntry]
    split_ifs <;> rfl
  have hTn (p) (hp : p ≠ (k,k)) : ‖T p‖ ≤ M := by
    apply (holderEvaluate_norm_le _ (by simp)).trans
    apply (holderEvaluate_norm_le _ (by simp)).trans
    exact hBn _ (tangentThirdEntry_uses_tangent k p.1 p.2 hp)
  obtain ⟨H, hH, hHn⟩ := exists_pure_normal_third_holder hα hu k a A T R hA hT hμ hpos heq
  let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
    (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
  have hHn' : ‖H‖ ≤ N := by
    apply hHn.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (hTn p (Finset.mem_erase.mp hp).1) (by positivity)
  have hN : 0 ≤ N := (norm_nonneg H).trans hHn'
  intro x y
  have ht (i) (hi : i ≠ k) :
      ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x -
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) y‖ ≤
        M * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
    rw [← hB i hi x, ← hB i hi y]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le (B i) x y).trans (by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_right (hBn i hi) (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α))
  have hn : |fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) -
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) y
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤
      N * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
    rw [← hH x, ← hH y, ← Real.norm_eq_abs]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le H x y).trans (by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_right hHn' (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α))
  have hh := third_difference_le_of_tangential_and_normal hu k x y
    (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _))
    (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _)) ht hn
  convert hh using 1 <;> first | rfl | ring

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_Jet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The full third derivative as an actual Hölder field, reconstructed from
tangential Schauder jets and the normal differentiated equation. -/

noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdJetFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdJetFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdJetSecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdJetSecondSpace
theorem exists_third_holder_of_tangent_and_equation
    {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (B : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α)
    (hA : ∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2)
    (hB : ∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hBn : ∀ i, i ≠ k → ‖B i‖ ≤ M) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
      (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap S
        (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
      ‖T‖ ≤ (Fintype.card I : ℝ)^3 * (M+N) := by
  classical
  dsimp only
  let P (p : I × I) : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α :=
    holderEvaluate (holderEvaluate (B (if p.1 = k then p.2 else p.1))
      (EuclideanSpace.single (if p.1 = k then k else p.2) 1)) (EuclideanSpace.single k 1)
  have hP (p) (hp : p ≠ (k,k)) (x : S) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (P p) x = tangentThirdEntry u k p.1 p.2 x := by
    have hi := tangentThirdEntry_uses_tangent k p.1 p.2 hp
    simp only [P, value_holderEvaluate, hB _ hi, tangentThirdEntry]
    split_ifs <;> rfl
  have hPn (p) (hp : p ≠ (k,k)) : ‖P p‖ ≤ M := by
    apply (holderEvaluate_norm_le _ (by simp)).trans
    apply (holderEvaluate_norm_le _ (by simp)).trans
    exact hBn _ (tangentThirdEntry_uses_tangent k p.1 p.2 hp)
  obtain ⟨H, hH, hHn⟩ := exists_pure_normal_third_holder hα hu k a A P R hA hP hμ hpos heq
  let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
    (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
  have hHn' : ‖H‖ ≤ N := by
    apply hHn.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (hPn p (Finset.mem_erase.mp hp).1) (by positivity)
  have hN : 0 ≤ N := (norm_nonneg H).trans hHn'
  let C := (Fintype.card I : ℝ)^3 * (M+N)
  have hC : 0 ≤ C := by dsimp only [C] <;> positivity
  have hb (x : S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C := by
    apply third_norm_le_of_tangential_and_normal hu k x hM hN
    · intro i hi
      rw [← hB i hi x]
      exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans (hBn i hi)
    · rw [← hH x, ← Real.norm_eq_abs]
      exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans hHn'
  have hh (x y : S) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        C * dist x y ^ α := by
    simpa only [Subtype.dist_eq, dist_eq_norm, C, N] using
      third_holder_of_tangent_and_equation hα hu k a A R B hA hB hM hμ hBn hpos heq x y
  have hc : Continuous (fun x : S => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) := by
    have hd₁ : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    have hd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
      hd₁.fderiv_right (by norm_num)
    exact (hd.continuous_fderiv one_ne_zero).comp continuous_subtype_val
  let T : S →ᵇ (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ]
      EuclideanSpace ℝ I →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hc C hb
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα T hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα T hC hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC hb) le_rfl)

/-- A uniform linear bound, with its constant chosen from coefficient bounds
before the tangential derivative fields and the source. -/
theorem exists_uniform_third_holder
    {α : ℝ} (hα : 0 ≤ α)
    {μ N : ℝ} (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I))
      (u : EuclideanSpace ℝ I → ℝ), ContDiff ℝ 3 u → ∀ k : I,
      ∀ (a : EuclideanSpace ℝ I → Matrix I I ℝ)
        (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (B : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α),
      (∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q → (∀ i, i ≠ k → ‖B i‖ ≤ M) → ‖R‖ ≤ Q →
      (∀ x : S, μ ≤ a x k k) →
      (∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) →
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap S
          (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖T‖ ≤ C*(M+Q) := by
  classical
  let d : ℝ := Fintype.card I
  let P := 2*(μ⁻¹+(μ*μ)⁻¹*N)
  let C := 1+d^3*(1+P*(1+2*d^2*N))
  have hd : 0 ≤ d := by dsimp only [d] <;> positivity
  have hP : 0 ≤ P := by dsimp only [P] <;> positivity
  have hC : 0 < C := by dsimp only [C] <;> positivity
  refine ⟨C, hC, ?_⟩
  intro S u hu k a A R B hA hAn hB M Q hM hQ hBn hRn hpos heq
  obtain ⟨T, hT, hTn⟩ := exists_third_holder_of_tangent_and_equation
    hα hu k a A R B hA hB hM hμ hBn hpos heq
  refine ⟨T, hT, hTn.trans ?_⟩
  have hs : (∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2*‖A p‖*M) ≤
      d^2*(2*N*M) := by
    calc
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2*N*M := by
        apply Finset.sum_le_sum
        intro p hp
        gcongr
        exact hAn p
      _ ≤ ∑ _p : I × I, 2*N*M :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
      _ = d^2*(2*N*M) := by simp [d, pow_two]
  have hp : 2*(μ⁻¹+(μ*μ)⁻¹*‖A (k,k)‖) ≤ P := by
    dsimp only [P]
    gcongr
    exact hAn (k,k)
  calc
    _ ≤ d^3*(M+P*(Q+d^2*(2*N*M))) := by
      change d^3 * _ ≤ _
      gcongr
    _ ≤ C*(M+Q) := by
      dsimp only [C]
      nlinarith [mul_nonneg (pow_nonneg hd 3) hQ,
        mul_nonneg (pow_nonneg hd 3) (mul_nonneg hP hM),
        mul_nonneg (pow_nonneg hd 3)
          (mul_nonneg hP (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*d^2) hN) hQ))]

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_CutoffOperators
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Bounded cutoff operators on the lower-order Hölder jets, independent of the unknown Hessian. -/

noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem cutoffValueOperator_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffValueOperator hα hα1 A χ hχ hχc U) x =
      ∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j *
        (fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * OAI.Analysis.Normed.Function.Holder.HolderMap.value U x) := by
  simp [cutoffValueOperator]

theorem cutoffGradientOperator_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffGradientOperator hα hα1 A χ hχ hχc V) x =
      ∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j *
        (fderiv ℝ χ x (EuclideanSpace.single i 1) * OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (EuclideanSpace.single j 1) +
         fderiv ℝ χ x (EuclideanSpace.single j 1) * OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (EuclideanSpace.single i 1)) := by
  simp [cutoffGradientOperator, mul_add]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_LocalRecovery
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet

theorem matrix_entry_holder_norm_le {X : Type*} [MetricSpace X] {m : ℕ} {α : ℝ}
    (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin m) (Fin m) ℝ) α) (i j : Fin m) :
    ‖OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Schauder.matrixEntryCLM i j) A‖ ≤ ‖A‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg A)
  · intro x
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j‖ ≤ ‖A‖
    exact ((norm_le_pi_norm (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i) j).trans
      (norm_le_pi_norm (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) i)).trans (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le A x)
  · intro x y
    change ‖(OAI.Analysis.Normed.Function.Holder.HolderMap.value A x-OAI.Analysis.Normed.Function.Holder.HolderMap.value A y) i j‖ ≤ _
    exact ((norm_le_pi_norm ((OAI.Analysis.Normed.Function.Holder.HolderMap.value A x-OAI.Analysis.Normed.Function.Holder.HolderMap.value A y) i) j).trans
      (norm_le_pi_norm (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x-OAI.Analysis.Normed.Function.Holder.HolderMap.value A y) i)).trans
        (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le A x y)

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdRecoveryFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdRecoveryFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdRecoverySecondGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdRecoverySecondSpace
theorem exists_local_third_holder {m : ℕ} {α μ N : ℝ}
    (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ (Fin m)))
      (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u → ∀ k : Fin m,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ R : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∀ J Q, 0 ≤ J → 0 ≤ Q → ‖R‖ ≤ Q →
      (∀ i, i ≠ k → ∀ x : S,
        ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x‖ ≤ J) →
      (∀ i, i ≠ k → ∀ x y : S,
        ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x-
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) y‖ ≤
            J*dist x y^α) →
      (∀ x : S, μ ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value A x k k) →
      (∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A)
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) →
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap S
          (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ]
            EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖T‖ ≤ C*(J+Q) := by
  classical
  obtain ⟨C, hC, hthird⟩ := exists_uniform_third_holder (I := Fin m) hα hμ hN
  refine ⟨C, hC, ?_⟩
  intro S u hu k A hAn R J Q hJ hQ hRn hbn hbh hdiag he
  let E := EuclideanSpace ℝ (Fin m)
  let w (i : Fin m) := OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)
  let B (i : Fin m) : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α := by
    by_cases hi : i = k
    · exact 0
    · have hw : ContDiff ℝ 2 (w i) :=
        OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) _
      have hd : ContDiff ℝ 1 (fderiv ℝ (w i)) := hw.fderiv_right (by norm_num)
      have hc : Continuous (fun x : S => fderiv ℝ (fderiv ℝ (w i)) x) :=
        (hd.continuous_fderiv one_ne_zero).comp continuous_subtype_val
      let v : S →ᵇ (E →L[ℝ] E →L[ℝ] ℝ) :=
        BoundedContinuousFunction.ofNormedAddCommGroup _ hc J (hbn i hi)
      have hh : ∀ x y : S, ‖v x-v y‖ ≤ J*dist x y^α := hbh i hi
      exact OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  have hB (i) (hi : i ≠ k) (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (w i)) x := by simp only [B, dite_eq_right hi]; rfl
  have hBn (i) (hi : i ≠ k) : ‖B i‖ ≤ J := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα hJ
    · intro x
      rw [hB i hi]
      exact hbn i hi x
    · intro x y
      rw [hB i hi, hB i hi]
      exact hbh i hi x y
  let Ar := OAI.Analysis.PDE.Schauder.holderIsometricPullback hα (Subtype.val : S → E) isometry_subtype_coe A
  let Ac (p : Fin m × Fin m) := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Schauder.matrixEntryCLM p.1 p.2) Ar
  have hAc (p) : ‖Ac p‖ ≤ N := (matrix_entry_holder_norm_le hα Ar p.1 p.2).trans
    ((OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα (Subtype.val : S → E) isometry_subtype_coe A).trans hAn)
  let Rr := OAI.Analysis.PDE.Schauder.holderIsometricPullback hα (Subtype.val : S → E) isometry_subtype_coe R
  have hRr : ‖Rr‖ ≤ Q := (OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα
    (Subtype.val : S → E) isometry_subtype_coe R).trans hRn
  exact hthird S u hu k (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) Ac Rr B (fun _ _ => rfl) hAc hB
    J Q hJ hQ hBn hRr hdiag he

end OAI.Analysis.PDE.Elliptic
end
end

section
-- module Solutions.OAIQ538LS.PDE_Nonlinear_Dilation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform lower-jet Hölder bounds under a fixed localization dilation. -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

theorem norm_holderLinearAffinePullback_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (L : E →L[ℝ] E) :
    ‖OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα f x₀ L‖ ≤ (1 + ‖L‖ ^ α) * ‖f‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity)
  · intro x
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (x₀ + L x)).trans (by
      nlinarith only [norm_nonneg f, mul_nonneg (Real.rpow_nonneg (norm_nonneg L) α) (norm_nonneg f)])
  · intro x y
    have he : x₀ + L x - (x₀ + L y) = L (x - y) := by rw [map_sub]; abel
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + L x) (x₀ + L y)
    rw [dist_eq_norm, he] at hh
    have hb := Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm (x - y)) hα
    rw [Real.mul_rpow (norm_nonneg L) (norm_nonneg (x - y))] at hb
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L y)‖ ≤ _
    rw [dist_eq_norm]
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left hb (norm_nonneg f)).trans
    nlinarith only [mul_nonneg (norm_nonneg f) (Real.rpow_nonneg (norm_nonneg (x - y)) α)]

theorem fderiv_linearAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : Differentiable ℝ u) (x₀ x : E) (L : E →L[ℝ] E) :
    fderiv ℝ (fun y => u (x₀ + L y)) x = (fderiv ℝ u (x₀ + L x)).comp L := by
  have hd : HasFDerivAt (fun y : E => x₀ + L y) L x := by
    simpa only [zero_add] using (L.hasFDerivAt (x := x)).const_add x₀
  simpa only [Function.comp_def] using ((hu _).hasFDerivAt.comp x hd).fderiv

end OAI.Analysis.PDE.Nonlinear
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_SchauderNormalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Elliptic normalization that preserves a prescribed flat boundary.  The
positive square root is followed by an orthogonal reflection, so neither
ellipticity nor the quantitative operator bounds are lost. -/

noncomputable section
open InnerProductSpace Matrix
open scoped RealInnerProductSpace

namespace OAI.Analysis.PDE.Schauder

theorem linearEllipticMatrix_eq_inner_adjoint {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    linearEllipticMatrix L i j =
      ⟪L.adjoint (EuclideanSpace.single i 1), L.adjoint (EuclideanSpace.single j 1)⟫ := by
  have he (i k : Fin m) : L.adjoint (EuclideanSpace.single i 1) k =
      L (EuclideanSpace.single k 1) i := by
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
      L.adjoint_inner_left (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)
  simp [linearEllipticMatrix, PiLp.inner_apply, he, mul_comm]

theorem linearEllipticMatrix_comp_isometry {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    linearEllipticMatrix (L.comp (Q : _ →L[ℝ] _)) = linearEllipticMatrix L := by
  ext i j
  rw [linearEllipticMatrix_eq_inner_adjoint, linearEllipticMatrix_eq_inner_adjoint,
    ContinuousLinearMap.adjoint_comp, Q.adjoint_eq_symm]
  exact Q.symm.inner_map_map _ _

/-- An invertible map can be postcomposed with an isometry so that its normal
row is a positive multiple of the prescribed unit normal. -/
theorem exists_normal_row_isometry {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (L : E ≃L[ℝ] E) (e : E) (he : ‖e‖ = 1) :
    ∃ (Q : E ≃ₗᵢ[ℝ] E) (c : ℝ), 0 < c ∧
      (∀ x, ⟪e, L (Q x)⟫ = c * ⟪e, x⟫) := by
  let w := L.toContinuousLinearMap.adjoint e
  have hw : w ≠ 0 := by
    intro hzero
    have h := L.toContinuousLinearMap.adjoint_inner_left (L.symm e) e
    change ⟪w, L.symm e⟫ = ⟪e, L (L.symm e)⟫ at h
    simp [hzero, he] at h
  have hc : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, hc.ne']
  let Q := Submodule.reflection (ℝ ∙ (e - v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  have hscale : w = ‖w‖ • Q e := by
    rw [hQ]
    simp [v, smul_smul, hc.ne']
  refine ⟨Q, ‖w‖, hc, ?_⟩
  intro x
  calc
    ⟪e, L (Q x)⟫ = ⟪w, Q x⟫ :=
      (L.toContinuousLinearMap.adjoint_inner_left (Q x) e).symm
    _ = ‖w‖ * ⟪Q e, Q x⟫ := by
      conv_lhs => rw [hscale, real_inner_smul_left]
    _ = ‖w‖ * ⟪e, x⟫ := by rw [Q.inner_map_map]

/-- A positive definite matrix has a square-root normalization preserving the
chosen positive halfspace and its boundary, with the usual ellipticity bounds. -/
theorem exists_boundary_elliptic_normalization_bounded {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) (k : Fin m)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫)
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) A x⟫ ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) (c : ℝ),
      0 < c ∧ linearEllipticMatrix L.toContinuousLinearMap = A ∧
      (∀ x, L x k = c * x k) ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L₀, hL₀, hnorm, hinv⟩ :=
    exists_elliptic_normalization_bounded A hA hell hΛ hlower hupper
  obtain ⟨Q, c, hc, hQ⟩ := exists_normal_row_isometry L₀
    (EuclideanSpace.single k 1) (by simp)
  let L := Q.toContinuousLinearEquiv.trans L₀
  have hL : L.toContinuousLinearMap = L₀.toContinuousLinearMap.comp (Q : _ →L[ℝ] _) := rfl
  refine ⟨L, c, hc, ?_, ?_, ?_, ?_⟩
  · rw [hL, linearEllipticMatrix_comp_isometry, hL₀]
  · intro x
    simpa [L, EuclideanSpace.inner_single_left] using hQ x
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg Λ)
    intro x
    change ‖L₀ (Q x)‖ ≤ _
    calc
      _ ≤ ‖L₀.toContinuousLinearMap‖ * ‖Q x‖ := L₀.toContinuousLinearMap.le_opNorm _
      _ ≤ Real.sqrt Λ * ‖x‖ := by rw [Q.norm_map]; gcongr
  · apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg ell))
    intro x
    change ‖Q.symm (L₀.symm x)‖ ≤ _
    rw [Q.symm.norm_map]
    exact (L₀.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hinv (norm_nonneg x))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_MatrixBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative entrywise bounds for the matrix coordinate changes. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryMatrixGroup
theorem elementwise_norm_mul_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    ‖A * B‖ ≤ (m : ℝ) * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Fin m, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, ‖A‖ * ‖B‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring

theorem elementwise_norm_transpose_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A.transpose‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  exact Matrix.norm_entry_le_entrywise_sup_norm A

attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryMatrixSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.boundaryMatrixOperatorGroup
theorem norm_matrixCongruenceCLM_le {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    ‖matrixCongruenceCLM P‖ ≤ (m : ℝ) ^ 2 * ‖P‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  change ‖P * A * P.transpose‖ ≤ (m : ℝ) ^ 2 * ‖P‖ ^ 2 * ‖A‖
  calc
    _ ≤ (m : ℝ) * ‖P * A‖ * ‖P.transpose‖ := elementwise_norm_mul_le _ _
    _ ≤ (m : ℝ) * ((m : ℝ) * ‖P‖ * ‖A‖) * ‖P‖ := by
      gcongr
      · exact elementwise_norm_mul_le P A
      · exact elementwise_norm_transpose_le P
    _ = _ := by ring

theorem norm_matrix_of_euclideanCLM_le {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L‖ ≤ ‖L‖ := by
  let P := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) P = L :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  apply (Matrix.norm_le_iff (norm_nonneg L)).mpr
  intro i j
  have he : P i j = L (EuclideanSpace.single j 1) i := by
    rw [← hP]
    exact (toEuclideanCLM_single P i j).symm
  change ‖P i j‖ ≤ ‖L‖
  rw [he]
  have hi := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) (L (EuclideanSpace.single j 1))
  have hj := L.le_opNorm (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, one_mul, PiLp.norm_single, norm_one,
    map_one, one_mul, mul_one] at hi hj
  have hcoord : ‖L (EuclideanSpace.single j 1) i‖ ≤ ‖L (EuclideanSpace.single j 1)‖ := by
    simpa only [Real.norm_eq_abs] using hi
  exact hcoord.trans hj

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Normalization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Boundary-preserving elliptic normalization in matrix coordinates. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

theorem normalization_matrices_of_equiv {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) (hL : linearEllipticMatrix L.toContinuousLinearMap = A) :
    ∃ P Q : Matrix (Fin m) (Fin m) ℝ,
      Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * Q.transpose = 1 ∧
      ‖P‖ ≤ ‖L.toContinuousLinearMap‖ ∧ ‖Q‖ ≤ ‖L.symm.toContinuousLinearMap‖ := by
  let P := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.toContinuousLinearMap
  let Q := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.symm.toContinuousLinearMap
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hQ : Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hPQ : P * Q = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) P * Matrix.toEuclideanCLM (𝕜 := ℝ) Q = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.apply_symm_apply x
  have hQP : Q * P = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) Q * Matrix.toEuclideanCLM (𝕜 := ℝ) P = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.symm_apply_apply x
  have hAeq : A = P * P.transpose := by
    rw [← hL, ← hP, linearEllipticMatrix_toEuclideanCLM]
  refine ⟨P, Q, hP, hQ, hPQ, hQP, ?_, norm_matrix_of_euclideanCLM_le _, norm_matrix_of_euclideanCLM_le _⟩
  rw [hAeq]
  calc
    _ = (Q * P) * (Q * P).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hQP, Matrix.transpose_one, mul_one]

theorem exists_boundary_normalization_matrices {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) (k : Fin m)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x))
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (P Q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ),
      0 < c ∧ (∀ x, L x k = c * x k) ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * Q.transpose = 1 ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
      ‖Q‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L, c, hc, hL, hnormal, hnorm, hinv⟩ :=
    exists_boundary_elliptic_normalization_bounded A hA k hell hΛ hlower hupper
  obtain ⟨P, Q, hP, hQ, hPQ, hQP, hQA, _, hQnorm⟩ := normalization_matrices_of_equiv L A hL
  exact ⟨L, P, Q, c, hc, hnormal, hP, hQ, hPQ, hQP, hQA, hnorm, hinv, hQnorm.trans hinv⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Unnormalize
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative return from a boundary-preserving linear coordinate change.
The constant stays linear in the supplied Hölder bound. -/

noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder

theorem halfspace_hessian_holder_of_affine {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ k = 0)
    {s α H N c : ℝ} (hs : 0 < s) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hN : 0 ≤ N) (hLn : ‖L.symm.toContinuousLinearMap‖ ≤ N)
    (hc : 0 < c) (hnormal : ∀ x, L x k = c * x k)
    (hh : ∀ x ∈ ball 0 s, 0 ≤ x k → ∀ y ∈ ball 0 s, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) x -
        fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) y‖ ≤ H * ‖x - y‖ ^ α) :
    ∀ x ∈ ball x₀ (s / (N + 1)), 0 ≤ x k →
      ∀ y ∈ ball x₀ (s / (N + 1)), 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        (N ^ 2 * N ^ α) * H * ‖x - y‖ ^ α := by
  let v := fun z => u (x₀ + L z)
  let inv := fun z => L.symm (z - x₀)
  have hpoint (z : EuclideanSpace ℝ (Fin m)) : x₀ + L (inv z) = z := by
    dsimp only [inv]
    rw [L.apply_symm_apply]
    abel
  have hinv (z) (hz : z ∈ ball x₀ (s / (N + 1))) : inv z ∈ ball 0 s := by
    change ‖inv z - 0‖ < s
    rw [sub_zero]
    have hz' : ‖z - x₀‖ < s / (N + 1) := by simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖z - x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ N * ‖z - x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (N + 1) * ‖z - x₀‖ := by nlinarith [norm_nonneg (z - x₀)]
      _ < (N + 1) * (s / (N + 1)) := mul_lt_mul_of_pos_left hz' (by positivity)
      _ = s := by field_simp
  have hinvHalf (z) (hz : 0 ≤ z k) : 0 ≤ (inv z) k := by
    have heq := hnormal (inv z)
    change (L (L.symm (z - x₀))) k = c * (inv z) k at heq
    rw [L.apply_symm_apply] at heq
    have hck : 0 ≤ c * (inv z) k := by simpa [← heq, hx₀] using hz
    exact nonneg_of_mul_nonneg_right hck hc
  have hD (z a b : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
        fderiv ℝ (fderiv ℝ u) z a b := by
    have h := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀ (inv z) (L.symm a) (L.symm b)
    change fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
      fderiv ℝ (fderiv ℝ u) (x₀ + L (inv z)) (L (L.symm a)) (L (L.symm b)) at h
    simpa only [hpoint, L.apply_symm_apply] using h
  intro x hx hxk y hy hyk
  have hnorm := bilinear_norm_le_pullback
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)) L.symm.toContinuousLinearMap (by
      intro a b
      simp only [sub_apply, ContinuousLinearEquiv.coe_coe, hD])
  have hdist : ‖inv x - inv y‖ ≤ N * ‖x - y‖ := by
    have he : inv x - inv y = L.symm (x - y) := by
      dsimp only [inv]
      rw [← map_sub]
      congr 1
      abel
    rw [he]
    exact (L.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hLn (norm_nonneg _))
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)‖ *
        ‖L.symm.toContinuousLinearMap‖ ^ 2 := hnorm
    _ ≤ (H * ‖inv x - inv y‖ ^ α) * N ^ 2 := by
      apply mul_le_mul (hh _ (hinv x hx) (hinvHalf x hxk) _ (hinv y hy) (hinvHalf y hyk))
      · exact pow_le_pow_left₀ (norm_nonneg _) hLn 2
      · positivity
      · positivity
    _ ≤ (H * (N * ‖x - y‖) ^ α) * N ^ 2 := by
      gcongr
    _ = _ := by rw [Real.mul_rpow hN (norm_nonneg _)]; ring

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

theorem norm_scaledLinearEquiv_inv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r N : ℝ} (hr : 0 < r) (hN : ‖L.symm.toContinuousLinearMap‖ ≤ N) :
    ‖(scaledLinearEquiv L hr.ne').symm.toContinuousLinearMap‖ ≤ r⁻¹ * N := by
  change ‖r⁻¹ • L.symm.toContinuousLinearMap‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hr.le)

theorem norm_scaledLinearEquiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r N : ℝ} (hr : 0 < r) (hN : ‖L.toContinuousLinearMap‖ ≤ N) :
    ‖(scaledLinearEquiv L hr.ne').toContinuousLinearMap‖ ≤ r * N := by
  change ‖r • L.toContinuousLinearMap‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left hN hr.le

theorem scaled_boundary_affine_mem_ball {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) {r N ρ : ℝ}
    (hr : 0 < r) (hN : 0 ≤ N) (hLn : ‖L.toContinuousLinearMap‖ ≤ N)
    (hrρ : r < ρ / (N + 1)) (x : EuclideanSpace ℝ (Fin m)) (hx : ‖x‖ ≤ 1) :
    x₀ + L (r • x) ∈ ball x₀ ρ := by
  change ‖x₀ + L (r • x) - x₀‖ < ρ
  rw [add_sub_cancel_left]
  have hbound : r * (N + 1) < ρ := (lt_div_iff₀ (by positivity)).mp hrρ
  calc
    _ ≤ ‖L.toContinuousLinearMap‖ * ‖r • x‖ := L.toContinuousLinearMap.le_opNorm _
    _ ≤ N * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc
        _ ≤ N * (r * 1) := by gcongr
        _ = _ := by ring
    _ < ρ := by nlinarith

theorem scaled_boundary_affine_coordinate {m : ℕ} (k : Fin m)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ k = 0) {r c : ℝ}
    (hnormal : ∀ x, L x k = c * x k) (x : EuclideanSpace ℝ (Fin m)) :
    (x₀ + L (r • x)) k = (r * c) * x k := by
  simp only [PiLp.add_apply, hnormal, hx₀, zero_add, PiLp.smul_apply, smul_eq_mul]
  ring

theorem hessian_radialCutoff_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E → ℝ) {r : ℝ} (hr : 0 < r) (x : E) (hx : ‖x‖ < r) :
    fderiv ℝ (fderiv ℝ (fun y => radialCutoff r y * u y)) x = fderiv ℝ (fderiv ℝ u) x := by
  have he : (fun y => radialCutoff r y * u y) =ᶠ[𝓝 x] u := by
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 r := isOpen_ball.mem_nhds (by simpa using hx)
    filter_upwards [hb] with y hy
    rw [radialCutoff_one hr (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)), one_mul]
  exact ((he.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).eq_of_nhds

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_HalfspaceInterpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! One-sided mollification for interpolation on a closed halfspace.
The convolution is centered one kernel radius inward, so no value or
derivative bound on the other side of the boundary is used. -/

noncomputable section
open _root_.MeasureTheory Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem norm_inwardMollifierPoint_sub {m : ℕ} (k : Fin m) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin m)) : ‖inwardMollifierPoint k R x - x‖ = R := by
  simp [inwardMollifierPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]

theorem halfspace_of_near_inwardMollifierPoint {m : ℕ} (k : Fin m) {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin m)} (hx : 0 ≤ x k)
    (hy : ‖y - inwardMollifierPoint k R x‖ ≤ R) : 0 ≤ y k := by
  have hc := (PiLp.norm_apply_le (y - inwardMollifierPoint k R x) k).trans hy
  change ‖y k - inwardMollifierPoint k R x k‖ ≤ R at hc
  rw [inwardMollifierPoint_coordinate, Real.norm_eq_abs] at hc
  have := (abs_le.mp hc).1
  linarith

theorem halfspace_inwardMollifierPoint_sub {m : ℕ} (k : Fin m) {R : ℝ}
    {x y : EuclideanSpace ℝ (Fin m)} (hx : 0 ≤ x k) (hy : ‖y‖ ≤ R) :
    0 ≤ (inwardMollifierPoint k R x - y) k := by
  have hc := (PiLp.norm_apply_le y k).trans hy
  rw [Real.norm_eq_abs] at hc
  have := (abs_le.mp hc).2
  change 0 ≤ inwardMollifierPoint k R x k - y k
  rw [inwardMollifierPoint_coordinate]
  linarith

theorem smoothData_error_halfspace {m : ℕ} (k : Fin m)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : Continuous f) {H α : ℝ}
    (hH : 0 ≤ H) (hα : 0 ≤ α)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) (hx : 0 ≤ x k) :
    |smoothData φ f (inwardMollifierPoint k φ.rOut x) - f x| ≤ 2 * H * φ.rOut ^ α := by
  let z := inwardMollifierPoint k φ.rOut x
  have hz : 0 ≤ z k := by dsimp [z]; rw [inwardMollifierPoint_coordinate]; linarith [φ.rOut_pos]
  have herr : |smoothData φ f z - f z| ≤ H * φ.rOut ^ α := by
    have h := φ.dist_normed_convolution_le (μ := volume) hf.aestronglyMeasurable
      (x₀ := z) (ε := H * φ.rOut ^ α) (fun y hy ↦ ?_)
    · simpa only [smoothData, scalarConvolution, convolution_def, ContinuousLinearMap.lsmul_apply,
        smul_eq_mul, dist_eq_norm, Real.norm_eq_abs] using h
    · have hy' : ‖y-z‖ ≤ φ.rOut := by simpa only [mem_ball, dist_eq_norm] using hy.le
      have hyk : 0 ≤ y k := halfspace_of_near_inwardMollifierPoint k hx hy'
      rw [dist_eq_norm, Real.norm_eq_abs]
      exact (hh y hyk z hz).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hy' hα) hH)
  have hzx := hh z hz x hx
  rw [norm_inwardMollifierPoint_sub k φ.rOut_pos.le] at hzx
  have ht := abs_add_le (smoothData φ f z - f z) (f z - f x)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (by linarith)

theorem mollifier_hessian_bound_halfspace {m : ℕ} (k : Fin m)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m)))
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    {M : ℝ} (_ : 0 ≤ M) (hbound : ∀ x, 0 ≤ x k → |u x| ≤ M)
    (x v w : EuclideanSpace ℝ (Fin m)) (hx : 0 ≤ x k) :
    |fderiv ℝ (fderiv ℝ (smoothData φ u)) (inwardMollifierPoint k φ.rOut x) v w| ≤
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
  rw [smoothData_hessian_kernel φ u hu huc, ← Real.norm_eq_abs]
  have hb : ∀ᵐ y, ‖fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v *
      u (inwardMollifierPoint k φ.rOut x - y)‖ ≤
      M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v| := by
    filter_upwards with y
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) φ.rOut
    · have hyn : ‖y‖ ≤ φ.rOut := by simpa only [mem_closedBall, dist_zero_right] using hy
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hbound _ (halfspace_inwardMollifierPoint_sub k hx hyn)) (abs_nonneg _)
    · have hy' : y ∉ tsupport (fderiv ℝ (φ.normed volume)) := by
        intro h
        apply hy
        rw [← φ.tsupport_normed_eq (μ := volume)]
        exact tsupport_fderiv_subset ℝ h
      rw [fderiv_of_notMem_tsupport ℝ hy']
      simp
  have hi := (mollifier_hessian_integrable φ w v).norm.const_mul M
  have hi' : Integrable (fun y ↦ M * |fderiv ℝ (fderiv ℝ (φ.normed volume)) y w v|) := by
    simpa only [Real.norm_eq_abs] using hi
  have h := norm_integral_le_of_norm_le hi' hb
  simpa only [integral_const_mul, Real.norm_eq_abs] using h

theorem halfspace_hessian_interpolation_mollifier {m : ℕ} (k : Fin m)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m))) {α : ℝ} (hα : 0 ≤ α) :
    ∃ B ≥ 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
        2 * (m : ℝ) * m * φ.rOut ^ α * H + B * M := by
  let B : ℝ := ∑ i : Fin m, ∑ j : Fin m, ∫ y,
    |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ))|
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ integral_nonneg fun y ↦ abs_nonneg _
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh x hx
  have hD : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hentry (i j : Fin m) : |fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤ 2 * H * φ.rOut ^ α +
      M * ∫ y, |fderiv ℝ (fderiv ℝ (φ.normed volume)) y
        (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))| := by
    let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i (1 : ℝ)
    let w : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single j (1 : ℝ)
    have hh' : ∀ a, 0 ≤ a k → ∀ b, 0 ≤ b k →
        |fderiv ℝ (fderiv ℝ u) a v w - fderiv ℝ (fderiv ℝ u) b v w| ≤ H * ‖a-b‖ ^ α := by
      intro a ha b hb
      exact (euclidean_bilinear_entry_le_norm (fderiv ℝ (fderiv ℝ u) a - fderiv ℝ (fderiv ℝ u) b) i j).trans
        (hh a ha b hb)
    have he := smoothData_error_halfspace k φ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v w)
      ((hD.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.clm_apply continuous_const) hH hα hh' x hx
    rw [← second_fderiv_smoothData φ u hu huc _ v w] at he
    have hb := mollifier_hessian_bound_halfspace k φ u hu huc hM hbound x v w hx
    have ht := abs_add_le
      (fderiv ℝ (fderiv ℝ u) x v w - fderiv ℝ (fderiv ℝ (smoothData φ u)) (inwardMollifierPoint k φ.rOut x) v w)
      (fderiv ℝ (fderiv ℝ (smoothData φ u)) (inwardMollifierPoint k φ.rOut x) v w)
    rw [sub_add_cancel, abs_sub_comm] at ht
    exact ht.trans (add_le_add he hb)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, |fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| := euclidean_bilinear_norm_le_sum _
    _ ≤ ∑ i : Fin m, ∑ j : Fin m, (2 * H * φ.rOut ^ α + M * ∫ y,
        |fderiv ℝ (fderiv ℝ (φ.normed volume)) y (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))|) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, B]
      ring

theorem halfspace_hessian_interpolation {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε * H + B * M := by
  have ht : Tendsto (fun j ↦ 2 * (m : ℝ) * m * (standardMollifier m j).rOut ^ α) atTop (𝓝 0) := by
    simpa using ((standardMollifier_radius_tendsto m).rpow_const_nhds_zero hα).const_mul (2 * (m : ℝ) * m)
  obtain ⟨j, hj⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨B, hB, hb⟩ := halfspace_hessian_interpolation_mollifier k (standardMollifier m j) hα.le
  refine ⟨B+1, by linarith, ?_⟩
  intro u hu huc H M hH hM hbound hh x hx
  exact (hb u hu huc H M hH hM hbound hh x hx).trans
    (add_le_add (mul_le_mul_of_nonneg_right hj.le hH)
      (mul_le_mul_of_nonneg_right (by linarith) hM))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_HalfspaceLowerJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder

theorem convex_coordinate_halfspace {m : ℕ} (k : Fin m) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin m) | 0 ≤ x k} := by
  intro x hx y hy a b ha hb hab
  change 0 ≤ a * x k + b * y k
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem halfspace_fderiv_lipschitz {m : ℕ} (k : Fin m)
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : ContDiff ℝ 2 u) {D : ℝ}
    (hD : ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D) :
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖fderiv ℝ u x - fderiv ℝ u y‖ ≤ D * ‖x-y‖ := by
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  intro x hx y hy
  exact (convex_coordinate_halfspace k).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hDu.differentiable one_ne_zero z) hD hy hx

theorem euclidean_linear_norm_le_of_entries {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ i : Fin m, |A (EuclideanSpace.single i 1)| ≤ D) : ‖A‖ ≤ (m : ℝ) * D := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr v
  have he : A v = ∑ i : Fin m, v i * A (EuclideanSpace.single i 1) := by
    calc
      A v = A (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ)) := congrArg A hv.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]
  rw [he, Real.norm_eq_abs]
  calc
    _ ≤ ∑ i : Fin m, |v i * A (EuclideanSpace.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, ‖v‖ * D := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
        (hA i) (abs_nonneg _) (norm_nonneg _)
    _ = (m : ℝ) * D * ‖v‖ := by simp <;> ring

/-- Unit forward segments stay in the closed halfspace. The mean-value
theorem on these segments bounds every first derivative without using
values from the opposite side of the boundary. -/
theorem halfspace_gradient_bound {m : ℕ} (k : Fin m)
    {u : EuclideanSpace ℝ (Fin m) → ℝ} (hu : ContDiff ℝ 2 u) {D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D)
    (hbound : ∀ x, 0 ≤ x k → |u x| ≤ M) :
    ∀ x, 0 ≤ x k → ‖fderiv ℝ u x‖ ≤ (m : ℝ) * (D + 2 * M) := by
  intro x hx
  apply euclidean_linear_norm_le_of_entries _ (by positivity)
  intro i
  let v : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hvk : 0 ≤ v k := by simp [v, PiLp.single_apply]; split_ifs <;> norm_num
  have hline (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (x + t • v) k := by
    change 0 ≤ x k + t * v k
    exact add_nonneg hx (mul_nonneg ht hvk)
  let f : ℝ → ℝ := fun t ↦ u (x + t • v)
  have hf (t : ℝ) : HasDerivAt f (fderiv ℝ u (x + t • v) v) t := by
    have h := (hu.differentiable (by norm_num) (x + t • v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add x)
    simpa only [one_smul, Function.comp_def, id_eq, f] using h
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun t ↦ (hf t).continuousAt)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f
    (fun t ↦ fderiv ℝ u (x + t • v) v) (by norm_num : (0 : ℝ) < 1)
    hfc.continuousOn (fun t _ ↦ hf t)
  simp only [f, one_smul, zero_smul, add_zero, sub_zero, div_one] at he
  have hLip := halfspace_fderiv_lipschitz k hu hH x hx (x+t•v) (hline t ht.1.le)
  have hdist : ‖x - (x+t•v)‖ = t := by
    rw [norm_sub_rev]
    simp only [add_sub_cancel_left, norm_smul, hv, Real.norm_eq_abs, abs_of_pos ht.1, mul_one]
  rw [hdist] at hLip
  have hentry : |fderiv ℝ u x v - fderiv ℝ u (x+t•v) v| ≤ D := by
    have hh := (fderiv ℝ u x - fderiv ℝ u (x+t•v)).le_opNorm v
    simp only [sub_apply, Real.norm_eq_abs, hv, mul_one] at hh
    exact hh.trans (hLip.trans (by nlinarith [ht.2]))
  have hslope : |fderiv ℝ u (x+t•v) v| ≤ 2 * M := by
    rw [he]
    exact (abs_sub _ _).trans (by
      have ha := hbound (x+v) (by simpa only [one_smul] using hline 1 zero_le_one)
      have hb := hbound x hx
      linarith)
  have hh := abs_add_le (fderiv ℝ u x v - fderiv ℝ u (x+t•v) v)
    (fderiv ℝ u (x+t•v) v)
  rw [sub_add_cancel] at hh
  exact hh.trans (add_le_add hentry hslope)

theorem halfspace_holder_of_bounded_lipschitz {m : ℕ} (k : Fin m)
    {F : Type*} [NormedAddCommGroup F] (f : EuclideanSpace ℝ (Fin m) → F)
    {α U L : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hu : ∀ x, 0 ≤ x k → ‖f x‖ ≤ U)
    (hl : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖f x-f y‖ ≤ L * ‖x-y‖) :
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖f x-f y‖ ≤ (L + 2*U) * ‖x-y‖ ^ α := by
  intro x hx y hy
  by_cases hd : ‖x-y‖ ≤ 1
  · have hp := Real.self_le_rpow_of_le_one (norm_nonneg (x-y)) hd hα1
    exact (hl x hx y hy).trans ((mul_le_mul_of_nonneg_left hp hL).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)))
  · have hp : 1 ≤ ‖x-y‖ ^ α := Real.one_le_rpow (le_of_not_ge hd) hα
    have hb : ‖f x-f y‖ ≤ 2*U := (norm_sub_le _ _).trans (by linarith [hu x hx, hu y hy])
    calc
      _ ≤ 2*U := hb
      _ ≤ 2*U*‖x-y‖ ^ α := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_HalfspaceLowerInterpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder

/-- On a closed halfspace, all lower jets can be absorbed into an
arbitrarily small multiple of the top Hölder seminorm. No norm of an
extension outside the halfspace enters the estimate. -/
theorem halfspace_lower_jet_interpolation {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε * H + B * M) ∧
      (∀ x, 0 ≤ x k → ‖fderiv ℝ u x‖ ≤ ε * H + B * M) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |u x-u y| ≤ (ε * H + B * M) * ‖x-y‖ ^ α) ∧
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ (ε * H + B * M) * ‖x-y‖ ^ α) := by
  let c : ℝ := 1 + 2 * m
  have hc : 0 < c := by dsimp [c] <;> positivity
  obtain ⟨B₀, hB₀, hinterp⟩ := halfspace_hessian_interpolation k hα (div_pos hε hc)
  let B : ℝ := c * B₀ + 4 * m + 3
  have hB : 0 < B := by dsimp [B] <;> positivity
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh
  let D := (ε / c) * H + B₀ * M
  let G : ℝ := m * (D + 2 * M)
  have hD : 0 ≤ D := by dsimp [D] <;> positivity
  have hG : 0 ≤ G := by dsimp [G] <;> positivity
  have hHess : ∀ x, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D :=
    hinterp u hu huc H M hH hM hbound hh
  have hGrad : ∀ x, 0 ≤ x k → ‖fderiv ℝ u x‖ ≤ G :=
    halfspace_gradient_bound k hu hD hM hHess hbound
  have hcore : c * D = ε * H + c * B₀ * M := by
    dsimp [D]
    field_simp

  have hDle : D ≤ ε * H + B * M := by
    have hc1 : 1 ≤ c := by dsimp [c] <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hc1 hD
    dsimp [B]
    nlinarith
  have hGG : G ≤ ε * H + B * M := by
    have hm : (m : ℝ) ≤ c := by dsimp [c] <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hm hD
    dsimp [G, B]
    nlinarith
  have hFU : G + 2*M ≤ ε * H + B*M := by
    have hm : (m : ℝ) ≤ c := by dsimp [c] <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul_of_nonneg_right hm hD
    dsimp [G, B]
    nlinarith
  have hDG : D + 2*G ≤ ε * H + B*M := by
    have heq : D + 2*G = c*D + 4*m*M := by dsimp [G, c] <;> ring
    rw [heq, hcore]
    dsimp [B]
    nlinarith
  have hLipU : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |u x-u y| ≤ G * ‖x-y‖ := by
    intro x hx y hy
    simpa only [Real.norm_eq_abs] using
      (convex_coordinate_halfspace k).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hu.differentiable (by norm_num) z) hGrad hy hx
  have hHolderU := halfspace_holder_of_bounded_lipschitz k u hα.le hα1 hM hG
    (fun x hx ↦ by simpa only [Real.norm_eq_abs] using hbound x hx)
    (fun x hx y hy ↦ by simpa only [Real.norm_eq_abs] using hLipU x hx y hy)
  have hHolderD := halfspace_holder_of_bounded_lipschitz k (fderiv ℝ u) hα.le hα1 hG hD
    hGrad (halfspace_fderiv_lipschitz k hu hHess)
  refine ⟨fun x hx ↦ (hHess x hx).trans hDle, fun x hx ↦ (hGrad x hx).trans hGG, ?_, ?_⟩
  · intro x hx y hy
    have h := hHolderU x hx y hy
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_right hFU (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x hx y hy
    exact (hHolderD x hx y hy).trans
      (mul_le_mul_of_nonneg_right hDG (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_LocalBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform local lower-jet estimates in boundary-normalized coordinates. -/

noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem norm_fderiv_le_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ u x‖ ≤
      ‖fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀))‖ * ‖L.symm.toContinuousLinearMap‖ := by
  have he : (fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀))).comp L.symm.toContinuousLinearMap =
      fderiv ℝ u x := by
    have hd := OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u (hu.differentiable (by norm_num))
      x₀ (L.symm (x-x₀)) L.toContinuousLinearMap
    change fderiv ℝ (fun z => u (x₀ + L z)) (L.symm (x-x₀)) = _ at hd
    rw [hd]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      L.apply_symm_apply, add_sub_cancel]
  rw [← he]
  exact ContinuousLinearMap.opNorm_comp_le _ _

theorem norm_second_fderiv_le_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) (L.symm (x-x₀))‖ * ‖L.symm.toContinuousLinearMap‖^2 := by
  apply bilinear_norm_le_pullback
  intro v w
  have hd := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀
    (L.symm (x-x₀)) (L.symm v) (L.symm w)
  simpa only [ContinuousLinearEquiv.coe_coe, L.apply_symm_apply, add_sub_cancel] using hd.symm

theorem fderiv_radialCutoff_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E → ℝ) {r : ℝ} (hr : 0 < r) (x : E) (hx : ‖x‖ < r) :
    fderiv ℝ (fun y => radialCutoff r y * u y) x = fderiv ℝ u x := by
  apply Filter.EventuallyEq.fderiv_eq
  have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 r := isOpen_ball.mem_nhds (by simpa using hx)
  filter_upwards [hb] with y hy
  rw [radialCutoff_one hr (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)), one_mul]

theorem affine_halfspace_local_lower_jets {m : ℕ} (k : Fin m) {α J ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hJ : 0 ≤ J) (hε : 0 < ε) :
    ∃ D > 0, ∀ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)),
      ‖L.symm.toContinuousLinearMap‖ ≤ J → ∀ c : ℝ, 0 < c →
      (∀ z, L z k = c * z k) →
      ∀ (x₀ : EuclideanSpace ℝ (Fin m)), x₀ k = 0 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
      ∀ H M, 0 ≤ H → 0 ≤ M →
      (∀ z, 0 ≤ z k → |radialCutoff (1/2) z * u (x₀ + L z)| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L z))) y‖ ≤ H * ‖x-y‖^α) →
      ∀ x ∈ ball x₀ ((1/4)/(J+1)), 0 ≤ x k →
        |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*M ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*M := by
  let C := J^2+J+1
  have hC : 0 < C := by dsimp only [C] <;> positivity
  obtain ⟨B, hB, hb⟩ := halfspace_lower_jet_interpolation k hα hα1 (div_pos hε hC)
  refine ⟨C*B, by positivity, ?_⟩
  intro L hLn c hc hnormal x₀ hx₀ u hu H M hH hM hbound hh x hx hxk
  let v := fun z => u (x₀ + L z)
  let w := fun z => radialCutoff (1/2) z * v z
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add L.contDiff)
  have hw : ContDiff ℝ 2 w := ((contDiff_radialCutoff _).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).mul hv
  have hwc : HasCompactSupport w := (hasCompactSupport_radialCutoff (by norm_num)).mul_right
  obtain ⟨hess, grad, _, _⟩ := hb w hw hwc H M hH hM hbound hh
  let z := L.symm (x-x₀)
  have hpoint : x₀ + L z = x := by simp only [z, L.apply_symm_apply, add_sub_cancel]
  have hzk : 0 ≤ z k := by
    have he := hnormal z
    have he' : c * z k = x k := by
      rw [← he]
      simp only [z, L.apply_symm_apply, PiLp.sub_apply, hx₀, sub_zero]
    exact nonneg_of_mul_nonneg_right (by rw [he']; exact hxk) hc
  have hznorm : ‖z‖ < 1/4 := by
    have hxx : ‖x-x₀‖ < (1/4)/(J+1) := by simpa only [mem_ball, dist_eq_norm] using hx
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖x-x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ J * ‖x-x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (J+1) * ‖x-x₀‖ := by nlinarith [norm_nonneg (x-x₀)]
      _ < (J+1) * ((1/4)/(J+1)) := mul_lt_mul_of_pos_left hxx (by positivity)
      _ = 1/4 := by field_simp
  have hzh : ‖z‖ < 1/2 := by linarith
  have hvalue : w z = u x := by
    change radialCutoff (1/2) z * u (x₀ + L z) = _
    rw [radialCutoff_one (by norm_num) hzh.le, one_mul, hpoint]
  have hg := grad z hzk
  have h2 := hess z hzk
  rw [fderiv_radialCutoff_mul_eq v (by norm_num) z hzh] at hg
  rw [hessian_radialCutoff_mul_eq v (by norm_num) z hzh] at h2
  let A := (ε/C)*H+B*M
  have hA : 0 ≤ A := by dsimp only [A] <;> positivity
  have hCJ : J ≤ C := by dsimp only [C] <;> nlinarith [sq_nonneg J]
  have hCJ2 : J^2 ≤ C := by dsimp only [C] <;> linarith
  have hCA : C*A = ε*H+(C*B)*M := by dsimp only [A]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · have hvb := hbound z hzk
    change |w z| ≤ M at hvb
    rwa [hvalue] at hvb
  · calc
      _ ≤ ‖fderiv ℝ v z‖ * ‖L.symm.toContinuousLinearMap‖ := norm_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul hg (hLn.trans hCJ) (norm_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]
  · calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ v) z‖ * ‖L.symm.toContinuousLinearMap‖^2 := norm_second_fderiv_le_affine u hu L x₀ x
      _ ≤ A * C := mul_le_mul h2 ((pow_le_pow_left₀ (norm_nonneg _) hLn 2).trans hCJ2) (sq_nonneg _) hA
      _ = _ := by rw [mul_comm, hCA]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Coefficient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Hölder coefficients under a boundary-preserving linear normalization. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem norm_normalizedHolderCoefficient_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    ‖normalizedHolderCoefficient hα A x₀ L Q‖ ≤
      ((m : ℝ)^2*‖Q‖^2*(1+‖L‖^α))*‖A‖ := by
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le (matrixCongruenceCLM Q) _).trans
  have hm := norm_matrixCongruenceCLM_le Q
  have ha := OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα A x₀ L
  exact (mul_le_mul hm ha (norm_nonneg _) (by positivity)).trans_eq (by ring)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_NormalizedFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A uniform normalized Hölder coefficient family, preserving the boundary. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem exists_boundary_normalized_holder_field {m : ℕ} {α ell Λ N : ℝ}
    (hα : 0 ≤ α) (hell : 0 < ell) (hΛ : 0 ≤ Λ) (_ : 0 ≤ N)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hAn : ‖A‖ ≤ N) (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m)
    (hA : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x))
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (Q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ),
      0 < c ∧ (∀ x, L x k = c * x k) ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q) 0 = 1 ∧
      ‖normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q‖ ≤
        ((m : ℝ)^2 * ((Real.sqrt ell)⁻¹)^2 * (1 + (Real.sqrt Λ)^α)) * N ∧
      (∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → ∀ x,
        nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value (normalizedHolderCoefficient hα A x₀ L.toContinuousLinearMap Q))
          (fun y => u (x₀ + L y)) x = nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (x₀ + L x)) := by
  obtain ⟨L, P, Q, c, hc, hnormal, hP, hQ, hPQ, hQP, hQA, hLn, hLin, hQn⟩ :=
    exists_boundary_normalization_matrices (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) hA k hell hΛ hlower hupper
  refine ⟨L, Q, c, hc, hnormal, hLn, hLin, ?_, ?_, ?_⟩
  · simpa only [normalizedHolderCoefficient_value, map_zero, add_zero] using hQA
  · apply (norm_normalizedHolderCoefficient_le hα A x₀ L.toContinuousLinearMap Q).trans
    gcongr
  · intro u hu x
    have heq := nondivergence_conjugated_affine (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u hu P Q hPQ x₀ x
    have hLfun : (fun y => x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y) = (fun y => x₀ + L y) := by
      rw [hP]
      rfl
    change nondivergenceOperator (fun y => Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (x₀ + L y) * Q.transpose)
      (fun y => u (x₀ + L y)) x = _
    simpa only [hLfun, hP, ContinuousLinearEquiv.coe_coe, normalizedHolderCoefficient_value] using heq

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Freeze
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A common coefficient-freezing radius for an entire bounded Hölder family. -/

noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem exists_uniform_small_localized_difference
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α N ε ρ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N)
    (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧ ∀ (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α), ‖f‖ ≤ N → ∀ x₀ : E,
      ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = radialCutoff 1 x •
          dilatedDifference (OAI.Analysis.Normed.Function.Holder.HolderMap.value f) x₀ r x) ∧
        ‖B‖ < ε ∧ (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨C, hC, hb⟩ := exists_localized_difference_holder (E := E) (F := F) hα.le hα1.le
  obtain ⟨r, hr, hrρ, hsmall⟩ := exists_small_positive_rpow_mul hα
    (mul_nonneg hC.le hN) hε hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro f hf x₀
  obtain ⟨B, hval, hn, hs⟩ := hb f x₀ r hr.le
  refine ⟨B, hval, hn.trans_lt ?_, hs⟩
  have hbound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hC.le)
    (Real.rpow_nonneg hr.le α)
  exact hbound.trans_lt (by simpa only [mul_assoc] using hsmall)

theorem exists_uniform_halfspace_freezing {m : ℕ} {α N ε ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖A‖ ≤ N → OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0 = 1 →
        ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
          ‖B‖ < ε ∧
          (∀ x, ‖x‖ ≤ 1 → 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A (r • x)) ∧
          (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  obtain ⟨r, hr, hrρ, hB⟩ := exists_uniform_small_localized_difference
    (E := EuclideanSpace ℝ (Fin m)) (F := Matrix (Fin m) (Fin m) ℝ) hα hα1 hN hε hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hA hA0
  obtain ⟨B, hval, hn, hs⟩ := hB A hA 0
  refine ⟨B, hn, ?_, hs⟩
  intro x hx
  rw [hval, radialCutoff_one zero_lt_one hx, one_smul]
  simp only [dilatedDifference, hA0, zero_add, sub_sub_cancel]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_UniformFreeze
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform coefficient freezing directly at the absorption threshold. -/

noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem exists_uniform_absorbable_halfspace_freezing {m : ℕ} {α N P ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hN : 0 ≤ N) (hP : 0 ≤ P) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
        ‖A‖ ≤ N → OAI.Analysis.Normed.Function.Holder.HolderMap.value A 0 = 1 →
        ∃ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
          ‖B‖ ≤ 1 ∧ P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2 ∧
          (∀ x, ‖x‖ ≤ 1 → 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = OAI.Analysis.Normed.Function.Holder.HolderMap.value A (r • x)) ∧
          (∀ x, x ∉ closedBall 0 2 → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0) := by
  let D := P * (m : ℝ) * m * (1 + (3 : ℝ)^α)
  have hD : 0 ≤ D := by dsimp only [D] <;> positivity
  let ε := 1 / (2 * (D + 1))
  have hε : 0 < ε := by dsimp only [ε] <;> positivity
  have hεone : ε ≤ 1 := by
    dsimp only [ε]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hDε : D * ε ≤ 1 / 2 := by
    change D * (1 / (2 * (D + 1))) ≤ 1 / 2
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨r, hr, hrρ, hb⟩ := exists_uniform_halfspace_freezing hα hα1 hN hε hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hA hA0
  obtain ⟨B, hBn, hBval, hBs⟩ := hb A hA hA0
  refine ⟨B, hBn.le.trans hεone, ?_, hBval, hBs⟩
  calc
    _ = D * ‖B‖ := by dsimp only [D] <;> ring
    _ ≤ D * ε := mul_le_mul_of_nonneg_left hBn.le hD
    _ ≤ 1 / 2 := hDε

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_FrozenOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A uniformly chosen scale at which every coefficient in an elliptic
Hölder family becomes an absorbable boundary-preserving perturbation. -/

noncomputable section
open Set Metric Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem nondivergenceOperator_congr_at {m : ℕ}
    (A B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x) (h : A x = B x) :
    nondivergenceOperator A u x = nondivergenceOperator B u x := by
  simp only [nondivergenceOperator, h]

theorem exists_uniform_boundary_frozen_data {m : ℕ} {α ell Λ N P ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hN : 0 ≤ N) (hP : 0 ≤ P) (hρ : 0 < ρ) :
    ∃ r > 0, r < ρ ∧
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α),
      ‖A‖ ≤ N → ∀ (x₀ : EuclideanSpace ℝ (Fin m)) (k : Fin m),
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      Nonempty (BoundaryFrozenData A x₀ k r P ell Λ) := by
  let N' := ((m : ℝ)^2 * ((Real.sqrt ell)⁻¹)^2 * (1 + (Real.sqrt Λ)^α)) * N
  have hN' : 0 ≤ N' := by dsimp only [N'] <;> positivity
  obtain ⟨r, hr, hrρ, hfreeze⟩ := exists_uniform_absorbable_halfspace_freezing
    (m := m) hα hα1 hN' hP hρ
  refine ⟨r, hr, hrρ, ?_⟩
  intro A hAn x₀ k hA hlower hupper
  obtain ⟨L, Q, c, hc, hnormal, hLn, hLin, hzero, hnorm, heq⟩ :=
    exists_boundary_normalized_holder_field hα.le hell hΛ hN A hAn x₀ k hA hlower hupper
  let A' := normalizedHolderCoefficient hα.le A x₀ L.toContinuousLinearMap Q
  obtain ⟨B, hBn, hBsmall, hBval, hBs⟩ := hfreeze A' hnorm hzero
  refine ⟨⟨L, B, c, hc, hnormal, hLn, hLin, hBn, hBsmall, hBs, ?_⟩⟩
  intro u hu x hx
  let w := fun y => u (x₀ + L y)
  have hw : ContDiff ℝ 2 w := hu.comp (contDiff_const.add L.contDiff)
  have hd := nondivergence_dilate (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') w hw 0 x r
  simp only [zero_add] at hd
  calc
    _ = nondivergenceOperator (fun y => OAI.Analysis.Normed.Function.Holder.HolderMap.value A' (r • y)) (fun y => w (r • y)) x :=
      nondivergenceOperator_congr_at _ _ _ x (hBval x hx)
    _ = r^2 * nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') w (r • x) := hd
    _ = _ := by rw [heq u hu]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_AffineDrift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}

theorem norm_affineDriftHolder_le (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) :
    ‖affineDriftHolder hα b x₀ T c‖ ≤
      |c| * ‖T.symm.toContinuousLinearMap‖ *
        (1 + ‖T.toContinuousLinearMap‖ ^ α) * ‖b‖ := by
  change ‖c • OAI.Analysis.Normed.Function.Holder.HolderMap.map T.symm.toContinuousLinearMap
    (holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |c| * (‖T.symm.toContinuousLinearMap‖ *
        ‖holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le _ _) (abs_nonneg _)
    _ ≤ |c| * (‖T.symm.toContinuousLinearMap‖ *
        ((1 + ‖T.toContinuousLinearMap‖ ^ α) * ‖b‖)) := by
      gcongr
      exact OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα b x₀ T.toContinuousLinearMap
    _ = _ := by ring

theorem affineDriftHolder_derivative (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (u : E → ℝ) (hu : Differentiable ℝ u)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) (x : E) :
    fderiv ℝ (fun y => u (x₀ + T y)) x
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (affineDriftHolder hα b x₀ T c) x) =
      c * fderiv ℝ u (x₀ + T x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + T x)) := by
  rw [affineDriftHolder_value]
  have hd : fderiv ℝ (fun y => u (x₀ + T y)) x =
      (fderiv ℝ u (x₀ + T x)).comp T.toContinuousLinearMap :=
    OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u hu x₀ x T.toContinuousLinearMap
  rw [hd]
  change fderiv ℝ u (x₀ + T x) (T (c • T.symm (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + T x)))) = _
  simp only [map_smul, T.apply_symm_apply, smul_eq_mul]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_AffineBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_scaled_affine_forcing_le {α r N : ℝ} (hα : 0 ≤ α)
    (hr : 0 ≤ r) (hrone : r ≤ 1) (_ : 0 ≤ N)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x₀ : E) (T : E →L[ℝ] E) (hT : ‖T‖ ≤ N) :
    ‖(r^2) • holderLinearAffinePullback hα F x₀ T‖ ≤ (1 + N^α) * ‖F‖ := by
  have hpull := OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα F x₀ T
  have hr2 : |r^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 1 * ((1 + N^α) * ‖F‖) := by
      apply mul_le_mul hr2 _ (norm_nonneg _) (by positivity)
      exact hpull.trans (by gcongr)
    _ = _ := one_mul _

theorem norm_scaled_affine_drift_le {α r N J Nb : ℝ} (hα : 0 ≤ α)
    (hN : 0 ≤ N) (hJ : 0 ≤ J) (_ : 0 ≤ Nb)
    (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α) (hb : ‖b‖ ≤ Nb) (x₀ : E) (T : E ≃L[ℝ] E)
    (hT : ‖T.toContinuousLinearMap‖ ≤ N) (hTi : ‖T.symm.toContinuousLinearMap‖ ≤ J) :
    ‖affineDriftHolder hα b x₀ T (r^2)‖ ≤ r^2 * J * (1 + N^α) * Nb := by
  apply (norm_affineDriftHolder_le hα b x₀ T (r^2)).trans
  rw [abs_of_nonneg (sq_nonneg r)]
  gcongr

theorem schauder_pullback_constant_bound {K Q D ε H M F F' : ℝ}
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hF : 0 ≤ F) (hF' : F' ≤ Q*F) :
    K * ((ε/(K+1))*H + D*(F'+M)) ≤ ε*H + ((K+1)*D*(Q+1))*(F+M) := by
  have hKe : K * (ε/(K+1)) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hforcing : K*D*(F'+M) ≤ ((K+1)*D*(Q+1))*(F+M) := by
    calc
      _ ≤ K*D*(Q*F+M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (K+1)*D*(Q*F+M) := by gcongr; linarith
      _ ≤ (K+1)*D*((Q+1)*(F+M)) := by
        gcongr
        nlinarith
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_right hKe hH]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_JetForcing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The localized right-hand side is bounded by the lower-order Hölder jets. -/

noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem cutoffJetForcing_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffJetForcing hα hα1 A χ hχ hχc F U V) x =
      χ x * OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + ∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j *
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value U x * fderiv ℝ (fderiv ℝ χ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ χ x (EuclideanSpace.single i 1) * OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (EuclideanSpace.single j 1) +
          OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (EuclideanSpace.single i 1) * fderiv ℝ χ x (EuclideanSpace.single j 1)) := by
  simp only [cutoffJetForcing, OAI.Analysis.Normed.Function.Holder.HolderMap.value_add, BoundedContinuousFunction.add_apply,
    holderMultiply_value, compactC1Holder_value, cutoffValueOperator_value, cutoffGradientOperator_value]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Schauder_UniformCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The cutoff operators depend bounded-linearly on the coefficient field. -/

noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

attribute [local instance] OAI.Analysis.PDE.Schauder.uniformMatrixNG
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformMatrixNS
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformScalarHolderNG
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformScalarHolderNS
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformGradientHolderNG
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformGradientHolderNS
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformMatrixHolderNS
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformScalarOperatorNS
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformGradientOperatorNS
theorem cutoffValueCoefficientOperator_apply {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    cutoffValueCoefficientOperator hα hα1 χ hχ hχc A = cutoffValueOperator hα hα1 A χ hχ hχc := by
  simp [cutoffValueCoefficientOperator, cutoffValueOperator, holderMultiply, matrixEntryHolder]

attribute [local instance] OAI.Analysis.PDE.Schauder.uniformGradientNG
attribute [local instance] OAI.Analysis.PDE.Schauder.uniformGradientNS
theorem cutoffGradientCoefficientOperator_apply {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α) :
    cutoffGradientCoefficientOperator hα hα1 χ hχ hχc A = cutoffGradientOperator hα hα1 A χ hχ hχc := by
  simp [cutoffGradientCoefficientOperator, cutoffGradientOperator, holderMultiply, matrixEntryHolder]

attribute [local instance] OAI.Analysis.PDE.Schauder.uniformMatrixHolderNG
theorem cutoffJetForcing_uniform_bound {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ) :
    ∃ C > 0, ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
      (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
      (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      ‖cutoffJetForcing hα hα1 A χ hχ hχc F U V‖ ≤
        C * (‖F‖ + ‖A‖ * (‖U‖ + ‖V‖)) := by
  let T := holderMultiply hα (compactC1Holder χ (hχ.of_le (by norm_num)) hχc hα hα1)
  let S := cutoffValueCoefficientOperator hα hα1 χ hχ hχc
  let P := cutoffGradientCoefficientOperator hα hα1 χ hχ hχc
  let C := ‖T‖ + ‖S‖ + ‖P‖ + 1
  have hC : 0 < C := by dsimp only [C] <;> positivity
  have ht : ‖T‖ ≤ C := by dsimp only [C] <;> linarith [norm_nonneg S, norm_nonneg P]
  have hs : ‖S‖ ≤ C := by dsimp only [C] <;> linarith [norm_nonneg T, norm_nonneg P]
  have hp : ‖P‖ ≤ C := by dsimp only [C] <;> linarith [norm_nonneg T, norm_nonneg S]
  refine ⟨C, hC, ?_⟩
  intro A F U V
  have hv : ‖cutoffValueOperator hα hα1 A χ hχ hχc U‖ ≤ C * ‖A‖ * ‖U‖ := by
    rw [← cutoffValueCoefficientOperator_apply]
    exact ((S A).le_opNorm U).trans (mul_le_mul_of_nonneg_right
      ((S.le_opNorm A).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg A))) (norm_nonneg U))
  have hg : ‖cutoffGradientOperator hα hα1 A χ hχ hχc V‖ ≤ C * ‖A‖ * ‖V‖ := by
    rw [← cutoffGradientCoefficientOperator_apply]
    exact ((P A).le_opNorm V).trans (mul_le_mul_of_nonneg_right
      ((P.le_opNorm A).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg A))) (norm_nonneg V))
  have hf : ‖T F‖ ≤ C * ‖F‖ := (T.le_opNorm F).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg F))
  calc
    _ ≤ ‖T F‖ + ‖cutoffValueOperator hα hα1 A χ hχ hχc U‖ +
        ‖cutoffGradientOperator hα hα1 A χ hχ hχc V‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C * ‖F‖ + C * ‖A‖ * ‖U‖ + C * ‖A‖ * ‖V‖ := add_le_add (add_le_add hf hv) hg
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_CutoffEquation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The cutoff equation only uses the jets at the evaluation point. In particular,
arbitrary extensions across the flat boundary do not alter it on the halfspace. -/

noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem cutoffJetForcing_equation_at {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (χ u : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hu : ContDiff ℝ 2 u) (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (x : EuclideanSpace ℝ (Fin m))
    (hU : OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) (hV : OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x)
    (heq : χ x ≠ 0 → nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) :
    nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (fun y => χ y * u y) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (cutoffJetForcing hα hα1 A χ hχ hχc F U V) x := by
  rw [nondivergence_cutoff (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) χ u (hχ.of_le (by norm_num)) hu,
    cutoffJetForcing_value]
  simp only [hU, hV, cutoffCommutatorEntry]
  congr 1
  by_cases hx : χ x = 0
  · simp only [hx, zero_mul]
  · rw [heq hx]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Reflection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Reflection and the zero-trace Hölder extension at a flat boundary. -/

noncomputable section
open Set Metric InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem inner_normalReflection (e x : E) (he : ‖e‖ = 1) :
    inner ℝ e (normalReflection e x) = -inner ℝ e x := by
  rw [normalReflection_apply e x he, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  ring

omit [FiniteDimensional ℝ E] in
theorem normalReflection_eq_self (e x : E) (he : ‖e‖ = 1)
    (hx : inner ℝ e x = 0) : normalReflection e x = x := by
  simp [normalReflection_apply e x he, hx]

omit [FiniteDimensional ℝ E] in
theorem inner_normalProjection (e x : E) (he : ‖e‖ = 1) :
    inner ℝ e (normalProjection e x) = 0 := by
  simp [normalProjection, inner_sub_right, inner_smul_right, he]

omit [FiniteDimensional ℝ E] in
theorem norm_sub_normalProjection (e x : E) (he : ‖e‖ = 1) :
    ‖x - normalProjection e x‖ = |inner ℝ e x| := by
  simp [normalProjection, norm_smul, he, Real.norm_eq_abs]

omit [FiniteDimensional ℝ E] in
theorem halfspace_value_le_height (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (_ : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α)
    (x : E) (hx : 0 ≤ inner ℝ e x) : |f x| ≤ H * |inner ℝ e x| ^ α := by
  have hz := inner_normalProjection e x he
  simpa only [hzero _ hz, sub_zero, norm_sub_normalProjection e x he] using
    hHolder x hx (normalProjection e x) hz.ge

omit [FiniteDimensional ℝ E] in
theorem oddNormalExtension_abs_le_height (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hH : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : E) :
    |oddNormalExtension e f x| ≤ H * |inner ℝ e x| ^ α := by
  by_cases hx : 0 ≤ inner ℝ e x
  · simpa only [oddNormalExtension, ite_eq_left hx] using halfspace_value_le_height e he f hH hzero hHolder x hx
  · have hr : 0 ≤ inner ℝ e (normalReflection e x) := by
      rw [inner_normalReflection e x he]
      linarith
    simpa only [oddNormalExtension, ite_eq_right hx, abs_neg, inner_normalReflection e x he] using
      halfspace_value_le_height e he f hH hzero hHolder (normalReflection e x) hr

omit [FiniteDimensional ℝ E] in
theorem opposite_heights_le_dist (e : E) (he : ‖e‖ = 1) (x y : E)
    (hx : 0 ≤ inner ℝ e x) (hy : inner ℝ e y ≤ 0) :
    |inner ℝ e x| ≤ ‖x - y‖ ∧ |inner ℝ e y| ≤ ‖x - y‖ := by
  have h := abs_real_inner_le_norm e (x - y)
  rw [he, one_mul, inner_sub_right, abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))] at h
  rw [abs_of_nonneg hx, abs_of_nonpos hy]
  constructor <;> linarith

omit [FiniteDimensional ℝ E] in
theorem oddNormalExtension_holder (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hzero : ∀ x, inner ℝ e x = 0 → f x = 0)
    (hHolder : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x y : E) :
    |oddNormalExtension e f x - oddNormalExtension e f y| ≤ 2 * H * ‖x - y‖ ^ α := by
  have hcross (a b : E) (ha : 0 ≤ inner ℝ e a) (hb : inner ℝ e b ≤ 0) :
      |oddNormalExtension e f a - oddNormalExtension e f b| ≤ 2 * H * ‖a - b‖ ^ α := by
    obtain ⟨hax, hbx⟩ := opposite_heights_le_dist e he a b ha hb
    have ha' := (oddNormalExtension_abs_le_height e he f hH hzero hHolder a).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hax hα) hH)
    have hb' := (oddNormalExtension_abs_le_height e he f hH hzero hHolder b).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hbx hα) hH)
    have ht := abs_sub (oddNormalExtension e f a) (oddNormalExtension e f b)
    linarith
  by_cases hx : 0 ≤ inner ℝ e x <;> by_cases hy : 0 ≤ inner ℝ e y
  · simp only [oddNormalExtension, ite_eq_left hx, ite_eq_left hy]
    exact (hHolder x hx y hy).trans (by nlinarith [mul_nonneg hH (Real.rpow_nonneg (norm_nonneg (x-y)) α)])
  · exact hcross x y hx (le_of_lt (lt_of_not_ge hy))
  · simpa only [abs_sub_comm, norm_sub_rev] using hcross y x hy (le_of_lt (lt_of_not_ge hx))
  · have hrx : 0 ≤ inner ℝ e (normalReflection e x) := by rw [inner_normalReflection e x he]; linarith
    have hry : 0 ≤ inner ℝ e (normalReflection e y) := by rw [inner_normalReflection e y he]; linarith
    have hh := hHolder (normalReflection e x) hrx (normalReflection e y) hry
    rw [← map_sub, (normalReflection e).norm_map] at hh
    simp only [oddNormalExtension, ite_eq_right hx, ite_eq_right hy, neg_sub_neg, abs_sub_comm]
    exact hh.trans (by nlinarith [mul_nonneg hH (Real.rpow_nonneg (norm_nonneg (x-y)) α)])

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Compact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Compact support is preserved by flat odd reflection. -/

noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem hasCompactSupport_oddNormalExtension (e : E) (u : E → ℝ)
    (hu : HasCompactSupport u) : HasCompactSupport (oddNormalExtension e u) := by
  have hr : HasCompactSupport (u ∘ normalReflection e) := hu.comp_homeomorph (normalReflection e).toHomeomorph
  apply HasCompactSupport.intro' (hu.union hr) ((isClosed_tsupport u).union (isClosed_tsupport (u ∘ normalReflection e)))
  intro x hx
  have hx₁ : x ∉ tsupport u := fun h => hx (Or.inl h)
  have hx₂ : x ∉ tsupport (u ∘ normalReflection e) := fun h => hx (Or.inr h)
  have hu₁ := image_eq_zero_of_notMem_tsupport hx₁
  have hu₂ := image_eq_zero_of_notMem_tsupport hx₂
  simp only [Function.comp_apply] at hu₂
  simp [oddNormalExtension, hu₁, hu₂]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Glue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differentiability of actual functions glued along a level set. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasFDerivAt_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (x : E) (f' g' : E →L[ℝ] F) (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x)
    (hval : ∀ y, ℓ y = 0 → f y = g y) (hder : ℓ x = 0 → f' = g') :
    HasFDerivAt (levelGlue ℓ f g) (if 0 ≤ ℓ x then f' else g') x := by
  rcases lt_trichotomy 0 (ℓ x) with hx | hx | hx
  · rw [ite_eq_left hx.le]
    apply hf.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const hℓ).mem_nhds hx] with y hy
    exact ite_eq_left (le_of_lt hy)
  · have hx0 : ℓ x = 0 := hx.symm
    rw [ite_eq_left (by linarith)]
    have hp : HasFDerivWithinAt (levelGlue ℓ f g) f' {y | 0 ≤ ℓ y} x := by
      apply hf.hasFDerivWithinAt.congr'
      · intro y hy
        exact ite_eq_left hy
      · exact hx0.ge
    have hm : HasFDerivWithinAt (levelGlue ℓ f g) f' {y | ℓ y ≤ 0} x := by
      rw [hder hx0]
      apply hg.hasFDerivWithinAt.congr'
      · intro y hy
        by_cases hh : 0 ≤ ℓ y
        · exact (ite_eq_left hh).trans (hval y (le_antisymm hy hh))
        · exact ite_eq_right hh
      · exact hx0.le
    have hu : {y | 0 ≤ ℓ y} ∪ {y | ℓ y ≤ 0} = Set.univ := by
      ext y
      simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]
      exact le_total 0 (ℓ y)
    simpa only [hu, hasFDerivWithinAt_univ] using hp.union hm
  · rw [ite_eq_right (not_le.mpr hx)]
    apply hg.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt hℓ continuous_const).mem_nhds hx] with y hy
    exact ite_eq_right (not_le.mpr hy)

theorem contDiff_one_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y) :
    ContDiff ℝ 1 (levelGlue ℓ f g) := by
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g), ?_, ?_⟩
  · exact (hf.continuous_fderiv one_ne_zero).if_le (hg.continuous_fderiv one_ne_zero)
      continuous_const hℓ (fun x hx => hder x hx.symm)
  · intro x
    exact hasFDerivAt_levelGlue ℓ hℓ f g x _ _
      (hf.differentiable one_ne_zero x).hasFDerivAt
      (hg.differentiable one_ne_zero x).hasFDerivAt hval (hder x)

theorem fderiv_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y) (x : E) :
    fderiv ℝ (levelGlue ℓ f g) x = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) x :=
  (hasFDerivAt_levelGlue ℓ hℓ f g x _ _ (hf x).hasFDerivAt (hg x).hasFDerivAt
    hval (hder x)).fderiv

theorem contDiff_two_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y)
    (hsec : ∀ y, ℓ y = 0 → fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y) :
    ContDiff ℝ 2 (levelGlue ℓ f g) := by
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (levelGlue ℓ f g)
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨(contDiff_one_levelGlue ℓ hℓ f g (hf.of_le (by norm_num))
    (hg.of_le (by norm_num)) hval hder).differentiable one_ne_zero, ?_, ?_⟩
  · intro h
    norm_num at h
  · have he : fderiv ℝ (levelGlue ℓ f g) = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) :=
      funext (fderiv_levelGlue ℓ hℓ f g (hf.differentiable (by norm_num))
        (hg.differentiable (by norm_num)) hval hder)
    rw [he]
    exact contDiff_one_levelGlue ℓ hℓ _ _ (hf.fderiv_right (by norm_num))
      (hg.fderiv_right (by norm_num)) hder hsec

theorem second_fderiv_levelGlue (ℓ : E → ℝ) (hℓ : Continuous ℓ) (f g : E → F)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hval : ∀ y, ℓ y = 0 → f y = g y)
    (hder : ∀ y, ℓ y = 0 → fderiv ℝ f y = fderiv ℝ g y)
    (hsec : ∀ y, ℓ y = 0 → fderiv ℝ (fderiv ℝ f) y = fderiv ℝ (fderiv ℝ g) y)
    (x : E) : fderiv ℝ (fderiv ℝ (levelGlue ℓ f g)) x =
      levelGlue ℓ (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) x := by
  have he : fderiv ℝ (levelGlue ℓ f g) = levelGlue ℓ (fderiv ℝ f) (fderiv ℝ g) :=
    funext (fderiv_levelGlue ℓ hℓ f g (hf.differentiable (by norm_num))
      (hg.differentiable (by norm_num)) hval hder)
  rw [he]
  exact fderiv_levelGlue ℓ hℓ _ _ ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) hder hsec x

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Jets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exact boundary jets that make odd reflection twice differentiable. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem flat_boundary_hessian_zero (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (e x v w : E) (he : ‖e‖ = 1) (hx : inner ℝ e x = 0)
    (hv : inner ℝ e v = 0) (hw : inner ℝ e w = 0)
    (hzero : ∀ y, inner ℝ e y = 0 → u y = 0) :
    fderiv ℝ (fderiv ℝ u) x v w = 0 := by
  let ell : E →L[ℝ] ℝ := innerSL ℝ e
  have hell : ell ≠ 0 := by
    intro hh
    have hee := congrArg (fun L : E →L[ℝ] ℝ => L e) hh
    have hn : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    exact one_ne_zero (hn.symm.trans (by simpa [ell] using hee))
  have hl : ∀ᶠ y in 𝓝 x, ell y = ell x → u y = 0 := by
    filter_upwards [] with y hy
    exact hzero y (hy.trans hx)
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor
    (by simpa only [ell.hasFDerivAt.fderiv] using ell.hasStrictFDerivAt (x := x))
    (by simpa only [ell.hasFDerivAt.fderiv] using hell) (hu.differentiable (by norm_num) x) hl
  have hder : fderiv ℝ (ell : E → ℝ) = fun _ => ell := funext fun y => ell.hasFDerivAt.fderiv
  have hh := OAI.Analysis.PDE.Dirichlet.level_set_tangent_hessian (x := x) (v := v) (z := w) ell.contDiff hu
    (by simpa only [hder] using hell) hl ha
    (by rw [hder]; exact hv) (by rw [hder]; exact hw)
  simpa [hder] using hh

omit [FiniteDimensional ℝ E] in
theorem boundary_bilinear_reflection (e : E) (he : ‖e‖ = 1)
    (H : E →L[ℝ] E →L[ℝ] ℝ)
    (ht : ∀ v w, inner ℝ e v = 0 → inner ℝ e w = 0 → H v w = 0)
    (hn : H e e = 0) (v w : E) :
    H (normalReflection e v) (normalReflection e w) = -H v w := by
  have hp := ht (normalProjection e v) (normalProjection e w)
    (inner_normalProjection e v he) (inner_normalProjection e w he)
  simp only [normalProjection, map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, hn, mul_zero, sub_zero] at hp
  rw [normalReflection_apply e v he, normalReflection_apply e w he]
  simp only [map_sub, map_smul, sub_apply,
    smul_apply, smul_eq_mul, hn, mul_zero, sub_zero]
  nlinarith only [hp]

theorem boundary_first_reflection (u : E → ℝ) (hu : Differentiable ℝ u)
    (e x : E) (he : ‖e‖ = 1) (hx : inner ℝ e x = 0)
    (hzero : ∀ y, inner ℝ e y = 0 → u y = 0) (v : E) :
    fderiv ℝ u x (normalReflection e v) = -fderiv ℝ u x v := by
  have hf := OAI.Analysis.PDE.Elliptic.flat_boundary_fderiv_eq_normal (hu x) he hx (Filter.Eventually.of_forall hzero)
  rw [hf]
  change (fderiv ℝ u x e) * inner ℝ e (normalReflection e v) =
    -((fderiv ℝ u x e) * inner ℝ e v)
  rw [inner_normalReflection e v he]
  ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_C2Reflection
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Odd reflection is genuinely C² when the zero trace and normal second jet match. -/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem second_fderiv_neg_pullback (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (L : E →L[ℝ] E) (x v w : E) :
    fderiv ℝ (fderiv ℝ (fun y => -u (L y))) x v w =
      -fderiv ℝ (fderiv ℝ u) (L x) (L v) (L w) := by
  have hfun : fderiv ℝ (fun y => -u (L y)) = fun y => -fderiv ℝ (u ∘ L) y := by
    funext y
    exact fderiv_neg
  rw [hfun]
  change fderiv ℝ (-(fderiv ℝ (u ∘ L))) x v w = _
  rw [fderiv_neg]
  change -(fderiv ℝ (fderiv ℝ (u ∘ L)) x v w) = _
  rw [OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between u hu L x v w]

theorem oddNormalExtension_jet_matching (e : E) (he : ‖e‖ = 1)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, inner ℝ e x = 0 → u x = 0)
    (hnormal : ∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x e e = 0) :
    (∀ x, inner ℝ e x = 0 → u x = -u (normalReflection e x)) ∧
    (∀ x, inner ℝ e x = 0 → fderiv ℝ u x = fderiv ℝ (fun y => -u (normalReflection e y)) x) ∧
    (∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x =
      fderiv ℝ (fderiv ℝ (fun y => -u (normalReflection e y))) x) := by
  let R := normalReflection e
  let g := fun x => -u (R x)
  have hg : ContDiff ℝ 2 g := (hu.comp R.contDiff).neg
  have hd (x) : fderiv ℝ g x = -(fderiv ℝ u (R x)).comp R.toContinuousLinearEquiv.toContinuousLinearMap := by
    exact (((hu.differentiable (by norm_num) (R x)).hasFDerivAt.comp x
      R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).neg).fderiv
  have hv (x) (hx : inner ℝ e x = 0) : u x = g x := by
    dsimp only [g, R]
    rw [normalReflection_eq_self e x he hx, hzero x hx]
    simp
  have hfirst (x) (hx : inner ℝ e x = 0) : fderiv ℝ u x = fderiv ℝ g x := by
    rw [hd]
    ext v
    change fderiv ℝ u x v = -fderiv ℝ u (R x) (R v)
    rw [show R x = x from normalReflection_eq_self e x he hx]
    rw [boundary_first_reflection u (hu.differentiable (by norm_num)) e x he hx hzero v, neg_neg]
  have hsecond (x) (hx : inner ℝ e x = 0) :
      fderiv ℝ (fderiv ℝ u) x = fderiv ℝ (fderiv ℝ g) x := by
    ext v w
    have ht := second_fderiv_neg_pullback u hu R.toContinuousLinearEquiv.toContinuousLinearMap x v w
    change fderiv ℝ (fderiv ℝ g) x v w = _ at ht
    rw [ht]
    change fderiv ℝ (fderiv ℝ u) x v w = -fderiv ℝ (fderiv ℝ u) (R x) (R v) (R w)
    rw [show R x = x from normalReflection_eq_self e x he hx]
    rw [boundary_bilinear_reflection e he _
      (fun a b ha hb => flat_boundary_hessian_zero u hu e x a b he hx ha hb hzero)
      (hnormal x hx) v w, neg_neg]
  exact ⟨hv, hfirst, hsecond⟩

theorem contDiff_oddNormalExtension (e : E) (he : ‖e‖ = 1)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, inner ℝ e x = 0 → u x = 0)
    (hnormal : ∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x e e = 0) :
    ContDiff ℝ 2 (oddNormalExtension e u) := by
  obtain ⟨hv, hfirst, hsecond⟩ := oddNormalExtension_jet_matching e he u hu hzero hnormal
  exact contDiff_two_levelGlue (fun x => inner ℝ e x) (innerSL ℝ e).continuous u
    (fun x => -u (normalReflection e x)) hu (hu.comp (normalReflection e).contDiff).neg hv hfirst hsecond

theorem second_fderiv_oddNormalExtension (e : E) (he : ‖e‖ = 1)
    (u : E → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, inner ℝ e x = 0 → u x = 0)
    (hnormal : ∀ x, inner ℝ e x = 0 → fderiv ℝ (fderiv ℝ u) x e e = 0)
    (x v w : E) :
    fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) x v w =
      if 0 ≤ inner ℝ e x then fderiv ℝ (fderiv ℝ u) x v w
      else -fderiv ℝ (fderiv ℝ u) (normalReflection e x) (normalReflection e v) (normalReflection e w) := by
  obtain ⟨hv, hfirst, hsecond⟩ := oddNormalExtension_jet_matching e he u hu hzero hnormal
  have hh := second_fderiv_levelGlue (fun x => inner ℝ e x) (innerSL ℝ e).continuous u
    (fun x => -u (normalReflection e x)) hu (hu.comp (normalReflection e).contDiff).neg hv hfirst hsecond x
  change fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) x = _ at hh
  rw [hh]
  by_cases hx : 0 ≤ inner ℝ e x
  · simp [levelGlue, hx]
  · simp only [levelGlue, ite_eq_right hx]
    exact second_fderiv_neg_pullback u hu (normalReflection e).toContinuousLinearEquiv.toContinuousLinearMap x v w

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Laplacian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual reflected Poisson equation at a flat zero-Dirichlet boundary. -/

noncomputable section
open Set InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem normalReflection_coordinate {m : ℕ} (k j : Fin m) :
    normalReflection (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) =
      if j = k then -EuclideanSpace.single j 1 else EuclideanSpace.single j 1 := by
  rw [normalReflection_apply _ _ (by simp)]
  by_cases hj : j = k
  · subst j
    simp only []
    simp [two_smul]
  · simp [hj, Ne.symm hj, EuclideanSpace.inner_single_left]

theorem laplacian_eq_normal_boundary {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x k = 0 → u x = 0) (x : EuclideanSpace ℝ (Fin m)) (hx : x k = 0) :
    laplacian u x = fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := by
  rw [laplacian_coordinate]
  apply Finset.sum_eq_single k
  · intro j _ hj
    apply flat_boundary_hessian_zero u hu (EuclideanSpace.single k 1) x _ _ (by simp)
    · simpa [EuclideanSpace.inner_single_left] using hx
    · simp [EuclideanSpace.inner_single_left, Ne.symm hj]
    · simp [EuclideanSpace.inner_single_left, Ne.symm hj]
    · intro y hy
      exact hzero y (by simpa [EuclideanSpace.inner_single_left] using hy)
  · simp

theorem contDiff_odd_of_boundary_laplacian_zero {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x k = 0 → u x = 0)
    (hlap : ∀ x, x k = 0 → laplacian u x = 0) :
    ContDiff ℝ 2 (oddNormalExtension (EuclideanSpace.single k 1) u) := by
  apply contDiff_oddNormalExtension _ (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) u hu
  · intro x hx
    exact hzero x (by simpa [EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    have hx' : x k = 0 := by simpa [EuclideanSpace.inner_single_left] using hx
    rw [← laplacian_eq_normal_boundary k u hu hzero x hx']
    exact hlap x hx'

theorem laplacian_oddNormalExtension {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (hzero : ∀ x, x k = 0 → u x = 0)
    (hlap : ∀ x, x k = 0 → laplacian u x = 0) (x : EuclideanSpace ℝ (Fin m)) :
    laplacian (oddNormalExtension (EuclideanSpace.single k 1) u) x =
      oddNormalExtension (EuclideanSpace.single k 1) (laplacian u) x := by
  let e := EuclideanSpace.single k (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hz (x) (hx : inner ℝ e x = 0) : u x = 0 :=
    hzero x (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  have hn (x) (hx : inner ℝ e x = 0) : fderiv ℝ (fderiv ℝ u) x e e = 0 := by
    have hx' : x k = 0 := by simpa [e, EuclideanSpace.inner_single_left] using hx
    rw [← laplacian_eq_normal_boundary k u hu hzero x hx']
    exact hlap x hx'
  rw [laplacian_coordinate]
  change (∑ j : Fin m, fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) x
    (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) = oddNormalExtension e (laplacian u) x
  simp_rw [second_fderiv_oddNormalExtension e he u hu hz hn]
  by_cases hx : 0 ≤ inner ℝ e x
  · simp only [ite_eq_left hx, oddNormalExtension]
    rw [laplacian_coordinate]
  · simp only [ite_eq_right hx, oddNormalExtension]
    rw [laplacian_coordinate, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [e]
    rw [normalReflection_coordinate]
    by_cases hj : j = k <;> simp [hj]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_SchauderZero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The sharp flat-boundary Schauder estimate when the forcing has zero trace. -/

noncomputable section
open Set Metric InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem halfspace_schauder_zero_trace_forcing {m : ℕ} (hm : 3 ≤ m)
    (k : Fin m) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → HasCompactSupport u →
      (∀ x, x k = 0 → u x = 0) →
      (∀ x, x k = 0 → laplacian u x = 0) →
      ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * H * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := compact_schauder_estimate_C2 hm hα hα1
  refine ⟨2 * C, by positivity, ?_⟩
  intro u hu huc hz hl H hH hh x hx y hy
  let e := EuclideanSpace.single k (1 : ℝ)
  let U := oddNormalExtension e u
  have hU : ContDiff ℝ 2 U := contDiff_odd_of_boundary_laplacian_zero k u hu hz hl
  have hUc : HasCompactSupport U := hasCompactSupport_oddNormalExtension e u huc
  have hLap (a b : EuclideanSpace ℝ (Fin m)) :
      |laplacian U a - laplacian U b| ≤ (2 * H) * ‖a - b‖ ^ α := by
    change |laplacian (oddNormalExtension (EuclideanSpace.single k 1) u) a -
      laplacian (oddNormalExtension (EuclideanSpace.single k 1) u) b| ≤ _
    rw [laplacian_oddNormalExtension k u hu hz hl, laplacian_oddNormalExtension k u hu hz hl]
    apply oddNormalExtension_holder _ (by simp) _ hα.le hH
    · intro z hz'
      exact hl z (by simpa [EuclideanSpace.inner_single_left] using hz')
    · intro a ha b hb
      exact hh a (by simpa [EuclideanSpace.inner_single_left] using ha)
        b (by simpa [EuclideanSpace.inner_single_left] using hb)
  have hnormal (z) (hz' : inner ℝ e z = 0) : fderiv ℝ (fderiv ℝ u) z e e = 0 := by
    have heq : z k = 0 := by simpa [e, EuclideanSpace.inner_single_left] using hz'
    rw [← laplacian_eq_normal_boundary k u hu hz z heq]
    exact hl z heq
  have hzero (z) (hz' : inner ℝ e z = 0) : u z = 0 :=
    hz z (by simpa [e, EuclideanSpace.inner_single_left] using hz')
  have hsame (z) (hz' : 0 ≤ z k) : fderiv ℝ (fderiv ℝ U) z = fderiv ℝ (fderiv ℝ u) z := by
    ext v w
    change fderiv ℝ (fderiv ℝ (oddNormalExtension e u)) z v w = _
    rw [second_fderiv_oddNormalExtension e (by simp [e]) u hu hzero hnormal]
    simp [e, EuclideanSpace.inner_single_left, hz']
  have h := hb U hU hUc (2 * H) (by positivity) hLap y x
  rw [hsame x hx, hsame y hy] at h
  calc
    _ ≤ C * (2 * H) * ‖x - y‖ ^ α := h
    _ = (2 * C) * H * ‖x - y‖ ^ α := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Absorption
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Absorption of a small Hölder error without assuming an attained seminorm. -/

noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem geometric_holder_absorption {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E → F) (s : Set E) (α M H₀ : ℝ) (hM : 0 ≤ M) (hH₀ : 0 ≤ H₀)
    (h₀ : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ H₀ * ‖x - y‖ ^ α)
    (hstep : ∀ H, 0 ≤ H →
      (∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ (M + H / 2) * ‖x - y‖ ^ α) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ (2 * M) * ‖x - y‖ ^ α := by
  have hn (n : ℕ) : ∀ x ∈ s, ∀ y ∈ s,
      ‖f x - f y‖ ≤ (2 * M + (1 / 2 : ℝ) ^ n * H₀) * ‖x - y‖ ^ α := by
    induction n with
    | zero =>
      intro x hx y hy
      apply (h₀ x hx y hy).trans
      exact mul_le_mul_of_nonneg_right (by norm_num <;> linarith) (Real.rpow_nonneg (norm_nonneg _) _)
    | succ n ih =>
      have hh := hstep (2 * M + (1 / 2 : ℝ) ^ n * H₀) (by positivity) ih
      have he : M + (2 * M + (1 / 2 : ℝ) ^ n * H₀) / 2 =
          2 * M + (1 / 2 : ℝ) ^ (n + 1) * H₀ := by rw [pow_succ]; ring
      simpa only [he] using hh
  intro x hx y hy
  have ht : Tendsto (fun n : ℕ => (2 * M + (1 / 2 : ℝ) ^ n * H₀) * ‖x - y‖ ^ α)
      atTop (𝓝 ((2 * M) * ‖x - y‖ ^ α)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    simpa using (tendsto_const_nhds.add (hp.mul_const H₀)).mul_const (‖x - y‖ ^ α)
  exact ge_of_tendsto ht (Filter.Eventually.of_forall fun n => hn n x hx y hy)

end OAI.Analysis.PDE.Schauder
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

attribute [local instance] OAI.Analysis.PDE.Schauder.supportFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.supportFirstSpace
theorem halfspace_hessian_bound_of_support {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {R α H : ℝ} (hR : 0 ≤ R)
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hs : tsupport u ⊆ closedBall 0 R)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α)
    (x : EuclideanSpace ℝ (Fin m)) (hx : 0 ≤ x k) :
    ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ H * (2 * R + 1) ^ α := by
  have hzero (y : EuclideanSpace ℝ (Fin m)) (hy : R < ‖y‖) : fderiv ℝ (fderiv ℝ u) y = 0 := by
    apply hessian_zero_outside_support u y
    intro ht
    have hz : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs ht
    linarith
  by_cases hnx : ‖x‖ ≤ R
  · let z : EuclideanSpace ℝ (Fin m) := (R + 1) • EuclideanSpace.single k 1
    have hnz : ‖z‖ = R + 1 := by simp [z, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R + 1)]
    have hzk : 0 ≤ z k := by simp [z] <;> linarith
    have hHz : fderiv ℝ (fderiv ℝ u) z = 0 := hzero z (by rw [hnz]; linarith)
    have hdist : ‖x - z‖ ≤ 2 * R + 1 := (norm_sub_le x z).trans (by rw [hnz]; linarith)
    have hb := hh x hx z hzk
    rw [hHz, sub_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hα) hH)
  · rw [hzero x (lt_of_not_ge hnx)]
    rw [norm_zero]
    exact mul_nonneg hH (Real.rpow_nonneg (by linarith : 0 ≤ 2 * R + 1) α)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Perturbation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The coefficient error on a halfspace is controlled by the genuine Hessian. -/

noncomputable section
open Set Laplacian
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

theorem matrix_hessian_contraction_sub_le {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (H K : EuclideanHessian m) :
    |matrixHessianFunctional A H - matrixHessianFunctional B K| ≤
      (m : ℝ) * m * (‖A‖ * ‖H - K‖ + ‖A - B‖ * ‖K‖) := by
  have he : matrixHessianFunctional A H - matrixHessianFunctional B K =
      matrixHessianFunctional A (H - K) + matrixHessianFunctional (A - B) K := by
    change (matrixHessianFunctionalCLM m A) H - (matrixHessianFunctionalCLM m B) K =
      (matrixHessianFunctionalCLM m A) (H - K) + (matrixHessianFunctionalCLM m (A - B)) K
    simp only [map_sub, sub_apply]
    ring
  have h₁ : |matrixHessianFunctional A (H - K)| ≤ (m : ℝ) * m * ‖A‖ * ‖H - K‖ := by
    exact ((matrixHessianFunctional A).le_opNorm (H - K)).trans
      (mul_le_mul_of_nonneg_right (norm_matrixHessianFunctional_le A) (norm_nonneg _))
  have h₂ : |matrixHessianFunctional (A - B) K| ≤ (m : ℝ) * m * ‖A - B‖ * ‖K‖ := by
    exact ((matrixHessianFunctional (A - B)).le_opNorm K).trans
      (mul_le_mul_of_nonneg_right (norm_matrixHessianFunctional_le _) (norm_nonneg _))
  rw [he]
  calc
    _ ≤ |matrixHessianFunctional A (H - K)| + |matrixHessianFunctional (A - B) K| := abs_add_le _ _
    _ ≤ (m : ℝ) * m * ‖A‖ * ‖H - K‖ + (m : ℝ) * m * ‖A - B‖ * ‖K‖ := add_le_add h₁ h₂
    _ = _ := by ring

theorem laplacian_perturbation_holder_on {m : ℕ}
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (s : Set (EuclideanSpace ℝ (Fin m)))
    {α θ M H K F : ℝ} (hθ : 0 ≤ θ) (hM : 0 ≤ M) (_ : 0 ≤ H) (_ : 0 ≤ K)
    (hclose : ∀ x ∈ s, ‖B x‖ ≤ θ)
    (hB : ∀ x ∈ s, ∀ y ∈ s, ‖B x - B y‖ ≤ M * ‖x - y‖ ^ α)
    (hDu : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ K)
    (hHu : ∀ x ∈ s, ∀ y ∈ s,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α)
    (hLu : ∀ x ∈ s, ∀ y ∈ s,
      |nondivergenceOperator (fun z => 1 - B z) u x - nondivergenceOperator (fun z => 1 - B z) u y| ≤
        F * ‖x - y‖ ^ α) :
    ∀ x ∈ s, ∀ y ∈ s, |laplacian u x - laplacian u y| ≤
      (F + (m : ℝ) * m * (θ * H + M * K)) * ‖x - y‖ ^ α := by
  have he (x) : laplacian u x - nondivergenceOperator (fun z => 1 - B z) u x =
      matrixHessianFunctional (B x) (fderiv ℝ (fderiv ℝ u) x) := by
    rw [laplacian_sub_nondivergenceOperator, matrixHessianFunctional_apply]
    congr 1
    ext i
    congr 1
    ext j
    simp only [Matrix.sub_apply, Matrix.one_apply]
    ring
  intro x hx y hy
  have hb := matrix_hessian_contraction_sub_le (B x) (B y)
    (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y)
  have hprod₁ := mul_le_mul (hclose x hx) (hHu x hx y hy) (norm_nonneg _) hθ
  have hprod₂ := mul_le_mul (hB x hx y hy) (hDu y hy) (norm_nonneg _)
    (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _))
  have herr : |(laplacian u x - nondivergenceOperator (fun z => 1 - B z) u x) -
      (laplacian u y - nondivergenceOperator (fun z => 1 - B z) u y)| ≤
      (m : ℝ) * m * (θ * H + M * K) * ‖x - y‖ ^ α := by
    rw [he, he]
    apply hb.trans
    calc
      _ ≤ (m : ℝ) * m * (θ * (H * ‖x - y‖ ^ α) + (M * ‖x - y‖ ^ α) * K) :=
        mul_le_mul_of_nonneg_left (add_le_add hprod₁ hprod₂) (by positivity)
      _ = _ := by ring
  have hid : laplacian u x - laplacian u y =
      (nondivergenceOperator (fun z => 1 - B z) u x - nondivergenceOperator (fun z => 1 - B z) u y) +
      ((laplacian u x - nondivergenceOperator (fun z => 1 - B z) u x) -
        (laplacian u y - nondivergenceOperator (fun z => 1 - B z) u y)) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans ((add_le_add (hLu x hx y hy) herr).trans_eq (by ring))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_SmallCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! From the flat Poisson estimate to a genuinely uniform small-coefficient estimate. -/

noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

attribute [local instance] OAI.Analysis.PDE.Schauder.smallBoundaryFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.smallBoundarySecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.smallBoundarySecondSpace
theorem halfspace_small_coefficients {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 3 u)
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    {R α C θ M F : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hF : 0 ≤ F)
    (hs : tsupport u ⊆ closedBall 0 R)
    (hclose : ∀ x, 0 ≤ x k → ‖B x‖ ≤ θ)
    (hB : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → ‖B x - B y‖ ≤ M * ‖x - y‖ ^ α)
    (hLu : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      |nondivergenceOperator (fun z => 1 - B z) u x - nondivergenceOperator (fun z => 1 - B z) u y| ≤
        F * ‖x - y‖ ^ α)
    (hPoisson : ∀ K, 0 ≤ K →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |laplacian u x - laplacian u y| ≤ K * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * K * ‖x - y‖ ^ α)
    (hsmall : C * (m : ℝ) * m * (θ + M * (2 * R + 1) ^ α) ≤ 1 / 2) :
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * C * F * ‖x - y‖ ^ α := by
  have huc : HasCompactSupport u := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset
    (isClosed_tsupport u) hs
  have hHc : HasCompactSupport (fderiv ℝ (fderiv ℝ u)) := (huc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hHC1 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  obtain ⟨H₀, hH₀, _, hinit⟩ := compact_C1_holder _ hHC1 hHc hα hα1
  have hfinal := geometric_holder_absorption (fderiv ℝ (fderiv ℝ u)) {x | 0 ≤ x k}
    α (C * F) H₀ (mul_nonneg hC hF) hH₀.le (fun x _ y _ => hinit x y)
  have hstep : ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ (C * F + H / 2) * ‖x - y‖ ^ α := by
    intro H hH hh
    have hsup := halfspace_hessian_bound_of_support k u hR hα hH hs hh
    have hforce := laplacian_perturbation_holder_on B u {x | 0 ≤ x k}
      hθ hM hH (mul_nonneg hH (Real.rpow_nonneg (by linarith) _))
      hclose hB hsup hh hLu
    have hest := hPoisson (F + (m : ℝ) * m * (θ * H + M * (H * (2 * R + 1) ^ α)))
      (by positivity) hforce
    intro x hx y hy
    apply (hest x hx y hy).trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
    have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
    nlinarith only [hsmallH]
  intro x hx y hy
  simpa only [mul_assoc] using hfinal hstep x hx y hy

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_CutoffEstimate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Localizing the halfspace Poisson estimate before coefficient freezing.
The Poisson premise is an explicit intermediate input, separated from the
algebraic cutoff and perturbation steps. -/

noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem halfspace_cutoff_estimate_of_poisson {m : ℕ} (k : Fin m) {α R P : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hR : 0 ≤ R) (hP : 0 ≤ P)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hχR : tsupport χ ⊆ closedBall 0 R)
    (hPoisson : ∀ v : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 3 v →
      tsupport v ⊆ closedBall 0 R → (∀ x, x k = 0 → v x = 0) →
      ∀ H, 0 ≤ H →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k → |laplacian v x - laplacian v y| ≤ H * ‖x - y‖ ^ α) →
        ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ P * H * ‖x - y‖ ^ α)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (hsmall : P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 3 u)
    (hz : ∀ x, x k = 0 → u x = 0)
    (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hU : ∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x)
    (hV : ∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x)
    (heq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) :
    let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
    let G := cutoffJetForcing hα hα1 A χ hχ hχc F U V
    ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
        fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤ 2 * P * ‖G‖ * ‖x - y‖ ^ α := by
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  let G := cutoffJetForcing hα hα1 A χ hχ hχc F U V
  have hAval : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ) =
      (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) := by
    funext y
    rfl
  have hactual (x) (hx : 0 ≤ x k) :
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) (fun z => χ z * u z) x =
        OAI.Analysis.Normed.Function.Holder.HolderMap.value G x := by
    rw [← hAval]
    exact cutoffJetForcing_equation_at hα hα1 A χ u hχ hχc (hu.of_le (by norm_num)) F U V x
      (hU x hx) (hV x hx) (fun hne => by rw [hAval]; exact heq x hx hne)
  have hs : tsupport (fun z => χ z * u z) ⊆ closedBall 0 R :=
    tsupport_mul_subset_left.trans hχR
  apply halfspace_small_coefficients k (fun z => χ z * u z) (hχ.mul hu) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B)
    hR hα hα1 hP (norm_nonneg B) (norm_nonneg B) (norm_nonneg G) hs
  · intro x _
    exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le B x
  · intro x _ y _
    simpa only [dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le B x y
  · intro x hx y hy
    rw [hactual x hx, hactual y hy]
    simpa only [Real.norm_eq_abs, dist_eq_norm] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le G x y
  · exact hPoisson _ (hχ.mul hu) hs (fun x hx => by simp only [hz x hx, mul_zero])
  · nlinarith only [hsmall]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftFirst
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open _root_.MeasureTheory Set Metric Filter InnerProductSpace
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem regularizedBoundaryLift_quadratic {m : ℕ} {α : ℝ}
    (e : EuclideanSpace ℝ (Fin m)) (he : ‖e‖ = 1)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0)
    (y : EuclideanSpace ℝ (Fin m)) :
    |regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) y| ≤ ‖h‖ / 2 * ‖y - x‖ ^ 2 := by
  have hi : |inner ℝ e y| ≤ ‖y - x‖ := by
    simpa only [inner_sub_right, hx, sub_zero, he, one_mul] using
      abs_real_inner_le_norm e (y - x)
  have hi2 : (inner ℝ e y) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hh := mul_le_mul hi hi (abs_nonneg (inner ℝ e y)) (norm_nonneg (y - x))
    nlinarith [sq_abs (inner ℝ e y)]
  change |(inner ℝ e y) ^ 2 / 2 * regularizedTrace _ _ _| ≤ _
  rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
  calc
    _ ≤ ((inner ℝ e y) ^ 2 / 2) * ‖h‖ :=
      mul_le_mul_of_nonneg_left (norm_regularizedTrace_le h _ _)
        (div_nonneg (sq_nonneg _) (by norm_num))
    _ ≤ ‖h‖ / 2 * ‖y - x‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hi2 (norm_nonneg h)]

/-- The regularized lift has its prescribed zero first jet on the boundary,
despite the datum being only Hölder continuous. -/
theorem hasFDerivAt_regularizedBoundaryLift_boundary {m : ℕ} {α : ℝ}
    (e : EuclideanSpace ℝ (Fin m)) (he : ‖e‖ = 1)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    {x : EuclideanSpace ℝ (Fin m)} (hx : inner ℝ e x = 0) :
    HasFDerivAt (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))
      (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) x := by
  apply hasFDerivAt_of_holder_remainder _ _ _ (α := 1) (C := ‖h‖ / 2) (by norm_num)
  filter_upwards with y
  simpa only [regularizedBoundaryLift_zero e _ hx, sub_zero, zero_apply,
    Real.norm_eq_abs, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using
    regularizedBoundaryLift_quadratic e he h hx y

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftRaw
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem fderiv_fderiv_regularizedBoundaryLift_boundary (hα : 0 < α)
    (e : E) (he : ‖e‖ = 1) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x : E)
    (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value h x • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  obtain ⟨a, ha, hb⟩ := exists_boundaryLiftRegularization hα.le e he h
  have hℓ : ‖innerSL ℝ e‖ ≤ 1 := by rw [innerSL_apply_norm, he]
  rw [← boundaryLiftRegularization_value_eq e h a ha, a.fderiv_fderiv_value hℓ hα]
  change liftSecondJet (innerSL ℝ e) a.s a.D a.DD x = _
  rw [liftSecondJet_boundary _ _ _ _ hx]
  have hs := eq_boundary_of_scale_error (innerSL ℝ e) a.s a.b hα a.error hx
  rw [hs, hb]
  simp only [normalProjection, hx, zero_smul, sub_zero]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftBounded
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α R : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.boundedLiftOpen
theorem boundaryLiftCLM_value (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x : E) :
    OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLiftCLM hα hαone e he hR h) x = compactBoundaryLift e R h x :=
  boundaryLift_value hα hαone e he hR h x

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_LiftJets
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

theorem compactBoundaryLift_zero (e : E) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α)
    (x : E) (hx : inner ℝ e x = 0) : compactBoundaryLift e R h x = 0 := by
  simp only [compactBoundaryLift, regularizedBoundaryLift_zero e _ hx, mul_zero]

theorem fderiv_compactBoundaryLift_zero (e : E) (he : ‖e‖ = 1) (R : ℝ)
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x : E) (hx : inner ℝ e x = 0) :
    fderiv ℝ (compactBoundaryLift e R h) x = 0 := by
  have hf := hasFDerivAt_regularizedBoundaryLift_boundary e he h hx
  have hp := ((contDiff_radialCutoff R).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x).hasFDerivAt.mul hf
  change fderiv ℝ (radialCutoff R * regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h)) x = 0
  simpa only [regularizedBoundaryLift_zero e _ hx, zero_smul, smul_zero, add_zero] using hp.fderiv

theorem hessian_compactBoundaryLift_boundary (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) (R : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α)
    (x : E) (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x =
      (radialCutoff R x * OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  have hf := (hasFDerivAt_regularizedBoundaryLift_boundary e he h hx).fderiv
  have hh := OAI.Analysis.PDE.Nonlinear.cutoff_hessian (radialCutoff R)
    (regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h))
    ((contDiff_radialCutoff R).of_le (by norm_num))
    (contDiff_regularizedBoundaryLift hα hαone e he h) x
  change fderiv ℝ (fderiv ℝ (fun y ↦ radialCutoff R y *
    regularizedBoundaryLift e (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) y)) x = _
  rw [hh, fderiv_fderiv_regularizedBoundaryLift_boundary hα e he h x hx]
  ext v w
  simp [OAI.Analysis.PDE.Nonlinear.cutoffCommutator, regularizedBoundaryLift_zero e _ hx, hf,
    smul_eq_mul, mul_assoc]

theorem hessian_compactBoundaryLift_supported_boundary (hα : 0 < α) (hαone : α < 1)
    (e : E) (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α)
    (hs : ∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0)
    (x : E) (hx : inner ℝ e x = 0) :
    fderiv ℝ (fderiv ℝ (compactBoundaryLift e R h)) x =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value h x • (innerSL ℝ e).smulRight (innerSL ℝ e) := by
  rw [hessian_compactBoundaryLift_boundary hα hαone e he R h x hx]
  by_cases hxr : ‖x‖ ≤ R
  · rw [radialCutoff_one hR hxr, one_mul]
  · rw [hs x (lt_of_not_ge hxr), mul_zero]

theorem laplacian_compactBoundaryLift_boundary (hα : 0 < α) (hαone : α < 1)
    (k : Fin m) {R : ℝ} (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α)
    (hs : ∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0)
    (x : E) (hx : x k = 0) :
    laplacian (compactBoundaryLift (EuclideanSpace.single k 1) R h) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x := by
  have hinner : inner ℝ (EuclideanSpace.single k 1) x = 0 := by
    simpa [EuclideanSpace.inner_single_left] using hx
  rw [laplacian_eq_normal_boundary k _
    (contDiff_compactBoundaryLift hα hαone _ (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) R h)
    (fun y hy ↦ compactBoundaryLift_zero _ R h y (by simpa [EuclideanSpace.inner_single_left] using hy)) x hx]
  rw [hessian_compactBoundaryLift_supported_boundary hα hαone _ (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) hR h hs x hinner]
  simp [ContinuousLinearMap.smulRight_apply]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Boundary_Jet_Lift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α R : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- A genuine compactly supported C²,α normal-jet lift of Hölder boundary data.
Its value and full gradient vanish at the boundary, and its normal-normal
second derivative (equivalently, its Laplacian there) is the prescribed datum. -/
theorem exists_boundary_jet_lift (k : Fin m) (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0) →
      ∃ W : GlobalC2Holder m α,
        ‖W‖ ≤ C * ‖h‖ ∧ HasCompactSupport (OAI.Analysis.Normed.Function.Holder.fullValue W) ∧
        (∀ x, 2 * R ≤ ‖x‖ → OAI.Analysis.Normed.Function.Holder.fullValue W x = 0) ∧
        (∀ x, x k = 0 → OAI.Analysis.Normed.Function.Holder.fullValue W x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ (OAI.Analysis.Normed.Function.Holder.fullValue W) x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.fullValue W)) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) ∧
        (∀ x, x k = 0 → laplacian (OAI.Analysis.Normed.Function.Holder.fullValue W) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) := by
  let e : E := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by simp [e]
  let T := boundaryLiftCLM hα hαone e he hR
  refine ⟨‖T‖ + 1, by positivity, ?_⟩
  intro h hs
  have hvalue : OAI.Analysis.Normed.Function.Holder.fullValue (T h) = compactBoundaryLift e R h := by
    funext x
    exact boundaryLiftCLM_value hα hαone e he hR h x
  refine ⟨T h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (T.le_opNorm h).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
  · rw [hvalue]
    exact hasCompactSupport_compactBoundaryLift e hR h
  · intro x hx
    rw [hvalue]
    simp only [compactBoundaryLift, radialCutoff_zero hR hx, zero_mul]
  · intro x hx
    rw [hvalue]
    exact compactBoundaryLift_zero e R h x (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    rw [hvalue]
    exact fderiv_compactBoundaryLift_zero e he R h x
      (by simpa [e, EuclideanSpace.inner_single_left] using hx)
  · intro x hx
    rw [hvalue, hessian_compactBoundaryLift_supported_boundary hα hαone e he hR h hs x
      (by simpa [e, EuclideanSpace.inner_single_left] using hx)]
    simp [e, ContinuousLinearMap.smulRight_apply]
  · intro x hx
    rw [hvalue]
    exact laplacian_compactBoundaryLift_boundary hα hαone k hR h hs x hx

attribute [local instance] OAI.Analysis.PDE.Schauder.liftFinalFirstSpace
theorem exists_boundary_jet_lift_function (k : Fin m) (hα : 0 < α) (hαone : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ h : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value h x = 0) →
      ∃ W : E → ℝ,
        ContDiff ℝ 2 W ∧ HasCompactSupport W ∧
        (∀ x, x k = 0 → W x = 0) ∧
        (∀ x, x k = 0 → fderiv ℝ W x = 0) ∧
        (∀ x, x k = 0 → laplacian W x = OAI.Analysis.Normed.Function.Holder.HolderMap.value h x) ∧
        (∀ x y, ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤
          (C * ‖h‖) * ‖x - y‖ ^ α) := by
  obtain ⟨C, hC, hlift⟩ := exists_boundary_jet_lift k hα hαone hR
  refine ⟨C, hC, ?_⟩
  intro h hs
  obtain ⟨W, hnorm, hc, _, hzero, hfirst, _, hlap⟩ := hlift h hs
  refine ⟨OAI.Analysis.Normed.Function.Holder.fullValue W, OAI.Analysis.Normed.Function.Holder.contDiff_fullValue W, hc, hzero, hfirst, hlap, ?_⟩
  intro x y
  exact (OAI.Analysis.Normed.Function.Holder.fullValue_second_holder W x y).trans (by
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right hnorm (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_EvenExtension
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Even reflection is a norm-preserving fold onto the closed halfspace. -/

noncomputable section
open Set InnerProductSpace
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem normalFold_nonneg (e x : E) (he : ‖e‖ = 1) : 0 ≤ inner ℝ e (normalFold e x) := by
  by_cases hx : 0 ≤ inner ℝ e x
  · simp [normalFold, hx]
  · simp only [normalFold, ite_eq_right hx, inner_normalReflection e x he]
    linarith

omit [FiniteDimensional ℝ E] in
theorem norm_normalFold (e x : E) : ‖normalFold e x‖ = ‖x‖ := by
  by_cases hx : 0 ≤ inner ℝ e x <;> simp [normalFold, hx]

omit [FiniteDimensional ℝ E] in
theorem norm_sub_normalReflection_le (e x y : E) (he : ‖e‖ = 1)
    (hx : 0 ≤ inner ℝ e x) (hy : inner ℝ e y ≤ 0) :
    ‖x - normalReflection e y‖ ≤ ‖x - y‖ := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have heq : ‖x - normalReflection e y‖ ^ 2 = ‖x - y‖ ^ 2 + 4 * inner ℝ e x * inner ℝ e y := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, normalReflection_apply e y he]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hee,
      real_inner_comm x e, real_inner_comm y e]
    ring
  have hp := mul_nonpos_of_nonneg_of_nonpos hx hy
  nlinarith [norm_nonneg (x - normalReflection e y), norm_nonneg (x - y)]

omit [FiniteDimensional ℝ E] in
theorem normalFold_norm_sub_le (e x y : E) (he : ‖e‖ = 1) :
    ‖normalFold e x - normalFold e y‖ ≤ ‖x - y‖ := by
  by_cases hx : 0 ≤ inner ℝ e x <;> by_cases hy : 0 ≤ inner ℝ e y
  · simp [normalFold, hx, hy]
  · simpa only [normalFold, ite_eq_left hx, ite_eq_right hy] using
      norm_sub_normalReflection_le e x y he hx (le_of_lt (lt_of_not_ge hy))
  · simpa only [normalFold, ite_eq_right hx, ite_eq_left hy, norm_sub_rev] using
      norm_sub_normalReflection_le e y x he hy (le_of_lt (lt_of_not_ge hx))
  · simp only [normalFold, ite_eq_right hx, ite_eq_right hy, ← map_sub, (normalReflection e).norm_map, le_refl]

omit [FiniteDimensional ℝ E] in
theorem normalFold_lipschitz (e : E) (he : ‖e‖ = 1) : LipschitzWith 1 (normalFold e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using normalFold_norm_sub_le e x y he

omit [FiniteDimensional ℝ E] in
theorem evenNormalExtension_holder (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x y : E) :
    |f (normalFold e x) - f (normalFold e y)| ≤ H * ‖x - y‖ ^ α := by
  exact (hh _ (normalFold_nonneg e x he) _ (normalFold_nonneg e y he)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (normalFold_norm_sub_le e x y he) hα) hH)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_EvenHolder
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A compactly supported halfspace Hölder datum has a global extension with an
explicit norm bound. The exponent and the Hölder constant are preserved. -/

noncomputable section
open Set Metric InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem evenNormalExtension_norm_le (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    {R α H : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) (x : E) :
    ‖f (normalFold e x)‖ ≤ H * (2 * R + 1) ^ α := by
  by_cases hx : R < ‖x‖
  · rw [hs _ (by simpa only [norm_normalFold] using hx), norm_zero]
    positivity
  have hxR : ‖normalFold e x‖ ≤ R := by simpa only [norm_normalFold] using le_of_not_gt hx
  let z := (R + 1) • e
  have hnz : ‖z‖ = R + 1 := by
    simp only [z, norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_nonneg (by linarith : 0 ≤ R + 1)]
  have hz : 0 ≤ inner ℝ e z := by
    simp only [z, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one]
    linarith
  have hzero : f z = 0 := hs z (by rw [hnz]; linarith)
  have hd : ‖normalFold e x - z‖ ≤ 2 * R + 1 :=
    (norm_sub_le _ _).trans (by rw [hnz]; linarith)
  have h := hh _ (normalFold_nonneg e x he) z hz
  rw [hzero, sub_zero, ← Real.norm_eq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd hα) hH)

omit [FiniteDimensional ℝ E] in
theorem exists_halfspace_holder_extension (e : E) (he : ‖e‖ = 1) (f : E → ℝ)
    (hf : Continuous f) {R α H : ℝ} (hR : 0 ≤ R) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hs : ∀ x, R < ‖x‖ → f x = 0)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      |f x - f y| ≤ H * ‖x - y‖ ^ α) :
    ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
      (∀ x, 0 ≤ inner ℝ e x → OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = f x) ∧
      (∀ x, R < ‖x‖ → OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = 0) ∧
      ‖F‖ ≤ (1 + (2 * R + 1) ^ α) * H := by
  let U := H * (2 * R + 1) ^ α
  have hU : 0 ≤ U := mul_nonneg hH (Real.rpow_nonneg (by linarith) _)
  have hsup : ∀ x, ‖f (normalFold e x)‖ ≤ U :=
    evenNormalExtension_norm_le e he f hR hα hH hs hh
  let V : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (normalFold e x)) (hf.comp (normalFold_lipschitz e he).continuous) U hsup
  have hV : ∀ x y, ‖V x - V y‖ ≤ H * (dist x y) ^ α := by
    intro x y
    simpa only [V, BoundedContinuousFunction.coe_ofNormedAddCommGroup, Real.norm_eq_abs,
      dist_eq_norm] using evenNormalExtension_holder e he f hα hH hh x y
  let F := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα V hV
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x hx
    change f (normalFold e x) = f x
    simp only [normalFold, ite_eq_left hx]
  · intro x hx
    change f (normalFold e x) = 0
    exact hs _ (by simpa only [norm_normalFold] using hx)
  · have hnV : ‖V‖ ≤ U :=
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hU hsup
    calc
      ‖F‖ ≤ max ‖V‖ H := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα V hH hV
      _ ≤ max U H := max_le_max hnV le_rfl
      _ ≤ U + H := max_le (le_add_of_nonneg_right hH) (le_add_of_nonneg_left hU)
      _ = (1 + (2 * R + 1) ^ α) * H := by dsimp [U] <;> ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_SchauderLift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Reduction of the full flat-boundary estimate to an actual boundary jet lifting. -/

noncomputable section
open Set Metric InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

theorem laplacian_holder_of_hessian_holder {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {α H : ℝ}
    (x y : EuclideanSpace ℝ (Fin m))
    (hh : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) :
    |laplacian u x - laplacian u y| ≤ (m : ℝ) * H * ‖x - y‖ ^ α := by
  simp only [laplacian_coordinate, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin m, |fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) -
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, H * ‖x - y‖ ^ α := by
      apply Finset.sum_le_sum
      intro i _
      exact (euclidean_bilinear_entry_le_norm
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) i i).trans hh
    _ = _ := by simp <;> ring

theorem halfspace_schauder_from_lift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u W : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 W → HasCompactSupport u → HasCompactSupport W →
      (∀ x, x k = 0 → u x = 0) → (∀ x, x k = 0 → W x = 0) →
      (∀ x, x k = 0 → laplacian W x = laplacian u x) →
      ∀ H L, 0 ≤ H → 0 ≤ L →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤ L * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          (C * (H + m * L) + L) * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := halfspace_schauder_zero_trace_forcing hm k hα hα1
  refine ⟨C, hC, ?_⟩
  intro u W hu hW huc hWc hzero hWzero hmatch H L hH hL hHolder hWHolder x hx y hy
  let v := fun z => u z - W z
  have hv : ContDiff ℝ 2 v := hu.sub hW
  have hvc : HasCompactSupport v := huc.sub hWc
  have hlap (z) : laplacian v z = laplacian u z - laplacian W z :=
    hu.contDiffAt.laplacian_sub hW.contDiffAt
  have hz (z) (hz' : z k = 0) : v z = 0 := by simp [v, hzero z hz', hWzero z hz']
  have hlz (z) (hz' : z k = 0) : laplacian v z = 0 := by rw [hlap, hmatch z hz', sub_self]
  have hforce (a) (ha : 0 ≤ a k) (b) (hb' : 0 ≤ b k) :
      |laplacian v a - laplacian v b| ≤ (H + m * L) * ‖a - b‖ ^ α := by
    rw [hlap, hlap]
    calc
      _ = |(laplacian u a - laplacian u b) - (laplacian W a - laplacian W b)| := by congr 1; ring
      _ ≤ |laplacian u a - laplacian u b| + |laplacian W a - laplacian W b| := abs_sub _ _
      _ ≤ H * ‖a - b‖ ^ α + (m : ℝ) * L * ‖a - b‖ ^ α :=
        add_le_add (hHolder a ha b hb') (laplacian_holder_of_hessian_holder W a b (hWHolder a ha b hb'))
      _ = _ := by ring
  have hvHolder := hb v hv hvc hz hlz (H + m * L) (by positivity) hforce x hx y hy
  have heq : fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y =
      (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y) +
      (fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y) := by
    rw [second_fderiv_sub u W hu hW, second_fderiv_sub u W hu hW]
    abel
  rw [heq]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ +
        ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ := by
      simpa only using! norm_add_le
        (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y)
        (fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y)
    _ ≤ C * (H + m * L) * ‖x - y‖ ^ α + L * ‖x - y‖ ^ α :=
      add_le_add hvHolder (hWHolder x hx y hy)
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_Poisson
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The sharp, unconditional flat-boundary Poisson estimate. The forcing need
not vanish on the boundary: its actual Hölder trace is lifted first. -/

noncomputable section
open Set Metric InnerProductSpace Laplacian
namespace OAI.Analysis.PDE.Schauder

theorem laplacian_zero_outside_support {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (x) (hx : x ∉ tsupport u) :
    laplacian u x = 0 := by
  simp only [laplacian_coordinate, hessian_zero_outside_support u x hx,
    zero_apply, Finset.sum_const_zero]

theorem halfspace_poisson_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ C > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → tsupport u ⊆ closedBall 0 R →
      (∀ x, x k = 0 → u x = 0) →
      ∀ H, 0 ≤ H →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * H * ‖x - y‖ ^ α := by
  obtain ⟨C₀, hC₀, hbase⟩ := halfspace_schauder_from_lift hm k hα hα1
  obtain ⟨C₁, hC₁, hlift⟩ := exists_boundary_jet_lift_function k hα hα1 hR
  let B := C₁ * (1 + (2 * R + 1) ^ α)
  have hB : 0 < B := by dsimp [B] <;> positivity
  refine ⟨C₀ * (1 + m * B) + B, by positivity, ?_⟩
  intro u hu hs hz H hH hh
  have huc : HasCompactSupport u :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).of_isClosed_subset (isClosed_tsupport u) hs
  have hsLap (x) (hx : R < ‖x‖) : laplacian u x = 0 := by
    apply laplacian_zero_outside_support u x
    intro hxs
    have : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hs hxs
    linarith
  obtain ⟨F, hF, hFs, hFn⟩ := exists_halfspace_holder_extension
    (EuclideanSpace.single k 1) (by simp) (laplacian u)
    (continuous_laplacian_of_two u hu) hR.le hα.le hH hsLap (by
      intro x hx y hy
      exact hh x (by simpa [EuclideanSpace.inner_single_left] using hx)
        y (by simpa [EuclideanSpace.inner_single_left] using hy))
  obtain ⟨W, hW, hWc, hWz, _, hWlap, hWh⟩ := hlift F hFs
  have hbound : C₁ * ‖F‖ ≤ B * H := by
    exact (mul_le_mul_of_nonneg_left hFn hC₁.le).trans_eq (by dsimp [B] <;> ring)
  have hWmatch (x) (hx : x k = 0) : laplacian W x = laplacian u x := by
    rw [hWlap x hx]
    exact hF x (by simp [EuclideanSpace.inner_single_left, hx])
  have hWH (x) (_hx : 0 ≤ x k) (y) (_hy : 0 ≤ y k) :
      ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤ (B * H) * ‖x-y‖ ^ α :=
    (hWh x y).trans (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (norm_nonneg _) _))
  intro x hx y hy
  have hb := hbase u W hu hW huc hWc hz hWz hWmatch H (B * H) hH (by positivity)
    hh hWH x hx y hy
  exact hb.trans_eq (by ring)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_CutoffSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Unconditional localized flat-boundary Schauder estimates for small
Hölder perturbations of the Laplacian. -/

noncomputable section
open Set Metric Laplacian
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem halfspace_cutoff_schauder {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : EuclideanSpace ℝ (Fin m) → ℝ)
      (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
      (∀ x, x k = 0 → u x = 0) →
      ∀ (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) →
      (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
      let G := cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤ 2 * P * ‖G‖ * ‖x - y‖ ^ α := by
  obtain ⟨P, hP, hPoisson⟩ := halfspace_poisson_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR B hsmall u hu hz F U V hU hV heq
  exact halfspace_cutoff_estimate_of_poisson k hα.le hα1.le hR.le hP.le χ hχ hχc hχR
    (fun v hv hs hz => hPoisson v (hv.of_le (by norm_num)) hs hz)
    B hsmall u hu hz F U V hU hV heq

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_HolderExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Bounded Hölder extension of vector-valued halfspace data by normal folding. -/

noncomputable section
open Set InnerProductSpace
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ E] in
theorem normalFold_holder (e : E) (he : ‖e‖ = 1) (f : E → F)
    {α H : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) (x y : E) :
    ‖f (normalFold e x) - f (normalFold e y)‖ ≤ H * ‖x - y‖ ^ α := by
  exact (hh _ (normalFold_nonneg e x he) _ (normalFold_nonneg e y he)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (normalFold_norm_sub_le e x y he) hα) hH)

omit [FiniteDimensional ℝ E] in
theorem exists_bounded_halfspace_holder_extension (e : E) (he : ‖e‖ = 1) (f : E → F)
    (hf : Continuous f) {α H M : ℝ} (hα : 0 ≤ α) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hbound : ∀ x, 0 ≤ inner ℝ e x → ‖f x‖ ≤ M)
    (hh : ∀ x, 0 ≤ inner ℝ e x → ∀ y, 0 ≤ inner ℝ e y →
      ‖f x - f y‖ ≤ H * ‖x - y‖ ^ α) :
    ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x, 0 ≤ inner ℝ e x → OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = f x) ∧
      ‖A‖ ≤ max M H := by
  have hsup : ∀ x, ‖f (normalFold e x)‖ ≤ M := fun x => hbound _ (normalFold_nonneg e x he)
  let V : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (normalFold e x)) (hf.comp (normalFold_lipschitz e he).continuous) M hsup
  have hV : ∀ x y, ‖V x - V y‖ ≤ H * (dist x y) ^ α := by
    intro x y
    simpa only [V, BoundedContinuousFunction.coe_ofNormedAddCommGroup, dist_eq_norm]
      using normalFold_holder e he f hα hH hh x y
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα V hV, ?_, ?_⟩
  · intro x hx
    change f (normalFold e x) = f x
    simp only [normalFold, ite_eq_left hx]
  · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα V hH hV).trans
      (max_le_max (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hM hsup) le_rfl)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_HalfspaceJetExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set InnerProductSpace
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Coordinate form of the norm-controlled folding extension. -/
theorem exists_coordinate_halfspace_holder_extension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : Fin m) (f : E → F) (hf : Continuous f) {H M : ℝ}
    (hα : 0 ≤ α) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hbound : ∀ x, 0 ≤ x k → ‖f x‖ ≤ M)
    (hh : ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
      ‖f x - f y‖ ≤ H * ‖x-y‖ ^ α) :
    ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap E F α,
      (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = f x) ∧ ‖A‖ ≤ max M H := by
  have hn : ‖(EuclideanSpace.single k 1 : E)‖ = 1 := by simp
  obtain ⟨A, hA, hnorm⟩ := exists_bounded_halfspace_holder_extension
    (EuclideanSpace.single k 1) hn f hf hα hH hM
    (by simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hbound)
    (by simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hh)
  refine ⟨A, ?_, hnorm⟩
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hA

attribute [local instance] OAI.Analysis.PDE.Schauder.jetExtensionFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.jetExtensionFirstSpace
/-- The actual lower jets on a halfspace have global Hölder extensions with
arbitrarily small dependence on the top-order seminorm. Their behavior on
the opposite halfspace is constructed, not assumed. -/
theorem halfspace_lower_jet_holder_extensions (k : Fin m)
    (hα : 0 < α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : E → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α),
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖U‖ ≤ ε * H + B * M ∧ ‖V‖ ≤ ε * H + B * M := by
  obtain ⟨B₀, hB₀, hinterp⟩ := halfspace_lower_jet_interpolation k hα hα1 hε
  refine ⟨B₀ + 1, by positivity, ?_⟩
  intro u hu huc H M hH hM hbound hh
  obtain ⟨_, hgrad, hvalue, hfirst⟩ := hinterp u hu huc H M hH hM hbound hh
  let D := ε * H + B₀ * M
  have hD : 0 ≤ D := by dsimp [D] <;> positivity
  obtain ⟨U, hU, hUn⟩ := exists_coordinate_halfspace_holder_extension k u hu.continuous
    hα.le hD hM (by simpa only [Real.norm_eq_abs] using hbound)
    (by simpa only [Real.norm_eq_abs] using hvalue)
  obtain ⟨V, hV, hVn⟩ := exists_coordinate_halfspace_holder_extension k (fderiv ℝ u)
    (hu.continuous_fderiv (by norm_num)) hα.le hD hD hgrad hfirst
  have hDle : D ≤ ε * H + (B₀ + 1) * M := by dsimp [D] <;> nlinarith
  have hMle : M ≤ ε * H + (B₀ + 1) * M := by
    nlinarith [mul_nonneg hε.le hH, mul_nonneg hB₀.le hM]
  exact ⟨U, V, hU, hV, hUn.trans (max_le hMle hDle),
    hVn.trans (by simpa only [max_self] using hDle)⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_CutoffInterpolation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.cutoffInterpFirstGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.cutoffInterpFirstSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.cutoffInterpMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.cutoffInterpMatrixSpace
/-- The lower-order cutoff errors are infinitesimal relative to the top
Hölder seminorm. The constant is uniform over a bounded set of coefficients,
and the lower-jet extensions are constructed from the actual solution. -/
theorem halfspace_cutoff_forcing_interpolation (k : Fin m)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (χ : E → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    {N ε : ℝ} (hN : 0 ≤ N) (hε : 0 < ε) :
    ∃ D > 0, ∀ (u : E → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α), ‖A‖ ≤ N →
      ∀ F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α,
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α),
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧
        (∀ x, 0 ≤ x k → OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖cutoffJetForcing hα.le hα1 A χ hχ hχc F U V‖ ≤
          ε * H + D * (‖F‖ + M) := by
  obtain ⟨C, hC, hforce⟩ := cutoffJetForcing_uniform_bound hα.le hα1 χ hχ hχc
  let δ := ε / (2 * C * (N + 1))
  have hδ : 0 < δ := by dsimp [δ] <;> positivity
  obtain ⟨B, hB, hext⟩ := halfspace_lower_jet_holder_extensions k hα hα1 hδ
  let D := C + 2 * C * N * B + 1
  have hD : 0 < D := by dsimp [D] <;> positivity
  have hscale : 2 * C * (N + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  have hsmall : 2 * C * N * δ ≤ ε := by
    have ht := mul_le_mul_of_nonneg_left (show N ≤ N + 1 by linarith)
      (show 0 ≤ 2 * C * δ by positivity)
    nlinarith only [ht, hscale]
  refine ⟨D, hD, ?_⟩
  intro u hu huc H M hH hM hbound hh A hA F
  obtain ⟨U, V, hU, hV, hUn, hVn⟩ := hext u hu huc H M hH hM hbound hh
  refine ⟨U, V, hU, hV, ?_⟩
  have hsum : ‖U‖ + ‖V‖ ≤ 2 * (δ * H + B * M) := by linarith
  have hnonneg : 0 ≤ 2 * (δ * H + B * M) := by positivity
  have hproduct : ‖A‖ * (‖U‖ + ‖V‖) ≤ N * (2 * (δ * H + B * M)) :=
    mul_le_mul hA hsum (by positivity) hN
  have hbase := (hforce A F U V).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖F‖) hproduct) hC.le)
  have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
  have hCF : C * ‖F‖ ≤ D * ‖F‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg F)
    dsimp [D]
    have ht : 0 ≤ 2 * C * N * B := by positivity
    linarith
  have hBM : (2 * C * N * B) * M ≤ D * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    dsimp [D]
    linarith
  nlinarith only [hbase, hsmallH, hCF, hBM]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_LocalCutoffSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.localCutoffMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.localCutoffMatrixSpace
/-- A local boundary estimate with an arbitrarily small top-order error.
No extensions of the solution jets or auxiliary forcing bounds are assumed. -/
theorem halfspace_localized_hessian_interpolation (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : E → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ u : E → ℝ, ContDiff ℝ 3 u → HasCompactSupport u →
      (∀ x, x k = 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_cutoff_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hinterp⟩ := halfspace_cutoff_forcing_interpolation k hα hα1.le
    χ hχ hχc hN (div_pos hε (show 0 < 2 * P by positivity))
  refine ⟨2 * P * D, by positivity, ?_⟩
  intro B hsmall hBN u hu huc hz F H M hH hM hbound hh heq
  let A := OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B
  obtain ⟨U, V, hU, hV, hG⟩ := hinterp u (hu.of_le (by norm_num)) huc H M
    hH hM hbound hh A hBN F
  have hloc := hlocal χ hχ hχc hχR B hsmall u hu hz F U V hU hV heq
  intro x hx y hy
  have hmul := mul_le_mul_of_nonneg_left hG (show 0 ≤ 2 * P by positivity)
  have hscale : 2 * P * (ε / (2 * P) * H + D * (‖F‖ + M)) =
      ε * H + (2 * P * D) * (‖F‖ + M) := by
    field_simp

  rw [hscale] at hmul
  exact (hloc x hx y hy).trans
    (mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg (norm_nonneg _) _))

/-- A larger cutoff leaves all derivatives unchanged where the smaller
cutoff is supported. This is the germ needed for nested localization. -/
theorem nested_cutoff_germ {χ η u : E → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1)
    {x : E} (hx : χ x ≠ 0) : (fun y => η y * u y) =ᶠ[𝓝 x] u := by
  have hx' : x ∈ tsupport χ := subset_closure hx
  filter_upwards [hη x hx'] with y hy
  simp only [hy, one_mul]

theorem nested_cutoff_product {χ η u : E → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) :
    (fun x => χ x * (η x * u x)) = (fun x => χ x * u x) := by
  funext x
  by_cases hx : χ x = 0
  · simp only [hx, zero_mul]
  · rw [(nested_cutoff_germ hη hx).eq_of_nhds]

theorem nested_cutoff_operator {χ η u : E → ℝ}
    (hη : ∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1)
    (A : E → Matrix (Fin m) (Fin m) ℝ) {x : E} (hx : χ x ≠ 0) :
    nondivergenceOperator A (fun y => η y * u y) x = nondivergenceOperator A u x := by
  have h := ((nested_cutoff_germ (u := u) hη hx).fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simp only [nondivergenceOperator, h]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_NestedCutoffSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.nestedCutoffMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.nestedCutoffMatrixSpace
/-- Nested localization: the equation and boundary condition are needed
only where the cutoffs live, and the top-order error uses the larger
cutoff. No bound on the solution outside that larger support is needed. -/
theorem halfspace_nested_cutoff_schauder (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : E → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N ε : ℝ, 0 ≤ N → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ η : E → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, 0 ≤ x k → |η x| ≤ 1) →
      ∀ u : E → ℝ, ContDiff ℝ 3 u →
      (∀ x, x k = 0 → η x ≠ 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_localized_hessian_interpolation hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N ε hN hε
  obtain ⟨D, hD, hDlocal⟩ := hlocal χ hχ hχc hχR N ε hN hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN η hη hηc hηone hηbound u hu hz F H M hH hM hbound hh heq
  have hwzero : ∀ x, x k = 0 → η x * u x = 0 := by
    intro x hx
    by_cases hn : η x = 0
    · simp only [hn, zero_mul]
    · simp only [hz x hx hn, mul_zero]
  have hwbound : ∀ x, 0 ≤ x k → |η x * u x| ≤ M := by
    intro x hx
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x hx) (hbound x (subset_closure hn) hx)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  have hweq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y)
        (fun z => η z * u z) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x := by
    intro x hx hn
    rw [nested_cutoff_operator hηone _ hn]
    exact heq x hx hn
  have hout := hDlocal B hsmall hBN (fun z => η z * u z) (hη.mul hu)
    hηc.mul_right hwzero F H M hH hM hwbound hh hweq
  simpa only [nested_cutoff_product hηone] using hout

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_DriftCutoffSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin m)

attribute [local instance] OAI.Analysis.PDE.Schauder.driftCutoffMatrixGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.driftCutoffMatrixSpace
/-- The nested boundary estimate absorbs a uniformly bounded Hölder drift.
The constant is chosen before the drift and solution, and no derivatives
of the drift are required. This is the first-order term created by a
nonlinear boundary chart. -/
theorem halfspace_nested_cutoff_schauder_with_drift (hm : 3 ≤ m) (k : Fin m)
    {R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    ∃ P > 0, ∀ (χ : E → ℝ) (_ : ContDiff ℝ 3 χ) (_ : HasCompactSupport χ),
      tsupport χ ⊆ closedBall 0 R →
      ∀ N Nb ε : ℝ, 0 ≤ N → 0 ≤ Nb → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (2 * R + 1) ^ α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α, ‖b‖ ≤ Nb →
      ∀ η : E → ℝ, ContDiff ℝ 3 η → HasCompactSupport η →
      (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) →
      (∀ x, 0 ≤ x k → |η x| ≤ 1) →
      ∀ u : E → ℝ, ContDiff ℝ 3 u →
      (∀ x, x k = 0 → η x ≠ 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x ∈ tsupport η, 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => η z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => η z * u z)) y‖ ≤ H * ‖x-y‖ ^ α) →
      (∀ x, 0 ≤ x k → χ x ≠ 0 →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => χ z * u z)) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖ ^ α := by
  obtain ⟨P, hP, hlocal⟩ := halfspace_nested_cutoff_schauder hm k hα hα1 hR
  refine ⟨P, hP, ?_⟩
  intro χ hχ hχc hχR N Nb ε hN hNb hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal χ hχ hχc hχR N (ε / 2) hN (by positivity)
  let δ := ε / (2 * D₀ * (2 * Nb + 1))
  have hδ : 0 < δ := by dsimp only [δ] <;> positivity
  obtain ⟨K, hK, hinterp⟩ := halfspace_lower_jet_holder_extensions k hα hα1.le hδ
  let D := D₀ * (2 * Nb * K + 1)
  have hD : 0 < D := by dsimp only [D] <;> positivity
  have hDge : D₀ ≤ D := by
    dsimp only [D]
    nlinarith [mul_nonneg hNb hK.le]
  have hscaled : D₀ * (2 * Nb) * δ ≤ ε / 2 := by
    calc
      _ ≤ D₀ * (2 * Nb + 1) * δ := by gcongr; linarith
      _ = ε / 2 := by
        dsimp only [δ]
        field_simp

  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN b hbn η hη hηc hηone hηbound u hu hz F H M hH hM hbound hh heq
  have hwbound : ∀ x, 0 ≤ x k → |η x * u x| ≤ M := by
    intro x hx
    by_cases hn : η x = 0
    · simpa only [hn, zero_mul, abs_zero] using hM
    · rw [abs_mul]
      exact (mul_le_mul (hηbound x hx) (hbound x (subset_closure hn) hx)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  obtain ⟨U, V, _, hV, _, hVnorm⟩ := hinterp (fun z => η z * u z)
    ((hη.mul hu).of_le (by norm_num)) hηc.mul_right H M hH hM hwbound hh
  let F' := F + OAI.Analysis.Normed.Function.Holder.HolderMap.action hα.le V b
  have hF' : ‖F'‖ ≤ ‖F‖ + 2 * Nb * (δ * H + K * M) := by
    calc
      _ ≤ ‖F‖ + ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα.le V b‖ := norm_add_le _ _
      _ ≤ ‖F‖ + 2 * ‖V‖ * ‖b‖ :=
        add_le_add (le_refl ‖F‖) (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα.le V b)
      _ ≤ ‖F‖ + 2 * (δ * H + K * M) * Nb := by gcongr
      _ = _ := by ring
  have hF'eq : ∀ x, 0 ≤ x k → χ x ≠ 0 →
      nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x := by
    intro x hx hn
    change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + OAI.Analysis.Normed.Function.Holder.HolderMap.value V x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)
    rw [hV x hx, (nested_cutoff_germ (u := u) hηone hn).fderiv_eq (𝕜 := ℝ)]
    exact heq x hx hn
  have hout := hestimate B hsmall hBN η hη hηc hηone hηbound u hu hz
    F' H M hH hM hbound hh hF'eq
  have hbudget : ε / 2 * H + D₀ * (‖F'‖ + M) ≤ ε * H + D * (‖F‖ + M) := by
    calc
      _ ≤ ε / 2 * H + D₀ * (‖F‖ + 2 * Nb * (δ * H + K * M) + M) := by gcongr
      _ = (ε / 2 + D₀ * (2 * Nb) * δ) * H + D₀ * ‖F‖ + D * M := by
        dsimp only [D]
        ring
      _ ≤ ε * H + D * ‖F‖ + D * M := by gcongr; linarith
      _ = _ := by ring
  intro x hx y hy
  exact (hout x hx y hy).trans
    (mul_le_mul_of_nonneg_right hbudget (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_RadialDriftSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

private theorem boundary_nested_radial_cutoff_data {m : ℕ} :
    let E := EuclideanSpace ℝ (Fin m)
    let χ : E → ℝ := radialCutoff (1/8)
    let η : E → ℝ := radialCutoff (1/2)
    ContDiff ℝ 3 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ closedBall 0 1 ∧
    ContDiff ℝ 3 η ∧ HasCompactSupport η ∧ tsupport η ⊆ closedBall 0 1 ∧
    (∀ x ∈ tsupport χ, η =ᶠ[𝓝 x] fun _ => 1) := by
  let E := EuclideanSpace ℝ (Fin m)
  let χ : E → ℝ := radialCutoff (1/8)
  let η : E → ℝ := radialCutoff (1/2)
  have hχ : ContDiff ℝ 3 χ := (contDiff_radialCutoff _).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hχc : HasCompactSupport χ := hasCompactSupport_radialCutoff (by norm_num)
  have hχquarter : tsupport χ ⊆ closedBall 0 (1/4) := by
    simpa only [show (2 : ℝ)*(1/8) = 1/4 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/8) (by norm_num))
  have hχR : tsupport χ ⊆ closedBall 0 1 := hχquarter.trans (closedBall_subset_closedBall (by norm_num))
  have hη : ContDiff ℝ 3 η := (contDiff_radialCutoff _).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hηc : HasCompactSupport η := hasCompactSupport_radialCutoff (by norm_num)
  have hηR : tsupport η ⊆ closedBall 0 1 := by
    simpa only [show (2 : ℝ)*(1/2) = 1 by norm_num] using
      (tsupport_radialCutoff_subset (E := E) (r := 1/2) (by norm_num))
  have hηone (x) (hx : x ∈ tsupport χ) : η =ᶠ[𝓝 x] fun _ => 1 := by
    have hxq : ‖x‖ ≤ 1/4 := by simpa only [mem_closedBall, dist_zero_right] using hχquarter hx
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 (1/2) := isOpen_ball.mem_nhds (by
      simpa only [mem_ball, dist_zero_right] using (show ‖x‖ < (1/2 : ℝ) by linarith))
    filter_upwards [hb] with y hy
    exact radialCutoff_one (by norm_num) (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy))
  exact ⟨hχ, hχc, hχR, hη, hηc, hηR, hηone⟩


theorem halfspace_radial_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ P > 0, ∀ N Nb ε : ℝ, 0 ≤ N → 0 ≤ Nb → 0 < ε → ∃ D > 0,
      ∀ B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      P * (m : ℝ) * m * ‖B‖ * (1 + (3 : ℝ)^α) ≤ 1 / 2 →
      ‖OAI.Analysis.Normed.Function.Holder.HolderMap.constant (1 : Matrix (Fin m) (Fin m) ℝ) - B‖ ≤ N →
      ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
      ‖b‖ ≤ Nb →
      ∀ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 3 u →
      (∀ x, ‖x‖ ≤ 1 → x k = 0 → u x = 0) →
      ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
      (∀ x, ‖x‖ ≤ 1 → 0 ≤ x k → |u x| ≤ M) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u z)) x -
          fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u z)) y‖ ≤ H * ‖x-y‖^α) →
      (∀ x, ‖x‖ ≤ 1 → 0 ≤ x k →
        nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
      ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ∀ y ∈ ball 0 (1/8), 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  let χ : E → ℝ := radialCutoff (1/8)
  let η : E → ℝ := radialCutoff (1/2)
  obtain ⟨hχ, hχc, hχR, hη, hηc, hηR, hηone⟩ := boundary_nested_radial_cutoff_data (m := m)
  obtain ⟨P, hP, hlocal⟩ := halfspace_nested_cutoff_schauder_with_drift hm k hα hα1 (show (0 : ℝ) < 1 by norm_num)
  refine ⟨P, hP, ?_⟩
  intro N Nb ε hN hNb hε
  obtain ⟨D, hD, hestimate⟩ := hlocal χ hχ hχc hχR N Nb ε hN hNb hε
  refine ⟨D, hD, ?_⟩
  intro B hsmall hBN b hbn u hu hz F H M hH hM hbound hh heq
  have hout := hestimate B (by simpa only [show (2 : ℝ)*1+1 = 3 by norm_num] using hsmall)
    hBN b hbn η hη hηc hηone
    (fun x _ => by rw [abs_of_nonneg (radialCutoff_nonneg _ _)]; exact radialCutoff_le_one _ _)
    u hu (by
      intro x hx hn
      exact hz x (by simpa only [mem_closedBall, dist_zero_right] using hηR (subset_closure hn)) hx)
    F H M hH hM (by
      intro x hx hxk
      exact hbound x (by simpa only [mem_closedBall, dist_zero_right] using hηR hx) hxk)
    hh (by
      intro x hx hn
      exact heq x (by simpa only [mem_closedBall, dist_zero_right] using hχR (subset_closure hn)) hx)
  intro x hx hxk y hy hyk
  have hxnorm : ‖x‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hx
  have hynorm : ‖y‖ < 1/8 := by simpa only [mem_ball, dist_zero_right] using hy
  have hxy := hout x hxk y hyk
  rw [hessian_radialCutoff_mul_eq u (by norm_num) x hxnorm,
    hessian_radialCutoff_mul_eq u (by norm_num) y hynorm] at hxy
  exact hxy

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Dirichlet_BoundaryDriftSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Uniform flat-boundary estimates including a Hölder drift. The drift
is transported by the actual affine normalization and absorbed by lower-jet
interpolation. Constants are uniform over bounded coefficient families. -/

noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem uniform_boundary_local_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N Nb ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hNb : 0 ≤ Nb) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c * z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
        ‖b‖ ≤ Nb →
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        (∀ x ∈ ball x₀ ρ, x k = 0 → u x = 0) →
        ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨P, hP, hlocal⟩ := halfspace_radial_schauder_with_drift hm k hα hα1
  let ρ' := min 1 (ρ / (Real.sqrt Λ + 1))
  have hρ' : 0 < ρ' := lt_min zero_lt_one (div_pos hρ (by positivity))
  obtain ⟨r, hr, hrρ, hfrozen⟩ := exists_uniform_boundary_frozen_data
    hα hα1 hell hΛ hN hP.le hρ'
  have hrone : r ≤ 1 := (hrρ.trans_le (min_le_left _ _)).le
  have hrnear : r < ρ / (Real.sqrt Λ + 1) := hrρ.trans_le (min_le_right _ _)
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J] <;> positivity
  let K := J^2 * J^α
  have hK : 0 ≤ K := by dsimp only [K] <;> positivity
  let δ := (1/8) / (J + 1)
  have hδ : 0 < δ := div_pos (by norm_num) (by positivity)
  let I : OAI.Analysis.Normed.Function.Holder.HolderMap E (Matrix (Fin m) (Fin m) ℝ) α := OAI.Analysis.Normed.Function.Holder.HolderMap.constant 1
  let Q := 1 + (Real.sqrt Λ)^α
  have hQ : 0 < Q := by dsimp only [Q] <;> positivity
  let Nb' := r^2 * J * Q * Nb
  have hNb' : 0 ≤ Nb' := by dsimp only [Nb'] <;> positivity
  refine ⟨r, hr, hrone, hrnear, δ, hδ, ?_⟩
  intro ε hε
  let ε' := ε / (K + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal (‖I‖ + 1) Nb' ε' (by positivity) hNb' hε'
  let D := (K + 1) * D₀ * (Q + 1)
  have hD : 0 < D := by dsimp only [D] <;> positivity
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hx₀ hA hlower hupper
  obtain ⟨d⟩ := hfrozen A hAn x₀ k hA hlower hupper
  refine ⟨d.L, ⟨d.c, d.c_pos, d.normal⟩, d.norm_L, d.norm_inv, ?_⟩
  intro b hbn u hu hz F H M hH hM hbound heq hh
  let T := scaledLinearEquiv d.L hr.ne'
  let v := fun x : E => u (x₀ + d.L (r • x))
  have hT (x : E) : T x = d.L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTnorm : ‖T.toContinuousLinearMap‖ ≤ Real.sqrt Λ :=
    (norm_scaledLinearEquiv_le d.L hr d.norm_L).trans (by nlinarith [Real.sqrt_nonneg Λ])
  have hTinv : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le d.L hr d.norm_inv
  have hv : ContDiff ℝ 3 v := hu.comp (contDiff_const.add (d.L.contDiff.comp (contDiff_id.const_smul r)))
  have hcoord (x : E) : (x₀ + d.L (r • x)) k = (r*d.c)*x k :=
    scaled_boundary_affine_coordinate k d.L x₀ hx₀ d.normal x
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + d.L (r • x) ∈ ball x₀ ρ :=
    scaled_boundary_affine_mem_ball d.L x₀ hr (Real.sqrt_nonneg Λ) d.norm_L hrnear x hx
  let F' := (r^2) • holderLinearAffinePullback hα.le F x₀ T.toContinuousLinearMap
  have hFval (x : E) : OAI.Analysis.Normed.Function.Holder.HolderMap.value F' x = r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + d.L (r • x)) := by
    change r^2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (x₀ + T x) = _
    rw [hT]
  have hFn : ‖F'‖ ≤ Q * ‖F‖ :=
    norm_scaled_affine_forcing_le hα.le hr.le hrone (Real.sqrt_nonneg Λ)
      F x₀ T.toContinuousLinearMap hTnorm
  let b' := affineDriftHolder hα.le b x₀ T (r^2)
  have hbn' : ‖b'‖ ≤ Nb' :=
    norm_scaled_affine_drift_le hα.le (Real.sqrt_nonneg Λ) hJ hNb
      b hbn x₀ T hTnorm hTinv
  have hb := hestimate d.B d.small_B
    ((norm_sub_le I d.B).trans (by linarith [d.norm_B])) b' hbn'
    v hv (by
      intro x hxR hx
      exact hz _ (hnear x hxR) (by rw [hcoord, hx, mul_zero]))
    F' H M hH hM (by
      intro x hxR hxk
      exact hbound _ (hnear x hxR) (by rw [hcoord]; exact mul_nonneg (mul_nonneg hr.le d.c_pos.le) hxk)) hh (by
      intro x hxR hx
      have hbval := affineDriftHolder_derivative hα.le b u (hu.differentiable (by norm_num)) x₀ T (r^2) x
      have hbval' : fderiv ℝ v x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b' x) =
          r^2 * fderiv ℝ u (x₀ + d.L (r • x)) (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + d.L (r • x))) := by
        simpa only [v, b', hT] using hbval
      rw [d.equation u (hu.of_le (by norm_num)) x hxR, hFval, hbval',
        heq _ (hnear x hxR) (by rw [hcoord]; exact mul_nonneg (mul_nonneg hr.le d.c_pos.le) hx)]
      ring)
  have hsmall : ∀ x ∈ ball 0 (1/8), 0 ≤ x k → ∀ y ∈ ball 0 (1/8), 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) x - fderiv ℝ (fderiv ℝ (fun z => u (x₀ + T z))) y‖ ≤
        (ε' * H + D₀ * (‖F'‖ + M)) * ‖x-y‖^α := by
    simpa only [v, hT] using hb
  have hback := halfspace_hessian_holder_of_affine k u (hu.of_le (by norm_num)) T x₀ hx₀
    (show (0 : ℝ) < 1/8 by norm_num) hα.le (by positivity : 0 ≤ ε' * H + D₀ * (‖F'‖ + M))
    hJ hTinv (mul_pos hr d.c_pos) (by
      intro x
      rw [hT, d.normal]
      change d.c * (r * x k) = (r * d.c) * x k
      ring) hsmall
  intro x hx hxk y hy hyk
  apply (hback x hx hxk y hy hyk).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
  change K * (ε' * H + D₀ * (‖F'‖ + M)) ≤ ε * H + D * (‖F‖ + M)
  exact schauder_pullback_constant_bound hK hQ.le hD₀.le hε.le hH hM
    (norm_nonneg F) hFn


end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Boundary_DriftJet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

theorem uniform_boundary_local_jet_schauder_with_drift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N Nb ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hNb : 0 ≤ Nb) (hρ : 0 < ρ) :
    ∃ (r : ℝ), r > 0 ∧ r ≤ 1 ∧ r < ρ / (Real.sqrt Λ + 1) ∧ ∃ δ > 0, ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖^2 ≤
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x)) →
      (∀ x : EuclideanSpace ℝ (Fin m),
        inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) x) ≤ Λ * ‖x‖^2) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c * z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) α,
        ‖b‖ ≤ Nb →
        ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u →
        (∀ x ∈ ball x₀ ρ, x k = 0 → u x = 0) →
        ∀ (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) H M, 0 ≤ H → 0 ≤ M →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → |u x| ≤ M) →
        (∀ x ∈ ball x₀ ρ, 0 ≤ x k → nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + fderiv ℝ u x (OAI.Analysis.Normed.Function.Holder.HolderMap.value b x)) →
        (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => radialCutoff (1/2) z * u (x₀ + L (r • z)))) y‖ ≤ H * ‖x-y‖^α) →
        (∀ x ∈ ball x₀ δ, 0 ≤ x k →
          |u x| ≤ M ∧ ‖fderiv ℝ u x‖ ≤ ε*H+D*(‖F‖+M) ∧
            ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+D*(‖F‖+M)) ∧
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (ε * H + D * (‖F‖ + M)) * ‖x-y‖^α := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨r, hr, hrone, hrnear, δ, hδ, hlocal⟩ :=
    uniform_boundary_local_schauder_with_drift hm k hα hα1 hell hΛ hN hNb hρ
  let J := r⁻¹ * (Real.sqrt ell)⁻¹
  have hJ : 0 ≤ J := by dsimp only [J] <;> positivity
  let δ' := min δ ((1/4)/(J+1))
  have hδ' : 0 < δ' := lt_min hδ (div_pos (by norm_num) (by positivity))
  refine ⟨r, hr, hrone, hrnear, δ', hδ', ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hestimate⟩ := hlocal ε hε
  obtain ⟨D₁, hD₁, hlowerjet⟩ := affine_halfspace_local_lower_jets k hα hα1.le hJ hε
  let D := D₀ + D₁ + 1
  have hD : 0 < D := by dsimp only [D] <;> positivity
  have hD₀D : D₀ ≤ D := by dsimp only [D] <;> linarith
  have hD₁D : D₁ ≤ D := by dsimp only [D] <;> linarith
  refine ⟨D, hD, ?_⟩
  intro A hAn x₀ hx₀ hA hlower hupper
  obtain ⟨L, ⟨c, hc, hnormal⟩, hL, hLi, hLestimate⟩ :=
    hestimate A hAn x₀ hx₀ hA hlower hupper
  refine ⟨L, ⟨c, hc, hnormal⟩, hL, hLi, ?_⟩
  intro b hbn u hu hz F H M hH hM hbound heq hh
  have hhess := hLestimate b hbn u hu hz F H M hH hM hbound heq hh
  let T := scaledLinearEquiv L hr.ne'
  have hT (x : E) : T x = L (r • x) := scaledLinearEquiv_apply _ _ x
  have hTi : ‖T.symm.toContinuousLinearMap‖ ≤ J := norm_scaledLinearEquiv_inv_le L hr hLi
  have hTnormal (x : E) : T x k = (r*c)*x k := by
    rw [hT, hnormal]
    change c*(r*x k) = (r*c)*x k
    ring
  have hcoord (x : E) : (x₀ + T x) k = (r*c)*x k := by
    simp only [PiLp.add_apply, hx₀, zero_add, hTnormal]
  have hnear (x : E) (hx : ‖x‖ ≤ 1) : x₀ + T x ∈ ball x₀ ρ := by
    rw [hT]
    exact scaled_boundary_affine_mem_ball L x₀ hr (Real.sqrt_nonneg Λ) hL hrnear x hx
  have houterbound : ∀ z, 0 ≤ z k → |radialCutoff (1/2) z * u (x₀ + T z)| ≤ M := by
    intro z hzk
    by_cases hzR : ‖z‖ ≤ 1
    · have hvb := hbound _ (hnear z hzR) (by
        rw [hcoord]
        exact mul_nonneg (mul_nonneg hr.le hc.le) hzk)
      rw [abs_mul, abs_of_nonneg (radialCutoff_nonneg _ _)]
      exact (mul_le_mul_of_nonneg_right (radialCutoff_le_one _ _) (abs_nonneg _)).trans
        (by simpa using hvb)
    · have hz0 : radialCutoff (1/2) z = 0 :=
        radialCutoff_zero (by norm_num) (by linarith [not_le.mp hzR])
      rw [hz0, zero_mul, abs_zero]
      exact hM
  have hjets := hlowerjet T hTi (r*c) (mul_pos hr hc) hTnormal x₀ hx₀
    u (hu.of_le (by norm_num)) H M hH hM houterbound (by simpa only [hT] using hh)
  constructor
  · intro x hx hxk
    have hx' : x ∈ ball x₀ ((1/4)/(J+1)) :=
      (ball_subset_ball (min_le_right _ _)) hx
    obtain ⟨hvalue, hfirst, hsecond⟩ := hjets x hx' hxk
    have hmore : D₁*M ≤ D*(‖F‖+M) :=
      (mul_le_mul_of_nonneg_right hD₁D hM).trans
        (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg F]) hD.le)
    exact ⟨hvalue, hfirst.trans (by linarith), hsecond.trans (by linarith)⟩
  · intro x hx hxk y hy hyk
    have hx' : x ∈ ball x₀ δ := (ball_subset_ball (min_le_left _ _)) hx
    have hy' : y ∈ ball x₀ δ := (ball_subset_ball (min_le_left _ _)) hy
    apply (hhess x hx' hxk y hy' hyk).trans
    gcongr

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_Third_LocalSchauder
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine local third-order boundary estimate. Tangential second-derivative
Schauder estimates and the normal differentiated equation control the entire
third derivative, with an arbitrarily small outer-cutoff error. -/

noncomputable section
open Set Metric InnerProductSpace
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet

attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdLocalFirstGroup
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdLocalFirstSpace
attribute [local instance] OAI.Analysis.PDE.Elliptic.thirdLocalSecondSpace
theorem uniform_boundary_third_schauder_oai {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α ell Λ N μ ρ : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hell : 0 < ell) (hΛ : 0 ≤ Λ) (hN : 0 ≤ N) (hμ : 0 < μ) (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r < ρ/(Real.sqrt Λ+1) ∧ ∃ δ > 0,
      ∀ ε > 0, ∃ D > 0,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ x₀ : EuclideanSpace ℝ (Fin m), x₀ k = 0 →
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef →
      (∀ v : EuclideanSpace ℝ (Fin m), ell*‖v‖^2 ≤
        inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) v)) →
      (∀ v : EuclideanSpace ℝ (Fin m),
        inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀) v) ≤ Λ*‖v‖^2) →
      (∀ x ∈ ball x₀ ρ, 0 ≤ x k → μ ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value A x k k) →
      ∃ L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
        (∃ c > 0, ∀ z, L z k = c*z k) ∧
        ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
        ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
        ∀ u : EuclideanSpace ℝ (Fin m) → ℝ, ContDiff ℝ 4 u →
        (∀ i, i ≠ k → ∀ x ∈ ball x₀ ρ, x k = 0 →
          OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x = 0) →
        ∀ F : Fin m → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
        ∀ H M Q, 0 ≤ H → 0 ≤ M → 0 ≤ Q → (∀ i, ‖F i‖ ≤ Q) →
        (∀ i, i ≠ k → ∀ x ∈ ball x₀ ρ, 0 ≤ x k →
          |OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) x| ≤ M) →
        (∀ i, ∀ x ∈ ball x₀ ρ, 0 < x k →
          OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A)
            (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x) →
        (∀ i, i ≠ k → ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
              OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (x₀+L (r • z)))) x -
            fderiv ℝ (fderiv ℝ (fun z => OAI.Analysis.PDE.Schauder.radialCutoff (1/2) z *
              OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1) (x₀+L (r • z)))) y‖ ≤
                H*‖x-y‖^α) →
        (∀ x ∈ ball x₀ δ, 0 ≤ x k →
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ ε*H+D*(Q+M)) ∧
        ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
          ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
            fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤ (ε*H+D*(Q+M))*‖x-y‖^α := by
  classical
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨C, hC, hthird⟩ := exists_local_third_holder (m := m) hα.le hμ hN
  obtain ⟨r, hr, hrone, hrnear, δ₀, hδ₀, hlocal⟩ :=
    OAI.Analysis.PDE.Schauder.uniform_boundary_local_jet_schauder_with_drift hm k hα hα1 hell hΛ hN
      (Nb := 0) le_rfl hρ
  let δ := min δ₀ ρ
  have hδ : 0 < δ := lt_min hδ₀ hρ
  refine ⟨r, hr, hrone, hrnear, δ, hδ, ?_⟩
  intro ε hε
  obtain ⟨D₀, hD₀, hlocal⟩ := hlocal (ε/C) (div_pos hε hC)
  refine ⟨C*(D₀+1), mul_pos hC (by linarith), ?_⟩
  intro A hAn x₀ hx₀ hA hlo hhi hdiag
  obtain ⟨L, hLn, hL, hLi, hlocal⟩ := hlocal A hAn x₀ hx₀ hA hlo hhi
  refine ⟨L, hLn, hL, hLi, ?_⟩
  intro u hu hz F H M Q hH hM hQ hFn hb he hcut
  let w (i : Fin m) := OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)
  have hw (i) : ContDiff ℝ 3 (w i) :=
    OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 3) (by norm_num) _
  have heclosed (i) : ∀ x ∈ ball x₀ ρ, 0 ≤ x k →
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (w i) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x :=
    equation_on_nonnegative_coordinate_patch k isOpen_ball
      (continuous_nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A).continuous
        ((hw i).of_le (by norm_num))) (OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i)).continuous (he i)
  let J := ε/C*H+D₀*(Q+M)
  have hJ : 0 ≤ J := by dsimp only [J] <;> positivity
  have htangent (i) (hi : i ≠ k) :
      (∀ x ∈ ball x₀ δ, 0 ≤ x k → ‖fderiv ℝ (fderiv ℝ (w i)) x‖ ≤ J) ∧
      ∀ x ∈ ball x₀ δ, 0 ≤ x k → ∀ y ∈ ball x₀ δ, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ (w i)) x-fderiv ℝ (fderiv ℝ (w i)) y‖ ≤ J*‖x-y‖^α := by
    obtain ⟨hj, hh⟩ := hlocal 0 (by simp) (w i) (hw i) (hz i hi)
      (F i) H M hH hM (hb i hi) (by
        intro x hx hxk
        change OAI.Analysis.PDE.Schauder.nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) (w i) x =
          OAI.Analysis.Normed.Function.Holder.HolderMap.value (F i) x + fderiv ℝ (w i) x 0
        simpa only [map_zero, add_zero] using heclosed i x hx hxk) (hcut i hi)
    have hmore : ε/C*H+D₀*(‖F i‖+M) ≤ J := by
      dsimp only [J]
      gcongr
      exact hFn i
    constructor
    · intro x hx hxk
      exact (hj x ((ball_subset_ball (min_le_left _ _)) hx) hxk).2.2.trans hmore
    · intro x hx hxk y hy hyk
      exact (hh x ((ball_subset_ball (min_le_left _ _)) hx) hxk
        y ((ball_subset_ball (min_le_left _ _)) hy) hyk).trans
        (mul_le_mul_of_nonneg_right hmore (Real.rpow_nonneg (norm_nonneg _) _))
  let S : Set E := ball x₀ δ ∩ {x | 0 ≤ x k}
  have hSc (x : S) : (x : E) ∈ ball x₀ ρ :=
    (ball_subset_ball (min_le_right _ _)) x.property.1
  obtain ⟨T, hT, hTn⟩ := hthird S u (hu.of_le (by norm_num)) k A hAn (F k)
    J Q hJ hQ (hFn k)
    (fun i hi x => (htangent i hi).1 x x.property.1 x.property.2)
    (by
      intro i hi x y
      change _ ≤ J*dist (x : E) (y : E)^α
      rw [dist_eq_norm]
      exact (htangent i hi).2 x x.property.1 x.property.2 y y.property.1 y.property.2)
    (fun x => hdiag x (hSc x) x.property.2)
    (fun x => heclosed k x (hSc x) x.property.2)
  have hbudget : C*(J+Q) ≤ ε*H+(C*(D₀+1))*(Q+M) := by
    have hCe : C*(ε/C) = ε := by field_simp
    dsimp only [J]
    nlinarith [mul_nonneg hC.le hM]
  have hTbound : ‖T‖ ≤ ε*H+(C*(D₀+1))*(Q+M) := hTn.trans hbudget
  constructor
  · intro x hx hxk
    let xs : S := ⟨x, hx, hxk⟩
    rw [← hT xs]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T xs).trans hTbound
  · intro x hx hxk y hy hyk
    let xs : S := ⟨x, hx, hxk⟩
    let ys : S := ⟨y, hy, hyk⟩
    rw [← hT xs, ← hT ys]
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T xs ys
    have hd : dist xs ys = ‖x-y‖ := by
      change dist x y = ‖x-y‖
      exact dist_eq_norm x y
    rw [hd] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hTbound (Real.rpow_nonneg (norm_nonneg _) α))

end OAI.Analysis.PDE.Elliptic
end
end

theorem solution : type_of% @OAI.Analysis.PDE.Elliptic.uniform_boundary_third_schauder_oai := @OAI.Analysis.PDE.Elliptic.uniform_boundary_third_schauder_oai
