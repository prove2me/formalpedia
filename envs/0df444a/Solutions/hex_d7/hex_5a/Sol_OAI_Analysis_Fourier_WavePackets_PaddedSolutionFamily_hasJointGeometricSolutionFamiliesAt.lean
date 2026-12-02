-- Prove2me | solution 1 for OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.hasJointGeometricSolutionFamiliesAt
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T13:59:56.048423+00:00
-- url     : https://prove2.me/submissions/819cb48c-db06-449c-88f3-81b0d6b93dd2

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
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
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
import Definitions.hex_81.hex_1f.Def_OAIQ538LSB005
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006
import Definitions.hex_95.hex_ea.Def_OAIQ538LSB007
import Theorems.hex_ac.hex_c4.Thm_OAI_Analysis_Fourier_WavePackets_PeriodicQuaternionicSolution_exists_positive_parameter_family
import Theorems.hex_96.hex_93.Thm_OAI_Analysis_PDE_Schauder_nonempty_latticeJetLifts

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Hessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Normed_Function_Holder_C2HolderRegularity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Calculus_Current_Smooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem realQCLM_apply (r : ℝ) : realQCLM r = (r : Quaternion ℝ) := by
  ext <;> simp [realQCLM]

theorem complexKCLM_apply (c : ℂ) : complexKCLM c = complexK c := by
  ext <;> simp [complexKCLM, complexK]

theorem contDiff_complexK : ContDiff ℝ ⊤ (fun c : ℂ => complexK c) := by
  have heq : (fun c : ℂ => complexK c) = complexKCLM :=
    funext (fun c => (complexKCLM_apply c).symm)
  rw [heq]
  exact complexKCLM.contDiff

theorem contDiff_starQ : ContDiff ℝ ⊤ (star : Quaternion ℝ → Quaternion ℝ) := by
  have hr : ContDiff ℝ ⊤ (fun q : Quaternion ℝ => (q.re : Quaternion ℝ)) := by
    convert realQCLM.contDiff.comp quaternionReCLM.contDiff using 1
    all_goals try with_reducible_and_instances rfl
    funext q
    exact (realQCLM_apply _).symm
  convert (hr.add hr).sub contDiff_id using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  ext <;> simp

theorem contDiff_movingEmbed :
    ContDiff ℝ ⊤ (fun p : ℂ × ℂ => movingEmbed p.1 p.2) := by
  have he : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => complexK p.1) :=
    contDiff_complexK.comp contDiff_fst
  have hr : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => (p.2.re : Quaternion ℝ)) := by
    have hp : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => p.2.re) :=
      Complex.reCLM.contDiff.comp (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : ℂ × ℂ → ℂ))
    convert realQCLM.contDiff.comp hp using 1
    all_goals try with_reducible_and_instances rfl
    funext p
    exact (realQCLM_apply _).symm
  have hi : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => (p.2.im : Quaternion ℝ)) := by
    have hp : ContDiff ℝ ⊤ (fun p : ℂ × ℂ => p.2.im) :=
      Complex.imCLM.contDiff.comp (contDiff_snd : ContDiff ℝ ⊤ (Prod.snd : ℂ × ℂ → ℂ))
    convert realQCLM.contDiff.comp hp using 1
    all_goals try with_reducible_and_instances rfl
    funext p
    exact (realQCLM_apply _).symm
  exact hr.add ((he.mul contDiff_const).mul hi)

theorem contDiffAt_movingUnit {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (movingUnit (d := d)) z := by
  have hy : ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => ‖w none‖) z :=
    (contDiffAt_apply ℝ ℂ none z).norm ℂ hY
  have hC : ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => (‖w none‖ : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hy
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  change ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => w none / (‖w none‖ : ℂ)) z
  simpa only [div_eq_mul_inv] using
    (contDiffAt_apply ℝ ℂ none z).mul (hC.fun_inv hn)

theorem contDiffAt_modeEnvelope {d : ℕ} (κ : ℝ) (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (modeEnvelope κ v) z := by
  have hy : ContDiffAt ℝ ⊤ (fun w : Index d → ℂ => ‖w none‖) z :=
    (contDiffAt_apply ℝ ℂ none z).norm ℂ hY
  have hn : ‖z none‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  have hd : ContDiffAt ℝ ⊤ (fun w => squaredDistance (ratio w) v) z := by
    apply ContDiffAt.sum
    intro i _
    exact ((contDiffAt_ratio z hY i).sub contDiffAt_const).norm_sq ℂ
  unfold modeEnvelope
  fun_prop (disch := assumption)

theorem contDiff_phaseComplex {d : ℕ} (cR cI : ℝ) (L : Index d → ℝ) :
    ContDiff ℝ ⊤ (phaseComplex cR cI L) := by
  have hF : ContDiff ℝ ⊤ (phaseF cR cI L) := by unfold phaseF phaseArgument; fun_prop
  have hG : ContDiff ℝ ⊤ (phaseG cR cI L) := by unfold phaseG phaseArgument; fun_prop
  have heq : phaseComplex cR cI L =
      (fun x => (phaseF cR cI L x : ℂ) + Complex.I * (phaseG cR cI L x : ℂ)) := by
    funext x
    apply Complex.ext <;> simp [phaseComplex]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hF).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hG))

theorem contDiffAt_modeAmplitude {d : ℕ} (κ cR cI : ℝ) (v : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => modeAmplitude κ cR cI v p.1 p.2)
      (x, z) := by
  have he := (contDiffAt_movingUnit z hY).comp (x, z) contDiffAt_snd
  have hn := (contDiffAt_modeEnvelope κ v z hY).comp (x, z) contDiffAt_snd
  have hp := (contDiff_phaseComplex cR cI (modeCovector κ v)).contDiffAt.comp (x, z) contDiffAt_fst
  have hnc := Complex.ofRealCLM.contDiff.contDiffAt.comp (x, z) hn
  exact contDiff_movingEmbed.contDiffAt.comp (x, z) (he.prodMk (hnc.mul hp))

theorem contDiffAt_tangentField {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a : Index d) :
    ContDiffAt ℝ ⊤ (fun w => tangentField v w a) z := by
  have hr := contDiffAt_ratio z hY
  cases a with
  | none => exact contDiffAt_const
  | some a =>
    cases a with
    | none =>
      change ContDiffAt ℝ ⊤ (fun w => -(∑ i, ratio w i * (v i : ℂ)) / 2) z
      fun_prop
    | some i =>
      change ContDiffAt ℝ ⊤ (fun w => ((v i : ℂ) + ratio w i) / 2) z
      fun_prop

/-- Joint smoothness in all real and imaginary coordinates on `Y ≠ 0`. -/
theorem contDiffAt_modeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => modeCurrent κ cR cI v p.1 p.2 a b)
      (x, z) := by
  have hχ (a : Index d) : ContDiffAt ℝ ⊤
      (fun p : (Index d → ℝ) × (Index d → ℂ) =>
        currentColumn (ratio p.2) (fun j i => (v j i : ℂ))
          (fun j => modeAmplitude (κ j) (cR j) (cI j) (v j) p.1 p.2) a) (x, z) := by
    apply ContDiffAt.sum
    intro j _
    have hV := (contDiffAt_tangentField (v j) z hY a).comp (x, z) contDiffAt_snd
    exact (contDiff_complexK.contDiffAt.comp (x, z) hV).mul
      (contDiff_starQ.contDiffAt.comp (x, z)
        (contDiffAt_modeAmplitude (κ j) (cR j) (cI j) (v j) x z hY))
  exact (hχ a).mul (contDiff_starQ.contDiffAt.comp (x, z) (hχ b))

theorem contDiffAt_waveCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    ContDiffAt ℝ ⊤ (fun p : (Index d → ℝ) × (Index d → ℂ) => waveCurrent κ cR cI v p.1 p.2 a b)
      (x, z) :=
  contDiffAt_modeCurrent κ
    (fun j => frequencyNormalization d (κ j) * cR j)
    (fun j => frequencyNormalization d (κ j) * cI j) v x z hY a b

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Cutoff
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exact cutoff factor in the regularized wave current. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise ContDiff

theorem phaseCutoff_contDiff : ContDiff ℝ ∞ phaseCutoff := phaseBump.contDiff

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Moore_Smooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Calculus_Quaternion_IndexedCofactor
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual Moore cofactor on an arbitrary finite coordinate index set. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder ContDiff

variable {ι : Type*} [Fintype ι]

theorem contDiff_indexedCofactor (k : ℕ∞ω) : ContDiff ℝ k (indexedCofactor (ι := ι)) := by
  change ContDiff ℝ k ((matrixFromFinCLM (ι := ι)) ∘
    (OAI.LinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) ∘ (matrixToFinCLM (ι := ι)))
  exact (matrixFromFinCLM (ι := ι)).contDiff.comp
    ((OAI.LinearAlgebra.Moore.contDiff_mooreCofactor (Fintype.card ι) k).comp (matrixToFinCLM (ι := ι)).contDiff)

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Cofactor
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The genuine Moore-cofactor regularizer of the fiber defining function. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder ContDiff

theorem contDiffAt_fiberHessian {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : ContDiffAt ℝ ⊤ (fiberHessian w a) z := by
  have hH : ContDiffAt ℝ ⊤ (fderiv ℝ (fderiv ℝ (fiberDefining w a))) z :=
    ((contDiffAt_fiberDefining w a z hY).fderiv_right (m := ⊤) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).fderiv_right
      (m := ⊤) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have he : ContDiffAt ℝ ⊤
      (OAI.Analysis.Calculus.Quaternion.directionalRealHessian (fun p => OAI.Analysis.Calculus.Quaternion.imaginaryDirection (ι := Index d) p.1 p.2)
        (fiberDefining w a)) z := by
    apply contDiffAt_pi.mpr
    intro p
    apply contDiffAt_pi.mpr
    intro q
    exact (hH.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  simpa only using! (OAI.Analysis.Calculus.Quaternion.hessianCLM OAI.Analysis.Calculus.Quaternion.threeSlots).contDiff.contDiffAt.comp z he

theorem contDiffAt_fiberCofactor {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : ContDiffAt ℝ ⊤ (fiberCofactor w a) z :=
  (OAI.Analysis.Calculus.Quaternion.contDiff_indexedCofactor ⊤).contDiffAt.comp z (contDiffAt_fiberHessian w a z hY)

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_AverageCompact
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual averaging of the finite wave current over compact spatial translations. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology

variable {d : ℕ} {ι α : Type*} [Fintype ι]

theorem isOpen_currentNonzeroDomain : IsOpen (currentNonzeroDomain d) :=
  isOpen_ne.preimage ((continuous_apply none).comp continuous_snd)

theorem contDiffAt_waveField (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ⊤ (waveField κ cR cI v) q := by
  apply contDiffAt_pi.mpr
  intro a
  apply contDiffAt_pi.mpr
  intro b
  exact contDiffAt_waveCurrent κ cR cI v q.1 q.2 hq a b

theorem contDiffOn_waveField (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiffOn ℝ ⊤ (waveField κ cR cI v) (currentNonzeroDomain d) :=
  fun q hq => (contDiffAt_waveField κ cR cI v q hq).contDiffWithinAt

theorem shiftedWave_mem (shift : α → Index d → ℝ) (q : CurrentSpace d) (t : α)
    (hq : q ∈ currentNonzeroDomain d) : q + (shift t, 0) ∈ currentNonzeroDomain d := by
  simpa [currentNonzeroDomain] using hq

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CompactSmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of finite compact averages of translates on an invariant open set. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open _root_.MeasureTheory
open scoped ContDiff Topology
universe u v
variable {E F : Type u} {α : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ]

omit [CompleteSpace F] in
theorem hasFDerivAt_integral_translate {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O)
    {x : E} (hx : x ∈ O) :
    HasFDerivAt (fun y => ∫ t, f (y + s t) ∂μ)
      (∫ t, fderiv ℝ f (x + s t) ∂μ) x := by
  have hft (y : E) (hy : y ∈ O) (t : α) :
      HasFDerivAt (fun z => f (z + s t)) (fderiv ℝ f (y + s t)) y := by
    have hd := (hf.differentiableOn (by simp) _ (hO y hy t)).differentiableAt
      (ho.mem_nhds (hO y hy t))
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
      hd.hasFDerivAt.comp y ((hasFDerivAt_id y).add_const (s t))
  have hcont : ContinuousOn (fun p : E × α => f (p.1 + s p.2)) (O ×ˢ Set.univ) :=
    hf.continuousOn.comp (continuous_fst.add (hs.comp continuous_snd)).continuousOn
      (fun p hp => hO p.1 hp.1 p.2)
  have hdcont : ContinuousOn (fun p : E × α =>
      fderiv ℝ (fun z => f (z + s p.2)) p.1) (O ×ˢ Set.univ) := by
    apply ((hf.continuousOn_fderiv_of_isOpen ho (by simp)).comp
      (continuous_fst.add (hs.comp continuous_snd)).continuousOn
      (fun p hp => hO p.1 hp.1 p.2)).congr
    intro p hp
    exact (hft p.1 hp.1 p.2).fderiv
  have h := hasFDerivAt_integral_compact ho (fun y t => f (y + s t)) hx hcont hdcont
    (fun y hy t => (hft y hy t).differentiableAt) (μ := μ)
  have he : (fun t => fderiv ℝ (fun y => f (y + s t)) x) =
      (fun t => fderiv ℝ f (x + s t)) := funext fun t => (hft x hx t).fderiv
  rw [he] at h
  exact h

theorem contDiffOn_integral_translate_nat (n : ℕ) {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O) :
    ContDiffOn ℝ n (fun y => ∫ t, f (y + s t) ∂μ) O := by
  induction n generalizing F with
  | zero =>
    apply contDiffOn_zero.mpr
    intro x hx
    exact (hasFDerivAt_integral_translate ho f hf s hs hO hx).continuousAt.continuousWithinAt
  | succ n ih =>
    have hd : DifferentiableOn ℝ (fun y => ∫ t, f (y + s t) ∂μ) O :=
      fun x hx => (hasFDerivAt_integral_translate ho f hf s hs hO hx).differentiableAt.differentiableWithinAt
    have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) O :=
      (contDiffOn_infty_iff_fderiv_of_isOpen ho).mp hf |>.2
    have hid := ih (fderiv ℝ f) hdf
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨hd, by simp, ?_⟩
    apply hid.congr
    intro x hx
    exact (hasFDerivAt_integral_translate ho f hf s hs hO hx).fderiv

theorem contDiffOn_integral_translate {O : Set E} (ho : IsOpen O)
    (f : E → F) (hf : ContDiffOn ℝ ∞ f O)
    (s : α → E) (hs : Continuous s) (hO : ∀ x ∈ O, ∀ t, x + s t ∈ O) :
    ContDiffOn ℝ ∞ (fun y => ∫ t, f (y + s t) ∂μ) O := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_integral_translate_nat n ho f hf s hs hO

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_RegularizedSmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Full smoothness of the compactly averaged regularized current. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

variable {d : ℕ} {ι α : Type*} [Fintype ι]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]

theorem contDiffOn_averagedWaveCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiffOn ℝ ∞
      (fun q : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v q.1 q.2)
      (currentNonzeroDomain d) := by
  have hc := OAI.Analysis.Calculus.Quaternion.contDiffOn_integral_translate isOpen_currentNonzeroDomain
    (waveField κ cR cI v) ((contDiffOn_waveField κ cR cI v).of_le le_top)
    (fun t => (shift t, (0 : Index d → ℂ))) (hshift.prodMk continuous_const)
    (fun q hq t => shiftedWave_mem shift q t hq) (μ := μ)
  simpa only [waveField, averagedWaveCurrent, Prod.fst_add, Prod.snd_add, add_zero] using! hc

theorem contDiffAt_averagedWaveCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ∞
      (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2) q :=
  (contDiffOn_averagedWaveCurrent μ shift hshift κ cR cI v q hq).contDiffAt
    (isOpen_currentNonzeroDomain.mem_nhds hq)

theorem contDiffAt_regularizedCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    ContDiffAt ℝ ∞
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2) q := by
  have hφ : ContDiffAt ℝ ∞ (phi : (Index d → ℂ) → ℂ) q.2 :=
    (contDiffAt_phi_real q.2 hq).of_le le_top
  have hg : ContDiffAt ℝ ∞ (fun y : CurrentSpace d => phaseCutoff (phi y.2 / (a : ℂ))) q :=
    (phaseCutoff_contDiff.contDiffAt.comp q.2 (hφ.div_const (a : ℂ))).comp q contDiffAt_snd
  have hA := contDiffAt_averagedWaveCurrent μ shift hshift κ cR cI v q hq
  have hC : ContDiffAt ℝ ∞ (fun y : CurrentSpace d =>
      (fiberCofactor (1 / 10) a y.2 : Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q := by
    simpa only using! ((contDiffAt_fiberCofactor (1 / 10) a q.2 hq).of_le le_top).comp q
      contDiffAt_snd
  exact (hg.smul hA).add ((contDiffAt_const (c := h ^ (50 * (d + 1)))).smul hC)

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Kernel
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.physicalSpatialTranslate_imaginary _root_.OAI.Analysis.PDE.Concentration.physicalSpatialTranslate_spatial _root_.OAI.Analysis.PDE.Concentration.physicalSpatialTranslate_time _root_.OAI.Analysis.PDE.Concentration.spatialFramePi_apply _root_.OAI.Analysis.PDE.Concentration.spatialPiCoordinates_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The normalized Japanese-bracket kernel used for spatial regularization. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory
open scoped ContDiff

theorem kernelProfile_pos (d : ℕ) (x : SpatialSpace d) : 0 < kernelProfile d x := by
  apply Real.rpow_pos_of_pos
  positivity

theorem continuous_kernelProfile (d : ℕ) : Continuous (kernelProfile d) := by
  unfold kernelProfile
  have hc : Continuous (fun x : SpatialSpace d => (1 : ℝ) + ‖x‖ ^ 2) := by fun_prop
  exact hc.rpow_const (fun x => Or.inl (ne_of_gt (by positivity)))

theorem integrable_kernelProfile (d : ℕ) : Integrable (kernelProfile d) := by
  apply integrable_rpow_neg_one_add_norm_sq
  simp only [SpatialSpace, finrank_euclideanSpace, Fintype.card_option, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

theorem integral_kernelProfile_pos (d : ℕ) : 0 < ∫ x, kernelProfile d x :=
  integral_pos_of_integrable_nonneg_nonzero (continuous_kernelProfile d)
    (integrable_kernelProfile d) (fun x => (kernelProfile_pos d x).le)
    (ne_of_gt (kernelProfile_pos d 0))

theorem kernelConstant_pos (d : ℕ) : 0 < kernelConstant d :=
  inv_pos.mpr (integral_kernelProfile_pos d)

theorem smoothingKernel_pos (d : ℕ) (h : ℝ) (hh : 0 < h) (x : SpatialSpace d) :
    0 < smoothingKernel d h x := by
  exact mul_pos (mul_pos (kernelConstant_pos d) (inv_pos.mpr (pow_pos hh _)))
    (kernelProfile_pos d _)

theorem integrable_smoothingKernel (d : ℕ) (h : ℝ) (hh : h ≠ 0) :
    Integrable (smoothingKernel d h) :=
  ((integrable_kernelProfile d).comp_smul (inv_ne_zero hh)).const_mul _

theorem integral_smoothingKernel (d : ℕ) (h : ℝ) (hh : 0 < h) :
    ∫ x, smoothingKernel d h x = 1 := by
  simp only [smoothingKernel, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume (kernelProfile d) hh.le]
  simp only [SpatialSpace, finrank_euclideanSpace, Fintype.card_option, Fintype.card_fin,
    smul_eq_mul, kernelConstant]
  field_simp [ne_of_gt hh, ne_of_gt (integral_kernelProfile_pos d)]

theorem sourceKernelMeasure_isProbability (d : ℕ) (h : ℝ) (hh : 0 < h) :
    IsProbabilityMeasure (sourceKernelMeasure d h) := by
  constructor
  rw [sourceKernelMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_smoothingKernel d h hh.ne')
    (Filter.Eventually.of_forall fun x => (smoothingKernel_pos d h hh x).le)]
  rw [integral_smoothingKernel d h hh]
  simp

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Periodization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Periodization of the source kernel on the fixed spatial torus of side 100.
The compact cube represents the torus measure; no pointwise summation of a
periodized density is needed for averaging smooth periodic fields. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

theorem measurable_wrapSpatial (d : ℕ) : Measurable (wrapSpatial d) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.subtype_mk
  have hi : Measurable (fun x : SpatialSpace d => x i / 100) := by fun_prop
  exact hi.fract.const_mul 100

end OAI.Analysis.Calculus.Current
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
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Inverse
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The explicit biholomorphic inverse in physical fixed-time coordinates. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

theorem physicalCoordinates_left_inverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    physicalFiberInverse a τ (physicalFiberCoordinates a τ q) = q := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  let z := physicalEmbedding τ q
  have hYz : z none ≠ 0 := hY
  have ht : Real.sqrt 2 • τ = z none - z (some none) := by
    have h := imaginaryTime_physicalEmbedding τ q
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    change (z none - z (some none)) / (Real.sqrt 2 : ℂ) = τ at h
    rw [div_eq_iff hs] at h
    simpa only [Complex.real_smul, mul_comm] using h.symm
  have hH : inverseHeight a τ (physicalFiberCoordinates a τ q) = z none := by
    simp only [inverseHeight, physicalFiberCoordinates, Complex.real_smul, mul_div_cancel₀ _ ha']
    change (Real.sqrt 2 * τ + phi z) / fiberDenominator (ratio z) = z none
    rw [show (Real.sqrt 2 : ℂ) * τ = z none - z (some none) from ht,
      ← fiberDenominator_mul_height z]
    exact mul_div_cancel_left₀ _ hD
  funext b
  cases b with
  | none =>
    simp only [physicalFiberInverse, hH]
    exact physicalEmbedding_first τ q
  | some i =>
    simp only [physicalFiberInverse, physicalFiberCoordinates, hH]
    change ratio z i * z none = q (some i)
    rw [show ratio z i * z none = z (some (some i)) by simp [ratio, hYz]]
    simp [z, physicalEmbedding, physicalLift, physicalTimeOffset]

theorem contDiffAt_physicalFiberInverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℂ ⊤ (physicalFiberInverse a τ) u := by
  have hH : ContDiffAt ℂ ⊤ (inverseHeight a τ) u := by
    unfold inverseHeight fiberDenominator fiberQuadratic
    simp only [Complex.real_smul]
    fun_prop (disch := exact hD)
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiffAt ℂ ⊤ (fun v => Real.sqrt 2 • inverseHeight a τ v - τ) u
    exact (hH.const_smul (Real.sqrt 2)).sub contDiffAt_const
  | some i =>
    change ContDiffAt ℂ ⊤ (fun v => v (some i) * inverseHeight a τ v) u
    exact (by fun_prop : ContDiffAt ℂ ⊤ (fun v : Option (Fin d) → ℂ => v (some i)) u).mul hH

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Parameters
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A fixed compact parameter ball for the physical fibers. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

theorem fiberParameterBall_nonempty (d : ℕ) : (fiberParameterBall d).Nonempty :=
  ⟨0, by simp [fiberParameterBall]⟩

theorem contDiffAt_physicalFiberInverse_joint {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberInverse a p.1 p.2) (τ, u) := by
  have hH : ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => inverseHeight a p.1 p.2) (τ, u) := by
    unfold inverseHeight fiberDenominator fiberQuadratic
    simp only [Complex.real_smul]
    fun_prop (disch := exact hD)
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => Real.sqrt 2 • inverseHeight a p.1 p.2 - p.1) (τ, u)
    exact (hH.const_smul (Real.sqrt 2)).sub contDiffAt_fst
  | some i =>
    change ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => p.2 (some i) * inverseHeight a p.1 p.2) (τ, u)
    exact (by fun_prop : ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => p.2 (some i)) (τ, u)).mul hH

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_SmoothExtension_Periodic_Extension_Sum
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Variational

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

omit [NormedSpace ℝ E] in
theorem summable_discrete_translates (L : T →+ E)
    (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {φ : E → ℝ} (hc : HasCompactSupport φ) (x : E) :
    Summable (fun z ↦ φ (x + L z)) := by
  have hf : (Function.support (fun z ↦ φ (x + L z))).Finite :=
    (OAI.Analysis.PDE.Variational.locallyFinite_discrete_translates L hL hc).point_finite x
  exact summable_of_hasFiniteSupport hf

theorem contDiff_smoothReciprocal : ContDiff ℝ ∞ smoothReciprocal := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have he : smoothReciprocal =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 0) := by
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)] with y hy
      simp [smoothReciprocal,Real.smoothTransition.zero_of_nonpos (show 2*y-1 ≤ 0 by linarith)]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt.div
      contDiffAt_id ht)

theorem smoothReciprocal_mul {t : ℝ} (ht : 1 ≤ t) : smoothReciprocal t * t = 1 := by
  have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
  simp [smoothReciprocal,Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t-1 by linarith),ht0]

end OAI.Analysis.Calculus.SmoothExtension
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CurrentTransform
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix ContDiff

attribute [local instance] OAI.Analysis.PDE.Concentration.instNormedAddCommGroupMatrixFinQuaternionReal_solutions
attribute [local instance] OAI.Analysis.PDE.Concentration.instNormedSpaceRealMatrixFinQuaternion_solutions
local instance instContinuousSMulRealMatrixFinQuaternion_solutions_re9014a_1 {n : ℕ} : ContinuousSMul ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousSMul ℝ (Fin n → Fin n → Quaternion ℝ))
local instance instContinuousConstSMulRealMatrixFinQuaternion_solutions_re9014a_1 {n : ℕ} : ContinuousConstSMul ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousConstSMul ℝ (Fin n → Fin n → Quaternion ℝ))
theorem contDiffAt_rotatedCurrent {n s : ℕ} {N : ℕ∞ω} (R : Matrix (Fin n) (Fin n) ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hA : ContDiffAt ℝ N A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)) :
    ContDiffAt ℝ N (rotatedCurrent R A) x :=
  (matrixConjugationCLM R).contDiff.contDiffAt.comp x
    (hA.comp x (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)).contDiff.contDiffAt)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullRotation
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix

private theorem fin_cases_one_p0 {d : ℕ} {β : Sort*} (a : β) (f : Fin (d + 1) → β) :
    Fin.cases a f (1 : Fin (d + 2)) = f 0 := by
  rw [← Fin.succ_zero_eq_one]
  rfl

theorem slot_action_apply {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (i : Fin n) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x (i, α) = ∑ j, R i j * x (j, α) := by
  simp [OAI.Analysis.PDE.Dirichlet.realMatrixAction, Matrix.mulVec, dotProduct, slotLift, Fintype.sum_prod_type,
    ite_mul]

theorem nullRotation_action_time {d s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) s) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x (0, α) =
      (x (0, α) + x (1, α)) / Real.sqrt 2 := by
  rw [slot_action_apply]
  simp [nullRotation, Fin.sum_univ_succ]
  ring

theorem nullRotation_action_longitudinal {d s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) s) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x (1, α) =
      (x (1, α) - x (0, α)) / Real.sqrt 2 := by
  rw [slot_action_apply]
  simp [nullRotation, Fin.sum_univ_succ, fin_cases_one_p0]
  ring

theorem nullRotation_action_transverse {d s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) s)
    (i : Fin d) (α : Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x (i.succ.succ, α) = x (i.succ.succ, α) := by
  rw [slot_action_apply]
  simp [nullRotation, Fin.sum_univ_succ]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullCoordinates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Current

theorem nullCoordinateProjection_real (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : OAI.Analysis.Calculus.Current.Index d) :
    (nullCoordinateProjection d x).1 i = x ((nullIndexEquiv d).symm i, 0) := rfl

theorem nullCoordinateProjection_imaginary (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : OAI.Analysis.Calculus.Current.Index d) :
    (nullCoordinateProjection d x).2 i =
      (x ((nullIndexEquiv d).symm i, 1) : ℂ) +
        Complex.I * (x ((nullIndexEquiv d).symm i, 2) : ℂ) := rfl

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullCurrent
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

theorem contDiffAt_nullIndexedCurrent {d : ℕ} {N : ℕ∞ω}
    {A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hA : ContDiffAt ℝ N A (nullCoordinateProjection d x)) :
    ContDiffAt ℝ N (nullIndexedCurrent A) x :=
  (nullMatrixReindex d).contDiff.contDiffAt.comp x
    (hA.comp x (nullCoordinateProjection d).contDiff.contDiffAt)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_DensitySmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of the actual determinant-pencil and combined current energy
densities, obtained by differentiating the compact pencil integral. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_quaternion_real (k : ℕ∞ω) :
    ContDiff ℝ k (fun q : Quaternion ℝ => q.re) := by
  let L : Quaternion ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Change
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact change of variables from the moving physical fiber to a fixed ball. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current

theorem physicalFiberInverse_image_closed_ball {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' OAI.Analysis.Calculus.Current.fiberParameterBall d =
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0} := by
  ext q
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Set.mem_ofPred_eq, OAI.Analysis.Calculus.Current.physical_inverse_defining a τ u ha.ne'
      (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)]
    change (∑ i, ‖u i‖ ^ 2) ≤ (1 / 100 : ℝ) at hu
    linarith
  · intro hq
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1 from hq.trans (by norm_num))
    refine ⟨OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q, ?_,
      OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ q ha.ne' hreg.1 hreg.2⟩
    change (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i‖ ^ 2) ≤ (1 / 100 : ℝ)
    have hh := physical_defining_coordinates a τ q
    change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 at hq
    linarith

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ActualSmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smoothness of the actual combined energy in the original three real
extended-time coordinates, with ordinary Euclidean fiber volume. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff Matrix.Norms.Elementwise

theorem contDiff_fiberEmbedding (n s : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s =>
      fiberEmbedding n s p.1 p.2) :=
  ((energyTimeInjectionLinear n s).toContinuousLinearMap.contDiff.comp contDiff_fst).add
    ((spatialInjection n s).contDiff.comp contDiff_snd)

theorem contDiff_energyComplexTime (k : ℕ∞ω) : ContDiff ℝ k energyComplexTime := by
  have h₁ : ContDiff ℝ k (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => z (0, 1)) := by fun_prop
  have h₂ : ContDiff ℝ k (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => z (0, 2)) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₂))

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_JointExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Joint-in-time smooth localization of the rational physical defining
function on any compact set of admissible complex times. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter OAI.Analysis.Calculus.Current
open scoped Topology ContDiff

theorem contDiff_physicalEmbedding_joint (d : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2) := by
  apply ContDiff.add ((OAI.Analysis.Calculus.Current.physicalLift d).contDiff.comp contDiff_snd)
  apply contDiff_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiff ℝ k (fun p : ℂ × (Option (Fin d) → ℂ) => (Real.sqrt 2)⁻¹ • p.1)
    exact contDiff_fst.const_smul _
  | some b =>
    cases b with
    | none =>
      change ContDiff ℝ k (fun p : ℂ × (Option (Fin d) → ℂ) => -(Real.sqrt 2)⁻¹ • p.1)
      exact contDiff_fst.const_smul _
    | some i => exact contDiff_const

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

theorem physicalLatticeEquiv_apply {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (p : Fin (d + 2) × Fin 3) :
    physicalLatticeEquiv L x p = spatialRealChange L (fun q => x q) p := rfl

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Current
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff ComplexOrder

theorem continuous_nullSpatialShift (d : ℕ) : Continuous (nullSpatialShift (d := d)) := by
  apply continuous_pi
  intro i
  cases i with
  | none => dsimp only [nullSpatialShift]; fun_prop
  | some i => cases i <;> dsimp only [nullSpatialShift] <;> fun_prop

theorem continuous_spatialCubeVector (d : ℕ) : Continuous (spatialCubeVector (d := d)) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm.continuous.comp
  exact continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i))

theorem latticeKernelMeasure_isProbability {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h : ℝ) (hh : 0 < h) :
    IsProbabilityMeasure (latticeKernelMeasure R h) := by
  let := OAI.Analysis.Calculus.Current.sourceKernelMeasure_isProbability d h hh
  exact (Measure.isProbabilityMeasure_map_iff
    ((OAI.Analysis.Calculus.Current.measurable_wrapSpatial d).comp R.symm.continuous.measurable).aemeasurable).mpr inferInstance

theorem continuous_latticeCubeShift {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    Continuous (latticeCubeShift R) :=
  (continuous_nullSpatialShift d).comp (R.continuous.comp (continuous_spatialCubeVector d))

variable {d : ℕ} {ι : Type*} [Fintype ι]

attribute [local instance] OAI.Analysis.PDE.Concentration.instContinuousENormMatrixIndexQuaternionReal
theorem latticeRegularizedCurrent_contDiffAt (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : OAI.Analysis.Calculus.Current.CurrentSpace d) (hq : q ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (fun y : OAI.Analysis.Calculus.Current.CurrentSpace d => latticeRegularizedCurrent R h a κ cR cI v y.1 y.2) q := by
  let := latticeKernelMeasure_isProbability R h hh
  exact OAI.Analysis.Calculus.Current.contDiffAt_regularizedCurrent _ _ (continuous_latticeCubeShift R) h a κ cR cI v q hq

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CurrentPeriodicity
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current
open scoped Matrix Matrix.Norms.Elementwise

theorem phaseArgument_add {d : ℕ} (L x y : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    OAI.Analysis.Calculus.Current.phaseArgument L (x + y) = OAI.Analysis.Calculus.Current.phaseArgument L x + OAI.Analysis.Calculus.Current.phaseArgument L y := by
  simp [OAI.Analysis.Calculus.Current.phaseArgument, mul_add, Finset.sum_add_distrib]

/-- Phase quantization gives actual periodicity of each Fourier mode. -/
theorem phaseComplex_periodic_of_integer_phase {d : ℕ}
    (cR cI : ℝ) (L w : OAI.Analysis.Calculus.Current.Index d → ℝ) (k : ℤ)
    (hw : OAI.Analysis.Calculus.Current.phaseArgument L w = (k : ℝ) * (2 * Real.pi)) (x : OAI.Analysis.Calculus.Current.Index d → ℝ) :
    OAI.Analysis.Calculus.Current.phaseComplex cR cI L (x + w) = OAI.Analysis.Calculus.Current.phaseComplex cR cI L x := by
  simp only [OAI.Analysis.Calculus.Current.phaseComplex, OAI.Analysis.Calculus.Current.phaseF, OAI.Analysis.Calculus.Current.phaseG, phaseArgument_add, hw,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

theorem normalizedModeAmplitude_periodic {d : ℕ} (κ cR cI : ℝ)
    (v : Fin d → ℝ) (w : OAI.Analysis.Calculus.Current.Index d → ℝ) (k : ℤ)
    (hw : OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) w = (k : ℝ) * (2 * Real.pi))
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    OAI.Analysis.Calculus.Current.normalizedModeAmplitude κ cR cI v (x + w) z = OAI.Analysis.Calculus.Current.normalizedModeAmplitude κ cR cI v x z := by
  unfold OAI.Analysis.Calculus.Current.normalizedModeAmplitude OAI.Analysis.Calculus.Current.modeAmplitude
  rw [phaseComplex_periodic_of_integer_phase _ _ _ _ k hw]

theorem waveCurrent_periodic_of_integer_phases {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (w : OAI.Analysis.Calculus.Current.Index d → ℝ)
    (hw : ∀ j, ∃ k : ℤ, OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector (κ j) (v j)) w = (k : ℝ) * (2 * Real.pi))
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v (x + w) z = OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v x z := by
  have hm (j : ι) : OAI.Analysis.Calculus.Current.normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) (x + w) z =
      OAI.Analysis.Calculus.Current.normalizedModeAmplitude (κ j) (cR j) (cI j) (v j) x z := by
    obtain ⟨k, hk⟩ := hw j
    exact normalizedModeAmplitude_periodic _ _ _ _ _ k hk _ _
  simp only [OAI.Analysis.Calculus.Current.waveCurrent, hm]

theorem regularizedCurrent_periodic_of_integer_phases {d : ℕ} {ι α : Type*}
    [Fintype ι] [MeasurableSpace α] (μ : Measure α) (shift : α → OAI.Analysis.Calculus.Current.Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (w : OAI.Analysis.Calculus.Current.Index d → ℝ)
    (hw : ∀ j, ∃ k : ℤ, OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector (κ j) (v j)) w = (k : ℝ) * (2 * Real.pi))
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    OAI.Analysis.Calculus.Current.regularizedCurrent μ shift h a κ cR cI v (x + w) z =
      OAI.Analysis.Calculus.Current.regularizedCurrent μ shift h a κ cR cI v x z := by
  have he : OAI.Analysis.Calculus.Current.averagedWaveCurrent μ shift κ cR cI v (x + w) z =
      OAI.Analysis.Calculus.Current.averagedWaveCurrent μ shift κ cR cI v x z := by
    apply integral_congr_ae
    filter_upwards [] with t
    rw [show x + w + shift t = (x + shift t) + w by abel]
    exact waveCurrent_periodic_of_integer_phases κ cR cI v w hw _ z
  simp only [OAI.Analysis.Calculus.Current.regularizedCurrent, OAI.Analysis.Calculus.Current.cutoffCurrent, he]

theorem latticeRegularizedCurrent_periodic {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (w : OAI.Analysis.Calculus.Current.Index d → ℝ)
    (hw : ∀ j, ∃ k : ℤ, OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector (κ j) (v j)) w = (k : ℝ) * (2 * Real.pi))
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) :
    latticeRegularizedCurrent R h a κ cR cI v (x + w) z =
      latticeRegularizedCurrent R h a κ cR cI v x z :=
  regularizedCurrent_periodic_of_integer_phases _ _ h a κ cR cI v w hw x z

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_LatticeCurrent
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open scoped ContDiff
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

theorem physicalLatticeCurrent_eq_physicalMatrix {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalLatticeCurrent R h a κ cR cI v x = physicalMatrix
      (latticeRegularizedCurrent R h a κ cR cI v
        (physicalToNullCurrentPoint d x).1 (physicalToNullCurrentPoint d x).2) := rfl

attribute [local instance] OAI.Analysis.PDE.Concentration.instNormedAddCommGroupMatrixQuaternionRealOfFintype_solutions_1
attribute [local instance] OAI.Analysis.PDE.Concentration.instNormedSpaceRealMatrixQuaternion_solutions_1
theorem contDiffAt_physicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalToNullCurrentPoint d x ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (physicalLatticeCurrent R h a κ cR cI v) x := by
  apply contDiffAt_rotatedCurrent
  apply contDiffAt_nullIndexedCurrent
  exact latticeRegularizedCurrent_contDiffAt R h a hh κ cR cI v _ hx

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Periodicity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialFramePi_apply _root_.OAI.Analysis.PDE.Concentration.spatialPiCoordinates_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix

theorem physicalToNullCurrentPoint_add {d : ℕ} (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalToNullCurrentPoint d (x + y) = physicalToNullCurrentPoint d x +
      physicalToNullCurrentPoint d y := by
  simp only [physicalToNullCurrentPoint, map_add]

theorem physicalToNullCurrentPoint_spatialTranslate {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    physicalToNullCurrentPoint d (physicalSpatialTranslate y) = (nullSpatialShift y, 0) := by
  apply Prod.ext
  · funext i
    change (nullCoordinateProjection d
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) (physicalSpatialTranslate y))).1 i = _
    rw [nullCoordinateProjection_real]
    cases i with
    | none =>
      rw [nullIndexEquiv_symm_none, nullRotation_action_time]
      change (0 + -y none) / Real.sqrt 2 = -y none / Real.sqrt 2
      rw [zero_add]
    | some i =>
      cases i with
      | none =>
        rw [nullIndexEquiv_symm_some_none, nullRotation_action_longitudinal]
        change (-y none - 0) / Real.sqrt 2 = -y none / Real.sqrt 2
        rw [sub_zero]
      | some i =>
        rw [nullIndexEquiv_symm_some_some, nullRotation_action_transverse]
        simp [physicalSpatialTranslate, nullSpatialShift]
  · funext i
    change (nullCoordinateProjection d
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) (physicalSpatialTranslate y))).2 i = 0
    rw [nullCoordinateProjection_imaginary]
    cases i with
    | none => simp [nullRotation_action_time]
    | some i => cases i <;> simp [nullRotation_action_longitudinal, nullRotation_action_transverse]

theorem physicalLatticeCurrent_periodic {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (hy : ∀ j, ∃ k : ℤ, OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector (κ j) (v j)) (nullSpatialShift y) =
      (k : ℝ) * (2 * Real.pi)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalLatticeCurrent R h a κ cR cI v (x + physicalSpatialTranslate y) =
      physicalLatticeCurrent R h a κ cR cI v x := by
  simp only [physicalLatticeCurrent_eq_physicalMatrix, physicalToNullCurrentPoint_add,
    physicalToNullCurrentPoint_spatialTranslate, Prod.fst_add, Prod.snd_add, add_zero]
  rw [latticeRegularizedCurrent_periodic R h a κ cR cI v _ hy]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_TimeBox
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A finite time box and one spatial period, in the source's actual physical
coordinates. Its spatial fibers lie in the uniform cutoff box. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet

theorem fiberEmbedding_apply_zero {n s : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (j : Fin s) :
    fiberEmbedding n s z y (0, j) = z (0, j) := by
  simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear]

theorem fiberEmbedding_apply_succ {n s : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (i : Fin n) (j : Fin s) :
    fiberEmbedding n s z y (i.succ, j) = y (i, j) := by
  simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_FiberMap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem spatialFiberEquiv_apply {n : ℕ} (L : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ))
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3) (p : Fin n × Fin 3) :
    spatialFiberEquiv L y p = spatialFiberChange L (fun q => y q) p := rfl

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Frequency
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet

theorem packetSpatialFrequency_phase {d : ℕ} (κ : ℝ) (v : Fin d → ℝ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.Calculus.Current.phaseArgument (OAI.Analysis.Calculus.Current.modeCovector κ v) (nullSpatialShift y) =
      -inner ℝ (packetSpatialFrequency κ v) y := by
  have hi : inner ℝ (packetSpatialFrequency κ v) y =
      y none * (κ * (1 - (∑ j, v j * v j) / 2) / Real.sqrt 2) +
        ∑ j, y (some j) * (κ * v j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i, y i * packetSpatialFrequency κ v i) = _
    rw [Fintype.sum_option]
    rfl
  rw [hi]
  simp only [OAI.Analysis.Calculus.Current.phaseArgument, OAI.Analysis.Calculus.Current.modeCovector, Fintype.sum_option, nullSpatialShift, OAI.Analysis.Calculus.Current.realPhaseRow]
  have hs : (∑ i, κ * v i * -y (some i)) = -(∑ i, y (some i) * (κ * v i)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  ring

/-- Quantization in the dual spatial lattice yields the exact physical
period of the regularized packet current. -/
theorem physicalLatticeCurrent_periodic_of_dual_lattice {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (i : Option (Fin d))
    (hfreq : ∀ j, ∃ k : ℤ, inner ℝ (packetSpatialFrequency (κ j) (v j))
      (R (EuclideanSpace.single i 1)) = (k : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalLatticeCurrent R h a κ cR cI v
      (x + physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single i 1))) =
        physicalLatticeCurrent R h a κ cR cI v x := by
  apply physicalLatticeCurrent_periodic
  intro j
  obtain ⟨k, hk⟩ := hfreq j
  refine ⟨-k, ?_⟩
  rw [packetSpatialFrequency_phase, inner_smul_right, hk]
  push_cast
  ring

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_SpatialSplit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem physicalSpatialSplit_symm (d : ℕ) (x : Fin (d + 1) → ℝ)
    (q : Option (Fin d) → ℂ) :
    (physicalSpatialSplit d).symm (x, q) = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d x q := rfl

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Cell
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem spatialPacketEmbedding_eq_coordinates (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (q : Option (Fin d) → ℂ) :
    spatialPacketEmbedding d y q = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (spatialPiCoordinates d y) q := by
  unfold spatialPacketEmbedding
  congr 1
  ext i
  exact (spatialPiCoordinates_apply y i).symm

theorem spatialFiberEquiv_physicalEmbedding {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : Fin (d + 1) → ℝ) (q : Option (Fin d) → ℂ) :
    spatialFiberEquiv L (OAI.Analysis.PDE.Green.physicalSpatialEmbedding d x q) = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (L x) q := by
  ext ⟨i, α⟩
  fin_cases α <;>
    simp [spatialFiberEquiv_apply, spatialFiberChange, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
      OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply]

theorem spatialPacketEmbedding_lattice {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (spatialPacketEmbedding d y q) =
      spatialPacketEmbedding d ((100 : ℝ) • R y) q := by
  rw [spatialPacketEmbedding_eq_coordinates, spatialFiberEquiv_physicalEmbedding,
    sideHundredLattice_apply, spatialFramePi_apply, spatialPacketEmbedding_eq_coordinates, map_smul]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_AwayZeroExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric
open scoped ContDiff Topology

theorem contDiff_awayZeroCutoff (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (awayZeroCutoff a ha) :=
  contDiff_const.sub (awayZeroBump a ha).contDiff

theorem awayZeroCutoff_eq_zero_near (a : ℝ) (ha : 0 < a) :
    awayZeroCutoff a ha =ᶠ[𝓝 (0 : ℂ)] 0 := by
  filter_upwards [(awayZeroBump a ha).eventuallyEq_one] with z hz
  simp only [awayZeroCutoff, hz, Pi.one_apply, sub_self, Pi.zero_apply]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_awayZeroExtension (a : ℝ) (ha : 0 < a) {Y : E → ℂ}
    (hY : ContDiff ℝ ∞ Y) {f : E → F}
    (hf : ∀ x, Y x ≠ 0 → ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ (awayZeroExtension a ha Y f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : Y x = 0
  · apply (show ContDiffAt ℝ ∞ (fun _ : E => (0 : F)) x from contDiffAt_const).congr_of_eventuallyEq
    have hzero : Tendsto Y (𝓝 x) (𝓝 0) := by
      simpa only [ContinuousAt, hx] using (hY.continuous.continuousAt : ContinuousAt Y x)
    filter_upwards [(awayZeroCutoff_eq_zero_near a ha).comp_tendsto hzero] with y hy
    change awayZeroCutoff a ha (Y y) = 0 at hy
    simp only [awayZeroExtension, hy, zero_smul]
  · exact ((contDiff_awayZeroCutoff a ha).comp hY).contDiffAt.smul (hf x hx)

omit [NormedSpace ℝ E] in
theorem awayZeroExtension_periodic (a : ℝ) (ha : 0 < a) {Y : E → ℂ} {f : E → F} (p : E)
    (hY : ∀ x, Y (x + p) = Y x) (hf : ∀ x, f (x + p) = f x) (x : E) :
    awayZeroExtension a ha Y f (x + p) = awayZeroExtension a ha Y f x := by
  simp only [awayZeroExtension, hY, hf]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Extension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

theorem contDiff_physicalNullHeight (d : ℕ) : ContDiff ℝ ∞ (physicalNullHeight d) := by
  unfold physicalNullHeight physicalToNullCurrentPoint
  fun_prop

theorem physicalNullHeight_spatialTranslate (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    physicalNullHeight d (x + physicalSpatialTranslate y) = physicalNullHeight d x := by
  simp only [physicalNullHeight, physicalToNullCurrentPoint_add,
    physicalToNullCurrentPoint_spatialTranslate, Prod.snd_add, add_zero]

attribute [local instance] OAI.Analysis.PDE.Concentration.physicalExtensionMatrixNormedAddCommGroup
attribute [local instance] OAI.Analysis.PDE.Concentration.physicalExtensionMatrixNormedSpace
theorem contDiff_extendedPhysicalLatticeCurrent {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContDiff ℝ ∞ (extendedPhysicalLatticeCurrent R h a ha κ cR cI v) := by
  apply contDiff_awayZeroExtension a ha (contDiff_physicalNullHeight d)
  intro x hx
  exact contDiffAt_physicalLatticeCurrent R h a hh κ cR cI v x hx

theorem contDiffAt_physicalBackground (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalNullHeight d x ≠ 0) : ContDiffAt ℝ ∞ (physicalBackground d) x := by
  have hc : ContDiff ℝ ∞ (fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 => (physicalToNullCurrentPoint d x).2) := by
    unfold physicalToNullCurrentPoint
    fun_prop
  exact (((OAI.Analysis.Calculus.Current.contDiffAt_phi_real _ hx).norm_sq ℂ).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp x hc.contDiffAt

theorem contDiff_extendedPhysicalBackground (d : ℕ) (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ ∞ (extendedPhysicalBackground d a ha) :=
  contDiff_awayZeroExtension a ha (contDiff_physicalNullHeight d)
    (contDiffAt_physicalBackground d)

theorem extendedPhysicalBackground_periodic (d : ℕ) (a : ℝ) (ha : 0 < a)
    (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    extendedPhysicalBackground d a ha (x + physicalSpatialTranslate y) =
      extendedPhysicalBackground d a ha x := by
  apply awayZeroExtension_periodic a ha _ (physicalNullHeight_spatialTranslate d y) _ x
  intro x
  simp only [physicalBackground, physicalToNullCurrentPoint_add,
    physicalToNullCurrentPoint_spatialTranslate, Prod.snd_add, add_zero]

theorem extendedPhysicalLatticeCurrent_periodic {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (i : Option (Fin d))
    (hfreq : ∀ j, ∃ k : ℤ, inner ℝ (packetSpatialFrequency (κ j) (v j))
      (R (EuclideanSpace.single i 1)) = (k : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v
      (x + physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single i 1))) =
      extendedPhysicalLatticeCurrent R h a ha κ cR cI v x :=
  awayZeroExtension_periodic a ha _ (physicalNullHeight_spatialTranslate d _)
    (physicalLatticeCurrent_periodic_of_dual_lattice R h a κ cR cI v i hfreq) x

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_CellPeriod
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem spatialPiCoordinates_single {d : ℕ} (j : Fin (d + 1)) :
    spatialPiCoordinates d (EuclideanSpace.single (finSuccEquiv d j) 1) = Pi.single j 1 := by
  ext i
  simp [Pi.single_apply]

theorem physicalCellPeriod_eq {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    physicalCellPeriod c R j =
      -physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)) := by
  have hv : (fun i : Fin (d + 1) =>
      (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, (0 : Fin 3)) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i.succ, 0)) =
      Pi.single j 1 := by
    ext i
    simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, Pi.single_apply, eq_comm]
  have hs : sideHundredLattice (spatialFramePi R) (Pi.single j 1) =
      spatialPiCoordinates d ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)) := by
    rw [← spatialPiCoordinates_single, sideHundredLattice_apply, spatialFramePi_apply, map_smul]
  ext ⟨i, α⟩
  rw [physicalCellPeriod, physicalCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
    physicalLatticeEquiv_apply]
  by_cases hα : α = 0
  · subst α
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, Fin.succ_ne_zero, eq_comm]
    · rw [spatialRealChange_spatial, hv, hs, spatialPiCoordinates_apply]
      simp
  · rw [spatialRealChange_other _ _ _ _ hα]
    simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, physicalSpatialTranslate_imaginary _ _ _ hα, hα]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_ExtendedCurrentFacts
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem extendedPhysicalLatticeCurrent_cellPeriod {d m : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (j : Fin (d + 1))
    (hfreq : ∀ k, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k))
      (R (EuclideanSpace.single (finSuccEquiv d j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v (x + physicalCellPeriod c R j) =
      extendedPhysicalLatticeCurrent R h a ha κ cR cI v x := by
  rw [physicalCellPeriod_eq]
  have hp := extendedPhysicalLatticeCurrent_periodic R h a ha κ cR cI v
    (finSuccEquiv d j) hfreq
    (x - physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)))
  exact hp.symm.trans (congrArg (extendedPhysicalLatticeCurrent R h a ha κ cR cI v)
    (sub_add_cancel x _))

theorem extendedPhysicalBackground_cellPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (j : Fin (d + 1)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    extendedPhysicalBackground d a ha (x + physicalCellPeriod c R j) =
      extendedPhysicalBackground d a ha x := by
  rw [physicalCellPeriod_eq]
  have hp := extendedPhysicalBackground_periodic d a ha
    ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1))
    (x - physicalSpatialTranslate ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1)))
  exact hp.symm.trans (congrArg (extendedPhysicalBackground d a ha) (sub_add_cancel x _))

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Hessian
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise

theorem spatial_coordinateVector_eq_packetEmbedding {d : ℕ} (j : Fin (d + 1)) :
    (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, (0 : Fin 3)) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) =
      spatialPacketEmbedding d (EuclideanSpace.single (finSuccEquiv d j) 1) 0 := by
  rw [spatialPacketEmbedding_eq_coordinates, spatialPiCoordinates_single]
  ext ⟨i, α⟩
  fin_cases α <;> simp [OAI.Analysis.PDE.Dirichlet.coordinateVector, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
    OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply, Pi.single_apply, eq_comm]

theorem fiberEmbedding_add_packetEmbedding_real {d : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) (v : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (y + spatialPacketEmbedding d v 0) =
      OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y - physicalSpatialTranslate v := by
  rw [spatialPacketEmbedding_eq_coordinates]
  ext ⟨i, α⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · fin_cases α <;> simp [OAI.Analysis.PDE.Green.fiberEmbedding_apply_zero, physicalSpatialTranslate_time,
      physicalSpatialTranslate_imaginary]
  · fin_cases α <;> simp [OAI.Analysis.PDE.Green.fiberEmbedding_apply_succ, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
      OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply, physicalSpatialTranslate_spatial,
      physicalSpatialTranslate_imaginary, spatialPiCoordinates_apply]

theorem physicalCellPeriod_to_fiberPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (j : Fin (d + 1)) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z
      (y + spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)))) =
        u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) := by
  rw [spatial_coordinateVector_eq_packetEmbedding, spatialPacketEmbedding_lattice,
    fiberEmbedding_add_packetEmbedding_real]
  simpa only [physicalCellPeriod_eq, sub_eq_add_neg] using hp j (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_PeriodBasis
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module Function OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem packetSpatialBasis_period {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (j : Fin (d + 1)) :
    (physicalSpatialSplit d).symm (packetSpatialBasis R j, 0) =
      spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) (OAI.Analysis.PDE.Dirichlet.coordinateVector (j, 0)) := by
  rw [spatial_coordinateVector_eq_packetEmbedding, spatialPacketEmbedding_eq_coordinates,
    spatialPiCoordinates_single, spatialFiberEquiv_physicalEmbedding,
    physicalSpatialSplit_symm]
  congr 1
  simp [packetSpatialBasis]

/-- Generator periodicity in the exact side-100 chart supplies the full
lattice-periodicity premise of the scalar comparison and input estimates. -/
theorem latticePeriodic_fiber_of_cell_period {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (physicalSpatialSplit d) (packetSpatialBasis R)
      (fun y => u (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)) := by
  apply latticePeriodic_of_basis_periods
  intro j
  rw [packetSpatialBasis_period]
  exact physicalCellPeriod_to_fiberPeriod c R hp z j

end OAI.Analysis.PDE.Concentration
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
-- module Solutions.OAIQ538LS.PDE_Concentration_ActualEnergy
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian Set
open scoped ContDiff Matrix.Norms.Elementwise

theorem isOpen_physicalEnergyAnnulus (a : ℝ) : IsOpen (physicalEnergyAnnulus a) := by
  have hc := (OAI.Analysis.PDE.Green.contDiff_energyComplexTime 0).continuous.norm
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LocalPeriodicExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Metric OAI.Analysis.PDE.Variational OAI.Analysis.Calculus.SmoothExtension OAI.Analysis.PDE.Green
open scoped Topology ContDiff Manifold

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]

/-- A compact subset of a smooth open patch admits a compactly supported
cutoff equal to one on a neighborhood, with the product extending smoothly
even when the original function is not smooth outside the patch. -/
theorem exists_compact_localizing_weight {C U : Set E} (hC : IsCompact C)
    (hU : IsOpen U) (hCU : C ⊆ U) {u : E → ℝ} (hu : ContDiffOn ℝ ∞ u U) :
    ∃ ρ : E → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ x ∈ C, ρ =ᶠ[𝓝 x] (fun _ => 1)) ∧
      ContDiff ℝ ∞ (fun x => ρ x * u x) := by
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ :=
    OAI.Analysis.PDE.Green.exists_smooth_cutoff_near_compact hC hU hCU (k := ⊤)
  obtain ⟨R, hR, hCR⟩ := hC.isBounded.exists_pos_norm_le
  have hsub : C ⊆ interior (closedBall (0 : E) (R + 1)) := by
    intro x hx
    apply isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall
    simp only [mem_ball, dist_zero_right]
    linarith [hCR x hx]
  obtain ⟨β, hβone, hβzero, hβrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E)) hC.isClosed hsub
      (n := (⊤ : ℕ∞))
  have hβ : ContDiff ℝ ∞ β := contMDiff_iff_contDiff.mp β.contMDiff
  have hβc : HasCompactSupport β :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + 1)) hβzero
  refine ⟨fun x => χ x * β x, hχ.mul hβ, hβc.mul_left,
    fun x => mul_nonneg (hχrange x).1 (hβrange x).1, ?_, ?_⟩
  · intro x hx
    filter_upwards [hχone x hx, hβone.filter_mono (nhds_le_nhdsSet hx)] with y hy hz
    rw [hy, hz, one_mul]
  · have hf := OAI.Analysis.PDE.Green.contDiff_cutoff_smul hU hχ hχzero hu
    simpa only [smul_eq_mul, mul_right_comm] using hf.mul hβ

/-- Local smoothness near a compact set of representatives gives a genuine
global periodic extension near all its lattice translates. This constructs
an extension only near the selected compact set; no behavior across a
degenerating parameter boundary is assumed. -/
theorem exists_periodic_extension_near_compact
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {C U : Set E} (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u U)
    (huper : ∀ x z, u (x + L z) = u x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x z, g (x + L z) = g x) ∧
      ∀ x, (∃ z, x + L z ∈ C) → g =ᶠ[𝓝 x] u := by
  obtain ⟨ρ, hρ, hρc, hρ0, hρone, hρu⟩ := exists_compact_localizing_weight hC hU hCU hu
  let D := OAI.Analysis.PDE.Variational.discretePeriodization L ρ
  let B := OAI.Analysis.PDE.Variational.discretePeriodization L (fun x => ρ x * u x)
  have hDc : ContDiff ℝ ∞ D := OAI.Analysis.PDE.Variational.contDiff_discretePeriodization L hL hρ hρc
  have hBc : ContDiff ℝ ∞ B := OAI.Analysis.PDE.Variational.contDiff_discretePeriodization L hL hρu hρc.mul_right
  have hB (x : E) : B x = D x * u x := by
    calc
      B x = ∑' z, ρ (x + L z) * u x := by
        apply tsum_congr
        intro z
        exact congrArg (fun t : ℝ => ρ (x + L z) * t) (huper x z)
      _ = D x * u x := by rw [tsum_mul_right]; rfl
  refine ⟨fun x => OAI.Analysis.Calculus.SmoothExtension.smoothReciprocal (D x) * B x,
    (OAI.Analysis.Calculus.SmoothExtension.contDiff_smoothReciprocal.comp hDc).mul hBc, ?_, ?_⟩
  · intro x z
    simp only [D, B, OAI.Analysis.PDE.Variational.discretePeriodization_add]
  · rintro x ⟨z, hz⟩
    have he : (fun y => ρ (y + L z)) =ᶠ[𝓝 x] (fun _ => 1) :=
      (hρone _ hz).comp_tendsto (continuous_id.add continuous_const).continuousAt
    filter_upwards [he] with y hy
    have hD1 : 1 ≤ D y := by
      rw [← hy]
      exact (OAI.Analysis.Calculus.SmoothExtension.summable_discrete_translates L hL hρc y).le_tsum z (fun j _ => hρ0 _)
    rw [hB, ← mul_assoc, OAI.Analysis.Calculus.SmoothExtension.smoothReciprocal_mul hD1, one_mul]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_LocalLatticeExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem finite_splitLatticeShift_norm (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (R : ℝ) : {z : Submodule.span ℤ (Set.range b) | ‖splitLatticeShift e b z‖ ≤ R}.Finite := by
  let A : E →L[ℝ] P := (ContinuousLinearMap.fst ℝ P V).comp e.toContinuousLinearMap
  have hf := ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := (0 : P))
    (r := ‖A‖ * R))
  apply (hf.preimage Subtype.val_injective.injOn).subset
  intro z hz
  refine ⟨?_, z.property⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hAz : A (splitLatticeShift e b z) = z := by simp [A, splitLatticeShift]
  rw [← hAz]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg A))

/-- Smooth local data on a full periodic cylinder can be extended near any
compact transverse part, preserving the exact lattice and every derivative
there. The extension is constructed separately for each compact part. -/
theorem exists_smooth_lattice_extension_near
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {U : Set E} (hU : IsOpen U)
    (hCU : ∀ x, (e x).2 ∈ C → x ∈ U)
    (u : E → ℝ) (hu : ContDiffOn ℝ ∞ u U) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀ x, (e x).2 ∈ C → g =ᶠ[𝓝 x] u := by
  let K := e.symm '' (parallelepiped b ×ˢ C)
  have hK : IsCompact K := (b.parallelepiped.isCompact.prod hC).image e.symm.continuous
  have hKU : K ⊆ U := by
    rintro x ⟨⟨p, v⟩, hp, rfl⟩
    exact hCU _ (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp.2)
  have hshift (x : E) (z : Submodule.span ℤ (Set.range b)) :
      x + splitLatticeShift e b z = e.symm ((e x).1 + (z : P), (e x).2) := by
    apply e.injective
    simp only [splitLatticeShift, map_add, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> simp
  obtain ⟨g, hg, hgp, hgu⟩ := exists_periodic_extension_near_compact
    (splitLatticeShift e b) (finite_splitLatticeShift_norm e b) hK hU hKU u hu
    (fun x z => by rw [hshift]; exact huper x z)
  refine ⟨g, hg, ?_, ?_⟩
  · intro x z
    rw [← hshift]
    exact hgp x z
  · intro x hx
    apply hgu
    refine ⟨-ZSpan.floor b (e x).1, ?_⟩
    rw [hshift]
    apply mem_image_of_mem
    refine ⟨?_, hx⟩
    simpa only [ZSpan.fract_apply, Submodule.coe_neg, sub_eq_add_neg] using
      ZSpan.fundamentalDomain_subset_parallelepiped b (ZSpan.fract_mem_fundamentalDomain b (e x).1)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_VectorExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

/-- The scalar periodic germ-extension construction applies coordinatewise
to every finite-dimensional coefficient field. This includes the Jacobian,
second derivative, and background Hessian fields of the moving-domain PDE. -/
theorem exists_smooth_lattice_vector_extension_near
    {E P V F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {U : Set E} (hU : IsOpen U)
    (hCU : ∀ x, (e x).2 ∈ C → x ∈ U)
    (u : E → F) (hu : ContDiffOn ℝ ∞ u U) (huper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b u) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g ∧
      ∀ x, (e x).2 ∈ C → g =ᶠ[𝓝 x] u := by
  let A : F ≃L[ℝ] (Fin (finrank ℝ F) → ℝ) :=
    (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  have hc (i : Fin (finrank ℝ F)) : ContDiffOn ℝ ∞ (fun x => A (u x) i) U := by
    let ev : (Fin (finrank ℝ F) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact ev.contDiff.comp_contDiffOn (A.contDiff.comp_contDiffOn hu)
  have hp (i : Fin (finrank ℝ F)) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => A (u x) i) :=
    huper.comp (fun v => A v i)
  choose g hg hgp hgu using fun i =>
    exists_smooth_lattice_extension_near e b hC hU hCU (fun x => A (u x) i) (hc i) (hp i)
  refine ⟨fun x => A.symm (fun i => g i x), A.symm.contDiff.comp (contDiff_pi.mpr hg), ?_, ?_⟩
  · intro x l
    apply congrArg A.symm
    funext i
    exact hgp i x l
  · intro x hx
    have he : ∀ᶠ y in 𝓝 x, ∀ i, g i y = A (u y) i :=
      Filter.eventually_all.mpr (fun i => hgu i x hx)
    filter_upwards [he] with y hy
    exact A.symm_apply_eq.mpr (funext hy)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_ParameterExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

variable {Z E P V F ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem parameter_latticePeriodic_iff (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : Z × E → F) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (parameterLatticeSplit e) b f ↔
      ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (z,x)) := by
  constructor
  · intro hf z x l
    exact hf (z,x) l
  · intro hf p l
    exact hf p.1 p.2 l

/-- Compact-parameter, compact-transverse extension of local smooth
periodic coefficient fields. The extension preserves the full joint germ. -/
theorem exists_smooth_parameter_lattice_extension
    [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {T : Set Z} (hT : IsCompact T) {C : Set V} (hC : IsCompact C)
    {U : Set (Z × E)} (hU : IsOpen U)
    (hCU : ∀ z ∈ T, ∀ x, (e x).2 ∈ C → (z,x) ∈ U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f U)
    (hfp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (z,x))) :
    ∃ g : Z × E → F, ContDiff ℝ ∞ g ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => g (z,x))) ∧
      ∀ z ∈ T, ∀ x, (e x).2 ∈ C → g =ᶠ[𝓝 (z,x)] f := by
  obtain ⟨g, hg, hgp, hgf⟩ := OAI.Analysis.PDE.Concentration.exists_smooth_lattice_vector_extension_near
    (parameterLatticeSplit e) b (hT.prod hC) hU
    (fun p hp => hCU p.1 hp.1 p.2 hp.2) f hf
    ((parameter_latticePeriodic_iff e b f).mpr hfp)
  exact ⟨g, hg, (parameter_latticePeriodic_iff e b g).mp hgp,
    fun z hz x hx => hgf (z,x) ⟨hz,hx⟩⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PhysicalTrivialization
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff

theorem physicalFiberTransport_self {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    physicalFiberTransport a τ τ q = q := by
  have hr := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht (hq.trans (by norm_num))
  exact OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ q ha.ne' hr.1 hr.2

theorem physicalFiberTransport_inverse {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ₀ q ≤ 0) :
    physicalFiberTransport a τ τ₀ (physicalFiberTransport a τ₀ τ q) = q := by
  have hu := physicalFiberCoordinates_mem_parameter_ball a τ₀ hq
  unfold physicalFiberTransport
  rw [OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse a τ _ ha.ne'
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)]
  exact physicalFiberTransport_self a τ₀ ha ht₀ hq

theorem contDiffAt_physicalCoordinates_joint {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalFiberCoordinates a p.1 p.2)
      (τ, q) := by
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | none =>
    exact (((OAI.Analysis.Calculus.Current.contDiffAt_phi_real _ hY).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp (τ, q)
      (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).contDiffAt).div_const _
  | some i =>
    exact ((OAI.Analysis.Calculus.Current.contDiffAt_ratio _ hY i).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp (τ, q)
      (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).contDiffAt

theorem contDiffAt_physicalFiberTransport_joint {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ₀ q ≤ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberTransport a τ₀ p.1 p.2)
      (τ, q) := by
  have hu := physicalFiberCoordinates_mem_parameter_ball a τ₀ hq
  have hr := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ₀ ha ht₀ (hq.trans (by norm_num))
  have hc := (contDiffAt_physicalCoordinates_joint a τ₀ q hr.1).comp (τ, q)
    (contDiffAt_const.prodMk contDiffAt_snd)
  exact (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a τ _ (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)).restrict_scalars ℝ).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp
    (τ, q) (contDiffAt_fst.prodMk hc)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PaddedTrivialization
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff

theorem paddedPhysicalTransport_inverse (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    paddedPhysicalTransport d a τ τ₀ (paddedPhysicalTransport d a τ₀ τ x) = x := by
  apply (paddedPhysicalSplit d).injective
  rw [paddedPhysicalTransport_split, paddedPhysicalTransport_split,
    physicalFiberTransport_inverse a τ₀ τ ha ht₀ ht hx]

theorem paddedPhysicalTransport_self (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) : paddedPhysicalTransport d a τ τ x = x := by
  apply (paddedPhysicalSplit d).injective
  rw [paddedPhysicalTransport_split, physicalFiberTransport_self a τ ha ht hx]

theorem contDiffAt_paddedPhysicalTransport_joint (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      paddedPhysicalTransport d a τ₀ p.1 p.2) (τ,x) := by
  have hp : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (p.1, (paddedPhysicalSplit d p.2).2)) := by fun_prop
  have hq := (contDiffAt_physicalFiberTransport_joint a τ₀ τ ha ht₀ hx).comp (τ,x) hp.contDiffAt
  have hr : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (paddedPhysicalSplit d p.2).1) := by fun_prop
  exact (paddedPhysicalSplit d).symm.contDiff.contDiffAt.comp (τ,x) (hr.contDiffAt.prodMk hq)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_TransportJets
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

/-- The physical transport commutes with every translation in both real
periodic factors, not merely with a selected lattice basis. -/
theorem paddedPhysicalTransport_add (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
    (p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :
    paddedPhysicalTransport d a τ₀ τ (x + (paddedPhysicalSplit d).symm (p,0)) =
      paddedPhysicalTransport d a τ₀ τ x + (paddedPhysicalSplit d).symm (p,0) := by
  apply (paddedPhysicalSplit d).injective
  simp only [paddedPhysicalTransport_split, map_add, ContinuousLinearEquiv.apply_symm_apply,
    Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero]

/-- The base transport is the identity as a germ even at the spatial
boundary. This is stronger than equality restricted to the closed fiber. -/
theorem paddedPhysicalTransport_self_germ (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) :
    paddedPhysicalTransport d a τ τ =ᶠ[𝓝 x] id := by
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (hx.trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hp : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 => (paddedPhysicalSplit d y).2) :=
    continuous_snd.comp (paddedPhysicalSplit d).continuous
  have hn := hp.continuousAt.preimage_mem_nhds ((OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ).mem_nhds hreg)
  filter_upwards [hn] with y hy
  apply (paddedPhysicalSplit d).injective
  rw [paddedPhysicalTransport_split]
  exact Prod.ext rfl (OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ _ ha.ne' hy.1 hy.2)

theorem paddedPhysicalTransport_self_fderiv (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) :
    fderiv ℝ (paddedPhysicalTransport d a τ τ) x = ContinuousLinearMap.id ℝ _ := by
  rw [(paddedPhysicalTransport_self_germ d a τ ha ht hx).fderiv_eq, fderiv_id]

theorem paddedPhysicalTransport_self_second_fderiv (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) :
    fderiv ℝ (fderiv ℝ (paddedPhysicalTransport d a τ τ)) x = 0 := by
  rw [((paddedPhysicalTransport_self_germ d a τ ha ht hx).fderiv (𝕜 := ℝ)).fderiv_eq]
  have he : fderiv ℝ (id : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) =
      fun _ => ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) := funext (fun _ => fderiv_id)
  rw [he]
  exact (hasFDerivAt_const (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) x).fderiv

theorem physicalTransportJ_base (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) :
    physicalTransportJ d a τ (τ,x) = ContinuousLinearMap.id ℝ _ := by
  unfold physicalTransportJ
  rw [paddedPhysicalTransport_self d a τ ha ht hx]
  exact paddedPhysicalTransport_self_fderiv d a τ ha ht hx

theorem physicalTransportK_base (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ x ≤ 0) :
    physicalTransportK d a τ (τ,x) = 0 := by
  unfold physicalTransportK
  rw [paddedPhysicalTransport_self d a τ ha ht hx]
  exact paddedPhysicalTransport_self_second_fderiv d a τ ha ht hx

theorem contDiffAt_spatial_fderiv {Z E F : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Z × E → F} {p : Z × E} (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (fun q : Z × E => fderiv ℝ (fun y => f (q.1,y)) q.2) p := by
  have hg : ContDiffAt ℝ ∞ (fun q : (Z × E) × E => f (q.1.1,q.2)) (p,p.2) :=
    hf.comp (p,p.2) ((contDiffAt_fst.comp (p,p.2) contDiffAt_fst).prodMk contDiffAt_snd)
  exact hg.fderiv contDiffAt_snd (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)

theorem paddedPhysicalTransport_fderiv_add (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
    (p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :
    fderiv ℝ (paddedPhysicalTransport d a τ₀ τ) (x + (paddedPhysicalSplit d).symm (p,0)) =
      fderiv ℝ (paddedPhysicalTransport d a τ₀ τ) x := by
  rw [← fderiv_comp_add_right]
  have he := funext (fun y => paddedPhysicalTransport_add d a τ₀ τ y p)
  rw [he, fderiv_add_const]

theorem paddedPhysicalTransport_second_fderiv_add (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
    (p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :
    fderiv ℝ (fderiv ℝ (paddedPhysicalTransport d a τ₀ τ))
        (x + (paddedPhysicalSplit d).symm (p,0)) =
      fderiv ℝ (fderiv ℝ (paddedPhysicalTransport d a τ₀ τ)) x := by
  rw [← fderiv_comp_add_right]
  exact congrArg (fun f => fderiv ℝ f x)
    (funext (fun y => paddedPhysicalTransport_fderiv_add d a τ₀ τ y p))

theorem physicalTransportJ_add (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
    (p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :
    physicalTransportJ d a τ₀ (τ, x + (paddedPhysicalSplit d).symm (p,0)) =
      physicalTransportJ d a τ₀ (τ,x) := by
  simp only [physicalTransportJ, paddedPhysicalTransport_add,
    paddedPhysicalTransport_fderiv_add]

theorem physicalTransportK_add (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
    (p : (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)) :
    physicalTransportK d a τ₀ (τ, x + (paddedPhysicalSplit d).symm (p,0)) =
      physicalTransportK d a τ₀ (τ,x) := by
  simp only [physicalTransportK, paddedPhysicalTransport_add,
    paddedPhysicalTransport_second_fderiv_add]

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_TransportRegular
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

theorem isOpen_jointPhysicalRegular (d : ℕ) :
    IsOpen {p : ℂ × (Option (Fin d) → ℂ) | p.2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain p.1} := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hY : ContinuousAt (fun q : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalEmbedding q.1 q.2 none) p := by
    exact ((continuous_apply none).comp (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).continuous).continuousAt
  have hD : ContinuousAt (fun q : ℂ × (Option (Fin d) → ℂ) =>
      OAI.Analysis.Calculus.Current.fiberDenominator (OAI.Analysis.Calculus.Current.ratio (OAI.Analysis.Calculus.Current.physicalEmbedding q.1 q.2))) p := by
    have hc : ContDiffAt ℝ ∞ (fun z : OAI.Analysis.Calculus.Current.Index d → ℂ => OAI.Analysis.Calculus.Current.fiberDenominator (OAI.Analysis.Calculus.Current.ratio z))
        (OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2) := by
      have hs : ContDiffAt ℝ ∞ (fun z : OAI.Analysis.Calculus.Current.Index d → ℂ => OAI.Analysis.Calculus.Current.fiberQuadratic (OAI.Analysis.Calculus.Current.ratio z))
          (OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2) := by
        apply ContDiffAt.sum
        intro i _
        exact ((OAI.Analysis.Calculus.Current.contDiffAt_ratio _ hp.1 i).mul (OAI.Analysis.Calculus.Current.contDiffAt_ratio _ hp.1 i)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
      exact contDiffAt_const.add (hs.div_const 2)
    exact (hc.comp p (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).contDiffAt).continuousAt
  exact inter_mem (hY.eventually_ne hp.1) (hD.eventually_ne hp.2)

theorem contDiffAt_physicalFiberTransport_regular {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    {q : Option (Fin d) → ℂ} (hq : q ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ₀) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberTransport a τ₀ p.1 p.2)
      (τ,q) := by
  have hc := (contDiffAt_physicalCoordinates_joint a τ₀ q hq.1).comp (τ,q)
    (contDiffAt_const.prodMk contDiffAt_snd)
  have hD : OAI.Analysis.Calculus.Current.fiberDenominator (fun i => OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ q (some i)) ≠ 0 := hq.2
  exact (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a τ _ hD).restrict_scalars ℝ).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp
    (τ,q) (contDiffAt_fst.prodMk hc)

theorem contDiffAt_physicalFiberTransport_reverse_regular {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    {q : Option (Fin d) → ℂ} (hq : q ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberTransport a p.1 τ₀ p.2)
      (τ,q) := by
  have hD : OAI.Analysis.Calculus.Current.fiberDenominator (fun i => OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q (some i)) ≠ 0 := hq.2
  exact (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ₀ _ hD).restrict_scalars ℝ).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp
    (τ,q) (contDiffAt_physicalCoordinates_joint a τ q hq.1)

theorem contDiffAt_paddedPhysicalTransport_regular (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hx : (paddedPhysicalSplit d x).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ₀) :
    ContDiffAt ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      paddedPhysicalTransport d a τ₀ p.1 p.2) (τ,x) := by
  have hp : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (p.1, (paddedPhysicalSplit d p.2).2)) := by fun_prop
  have hq := (contDiffAt_physicalFiberTransport_regular a τ₀ τ hx).comp (τ,x) hp.contDiffAt
  have hr : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (paddedPhysicalSplit d p.2).1) := by fun_prop
  exact (paddedPhysicalSplit d).symm.contDiff.contDiffAt.comp (τ,x) (hr.contDiffAt.prodMk hq)

theorem contDiffAt_paddedPhysicalTransport_reverse_regular (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hx : (paddedPhysicalSplit d x).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ) :
    ContDiffAt ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      paddedPhysicalTransport d a p.1 τ₀ p.2) (τ,x) := by
  have hp : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (p.1, (paddedPhysicalSplit d p.2).2)) := by fun_prop
  have hq := (contDiffAt_physicalFiberTransport_reverse_regular a τ₀ τ hx).comp (τ,x) hp.contDiffAt
  have hr : ContDiff ℝ ∞ (fun p : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (paddedPhysicalSplit d p.2).1) := by fun_prop
  exact (paddedPhysicalSplit d).symm.contDiff.contDiffAt.comp (τ,x) (hr.contDiffAt.prodMk hq)

theorem isOpen_transportRegularDomain (d : ℕ) (a : ℝ) (τ₀ : ℂ) :
    IsOpen (transportRegularDomain d a τ₀) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have hsource : IsOpen {q : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 |
      (paddedPhysicalSplit d q.2).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain τ₀} :=
    (OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ₀).preimage (by fun_prop)
  have htarget : ContinuousAt (fun q : ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      (q.1, (paddedPhysicalSplit d (paddedPhysicalTransport d a τ₀ q.1 q.2)).2)) p := by
    exact continuousAt_fst.prodMk
      ((continuous_snd.comp (paddedPhysicalSplit d).continuous).continuousAt.comp
        (contDiffAt_paddedPhysicalTransport_regular d a τ₀ p.1 hp.1).continuousAt)
  exact inter_mem (hsource.mem_nhds hp.1)
    (htarget.preimage_mem_nhds ((isOpen_jointPhysicalRegular d).mem_nhds hp.2))

theorem closedFiber_mem_transportRegularDomain (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    (τ,x) ∈ transportRegularDomain d a τ₀ := by
  constructor
  · exact OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ₀ ha ht₀
      (hx.trans (show (0 : ℝ) ≤ 1 by norm_num))
  · have hy : paddedPhysicalDefining d a τ (paddedPhysicalTransport d a τ₀ τ x) ≤ 0 := by
      rwa [paddedPhysicalTransport_defining d a τ₀ τ ha ht hx]
    exact OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (hy.trans (show (0 : ℝ) ≤ 1 by norm_num))

theorem contDiffOn_physicalTransportJ (d : ℕ) (a : ℝ) (τ₀ : ℂ) :
    ContDiffOn ℝ ∞ (physicalTransportJ d a τ₀) (transportRegularDomain d a τ₀) := by
  intro p hp
  have hr := contDiffAt_spatial_fderiv
    (contDiffAt_paddedPhysicalTransport_reverse_regular d a τ₀ p.1 hp.2)
  exact (hr.comp p (contDiffAt_fst.prodMk
    (contDiffAt_paddedPhysicalTransport_regular d a τ₀ p.1 hp.1))).contDiffWithinAt

theorem contDiffOn_physicalTransportK (d : ℕ) (a : ℝ) (τ₀ : ℂ) :
    ContDiffOn ℝ ∞ (physicalTransportK d a τ₀) (transportRegularDomain d a τ₀) := by
  intro p hp
  have hr := contDiffAt_spatial_fderiv (contDiffAt_spatial_fderiv
    (contDiffAt_paddedPhysicalTransport_reverse_regular d a τ₀ p.1 hp.2))
  exact (hr.comp p (contDiffAt_fst.prodMk
    (contDiffAt_paddedPhysicalTransport_regular d a τ₀ p.1 hp.1))).contDiffWithinAt

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_TransportExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

/-- Actual globally smooth periodic extensions of the moving-fiber
Jacobian and second derivative, equal as joint germs along all base-fiber
points and compact admissible parameters. -/
theorem exists_packetTransport_extensions (d : ℕ) (a : ℝ)
    (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (ha : 0 < a) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)))
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (hTreg : ∀ z ∈ T, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    ∃ (J : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →
        OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
      (K : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →
        OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4),
      ContDiff ℝ ∞ J ∧ ContDiff ℝ ∞ K ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => J (z,x))) ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => K (z,x))) ∧
      ∀ z ∈ T, ∀ x, paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 →
        J =ᶠ[𝓝 (z,x)] packetTransportJ d a z₀ ∧
        K =ᶠ[𝓝 (z,x)] packetTransportK d a z₀ := by
  let C : Set (Option (Fin d) → ℂ) :=
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) q ≤ 0}
  have hC : IsCompact C := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀ 0 (by norm_num)
  let Ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℂ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
    fun p => (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)
  have hΨ : ContDiff ℝ ∞ Ψ := ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
  let U := Ψ ⁻¹' transportRegularDomain d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
  have hU : IsOpen U := (isOpen_transportRegularDomain d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)).preimage hΨ.continuous
  have hCU (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ T) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
      (hx : (paddedPhysicalSplit d x).2 ∈ C) : (z,x) ∈ U :=
    closedFiber_mem_transportRegularDomain d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z)
      ha hz₀ (hTreg z hz) hx
  have hJ : ContDiffOn ℝ ∞ (packetTransportJ d a z₀) U :=
    (contDiffOn_physicalTransportJ d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)).comp hΨ.contDiffOn (fun _ hx => hx)
  have hK : ContDiffOn ℝ ∞ (packetTransportK d a z₀) U :=
    (contDiffOn_physicalTransportK d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)).comp hΨ.contDiffOn (fun _ hx => hx)
  have hpJ (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => packetTransportJ d a z₀ (z,x)) := by
    apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
    intro i x
    exact physicalTransportJ_add d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x (b i)
  have hpK (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => packetTransportK d a z₀ (z,x)) := by
    apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
    intro i x
    exact physicalTransportK_add d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x (b i)
  obtain ⟨J, hJs, hJp, hJe⟩ := exists_smooth_parameter_lattice_extension
    (paddedPhysicalSplit d) b hT hC hU hCU (packetTransportJ d a z₀) hJ hpJ
  obtain ⟨K, hKs, hKp, hKe⟩ := exists_smooth_parameter_lattice_extension
    (paddedPhysicalSplit d) b hT hC hU hCU (packetTransportK d a z₀) hK hpK
  exact ⟨J,K,hJs,hKs,hJp,hKp,fun z hz x hx => ⟨hJe z hz x hx,hKe z hz x hx⟩⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_PulledCoefficients
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem latticePeriodic_comp_paddedPhysicalTransport (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)))
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → F} (hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b f) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => f (paddedPhysicalTransport d a τ₀ τ x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  change f (paddedPhysicalTransport d a τ₀ τ (x + (paddedPhysicalSplit d).symm (b i,0))) =
    f (paddedPhysicalTransport d a τ₀ τ x)
  rw [paddedPhysicalTransport_add]
  exact latticePeriodic_basis_add (paddedPhysicalSplit d) b hf i _

/-- A globally smooth periodic physical coefficient pulled to the base
fiber has a globally smooth periodic extension near every compact set of
parameters and all closed base-fiber points. -/
theorem exists_pullPhysicalCoefficient_extension [FiniteDimensional ℝ F]
    (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ha : 0 < a) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    (b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)))
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → F)
    (hf : ContDiff ℝ ∞ f)
    (hfp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => f (z,x))) :
    ∃ g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → F,
      ContDiff ℝ ∞ g ∧ (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => g (z,x))) ∧
      ∀ z ∈ T, ∀ x, paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 →
        g =ᶠ[𝓝 (z,x)] pullPhysicalCoefficient d a z₀ f := by
  let C : Set (Option (Fin d) → ℂ) :=
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) q ≤ 0}
  have hC : IsCompact C := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀ 0 (by norm_num)
  let U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) :=
    {p | (paddedPhysicalSplit d p.2).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain (OAI.Analysis.PDE.Green.energyComplexTime z₀)}
  have hU : IsOpen U := (OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain (OAI.Analysis.PDE.Green.energyComplexTime z₀)).preimage (by fun_prop)
  have hCU (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (_ : z ∈ T) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)
      (hx : (paddedPhysicalSplit d x).2 ∈ C) : (z,x) ∈ U :=
    OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀
      (hx.trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hcomp : ContDiffOn ℝ ∞ (pullPhysicalCoefficient d a z₀ f) U := by
    intro p hp
    have hc : ContDiff ℝ ∞ (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
        (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
    have hΦ := (contDiffAt_paddedPhysicalTransport_regular d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
      (OAI.Analysis.PDE.Green.energyComplexTime p.1) hp).comp p hc.contDiffAt
    exact (hf.contDiffAt.comp p (contDiffAt_fst.prodMk hΦ)).contDiffWithinAt
  exact exists_smooth_parameter_lattice_extension (paddedPhysicalSplit d) b hT hC hU hCU
    (pullPhysicalCoefficient d a z₀ f) hcomp
    (fun z => latticePeriodic_comp_paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
      (OAI.Analysis.PDE.Green.energyComplexTime z) b (hfp z))

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_Coefficients
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem contDiff_packetPaddedEmbedding (n : ℕ) : ContDiff ℝ ∞ (packetPaddedEmbedding n) :=
  (OAI.Analysis.PDE.Green.contDiff_fiberEmbedding (n + 2) 3 ∞).comp
    (contDiff_fst.prodMk ((dropFourth (n + 2)).contDiff.comp contDiff_snd))

theorem contDiff_packetPaddedBackground (n : ℕ) (a : ℝ) (ha : 0 < a) (lam : ℝ) :
    ContDiff ℝ ∞ (packetPaddedBackground n a ha lam) :=
  contDiff_const.mul ((OAI.Analysis.PDE.Concentration.contDiff_extendedPhysicalBackground (n + 1) a ha).comp
    (contDiff_packetPaddedEmbedding n))

attribute [local instance] OAI.Analysis.Fourier.WavePackets.instNormedAddCommGroupMatrixQuaternionRealOfFintype_solutions_1
attribute [local instance] OAI.Analysis.Fourier.WavePackets.instNormedSpaceRealMatrixQuaternion_solutions_1
theorem contDiff_packetPaddedSource {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ) (lam : ℝ) :
    ContDiff ℝ ∞ (packetPaddedSource R h a ha κ cR cI v lam) := by
  have hA : ContDiff ℝ ∞ (fun p =>
      (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v (packetPaddedEmbedding n p) :
        Fin (n + 3) → Fin (n + 3) → Quaternion ℝ)) :=
    (OAI.Analysis.PDE.Concentration.contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v).comp
      (contDiff_packetPaddedEmbedding n)
  exact contDiff_const.mul ((OAI.Analysis.PDE.Green.contDiff_quaternion_real ∞).comp
    ((contDiff_apply_apply ℝ (Quaternion ℝ) 0 0).comp hA))

theorem packetPaddedBackground_periodic {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (fun x => packetPaddedBackground n a ha lam (z,x)) := by
  apply latticePeriodic_dropFourth (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)
    (f := fun y => lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y))
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_fiber_of_cell_period (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R
    (u := fun x => lam * OAI.Analysis.PDE.Concentration.extendedPhysicalBackground (n + 1) a ha x) (z := z)
  intro j x
  rw [OAI.Analysis.PDE.Concentration.extendedPhysicalBackground_cellPeriod (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R a ha j x]

theorem packetPaddedSource_periodic {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (fun x => packetPaddedSource R h a ha κ cR cI v lam (z,x)) := by
  apply latticePeriodic_dropFourth (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)
    (f := fun y => lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v
      (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re)
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_fiber_of_cell_period (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R
    (u := fun x => lam * (OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent R h a ha κ cR cI v x 0 0).re) (z := z)
  intro j x
  rw [OAI.Analysis.PDE.Concentration.extendedPhysicalLatticeCurrent_cellPeriod (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R h a ha κ cR cI v j
    (fun i => hfreq i j) x]

theorem contDiff_packetPaddedBackgroundHessian (n : ℕ) (a : ℝ) (ha : 0 < a) (lam : ℝ) :
    ContDiff ℝ ∞ (packetPaddedBackgroundHessian n a ha lam) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact contDiffAt_spatial_fderiv (contDiffAt_spatial_fderiv
    (contDiff_packetPaddedBackground n a ha lam).contDiffAt)

theorem packetPaddedBackgroundHessian_periodic {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (fun x => packetPaddedBackgroundHessian n a ha lam (z,x)) :=
  (packetPaddedBackground_periodic R a ha lam z).fderiv.fderiv

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_CoefficientExtensions
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

/-- The background Hessian and source in the pulled-back packet equation
admit actual smooth periodic coefficient extensions. -/
theorem exists_packet_data_extensions {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T) :
    ∃ (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →
        OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] ℝ)
      (F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ),
      ContDiff ℝ ∞ B ∧ ContDiff ℝ ∞ F ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
        (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => B (z,x))) ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
        (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => F (z,x))) ∧
      ∀ z ∈ T, ∀ x, paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 →
        B =ᶠ[𝓝 (z,x)] pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedBackgroundHessian n a ha lam) ∧
        F =ᶠ[𝓝 (z,x)] pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedSource R h a ha κ cR cI v lam) := by
  obtain ⟨B, hBs, hBp, hBe⟩ := exists_pullPhysicalCoefficient_extension (n + 1) a z₀ ha hz₀
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) hT
    (packetPaddedBackgroundHessian n a ha lam) (contDiff_packetPaddedBackgroundHessian n a ha lam)
    (packetPaddedBackgroundHessian_periodic R a ha lam)
  obtain ⟨F, hFs, hFp, hFe⟩ := exists_pullPhysicalCoefficient_extension (n + 1) a z₀ ha hz₀
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) hT
    (packetPaddedSource R h a ha κ cR cI v lam) (contDiff_packetPaddedSource R h a hh ha κ cR cI v lam)
    (packetPaddedSource_periodic R h a ha κ cR cI v hfreq lam)
  exact ⟨B,F,hBs,hFs,hBp,hFp,fun z hz x hx => ⟨hBe z hz x hx,hFe z hz x hx⟩⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_HolderDerivative
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Schauder.holderCurveGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.holderCurveSpace
theorem holderNormingEval_bound (i : X ⊕ OAI.Analysis.Normed.Function.Holder.DistinctPairs X) (v : OAI.Analysis.Normed.Function.Holder.HolderMap X F α) :
    ‖holderNormingEval i v‖ ≤ ‖v‖ := by
  cases i with
  | inl x => exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le v x
  | inr q => exact (v.val.2.norm_coe_le_norm q).trans (le_max_right _ _)

theorem holderNormingEval_norm (i : X ⊕ OAI.Analysis.Normed.Function.Holder.DistinctPairs X) :
    ‖holderNormingEval (F := F) (α := α) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa only [one_mul] using holderNormingEval_bound i v

theorem holderNormingEval_norming (v : OAI.Analysis.Normed.Function.Holder.HolderMap X F α) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ i, ‖holderNormingEval i v‖ ≤ C) : ‖v‖ ≤ C := by
  change max ‖v.val.1‖ ‖v.val.2‖ ≤ C
  apply max_le
  · exact (BoundedContinuousFunction.norm_le hC).mpr (fun x => hv (Sum.inl x))
  · exact (BoundedContinuousFunction.norm_le hC).mpr (fun q => hv (Sum.inr q))

theorem holder_quotient_value (v : OAI.Analysis.Normed.Function.Holder.HolderMap X F α) (q : OAI.Analysis.Normed.Function.Holder.DistinctPairs X) :
    v.val.2 q = (dist q.val.1 q.val.2 ^ α)⁻¹ •
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value v q.val.1-OAI.Analysis.Normed.Function.Holder.HolderMap.value v q.val.2) := by
  change v.val.2 q = (dist q.val.1 q.val.2 ^ α)⁻¹ •
    (v.val.1 q.val.1-v.val.1 q.val.2)
  rw [← v.property q,smul_smul,inv_mul_cancel₀
    (Real.rpow_pos_of_pos (dist_pos.mpr q.property) α).ne',one_smul]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_NormingFDeriv
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder

/-- A norming family detects an actual Frechet derivative when the proposed
operator derivative is norm-continuous. The parameter space is arbitrary. -/
theorem hasFDerivAt_of_norming_family
    {Z F G I : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : I → F →L[ℝ] G) (hL : ∀ i, ‖L i‖ ≤ 1)
    (hnorm : ∀ (v : F) (C : ℝ), 0 ≤ C → (∀ i, ‖L i v‖ ≤ C) → ‖v‖ ≤ C)
    {f : Z → F} {g : Z → Z →L[ℝ] F} {U : Set Z} (hU : IsOpen U) {a : Z} (ha : a ∈ U)
    (hg : ContinuousAt g a)
    (hd : ∀ t ∈ U, ∀ i, HasFDerivAt (fun s => L i (f s)) ((L i).comp (g t)) t) :
    HasFDerivAt f (g a) a := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hclose : ∀ᶠ t in 𝓝 a, ‖g t-g a‖ < ε :=
    by simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hg) ε hε
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds ha) hclose)
  filter_upwards [Metric.ball_mem_nhds a hδ] with t ht
  apply hnorm _ _ (mul_nonneg hε.le (norm_nonneg _))
  intro i
  let v : Z → G := fun s => L i (f s) - L i (g a (s-a))
  have hv s (hs : s ∈ ball a δ) :
      HasFDerivAt v ((L i).comp (g s-g a)) s := by
    have hlin : HasFDerivAt (fun s : Z => L i (g a (s-a))) ((L i).comp (g a)) s :=
      ((L i).hasFDerivAt.comp s ((g a).hasFDerivAt.comp s ((hasFDerivAt_id s).sub_const a)))
    simpa only [v,ContinuousLinearMap.comp_sub] using! (hd s (hball hs).1 i).sub hlin
  have hb s (hs : s ∈ ball a δ) : ‖(L i).comp (g s-g a)‖ ≤ ε :=
    ((L i).opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _)).trans
      (by simpa using (hball hs).2.le))
  have h := (convex_ball a δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun s hs => (hv s hs).hasFDerivWithinAt) hb (mem_ball_self hδ) ht
  have heq : L i (f t-f a-g a (t-a)) = v t-v a := by
    simp only [v,map_sub,sub_self,sub_zero]
    abel
  rw [heq]
  exact h

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_HolderFDeriv
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X Z F : Type*} [MetricSpace X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

attribute [local instance] OAI.Analysis.PDE.Schauder.frechetHolderGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.frechetHolderSpace
theorem hasFDerivAt_holder_of_pointwise
    {f : Z → OAI.Analysis.Normed.Function.Holder.HolderMap X F α} {g : Z → Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X F α}
    {U : Set Z} (hU : IsOpen U) {a : Z} (ha : a ∈ U) (hg : ContinuousAt g a)
    (hd : ∀ t ∈ U, ∀ x, HasFDerivAt (fun s => OAI.Analysis.Normed.Function.Holder.HolderMap.value (f s) x)
      (((OAI.Analysis.Normed.Function.Holder.boundedEvaluation x).comp OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM).comp (g t)) t) :
    HasFDerivAt f (g a) a := by
  have heval : ∀ t ∈ U, ∀ i : X ⊕ OAI.Analysis.Normed.Function.Holder.DistinctPairs X,
      HasFDerivAt (fun s => holderNormingEval i (f s)) ((holderNormingEval i).comp (g t)) t := by
    intro t ht i
    cases i with
    | inl x => exact hd t ht x
    | inr q =>
      have h := ((hd t ht q.val.1).sub (hd t ht q.val.2)).const_smul
        ((dist q.val.1 q.val.2 ^ α)⁻¹)
      have he : (fun s => holderNormingEval (Sum.inr q) (f s)) =
          (fun s => (dist q.val.1 q.val.2 ^ α)⁻¹ •
            (OAI.Analysis.Normed.Function.Holder.HolderMap.value (f s) q.val.1-OAI.Analysis.Normed.Function.Holder.HolderMap.value (f s) q.val.2)) := by
        funext s
        exact holder_quotient_value (f s) q
      rw [he]
      convert h using 1
      all_goals try with_reducible_and_instances rfl
      ext z
      exact holder_quotient_value (g t z) q
  exact hasFDerivAt_of_norming_family (f := f) (g := g)
    (holderNormingEval (X := X) (F := F) (α := α))
    holderNormingEval_norm holderNormingEval_norming hU ha hg heval

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Parameter_FDerivative
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {Z E F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasFDerivAt_parameter_slice {f : Z × E → F} {t : Z} {x : E}
    (hf : DifferentiableAt ℝ f (t,x)) :
    HasFDerivAt (fun s => f (s,x))
      ((fderiv ℝ f (t,x)).comp (ContinuousLinearMap.inl ℝ Z E)) t := by
  have hi : HasFDerivAt (fun s : Z => (s,x)) (ContinuousLinearMap.inl ℝ Z E) t := by
    change HasFDerivAt (fun s : Z => (s,x))
      ((ContinuousLinearMap.id ℝ Z).prod (0 : Z →L[ℝ] E)) t
    simpa only [id_eq] using (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  exact hf.hasFDerivAt.comp t hi

theorem parameterFDerivative_eq {f : Z × E → F} {p : Z × E}
    (hf : DifferentiableAt ℝ f p) :
    parameterFDerivative f p =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inl ℝ Z E) :=
  (hasFDerivAt_parameter_slice hf).fderiv

theorem fderiv_space_slice {f : Z × E → F} {p : Z × E}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ (fun x => f (p.1,x)) p.2 =
      (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun x : E => (p.1,x)) (ContinuousLinearMap.inr ℝ Z E) p.2 := by
    change HasFDerivAt (fun x : E => (p.1,x))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) p.2
    simpa only [id_eq] using (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  exact (hf.hasFDerivAt.comp p.2 hi).fderiv

theorem contDiffOn_parameterFDerivative {f : Z × E → F} {U : Set Z}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) :
    ContDiffOn ℝ ∞ (parameterFDerivative f) {p | p.1 ∈ U} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ U} := hU.preimage continuous_fst
  have hd := hf.fderiv_of_isOpen hopen (m := ∞) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact parameterFDerivative_eq ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))

theorem contDiffOn_space_fderiv {f : Z × E → F} {U : Set Z}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) :
    ContDiffOn ℝ ∞ (fun p : Z × E => fderiv ℝ (fun x => f (p.1,x)) p.2)
      {p | p.1 ∈ U} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ U} := hU.preimage continuous_fst
  have hd := hf.fderiv_of_isOpen hopen (m := ∞) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact fderiv_space_slice ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))

theorem contDiff_fixed_parameter_slice {f : Z × E → F} {U : Set Z}
    (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U}) {t : Z} (ht : t ∈ U) :
    ContDiff ℝ ∞ (fun x => f (t,x)) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ht)

end OAI.Analysis.PDE.Schauder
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
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Periodic_HolderBound
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.C2Holder.secondOrderCLM_apply _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_action _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_actionCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinear _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_bilinearCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_listProduct _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_map _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_mapCLM _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.fieldEvaluation_apply _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_holderTranspose _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V F ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- A fixed compact set controls the whole periodic Hölder norm, with
linear dependence on the value and first-derivative bound. -/
theorem exists_periodic_holder_control_ball
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ (f : E → F) (T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α) (M : ℝ),
      0 ≤ M → OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f →
      (∀ x ∈ closedBall 0 R, DifferentiableAt ℝ f x) →
      (∀ x ∈ closedBall 0 R, ‖f x‖ ≤ M) →
      (∀ x ∈ closedBall 0 R, ‖fderiv ℝ f x‖ ≤ M) →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = f x) → ‖T‖ ≤ 4 * M := by
  let S := OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r
  have hS : IsCompact S := OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr
  obtain ⟨R₀,hR₀⟩ := hS.cthickening.exists_bound_of_continuousOn
    (f := fun x : E => x) continuous_id.continuousOn
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hball : cthickening 1 S ⊆ closedBall 0 R := by
    intro x hx
    simpa only [mem_closedBall,dist_zero_right] using (hR₀ x hx).trans (le_max_left R₀ 1)
  have hsub : S ⊆ cthickening 1 S := by
    intro x hx
    exact ((closedBall_subset_cthickening_singleton x 1).trans
      (cthickening_subset_of_subset 1 (singleton_subset_iff.mpr hx))) (by simp)
  refine ⟨R,hR,?_⟩
  intro f T M hM hp hd hf hD hT
  have hnorm (x) (hx : r x ≤ 0) : ‖f x‖ ≤ M := by
    rw [← hp.representative x]
    exact hf _ (hball (hsub (OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrp hbounded hx)))
  have hlocal : ∀ x ∈ cthickening 1 S, ∀ y ∈ cthickening 1 S,
      ‖f x-f y‖ ≤ (2*M)*dist x y^α := by
    intro x hx y hy
    by_cases hxy : dist x y ≤ 1
    · have h := (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
        hd hD (hball hy) (hball hx)
      have hm : ‖f x-f y‖ ≤ M*dist x y := by simpa only [dist_eq_norm] using h
      have hpw := Real.self_le_rpow_of_le_one dist_nonneg hxy hα1
      exact hm.trans ((mul_le_mul_of_nonneg_left hpw hM).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg α)))
    · have hpw : 1 ≤ dist x y^α := Real.one_le_rpow (le_of_not_ge hxy) hα
      have hn : ‖f x-f y‖ ≤ 2*M := (norm_sub_le _ _).trans
        (by linarith [hf x (hball hx),hf y (hball hy)])
      exact hn.trans (le_mul_of_one_le_right (by positivity) hpw)
  have hholder := OAI.Analysis.PDE.Dirichlet.lattice_holder_of_thickened_cell e b hrp hbounded
    (fun _ : Unit => f) (fun _ => hp) hα (by positivity : 0 ≤ 2*M) hM
    (fun _ => hnorm) (fun _ x hx y hy => hlocal x hx.1 y hy.1)
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity : 0 ≤ 4*M)
  · intro x
    rw [hT]
    exact (hnorm x x.property).trans (by linarith)
  · intro x y
    rw [hT,hT]
    simpa only [show 2*M+2*M = 4*M by ring,Subtype.dist_eq] using
      hholder () x x.property y y.property

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Periodic_HolderContinuity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric Module
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V F I A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype I]
  [TopologicalSpace A]

omit [NormedSpace ℝ E] [ProperSpace E] [NormedSpace ℝ F] in
theorem continuous_compactParameterCurry {S : Set E} [CompactSpace S]
    (f : A → E → F) (hf : Continuous (fun z : A × E => f z.1 z.2)) :
    Continuous (compactParameterCurry (S := S) f hf) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- Joint continuity of a periodic field and its spatial derivative gives
continuity in the global Hölder norm, on every exponent at most one. -/
theorem continuous_periodic_holder_family
    (e : E ≃L[ℝ] P × V) (b : Basis I ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (f : A → E → F) (T : A → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hf : Continuous (fun z : A × E => f z.1 z.2))
    (hD : Continuous (fun z : A × E => fderiv ℝ (f z.1) z.2))
    (hd : ∀ a x, DifferentiableAt ℝ (f a) x)
    (hp : ∀ a, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (f a))
    (hT : ∀ a x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T a) x = f a x) : Continuous T := by
  obtain ⟨R,hR,hcontrol⟩ := exists_periodic_holder_control_ball
    (F := F) e b hK hr hrp hbounded hα hα1
  let S := closedBall (0 : E) R
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) R)
  let c := compactParameterCurry (S := S) f hf
  let d := compactParameterCurry (S := S) (fun a x => fderiv ℝ (f a) x) hD
  have hc : Continuous c := continuous_compactParameterCurry f hf
  have hdc : Continuous d := continuous_compactParameterCurry _ hD
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hce : ∀ᶠ t in 𝓝 a, dist (c t) (c a) < ε/8 :=
    (Metric.tendsto_nhds.mp (hc.continuousAt (x := a))) (ε/8) (by positivity)
  have hde : ∀ᶠ t in 𝓝 a, dist (d t) (d a) < ε/8 :=
    (Metric.tendsto_nhds.mp (hdc.continuousAt (x := a))) (ε/8) (by positivity)
  filter_upwards [hce,hde] with t ht hdt
  have hB x (hx : x ∈ S) : ‖f t x-f a x‖ ≤ ε/8 := by
    have h := ContinuousMap.norm_coe_le_norm (c t-c a) ⟨x,hx⟩
    exact h.trans (le_of_lt (by simpa only [dist_eq_norm] using ht))
  have hDB x (hx : x ∈ S) : ‖fderiv ℝ (f t) x-fderiv ℝ (f a) x‖ ≤ ε/8 := by
    have h := ContinuousMap.norm_coe_le_norm (d t-d a) ⟨x,hx⟩
    exact h.trans (le_of_lt (by simpa only [dist_eq_norm] using hdt))
  have hnorm := hcontrol (fun x => f t x-f a x) (T t-T a) (ε/8) (by positivity)
    (fun x l => by dsimp only; rw [hp t x l,hp a x l])
    (fun x _ => (hd t x).sub (hd a x)) hB
    (fun x hx => by
      have he : fderiv ℝ (fun x => f t x-f a x) x =
          fderiv ℝ (f t) x-fderiv ℝ (f a) x := by
        simpa only [Pi.sub_apply] using! fderiv_sub (hd t x) (hd a x)
      rw [he]
      exact hDB x hx)
    (fun x => by change OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x-OAI.Analysis.Normed.Function.Holder.HolderMap.value (T a) x = _; rw [hT,hT])
  rw [dist_eq_norm]
  exact hnorm.trans_lt (by linarith)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Periodic_ParameterFamily
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Metric Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {Z E P V F ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

theorem exists_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {U : Set Z} (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x))) :
    ∃ T : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α,
      ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x) := by
  classical
  have he t (ht : t ∈ U) := OAI.Analysis.PDE.Dirichlet.exists_periodic_holder_field e b hK hr hrp hbounded
    (fun x => f (t,x)) ((contDiff_fixed_parameter_slice hf ht).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (hp t ht) hα hα1
  let T (t : Z) : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α :=
    if ht : t ∈ U then (he t ht).choose else 0
  refine ⟨T,?_⟩
  intro t ht x
  simpa only [T,dite_eq_left ht] using (he t ht).choose_spec x

theorem continuousOn_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    (T : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x)) : ContinuousOn T U := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_periodic_holder_family e b hK hr hrp hbounded hα hα1
    (fun t : U => fun x => f (t,x)) (fun t : U => T t)
  · exact hf.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => p.1.property)
  · exact (contDiffOn_space_fderiv hU hf).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun p => p.1.property)
  · intro t x
    exact (contDiff_fixed_parameter_slice hf t.property).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) x
  · intro t
    exact hp t t.property
  · intro t x
    exact hT t t.property x

omit [ProperSpace E] [Fintype ι] in
theorem parameterFDerivative_latticePeriodic
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {U : Set Z} (hU : IsOpen U)
    {f : Z × E → F} (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    {t : Z} (ht : t ∈ U) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => parameterFDerivative f (t,x)) := by
  intro x l
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [hU.mem_nhds ht] with s hs
  exact hp s hs x l

theorem hasFDerivAt_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    (T : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (S : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Z →L[ℝ] F) α)
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x))
    (hS : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (S t) x = parameterFDerivative f (t,x))
    {a : Z} (ha : a ∈ U) : HasFDerivAt T (holderTranspose (S a)) a := by
  have hpD : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => parameterFDerivative f (t,x)) :=
    fun t ht => parameterFDerivative_latticePeriodic e b hU hp ht
  have hcS := continuousOn_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU
    (parameterFDerivative f) (contDiffOn_parameterFDerivative hU hf) hpD S hS
  apply hasFDerivAt_holder_of_pointwise hU ha
    (holderTransposeCLM.continuous.continuousAt.comp (hcS.continuousAt (hU.mem_nhds ha)))
  intro t ht x
  have hdiff : DifferentiableAt ℝ f (t,(x : E)) :=
    ((hf (t,x) ht).contDiffAt ((hU.preimage continuous_fst).mem_nhds ht)).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hd := hasFDerivAt_parameter_slice hdiff
  rw [← parameterFDerivative_eq hdiff,← hS t ht x] at hd
  have hd' : HasFDerivAt (fun s => OAI.Analysis.Normed.Function.Holder.HolderMap.value (T s) x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value (S t) x) t := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds ht] with s hs
    exact hT s hs x
  convert hd' using 1
  all_goals try with_reducible_and_instances rfl
  ext z
  rfl

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Periodic_ParameterSmooth
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Dirichlet.coefficientReindex_apply _root_.OAI.Analysis.PDE.Elliptic.value_holderEvaluate _root_.OAI.Analysis.PDE.Elliptic.value_scalarHolderMul _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_add _root_.OAI.Analysis.PDE.Schauder.SupportedHolder.value_smul _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.compactC1Holder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderIsometricPullback_apply _root_.OAI.Analysis.PDE.Schauder.holderLinearAffinePullback_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.value_transformedHessianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

universe u
variable {Z : Type} {E P V : Type*} {F : Type u} {ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

attribute [local instance] OAI.Analysis.PDE.Schauder.smoothParameterFunctionGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.smoothParameterFunctionSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.smoothParameterHolderGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.smoothParameterHolderSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.smoothParameterTargetGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.smoothParameterTargetSpace
theorem contDiffOn_periodic_parameter_family_nat
    (q : ℕ) (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    (T : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x)) :
    ContDiffOn ℝ q T U := by
  induction q generalizing F with
  | zero =>
      exact contDiffOn_zero.mpr (continuousOn_periodic_parameter_family
        e b hK hr hrp hbounded hα hα1 hU f hf hp T hT)
  | succ q ih =>
      have hfD := contDiffOn_parameterFDerivative hU hf
      have hpD : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => parameterFDerivative f (t,x)) :=
        fun t ht => parameterFDerivative_latticePeriodic e b hU hp ht
      obtain ⟨S,hS⟩ := exists_periodic_parameter_family e b hK hr hrp hbounded hα hα1
        (parameterFDerivative f) hfD hpD
      have hd t (ht : t ∈ U) : HasFDerivAt T (holderTranspose (S t)) t :=
        hasFDerivAt_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU
          f hf hp T S hT hS ht
      have hs := ih (parameterFDerivative f) hfD hpD S hS
      have hg : ContDiffOn ℝ q (fun t => holderTranspose (S t)) U :=
        by
          let L : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Z →L[ℝ] F) α →L[ℝ]
              (Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α) := holderTransposeCLM
          have hL : ContDiff ℝ q L := L.contDiff
          simpa only [Function.comp_def] using! hL.comp_contDiffOn hs
      rw [show (↑(q+1) : ℕ∞ω) = (q : ℕ∞ω)+1 by simp,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
      exact hg.congr (fun t ht => (hd t ht).fderiv)

/-- Joint spatial smoothness gives genuine Banach-space smoothness in every parameter direction. -/
theorem contDiffOn_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x)))
    (T : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x)) :
    ContDiffOn ℝ ∞ T U := by
  rw [contDiffOn_infty]
  intro q
  exact contDiffOn_periodic_parameter_family_nat q e b hK hr hrp hbounded hα hα1 hU f hf hp T hT

theorem exists_smooth_periodic_parameter_family
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (f : Z × E → F) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hp : ∀ t ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (t,x))) :
    ∃ T : Z → OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α, ContDiffOn ℝ ∞ T U ∧
      ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (T t) x = f (t,x) := by
  obtain ⟨T,hT⟩ := exists_periodic_parameter_family e b hK hr hrp hbounded hα hα1 f hf hp
  exact ⟨T,contDiffOn_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU f hf hp T hT,hT⟩

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Parameter_JetFields
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {Z : Type} {E P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

theorem exists_parameterJetFields
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) {U : Set Z} (hU : IsOpen U)
    (J : Z × E → E →L[ℝ] E) (T : Z × E → E →L[ℝ] E →L[ℝ] E)
    (B : Z × E → E →L[ℝ] E →L[ℝ] ℝ) (f : Z × E → ℝ)
    (hJ : ContDiffOn ℝ ∞ J {p | p.1 ∈ U}) (hT : ContDiffOn ℝ ∞ T {p | p.1 ∈ U})
    (hB : ContDiffOn ℝ ∞ B {p | p.1 ∈ U}) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ U})
    (hpJ : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => J (z,x)))
    (hpT : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => T (z,x)))
    (hpB : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => B (z,x)))
    (hpf : ∀ z ∈ U, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (z,x))) :
    ∃ C : ParameterJetFields r α U e b,
      (∀ z ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) x = J (z,x)) ∧
      (∀ z ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) x = T (z,x)) ∧
      (∀ z ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x = B (z,x)) ∧
      (∀ z ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x = f (z,x)) := by
  obtain ⟨Jh,hJs,hJv⟩ := exists_smooth_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU J hJ hpJ
  obtain ⟨Th,hTs,hTv⟩ := exists_smooth_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU T hT hpT
  obtain ⟨Bh,hBs,hBv⟩ := exists_smooth_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU B hB hpB
  obtain ⟨fh,hfs,hfv⟩ := exists_smooth_periodic_parameter_family e b hK hr hrp hbounded hα hα1 hU f hf hpf
  refine ⟨⟨Jh,Th,Bh,fh,hJs,hTs,hBs,hfs,?_,?_,?_,?_⟩,hJv,hTv,hBv,hfv⟩
  · exact fun z hz => holder_periodic_of_actual e b hrp (Jh z) _ (hpJ z hz) (hJv z hz)
  · exact fun z hz => holder_periodic_of_actual e b hrp (Th z) _ (hpT z hz) (hTv z hz)
  · exact fun z hz => holder_periodic_of_actual e b hrp (Bh z) _ (hpB z hz) (hBv z hz)
  · exact fun z hz => holder_periodic_of_actual e b hrp (fh z) _ (hpf z hz) (hfv z hz)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_BaseData
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped Topology ContDiff

theorem packetTransportJ_base (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ha : 0 < a) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    packetTransportJ d a z₀ (z₀,x) = ContinuousLinearMap.id ℝ _ :=
  physicalTransportJ_base d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀ hx

theorem packetTransportK_base (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ha : 0 < a) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    packetTransportK d a z₀ (z₀,x) = 0 :=
  physicalTransportK_base d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀ hx

theorem pullPhysicalCoefficient_base {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (ha : 0 < a) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → F) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    pullPhysicalCoefficient d a z₀ f (z₀,x) = f (z₀,x) := by
  unfold pullPhysicalCoefficient
  rw [paddedPhysicalTransport_self d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀ hx]

theorem paddedPhysicalDefining_nonempty (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 | paddedPhysicalDefining d a τ x ≤ 0}.Nonempty := by
  have hq : {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0}.Nonempty := by
    rw [← OAI.Analysis.PDE.Green.physicalFiberInverse_image_closed_ball a τ ha ht]
    exact (OAI.Analysis.Calculus.Current.fiberParameterBall_nonempty d).image _
  obtain ⟨q,hq⟩ := hq
  refine ⟨(paddedPhysicalSplit d).symm (0,q),?_⟩
  change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
    ((paddedPhysicalSplit d) ((paddedPhysicalSplit d).symm (0,q))).2 ≤ 0
  simpa only [Set.mem_ofPred_eq,ContinuousLinearEquiv.apply_symm_apply] using hq

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_PhysicalPushback
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : E → ℝ} {α : ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}

omit [ProperSpace E] [Fintype ι] in
theorem latticePeriodic_physicalPushback {B₀ : E → ℝ} {Ψ : E → E}
    (hB : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b B₀)
    (hΨ : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Ψ (x+e.symm ((l:P),0)) = Ψ x+e.symm ((l:P),0))
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (physicalPushback B₀ Ψ v) :=
  hB.add (latticePeriodic_comp_equivariant e b v.property.2 Ψ hΨ)

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_CalculusPacketPushbackGeometry
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Green OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Current

theorem contDiffAt_paddedPhysicalTransport_slice (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    ContDiffAt ℝ ∞ (paddedPhysicalTransport d a τ₀ τ) x := by
  exact (contDiffAt_paddedPhysicalTransport_joint d a τ₀ τ ha ht₀ hx).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

theorem paddedPhysicalTransport_into_boundary (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining d a τ₀ x < 0)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining d a τ₀ x ≤ 0)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hy : paddedPhysicalDefining d a τ y = 0) :
    r (paddedPhysicalTransport d a τ τ₀ y) = 0 := by
  have he := (paddedPhysicalTransport_defining d a τ τ₀ ha ht₀ hy.le).trans hy
  apply le_antisymm ((hrc _).mpr he.le)
  apply le_of_not_gt
  intro hneg
  have := (hrd _).mp hneg
  rw [he] at this
  exact lt_irrefl _ this

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_InverseJets
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_slice_right_at {f : Z × E → F} {t : Z} {x : E}
    (hf : DifferentiableAt ℝ f (t, x)) :
    fderiv ℝ (fun y ↦ f (t, y)) x =
      (fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ Z E) := by
  have hi : HasFDerivAt (fun y : E ↦ (t, y)) (ContinuousLinearMap.inr ℝ Z E) x := by
    change HasFDerivAt (fun y : E ↦ (t, y))
      ((0 : E →L[ℝ] Z).prod (ContinuousLinearMap.id ℝ E)) x
    simpa only [id_eq] using (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact (hf.hasFDerivAt.comp x hi).fderiv

theorem contDiffOn_slice_fderiv {f : Z × E → F} {I : Set Z}
    (hI : IsOpen I) (hf : ContDiffOn ℝ ∞ f {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (fun p : Z × E ↦ fderiv ℝ (fun y ↦ f (p.1, y)) p.2)
      {p | p.1 ∈ I} := by
  have hopen : IsOpen {p : Z × E | p.1 ∈ I} := hI.preimage continuous_fst
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) {p | p.1 ∈ I} :=
    hf.fderiv_of_isOpen hopen (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  apply (hd.clm_comp contDiffOn_const).congr
  intro p hp
  exact ParameterDeformation.fderiv_slice_right_at ((hf p hp).contDiffAt (hopen.mem_nhds hp) |>.differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))

theorem contDiffOn_inverseJacobian {Φ : Z × E → E} {I : Set Z}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : Z × E ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (ParameterDeformation.inverseJacobian Φ) {p | p.1 ∈ I} := by
  exact (ParameterDeformation.contDiffOn_slice_fderiv hI hi).comp (contDiff_fst.prodMk hΦ).contDiffOn
    (fun p hp ↦ hp)

theorem contDiffOn_inverseHessian {Φ : Z × E → E} {I : Set Z}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : Z × E ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I}) :
    ContDiffOn ℝ ∞ (ParameterDeformation.inverseHessian Φ) {p | p.1 ∈ I} := by
  exact (ParameterDeformation.contDiffOn_slice_fderiv hI (ParameterDeformation.contDiffOn_slice_fderiv hI hi)).comp
    (contDiff_fst.prodMk hΦ).contDiffOn (fun p hp ↦ hp)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ E] in
theorem inverseFamily_equivariant {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.inverseFamily Φ t (x + v) = ParameterDeformation.inverseFamily Φ t x + v := by
  apply hb.injective
  change Φ (t, ParameterDeformation.inverseFamily Φ t (x + v)) = Φ (t, ParameterDeformation.inverseFamily Φ t x + v)
  rw [hp]
  exact (Function.invFun_eq (hb.surjective (x + v))).trans
    (congrArg (fun y ↦ y + v) (Function.invFun_eq (hb.surjective x))).symm

theorem fderiv_equivariant {f : E → F} (v : E) (w : F)
    (hp : ∀ x, f (x + v) = f x + w) (x : E) :
    fderiv ℝ f (x + v) = fderiv ℝ f x := by
  have he : (fun y ↦ f (y + v)) = fun y ↦ f y + w := funext hp
  calc
    _ = fderiv ℝ (fun y ↦ f (y + v)) x := (fderiv_comp_add_right v).symm
    _ = fderiv ℝ (fun y ↦ f y + w) x := by rw [he]
    _ = _ := fderiv_add_const w

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inverseJacobian_periodic {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.inverseJacobian Φ (t, x + v) = ParameterDeformation.inverseJacobian Φ (t, x) := by
  change fderiv ℝ (ParameterDeformation.inverseFamily Φ t) (Φ (t, x + v)) = _
  rw [hp]
  exact ParameterDeformation.fderiv_equivariant v v (ParameterDeformation.inverseFamily_equivariant t hb v hp) _

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inverseHessian_periodic {Φ : Z × E → E} (t : Z)
    (hb : Function.Bijective (fun x ↦ Φ (t, x))) (v : E)
    (hp : ∀ x, Φ (t, x + v) = Φ (t, x) + v) (x : E) :
    ParameterDeformation.inverseHessian Φ (t, x + v) = ParameterDeformation.inverseHessian Φ (t, x) := by
  change fderiv ℝ (fderiv ℝ (ParameterDeformation.inverseFamily Φ t)) (Φ (t, x + v)) = _
  rw [hp]
  apply ParameterDeformation.fderiv_equivariant v 0
  intro y
  rw [add_zero]
  exact ParameterDeformation.fderiv_equivariant v v (ParameterDeformation.inverseFamily_equivariant t hb v hp) y

omit [NormedSpace ℝ Z] [NormedSpace ℝ E] in
theorem inverseFamily_zero {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) :
    ParameterDeformation.inverseFamily Φ 0 = id := by
  funext x
  change ParameterDeformation.inverseFamily Φ 0 x = x
  have he : Φ (0, ParameterDeformation.inverseFamily Φ 0 x) = x :=
    Function.invFun_eq (show ∃ y, Φ (0, y) = x from ⟨x, hzero x⟩)
  exact (hzero (ParameterDeformation.inverseFamily Φ 0 x)).symm.trans he

omit [NormedSpace ℝ Z] in
theorem inverseJacobian_zero {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    ParameterDeformation.inverseJacobian Φ (0, x) = ContinuousLinearMap.id ℝ E := by
  change fderiv ℝ (ParameterDeformation.inverseFamily Φ 0) (Φ (0, x)) = _
  rw [ParameterDeformation.inverseFamily_zero hzero, fderiv_id]

omit [NormedSpace ℝ Z] in
theorem inverseHessian_zero {Φ : Z × E → E} (hzero : ∀ x, Φ (0, x) = x) (x : E) :
    ParameterDeformation.inverseHessian Φ (0, x) = 0 := by
  change fderiv ℝ (fderiv ℝ (ParameterDeformation.inverseFamily Φ 0)) (Φ (0, x)) = 0
  rw [ParameterDeformation.inverseFamily_zero hzero]
  have he : fderiv ℝ (id : E → E) = fun _ ↦ ContinuousLinearMap.id ℝ E := by
    funext y
    exact fderiv_id
  rw [he, fderiv_const_apply]

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Elliptic_Boundary_ChainRule
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Fourier_WavePackets_CombinedJet
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set
open scoped ContDiff

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem contDiffOn_composeInverseCurvature {S : Set Y} {q : ℕ∞ω}
    {A J : Y → E →L[ℝ] E} {B K : Y → E →L[ℝ] E →L[ℝ] E}
    (hA : ContDiffOn ℝ q A S) (hB : ContDiffOn ℝ q B S)
    (hJ : ContDiffOn ℝ q J S) (hK : ContDiffOn ℝ q K S) :
    ContDiffOn ℝ q (fun p => composeInverseCurvature (A p) (B p) (J p) (K p)) S := by
  have hleft := (ContinuousLinearMap.compL ℝ E E E).flip.contDiff.comp_contDiffOn hJ
  have hright := hB.clm_comp hJ
  have hpost := (ContinuousLinearMap.compL ℝ E E E).contDiff.comp_contDiffOn hA
  exact (hleft.clm_comp hright).add (hpost.clm_comp hK)

theorem second_fderiv_comp_eq_composeInverseCurvature
    {f g : E → E} {x : E} (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (fun y => f (g y))) x =
      composeInverseCurvature (fderiv ℝ f (g x)) (fderiv ℝ (fderiv ℝ f) (g x))
        (fderiv ℝ g x) (fderiv ℝ (fderiv ℝ g) x) := by
  ext v w
  exact OAI.Analysis.PDE.Elliptic.second_fderiv_comp hf hg v w

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_TransformedBackground
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem second_fderiv_add_at
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (fun y => f y+g y)) x =
      fderiv ℝ (fderiv ℝ f) x+fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y+g y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y+fderiv ℝ g y) := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y hfy hgy
    simpa only [Pi.add_apply] using! fderiv_add
      (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  exact he.fderiv_eq.trans
    (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.add
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_GeometricFamilies
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.SmoothExtension

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in
theorem latticePeriodic_add_shift {F : Type*}
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {f : E → F}
    (hf : LatticePeriodic e b f) (x : E) (z : Submodule.span ℤ (Set.range b)) :
    f (x + OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b z) = f x := by
  have hshift : x + OAI.Analysis.Calculus.SmoothExtension.latticeShiftHom e b z = e.symm ((e x).1 + (z : P),(e x).2) := by
    change x + e.symm ((z : P),0) = _
    simpa only [add_comm] using (lattice_translate_eq e x (z : P)).symm
  rw [hshift,hf x z]

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_FlowCoefficients
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped ContDiff

variable {Z T E F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem contDiff_flowPullback {Φ : T × E → E} {f : Z × E → F}
    (hΦ : ContDiff ℝ ∞ Φ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (flowPullback Φ f) :=
  hf.comp ((contDiff_fst.fst).prodMk
    (hΦ.comp ((contDiff_fst.snd).prodMk contDiff_snd)))

theorem contDiffOn_flowJacobian {Φ : T × E → E} {I : Set T}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : T × E => OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I})
    {J : Z × E → E →L[ℝ] E} (hJ : ContDiff ℝ ∞ J) :
    ContDiffOn ℝ ∞ (flowJacobian Φ J) {p : (Z × T) × E | p.1.2 ∈ I} := by
  have hA : ContDiffOn ℝ ∞ (fun p : (Z × T) × E => OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian Φ (p.1.2,p.2))
      {p : (Z × T) × E | p.1.2 ∈ I} :=
    (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiffOn_inverseJacobian hI hΦ hi).comp
      ((contDiff_fst.snd).prodMk contDiff_snd).contDiffOn (fun _ hp => hp)
  exact hA.clm_comp (contDiff_flowPullback hΦ hJ).contDiffOn

theorem contDiffOn_flowCurvature {Φ : T × E → E} {I : Set T}
    (hI : IsOpen I) (hΦ : ContDiff ℝ ∞ Φ)
    (hi : ContDiffOn ℝ ∞ (fun p : T × E => OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ I})
    {J : Z × E → E →L[ℝ] E} (hJ : ContDiff ℝ ∞ J)
    {K : Z × E → E →L[ℝ] E →L[ℝ] E} (hK : ContDiff ℝ ∞ K) :
    ContDiffOn ℝ ∞ (flowCurvature Φ J K) {p : (Z × T) × E | p.1.2 ∈ I} := by
  apply contDiffOn_composeInverseCurvature
  · exact (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiffOn_inverseJacobian hI hΦ hi).comp
      ((contDiff_fst.snd).prodMk contDiff_snd).contDiffOn (fun _ hp => hp)
  · exact (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiffOn_inverseHessian hI hΦ hi).comp
      ((contDiff_fst.snd).prodMk contDiff_snd).contDiffOn (fun _ hp => hp)
  · exact (contDiff_flowPullback hΦ hJ).contDiffOn
  · exact (contDiff_flowPullback hΦ hK).contDiffOn

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ T] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem flowPullback_zero {Φ : T × E → E} (hΦ : ∀ x, Φ (0,x) = x)
    (f : Z × E → F) (z : Z) (x : E) : flowPullback Φ f ((z,0),x) = f (z,x) := by
  simp only [flowPullback,hΦ]

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ T] in
theorem flowJacobian_zero {Φ : T × E → E} (hΦ : ∀ x, Φ (0,x) = x)
    (J : Z × E → E →L[ℝ] E) (z : Z) (x : E) :
    flowJacobian Φ J ((z,0),x) = J (z,x) := by
  simp only [flowJacobian,OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian_zero hΦ,flowPullback_zero hΦ,ContinuousLinearMap.id_comp]

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedSpace ℝ T] in
theorem flowCurvature_zero {Φ : T × E → E} (hΦ : ∀ x, Φ (0,x) = x)
    (J : Z × E → E →L[ℝ] E) (K : Z × E → E →L[ℝ] E →L[ℝ] E) (z : Z) (x : E) :
    flowCurvature Φ J K ((z,0),x) = K (z,x) := by
  ext v w
  simp only [flowCurvature,OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian_zero hΦ,OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian_zero hΦ,
    flowPullback_zero hΦ,composeInverseCurvature_apply,zero_apply,
    ContinuousLinearMap.id_apply,zero_add]

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_FlowInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped ContDiff

variable {Z T E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup T] [NormedSpace ℝ T] in
theorem flowJacobian_eq_fderiv
    (Φ : T × E → E) (Ψ : E → E) (J : Z × E → E →L[ℝ] E)
    (z : Z) (t : T) (x y : E) (hpoint : Ψ y = Φ (t,x))
    (hi : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t) (Φ (t,x)))
    (hΨ : ContDiffAt ℝ 2 Ψ y) (hJ : J (z,Φ (t,x)) = fderiv ℝ Ψ y) :
    flowJacobian Φ J ((z,t),x) = fderiv ℝ (flowInverse Φ Ψ t) y := by
  have hi' : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t) (Ψ y) := by
    rw [hpoint]
    exact hi
  unfold flowJacobian flowPullback OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian flowInverse
  rw [hJ]
  symm
  simpa only [hpoint] using fderiv_fun_comp y (hi'.differentiableAt (by norm_num))
    (hΨ.differentiableAt (by norm_num))

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup T] [NormedSpace ℝ T] in
theorem flowCurvature_eq_second_fderiv
    (Φ : T × E → E) (Ψ : E → E) (J : Z × E → E →L[ℝ] E)
    (K : Z × E → E →L[ℝ] E →L[ℝ] E)
    (z : Z) (t : T) (x y : E) (hpoint : Ψ y = Φ (t,x))
    (hi : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t) (Φ (t,x)))
    (hΨ : ContDiffAt ℝ 2 Ψ y) (hJ : J (z,Φ (t,x)) = fderiv ℝ Ψ y)
    (hK : K (z,Φ (t,x)) = fderiv ℝ (fderiv ℝ Ψ) y) :
    flowCurvature Φ J K ((z,t),x) = fderiv ℝ (fderiv ℝ (flowInverse Φ Ψ t)) y := by
  have hi' : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily Φ t) (Ψ y) := by
    rw [hpoint]
    exact hi
  unfold flowCurvature flowPullback OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian flowInverse
  rw [hJ,hK]
  symm
  simpa only [hpoint] using second_fderiv_comp_eq_composeInverseCurvature hi' hΨ

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_FlowPeriodicity
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Concentration

variable {Z T E F P V ι : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P} {r : E → ℝ}

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace T] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι] in
theorem flowPullback_periodic (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {f : Z × E → F} (hf : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => f (z,x))) (z : Z) (t : T) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => flowPullback D.map f ((z,t),x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  let l : Submodule.span ℤ (Set.range b) := ⟨b i,Submodule.subset_span (Set.mem_range_self i)⟩
  change f (z,D.map (t,x+e.symm ((l:P),0))) = f (z,D.map (t,x))
  rw [D.equivariant]
  exact OAI.Analysis.PDE.Dirichlet.ParameterDeformation.latticePeriodic_add_shift e b (hf z) _ l

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace T] [Fintype ι] in
theorem flowJacobian_periodic (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {J : Z × E → E →L[ℝ] E} (hJ : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => J (z,x)))
    (z : Z) (t : T) (ht : ‖t‖ < D.radius) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => flowJacobian D.map J ((z,t),x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  let l : Submodule.span ℤ (Set.range b) := ⟨b i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hA := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian_periodic t (D.bijective t ht) (e.symm ((l:P),0))
    (D.equivariant t l) x
  have hp := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.latticePeriodic_add_shift e b (flowPullback_periodic D hJ z t) x l
  change flowPullback D.map J ((z,t),x+e.symm ((l:P),0)) =
    flowPullback D.map J ((z,t),x) at hp
  change (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian D.map (t,x+e.symm ((l:P),0))).comp
    (flowPullback D.map J ((z,t),x+e.symm ((l:P),0))) = _
  rw [hA,hp]
  rfl

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace T] [Fintype ι] in
theorem flowCurvature_periodic (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {J : Z × E → E →L[ℝ] E} (hJ : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => J (z,x)))
    {K : Z × E → E →L[ℝ] E →L[ℝ] E} (hK : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => K (z,x)))
    (z : Z) (t : T) (ht : ‖t‖ < D.radius) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => flowCurvature D.map J K ((z,t),x)) := by
  apply OAI.Analysis.PDE.Concentration.latticePeriodic_of_basis_periods
  intro i x
  let l : Submodule.span ℤ (Set.range b) := ⟨b i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hA := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian_periodic t (D.bijective t ht) (e.symm ((l:P),0))
    (D.equivariant t l) x
  have hB := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian_periodic t (D.bijective t ht) (e.symm ((l:P),0))
    (D.equivariant t l) x
  have hj := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.latticePeriodic_add_shift e b (flowPullback_periodic D hJ z t) x l
  have hk := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.latticePeriodic_add_shift e b (flowPullback_periodic D hK z t) x l
  change flowPullback D.map J ((z,t),x+e.symm ((l:P),0)) =
    flowPullback D.map J ((z,t),x) at hj
  change flowPullback D.map K ((z,t),x+e.symm ((l:P),0)) =
    flowPullback D.map K ((z,t),x) at hk
  change composeInverseCurvature (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseJacobian D.map (t,x+e.symm ((l:P),0)))
    (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseHessian D.map (t,x+e.symm ((l:P),0)))
    (flowPullback D.map J ((z,t),x+e.symm ((l:P),0)))
    (flowPullback D.map K ((z,t),x+e.symm ((l:P),0))) = _
  rw [hA,hB,hj,hk]
  rfl

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_FlowParameterFields
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff

variable {Z T : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ} {α : ℝ} {U : Set Z}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4

omit [CompleteSpace T] in
/-- Add any smooth periodic internal flow to a smooth external family of
inverse-map coefficients, and construct the actual combined Hölder fields. -/
theorem exists_flow_parameterJetFields
    (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {C : Set V} (hC : IsCompact C) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hU : IsOpen U)
    (J : Z × E → E →L[ℝ] E) (K : Z × E → E →L[ℝ] E →L[ℝ] E)
    (B : Z × E → E →L[ℝ] E →L[ℝ] ℝ) (F : Z × E → ℝ)
    (hJ : ContDiff ℝ ∞ J) (hK : ContDiff ℝ ∞ K)
    (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (hJp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => J (z,x)))
    (hKp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => K (z,x)))
    (hBp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => B (z,x)))
    (hFp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => F (z,x))) :
    ∃ C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α (U ×ˢ {t : T | ‖t‖ < D.radius}) e b,
      (∀ z ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) x = flowJacobian D.map J (z,x)) ∧
      (∀ z ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) x = flowCurvature D.map J K (z,x)) ∧
      (∀ z ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x = flowPullback D.map B (z,x)) ∧
      (∀ z ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x = flowPullback D.map F (z,x)) := by
  have hI : IsOpen {t : T | ‖t‖ < D.radius} := isOpen_lt continuous_norm continuous_const
  apply OAI.Analysis.PDE.Schauder.exists_parameterJetFields e b hC hr hrp hbounded hα hα1 (hU.prod hI)
    (flowJacobian D.map J) (flowCurvature D.map J K) (flowPullback D.map B) (flowPullback D.map F)
  · exact (contDiffOn_flowJacobian hI D.smooth D.inverse_smooth hJ).mono (fun p hp => hp.2)
  · exact (contDiffOn_flowCurvature hI D.smooth D.inverse_smooth hJ hK).mono (fun p hp => hp.2)
  · exact (contDiff_flowPullback D.smooth hB).contDiffOn
  · exact (contDiff_flowPullback D.smooth hF).contDiffOn
  · intro p hp
    exact flowJacobian_periodic D hJp p.1 p.2 hp.2
  · intro p hp
    exact flowCurvature_periodic D hJp hKp p.1 p.2 hp.2
  · intro p hp
    exact flowPullback_periodic D hBp p.1 p.2
  · intro p hp
    exact flowPullback_periodic D hFp p.1 p.2

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Parameter_MooreOperator
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local notation "D" => OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b

attribute [local instance] OAI.Analysis.PDE.Schauder.parameterOpDualGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterOpDualSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterOpSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterOpSecondSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterOpEndGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterOpEndSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterOpMapGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterOpMapSpace
theorem ParameterJetFields.coe_periodicOperator (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    (p : Z × D) (hp : p.1 ∈ U) :
    (C.periodicOperator J hr hα p).val = C.mooreOperator J hα p := by
  simp only [ParameterJetFields.periodicOperator,dite_eq_left hp]

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Parameter_ValueCore
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Pointwise physical Hessian evaluation, independent of parameter and lattice types. -/
noncomputable section
open Set
open scoped ContDiff Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4

attribute [local instance] OAI.Analysis.PDE.Schauder.parameterCoreDualGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterCoreDualSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterCoreSecondGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterCoreSecondSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterCoreEndGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterCoreEndSpace
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterCoreMapGroup
attribute [local instance] OAI.Analysis.PDE.Schauder.parameterCoreMapSpace
theorem transformedBackgroundHessianField_eq_composition (hα : 0 ≤ α)
    (B₀ : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E) α) (T : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] ℝ) α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] ℝ) α)
    (u₀ u : E → ℝ) (Ψ : E → E) (x : X) (y z : E)
    (hu₀ : ContDiffAt ℝ 2 u₀ z) (hu : ContDiffAt ℝ 2 u y)
    (hΨ : ContDiffAt ℝ 2 Ψ z) (hinv : Ψ z = y)
    (hB₀ : OAI.Analysis.Normed.Function.Holder.HolderMap.value B₀ x = fderiv ℝ (fderiv ℝ u₀) z)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ Ψ z)
    (hT : OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ Ψ) z)
    (hp : OAI.Analysis.Normed.Function.Holder.HolderMap.value p x = fderiv ℝ u y)
    (hB : OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ u) y) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
      (B₀ + transformedHessianField hα J T p B)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => u₀ z+u (Ψ z)) z := by
  change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value B₀ x + OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα J T p B) x)
      (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  congr 1
  funext i j
  have hu' : ContDiffAt ℝ 2 u (Ψ z) := by simpa only [hinv] using hu
  have hadd : fderiv ℝ (fderiv ℝ (fun z => u₀ z+u (Ψ z))) z =
      fderiv ℝ (fderiv ℝ u₀) z+fderiv ℝ (fderiv ℝ (fun z => u (Ψ z))) z := by
    simpa only [Function.comp_def] using! second_fderiv_add_at hu₀ (hu'.comp z hΨ)
  rw [hadd]
  simp only [add_apply,value_transformedHessianField,hB₀,hJ,hT,hp,hB]
  congr 1
  simpa only [hinv] using! (OAI.Analysis.PDE.Elliptic.second_fderiv_comp hu' hΨ
    (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)).symm

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_Parameter_Value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local notation "D" => OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b

local instance parameterValueDualGroup_re9014a_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance parameterValueDualSpace_re9014a_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance parameterValueSecondGroup_re9014a_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterValueSecondSpace_re9014a_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance parameterValueEndGroup_re9014a_1 : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
local instance parameterValueEndSpace_re9014a_1 : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
local instance parameterValueMapGroup_re9014a_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance parameterValueMapSpace_re9014a_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
omit [Fintype ι] in
theorem ParameterJetFields.hessianField_value
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z : Z) (v : D) (B₀ u : E → ℝ) (Ψ : E → E) (x : {x | r x ≤ 0}) (y : E)
    (hB₀ : ContDiffAt ℝ 2 B₀ y) (hu : ContDiffAt ℝ 2 u x)
    (hi : ContDiffAt ℝ 2 Ψ y) (hinv : Ψ y = x)
    (hBg : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x = fderiv ℝ (fderiv ℝ B₀) y)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) x = fderiv ℝ Ψ y)
    (hK : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) x = fderiv ℝ (fderiv ℝ Ψ) y)
    (hD₁ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (J.first v) x = fderiv ℝ u x)
    (hD₂ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (J.second v) x = fderiv ℝ (fderiv ℝ u) x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y + u (Ψ y)) y := by
  exact transformedBackgroundHessianField_eq_composition hα (C.background z)
    (C.jacobian z) (C.curvature z) (J.first v) (J.second v) B₀ u Ψ x x y
    hB₀ hu hi hinv hBg hJ hK hD₁ hD₂

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_PositiveOpen
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Metric
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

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

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Schauder_Calculus_PacketPushbackCore
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4
local notation "D" => OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b

local instance packetPushDualGroup_re9014a_1 : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance packetPushDualSpace_re9014a_1 : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
local instance packetPushSecondGroup_re9014a_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
local instance packetPushSecondSpace_re9014a_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
omit [Fintype ι] in
/-- Only smoothness at the target point and membership of its inverse image
are needed; the change of variables need not exist globally. -/
theorem contDiffAt_physicalPushback_local (hr : Continuous r)
    {B : E → ℝ} {Ψ : E → E} {y : E}
    (hB : ContDiffAt ℝ 2 B y) (hi : ContDiffAt ℝ 2 Ψ y)
    (hy : r (Ψ y) < 0) (v : D) :
    ContDiffAt ℝ 2 (physicalPushback B Ψ v) y := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  exact hB.add (((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ v.val).contDiffAt
    (hΩ.mem_nhds hy)).comp y hi)

omit [Fintype ι] in
theorem ParameterJetFields.hessianField_eq_local_pushback
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (z : Z) (v : D)
    (B : E → ℝ) (Ψ : E → E) (x y : E) (hx : r x < 0)
    (hB : ContDiffAt ℝ 2 B y) (hi : ContDiffAt ℝ 2 Ψ y) (hinv : Ψ y = x)
    (hBg : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) ⟨x,hx.le⟩ = fderiv ℝ (fderiv ℝ B) y)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) ⟨x,hx.le⟩ = fderiv ℝ Ψ y)
    (hK : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) ⟨x,hx.le⟩ = fderiv ℝ (fderiv ℝ Ψ) y) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) ⟨x,hx.le⟩ =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  apply C.hessianField_value J hα z v B (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val))
    Ψ ⟨x,hx.le⟩ y hB
    ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ v.val).contDiffAt (hΩ.mem_nhds hx)) hi hinv hBg hJ hK
  · rw [J.first_value]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ v.val hx).1.symm
  · rw [J.second_value]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ v.val hx).2.symm

theorem ParameterJetFields.local_pushback_equation
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) {z : Z} (hz : z ∈ U) (v : D)
    (hzero : C.periodicOperator J hrp hα (z,v) = 0)
    (x : {x | r x ≤ 0}) (B : E → ℝ) (Ψ : E → E) (y : E)
    (hfield : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y) :
    OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y) =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x := by
  have hz' : C.mooreOperator J hα (z,v) = 0 := by
    rw [← C.coe_periodicOperator J hrp hα (z,v) hz,hzero]
    rfl
  have hv := congrArg (fun A => OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) hz'
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedBackgroundMooreField hα (C.background z)
    (C.jacobian z) (C.curvature z) (J.first v) (J.second v)) x -
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x = 0 at hv
  rw [transformedBackgroundMooreField,OAI.Analysis.Normed.Function.Holder.value_mooreDetField] at hv
  change OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) x) - _ = 0 at hv
  rw [hfield] at hv
  exact sub_eq_zero.mp hv

omit [Fintype ι] in
theorem ParameterJetFields.local_pushback_positive
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (z : Z) (v : D) (hpos : C.PositiveAt J hα (z,v))
    (x : {x | r x ≤ 0}) (B : E → ℝ) (Ψ : E → E) (y : E)
    (hc : ContDiffAt ℝ 2 (physicalPushback B Ψ v) y)
    (hfield : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y)).PosDef := by
  apply (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hc)).mpr
  intro q hq
  rw [← hfield]
  exact hpos x q hq

end OAI.Analysis.PDE.Schauder
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Rough_Parameter_Pushback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × CoordinateSpace n 4 → CoordinateSpace n 4}
  {B₀ f : CoordinateSpace n 4 → ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => CoordinateSpace n 4

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
theorem inverseFamily_preserves_closed_domain {t : Z}
    (hb : Function.Bijective (fun x ↦ Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0) (y : E) :
    r (ParameterDeformation.inverseFamily Φ t y) ≤ 0 ↔ r y ≤ 0 := by
  simpa only [ParameterDeformation.inverseFamily, Function.invFun_eq (hb.surjective y)] using
    (hdom (ParameterDeformation.inverseFamily Φ t y)).symm

theorem contDiff_inverseFamily_slice
    (hi : ContDiffOn ℝ ∞ (fun p : Z × E ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ U})
    {t : Z} (ht : t ∈ U) : ContDiff ℝ ∞ (ParameterDeformation.inverseFamily Φ t) := by
  apply contDiffOn_univ.mp
  exact hi.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ ↦ ht)

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_FlowGeometry
attribute [-simp] _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4
local notation "e" => paddedPhysicalSplit (n + 1)
local notation "b" => paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)
local notation "X" => OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b

omit [CompleteSpace T] in
theorem packetFlowInverse_map (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    (a : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) {t : T} (ht : ‖t‖ < D.radius) (y : E) :
    D.map (t,packetFlowInverse D a z₀ z t y) =
      paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) y :=
  Function.invFun_eq ((D.bijective t ht).surjective _)

omit [CompleteSpace T] in
theorem packetFlowInverse_into_closed (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    (a : ℝ) (ha : 0 < a) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {t : T} (ht : ‖t‖ < D.radius)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    {y : E} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    r (packetFlowInverse D a z₀ z t y) ≤ 0 := by
  apply (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily_preserves_closed_domain (D.bijective t ht) (D.closed_domain t ht) _).mpr
  apply (hrc _).mpr
  rw [paddedPhysicalTransport_defining (n + 1) a _ _ ha hz₀ hy]
  exact hy

omit [CompleteSpace T] in
theorem contDiffAt_packetFlowInverse (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    (a : ℝ) (ha : 0 < a) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) {t : T} (ht : ‖t‖ < D.radius)
    {y : E} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    ContDiffAt ℝ ∞ (packetFlowInverse D a z₀ z t) y := by
  exact (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiff_inverseFamily_slice (U := {s : T | ‖s‖ < D.radius})
    (Φ := D.map) D.inverse_smooth ht).contDiffAt.comp y
    (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz hy)

omit [CompleteSpace T] in
theorem contDiffAt_packetFlowPushback (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    (hr : Continuous r) (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    {t : T} (ht : ‖t‖ < D.radius)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (w : X) {y : E} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    ContDiffAt ℝ 2 (packetFlowPushback D a ha lam z₀ z t w) y := by
  apply OAI.Analysis.PDE.Schauder.contDiffAt_physicalPushback_local hr
  · exact ((contDiff_packetPaddedBackground n a ha lam).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by norm_num)
  · exact (contDiffAt_packetFlowInverse D a ha z₀ z hz ht hy.le).of_le (by norm_num)
  · exact packetFlowInverse_into_domain D a ha z₀ z hz₀ ht hrd hy

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_FlowBoundary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4
local notation "e" => paddedPhysicalSplit (n + 1)
local notation "b" => paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)
local notation "X" => OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b

omit [CompleteSpace T] in
theorem packetFlowPushback_periodic (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    {t : T} (ht : ‖t‖ < D.radius) (w : X) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (packetFlowPushback D a ha lam z₀ z t w) := by
  apply OAI.Analysis.PDE.Schauder.latticePeriodic_physicalPushback (packetPaddedBackground_periodic R a ha lam z)
  intro l x
  change OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily D.map t
    (paddedPhysicalTransport (n + 1) a _ _ (x + (paddedPhysicalSplit (n + 1)).symm (l,0))) = _
  rw [paddedPhysicalTransport_add]
  exact OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily_equivariant t (D.bijective t ht)
    ((paddedPhysicalSplit (n + 1)).symm (l,0)) (D.equivariant t l) _

omit [CompleteSpace T] in
theorem packetFlowPushback_boundary (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {t : T} (ht : ‖t‖ < D.radius)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (w : X) {y : E} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0) :
    packetFlowPushback D a ha lam z₀ z t w y = packetPaddedBackground n a ha lam (z,y) := by
  let x := packetFlowInverse D a z₀ z t y
  have hx : r x ≤ 0 := packetFlowInverse_into_closed D a ha z₀ z hz₀ ht hrc hy.le
  have hn : ¬ r x < 0 := by
    intro hn
    have hm := (D.open_domain t ht x).mpr hn
    rw [packetFlowInverse_map D a z₀ z ht y] at hm
    have hb := paddedPhysicalTransport_into_boundary (n + 1) a
      (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz₀ hrd hrc hy
    linarith
  unfold packetFlowPushback OAI.Analysis.PDE.Schauder.physicalPushback
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val) (show x ∈ {x | r x ≤ 0} from hx)]
  have hw := w.property.1 (⟨x,hx⟩ : {x | r x ≤ 0}) hn
  rw [hw,add_zero]

omit [CompleteSpace T] in
theorem continuousOn_packetFlowPushback (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    {t : T} (ht : ‖t‖ < D.radius)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (w : X) : ContinuousOn (packetFlowPushback D a ha lam z₀ z t w)
      {y | paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} := by
  have hB : Continuous (fun y : E => packetPaddedBackground n a ha lam (z,y)) :=
    (contDiff_packetPaddedBackground n a ha lam).continuous.comp
      (continuous_const.prodMk continuous_id)
  apply hB.continuousOn.add ((OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension _).comp ?_ ?_)
  · intro y hy
    exact (contDiffAt_packetFlowInverse D a ha z₀ z hz ht hy).continuousAt.continuousWithinAt
  · intro y hy
    exact packetFlowInverse_into_closed D a ha z₀ z hz₀ ht hrc hy

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_SmoothCoefficients
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology

/-- Keep the actual smooth coefficient extensions, rather than forgetting
them after their first Hölder lift. This permits additional spatial flows. -/
theorem nonempty_packetSmoothCoefficients {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (hTreg : ∀ z ∈ T, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    Nonempty (PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ T) := by
  obtain ⟨J,K,hJ,hK,hJp,hKp,heJK⟩ := exists_packetTransport_extensions (n + 1) a z₀ ha hz₀
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) hT hTreg
  obtain ⟨B,F,hB,hF,hBp,hFp,heBF⟩ := exists_packet_data_extensions R h a hh ha κ cR cI v hfreq lam z₀ hz₀ hT
  refine ⟨⟨J,K,B,F,hJ,hK,hB,hF,hJp,hKp,hBp,hFp,?_⟩⟩
  intro z hz x hx
  exact ⟨(heJK z hz x hx).1,(heJK z hz x hx).2,(heBF z hz x hx).1,(heBF z hz x hx).2⟩

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_FlowFields
attribute [-instance] _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
local notation "e" => paddedPhysicalSplit (n + 1)
local notation "b" => paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)

omit [CompleteSpace T] in
theorem nonempty_packetFlowFields
    (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r)
    {K : Set (Option (Fin (n + 1)) → ℂ)} (hK : IsCompact K)
    (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hU : IsOpen U) : Nonempty (PacketFlowFields A D U α) := by
  obtain ⟨F,hJ,hK,hB,hF⟩ := exists_flow_parameterJetFields D hK hr hrp hbounded hα hα1 hU
    A.jacobian A.curvature A.background A.source A.jacobian_smooth A.curvature_smooth
    A.background_smooth A.source_smooth A.jacobian_periodic A.curvature_periodic
    A.background_periodic A.source_periodic
  exact ⟨⟨F,hJ,hK,hB,hF⟩⟩

omit [CompleteSpace T] in
theorem PacketFlowFields.base_values
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r} (F : PacketFlowFields A D U α)
    (hzU : z₀ ∈ U) (hzC : z₀ ∈ C) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    (hrl : ∀ x, r x ≤ 0 → paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (x : {x | r x ≤ 0}) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.jacobian (z₀,0)) x = ContinuousLinearMap.id ℝ _ ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.curvature (z₀,0)) x = 0 ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.background (z₀,0)) x =
      fderiv ℝ (fderiv ℝ (fun y => packetPaddedBackground n a ha lam (z₀,y))) x ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.source (z₀,0)) x = packetPaddedSource R h a ha κ cR cI v lam (z₀,x) := by
  have hp : (z₀,(0:T)) ∈ U ×ˢ {t : T | ‖t‖ < D.radius} :=
    ⟨hzU,by simpa only [Set.mem_ofPred_eq,norm_zero] using D.radius_pos⟩
  have h := A.exact_germs z₀ hzC x (hrl x x.property)
  refine ⟨?_,?_,?_,?_⟩
  · rw [F.jacobian_value _ hp,flowJacobian_zero D.at_zero,h.1.eq_of_nhds]
    exact packetTransportJ_base (n + 1) a z₀ ha hz₀ (hrl x x.property)
  · rw [F.curvature_value _ hp,flowCurvature_zero D.at_zero,h.2.1.eq_of_nhds]
    exact packetTransportK_base (n + 1) a z₀ ha hz₀ (hrl x x.property)
  · rw [F.background_value _ hp,flowPullback_zero D.at_zero,h.2.2.1.eq_of_nhds]
    rw [pullPhysicalCoefficient_base (n + 1) a z₀ ha hz₀ _ (hrl x x.property)]
    rfl
  · rw [F.source_value _ hp,flowPullback_zero D.at_zero,h.2.2.2.eq_of_nhds]
    exact pullPhysicalCoefficient_base (n + 1) a z₀ ha hz₀ _ (hrl x x.property)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_FlowValues
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff Matrix.Norms.Elementwise

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4
local notation "e" => paddedPhysicalSplit (n + 1)
local notation "b" => paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)

omit [CompleteSpace T] in
theorem PacketFlowFields.inverse_coefficient_values
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r} (F : PacketFlowFields A D U α)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius})
    (x : {x | r x ≤ 0}) (y : E)
    (hmap : D.map (t,x) = paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) y)
    (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.jacobian (z,t)) x = fderiv ℝ (packetFlowInverse D a z₀ z t) y ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.curvature (z,t)) x = fderiv ℝ (fderiv ℝ (packetFlowInverse D a z₀ z t)) y ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.background (z,t)) x =
      fderiv ℝ (fderiv ℝ (fun y => packetPaddedBackground n a ha lam (z,y))) y ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.source (z,t)) x = packetPaddedSource R h a ha κ cR cI v lam (z,y) := by
  let Ψ := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀)
  have hbase : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (D.map (t,x)) ≤ 0 := by
    rw [hmap,paddedPhysicalTransport_defining (n + 1) a _ _ ha hz₀ hy]
    exact hy
  have hback : paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z)
      (D.map (t,x)) = y := by
    rw [hmap]
    exact paddedPhysicalTransport_inverse (n + 1) a _ _ ha hz hz₀ hy
  have he := A.exact_germs z hzC (D.map (t,x)) hbase
  have hj : A.jacobian (z,D.map (t,x)) = fderiv ℝ Ψ y := by
    rw [he.1.eq_of_nhds]
    simp only [packetTransportJ,physicalTransportJ,hback]
    rfl
  have hk : A.curvature (z,D.map (t,x)) = fderiv ℝ (fderiv ℝ Ψ) y := by
    rw [he.2.1.eq_of_nhds]
    simp only [packetTransportK,physicalTransportK,hback]
    rfl
  have hi : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily D.map t) (D.map (t,x)) :=
    (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiff_inverseFamily_slice (U := {s : T | ‖s‖ < D.radius})
      (Φ := D.map) D.inverse_smooth hp.2).contDiffAt.of_le (by norm_num)
  have hΨ : ContDiffAt ℝ 2 Ψ y :=
    (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz hy).of_le (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · rw [F.jacobian_value _ hp]
    exact flowJacobian_eq_fderiv D.map Ψ A.jacobian z t x y hmap.symm hi hΨ hj
  · rw [F.curvature_value _ hp]
    exact flowCurvature_eq_second_fderiv D.map Ψ A.jacobian A.curvature z t x y hmap.symm hi hΨ hj hk
  · rw [F.background_value _ hp]
    change A.background (z,D.map (t,x)) = _
    rw [he.2.2.1.eq_of_nhds]
    simp only [pullPhysicalCoefficient,hback,packetPaddedBackgroundHessian]
  · rw [F.source_value _ hp]
    change A.source (z,D.map (t,x)) = _
    rw [he.2.2.2.eq_of_nhds]
    simp only [pullPhysicalCoefficient,hback]

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_FlowPushback
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffFirstHolder_value _root_.OAI.Analysis.PDE.Schauder.cutoffSecondHolder_value _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4
local notation "e" => paddedPhysicalSplit (n + 1)
local notation "b" => paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)
local notation "X" => OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b
attribute [local instance] OAI.Analysis.PDE.Schauder.latticeJetsDualGroup OAI.Analysis.PDE.Schauder.latticeJetsDualSpace
  OAI.Analysis.PDE.Schauder.latticeJetsSecondGroup OAI.Analysis.PDE.Schauder.latticeJetsSecondSpace

omit [CompleteSpace T] in
theorem PacketFlowFields.hessianField_eq_packetFlowPushback
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r} (F : PacketFlowFields A D U α)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (hr : Continuous r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius}) (w : X) {y : E}
    (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    let x := packetFlowInverse D a z₀ z t y
    let hx := packetFlowInverse_into_domain D a ha z₀ z hz₀ hp.2 hrd hy
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.hessianField J hα ((z,t),w)) ⟨x,hx.le⟩ =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y := by
  dsimp only
  have hx := packetFlowInverse_into_domain D a ha z₀ z hz₀ hp.2 hrd hy
  have he := F.inverse_coefficient_values hz₀ hz hzC hp ⟨_,hx.le⟩ y
    (packetFlowInverse_map D a z₀ z hp.2 y) hy.le
  apply F.analytic.hessianField_eq_local_pushback J hα hr (z,t) w
    (fun y => packetPaddedBackground n a ha lam (z,y)) (packetFlowInverse D a z₀ z t)
    _ y hx
  · exact ((contDiff_packetPaddedBackground n a ha lam).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by norm_num)
  · exact (contDiffAt_packetFlowInverse D a ha z₀ z hz hp.2 hy.le).of_le (by norm_num)
  · rfl
  · exact he.2.2.1
  · exact he.1
  · exact he.2.1

omit [CompleteSpace T] in
theorem PacketFlowFields.packetFlowPushback_equation
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r} (F : PacketFlowFields A D U α)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (hr : Continuous r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius}) (w : X)
    (hzero : F.analytic.periodicOperator J hrp hα ((z,t),w) = 0)
    {y : E} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y) =
      packetPaddedSource R h a ha κ cR cI v lam (z,y) := by
  have hx := packetFlowInverse_into_domain D a ha z₀ z hz₀ hp.2 hrd hy
  have he := F.inverse_coefficient_values hz₀ hz hzC hp ⟨_,hx.le⟩ y
    (packetFlowInverse_map D a z₀ z hp.2 y) hy.le
  exact (F.analytic.local_pushback_equation J hα hrp hp w hzero _ _ _ y
    (F.hessianField_eq_packetFlowPushback J hα hr hrd hz₀ hz hzC hp w hy)).trans he.2.2.2

omit [CompleteSpace T] in
theorem PacketFlowFields.packetFlowPushback_positive
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r} (F : PacketFlowFields A D U α)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (hr : Continuous r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius}) (w : X)
    (hpos : F.analytic.PositiveAt J hα ((z,t),w))
    {y : E} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y)).PosDef := by
  exact F.analytic.local_pushback_positive J hα (z,t) w hpos _ _ _ y
    (contDiffAt_packetFlowPushback D hr a ha lam z₀ z hz₀ hz hp.2 hrd w hy)
    (F.hessianField_eq_packetFlowPushback J hα hr hrd hz₀ hz hzC hp w hy)

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_FlowIdentification
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf _root_.OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair _root_.OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace.value_lowerHalf _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual _root_.OAI.Analysis.PDE.Schauder.affineDriftHolder_value _root_.OAI.Analysis.PDE.Schauder.affineGradientHolder_value _root_.OAI.Analysis.PDE.Schauder.compactBoundaryLiftEvaluation_apply _root_.OAI.Analysis.PDE.Schauder.differenceHolder_value _root_.OAI.Analysis.PDE.Schauder.globalC2Evaluation_apply _root_.OAI.Analysis.PDE.Schauder.holderGradientEvaluation_value _root_.OAI.Analysis.PDE.Schauder.holderMultiply_value _root_.OAI.Analysis.PDE.Schauder.holderTranslation_value _root_.OAI.Analysis.PDE.Schauder.matrixEntryHolder_value _root_.OAI.Analysis.PDE.Schauder.normalizedHolderCoefficient_value _root_.OAI.Analysis.PDE.Schauder.regularizedTraceEvaluation_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
local notation "e" => paddedPhysicalSplit (n + 1)
local notation "b" => paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)
local notation "X" => OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b

omit [CompleteSpace T] in
/-- The combined external-parameter and internal-flow branch is identified
with every genuine classical solution on the full closed target fiber. -/
theorem PacketFlowFields.packetFlowPushback_identified
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) e b r} (F : PacketFlowFields A D U α)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (hr : Continuous r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius}) (w : X)
    (hzero : F.analytic.periodicOperator J hrp hα ((z,t),w) = 0)
    (hpos : F.analytic.PositiveAt J hα ((z,t),w))
    {D' : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
    (S : PeriodicQuaternionicSolution D')
    (hDd : ∀ y, D'.defining y < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0)
    (hDc : ∀ y, D'.defining y ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0)
    (hB : D'.background = fun y => packetPaddedBackground n a ha lam (z,y))
    (hF : D'.density = fun y => packetPaddedSource R h a ha κ cR cI v lam (z,y)) :
    ∀ y, D'.defining y ≤ 0 →
      packetFlowPushback D a ha lam z₀ z t w y = D'.background y + S.u y := by
  have hu : ContDiffOn ℝ 2 (packetFlowPushback D a ha lam z₀ z t w) {y | D'.defining y < 0} := by
    intro y hy
    exact (contDiffAt_packetFlowPushback D hr a ha lam z₀ z hz₀ hz hp.2 hrd w
      ((hDd y).mp hy)).contDiffWithinAt
  have huc : ContinuousOn (packetFlowPushback D a ha lam z₀ z t w) {y | D'.defining y ≤ 0} :=
    (continuousOn_packetFlowPushback D a ha lam z₀ z hz₀ hz hp.2 hrc w).mono
      (fun y hy => (hDc y).mp hy)
  have hpositive : ∀ y, D'.defining y < 0 →
      (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y)).PosDef :=
    fun y hy => F.packetFlowPushback_positive J hα hr hrd hz₀ hz hzC hp w hpos ((hDd y).mp hy)
  have he : ∀ y, D'.defining y < 0 →
      OAI.LinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y) = D'.density y := by
    intro y hy
    rw [hF]
    exact F.packetFlowPushback_equation J hα hr hrp hrd hz₀ hz hzC hp w hzero ((hDd y).mp hy)
  apply OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_uniqueness_continuous_lattice D'.dimension e b D'.compact
    hu ((D'.background_smooth.add S.smooth).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).contDiffOn
    (D'.defining_smooth.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) huc
    (D'.background_smooth.add S.smooth).continuous.continuousOn D'.bounded
    D'.defining_periodic (packetFlowPushback_periodic D a ha lam z₀ z hp.2 w)
    (D'.background_periodic.add S.periodic)
    (fun y hy => D'.defining_positive y hy.le) hpositive S.admissible
    (fun y hy => (he y hy).trans (S.equation y hy).symm)
  intro y hy
  have hphy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 := by
    refine le_antisymm ((hDc y).mp hy.le) (le_of_not_gt ?_)
    intro hn
    have hdy := (hDd y).mpr hn
    linarith
  rw [packetFlowPushback_boundary D a ha lam z₀ z hz₀ hp.2 hrd hrc w hphy,
    S.boundary y hy,add_zero,hB]

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Rough_Packet_Family
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

section Data
variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "T" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4
local notation "P" => (Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ)

theorem PaddedPhysicalDataAt.defining_eq
    {a : ℝ} {z : T} {b : Basis ι ℝ P} {B F : T × E → ℝ}
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b}
    (hD : PaddedPhysicalDataAt a z B F D) {x : E}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0) :
    D.defining x = paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x :=
  (hD.defining_germ x hx).eq_of_nhds

theorem PaddedPhysicalDataAt.interior
    {a : ℝ} {z : T} {b : Basis ι ℝ P} {B F : T × E → ℝ}
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b}
    (hD : PaddedPhysicalDataAt a z B F D) (x : E) :
    D.defining x < 0 ↔ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 := by
  constructor
  · intro hx
    rwa [hD.defining_eq ((hD.closed x).mp hx.le)] at hx
  · intro hx
    rwa [hD.defining_eq hx.le]

end Data

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Rough_Packet_FlowIdentification
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped ContDiff

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ}
local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4
local notation "b" => paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)

omit [CompleteSpace T] in
/-- Exact mixed external-parameter/spatial-flow identity for the chosen
target family. This is the identity differentiated in the joint bootstrap. -/
theorem PaddedSolutionFamily.referenceValue_eq_of_packet_flow_branch
    (S : PaddedSolutionFamily (n + 1) a b
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) b
      (S.data z₀).defining} (F : PacketFlowFields A D U α)
    {hΩK : {x | (S.data z₀).defining x < 0} ⊆ {x | (S.data z₀).defining x ≤ 0}}
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) b)
    (hα : 0 ≤ α) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {t : T}
    (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) (hzC : z ∈ C)
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius})
    (w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α)
      (paddedPhysicalSplit (n + 1)) b)
    (hzero : F.analytic.periodicOperator J (S.data z₀).defining_periodic hα ((z,t),w) = 0)
    (hpos : F.analytic.PositiveAt J hα ((z,t),w))
    (x : {x : E | (S.data z₀).defining x ≤ 0}) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val x = S.referenceValue z₀ (z,D.map (t,x)) := by
  have hxD : (S.data z₀).defining (D.map (t,x)) ≤ 0 :=
    (D.closed_domain t hp.2 x).mpr x.property
  have hx : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (D.map (t,x)) ≤ 0 :=
    ((S.physical z₀ hz₀).closed _).mp hxD
  let y : E := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
    (OAI.Analysis.PDE.Green.energyComplexTime z) (D.map (t,x))
  have hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 :=
    (paddedPhysicalTransport_defining (n + 1) a _ _ ha hz.1.le hx).trans_le hx
  have hv := F.packetFlowPushback_identified J hα (S.data z₀).defining_smooth.continuous
    (S.data z₀).defining_periodic (S.physical z₀ hz₀).interior
    (S.physical z₀ hz₀).closed hz₀.1.le hz.1.le hzC hp w hzero hpos (S.solution z)
    (S.physical z hz).interior (S.physical z hz).closed
    (S.physical z hz).background (S.physical z hz).density
    y (((S.physical z hz).closed y).mpr hy)
  rw [(S.physical z hz).background] at hv
  change packetPaddedBackground n a ha lam (z,y) +
    OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val) (packetFlowInverse D a z₀ z t y) =
      packetPaddedBackground n a ha lam (z,y) + (S.solution z).u y at hv
  have hinv : packetFlowInverse D a z₀ z t y = x := by
    apply (D.bijective t hp.2).injective
    exact (packetFlowInverse_map D a z₀ z (t := t) hp.2 y).trans
      (paddedPhysicalTransport_inverse (n + 1) a _ _ ha hz₀.1.le hz.1.le hx)
  rw [hinv,OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (x := (x : E)) _ x.property] at hv
  exact add_left_cancel hv

end OAI.Analysis.Fourier.WavePackets
end
end

section
-- module Solutions.OAIQ538LS.Fourier_WavePackets_Packet_JointFamily
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Module Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff Topology

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ}
local notation "e" => paddedPhysicalSplit (n + 1)
local notation "b" => paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)
attribute [local instance] OAI.Analysis.PDE.Schauder.latticeJetsDualGroup OAI.Analysis.PDE.Schauder.latticeJetsDualSpace
  OAI.Analysis.PDE.Schauder.latticeJetsSecondGroup OAI.Analysis.PDE.Schauder.latticeJetsSecondSpace

/-- The independently chosen genuine packet solutions possess actual
combined smooth parameter/spatial-flow families. This supplies the common
neighborhood needed for all mixed orders of boundary regularity. -/
theorem PaddedSolutionFamily.hasJointGeometricSolutionFamiliesAt_oai
    (S : PaddedSolutionFamily (n + 1) a b
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hh : 0 < h)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hΩK : {x | (S.data z₀).defining x < 0} ⊆ {x | (S.data z₀).defining x ≤ 0}) :
    OAI.Analysis.PDE.Dirichlet.ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := T) e b (S.data z₀).defining
      (S.referenceValue z₀) hΩK α z₀ := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp ((OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a).mem_nhds hz₀)
  have hρ : 0 < δ / 2 := half_pos hδ
  have hclosed : closedBall z₀ (δ / 2) ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a :=
    (closedBall_subset_ball (by linarith)).trans hsub
  obtain ⟨A⟩ := nonempty_packetSmoothCoefficients R h a hh ha κ cR cI v hfreq lam z₀ hz₀.1.le
    (isCompact_closedBall z₀ (δ / 2)) (fun z hz => (hclosed hz).1.le)
  obtain ⟨J⟩ := OAI.Analysis.PDE.Schauder.nonempty_latticeJetLifts (by omega : 0 < n + 2) e b
    (S.data z₀).compact (S.data z₀).defining_smooth (S.data z₀).defining_periodic
    (S.data z₀).bounded (S.data z₀).regular hΩK hα hα1.le
  intro D
  obtain ⟨F⟩ := nonempty_packetFlowFields A D (S.data z₀).compact
    (S.data z₀).defining_smooth.continuous (S.data z₀).defining_periodic
    (S.data z₀).bounded hα.le hα1.le (isOpen_ball (x := z₀) (ε := δ / 2))
  have hp₀ : (z₀,(0:T)) ∈ ball z₀ (δ/2) ×ˢ {t : T | ‖t‖ < D.radius} :=
    ⟨mem_ball_self hρ,by simpa only [norm_zero,Set.mem_ofPred_eq] using D.radius_pos⟩
  have hrl : ∀ x, (S.data z₀).defining x ≤ 0 →
      paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 :=
    fun x hx => ((S.physical z₀ hz₀).closed x).mp hx
  obtain ⟨x,hx⟩ := paddedPhysicalDefining_nonempty (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀.1.le
  let : Nonempty {x | (S.data z₀).defining x ≤ 0} :=
    ⟨⟨x,((S.physical z₀ hz₀).closed x).mpr hx⟩⟩
  have hb := F.base_values (mem_ball_self hρ) (mem_closedBall_self hρ.le) hz₀.1.le hrl
  have hB : ∀ x : {x | (S.data z₀).defining x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.background (z₀,0)) x =
        fderiv ℝ (fderiv ℝ (S.data z₀).background) x := by
    intro x
    rw [(S.physical z₀ hz₀).background]
    exact (hb x).2.2.1
  have hF : ∀ x : {x | (S.data z₀).defining x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.source (z₀,0)) x = (S.data z₀).density x := by
    intro x
    rw [(S.physical z₀ hz₀).density]
    exact (hb x).2.2.2
  obtain ⟨w,W,hW,hW₀,hWsub,hw,_,hsolve⟩ := (S.solution z₀).exists_positive_parameter_family
    F.analytic J hα hα1 (isOpen_ball.prod (isOpen_lt continuous_norm continuous_const)) hp₀
    (fun x => (hb x).1) (fun x => (hb x).2.1) hB hF
  let inc := (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  refine ⟨fun p => inc (w p),W,hW,hW₀,inc.contDiff.comp_contDiffOn hw,?_⟩
  filter_upwards [hW.mem_nhds hW₀] with p hp
  intro x
  exact S.referenceValue_eq_of_packet_flow_branch hz₀ F J hα.le
    (hclosed (ball_subset_closedBall (hWsub hp).1))
    (ball_subset_closedBall (hWsub hp).1) (hWsub hp) (w p)
    (hsolve p hp).1 (hsolve p hp).2 x

end OAI.Analysis.Fourier.WavePackets
end
end

theorem solution.{u_1} : type_of% @OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.hasJointGeometricSolutionFamiliesAt_oai.{u_1} := @OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.hasJointGeometricSolutionFamiliesAt_oai.{u_1}
