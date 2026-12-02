-- Prove2me | solution 1 for OAI.Analysis.PDE.Concentration.packet_combined_energy_local_weak_bound
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T14:00:00.536156+00:00
-- url     : https://prove2.me/submissions/ff3e1538-c1ef-4d38-9d1a-7d3d3a36c1d9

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
import Definitions.hex_81.hex_1f.Def_OAIQ538LSB005
import Definitions.hex_a6.hex_06.Def_OAIQ538LSB006
import Definitions.hex_95.hex_ea.Def_OAIQ538LSB007

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Algebra
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Algebraic quaternionic Hessian and current identities from
`sections/calculus.tex` and `sections/current.tex`.

`hessianMap` acts on an ordinary real Hessian, exactly as in equation
(quaternionic-hessian), and permits either three or four real slots.
-/

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix

noncomputable section

private theorem re_sum {ι : Type*} (t : Finset ι) (f : ι → Q) :
    (∑ i ∈ t, f i).re = ∑ i ∈ t, (f i).re := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

private theorem coe_sum {ι : Type*} (t : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ t, f i : ℝ) : Q) = ∑ i ∈ t, (f i : Q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, Quaternion.coe_add]

theorem threeSlots_orthonormal (α β : Fin 3) :
    (threeSlots α * star (threeSlots β)).re = if α = β then 1 else 0 := by
  fin_cases α <;> fin_cases β <;> (first | (simp [threeSlots, Quaternion.re_mul]; all_goals first | (norm_num [threeSlots, Quaternion.re_mul]; done) | rfl | decide) | (norm_num [threeSlots, Quaternion.re_mul]; done) | norm_num [threeSlots, Quaternion.re_mul])

theorem hessianMap_diagonal_re {m s : Type*} [Fintype s] [DecidableEq s]
    (e : s → Q) (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (H : Matrix (m × s) (m × s) ℝ) (a : m) :
    (hessianMap e H a a).re = ∑ α, H (a, α) (a, α) := by
  simp only [hessianMap, re_sum, Quaternion.re_smul, smul_eq_mul, he]
  simp

theorem outer_isHermitian {m : Type*} (g : m → Q) :
    (outer g).IsHermitian := by
  apply Matrix.ext
  intro a b
  simp [Matrix.conjTranspose_apply, outer]

/-- The quaternionic trace is precisely the ordinary real trace. -/
theorem hessianMap_trace {m s : Type*} [Fintype m] [Fintype s] [DecidableEq s]
    (e : s → Q) (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (H : Matrix (m × s) (m × s) ℝ) (hH : H.IsSymm) :
    Matrix.trace (hessianMap e H) = ((Matrix.trace H : ℝ) : Q) := by
  have hd (a : m) : hessianMap e H a a =
      ((∑ α, H (a, α) (a, α) : ℝ) : Q) := by
    have hh := (hessianMap_isHermitian e H hH).apply a a
    rw [Quaternion.star_eq_self] at hh
    rw [hh, hessianMap_diagonal_re e he]
  simp only [Matrix.trace, Matrix.diag, hd, Fintype.sum_prod_type]
  rw [coe_sum]

/-- The bilinear version of the rank-one rule. -/
theorem hessianMap_tensor {m s : Type*} [Fintype s] (e : s → Q)
    (ξ η : m × s → ℝ) :
    hessianMap e (Matrix.of (fun a b => ξ a * η b)) =
      Matrix.of (fun a b => gradientMap e ξ a * star (gradientMap e η b)) := by
  apply Matrix.ext
  intro a b
  simp only [hessianMap, Matrix.of_apply, gradientMap, star_sum, Quaternion.star_smul,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro β _
  rw [mul_comm]

/-- A left row that kills a column kills the whole image of its outer product. -/
theorem outer_image_tangent {m : Type*} [Fintype m] (ℓ g x : m → Q)
    (h : ∑ a, ℓ a * g a = 0) :
    ∑ a, ℓ a * (outer g *ᵥ x) a = 0 := by
  simp only [outer_mulVec, ← mul_assoc, ← Finset.sum_mul, h, zero_mul]

theorem realCoefficients_isSymm {m s : Type*} (e : s → Q) (A : Matrix m m Q)
    (hA : A.IsHermitian) : (realCoefficients e A).IsSymm := by
  apply Matrix.ext
  intro a b
  change (star (e b.2) * A b.1 a.1 * e a.2).re =
    (star (e a.2) * A a.1 b.1 * e b.2).re
  rw [← Quaternion.re_star (star (e a.2) * A a.1 b.1 * e b.2)]
  simp only [star_mul, star_star, hA.apply b.1 a.1, mul_assoc]

/-- Quaternionic conservation implies conservation of every real coefficient column.
The derivative array `dA` can be the derivatives of any matrix field at a point. -/
theorem realCoefficients_divergence_zero {m s : Type*} [Fintype m] [Fintype s]
    (e : s → Q) (dA : m × s → Matrix m m Q)
    (h : ∀ b, strongDivergence e dA b = 0) (b : m × s) :
    ∑ a : m × s, realCoefficients e (dA a) a b = 0 := by
  simp only [realCoefficients, Fintype.sum_prod_type]
  simp only [← re_sum, ← Finset.sum_mul]
  change (strongDivergence e dA b.1 * e b.2).re = 0
  rw [h, zero_mul]
  rfl

end
end OAI.Analysis.Calculus.Quaternion
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Algebra
attribute [-simp] _root_.OAI.Analysis.Calculus.Current.imaginaryLine_zero _root_.OAI.Analysis.Calculus.Current.realLine_zero _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Algebra of the wave current in `sections/current.tex`.

The complex field here represents the commutative quaternionic plane
`span(1, k)`. The order of quaternionic amplitudes is retained separately
in the outer-product lemmas.
-/

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open scoped Matrix

noncomputable section

/-- Equation (phase-polarization), including its full off-diagonal form. -/
theorem phase_polarization {d : ℕ} (w W v : Fin d → ℂ) :
    ∑ a, phaseRow w a * tangentVector v W a =
      -(∑ i, (w i - W i) * (w i - v i)) / 2 := by
  simp only [Fintype.sum_option, phaseRow, tangentVector, mul_one, one_mul]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, div_eq_mul_inv,
    mul_add, add_mul, Finset.sum_add_distrib]
  simp_rw [show ∀ i, W i * w i = w i * W i from fun i => mul_comm _ _]
  simp only [← mul_assoc, ← Finset.sum_mul]
  ring

/-- Every current vector is killed by its own real phase row. -/
theorem phase_tangent {d : ℕ} (v W : Fin d → ℂ) :
    ∑ a, phaseRow v a * tangentVector v W a = 0 := by
  rw [phase_polarization]
  simp

/-- Every current vector is tangent to the common holomorphic background. -/
theorem background_tangent {d : ℕ} (v W : Fin d → ℂ) :
    ∑ a, phaseRow W a * tangentVector v W a = 0 := by
  rw [phase_polarization]
  simp

theorem complexK_star (z : ℂ) : star (complexK z) = complexK (star z) := by
  ext <;> simp [complexK]

/-- Multiplication in the moving complex plane agrees with complex multiplication. -/
theorem movingEmbedding_mul (e : ℂ) (he : Complex.normSq e = 1) (z w : ℂ) :
    ((z.re : Quaternion ℝ) + (complexK e * qi) * (z.im : Quaternion ℝ)) *
      ((w.re : Quaternion ℝ) + (complexK e * qi) * (w.im : Quaternion ℝ)) =
    (((z * w).re : Quaternion ℝ) +
      (complexK e * qi) * ((z * w).im : Quaternion ℝ)) := by
  simp only [Complex.normSq_apply] at he
  have hp := congrArg (fun t : ℝ => t * z.im * w.im) he
  ext <;> simp [complexK, qi] <;> nlinarith [hp]

/-- The paired-current expansion, including the cross terms between distinct modes.
Here `a,b` are entries of `V`, while `c,d` are entries of `V'`. -/
theorem paired_current_expansion (a b c d e : ℂ) (f g : ℝ) :
    complexK a * ((f : Quaternion ℝ) + (g : Quaternion ℝ) * complexK e * qi) *
      star (complexK d) +
    complexK c * ((f : Quaternion ℝ) - (g : Quaternion ℝ) * complexK e * qi) *
      star (complexK b) =
    complexK ((a * star d + c * star b) * (f : ℂ)) +
      complexK ((a * d - c * b) * (g : ℂ) * e) * qi := by
  ext <;> simp [complexK, qi] <;> ring

/-- Quaternionic amplitudes do not disturb the common left tangency equation. -/
theorem currentColumn_tangent {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ) :
    ∑ a, complexK (phaseRow W a) * currentColumn W v amplitude a = 0 := by
  simp only [currentColumn, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum,
    background_tangent, map_zero, zero_mul, Finset.sum_const_zero]

theorem currentMatrix_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ) :
    (currentMatrix W v amplitude).IsHermitian :=
  OAI.Analysis.Calculus.Quaternion.outer_isHermitian _

theorem currentMatrix_quadratic_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ)
    (x : Index d → Quaternion ℝ) :
    0 ≤ (∑ a, star (x a) * (currentMatrix W v amplitude *ᵥ x) a).re :=
  OAI.Analysis.Calculus.Quaternion.outer_quadratic_nonneg _ _

/-- The image of the full interacting current is tangent to `Φ`. -/
theorem currentMatrix_image_tangent {d : ℕ} {ι : Type*} [Fintype ι]
    (W : Fin d → ℂ) (v : ι → Fin d → ℂ) (amplitude : ι → Quaternion ℝ)
    (x : Index d → Quaternion ℝ) :
    ∑ a, complexK (phaseRow W a) * (currentMatrix W v amplitude *ᵥ x) a = 0 :=
  OAI.Analysis.Calculus.Quaternion.outer_image_tangent _ _ _ (currentColumn_tangent W v amplitude)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Holomorphic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The holomorphic background `Φ` used to define the wave current.
This file proves its differential along every complex direction. -/

namespace OAI.Analysis.Calculus.Current

noncomputable section

/-- `Φ` is holomorphic everywhere in its stated domain. -/
theorem differentiableAt_phi {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    DifferentiableAt ℂ (phi : (Index d → ℂ) → ℂ) z := by
  unfold phi
  fun_prop (disch := exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Divergence
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Calculus.Current.realLine_zero _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differential ingredients for the wave-current divergence calculation.
The Gaussian pair is defined by its actual scalar expression. The calculus
lemmas take ordinary derivative certificates for input curves; they do not
assume the weighted conservation identity to be proved.
-/

namespace OAI.Analysis.Calculus.Current

noncomputable section

/-- Differentiate the exact Euclidean squared distance along an arbitrary real curve. -/
theorem hasDerivAt_squaredDistance {d : ℕ} (W : ℝ → Fin d → ℂ)
    (W' : Fin d → ℂ) (v : Fin d → ℝ) (t : ℝ)
    (hW : ∀ i, HasDerivAt (fun s => W s i) (W' i) t) :
    HasDerivAt (fun s => squaredDistance (W s) v)
      (∑ i, 2 * inner ℝ (W t i - (v i : ℂ)) (W' i)) t := by
  exact HasDerivAt.fun_sum fun i _ => ((hW i).sub_const (v i : ℂ)).norm_sq

/-- Ordinary derivative of the exact logarithmic Gaussian pair. -/
theorem hasDerivAt_gaussianLog {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ → ℝ) (y' : ℝ) (W : ℝ → Fin d → ℂ) (W' : Fin d → ℂ) (t : ℝ)
    (hy : HasDerivAt y y' t) (hy0 : y t ≠ 0)
    (hW : ∀ i, HasDerivAt (fun s => W s i) (W' i) t) :
    HasDerivAt (fun s => gaussianLog κ κ' v v' (y s) (W s))
      (-(d : ℝ) * (y' / y t) -
        ((y' / 2) * (κ * squaredDistance (W t) v + κ' * squaredDistance (W t) v') +
        y t / 2 *
          (κ * (∑ i, 2 * inner ℝ (W t i - (v i : ℂ)) (W' i)) +
           κ' * (∑ i, 2 * inner ℝ (W t i - (v' i : ℂ)) (W' i))))) t := by
  exact ((hy.log hy0).const_mul (-(d : ℝ))).sub
    ((hy.div_const 2).mul
      (((hasDerivAt_squaredDistance W W' v t hW).const_mul κ).add
        ((hasDerivAt_squaredDistance W W' v' t hW).const_mul κ')))

/-- Ordinary derivative of the exact Gaussian pair. -/
theorem hasDerivAt_gaussianPair {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (y : ℝ → ℝ) (y' : ℝ) (W : ℝ → Fin d → ℂ) (W' : Fin d → ℂ) (t : ℝ)
    (hy : HasDerivAt y y' t) (hy0 : y t ≠ 0)
    (hW : ∀ i, HasDerivAt (fun s => W s i) (W' i) t) :
    HasDerivAt (fun s => gaussianPair κ κ' v v' (y s) (W s))
      (gaussianPair κ κ' v v' (y t) (W t) *
       (-(d : ℝ) * (y' / y t) -
        ((y' / 2) * (κ * squaredDistance (W t) v + κ' * squaredDistance (W t) v') +
        y t / 2 *
          (κ * (∑ i, 2 * inner ℝ (W t i - (v i : ℂ)) (W' i)) +
           κ' * (∑ i, 2 * inner ℝ (W t i - (v' i : ℂ)) (W' i)))))) t := by
  exact (hasDerivAt_gaussianLog κ κ' v v' y y' W W' t hy hy0 hW).exp

theorem hasDerivAt_imaginaryLine {d : ℕ} (z h : Index d → ℂ) (a : Index d) :
    HasDerivAt (fun t : ℝ => imaginaryLine z h t a) (h a) 0 := by
  have hc : HasDerivAt (fun t : ℂ => z a + t * h a) (h a) (0 : ℂ) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h a)).const_add (z a)
  exact hc.comp_ofReal

private theorem hasDerivAt_complex_norm {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (h0 : f t ≠ 0) :
    HasDerivAt (fun s => ‖f s‖) (inner ℝ (f t) f' / ‖f t‖) t := by
  have hh := hf.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))
  refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp
  · simp
    ring

theorem hasDerivAt_radius_line {d : ℕ} (z h : Index d → ℂ) (hY : z none ≠ 0) :
    HasDerivAt (fun t => ‖imaginaryLine z h t none‖) (radiusSlope z h) 0 := by
  simpa [imaginaryLine, radiusSlope] using
    hasDerivAt_complex_norm (hasDerivAt_imaginaryLine z h none)
      (by simpa [imaginaryLine] using hY)

theorem hasDerivAt_ratio_line {d : ℕ} (z h : Index d → ℂ) (hY : z none ≠ 0)
    (i : Fin d) :
    HasDerivAt (fun t => ratio (imaginaryLine z h t) i) (ratioSlope z h i) 0 := by
  have hc (a : Index d) : HasDerivAt (fun t : ℂ => z a + t * h a) (h a) (0 : ℂ) := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (h a)).const_add (z a)
  have hh := ((hc (some (some i))).div (hc none) (by simpa using hY)).comp_ofReal
  simpa [ratio, imaginaryLine, ratioSlope] using hh

/-- Every real directional derivative of the exact Gaussian field is verified. -/
theorem hasDerivAt_gaussianField_line {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z h : Index d → ℂ) (hY : z none ≠ 0) :
    HasDerivAt (fun t => gaussianField κ κ' v v' (imaginaryLine z h t))
      (gaussianField κ κ' v v' z * gaussianLogSlope κ κ' v v' z h) 0 := by
  have hh := hasDerivAt_gaussianPair κ κ' v v'
    (fun t => ‖imaginaryLine z h t none‖) (radiusSlope z h)
    (fun t => ratio (imaginaryLine z h t)) (ratioSlope z h) 0
    (hasDerivAt_radius_line z h hY)
    (by simpa [imaginaryLine] using norm_ne_zero_iff.mpr hY)
    (hasDerivAt_ratio_line z h hY)
  simpa only [gaussianField, gaussianLogSlope, imaginaryLine_zero] using hh

theorem gaussianField_barDirectional {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z V : Index d → ℂ) (hY : z none ≠ 0) :
    barDirectional (gaussianField κ κ' v v') z V =
      (gaussianField κ κ' v v' z : ℂ) *
        ((gaussianLogSlope κ κ' v v' z V : ℂ) +
          Complex.I * (gaussianLogSlope κ κ' v v' z (fun a => Complex.I * V a) : ℂ)) := by
  unfold barDirectional
  rw [(hasDerivAt_gaussianField_line κ κ' v v' z V hY).deriv,
    (hasDerivAt_gaussianField_line κ κ' v v' z (fun a => Complex.I * V a) hY).deriv]
  push_cast
  ring

theorem complex_inner_pair (a b : ℂ) :
    (inner ℝ a b : ℂ) + Complex.I * (inner ℝ a (Complex.I * b) : ℂ) = a * star b := by
  apply Complex.ext <;> simp <;> ring

theorem distanceSlope_pair {d : ℕ} (W h : Fin d → ℂ) (v : Fin d → ℝ) :
    (distanceSlope W h v : ℂ) +
      Complex.I * (distanceSlope W (fun i => Complex.I * h i) v : ℂ) =
    2 * ∑ i, (W i - (v i : ℂ)) * star (h i) := by
  simp only [distanceSlope, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination (2 : ℂ) * complex_inner_pair (W i - (v i : ℂ)) (h i)

theorem energySlope_pair {d : ℕ} (y y₁ y₂ : ℝ) (W h : Fin d → ℂ) (v : Fin d → ℝ) :
    (energySlope y W y₁ h v : ℂ) +
      Complex.I * (energySlope y W y₂ (fun i => Complex.I * h i) v : ℂ) =
    ((y₁ : ℂ) + Complex.I * (y₂ : ℂ)) * (squaredDistance W v : ℂ) +
      (y : ℂ) * (2 * ∑ i, (W i - (v i : ℂ)) * star (h i)) := by
  have hd := distanceSlope_pair W h v
  simp only [energySlope, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (y : ℂ) * hd

theorem ratioSlope_I {d : ℕ} (z h : Index d → ℂ) (i : Fin d) :
    ratioSlope z (fun a => Complex.I * h a) i = Complex.I * ratioSlope z h i := by
  unfold ratioSlope
  ring

theorem radiusSlope_pair {d : ℕ} (z h : Index d → ℂ) :
    (radiusSlope z h : ℂ) +
      Complex.I * (radiusSlope z (fun a => Complex.I * h a) : ℂ) =
        z none * star (h none) / (‖z none‖ : ℂ) := by
  unfold radiusSlope
  push_cast
  rw [← mul_div_assoc, ← add_div, complex_inner_pair]

theorem ratioSlope_tangentVector {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0)
    (v : Fin d → ℝ) (i : Fin d) :
    ratioSlope z (tangentVector (fun i => (v i : ℂ)) (ratio z)) i =
      ((v i : ℂ) - ratio z i) / (2 * z none) := by
  simp only [ratioSlope, tangentVector, ratio]
  field_simp
  ring

theorem radiusSlope_tangentVector_pair {d : ℕ} (z : Index d → ℂ)
    (v : Fin d → ℝ) :
    (radiusSlope z (tangentVector (fun i => (v i : ℂ)) (ratio z)) : ℂ) +
      Complex.I * (radiusSlope z
        (fun a => Complex.I * tangentVector (fun i => (v i : ℂ)) (ratio z) a) : ℂ) =
      z none / (‖z none‖ : ℂ) := by
  rw [radiusSlope_pair]
  simp [tangentVector]

theorem norm_square_eq_mul_star (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
  rw [← Complex.ofReal_pow]
  apply Complex.ext <;> simp [Complex.sq_norm, Complex.normSq_apply] <;> ring

theorem norm_div_star (Y : ℂ) (hY : Y ≠ 0) :
    (‖Y‖ : ℂ) / star Y = Y / (‖Y‖ : ℂ) := by
  have hn : (‖Y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hs : star Y ≠ 0 := star_ne_zero.mpr hY
  apply (div_eq_div_iff hs hn).mpr
  simpa only [← pow_two] using norm_square_eq_mul_star Y

theorem squaredDistance_coe {d : ℕ} (W : Fin d → ℂ) (v : Fin d → ℝ) :
    (squaredDistance W v : ℂ) =
      ∑ i, (W i - (v i : ℂ)) * star (W i - (v i : ℂ)) := by
  simp only [squaredDistance, Complex.ofReal_sum, Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro i _
  exact norm_square_eq_mul_star _

private theorem gaussian_energy_cancellation {d : ℕ} (Y : ℂ) (hY : Y ≠ 0)
    (W : Fin d → ℂ) (v w : Fin d → ℝ) :
    (Y / (‖Y‖ : ℂ)) * (squaredDistance W w : ℂ) +
      (‖Y‖ : ℂ) * (2 * ∑ i, (W i - (w i : ℂ)) *
        star (((v i : ℂ) - W i) / (2 * Y))) =
    (Y / (‖Y‖ : ℂ)) * ∑ i, (W i - (w i : ℂ)) * ((v i : ℂ) - (w i : ℂ)) := by
  rw [squaredDistance_coe]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hs : star Y ≠ 0 := star_ne_zero.mpr hY
  have hc : (‖Y‖ : ℂ) * (2 * ((W i - (w i : ℂ)) *
      star (((v i : ℂ) - W i) / (2 * Y)))) =
      ((‖Y‖ : ℂ) / star Y) * (W i - (w i : ℂ)) * ((v i : ℂ) - star (W i)) := by
    simp only [star_div₀, star_sub, star_mul, star_ofNat, Complex.star_def,
      Complex.conj_ofReal]
    field_simp
  rw [hc, norm_div_star Y hY]
  simp only [star_sub, Complex.star_def, Complex.conj_ofReal]
  ring

/-- The Gaussian directional cancellation in equation (gaussian-directional-identity),
written using the two actual real differential components already proved above. -/
theorem gaussian_energy_tangent_pair {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0)
    (v w : Fin d → ℝ) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    (energySlope ‖z none‖ (ratio z) (radiusSlope z V) (ratioSlope z V) w : ℂ) +
      Complex.I * (energySlope ‖z none‖ (ratio z)
        (radiusSlope z (fun a => Complex.I * V a))
        (ratioSlope z (fun a => Complex.I * V a)) w : ℂ) =
      (z none / (‖z none‖ : ℂ)) *
        ∑ i, (ratio z i - (w i : ℂ)) * ((v i : ℂ) - (w i : ℂ)) := by
  dsimp only
  rw [funext (ratioSlope_I z (tangentVector (fun i => (v i : ℂ)) (ratio z)))]
  rw [energySlope_pair, radiusSlope_tangentVector_pair]
  simp_rw [ratioSlope_tangentVector z hY]
  exact gaussian_energy_cancellation (z none) hY (ratio z) v w

theorem gaussianLogSlope_energy {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z h : Index d → ℂ) :
    gaussianLogSlope κ κ' v v' z h =
      -(d : ℝ) * (radiusSlope z h / ‖z none‖) -
      (κ * energySlope ‖z none‖ (ratio z) (radiusSlope z h) (ratioSlope z h) v +
       κ' * energySlope ‖z none‖ (ratio z) (radiusSlope z h) (ratioSlope z h) v') / 2 := by
  unfold gaussianLogSlope energySlope distanceSlope
  ring

theorem gaussian_energy_tangent_pair_phase {d : ℕ} (z : Index d → ℂ)
    (hY : z none ≠ 0) (v w : Fin d → ℝ) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    (energySlope ‖z none‖ (ratio z) (radiusSlope z V) (ratioSlope z V) w : ℂ) +
      Complex.I * (energySlope ‖z none‖ (ratio z)
        (radiusSlope z (fun a => Complex.I * V a))
        (ratioSlope z (fun a => Complex.I * V a)) w : ℂ) =
      -2 * (z none / (‖z none‖ : ℂ)) *
        (∑ a, phaseRow (fun i => (w i : ℂ)) a * V a) := by
  dsimp only
  rw [gaussian_energy_tangent_pair z hY, phase_polarization]
  have hs : (∑ i, ((w i : ℂ) - ratio z i) * ((w i : ℂ) - (v i : ℂ))) =
      ∑ i, (ratio z i - (w i : ℂ)) * ((v i : ℂ) - (w i : ℂ)) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hs]
  ring

/-- The full logarithmic Gaussian directional identity, for two distinct modes. -/
theorem gaussianLogSlope_tangent_pair {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    (gaussianLogSlope κ κ' v v' z V : ℂ) +
      Complex.I * (gaussianLogSlope κ κ' v v' z (fun a => Complex.I * V a) : ℂ) =
      (z none / (‖z none‖ : ℂ)) *
        (-(d : ℂ) / (‖z none‖ : ℂ) +
          (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * V a) := by
  dsimp only
  have hr := radiusSlope_tangentVector_pair z v
  have hv := gaussian_energy_tangent_pair_phase z hY v v
  have hv' := gaussian_energy_tangent_pair_phase z hY v v'
  dsimp only at hv hv'
  rw [phase_tangent] at hv
  simp only [mul_zero] at hv
  simp only [gaussianLogSlope_energy, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_ofNat]
  linear_combination (-(d : ℂ) / (‖z none‖ : ℂ)) * hr -
    ((κ : ℂ) / 2) * hv - ((κ' : ℂ) / 2) * hv'

/-- Equation (current-log-derivative) applied to the exact scalar Gaussian field. -/
theorem gaussianField_tangent_derivative {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    barDirectional (gaussianField κ κ' v v') z V =
      (gaussianField κ κ' v v' z : ℂ) * (z none / (‖z none‖ : ℂ)) *
        (-(d : ℂ) / (‖z none‖ : ℂ) +
          (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * V a) := by
  dsimp only
  rw [gaussianField_barDirectional κ κ' v v' z _ hY,
    gaussianLogSlope_tangent_pair κ κ' v v' z hY]
  ring

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Wirtinger
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Calculus.Current.realLine_zero _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coordinate Wirtinger operators and their relation to real directional derivatives. -/

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem hasDerivAt_imaginaryLine_vector {d : ℕ} (z V : Index d → ℂ) :
    HasDerivAt (imaginaryLine z V) V 0 := by
  have hh := ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add z
  have e : imaginaryLine z V = fun t : ℝ => z + id t • V := by
    funext t a
    simp [imaginaryLine, Complex.real_smul]
  rw [e]
  exact hh.congr_deriv (by simp)

theorem deriv_imaginaryLine {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℝ f z) :
    deriv (fun t : ℝ => f (imaginaryLine z V t)) 0 = (fderiv ℝ f z) V := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (imaginaryLine z V 0) := by
    simpa only [imaginaryLine_zero] using hf.hasFDerivAt
  have hh := hf'.comp_hasDerivAt 0 (hasDerivAt_imaginaryLine_vector z V)
  simpa only [imaginaryLine_zero, Function.comp_def] using hh.deriv

private theorem single_complex_split {d : ℕ} (a : Index d) (c : ℂ) :
    Pi.single a c = c.re • (Pi.single a (1 : ℂ) : Index d → ℂ) +
      c.im • (Pi.single a Complex.I : Index d → ℂ) := by
  ext b
  by_cases h : b = a
  · subst b
    simp only [Pi.single_eq_same, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_one]
    apply Complex.ext <;> simp
  · simp [Pi.single_eq_of_ne h]

private theorem realLinear_single_pair {d : ℕ} (F : (Index d → ℂ) →L[ℝ] ℂ)
    (a : Index d) (c : ℂ) :
    F (Pi.single a c) + Complex.I * F (Pi.single a (Complex.I * c)) =
      star c * (F (Pi.single a 1) + Complex.I * F (Pi.single a Complex.I)) := by
  rw [single_complex_split a c, single_complex_split a (Complex.I * c)]
  simp only [map_add, map_smul, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  have hc : star c = (c.re : ℂ) - Complex.I * (c.im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hc]
  push_cast
  ring_nf
  simp

theorem realLinear_barDirectional {d : ℕ} (F : (Index d → ℂ) →L[ℝ] ℂ)
    (V : Index d → ℂ) :
    F V + Complex.I * F (fun a => Complex.I * V a) =
      ∑ a, star (V a) * (F (Pi.single a 1) + Complex.I * F (Pi.single a Complex.I)) := by
  conv_lhs =>
    arg 1
    rw [← Finset.univ_sum_single V, map_sum]
  conv_lhs =>
    arg 2
    arg 2
    rw [← Finset.univ_sum_single (fun a => Complex.I * V a), map_sum]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  exact realLinear_single_pair F a (V a)

/-- The two real directional derivatives equal exactly the manuscript's weighted
coordinate operator `∑ conj(Vₐ) barDₐ`. -/
theorem complexBarDirectional_eq_sum {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℝ f z) :
    complexBarDirectional f z V = ∑ a, star (V a) * barD f z a := by
  simp only [complexBarDirectional, barD, deriv_imaginaryLine f z _ hf]
  exact realLinear_barDirectional _ _

theorem differentiableAt_gaussianField {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    DifferentiableAt ℝ (gaussianField κ κ' v v') z := by
  have hn : ‖z none‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  have hy : DifferentiableAt ℝ (fun w : Index d → ℂ => ‖w none‖) z :=
    (differentiableAt_apply none z).norm ℂ hY
  have hs (w : Fin d → ℝ) :
      DifferentiableAt ℝ (fun q => squaredDistance (ratio q) w) z := by
    apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.norm_sq (𝕜 := ℂ)
    unfold ratio
    simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
      ((differentiableAt_apply (𝕜 := ℝ) (some (some i)) z).mul
        ((differentiableAt_apply (𝕜 := ℝ) none z).inv hY)).sub_const (w i : ℂ)
  have hsv := hs v
  have hsv' := hs v'
  unfold gaussianField gaussianPair gaussianLog
  fun_prop (disch := assumption)

theorem complexBarDirectional_gaussianField {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z V : Index d → ℂ) (hY : z none ≠ 0) :
    complexBarDirectional (fun w => (gaussianField κ κ' v v' w : ℂ)) z V =
      barDirectional (gaussianField κ κ' v v') z V := by
  unfold complexBarDirectional barDirectional
  rw [(hasDerivAt_gaussianField_line κ κ' v v' z V hY).ofReal_comp.deriv,
    (hasDerivAt_gaussianField_line κ κ' v v' z (fun a => Complex.I * V a) hY).ofReal_comp.deriv,
    (hasDerivAt_gaussianField_line κ κ' v v' z V hY).deriv,
    (hasDerivAt_gaussianField_line κ κ' v v' z (fun a => Complex.I * V a) hY).deriv]

/-- The exact coordinate differential identity for the cross-mode Gaussian weight. -/
theorem gaussianField_coordinate_identity {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    let V := tangentVector (fun i => (v i : ℂ)) (ratio z)
    (∑ a, star (V a) * barD (fun w => (gaussianField κ κ' v v' w : ℂ)) z a) =
      (gaussianField κ κ' v v' z : ℂ) * (z none / (‖z none‖ : ℂ)) *
        (-(d : ℂ) / (‖z none‖ : ℂ) +
          (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * V a) := by
  dsimp only
  have hf : DifferentiableAt ℝ (fun w => (gaussianField κ κ' v v' w : ℂ)) z := by
    exact Complex.ofRealCLM.differentiableAt.comp z
      (differentiableAt_gaussianField κ κ' v v' z hY)
  rw [← complexBarDirectional_eq_sum _ z _ hf,
    complexBarDirectional_gaussianField κ κ' v v' z _ hY]
  exact gaussianField_tangent_derivative κ κ' v v' z hY

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Coefficients
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Calculus.Current.realLine_zero _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual coordinate derivatives of the current's holomorphic coefficient vector. -/

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem hasDerivAt_tangentField_coordinate {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (a : Index d) (c : ℂ) :
    HasDerivAt
      (fun q : ℂ => tangentField v (fun b => z b + q * (Pi.single a c : Index d → ℂ) b) a)
      (tangentSelfSlope z c a) 0 := by
  cases a with
  | none =>
    simpa [tangentField, tangentVector, tangentSelfSlope] using
      hasDerivAt_const (0 : ℂ) (1 : ℂ)
  | some a =>
    cases a with
    | none =>
      simpa [tangentField, tangentVector, tangentSelfSlope, ratio, Pi.single_apply] using
        hasDerivAt_const (0 : ℂ)
          (-(∑ i, (z (some (some i)) / z none) * (v i : ℂ)) / 2)
    | some i =>
      have hh := (((((hasDerivAt_id (0 : ℂ)).mul_const c).const_add
        (z (some (some i)))).div_const (z none)).const_add (v i : ℂ)).div_const 2
      refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_deriv (Eq.symm ?_)
      · beta_reduce
        simp [tangentField, tangentVector, ratio]
      · simp only [tangentSelfSlope, one_mul]
        ring

theorem barD_conjugate_tangentField_self {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (a : Index d) :
    barD (fun w => star (tangentField v w a)) z a =
      star (tangentSelfSlope z 2 a) := by
  have hr := (hasDerivAt_tangentField_coordinate v z a 1).comp_ofReal.star
  have hi := (hasDerivAt_tangentField_coordinate v z a Complex.I).comp_ofReal.star
  unfold barD
  rw [show deriv (fun t : ℝ => star (tangentField v (imaginaryLine z (Pi.single a 1) t) a)) 0 =
      star (tangentSelfSlope z 1 a) from hr.deriv]
  rw [show deriv (fun t : ℝ => star (tangentField v (imaginaryLine z (Pi.single a Complex.I) t) a)) 0 =
      star (tangentSelfSlope z Complex.I a) from hi.deriv]
  cases a with
  | none => simp [tangentSelfSlope]
  | some a =>
    cases a with
    | none => simp [tangentSelfSlope]
    | some i =>
      simp only [tangentSelfSlope, star_div₀, star_mul, star_ofNat,
        Complex.star_def, map_one, Complex.conj_I]
      ring_nf
      simp
      ring

/-- Equation (current-derivatives): the coefficient divergence is `d / conj(Y)`. -/
theorem tangentField_coefficient_divergence {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) :
    ∑ a, barD (fun w => star (tangentField v w a)) z a = (d : ℂ) / star (z none) := by
  simp only [barD_conjugate_tangentField_self, Fintype.sum_option, tangentSelfSlope]
  simp [div_eq_mul_inv, mul_inv_rev]
  left
  ring

theorem differentiableAt_tangentField_complex {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a : Index d) :
    DifferentiableAt ℂ (fun w => tangentField v w a) z := by
  have hratio (i : Fin d) : DifferentiableAt ℂ (fun w => ratio w i) z := by
    unfold ratio
    fun_prop (disch := assumption)
  cases a with
  | none => exact differentiableAt_const _
  | some a =>
    cases a with
    | none =>
      change DifferentiableAt ℂ (fun w => -(∑ i, ratio w i * (v i : ℂ)) / 2) z
      fun_prop
    | some i =>
      change DifferentiableAt ℂ (fun w => ((v i : ℂ) + ratio w i) / 2) z
      fun_prop

theorem differentiableAt_tangentField {d : ℕ} (v : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a : Index d) :
    DifferentiableAt ℝ (fun w => tangentField v w a) z :=
  (differentiableAt_tangentField_complex v z hY a).restrictScalars ℝ

theorem hasDerivAt_function_line {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun t : ℝ => f (imaginaryLine z V t)) ((fderiv ℝ f z) V) 0 := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (imaginaryLine z V 0) := by
    simpa only [imaginaryLine_zero] using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 (hasDerivAt_imaginaryLine_vector z V)

theorem barD_mul {d : ℕ} (f g : (Index d → ℂ) → ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Index d) :
    barD (fun w => f w * g w) z a = barD f z a * g z + f z * barD g z a := by
  have h1 := (hasDerivAt_function_line f z (Pi.single a 1) hf).fun_mul
    (hasDerivAt_function_line g z (Pi.single a 1) hg)
  have hi := (hasDerivAt_function_line f z (Pi.single a Complex.I) hf).fun_mul
    (hasDerivAt_function_line g z (Pi.single a Complex.I) hg)
  simp only [barD, h1.deriv, hi.deriv, imaginaryLine_zero,
    deriv_imaginaryLine f z _ hf, deriv_imaginaryLine g z _ hg]
  ring

/-- The exact weighted coordinate divergence from (current-derivatives), with all
derivatives evaluated on the actual Gaussian and tangent fields. -/
theorem weighted_tangentField_divergence {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    (∑ a, barD (fun w => star (tangentField v w a) *
      (gaussianField κ κ' v v' w : ℂ)) z a) =
      (gaussianField κ κ' v v' z : ℂ) * (z none / (‖z none‖ : ℂ)) *
        (κ' : ℂ) * ∑ a, phaseRow (fun i => (v' i : ℂ)) a * tangentField v z a := by
  have hg : DifferentiableAt ℝ (fun w => (gaussianField κ κ' v v' w : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      (differentiableAt_gaussianField κ κ' v v' z hY)
  simp_rw [barD_mul _ _ z ((differentiableAt_tangentField v z hY _).star) hg]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, tangentField_coefficient_divergence]
  have hgcoord := gaussianField_coordinate_identity κ κ' v v' z hY
  change (∑ a, star (tangentField v z a) *
    barD (fun w => (gaussianField κ κ' v v' w : ℂ)) z a) = _ at hgcoord
  rw [hgcoord]
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hs : star (z none) ≠ 0 := star_ne_zero.mpr hY
  have he : (d : ℂ) / star (z none) =
      (z none / (‖z none‖ : ℂ)) * ((d : ℂ) / (‖z none‖ : ℂ)) := by
    rw [← norm_div_star (z none) hY]
    field_simp
  rw [he]
  dsimp only [tangentField]
  ring

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_ComplexDerivatives
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Calculus.Current.realLine_zero _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem hasDerivAt_holomorphic_line {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℂ f z) :
    HasDerivAt (fun t : ℝ => f (imaginaryLine z V t)) ((fderiv ℂ f z) V) 0 := by
  have hline : HasDerivAt (fun t : ℂ => z + t • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add z
  have hf' : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • V) := by
    simpa using hf.hasFDerivAt
  have hh := (hf'.comp_hasDerivAt 0 hline).comp_ofReal
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  congr 1

theorem complexBarDirectional_holomorphic {d : ℕ} (f : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℂ f z) :
    complexBarDirectional f z V = 0 := by
  unfold complexBarDirectional
  rw [(hasDerivAt_holomorphic_line f z V hf).deriv,
    (hasDerivAt_holomorphic_line f z (fun a => Complex.I * V a) hf).deriv]
  change (fderiv ℂ f z) V + Complex.I * (fderiv ℂ f z) (Complex.I • V) = 0
  rw [map_smul]
  simp only [smul_eq_mul]
  rw [← mul_assoc, Complex.I_mul_I]
  ring

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_MovingFrame
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Calculus.Current.realLine_zero _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem hasDerivAt_tangentField_line {d : ℕ} (v : Fin d → ℝ)
    (z h : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    HasDerivAt (fun t : ℝ => tangentField v (imaginaryLine z h t) b)
      (tangentSlope v z h b) 0 := by
  cases b with
  | none => exact hasDerivAt_const _ _
  | some b =>
    cases b with
    | none =>
      simpa only [tangentField, tangentVector, tangentSlope, Pi.neg_apply,
        Finset.sum_apply] using ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
        (hasDerivAt_ratio_line z h hY i).mul_const (v i : ℂ))).neg).div_const 2
    | some i =>
      exact ((hasDerivAt_ratio_line z h hY i).const_add (v i : ℂ)).div_const 2

theorem tangentSlope_I {d : ℕ} (v : Fin d → ℝ)
    (z h : Index d → ℂ) (b : Index d) :
    tangentSlope v z (fun a => Complex.I * h a) b =
      Complex.I * tangentSlope v z h b := by
  cases b with
  | none => simp [tangentSlope]
  | some b =>
    cases b with
    | none => simp only [tangentSlope, ratioSlope_I, mul_assoc, ← Finset.mul_sum] <;> ring
    | some i => simp only [tangentSlope, ratioSlope_I] <;> ring

theorem complexBarDirectional_conjugate_tangentField {d : ℕ} (v : Fin d → ℝ)
    (z h : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    complexBarDirectional (fun w => star (tangentField v w b)) z h =
      2 * star (tangentSlope v z h b) := by
  unfold complexBarDirectional
  rw [(hasDerivAt_tangentField_line v z h hY b).star.deriv,
    (hasDerivAt_tangentField_line v z (fun a => Complex.I * h a) hY b).star.deriv,
    tangentSlope_I]
  simp only [star_mul, Complex.star_def, Complex.conj_I]
  ring_nf
  simp
  ring

theorem differentiableAt_movingUnit {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    DifferentiableAt ℝ (movingUnit (d := d)) z := by
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hy : DifferentiableAt ℝ (fun w : Index d → ℂ => (‖w none‖ : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z
      ((differentiableAt_apply none z).norm ℂ hY)
  unfold movingUnit
  simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
    (differentiableAt_apply (𝕜 := ℝ) none z).fun_mul (hy.inv hn)

theorem hasDerivAt_conjugate_movingUnit_line {d : ℕ} (z h : Index d → ℂ)
    (hY : z none ≠ 0) :
    HasDerivAt (fun t : ℝ => star (movingUnit (imaginaryLine z h t)))
      ((star (h none) * (‖z none‖ : ℂ) - star (z none) * (radiusSlope z h : ℂ)) /
        (‖z none‖ : ℂ) ^ 2) 0 := by
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hh := ((hasDerivAt_imaginaryLine z h none).star).div
    (hasDerivAt_radius_line z h hY).ofReal_comp (by simpa using hn)
  refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    simp [movingUnit, star_div₀]
  · simp

theorem complexBarDirectional_conjugate_movingUnit {d : ℕ} (z h : Index d → ℂ)
    (hY : z none ≠ 0) :
    complexBarDirectional (fun w => star (movingUnit w)) z h =
      star (h none) / (‖z none‖ : ℂ) := by
  unfold complexBarDirectional
  rw [(hasDerivAt_conjugate_movingUnit_line z h hY).deriv,
    (hasDerivAt_conjugate_movingUnit_line z (fun a => Complex.I * h a) hY).deriv]
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hp := radiusSlope_pair z h
  have hs := norm_square_eq_mul_star (z none)
  simp only [star_mul, Complex.star_def, Complex.conj_I]
  calc
    _ = 2 * star (h none) / (‖z none‖ : ℂ) -
        star (z none) / (‖z none‖ : ℂ) ^ 2 *
          ((radiusSlope z h : ℂ) + Complex.I *
            (radiusSlope z (fun a => Complex.I * h a) : ℂ)) := by
      simp only [Complex.star_def]
      field_simp
      ring_nf
      simp
      ring
    _ = _ := by
      rw [hp]
      simp only [Complex.star_def] at hs ⊢
      field_simp
      linear_combination (starRingEnd ℂ (h none)) * hs

theorem movingUnit_mul_star {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    movingUnit z * star (movingUnit z) = 1 := by
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hs := norm_square_eq_mul_star (z none)
  simp only [movingUnit, star_div₀, Complex.star_def, Complex.conj_ofReal]
  field_simp
  exact hs.symm

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Cancellation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup
attribute [-simp] _root_.OAI.Analysis.Calculus.Current.realLine_zero _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem tangentSlope_antisymmetry {d : ℕ} (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    2 * star (tangentSlope v' z (tangentField v z) b) -
        2 * star (tangentSlope v z (tangentField v' z) b) =
      -(star (tangentField v' z b) - star (tangentField v z b)) / star (z none) := by
  have hs : star (z none) ≠ 0 := star_ne_zero.mpr hY
  cases b with
  | none => simp [tangentSlope, tangentField, tangentVector]
  | some b =>
    cases b with
    | none =>
      simp only [tangentSlope, tangentField, tangentVector,
        ratioSlope_tangentVector z hY, star_div₀, star_neg, star_sum, star_mul,
        star_ofNat, star_sub, Complex.star_def, Complex.conj_ofReal]
      have hh : (∑ i, (v' i : ℂ) * (((v i : ℂ) - star (ratio z i)) /
          (star (z none) * 2))) -
          (∑ i, (v i : ℂ) * (((v' i : ℂ) - star (ratio z i)) /
          (star (z none) * 2))) =
          ((∑ i, (v i : ℂ) * star (ratio z i)) -
            (∑ i, (v' i : ℂ) * star (ratio z i))) / (star (z none) * 2) := by
        simp only [← Finset.sum_sub_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      simp only [Complex.star_def] at hh
      linear_combination -hh
    | some i =>
      simp only [tangentSlope, tangentField, tangentVector,
        ratioSlope_tangentVector z hY, star_div₀, star_add, star_mul,
        star_ofNat, star_sub, Complex.star_def, Complex.conj_ofReal]
      field_simp
      ring

/-- The final residual in (current-final-cancellation) vanishes. This includes
the nonconstant moving-plane contribution, not merely scalar conservation. -/
theorem current_final_cancellation {d : ℕ} (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (star (tangentField v' z b) - star (tangentField v z b)) / (‖z none‖ : ℂ) +
      star (movingUnit z) *
        (complexBarDirectional (fun w => star (tangentField v' w b)) z (tangentField v z) -
          complexBarDirectional (fun w => star (tangentField v w b)) z (tangentField v' z)) = 0 := by
  rw [complexBarDirectional_conjugate_tangentField v' z _ hY,
    complexBarDirectional_conjugate_tangentField v z _ hY,
    tangentSlope_antisymmetry v v' z hY]
  have hn : (‖z none‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hY
  have hs : star (z none) ≠ 0 := star_ne_zero.mpr hY
  simp only [movingUnit, star_div₀, Complex.star_def, Complex.conj_ofReal] at *
  field_simp
  ring

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Operations
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Calculus.Current.realLine_zero _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem barD_add {d : ℕ} (f g : (Index d → ℂ) → ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Index d) :
    barD (fun w => f w + g w) z a = barD f z a + barD g z a := by
  have h1 := (hasDerivAt_function_line f z (Pi.single a 1) hf).fun_add
    (hasDerivAt_function_line g z (Pi.single a 1) hg)
  have hi := (hasDerivAt_function_line f z (Pi.single a Complex.I) hf).fun_add
    (hasDerivAt_function_line g z (Pi.single a Complex.I) hg)
  simp only [barD, h1.deriv, hi.deriv,
    deriv_imaginaryLine f z _ hf, deriv_imaginaryLine g z _ hg]
  ring

theorem barD_sub {d : ℕ} (f g : (Index d → ℂ) → ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Index d) :
    barD (fun w => f w - g w) z a = barD f z a - barD g z a := by
  have h1 := (hasDerivAt_function_line f z (Pi.single a 1) hf).fun_sub
    (hasDerivAt_function_line g z (Pi.single a 1) hg)
  have hi := (hasDerivAt_function_line f z (Pi.single a Complex.I) hf).fun_sub
    (hasDerivAt_function_line g z (Pi.single a Complex.I) hg)
  simp only [barD, h1.deriv, hi.deriv,
    deriv_imaginaryLine f z _ hf, deriv_imaginaryLine g z _ hg]
  ring

theorem barD_const {d : ℕ} (c : ℂ) (z : Index d → ℂ) (a : Index d) :
    barD (fun _ => c) z a = 0 := by simp [barD]

theorem barD_mul_const {d : ℕ} (f : (Index d → ℂ) → ℂ) (c : ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (a : Index d) :
    barD (fun w => f w * c) z a = barD f z a * c := by
  rw [barD_mul _ _ z hf (differentiableAt_const c), barD_const]
  ring

theorem complexBarDirectional_mul {d : ℕ} (f g : (Index d → ℂ) → ℂ)
    (z V : Index d → ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    complexBarDirectional (fun w => f w * g w) z V =
      complexBarDirectional f z V * g z + f z * complexBarDirectional g z V := by
  rw [complexBarDirectional_eq_sum _ z V (hf.fun_mul hg),
    complexBarDirectional_eq_sum _ z V hf, complexBarDirectional_eq_sum _ z V hg]
  simp_rw [barD_mul _ _ z hf hg]
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem gaussianField_swap {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ) :
    gaussianField κ κ' v v' = gaussianField κ' κ v' v := by
  funext z
  unfold gaussianField gaussianPair gaussianLog
  congr 2
  ring

theorem differentiableAt_gaussianField_complex {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) :
    DifferentiableAt ℝ (fun w => (gaussianField κ κ' v v' w : ℂ)) z :=
  Complex.ofRealCLM.differentiableAt.comp z
    (differentiableAt_gaussianField κ κ' v v' z hY)

/-- Product rule for a weighted vector, retaining the actual differential
operator on the arbitrary smooth scalar factor. -/
theorem weighted_tangentField_product_divergence {d : ℕ} (κ κ' : ℝ)
    (v v' : Fin d → ℝ) (f : (Index d → ℂ) → ℂ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (hf : DifferentiableAt ℝ f z) :
    (∑ a, barD (fun w => (star (tangentField v w a) *
      (gaussianField κ κ' v v' w : ℂ)) * f w) z a) =
      ((gaussianField κ κ' v v' z : ℂ) * movingUnit z * (κ' : ℂ) *
        ∑ a, phaseRow (fun i => (v' i : ℂ)) a * tangentField v z a) * f z +
      (gaussianField κ κ' v v' z : ℂ) * complexBarDirectional f z (tangentField v z) := by
  have hg := differentiableAt_gaussianField_complex κ κ' v v' z hY
  have ha (a : Index d) := barD_mul
    (fun w => star (tangentField v w a) * (gaussianField κ κ' v v' w : ℂ)) f z
      (((differentiableAt_tangentField v z hY a).star).fun_mul hg) hf a
  simp_rw [ha]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    weighted_tangentField_divergence κ κ' v v' z hY,
    complexBarDirectional_eq_sum _ z _ hf]
  congr 1
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Pairs
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem differentiableAt_pairedC {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    DifferentiableAt ℝ (fun w => pairedC κ κ' v v' w a b) z := by
  have hv := differentiableAt_tangentField v z hY
  have hv' := differentiableAt_tangentField v' z hY
  exact (((hv a).fun_mul (hv' b).star).fun_add ((hv' a).fun_mul (hv b).star)).fun_mul
    (differentiableAt_gaussianField_complex κ κ' v v' z hY)

theorem differentiableAt_pairedE {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    DifferentiableAt ℝ (fun w => pairedE κ κ' v v' w a b) z := by
  have hv := differentiableAt_tangentField v z hY
  have hv' := differentiableAt_tangentField v' z hY
  exact ((((hv a).fun_mul (hv' b)).fun_sub ((hv' a).fun_mul (hv b))).fun_mul
    (differentiableAt_gaussianField_complex κ κ' v v' z hY)).fun_mul
      (differentiableAt_movingUnit z hY)

theorem moving_antisymmetric_derivative {d : ℕ} (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    complexBarDirectional (fun w => star (tangentField v' w b) * star (movingUnit w))
        z (tangentField v z) =
      complexBarDirectional (fun w => star (tangentField v w b) * star (movingUnit w))
        z (tangentField v' z) := by
  have he := (differentiableAt_movingUnit z hY).star
  rw [complexBarDirectional_mul _ _ z _ ((differentiableAt_tangentField v' z hY b).star) he,
    complexBarDirectional_mul _ _ z _ ((differentiableAt_tangentField v z hY b).star) he,
    complexBarDirectional_conjugate_movingUnit z _ hY,
    complexBarDirectional_conjugate_movingUnit z _ hY]
  have ht : tangentField v z none = 1 := rfl
  have ht' : tangentField v' z none = 1 := rfl
  rw [ht, ht', star_one]
  have hc := current_final_cancellation v v' z hY b
  linear_combination hc

/-- The complex part of every paired current has the exact required
antiholomorphic divergence. -/
theorem pairedC_imaginary_divergence {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a, barD (fun w => star (pairedC κ κ' v v' w a b)) z a) =
      (gaussianField κ κ' v v' z : ℂ) * movingUnit z *
        (crossPhase κ' v' (tangentField v z) * tangentField v' z b +
          crossPhase κ v (tangentField v' z) * tangentField v z b) := by
  have hg := differentiableAt_gaussianField_complex κ κ' v v' z hY
  have hv := differentiableAt_tangentField v z hY
  have hv' := differentiableAt_tangentField v' z hY
  have hform (a : Index d) : (fun w => star (pairedC κ κ' v v' w a b)) =
      (fun w => (star (tangentField v w a) * (gaussianField κ κ' v v' w : ℂ)) *
          tangentField v' w b +
        (star (tangentField v' w a) * (gaussianField κ κ' v v' w : ℂ)) *
          tangentField v w b) := by
    funext w
    simp only [pairedC, star_mul, star_add, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  simp_rw [hform, barD_add _ _ z (((hv _).star.fun_mul hg).fun_mul (hv' b))
    (((hv' _).star.fun_mul hg).fun_mul (hv b))]
  rw [Finset.sum_add_distrib]
  have h1 := weighted_tangentField_product_divergence κ κ' v v'
    (fun w => tangentField v' w b) z hY (hv' b)
  have h2 := weighted_tangentField_product_divergence κ' κ v' v
    (fun w => tangentField v w b) z hY (hv b)
  rw [← gaussianField_swap κ κ' v v'] at h2
  rw [h1, h2, complexBarDirectional_holomorphic _ z _
    (differentiableAt_tangentField_complex v' z hY b),
    complexBarDirectional_holomorphic _ z _ (differentiableAt_tangentField_complex v z hY b)]
  unfold crossPhase
  ring

/-- The skew part's divergence includes and cancels the differentiated moving
embedding, proving the genuinely off-diagonal Gaussian identity. -/
theorem pairedE_imaginary_divergence {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a, barD (fun w => star (pairedE κ κ' v v' w a b)) z a) =
      (gaussianField κ κ' v v' z : ℂ) *
        (crossPhase κ' v' (tangentField v z) * star (tangentField v' z b) -
          crossPhase κ v (tangentField v' z) * star (tangentField v z b)) := by
  have hg := differentiableAt_gaussianField_complex κ κ' v v' z hY
  have hv := differentiableAt_tangentField v z hY
  have hv' := differentiableAt_tangentField v' z hY
  have he := (differentiableAt_movingUnit z hY).star
  have hform (a : Index d) : (fun w => star (pairedE κ κ' v v' w a b)) =
      (fun w => (star (tangentField v w a) * (gaussianField κ κ' v v' w : ℂ)) *
          (star (tangentField v' w b) * star (movingUnit w)) -
        (star (tangentField v' w a) * (gaussianField κ κ' v v' w : ℂ)) *
          (star (tangentField v w b) * star (movingUnit w))) := by
    funext w
    simp only [pairedE, star_mul, star_sub, Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [hform, barD_sub _ _ z
    (((hv _).star.fun_mul hg).fun_mul ((hv' b).star.fun_mul he))
    (((hv' _).star.fun_mul hg).fun_mul ((hv b).star.fun_mul he))]
  rw [Finset.sum_sub_distrib]
  have h1 := weighted_tangentField_product_divergence κ κ' v v'
    (fun w => star (tangentField v' w b) * star (movingUnit w)) z hY ((hv' b).star.fun_mul he)
  have h2 := weighted_tangentField_product_divergence κ' κ v' v
    (fun w => star (tangentField v w b) * star (movingUnit w)) z hY ((hv b).star.fun_mul he)
  rw [← gaussianField_swap κ κ' v v'] at h2
  rw [h1, h2, moving_antisymmetric_derivative v v' z hY b]
  have hu := movingUnit_mul_star z hY
  unfold crossPhase
  linear_combination (gaussianField κ κ' v v' z : ℂ) *
    ((κ' : ℂ) * (∑ a, phaseRow (fun i => (v' i : ℂ)) a * tangentField v z a) *
      star (tangentField v' z b) - (κ : ℂ) *
        (∑ a, phaseRow (fun i => (v i : ℂ)) a * tangentField v' z a) *
          star (tangentField v z b)) * hu

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Phase
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem realPhaseRow_coe {d : ℕ} (v : Fin d → ℝ) (a : Index d) :
    (realPhaseRow v a : ℂ) = phaseRow (fun i => (v i : ℂ)) a := by
  cases a with
  | none => simp [realPhaseRow, phaseRow]
  | some a => cases a <;> simp [realPhaseRow, phaseRow]

theorem phaseDifference_tangent_left {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) :
    (∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v z a) =
      crossPhase κ' v' (tangentField v z) := by
  simp only [phaseDifference, Complex.ofReal_sub, Complex.ofReal_mul,
    realPhaseRow_coe, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have hv : ∑ a, phaseRow (fun i => (v i : ℂ)) a * tangentField v z a = 0 :=
    phase_tangent _ _
  rw [hv]
  simp [crossPhase]

theorem phaseDifference_tangent_right {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) :
    (∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v' z a) =
      -crossPhase κ v (tangentField v' z) := by
  simp only [phaseDifference, Complex.ofReal_sub, Complex.ofReal_mul,
    realPhaseRow_coe, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have hv : ∑ a, phaseRow (fun i => (v' i : ℂ)) a * tangentField v' z a = 0 :=
    phase_tangent _ _
  rw [hv]
  simp [crossPhase]

theorem hasDerivAt_phaseArgument_line {d : ℕ} (L x : Index d → ℝ) (a : Index d) :
    HasDerivAt (fun t : ℝ => phaseArgument L (realLine x a t)) (L a) 0 := by
  have h (b : Index d) : HasDerivAt (fun t : ℝ => L b * realLine x a t b)
      (L b * (Pi.single a 1 : Index d → ℝ) b) 0 := by
    simpa only [realLine, one_mul, id_eq] using
      ((((hasDerivAt_id (0 : ℝ)).mul_const ((Pi.single a 1 : Index d → ℝ) b)).const_add
        (x b)).const_mul (L b))
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => h b)
  simpa [phaseArgument, Pi.single_apply] using hh

theorem hasDerivAt_phaseF_line {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) (a : Index d) :
    HasDerivAt (fun t : ℝ => phaseF cR cI L (realLine x a t))
      (-(L a) * phaseG cR cI L x) 0 := by
  have h := hasDerivAt_phaseArgument_line L x a
  convert (h.cos.const_mul cR).fun_sub (h.sin.const_mul cI) using 1
  all_goals try with_reducible_and_instances rfl
  all_goals (try simp only [realLine_zero, phaseF, phaseG])
  all_goals ring

theorem hasDerivAt_phaseG_line {d : ℕ} (cR cI : ℝ) (L x : Index d → ℝ) (a : Index d) :
    HasDerivAt (fun t : ℝ => phaseG cR cI L (realLine x a t))
      (L a * phaseF cR cI L x) 0 := by
  have h := hasDerivAt_phaseArgument_line L x a
  convert (h.sin.const_mul cR).fun_add (h.cos.const_mul cI) using 1
  all_goals try with_reducible_and_instances rfl
  all_goals (try simp only [realLine_zero, phaseF, phaseG])
  all_goals ring

theorem phase_contraction_pairedC {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (b : Index d) :
    (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedC κ κ' v v' z a b) =
      (gaussianField κ κ' v v' z : ℂ) *
        (crossPhase κ' v' (tangentField v z) * star (tangentField v' z b) -
          crossPhase κ v (tangentField v' z) * star (tangentField v z b)) := by
  calc
    _ = (gaussianField κ κ' v v' z : ℂ) *
        ((∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v z a) *
          star (tangentField v' z b) +
         (∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v' z a) *
          star (tangentField v z b)) := by
      simp only [pairedC, Finset.mul_sum, Finset.sum_mul, mul_add, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [phaseDifference_tangent_left, phaseDifference_tangent_right]; ring

theorem phase_contraction_pairedE {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) (b : Index d) :
    (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedE κ κ' v v' z a b) =
      (gaussianField κ κ' v v' z : ℂ) * movingUnit z *
        (crossPhase κ' v' (tangentField v z) * tangentField v' z b +
          crossPhase κ v (tangentField v' z) * tangentField v z b) := by
  calc
    _ = (gaussianField κ κ' v v' z : ℂ) * movingUnit z *
        ((∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v z a) *
          tangentField v' z b -
         (∑ a, (phaseDifference κ κ' v v' a : ℂ) * tangentField v' z a) *
          tangentField v z b) := by
      simp only [pairedE, Finset.mul_sum, Finset.sum_mul, mul_sub, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [phaseDifference_tangent_left, phaseDifference_tangent_right]; ring

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_WaveDivergence
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The paired divergence equations for the actual oscillatory current fields. -/

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem realD_wavePairedC {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    realD (fun q => wavePairedC κ κ' cR cI v v' q z a b) x a =
      pairedC κ κ' v v' z a b * (-(phaseDifference κ κ' v v' a : ℂ) *
        (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ)) := by
  have hh := (hasDerivAt_phaseF_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
    (pairedC κ κ' v v' z a b)
  simpa only [realD, wavePairedC, Complex.ofReal_mul, Complex.ofReal_neg] using hh.deriv

theorem realD_wavePairedE {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    realD (fun q => wavePairedE κ κ' cR cI v v' q z a b) x a =
      pairedE κ κ' v v' z a b * ((phaseDifference κ κ' v v' a : ℂ) *
        (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ)) := by
  have hh := (hasDerivAt_phaseG_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
    (pairedE κ κ' v v' z a b)
  simpa only [realD, wavePairedE, Complex.ofReal_mul] using hh.deriv

theorem barD_star_mul_real {d : ℕ} (f : (Index d → ℂ) → ℂ) (c : ℝ)
    (z : Index d → ℂ) (hf : DifferentiableAt ℝ f z) (a : Index d) :
    barD (fun w => star (f w * (c : ℂ))) z a =
      barD (fun w => star (f w)) z a * (c : ℂ) := by
  have heq : (fun w => star (f w * (c : ℂ))) = (fun w => star (f w) * (c : ℂ)) := by
    funext w
    simp [star_mul, mul_comm]
  rw [heq, barD_mul_const _ _ z hf.star]

theorem barD_wavePairedC {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    barD (fun w => star (wavePairedC κ κ' cR cI v v' x w a b)) z a =
      barD (fun w => star (pairedC κ κ' v v' w a b)) z a *
        (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ) :=
  barD_star_mul_real _ _ z (differentiableAt_pairedC κ κ' v v' z hY a b) a

theorem barD_wavePairedE {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    barD (fun w => star (wavePairedE κ κ' cR cI v v' x w a b)) z a =
      barD (fun w => star (pairedE κ κ' v v' w a b)) z a *
        (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ) :=
  barD_star_mul_real _ _ z (differentiableAt_pairedE κ κ' v v' z hY a b) a

/-- First equation in (paired-divergence), with the actual sine/cosine phase
and Gaussian fields and their actual coordinate derivatives. -/
theorem wavePaired_divergence_first {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a : Index d, (realD (fun q => wavePairedC κ κ' cR cI v v' q z a b) x a +
      barD (fun w => star (wavePairedE κ κ' cR cI v v' x w a b)) z a)) = 0 := by
  have hc : (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedC κ κ' v v' z a b) =
      ∑ a, barD (fun w => star (pairedE κ κ' v v' w a b)) z a := by
    rw [phase_contraction_pairedC, pairedE_imaginary_divergence κ κ' v v' z hY]
  simp_rw [realD_wavePairedC, barD_wavePairedE κ κ' cR cI v v' x z hY]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have hs : (∑ a, pairedC κ κ' v v' z a b *
        (-(phaseDifference κ κ' v v' a : ℂ) *
          (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ))) =
      -(∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedC κ κ' v v' z a b) *
        (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ) := by
    calc
      _ = ∑ a, -((phaseDifference κ κ' v v' a : ℂ) * pairedC κ κ' v v' z a b) *
          (phaseG cR cI (phaseDifference κ κ' v v') x : ℂ) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [hs, hc]
  ring

/-- Second equation in (paired-divergence). No differential identity is assumed. -/
theorem wavePaired_divergence_second {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    (∑ a : Index d, (realD (fun q => wavePairedE κ κ' cR cI v v' q z a b) x a -
      barD (fun w => star (wavePairedC κ κ' cR cI v v' x w a b)) z a)) = 0 := by
  have hc : (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedE κ κ' v v' z a b) =
      ∑ a, barD (fun w => star (pairedC κ κ' v v' w a b)) z a := by
    rw [phase_contraction_pairedE, pairedC_imaginary_divergence κ κ' v v' z hY]
  simp_rw [realD_wavePairedE, barD_wavePairedC κ κ' cR cI v v' x z hY]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hs : (∑ a, pairedE κ κ' v v' z a b *
        ((phaseDifference κ κ' v v' a : ℂ) *
          (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ))) =
      (∑ a, (phaseDifference κ κ' v v' a : ℂ) * pairedE κ κ' v v' z a b) *
        (phaseF cR cI (phaseDifference κ κ' v v') x : ℂ) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hs, hc]
  ring

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Quaternion
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem hasDerivAt_complexK {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (h : HasDerivAt f f' t) :
    HasDerivAt (fun s => complexK (f s)) (complexK f') t := by
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h
  have hh := (hr.smul_const (1 : Quaternion ℝ)).fun_add
    (hi.smul_const (complexK Complex.I))
  refine (hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv (Eq.symm ?_)
  · beta_reduce
    ext <;> simp [complexK]
  · ext <;> simp [complexK]

theorem hasDerivAt_quaternionPair {C E : ℝ → ℂ} {C' E' : ℂ} {t : ℝ}
    (hC : HasDerivAt C C' t) (hE : HasDerivAt E E' t) :
    HasDerivAt (fun s => quaternionPair (C s) (E s)) (quaternionPair C' E') t :=
  (hasDerivAt_complexK hC).fun_add ((hasDerivAt_complexK hE).mul_const qi)

theorem deriv_quaternionPair {C E : ℝ → ℂ} {t : ℝ}
    (hC : DifferentiableAt ℝ C t) (hE : DifferentiableAt ℝ E t) :
    deriv (fun s => quaternionPair (C s) (E s)) t =
      quaternionPair (deriv C t) (deriv E t) :=
  (hasDerivAt_quaternionPair hC.hasDerivAt hE.hasDerivAt).deriv

theorem quaternionPair_divergence_algebra (C0 E0 Cr Er Ci Ei : ℂ) :
    quaternionPair C0 E0 - qi * quaternionPair Cr Er - qj * quaternionPair Ci Ei =
      quaternionPair (C0 + (star Er + Complex.I * star Ei))
        (E0 - (star Cr + Complex.I * star Ci)) := by
  ext <;> simp [quaternionPair, complexK, qi, qj] <;> ring

theorem barD_star {d : ℕ} (f : (Index d → ℂ) → ℂ) (z : Index d → ℂ)
    (hf : DifferentiableAt ℝ f z) (a : Index d) :
    barD (fun w => star (f w)) z a =
      star (deriv (fun t : ℝ => f (imaginaryLine z (Pi.single a 1) t)) 0) +
        Complex.I * star (deriv (fun t : ℝ => f (imaginaryLine z (Pi.single a Complex.I) t)) 0) := by
  have h1 := hasDerivAt_function_line f z (Pi.single a 1) hf
  have hi := hasDerivAt_function_line f z (Pi.single a Complex.I) hf
  simp only [barD, h1.star.deriv, hi.star.deriv, h1.deriv, hi.deriv]

theorem quaternionDivergence_split {d : ℕ}
    (C E : Index d → (Index d → ℝ) → (Index d → ℂ) → ℂ)
    (x : Index d → ℝ) (z : Index d → ℂ)
    (hCr : ∀ a, DifferentiableAt ℝ (fun t : ℝ => C a (realLine x a t) z) 0)
    (hEr : ∀ a, DifferentiableAt ℝ (fun t : ℝ => E a (realLine x a t) z) 0)
    (hCi : ∀ a, DifferentiableAt ℝ (C a x) z)
    (hEi : ∀ a, DifferentiableAt ℝ (E a x) z) :
    quaternionDivergence (fun a x z => quaternionPair (C a x z) (E a x z)) x z =
      quaternionPair
        (∑ a, (realD (fun q => C a q z) x a + barD (fun w => star (E a x w)) z a))
        (∑ a, (realD (fun q => E a q z) x a - barD (fun w => star (C a x w)) z a)) := by
  have ha (a : Index d) :
      quaternionRealD (fun x z => quaternionPair (C a x z) (E a x z)) x z a -
        qi * quaternionImagD (fun x z => quaternionPair (C a x z) (E a x z)) x z a 1 -
        qj * quaternionImagD (fun x z => quaternionPair (C a x z) (E a x z)) x z a Complex.I =
      quaternionPair (realD (fun q => C a q z) x a + barD (fun w => star (E a x w)) z a)
        (realD (fun q => E a q z) x a - barD (fun w => star (C a x w)) z a) := by
    unfold quaternionRealD quaternionImagD realD
    rw [deriv_quaternionPair (hCr a) (hEr a),
      deriv_quaternionPair (hasDerivAt_function_line _ z _ (hCi a)).differentiableAt
        (hasDerivAt_function_line _ z _ (hEi a)).differentiableAt,
      deriv_quaternionPair (hasDerivAt_function_line _ z _ (hCi a)).differentiableAt
        (hasDerivAt_function_line _ z _ (hEi a)).differentiableAt,
      quaternionPair_divergence_algebra, barD_star _ z (hEi a), barD_star _ z (hCi a)]
  unfold quaternionDivergence
  simp_rw [ha]
  simp only [quaternionPair, map_sum, map_add, map_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sub_mul, Finset.sum_mul]

/-- The actual quaternionic divergence of each oscillatory Hermitian pair is zero. -/
theorem wavePairedQuaternion_divergence {d : ℕ} (κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    quaternionDivergence (fun a => fun q w => wavePairedQuaternion κ κ' cR cI v v' q w a b)
      x z = 0 := by
  have hCr (a : Index d) : DifferentiableAt ℝ
      (fun t : ℝ => wavePairedC κ κ' cR cI v v' (realLine x a t) z a b) 0 :=
    ((hasDerivAt_phaseF_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
      (pairedC κ κ' v v' z a b)).differentiableAt
  have hEr (a : Index d) : DifferentiableAt ℝ
      (fun t : ℝ => wavePairedE κ κ' cR cI v v' (realLine x a t) z a b) 0 :=
    ((hasDerivAt_phaseG_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
      (pairedE κ κ' v v' z a b)).differentiableAt
  have hCi (a : Index d) : DifferentiableAt ℝ
      (fun w => wavePairedC κ κ' cR cI v v' x w a b) z :=
    (differentiableAt_pairedC κ κ' v v' z hY a b).mul_const _
  have hEi (a : Index d) : DifferentiableAt ℝ
      (fun w => wavePairedE κ κ' cR cI v v' x w a b) z :=
    (differentiableAt_pairedE κ κ' v v' z hY a b).mul_const _
  rw [show (fun a q w => wavePairedQuaternion κ κ' cR cI v v' q w a b) =
      (fun a q w => quaternionPair (wavePairedC κ κ' cR cI v v' q w a b)
        (wavePairedE κ κ' cR cI v v' q w a b)) from rfl,
    quaternionDivergence_split _ _ x z hCr hEr hCi hEi,
    wavePaired_divergence_first κ κ' cR cI v v' x z hY,
    wavePaired_divergence_second κ κ' cR cI v v' x z hY]
  simp [quaternionPair]

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Superposition
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem quaternionDivergence_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Index d → (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ)
    (hR : ∀ j ∈ s, ∀ a, DifferentiableAt ℝ (fun t : ℝ => F j a (realLine x a t) z) 0)
    (hI : ∀ j ∈ s, ∀ a c, DifferentiableAt ℝ
      (fun t : ℝ => F j a x (imaginaryLine z (Pi.single a c) t)) 0) :
    quaternionDivergence (fun a x z => ∑ j ∈ s, F j a x z) x z =
      ∑ j ∈ s, quaternionDivergence (F j) x z := by
  have hr (a : Index d) :
      deriv (fun t : ℝ => ∑ j ∈ s, F j a (realLine x a t) z) 0 =
        ∑ j ∈ s, deriv (fun t : ℝ => F j a (realLine x a t) z) 0 :=
    (HasDerivAt.fun_sum (fun j hj => (hR j hj a).hasDerivAt)).deriv
  have hi (a : Index d) (c : ℂ) :
      deriv (fun t : ℝ => ∑ j ∈ s, F j a x (imaginaryLine z (Pi.single a c) t)) 0 =
        ∑ j ∈ s, deriv (fun t : ℝ => F j a x (imaginaryLine z (Pi.single a c) t)) 0 :=
    (HasDerivAt.fun_sum (fun j hj => (hI j hj a c).hasDerivAt)).deriv
  unfold quaternionDivergence quaternionRealD quaternionImagD
  simp_rw [hr, hi]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

theorem differentiableAt_wavePairedQuaternion_real {d : ℕ} (κ κ' cR cI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    DifferentiableAt ℝ
      (fun t : ℝ => wavePairedQuaternion κ κ' cR cI v v' (realLine x a t) z a b) 0 := by
  apply (hasDerivAt_quaternionPair
    ((hasDerivAt_phaseF_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
      (pairedC κ κ' v v' z a b))
    ((hasDerivAt_phaseG_line cR cI (phaseDifference κ κ' v v') x a).ofReal_comp.const_mul
      (pairedE κ κ' v v' z a b))).differentiableAt

theorem differentiableAt_wavePairedQuaternion_imag {d : ℕ} (κ κ' cR cI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (a b : Index d) (c : ℂ) :
    DifferentiableAt ℝ
      (fun t : ℝ => wavePairedQuaternion κ κ' cR cI v v' x
        (imaginaryLine z (Pi.single a c) t) a b) 0 := by
  have hc : DifferentiableAt ℝ (fun w => wavePairedC κ κ' cR cI v v' x w a b) z :=
    (differentiableAt_pairedC κ κ' v v' z hY a b).mul_const _
  have he : DifferentiableAt ℝ (fun w => wavePairedE κ κ' cR cI v v' x w a b) z :=
    (differentiableAt_pairedE κ κ' v v' z hY a b).mul_const _
  exact (hasDerivAt_quaternionPair
    (hasDerivAt_function_line _ z _ hc) (hasDerivAt_function_line _ z _ he)).differentiableAt

/-- Finite superpositions retain every mixed-frequency term and remain
divergence free. The summands are the full Hermitian paired currents. -/
theorem wavePairedQuaternion_finset_divergence {d : ℕ} {ι : Type*} (s : Finset ι)
    (κ κ' cR cI : ι → ℝ) (v v' : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    quaternionDivergence (fun a q w => ∑ j ∈ s,
      wavePairedQuaternion (κ j) (κ' j) (cR j) (cI j) (v j) (v' j) q w a b) x z = 0 := by
  rw [quaternionDivergence_finset_sum s _ x z
    (fun j _ a => differentiableAt_wavePairedQuaternion_real _ _ _ _ _ _ x z a b)
    (fun j _ a c => differentiableAt_wavePairedQuaternion_imag _ _ _ _ _ _ x z hY a b c)]
  apply Finset.sum_eq_zero
  intro j _
  exact wavePairedQuaternion_divergence _ _ _ _ _ _ x z hY b

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Amplitudes
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem movingEmbed_star (e c : ℂ) : star (movingEmbed e c) = movingEmbed e (star c) := by
  ext <;> simp [movingEmbed, complexK, qi] <;> ring

theorem movingEmbed_multiply (e : ℂ) (he : Complex.normSq e = 1) (c d : ℂ) :
    movingEmbed e c * movingEmbed e d = movingEmbed e (c * d) :=
  movingEmbedding_mul e he c d

theorem movingUnit_normSq {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    Complex.normSq (movingUnit z) = 1 := by
  have hh := congrArg Complex.re (movingUnit_mul_star z hY)
  simpa [Complex.normSq_apply, Complex.mul_re, Complex.star_def] using hh

theorem phaseArgument_difference {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) :
    phaseArgument (phaseDifference κ κ' v v') x =
      phaseArgument (modeCovector κ' v') x - phaseArgument (modeCovector κ v) x := by
  simp [phaseArgument, phaseDifference, modeCovector, sub_mul, Finset.sum_sub_distrib]

theorem phaseComplex_cross {d : ℕ} (κ κ' cR cI dR dI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) :
    star (phaseComplex cR cI (modeCovector κ v) x) *
        phaseComplex dR dI (modeCovector κ' v') x =
      phaseComplex (crossReal cR cI dR dI) (crossImag cR cI dR dI)
        (phaseDifference κ κ' v v') x := by
  apply Complex.ext <;> simp only [phaseComplex, phaseF, phaseG, crossReal, crossImag,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, phaseArgument_difference, Real.cos_sub, Real.sin_sub] <;> ring

theorem modeEnvelope_product {d : ℕ} (κ κ' : ℝ) (v v' : Fin d → ℝ)
    (z : Index d → ℂ) :
    modeEnvelope κ v z * modeEnvelope κ' v' z = gaussianField κ κ' v v' z := by
  unfold modeEnvelope gaussianField gaussianPair gaussianLog
  rw [← Real.exp_add]
  congr 1
  ring

theorem complex_amplitude_cross {d : ℕ} (κ κ' cR cI dR dI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
    star ((modeEnvelope κ v z : ℂ) * phaseComplex cR cI (modeCovector κ v) x) *
        ((modeEnvelope κ' v' z : ℂ) * phaseComplex dR dI (modeCovector κ' v') x) =
      (gaussianField κ κ' v v' z : ℂ) *
        phaseComplex (crossReal cR cI dR dI) (crossImag cR cI dR dI)
          (phaseDifference κ κ' v v') x := by
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [← modeEnvelope_product κ κ' v v' z, Complex.ofReal_mul,
    ← phaseComplex_cross κ κ' cR cI dR dI v v' x]
  simp only [Complex.star_def]
  ring

theorem modeAmplitude_cross {d : ℕ} (κ κ' cR cI dR dI : ℝ)
    (v v' : Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    star (modeAmplitude κ cR cI v x z) * modeAmplitude κ' dR dI v' x z =
      ((gaussianField κ κ' v v' z *
        phaseF (crossReal cR cI dR dI) (crossImag cR cI dR dI)
          (phaseDifference κ κ' v v') x : ℝ) : Quaternion ℝ) +
      ((gaussianField κ κ' v v' z *
        phaseG (crossReal cR cI dR dI) (crossImag cR cI dR dI)
          (phaseDifference κ κ' v v') x : ℝ) : Quaternion ℝ) * complexK (movingUnit z) * qi := by
  unfold modeAmplitude
  rw [movingEmbed_star, movingEmbed_multiply _ (movingUnit_normSq z hY),
    complex_amplitude_cross]
  ext <;> simp [movingEmbed, phaseComplex, complexK, qi] <;> ring

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Expansion
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem modeCurrentTerm_pair {d : ℕ} (κ κ' cR cI dR dI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) (a b : Index d) :
    modeCurrentTerm κ κ' cR cI dR dI v v' x z a b +
        modeCurrentTerm κ' κ dR dI cR cI v' v x z a b =
      wavePairedQuaternion κ κ' (crossReal cR cI dR dI) (crossImag cR cI dR dI)
        v v' x z a b := by
  let f : ℝ := gaussianField κ κ' v v' z *
    phaseF (crossReal cR cI dR dI) (crossImag cR cI dR dI) (phaseDifference κ κ' v v') x
  let g : ℝ := gaussianField κ κ' v v' z *
    phaseG (crossReal cR cI dR dI) (crossImag cR cI dR dI) (phaseDifference κ κ' v v') x
  have hp : star (modeAmplitude κ cR cI v x z) * modeAmplitude κ' dR dI v' x z =
      (f : Quaternion ℝ) + (g : Quaternion ℝ) * complexK (movingUnit z) * qi :=
    modeAmplitude_cross κ κ' cR cI dR dI v v' x z hY
  have hp' : star (modeAmplitude κ' dR dI v' x z) * modeAmplitude κ cR cI v x z =
      (f : Quaternion ℝ) - (g : Quaternion ℝ) * complexK (movingUnit z) * qi := by
    have hh := congrArg star hp
    simp only [star_mul, star_star] at hh
    rw [hh]
    ext <;> simp [complexK, qi] <;> ring
  unfold modeCurrentTerm
  rw [hp, hp', paired_current_expansion]
  simp only [wavePairedQuaternion, quaternionPair, wavePairedC, wavePairedE, pairedC, pairedE,
    f, g, Complex.ofReal_mul, mul_assoc, mul_left_comm, mul_comm]

theorem phaseF_scale {d : ℕ} (r cR cI : ℝ) (L x : Index d → ℝ) :
    phaseF (r * cR) (r * cI) L x = r * phaseF cR cI L x := by unfold phaseF; ring

theorem phaseG_scale {d : ℕ} (r cR cI : ℝ) (L x : Index d → ℝ) :
    phaseG (r * cR) (r * cI) L x = r * phaseG cR cI L x := by unfold phaseG; ring

theorem wavePairedQuaternion_scale {d : ℕ} (r κ κ' cR cI : ℝ) (v v' : Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    wavePairedQuaternion κ κ' (r * cR) (r * cI) v v' x z a b =
      (r : Quaternion ℝ) * wavePairedQuaternion κ κ' cR cI v v' x z a b := by
  simp only [wavePairedQuaternion, quaternionPair, wavePairedC, wavePairedE,
    phaseF_scale, phaseG_scale, Complex.ofReal_mul]
  ext <;> simp [complexK, qi] <;> ring

theorem modeCurrent_expand {d : ℕ} {ι : Type*} [Fintype ι] (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) (a b : Index d) :
    modeCurrent κ cR cI v x z a b =
      ∑ j, ∑ k, modeCurrentTerm (κ j) (κ k) (cR j) (cI j) (cR k) (cI k)
        (v j) (v k) x z a b := by
  simp only [modeCurrent, currentMatrix, OAI.Analysis.Calculus.Quaternion.outer, currentColumn,
    star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum, modeCurrentTerm, tangentField]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [mul_assoc]

theorem modeCurrent_paired_expansion {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (a b : Index d) :
    modeCurrent κ cR cI v x z a b =
      ∑ p : ι × ι, wavePairedQuaternion (κ p.1) (κ p.2)
        ((1 / 2 : ℝ) * crossReal (cR p.1) (cI p.1) (cR p.2) (cI p.2))
        ((1 / 2 : ℝ) * crossImag (cR p.1) (cI p.1) (cR p.2) (cI p.2))
        (v p.1) (v p.2) x z a b := by
  simp_rw [wavePairedQuaternion_scale, ← modeCurrentTerm_pair _ _ _ _ _ _ _ _ x z hY]
  rw [Fintype.sum_prod_type]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j k => modeCurrentTerm (κ k) (κ j) (cR k) (cI k) (cR j) (cI j)
    (v k) (v j) x z a b)]
  rw [← modeCurrent_expand]
  rw [← add_mul]
  have hh : ((1 / 2 : ℝ) : Quaternion ℝ) + ((1 / 2 : ℝ) : Quaternion ℝ) = 1 := by
    rw [← Quaternion.coe_add, show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num,
      Quaternion.coe_one]
  rw [hh, one_mul]

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Wave
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Topology Matrix

theorem quaternionDivergence_congr_on_nonzero {d : ℕ}
    (F G : Index d → (Index d → ℝ) → (Index d → ℂ) → Quaternion ℝ)
    (heq : ∀ a q w, w none ≠ 0 → F a q w = G a q w)
    (x : Index d → ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    quaternionDivergence F x z = quaternionDivergence G x z := by
  have hr (a : Index d) : quaternionRealD (F a) x z a = quaternionRealD (G a) x z a := by
    unfold quaternionRealD
    congr 1
    funext t
    exact heq a _ z hY
  have hi (a : Index d) (c : ℂ) :
      quaternionImagD (F a) x z a c = quaternionImagD (G a) x z a c := by
    unfold quaternionImagD
    apply Filter.EventuallyEq.deriv_eq
    have hn : ∀ᶠ t : ℝ in 𝓝 0, imaginaryLine z (Pi.single a c) t none ≠ 0 :=
      (hasDerivAt_imaginaryLine z (Pi.single a c) none).continuousAt.eventually_ne
        (by simpa only [imaginaryLine_zero] using hY)
    filter_upwards [hn] with t ht
    exact heq a x _ ht
  unfold quaternionDivergence
  apply Finset.sum_congr rfl
  intro a _
  rw [hr, hi, hi]

/-- The outer-product current itself, not just separately supplied pairs, has
zero three-real-slot quaternionic divergence. -/
theorem modeCurrent_divergence {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    quaternionDivergence (fun a q w => modeCurrent κ cR cI v q w a b) x z = 0 := by
  rw [quaternionDivergence_congr_on_nonzero _ _
    (fun a q w hw => modeCurrent_paired_expansion κ cR cI v q w hw a b) x z hY]
  exact wavePairedQuaternion_finset_divergence Finset.univ
    (fun p : ι × ι => κ p.1) (fun p : ι × ι => κ p.2)
    (fun p : ι × ι => (1 / 2 : ℝ) * crossReal (cR p.1) (cI p.1) (cR p.2) (cI p.2))
    (fun p : ι × ι => (1 / 2 : ℝ) * crossImag (cR p.1) (cI p.1) (cR p.2) (cI p.2))
    (fun p : ι × ι => v p.1) (fun p : ι × ι => v p.2) x z hY b

theorem waveCurrent_divergence {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    quaternionDivergence (fun a q w => waveCurrent κ cR cI v q w a b) x z = 0 :=
  modeCurrent_divergence κ
    (fun j => frequencyNormalization d (κ j) * cR j)
    (fun j => frequencyNormalization d (κ j) * cI j) v x z hY b

theorem waveCurrent_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ) :
    (waveCurrent κ cR cI v x z).IsHermitian :=
  currentMatrix_isHermitian _ _ _

theorem waveCurrent_quadratic_nonneg {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (ξ : Index d → Quaternion ℝ) :
    0 ≤ (∑ a, star (ξ a) * (waveCurrent κ cR cI v x z *ᵥ ξ) a).re :=
  currentMatrix_quadratic_nonneg _ _ _ _

theorem waveCurrent_image_tangent {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (ξ : Index d → Quaternion ℝ) :
    ∑ a, complexK (phaseRow (ratio z) a) * (waveCurrent κ cR cI v x z *ᵥ ξ) a = 0 :=
  currentMatrix_image_tangent _ _ _ _

end
end OAI.Analysis.Calculus.Current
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
-- module Solutions.OAIQ538LS.Calculus_Current_Strong
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section

theorem strongDivergence_eq_quaternionDivergence {d : ℕ}
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) (Quaternion ℝ))
    (x : Index d → ℝ) (z : Index d → ℂ) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (threeSlotMatrixDerivative A x z) b =
      quaternionDivergence (fun a q w => A q w a b) x z := by
  unfold OAI.Analysis.Calculus.Quaternion.strongDivergence quaternionDivergence
  apply Finset.sum_congr rfl
  intro a _
  simp [threeSlotMatrixDerivative, OAI.Analysis.Calculus.Quaternion.threeSlots, Fin.sum_univ_succ, qi, qj]
  ext <;> simp <;> ring

/-- The manuscript's strong-divergence identity for the exact normalized
outer-product wave current, using the actual coordinate derivatives. -/
theorem waveCurrent_strongDivergence {d : ℕ} {ι : Type*} [Fintype ι]
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (threeSlotMatrixDerivative (waveCurrent κ cR cI v) x z) b = 0 := by
  rw [strongDivergence_eq_quaternionDivergence]
  exact waveCurrent_divergence κ cR cI v x z hY b

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CurrentOperations
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual differential product rules for quaternionic currents. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix Matrix.Norms.Elementwise

section Algebra
variable {m s : Type*} [Fintype m] [Fintype s]

theorem strongDivergence_add (e : s → Q) (dA dB : m × s → Matrix m m Q) (b : m) :
    strongDivergence e (fun p => dA p + dB p) b =
      strongDivergence e dA b + strongDivergence e dB b := by
  simp [strongDivergence, mul_add, Finset.sum_add_distrib]

theorem strongDivergence_smul (e : s → Q) (dA : m × s → Matrix m m Q)
    (c : ℝ) (b : m) :
    strongDivergence e (fun p => c • dA p) b = c • strongDivergence e dA b := by
  simp [strongDivergence, Finset.smul_sum]

theorem strongDivergence_weighted (e : s → Q) (A : Matrix m m Q)
    (dA : m × s → Matrix m m Q) (g : ℝ) (dg : m × s → ℝ) (b : m) :
    strongDivergence e (fun p => dg p • A + g • dA p) b =
      (star (gradientMap e dg) ᵥ* A) b + g • strongDivergence e dA b := by
  rw [strongDivergence_add, strongDivergence_smul]
  congr 1
  simp [strongDivergence, Matrix.vecMul, dotProduct, gradientMap, Finset.sum_mul]

end Algebra

section Differential
variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s]

private theorem fderiv_real_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → ℝ} {A : E → F} {x : E}
    (hg : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y => g y • A y) x v =
      fderiv ℝ g x v • A x + g x • fderiv ℝ A x v := by
  have hF := (hg.hasFDerivAt.smul hA.hasFDerivAt).fderiv
  simpa only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, add_comm] using! congrArg (fun L => L v) hF

theorem fderiv_current_smul {g : E → ℝ} {A : E → Matrix m m Q} {x : E}
    (hg : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y => g y • A y) x v =
      fderiv ℝ g x v • A x + g x • fderiv ℝ A x v := by
  exact fderiv_real_smul hg hA v

theorem strongDivergence_current_smul (e : s → Q) (d : m × s → E)
    {g : E → ℝ} {A : E → Matrix m m Q} {x : E}
    (hg : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ A x) (b : m) :
    strongDivergence e (fun p => fderiv ℝ (fun y => g y • A y) x (d p)) b =
      (star (gradientMap e (fun p => fderiv ℝ g x (d p))) ᵥ* A x) b +
        g x • strongDivergence e (fun p => fderiv ℝ A x (d p)) b := by
  simp only [fderiv_current_smul hg hA]
  exact strongDivergence_weighted e (A x) _ (g x) _ b

/-- Multiplication by a real function preserves current conservation whenever
the current annihilates its quaternionic gradient. -/
theorem strongDivergence_current_smul_zero (e : s → Q) (d : m × s → E)
    {g : E → ℝ} {A : E → Matrix m m Q} {x : E}
    (hg : DifferentiableAt ℝ g x) (hA : DifferentiableAt ℝ A x)
    (hG : star (gradientMap e (fun p => fderiv ℝ g x (d p))) ᵥ* A x = 0)
    (hdiv : ∀ b, strongDivergence e (fun p => fderiv ℝ A x (d p)) b = 0) (b : m) :
    strongDivergence e (fun p => fderiv ℝ (fun y => g y • A y) x (d p)) b = 0 := by
  rw [strongDivergence_current_smul e d hg hA, hG, hdiv]
  simp

end Differential
end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Coordinates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The current's separate real/imaginary derivatives as genuine joint derivatives. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

open scoped Matrix Matrix.Norms.Elementwise

theorem deriv_affineLine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    (hf : DifferentiableAt ℝ f x) (v : E) :
    deriv (fun t : ℝ => f (x + t • v)) 0 = fderiv ℝ f x v := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hF : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact (hF.comp_hasDerivAt 0 hline).deriv

theorem fderiv_matrix_entry {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] {A : E → Matrix m m (Quaternion ℝ)} {x : E}
    (hA : DifferentiableAt ℝ A x) (v : E) (a b : m) :
    fderiv ℝ (fun y => A y a b) x v = (fderiv ℝ A x v) a b := by
  have h₁ := (hasFDerivAt_pi'.mp hA.hasFDerivAt) a
  have h₂ := (hasFDerivAt_pi'.mp h₁) b
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] using!
    congrArg (fun L => L v) h₂.fderiv

theorem differentiableAt_matrix_entry {E m : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype m] {A : E → Matrix m m (Quaternion ℝ)} {x : E}
    (hA : DifferentiableAt ℝ A x) (a b : m) :
    DifferentiableAt ℝ (fun y => A y a b) x :=
  ((hasFDerivAt_pi'.mp ((hasFDerivAt_pi'.mp hA.hasFDerivAt) a)) b).differentiableAt

theorem fderiv_currentDirection {d : ℕ}
    {A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) (Quaternion ℝ)}
    {x : Index d → ℝ} {z : Index d → ℂ}
    (hA : DifferentiableAt ℝ (fun p : CurrentSpace d => A p.1 p.2) (x, z))
    (p : Index d × Fin 3) :
    fderiv ℝ (fun q : CurrentSpace d => A q.1 q.2) (x, z) (currentDirection p) =
      threeSlotMatrixDerivative A x z p := by
  apply Matrix.ext
  intro a b
  rw [← fderiv_matrix_entry hA]
  have he := differentiableAt_matrix_entry hA a b
  have hd := (deriv_affineLine he (currentDirection p)).symm
  obtain ⟨c, α⟩ := p
  fin_cases α
  all_goals
    convert hd using 1
    all_goals try with_reducible_and_instances rfl
    apply congrArg (fun f : ℝ → Quaternion ℝ => deriv f 0)
    funext t
    congr 1 ; ext i ;
      simp [currentDirection]

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Kernel
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

theorem fiberKernelVector_eq_tangent {d : ℕ} (z : Index d → ℂ) :
    fiberKernelVector z = tangentVector (ratio z) (ratio z) := by
  funext b
  cases b with
  | none => rfl
  | some b =>
    cases b with
    | none => rfl
    | some i => simp [fiberKernelVector, tangentVector]

theorem fiberJacobian_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    fiberJacobian w a z *ᵥ fiberKernelVector z = 0 := by
  funext i
  cases i with
  | none =>
    simp only [Matrix.mulVec, dotProduct, fiberJacobian, mul_assoc, ← Finset.mul_sum,
      fiberKernelVector_eq_tangent, background_tangent, mul_zero, Pi.zero_apply]
  | some i =>
    simp [Matrix.mulVec, dotProduct, fiberJacobian, Fintype.sum_option, ratioRow,
      fiberKernelVector]
    ring

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Holomorphic
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Quaternion

noncomputable section
open scoped Topology

/-- The genuine second derivative of a squared norm after composition. -/
theorem hessian_norm_sq_comp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => ‖f y‖ ^ 2)) x v) w =
      2 * (inner ℝ (f x) ((fderiv ℝ (fderiv ℝ f) x v) w) +
        inner ℝ (fderiv ℝ f x v) (fderiv ℝ f x w)) := by
  have hf₁ := hf.differentiableAt (by norm_num)
  have hf₂ := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hu := hf.norm_sq ℝ
  have hu₂ := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : (fun y => fderiv ℝ (fun q => ‖f q‖ ^ 2) y w) =ᶠ[𝓝 x]
      (fun y => 2 * inner ℝ (f y) (fderiv ℝ f y w)) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    rw [(hy.differentiableAt (by norm_num)).hasFDerivAt.norm_sq.fderiv]
    simp
  have hleft := congrArg (fun L : E →L[ℝ] ℝ => L v) heq.fderiv_eq
  rw [fderiv_clm_apply hu₂ (differentiableAt_const w)] at hleft
  have hfw := hf₂.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have hr := (hf₁.hasFDerivAt.inner ℝ hfw).const_mul (2 : ℝ)
  rw [hr.fderiv] at hleft
  simpa [fderivInnerCLM] using hleft

/-- Scalar restriction preserves both actual derivatives of a holomorphic map. -/
theorem hessian_norm_sq_holomorphic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {x : E} (hf : ContDiffAt ℂ 2 f x) (v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => ‖f y‖ ^ 2)) x v) w =
      2 * (inner ℝ (f x) ((fderiv ℂ (fderiv ℂ f) x v) w) +
        inner ℝ (fderiv ℂ f x v) (fderiv ℂ f x w)) := by
  rw [hessian_norm_sq_comp (hf.restrict_scalars ℝ)]
  have hD := ((hf.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ).fderiv
  have hH := congrArg (fun L => L ![v, w])
    (hf.restrictScalars_iteratedFDeriv (𝕜 := ℝ))
  simp only [Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars,
    iteratedFDeriv_two_apply] at hH
  change (fderiv ℂ (fderiv ℂ f) x v) w = (fderiv ℝ (fderiv ℝ f) x v) w at hH
  rw [← hH, hD]
  rfl

theorem imaginaryGradient_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : DifferentiableAt ℂ f z) (a : ι) :
    imaginaryGradient (fun y => ‖f y‖ ^ 2) z a =
      (2 : ℝ) • (OAI.Analysis.Calculus.Current.complexK
        (star (fderiv ℂ f z (Pi.single a 1)) * f z) * OAI.Analysis.Calculus.Current.qi) := by
  have hd := (hf.hasFDerivAt.restrictScalars ℝ).norm_sq.fderiv
  simp only [imaginaryGradient, hd]
  simp only [two_smul,
    imaginaryDirection]
  ext <;> simp [imaginarySlot, threeSlots, OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi,
    Fin.sum_univ_succ] <;> ring

private theorem holomorphic_hessian_algebra (u ja jb h : ℂ) :
    (∑ α : Fin 3, ∑ β : Fin 3,
      (2 * (inner ℝ u (imaginarySlot α * imaginarySlot β * h) +
        inner ℝ (imaginarySlot α * ja) (imaginarySlot β * jb))) •
          (threeSlots α * star (threeSlots β))) =
      (4 : ℝ) • OAI.Analysis.Calculus.Current.complexK (star ja * jb) := by
  ext <;> simp [imaginarySlot, threeSlots, OAI.Analysis.Calculus.Current.complexK, Fin.sum_univ_succ] <;> ring

/-- The holomorphic-square Hessian identity from the manuscript, with actual
Fréchet derivatives rather than a prescribed Hessian array. -/
theorem imaginaryHessian_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {z : ι → ℂ} (hf : ContDiffAt ℂ 2 f z) (a b : ι) :
    imaginaryHessian (fun y => ‖f y‖ ^ 2) z a b =
      (4 : ℝ) • OAI.Analysis.Calculus.Current.complexK
        (star (fderiv ℂ f z (Pi.single a 1)) * fderiv ℂ f z (Pi.single b 1)) := by
  have hD (c : ι) (α : Fin 3) :
      fderiv ℂ f z (imaginaryDirection c α) =
        imaginarySlot α * fderiv ℂ f z (Pi.single c 1) := by
    simp only [imaginaryDirection, map_smul, smul_eq_mul]
  have hH (α β : Fin 3) :
      (fderiv ℂ (fderiv ℂ f) z (imaginaryDirection a α)) (imaginaryDirection b β) =
        imaginarySlot α * imaginarySlot β *
          ((fderiv ℂ (fderiv ℂ f) z (Pi.single a 1)) (Pi.single b 1)) := by
    simp only [imaginaryDirection, map_smul, smul_apply, smul_eq_mul]
    ring
  simp only [imaginaryHessian, hessianMap, hessian_norm_sq_holomorphic hf, hD, hH]
  exact holomorphic_hessian_algebra _ _ _ _

theorem hessian_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ : Type*} (s : Finset κ) (f : κ → E → ℝ) {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) (v w : E) :
    (fderiv ℝ (fderiv ℝ (fun y => ∑ i ∈ s, f i y)) x v) w =
      ∑ i ∈ s, (fderiv ℝ (fderiv ℝ (f i)) x v) w := by
  have heq : fderiv ℝ (fun y => ∑ i ∈ s, f i y) =ᶠ[𝓝 x]
      (fun y => ∑ i ∈ s, fderiv ℝ (f i) y) := by
    have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, ContDiffAt ℝ 2 (f i) y := by
      apply (Filter.eventually_all_finset s).mpr
      intro i hi
      exact (hf i hi).eventually (by norm_num)
    filter_upwards [he] with y hy
    exact fderiv_fun_sum (fun i hi => (hy i hi).differentiableAt (by norm_num))
  rw [heq.fderiv_eq, fderiv_fun_sum (fun i hi =>
    ((hf i hi).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  simp only [sum_apply]

theorem imaginaryHessian_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : κ → (ι → ℂ) → ℝ) {z : ι → ℂ} (hf : ∀ i, ContDiffAt ℝ 2 (f i) z) :
    imaginaryHessian (fun y => ∑ i, f i y) z = ∑ i, imaginaryHessian (f i) z := by
  apply Matrix.ext
  intro a b
  simp only [imaginaryHessian, hessianMap, hessian_finset_sum _ _ (fun i _ => hf i),
    Finset.sum_smul, Matrix.sum_apply]
  conv_lhs =>
    arg 2
    ext α
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem imaginaryHessian_sub_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℝ) (c : ℝ) (z : ι → ℂ) :
    imaginaryHessian (fun y => f y - c) z = imaginaryHessian f z := by
  have he : fderiv ℝ (fun y => f y - c) = fderiv ℝ f := by
    funext y
    exact fderiv_sub_const c
  simp only [imaginaryHessian, he]

theorem imaginaryGradient_sub_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℂ) → ℝ) (c : ℝ) (z : ι → ℂ) :
    imaginaryGradient (fun y => f y - c) z = imaginaryGradient f z := by
  funext a
  simp only [imaginaryGradient, fderiv_sub_const]

theorem imaginaryGradient_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : κ → (ι → ℂ) → ℝ) {z : ι → ℂ} (hf : ∀ i, DifferentiableAt ℝ (f i) z) (a : ι) :
    imaginaryGradient (fun y => ∑ i, f i y) z a = ∑ i, imaginaryGradient (f i) z a := by
  simp only [imaginaryGradient, fderiv_fun_sum (fun i _ => hf i), sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

open scoped Matrix in
theorem imaginaryHessian_holomorphic_squares {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    (f : κ → (ι → ℂ) → ℂ) {z : ι → ℂ} (hf : ∀ i, ContDiffAt ℂ 2 (f i) z) :
    imaginaryHessian (fun y => ∑ i, ‖f i y‖ ^ 2) z =
      (4 : ℝ) • ((Matrix.of (fun i a => OAI.Analysis.Calculus.Current.complexK
          (fderiv ℂ (f i) z (Pi.single a 1))))ᴴ *
        Matrix.of (fun i a => OAI.Analysis.Calculus.Current.complexK (fderiv ℂ (f i) z (Pi.single a 1)))) := by
  rw [imaginaryHessian_sum _ (fun i => (hf i).restrict_scalars ℝ |>.norm_sq ℂ)]
  apply Matrix.ext
  intro a b
  simp only [Matrix.sum_apply, imaginaryHessian_norm_sq (hf _), Matrix.smul_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, OAI.Analysis.Calculus.Current.complexK_star,
    ← map_mul, Finset.smul_sum]

end
end OAI.Analysis.Calculus.Quaternion
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Gram
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Quaternion

noncomputable section
open scoped Matrix

theorem quaternionGram_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Matrix κ ι Q) (x : ι → Q) :
    (star x ⬝ᵥ ((Jᴴ * J) *ᵥ x)).re = ∑ i, Quaternion.normSq ((J *ᵥ x) i) := by
  classical
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
  change (∑ i, star ((J *ᵥ x) i) * (J *ᵥ x) i).re = _
  simp only [Quaternion.star_mul_self]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

theorem quaternionGram_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Matrix κ ι Q) (x : ι → Q) : 0 ≤ (star x ⬝ᵥ ((Jᴴ * J) *ᵥ x)).re := by
  rw [quaternionGram_quadratic]
  exact Finset.sum_nonneg (fun _ _ => Quaternion.normSq_nonneg)

theorem quaternionGram_kernel {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Matrix κ ι Q) (x : ι → Q) : (Jᴴ * J) *ᵥ x = 0 ↔ J *ᵥ x = 0 := by
  constructor
  · intro h
    have he := quaternionGram_quadratic J x
    rw [h] at he
    simp only [dotProduct_zero, Quaternion.re_zero] at he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      (Quaternion.normSq_nonneg : 0 ≤ Quaternion.normSq ((J *ᵥ x) i)))).mp he.symm
    funext i
    exact Quaternion.normSq_eq_zero.mp (hz i (Finset.mem_univ i))
  · intro h
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

end
end OAI.Analysis.Calculus.Quaternion
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Hessian
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

theorem fderiv_fiberMap_single {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (i : Option (Fin d)) (b : Index d) :
    fderiv ℂ (fun q => fiberMap w a q i) z (Pi.single b 1) = fiberJacobian w a z i b := by
  rw [fderiv_fiberMap w a z _ hY i]
  simp only [Matrix.mulVec_single_one]
  rfl

/-- The actual fiber Hessian is four times the Gram matrix of its holomorphic Jacobian. -/
theorem fiberHessian_factorization {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) :
    fiberHessian w a z =
      (4 : ℝ) • ((quaternionFiberJacobian w a z)ᴴ * quaternionFiberJacobian w a z) := by
  unfold fiberHessian fiberDefining
  rw [OAI.Analysis.Calculus.Quaternion.imaginaryHessian_sub_const]
  have hh := OAI.Analysis.Calculus.Quaternion.imaginaryHessian_holomorphic_squares (fun i q => fiberMap w a q i)
    (fun i => contDiffAt_fiberMap_complex w a z hY i)
  simp only [fderiv_fiberMap_single w a z hY] at hh
  exact hh

theorem quaternionFiberJacobian_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    quaternionFiberJacobian w a z *ᵥ (fun b => complexK (fiberKernelVector z b)) = 0 := by
  funext i
  have h := congrFun (fiberJacobian_kernel w a z) i
  have hh := congrArg complexK h
  simpa only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_zero,
    quaternionFiberJacobian, Pi.zero_apply] using hh

theorem fiberHessian_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ) (hY : z none ≠ 0) :
    fiberHessian w a z *ᵥ (fun b => complexK (fiberKernelVector z b)) = 0 := by
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, quaternionFiberJacobian_kernel, Matrix.mulVec_zero, smul_zero]

theorem fiberHessian_nonneg {d : ℕ} (w a : ℝ) (z : Index d → ℂ) (hY : z none ≠ 0)
    (v : Index d → Quaternion ℝ) : 0 ≤ (star v ⬝ᵥ (fiberHessian w a z *ᵥ v)).re := by
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec, dotProduct_smul]
  simpa only [Quaternion.re_smul, smul_eq_mul] using
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
      (OAI.Analysis.Calculus.Quaternion.quaternionGram_nonneg (quaternionFiberJacobian w a z) v)

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Quaternion
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

theorem fiberHessian_kernel_iff {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    fiberHessian w a z *ᵥ v = 0 ↔ quaternionFiberJacobian w a z *ᵥ v = 0 := by
  rw [fiberHessian_factorization w a z hY, Matrix.smul_mulVec]
  rw [smul_eq_zero_iff_right (by norm_num : (4 : ℝ) ≠ 0)]
  exact OAI.Analysis.Calculus.Quaternion.quaternionGram_kernel _ _

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Fiber_Normal
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

noncomputable section
open scoped Matrix

theorem fiberGradient_formula {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    fiberGradient w a z b = (2 : ℝ) •
      (((quaternionFiberJacobian w a z)ᴴ *ᵥ (fun i => complexK (fiberMap w a z i))) b * qi) := by
  unfold fiberGradient fiberDefining
  rw [OAI.Analysis.Calculus.Quaternion.imaginaryGradient_sub_const, OAI.Analysis.Calculus.Quaternion.imaginaryGradient_sum _ (fun i =>
    ((contDiffAt_fiberMap_complex w a z hY i).differentiableAt (by norm_num)).restrictScalars ℝ |>.norm_sq ℂ)]
  simp_rw [OAI.Analysis.Calculus.Quaternion.imaginaryGradient_norm_sq
    ((contDiffAt_fiberMap_complex w a z hY _).differentiableAt (by norm_num)),
    fderiv_fiberMap_single w a z hY]
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, quaternionFiberJacobian,
    complexK_star, ← map_mul, ← Finset.sum_mul, ← Finset.smul_sum]

private theorem gradient_pairing_algebra {ι : Type*} [Fintype ι]
    (u v : ι → Quaternion ℝ) :
    (∑ b, star ((2 : ℝ) • (u b * qi)) * v b) =
      (2 : ℝ) • (star qi * (star u ⬝ᵥ v)) := by
  simp only [Quaternion.star_smul, star_mul, smul_mul_assoc, Finset.smul_sum,
    dotProduct, Pi.star_apply, Finset.mul_sum, mul_assoc]

/-- The full Hessian kernel is orthogonal to the actual defining-function gradient. -/
theorem fiberHessian_kernel_orthogonal_gradient {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ)
    (hH : fiberHessian w a z *ᵥ v = 0) : star (fiberGradient w a z) ⬝ᵥ v = 0 := by
  have hJ := (fiberHessian_kernel_iff w a z hY v).mp hH
  have hp : star ((quaternionFiberJacobian w a z)ᴴ *ᵥ
      (fun i => complexK (fiberMap w a z i))) ⬝ᵥ v = 0 := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      hJ, dotProduct_zero]
  simp only [dotProduct, Pi.star_apply, fiberGradient_formula w a z hY]
  rw [gradient_pairing_algebra, hp, mul_zero, smul_zero]

theorem fiberHessian_kernel_tangent_phi {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hH : fiberHessian w a z *ᵥ v = 0) :
    (∑ b, complexK (phaseRow (ratio z) b) * v b) = 0 := by
  have hJ := congrFun ((fiberHessian_kernel_iff w a z hY v).mp hH) none
  have he : complexK (10 / (a : ℂ)) * (∑ b, complexK (phaseRow (ratio z) b) * v b) = 0 := by
    simpa only [Matrix.mulVec, dotProduct, quaternionFiberJacobian, fiberJacobian,
      map_mul, mul_assoc, ← Finset.mul_sum, Pi.zero_apply] using hJ
  have hc : complexK (10 / (a : ℂ)) ≠ 0 := by
    intro hz
    have heq := congrArg quaternionFirst hz
    change (10 / (a : ℂ)) = 0 at heq
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    exact (div_ne_zero (by norm_num) haC) heq
  exact (mul_eq_zero.mp he).resolve_left hc

theorem fderiv_phi_single {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) (b : Index d) :
    fderiv ℂ (phi : (Index d → ℂ) → ℂ) z (Pi.single b 1) = phaseRow (ratio z) b := by
  have he : (fun q : Index d → ℂ => fiberMap 1 10 q none) = phi := by
    funext q
    simp [fiberMap]
  have hh := fderiv_fiberMap_single 1 10 z hY none b
  rw [he] at hh
  simpa [fiberJacobian] using hh

theorem backgroundHessian_formula {d : ℕ} (z : Index d → ℂ) (hY : z none ≠ 0) :
    backgroundHessian z = (4 : ℝ) •
      OAI.Analysis.Calculus.Quaternion.outer (fun b => complexK (star (phaseRow (ratio z) b))) := by
  have he : (fun q : Index d → ℂ => fiberMap 1 10 q none) = phi := by
    funext q
    simp [fiberMap]
  have hf : ContDiffAt ℂ 2 (phi : (Index d → ℂ) → ℂ) z := by
    rw [← he]
    exact contDiffAt_fiberMap_complex 1 10 z hY none
  apply Matrix.ext
  intro a b
  simp only [backgroundHessian, OAI.Analysis.Calculus.Quaternion.imaginaryHessian_norm_sq hf, fderiv_phi_single z hY,
    Matrix.smul_apply, OAI.Analysis.Calculus.Quaternion.outer, ← complexK_star, star_star, map_mul]

/-- The full fiber Hessian and the rank-one background have the required common kernel. -/
theorem fiberHessian_kernel_background {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Index d → Quaternion ℝ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hH : fiberHessian w a z *ᵥ v = 0) : backgroundHessian z *ᵥ v = 0 := by
  have ht := fiberHessian_kernel_tangent_phi w a z v ha hY hH
  rw [backgroundHessian_formula z hY, Matrix.smul_mulVec]
  have hz : OAI.Analysis.Calculus.Quaternion.outer (fun b => complexK (star (phaseRow (ratio z) b))) *ᵥ v = 0 := by
    funext b
    rw [OAI.Analysis.Calculus.Quaternion.outer_mulVec]
    simp only [← complexK_star, star_star, ht, mul_zero, Pi.zero_apply]
  rw [hz, smul_zero]

end
end OAI.Analysis.Calculus.Current
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Cutoff
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A real cutoff of a holomorphic phase has gradient in its normal row. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Quaternion

open OAI.Analysis.Calculus.Current
open scoped Matrix

theorem realCLM_complex_apply (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => arg 2; rw [hz]
  simp only [map_add, map_smul, smul_eq_mul]

theorem imaginaryGradient_real_comp_holomorphic
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {g : ℂ → ℝ} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℝ g (f z)) (a : ι) :
    imaginaryGradient (fun y => g (f y)) z a =
      OAI.Analysis.Calculus.Current.complexK (star (fderiv ℂ f z (Pi.single a 1))) *
        ((fderiv ℝ g (f z) 1) • OAI.Analysis.Calculus.Current.qi + (fderiv ℝ g (f z) Complex.I) • OAI.Analysis.Calculus.Current.qj) := by
  have hd : fderiv ℝ (fun y => g (f y)) z =
      (fderiv ℝ g (f z)).comp ((fderiv ℂ f z).restrictScalars ℝ) := by
    simpa only [Function.comp_def] using
      (hg.hasFDerivAt.comp z (hf.hasFDerivAt.restrictScalars ℝ)).fderiv
  simp only [imaginaryGradient, hd, ContinuousLinearMap.comp_apply]
  change (∑ α : Fin 3, (fderiv ℝ g (f z))
    ((fderiv ℂ f z) (imaginarySlot α • Pi.single a 1)) • threeSlots α) = _
  rw [Fin.sum_univ_three]
  change (fderiv ℝ g (f z)) ((fderiv ℂ f z) (0 • Pi.single a 1)) • (1 : Q) +
    (fderiv ℝ g (f z)) ((fderiv ℂ f z) (1 • Pi.single a 1)) • OAI.Analysis.Calculus.Current.qi +
    (fderiv ℝ g (f z)) ((fderiv ℂ f z) (Complex.I • Pi.single a 1)) • OAI.Analysis.Calculus.Current.qj = _
  simp only [zero_smul, one_smul, map_zero, map_smul, smul_eq_mul, zero_add]
  rw [realCLM_complex_apply _ (fderiv ℂ f z (Pi.single a 1)),
    realCLM_complex_apply _ (Complex.I * fderiv ℂ f z (Pi.single a 1))]
  ext <;> simp [OAI.Analysis.Calculus.Current.complexK, OAI.Analysis.Calculus.Current.qi, OAI.Analysis.Calculus.Current.qj] <;> ring

theorem imaginaryGradient_real_comp_annihilates
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {g : ℂ → ℝ} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℝ g (f z))
    (A : Matrix ι ι Q)
    (htan : ∀ b, ∑ a, OAI.Analysis.Calculus.Current.complexK (fderiv ℂ f z (Pi.single a 1)) * A a b = 0) :
    star (imaginaryGradient (fun y => g (f y)) z) ᵥ* A = 0 := by
  funext b
  simp only [Matrix.vecMul, dotProduct, Pi.star_apply,
    imaginaryGradient_real_comp_holomorphic hf hg, star_mul]
  have hstar (a : ι) :
      star (OAI.Analysis.Calculus.Current.complexK (star (fderiv ℂ f z (Pi.single a 1)))) =
        OAI.Analysis.Calculus.Current.complexK (fderiv ℂ f z (Pi.single a 1)) := by
    ext <;> simp [OAI.Analysis.Calculus.Current.complexK]
  simp only [hstar, mul_assoc, ← Finset.mul_sum, htan, mul_zero, Pi.zero_apply]

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Cutoff
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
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

theorem currentDirection_snd {d : ℕ} (p : Index d × Fin 3) :
    (currentDirection p).2 = OAI.Analysis.Calculus.Quaternion.imaginaryDirection p.1 p.2 := by
  obtain ⟨a, α⟩ := p
  fin_cases α <;> simp [currentDirection, OAI.Analysis.Calculus.Quaternion.imaginaryDirection, OAI.Analysis.Calculus.Quaternion.imaginarySlot]
  funext i
  simp [Pi.single_apply]

theorem currentGradient_snd {d : ℕ} {g : (Index d → ℂ) → ℝ}
    {x : Index d → ℝ} {z : Index d → ℂ} (hg : DifferentiableAt ℝ g z) :
    OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (fun q : CurrentSpace d => g q.2) (x, z) (currentDirection p)) =
      OAI.Analysis.Calculus.Quaternion.imaginaryGradient g z := by
  have hF : fderiv ℝ (fun q : CurrentSpace d => g q.2) (x, z) =
      (fderiv ℝ g z).comp (ContinuousLinearMap.snd ℝ (Index d → ℝ) (Index d → ℂ)) := by
    simpa only using! (hg.hasFDerivAt.comp (x, z)
      (ContinuousLinearMap.snd ℝ (Index d → ℝ) (Index d → ℂ)).hasFDerivAt).fderiv
  funext a
  simp only [OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.Calculus.Quaternion.imaginaryGradient, hF, ContinuousLinearMap.comp_apply]
  change (∑ α, fderiv ℝ g z ((currentDirection (a, α)).2) • OAI.Analysis.Calculus.Quaternion.threeSlots α) = _
  simp only [currentDirection_snd]

theorem current_smul_divergence_zero {d : ℕ}
    {g : (Index d → ℂ) → ℝ}
    {A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q}
    {x : Index d → ℝ} {z : Index d → ℂ}
    (hg : DifferentiableAt ℝ g z)
    (hA : DifferentiableAt ℝ (fun p : CurrentSpace d => A p.1 p.2) (x, z))
    (hG : star (OAI.Analysis.Calculus.Quaternion.imaginaryGradient g z) ᵥ* A x z = 0)
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (threeSlotMatrixDerivative A x z) b = 0)
    (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (threeSlotMatrixDerivative (fun q w => g w • A q w) x z) b = 0 := by
  have hg' : DifferentiableAt ℝ (fun p : CurrentSpace d => g p.2) (x, z) :=
    hg.comp (x, z) differentiableAt_snd
  have hweighted : DifferentiableAt ℝ
      (fun p : CurrentSpace d => g p.2 • A p.1 p.2) (x, z) := hg'.smul hA
  have hG' : star (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (fun q : CurrentSpace d => g q.2) (x, z) (currentDirection p)))
        ᵥ* A x z = 0 := by
    rw [currentGradient_snd hg]
    exact hG
  have h := OAI.Analysis.Calculus.Quaternion.strongDivergence_current_smul_zero OAI.Analysis.Calculus.Quaternion.threeSlots currentDirection hg' hA hG'
    (fun j => by simpa only [fderiv_currentDirection hA] using hdiv j) b
  simpa only [fderiv_currentDirection (A := fun q w => g w • A q w) hweighted] using h

theorem cutoffCurrent_divergence_zero {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    {A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q}
    {x : Index d → ℝ} {z : Index d → ℂ} (hY : z none ≠ 0)
    (hg : DifferentiableAt ℝ g (phi z / (a : ℂ)))
    (hA : DifferentiableAt ℝ (fun p : CurrentSpace d => A p.1 p.2) (x, z))
    (htan : ∀ b, ∑ c, complexK (phaseRow (ratio z) c) * A x z c b = 0)
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (threeSlotMatrixDerivative A x z) b = 0)
    (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (threeSlotMatrixDerivative (cutoffCurrent g a A) x z) b = 0 := by
  have hφ : DifferentiableAt ℂ (phi : (Index d → ℂ) → ℂ) z := by
    unfold phi
    fun_prop (disch := exact mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hY)
  have hscale : DifferentiableAt ℝ (fun q : ℂ => q / (a : ℂ)) (phi z) := by fun_prop
  have hgscale : DifferentiableAt ℝ (fun q : ℂ => g (q / (a : ℂ))) (phi z) :=
    hg.comp (phi z) hscale
  apply current_smul_divergence_zero (hgscale.comp z (hφ.restrictScalars ℝ)) hA
    _ hdiv b
  apply OAI.Analysis.Calculus.Quaternion.imaginaryGradient_real_comp_annihilates hφ hgscale
  simpa only [fderiv_phi_single z hY] using htan

theorem phaseCutoff_contDiff : ContDiff ℝ ∞ phaseCutoff := phaseBump.contDiff

theorem phaseCutoff_nonneg (q : ℂ) : 0 ≤ phaseCutoff q := phaseBump.nonneg

theorem cutoffCurrent_isHermitian {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) (hA : (A x z).IsHermitian) :
    (cutoffCurrent g a A x z).IsHermitian := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, cutoffCurrent, Matrix.smul_apply, Quaternion.star_smul]
  rw [hA.apply]

theorem cutoffCurrent_image_tangent {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : ∀ v, ∑ b, complexK (phaseRow (ratio z) b) * (A x z *ᵥ v) b = 0)
    (v : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    ∑ b, complexK (phaseRow (ratio z) b) * (cutoffCurrent g a A x z *ᵥ v) b = 0 := by
  simp only [cutoffCurrent, Matrix.smul_mulVec, Pi.smul_apply, mul_smul_comm,
    ← Finset.smul_sum, hA, smul_zero]

theorem cutoffCurrent_quadratic_nonneg {d : ℕ} (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (x : Index d → ℝ) (z : Index d → ℂ) (hg : 0 ≤ g (phi z / (a : ℂ)))
    (hA : ∀ v, 0 ≤ (∑ b, star (v b) * (A x z *ᵥ v) b).re) (v : Index d → OAI.Analysis.Calculus.Quaternion.Q) :
    0 ≤ (∑ b, star (v b) * (cutoffCurrent g a A x z *ᵥ v) b).re := by
  simp only [cutoffCurrent, Matrix.smul_mulVec, Pi.smul_apply, mul_smul_comm,
    ← Finset.smul_sum, Quaternion.re_smul, smul_eq_mul]
  exact mul_nonneg hg (hA v)

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_Polarization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.Calculus.Quaternion

noncomputable section

section Trilinear
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- Cubic polarization, without any symmetry assumption on the trilinear form. -/
theorem trilinear_six_term (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W)
    (hB : ∀ x, B x x x = 0) (x y z : V) :
    B x y z + B x z y + B y x z + B y z x + B z x y + B z y x = 0 := by
  have hpoly :
      B x y z + B x z y + B y x z + B y z x + B z x y + B z y x =
      B (x + y + z) (x + y + z) (x + y + z) - B (x + y) (x + y) (x + y) -
        B (x + z) (x + z) (x + z) - B (y + z) (y + z) (y + z) +
        B x x x + B y y y + B z z z := by
    simp only [map_add, LinearMap.add_apply]
    abel
  simpa only [hB, sub_zero, add_zero] using hpoly

end Trilinear

section Contraction
variable {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℝ W]

theorem cubicContraction_swap12 (T : ι → ι → ι → ℝ)
    (hT : ∀ i j k, T i j k = T j i k) (C : ι → ι → ι → W) :
    cubicContraction T (fun i j k => C j i k) = cubicContraction T C := by
  unfold cubicContraction
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hT j i k]

theorem cubicContraction_swap23 (T : ι → ι → ι → ℝ)
    (hT : ∀ i j k, T i j k = T i k j) (C : ι → ι → ι → W) :
    cubicContraction T (fun i j k => C i k j) = cubicContraction T C := by
  unfold cubicContraction
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [hT i k j]

/-- A cubic symbol vanishing on every diagonal annihilates every symmetric
third-order tensor. This is the algebraic passage from symbols to the
third derivatives in the cofactor-divergence identity. -/
theorem trilinear_symmetric_contraction_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] W) (hB : ∀ x, B x x x = 0)
    (e : ι → V) (T : ι → ι → ι → ℝ)
    (h12 : ∀ i j k, T i j k = T j i k) (h23 : ∀ i j k, T i j k = T i k j) :
    cubicContraction T (fun i j k => B (e i) (e j) (e k)) = 0 := by
  let C := fun i j k => B (e i) (e j) (e k)
  have hz : cubicContraction T (fun i j k =>
      C i j k + C i k j + C j i k + C j k i + C k i j + C k j i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    dsimp only
    rw [show C i j k + C i k j + C j i k + C j k i + C k i j + C k j i = 0 from
      trilinear_six_term B hB (e i) (e j) (e k), smul_zero]
  have hcycle : cubicContraction T (fun i j k => C j k i) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C i k j) := cubicContraction_swap12 T h12 _
      _ = _ := cubicContraction_swap23 T h23 C
  have hcycle' : cubicContraction T (fun i j k => C k i j) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C j i k) := cubicContraction_swap23 T h23 _
      _ = _ := cubicContraction_swap12 T h12 C
  have hreverse : cubicContraction T (fun i j k => C k j i) = cubicContraction T C := by
    calc
      _ = cubicContraction T (fun i j k => C j k i) := cubicContraction_swap23 T h23 _
      _ = _ := hcycle
  simp only [cubicContraction, smul_add, Finset.sum_add_distrib] at hz
  change cubicContraction T C + cubicContraction T (fun i j k => C i k j) +
    cubicContraction T (fun i j k => C j i k) + cubicContraction T (fun i j k => C j k i) +
    cubicContraction T (fun i j k => C k i j) + cubicContraction T (fun i j k => C k j i) = 0 at hz
  rw [cubicContraction_swap23 T h23 C, cubicContraction_swap12 T h12 C,
    hcycle, hcycle', hreverse] at hz
  have h6 : (6 : ℝ) • cubicContraction T C = 0 := by
    calc
      _ = cubicContraction T C + cubicContraction T C + cubicContraction T C +
          cubicContraction T C + cubicContraction T C + cubicContraction T C := by module
      _ = 0 := hz
  exact (smul_eq_zero_iff_right (by norm_num : (6 : ℝ) ≠ 0)).mp h6

end Contraction
end
end OAI.Analysis.Calculus.Quaternion
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_ThirdTensor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Cubic symbol cancellation implies cancellation against symmetric third tensors. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]

omit [DecidableEq ι] in
theorem coefficientTrilinear_apply (C : ι → ι → ι → W) (x y z : ι → ℝ) :
    coefficientTrilinear C x y z = ∑ i, ∑ j, ∑ k, (x i * y j * z k) • C i j k := by
  simp [coefficientTrilinear, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_smul, mul_assoc]

theorem coefficientTrilinear_single (C : ι → ι → ι → W) (i j k : ι) :
    coefficientTrilinear C (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) = C i j k := by
  simp [coefficientTrilinear_apply, Pi.single_apply]

theorem linearMap_matrix_expansion (L : Matrix ι ι ℝ →ₗ[ℝ] W) (A : Matrix ι ι ℝ) :
    L A = ∑ i, ∑ j, A i j • L (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum]
  congr 1
  ext i
  congr 1
  ext j
  rw [← map_smul]
  congr 1
  simp

theorem coefficientTrilinear_diagonal (L : ι → Matrix ι ι ℝ →ₗ[ℝ] W)
    (x : ι → ℝ) :
    coefficientTrilinear (fun i j k => L i (Matrix.single j k 1)) x x x =
      ∑ i, x i • L i (fun j k => x j * x k) := by
  rw [coefficientTrilinear_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [linearMap_matrix_expansion (L i) (fun j k => x j * x k)]
  simp only [Finset.smul_sum, smul_smul, mul_assoc]

/-- A cubic rank-one identity suffices for an arbitrary symmetric third tensor. -/
theorem symmetric_third_tensor_cancellation
    (L : ι → Matrix ι ι ℝ →ₗ[ℝ] W)
    (hL : ∀ x : ι → ℝ, ∑ i, x i • L i (fun j k => x j * x k) = 0)
    (T : ι → ι → ι → ℝ)
    (h12 : ∀ i j k, T i j k = T j i k)
    (h23 : ∀ i j k, T i j k = T i k j) :
    ∑ i, L i (T i) = 0 := by
  have hB (x : ι → ℝ) :
      coefficientTrilinear (fun i j k => L i (Matrix.single j k 1)) x x x = 0 := by
    rw [coefficientTrilinear_diagonal, hL]
  have h := trilinear_symmetric_contraction_zero
    (coefficientTrilinear (fun i j k => L i (Matrix.single j k 1))) hB
    (fun i => Pi.single i 1) T h12 h23
  simp only [coefficientTrilinear_single, cubicContraction] at h
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  apply Finset.sum_congr rfl
  intro i _
  exact linearMap_matrix_expansion (L i) (T i)

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CofactorSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The algebraic principal symbol of divergence of a Hessian cofactor. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix

variable {m s : Type*} [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]

omit [DecidableEq m] [DecidableEq s] in
theorem hessianSymbol_rankOne (e : s → Q) (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (ξ : m × s → ℝ) (b : m) :
    (∑ p, ξ p • hessianSymbolComponent e D p b (fun q r => ξ q * ξ r)) =
      (star (gradientMap e ξ) ᵥ* D (outer (gradientMap e ξ))) b := by
  simp only [hessianSymbolComponent, LinearMap.coe_mk, AddHom.coe_mk,
    hessianMap_rankOne, Fintype.sum_prod_type, Matrix.vecMul, dotProduct,
    Pi.star_apply, gradientMap, star_sum, Quaternion.star_smul, Finset.sum_mul,
    smul_mul_assoc]

/-- The exact algebraic cancellation used for the divergence of a Hessian cofactor.
The hypothesis is only a property of its linearized matrix map; all differential
information is contained in the symmetric third tensor `T`. -/
theorem hessian_cofactor_symbol_zero (e : s → Q)
    (D : Matrix m m Q →ₗ[ℝ] Matrix m m Q)
    (hD : ∀ g : m → Q, star g ᵥ* D (outer g) = 0)
    (T : (m × s) → (m × s) → (m × s) → ℝ)
    (h12 : ∀ p q r, T p q r = T q p r)
    (h23 : ∀ p q r, T p q r = T p r q) (b : m) :
    strongDivergence e (fun p => D (hessianMap e (T p))) b = 0 := by
  have hL (ξ : m × s → ℝ) :
      ∑ p, ξ p • hessianSymbolComponent e D p b (fun q r => ξ q * ξ r) = 0 := by
    rw [hessianSymbol_rankOne, hD]
    rfl
  have h := symmetric_third_tensor_cancellation
    (fun p => hessianSymbolComponent e D p b) hL T h12 h23
  simpa only [strongDivergence, Fintype.sum_prod_type, hessianSymbolComponent,
    LinearMap.coe_mk, AddHom.coe_mk] using h

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Hessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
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

/-- The coordinate trace agrees with mathlib's basis-independent Laplacian. -/
theorem realHessian_trace {m s : ℕ} (f : CoordinateSpace m s → ℝ)
    (x : CoordinateSpace m s) :
    Matrix.trace (realHessian f x) = Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin m × Fin s) ℝ)]
  simp [Matrix.trace, Matrix.diag, realHessian, coordinateVector, iteratedFDeriv_two_apply]

theorem quaternionHessian_trace {m s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {f : CoordinateSpace m s → ℝ} {x : CoordinateSpace m s}
    (hf : ContDiffAt ℝ 2 f x) :
    Matrix.trace (quaternionHessian e f x) =
      ((Laplacian.laplacian f x : ℝ) : Quaternion ℝ) := by
  rw [quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap_trace e he _ (realHessian_isSymm hf), realHessian_trace]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_ThirdDerivatives
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

theorem thirdDerivative_swap12 (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w := by
  have h := ((hf.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt
    (by norm_num)).eq u v
  exact congrArg (fun L => L w) h

theorem fderiv_second_apply (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ f) y v w) x u =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [fderiv_clm_apply (hH.clm_apply (differentiableAt_const v))
    (differentiableAt_const w), fderiv_clm_apply hH (differentiableAt_const v)]
  simp

theorem thirdDerivative_swap23 (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v := by
  have heq : (fun y => fderiv ℝ (fderiv ℝ f) y v w) =ᶠ[nhds x]
      (fun y => fderiv ℝ (fderiv ℝ f) y w v) := by
    filter_upwards [hf.eventually (by norm_num)] with y hy
    exact (hy.isSymmSndFDerivAt (by norm_num)).eq v w
  have h := congrArg (fun L : E →L[ℝ] F => L u) (heq.fderiv_eq (𝕜 := ℝ))
  simpa only [fderiv_second_apply hf] using h

end General

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_DirectionalHessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Hessian conservation along arbitrary fixed real directions. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open scoped Matrix Matrix.Norms.Elementwise

variable {E m s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [Fintype s] [DecidableEq m] [DecidableEq s]

omit [DecidableEq m] [DecidableEq s] in
theorem hasFDerivAt_directionalRealHessian (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (directionalRealHessian d f)
      (ContinuousLinearMap.pi fun q => ContinuousLinearMap.pi fun r =>
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x).flip (d q)).flip (d r)) x := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  apply hasFDerivAt_pi.mpr
  intro q
  apply hasFDerivAt_pi.mpr
  intro r
  simpa [directionalRealHessian] using!
    (hH.hasFDerivAt.clm_apply (hasFDerivAt_const (d q) x)).clm_apply
      (hasFDerivAt_const (d r) x)

omit [DecidableEq m] [DecidableEq s] in
theorem fderiv_directionalRealHessian (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (p : m × s) :
    fderiv ℝ (directionalRealHessian d f) x (d p) = directionalThirdTensor d f x p := by
  have hH : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he (q r : m × s) :=
    (hH.clm_apply (differentiableAt_const (d q))).clm_apply (differentiableAt_const (d r))
  change (fderiv ℝ (fun y q r => fderiv ℝ (fderiv ℝ f) y (d q) (d r)) x (d p) :
      (m × s) → (m × s) → ℝ) =
    fun q r => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (d p) (d q) (d r)
  rw [fderiv_pi (fun q => differentiableAt_pi.mpr (he q))]
  ext q r
  simp only [ContinuousLinearMap.pi_apply]
  rw [fderiv_pi (he q)]
  exact fderiv_second_apply hf _ _ _

omit [DecidableEq m] [DecidableEq s] in
theorem hasFDerivAt_directionalHessian (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) :
    HasFDerivAt (directionalHessian e d f)
      ((hessianCLM e).comp (fderiv ℝ (directionalRealHessian d f) x)) x := by
  simpa only using! (hessianCLM e).hasFDerivAt.comp x
    (hasFDerivAt_directionalRealHessian d hf).differentiableAt.hasFDerivAt

omit [DecidableEq m] [DecidableEq s] in
theorem fderiv_directionalHessian (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (p : m × s) :
    fderiv ℝ (directionalHessian e d f) x (d p) =
      hessianMap e (directionalThirdTensor d f x p) := by
  have hF : fderiv ℝ (directionalHessian e d f) x =
      (hessianCLM e).comp (fderiv ℝ (directionalRealHessian d f) x) := by
    simpa only using! (hasFDerivAt_directionalHessian e d hf).fderiv
  rw [hF]
  change hessianMap e (fderiv ℝ (directionalRealHessian d f) x (d p)) = _
  rw [fderiv_directionalRealHessian d hf]

/-- Conservation for a differentiable matrix function whose linearized cubic
symbol vanishes. This lemma is specialized to the actual Moore cofactor below. -/
theorem directionalHessian_conservation (e : s → Q) (d : m × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x)
    (C : Matrix m m Q → Matrix m m Q)
    (hC : DifferentiableAt ℝ C (directionalHessian e d f x))
    (hnull : ∀ g : m → Q,
      star g ᵥ* (fderiv ℝ C (directionalHessian e d f x) (outer g)) = 0) (b : m) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => C (directionalHessian e d f y)) x (d p)) b = 0 := by
  have hd (p : m × s) :
      fderiv ℝ (fun y => C (directionalHessian e d f y)) x (d p) =
        fderiv ℝ C (directionalHessian e d f x)
          (hessianMap e (directionalThirdTensor d f x p)) := by
    have hF : fderiv ℝ (fun y => C (directionalHessian e d f y)) x =
        (fderiv ℝ C (directionalHessian e d f x)).comp
          (fderiv ℝ (directionalHessian e d f) x) := by
      simpa only [Function.comp_def] using!
        fderiv_comp x hC (hasFDerivAt_directionalHessian e d hf).differentiableAt
    rw [hF]
    simp only [ContinuousLinearMap.comp_apply, fderiv_directionalHessian e d hf]
  simp only [hd]
  apply hessian_cofactor_symbol_zero e (fderiv ℝ C (directionalHessian e d f x)).toLinearMap
    hnull (directionalThirdTensor d f x)
  · intro p q r
    exact thirdDerivative_swap12 hf _ _ _
  · intro p q r
    exact thirdDerivative_swap23 hf _ _ _

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Moore_Basic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
The faithful complex representation needed for a signed Moore determinant.
The representation is algebraic in arbitrary matrix dimension. The intended
determinant is the Pfaffian of the associated complex skew-symmetric matrix,
not a nonnegative root of its ordinary determinant.
-/

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix

/-- The Pfaffian is homogeneous of degree `n`, including on indefinite data. -/
theorem pfaffian_smul (n : ℕ) (c : ℂ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) :
    pfaffian n (c • M) = c ^ n * pfaffian n M := by
  unfold pfaffian
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp_rw [mul_left_comm _ (c ^ n)]
  rw [← Finset.mul_sum]
  ring

theorem mooreDet_smul (n : ℕ) (c : ℝ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    mooreDet n (c • A) = c ^ n * mooreDet n A := by
  have h : skewComplexify (c • A) = (c : ℂ) • skewComplexify A := by
    ext ⟨i, a⟩ ⟨j, b⟩
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M a b)
      (skewQuaternion_smul c (A i j))
  unfold mooreDet
  rw [h, pfaffian_smul, ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Rank_One
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.Normed.Function.Holder.value_pfaffianField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Rank-one affineness of the signed quaternionic determinant polynomial. -/

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix

/-- A product is affine in a perturbation supported at at most one factor. -/
theorem prod_affine_of_sparse {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (f g : I → R)
    (hg : ∀ i j, i ≠ j → g i = 0 ∨ g j = 0) (t : R) :
    (∏ i, (f i + t * g i)) =
      (∏ i, f i) + t * ((∏ i, (f i + g i)) - ∏ i, f i) := by
  classical
  by_cases hz : ∀ i, g i = 0
  · simp [hz]
  · obtain ⟨k, hk⟩ := not_forall.mp hz
    have hzero (i : I) (hi : i ≠ k) : g i = 0 := (hg i k hi).resolve_right hk
    have hp (s : R) : (∏ i, (f i + s * g i)) =
        (f k + s * g k) * ∏ i ∈ Finset.univ.erase k, f i := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      congr 1
      apply Finset.prod_congr rfl
      intro i hi
      rw [hzero i (Finset.ne_of_mem_erase hi), mul_zero, add_zero]
    have hbase : (∏ i, f i) = f k * ∏ i ∈ Finset.univ.erase k, f i :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
    have hone := hp 1
    simp only [one_mul] at hone
    rw [hp, hone, hbase]
    ring

theorem pairedPerturbation_support (n : ℕ) (k : Fin n)
    (i j : Fin n × Fin 2) (h : pairedPerturbation n k i j ≠ 0) :
    i = (k, 0) ∨ j = (k, 0) := by
  by_contra hh
  simp only [not_or] at hh
  simp [pairedPerturbation, hh.1, hh.2] at h

theorem pairedPerturbation_sparse (n : ℕ) (k : Fin n)
    (σ : Equiv.Perm (Fin n × Fin 2)) (i j : Fin n) (hij : i ≠ j) :
    pairedPerturbation n k (σ (i, 0)) (σ (i, 1)) = 0 ∨
      pairedPerturbation n k (σ (j, 0)) (σ (j, 1)) = 0 := by
  by_contra hh
  simp only [not_or] at hh
  have hi := pairedPerturbation_support n k _ _ hh.1
  have hj := pairedPerturbation_support n k _ _ hh.2
  rcases hi with hi | hi <;> rcases hj with hj | hj
  all_goals
    have he := σ.injective (hi.trans hj.symm)
    exact hij (congrArg Prod.fst he)

/-- Affine dependence of the Pfaffian on one distinguished skew pair. -/
theorem pfaffian_add_paired (n : ℕ)
    (M : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ) (k : Fin n) (t : ℂ) :
    pfaffian n (M + t • pairedPerturbation n k) =
      pfaffian n M + t * (pfaffian n (M + pairedPerturbation n k) - pfaffian n M) := by
  unfold pfaffian
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [prod_affine_of_sparse _ _ (pairedPerturbation_sparse n k _)]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp_rw [mul_left_comm _ t]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem skewComplexify_coordinateProjector (n : ℕ) (k : Fin n) :
    skewComplexify (coordinateProjector n k) = pairedPerturbation n k := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    fin_cases a <;> fin_cases b <;>
    simp [coordinateProjector, pairedPerturbation, skewComplexify, skewQuaternion,
      quaternionMatrix, symplecticUnit, Matrix.mul_apply, Fin.sum_univ_two, hi, hj] <;> rfl

/-- The signed Moore determinant is affine in each real diagonal coordinate. -/
theorem mooreDet_add_coordinate (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (k : Fin n) (t : ℝ) :
    mooreDet n (A + t • coordinateProjector n k) =
      mooreDet n A + t * (mooreDet n (A + coordinateProjector n k) - mooreDet n A) := by
  unfold mooreDet
  rw [skewComplexify_add, skewComplexify_real_smul, skewComplexify_coordinateProjector,
    pfaffian_add_paired]
  rw [skewComplexify_add, skewComplexify_coordinateProjector]
  simp

theorem pfaffian_paired_zero (n : ℕ) (k : Fin (n + 2)) :
    pfaffian (n + 2) (pairedPerturbation (n + 2) k) = 0 := by
  have hp (σ : Equiv.Perm (Fin (n + 2) × Fin 2)) :
      (∏ i : Fin (n + 2), pairedPerturbation (n + 2) k (σ (i, 0)) (σ (i, 1))) = 0 := by
    rcases pairedPerturbation_sparse (n + 2) k σ 0 1 (by simp) with h | h
    · exact Finset.prod_eq_zero (Finset.mem_univ 0) h
    · exact Finset.prod_eq_zero (Finset.mem_univ 1) h
  simp [pfaffian, hp]

theorem mooreDet_coordinateProjector_zero (n : ℕ) (k : Fin (n + 2)) :
    mooreDet (n + 2) (coordinateProjector (n + 2) k) = 0 := by
  rw [mooreDet, skewComplexify_coordinateProjector, pfaffian_paired_zero]
  rfl

/-- The diagonal cofactor is the genuine derivative of the Moore polynomial. -/
theorem hasDerivAt_mooreDet_coordinate (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mooreDet n (A + s • coordinateProjector n k))
      (mooreDet n (A + coordinateProjector n k) - mooreDet n A) t := by
  have hf : (fun s : ℝ => mooreDet n (A + s • coordinateProjector n k)) =
      fun s => mooreDet n A + s *
        (mooreDet n (A + coordinateProjector n k) - mooreDet n A) := by
    funext s
    exact mooreDet_add_coordinate n A k s
  rw [hf]
  convert! ((hasDerivAt_id t).mul_const
    (mooreDet n (A + coordinateProjector n k) - mooreDet n A)).const_add
      (mooreDet n A) using 1
  all_goals try with_reducible_and_instances rfl
  simp

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Elliptic
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Positivity of the Moore linearization through the faithful representation. -/

namespace OAI.LinearAlgebra.Moore

open Matrix
open scoped MatrixOrder ComplexOrder

theorem complex_trace_mul_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1

/-- An actual quaternionic inverse remains positive definite in the faithful
complex representation. -/
theorem complexify_inverse_posDef (n : ℕ)
    (A C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hAC : A * C = 1) :
    (complexify C).PosDef := by
  have h : complexify A * complexify C = 1 := by
    rw [← complexify_mul, hAC, complexify_one]
  rw [← Matrix.inv_eq_right_inv h]
  exact hA.inv

/-- Ellipticity of the inverse-trace linearization at matrices with positive
Moore determinant. Positive semidefinite directions have nonnegative derivative. -/
theorem mooreDifferential_nonneg (n : ℕ)
    (A D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef)
    (hAC : A * C = 1) (hCA : C * A = 1) (hdet : 0 ≤ mooreDet n A) :
    0 ≤ mooreDifferential n A D := by
  rw [mooreDifferential_inverse n A D C (isHermitian_of_complexify hA.isHermitian)
    (isHermitian_of_complexify hD.isHermitian) hAC hCA]
  apply mul_nonneg hdet
  have hC := (complexify_inverse_posDef n A C hA hAC).posSemidef
  have h := complex_trace_mul_nonneg hC hD
  rw [← complexify_mul, complexify_trace_real] at h
  linarith

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Monotone
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Strict ellipticity and determinant monotonicity on the positive cone. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Set
open scoped MatrixOrder ComplexOrder

theorem mooreDifferential_nonneg_of_posDef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosDef) (hD : (complexify D).PosSemidef) :
    0 ≤ mooreDifferential n A D := by
  obtain ⟨C, hAC, hCA⟩ := exists_quaternion_inverse_of_complexify_posDef A hA
  exact mooreDifferential_nonneg n A D C hA hD hAC hCA
    (mooreDet_pos_of_complexify_posDef A hA).le

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Boundary
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

/-- Continuity of the cofactor differential is proved from its finite polynomial
formula, including at singular matrices. -/
theorem continuous_mooreDifferential (n : ℕ) :
    Continuous (fun p : Matrix (Fin n) (Fin n) (Quaternion ℝ) ×
      Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ mooreDifferential n p.1 p.2) := by
  unfold mooreDifferential pfaffianDifferential
  apply Complex.continuous_re.comp
  apply continuous_const.mul
  apply continuous_finsetSum
  intro σ _
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  apply Continuous.mul
  · apply continuous_finsetProd
    intro j _
    exact (continuous_skewComplexify_entry (σ (j, 0)) (σ (j, 1))).comp continuous_fst
  · exact (continuous_skewComplexify_entry (σ (i, 0)) (σ (i, 1))).comp continuous_snd

/-- Even at a singular positive semidefinite background, the Moore cofactor
functional is nonnegative on every positive semidefinite direction. -/
theorem mooreDifferential_nonneg_of_posSemidef {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (hD : (complexify D).PosSemidef) :
    0 ≤ mooreDifferential n A D := by
  have hi : Continuous (fun t : ℝ ↦
      (A + t • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)), D)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hc : Continuous (fun t : ℝ ↦ mooreDifferential n (A + t • 1) D) :=
    (continuous_mooreDifferential n).comp
      (f := fun t : ℝ ↦ (A + t • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)), D)) hi
  have ht : Tendsto (fun t : ℝ ↦ mooreDifferential n (A + t • 1) D) (𝓝[>] 0)
      (𝓝 (mooreDifferential n (A + (0 : ℝ) • 1) D)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ mooreDifferential n (A + t • 1) D := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mooreDifferential_nonneg_of_posDef _ _ (complexify_add_pos_identity A hA ht) hD
  simpa only [zero_smul, add_zero] using ge_of_tendsto ht hpos

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Cofactor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A genuine quaternionic Hermitian cofactor matrix representing the first
variation, and its positivity on the closed positive cone. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped MatrixOrder ComplexOrder

theorem quaternionDualVector_apply (L : Quaternion ℝ →ₗ[ℝ] ℝ) (q : Quaternion ℝ) :
    (star (quaternionDualVector L) * q).re = L q := by
  have hq : q = q.re • (1 : Quaternion ℝ) + q.imI • ⟨0, 1, 0, 0⟩ +
      q.imJ • ⟨0, 0, 1, 0⟩ + q.imK • ⟨0, 0, 0, 1⟩ := by
    ext <;> simp
  have hL : L q = q.re * L 1 + q.imI * L ⟨0, 1, 0, 0⟩ +
      q.imJ * L ⟨0, 0, 1, 0⟩ + q.imK * L ⟨0, 0, 0, 1⟩ := by
    conv_lhs => rw [hq]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hL]
  simp [quaternionDualVector]
  ring

theorem quaternion_re_sum {ι : Type*} (s : Finset ι) (f : ι → Quaternion ℝ) :
    (s.sum f).re = s.sum (fun i ↦ (f i).re) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, ih]

theorem realTrace_mul_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A * B) = realTrace (B * A) := by
  change (∑ i, (A * B) i i).re = (∑ i, (B * A) i i).re
  simpa only [quaternion_re_sum] using quaternionRealTrace_mul_comm n A B

theorem realTrace_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace Aᴴ = realTrace A := by
  simp [realTrace, Matrix.trace_conjTranspose]

theorem realTrace_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A + B) = realTrace A + realTrace B := by simp [realTrace]

theorem realTrace_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (c • A) = c * realTrace A := by simp [realTrace]

theorem rawCofactor_pairing (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (rawCofactor n A * D) = mooreDifferential n A D := by
  change (∑ i, (rawCofactor n A * D) i i).re = mooreDifferentialLinear n A D
  conv_rhs => rw [Matrix.matrix_eq_sum_single D]
  simp only [map_sum, quaternion_re_sum, Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact quaternionDualVector_apply ((mooreDifferentialLinear n A).comp (quaternionEntryLinear i j))
    (D i j)

theorem mooreCofactor_isHermitian (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : (mooreCofactor n A).IsHermitian := by
  rw [Matrix.IsHermitian, mooreCofactor, quaternionMatrix_conjTranspose_real_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]

theorem realTrace_star_left {n : ℕ} (C D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : realTrace (Cᴴ * D) = realTrace (C * D) := by
  have hDe : Dᴴ = D := hD
  calc
    realTrace (Cᴴ * D) = realTrace (D * C)ᴴ := by rw [Matrix.conjTranspose_mul, hDe]
    _ = realTrace (D * C) := realTrace_conjTranspose _
    _ = realTrace (C * D) := realTrace_mul_comm _ _

theorem mooreCofactor_pairing (n : ℕ) (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : D.IsHermitian) : realTrace (mooreCofactor n A * D) = mooreDifferential n A D := by
  rw [mooreCofactor, Matrix.smul_mul, Matrix.add_mul, realTrace_smul, realTrace_add,
    realTrace_star_left _ _ hD, rawCofactor_pairing]
  ring

theorem quaternion_re_mul_comm (p q : Quaternion ℝ) : (p * q).re = (q * p).re := by
  simp only [Quaternion.re_mul]
  ring

theorem realTrace_mul_outer {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin n → Quaternion ℝ) : realTrace (C * OAI.Analysis.Calculus.Quaternion.outer z) = (OAI.Analysis.PDE.Dirichlet.quaternionForm C z).re := by
  change (∑ i, (C * OAI.Analysis.Calculus.Quaternion.outer z) i i).re = (∑ i, ∑ j, star (z i) * C i j * z j).re
  simp only [Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.outer, quaternion_re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simpa only [mul_assoc] using quaternion_re_mul_comm (C i j * z j) (star (z i))

theorem complexify_outer_posSemidef {n : ℕ} (z : Fin n → Quaternion ℝ) :
    (complexify (OAI.Analysis.Calculus.Quaternion.outer z)).PosSemidef :=
  (complexify_posSemidef_iff (OAI.Analysis.Calculus.Quaternion.outer_isHermitian z)).mpr (OAI.Analysis.PDE.Dirichlet.quaternionForm_outer_nonneg z)

/-- Positivity of the actual cofactor matrix, including at singular positive
semidefinite backgrounds. -/
theorem mooreCofactor_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : (complexify A).PosSemidef) :
    (complexify (mooreCofactor n A)).PosSemidef := by
  apply (complexify_posSemidef_iff (mooreCofactor_isHermitian n A)).mpr
  intro z
  rw [← realTrace_mul_outer, mooreCofactor_pairing n A (OAI.Analysis.Calculus.Quaternion.outer z) (OAI.Analysis.Calculus.Quaternion.outer_isHermitian z)]
  exact mooreDifferential_nonneg_of_posSemidef A (OAI.Analysis.Calculus.Quaternion.outer z) hA (complexify_outer_posSemidef z)

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Kernel
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Singularity of the signed Moore determinant from a quaternionic null vector. -/

namespace OAI.LinearAlgebra.Moore

open Matrix

/-- A normalized null vector yields a singular congruence projection fixing
the Hermitian matrix, so its Moore determinant vanishes. -/
theorem mooreDet_zero_of_normalized_kernel (n : ℕ)
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hH : H.IsHermitian)
    (v : Fin n → Quaternion ℝ) (k : Fin n) (hvk : v k = 1)
    (hv : H *ᵥ v = 0) : mooreDet n H = 0 := by
  let e : Fin n → Quaternion ℝ := Pi.single k 1
  let R : Matrix (Fin n) (Fin n) (Quaternion ℝ) := 1 - vecMulVec v e
  have hHeq : Hᴴ = H := hH
  have hright : H * R = H := by
    dsimp only [R]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, hv]
    simp
  have hleft : Rᴴ * H = H := by
    simpa only [Matrix.conjTranspose_mul, hHeq] using congrArg Matrix.conjTranspose hright
  have hcong : Rᴴ * H * (Rᴴ)ᴴ = H := by
    rw [Matrix.conjTranspose_conjTranspose, hleft, hright]
  have hdet : (complexify R).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (k, 0)
    rintro ⟨j, b⟩
    have hrow : R k j = 0 := by
      simp [R, e, Matrix.one_apply, vecMulVec_apply, hvk, Pi.single_apply, eq_comm]
    change quaternionMatrix (R k j) 0 b = 0
    rw [hrow, quaternionMatrix_zero]
    rfl
  have h := mooreDet_congruence n H Rᴴ
  rw [hcong, complexify_star, Matrix.det_conjTranspose, hdet] at h
  simpa using h

/-- A nonzero right-null vector forces the signed Moore determinant of a
Hermitian quaternionic matrix to vanish, in every finite dimension. -/
theorem mooreDet_zero_of_kernel (n : ℕ)
    (H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hH : H.IsHermitian)
    (v : Fin n → Quaternion ℝ) (hv : H *ᵥ v = 0) (hne : v ≠ 0) :
    mooreDet n H = 0 := by
  have hex : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    funext k
    exact h k
  obtain ⟨k, hk⟩ := hex
  let w : Fin n → Quaternion ℝ := fun j => v j * (v k)⁻¹
  have hwk : w k = 1 := mul_inv_cancel₀ hk
  have hw : H *ᵥ w = 0 := by
    funext j
    change (∑ i, H j i * (v i * (v k)⁻¹)) = 0
    simp only [← mul_assoc, ← Finset.sum_mul]
    change (H *ᵥ v) j * (v k)⁻¹ = 0
    rw [hv]
    simp
  exact mooreDet_zero_of_normalized_kernel n H hH w k hwk hw

end OAI.LinearAlgebra.Moore
end

section
-- module Solutions.OAIQ538LS.Moore_Adjugate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The cofactor adjugate identity, including singular quaternionic matrices. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix

theorem realTrace_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    realTrace (A - B) = realTrace A - realTrace B := by simp [realTrace]

theorem realTrace_mul_single {n : ℕ} (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (i j : Fin n) (q : Quaternion ℝ) :
    realTrace (C * Matrix.single i j q) = (C j i * q).re := by
  change (∑ k, ∑ l, C k l * Matrix.single i j q l k).re = (C j i * q).re
  simp [Matrix.single, ite_and, mul_ite]

theorem eq_zero_of_realTrace_mul_eq_zero {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (h : ∀ D, realTrace (C * D) = 0) : C = 0 := by
  apply Matrix.ext
  intro i j
  have he := h (Matrix.single j i (star (C i j)))
  rw [realTrace_mul_single, Quaternion.self_mul_star] at he
  exact Quaternion.normSq_eq_zero.mp he

theorem realTrace_symmetric_variation {n : ℕ}
    (A C E : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : A.IsHermitian) (hC : C.IsHermitian) :
    realTrace (C * (E * A + A * Eᴴ)) = 2 * realTrace (A * C * E) := by
  have hAe : Aᴴ = A := hA
  have hCe : Cᴴ = C := hC
  have hfirst : realTrace (C * E * A) = realTrace (A * C * E) := by
    rw [realTrace_mul_comm (C * E) A, Matrix.mul_assoc]
  have hsecond : realTrace (C * A * Eᴴ) = realTrace (A * C * E) := by
    calc
      realTrace (C * A * Eᴴ) = realTrace (E * A * C)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hAe, hCe, Matrix.mul_assoc]
      _ = realTrace (E * A * C) := realTrace_conjTranspose _
      _ = realTrace (A * C * E) := by
        rw [Matrix.mul_assoc, realTrace_mul_comm E (A * C)]
  rw [Matrix.mul_add, realTrace_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hfirst, hsecond]
  ring

/-- Quaternionic adjugate identity derived from congruence variation, with no
invertibility hypothesis. -/
theorem mul_mooreCofactor {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian) :
    A * mooreCofactor n A = mooreDet n A • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_realTrace_mul_eq_zero
  intro E
  have hAe : Aᴴ = A := hA
  have hvar : (E * A + A * Eᴴ).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hAe, add_comm]
  have h := mooreDifferential_congruence n A E
  rw [← mooreCofactor_pairing n A _ hvar,
    realTrace_symmetric_variation A _ E hA (mooreCofactor_isHermitian n A),
    complexify_trace_real] at h
  have ht : (∑ i, (E i i).re) = realTrace E := by
    change (∑ i, (E i i).re) = (∑ i, E i i).re
    rw [quaternion_re_sum]
  rw [ht] at h
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, realTrace_sub, realTrace_smul]
  linarith

theorem mooreCofactor_mul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian) :
    mooreCofactor n A * A = mooreDet n A • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
  have h := congrArg Matrix.conjTranspose (mul_mooreCofactor A hA)
  have hAe : Aᴴ = A := hA
  have hCe : (mooreCofactor n A)ᴴ = mooreCofactor n A := mooreCofactor_isHermitian n A
  simpa only [Matrix.conjTranspose_mul, hAe, hCe, quaternionMatrix_conjTranspose_real_smul,
    Matrix.conjTranspose_one] using h

theorem mooreCofactor_image_in_kernel {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian)
    (hdet : mooreDet n A = 0) (z : Fin n → Quaternion ℝ) :
    A *ᵥ (mooreCofactor n A *ᵥ z) = 0 := by
  rw [Matrix.mulVec_mulVec, mul_mooreCofactor A hA, hdet, zero_smul, Matrix.zero_mulVec]

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Corank
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Nonvanishing of the normal cofactor when the tangential restriction is
positive definite, without requiring a prior principal-minor formula. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder

theorem coordinateProjector_eq_single (n : ℕ) (k : Fin n) :
    coordinateProjector n k = Matrix.single k k (1 : Quaternion ℝ) := by
  apply Matrix.ext
  intro i j
  simp [coordinateProjector, Matrix.single, eq_comm]

theorem coordinateProjector_isHermitian (n : ℕ) (k : Fin n) :
    (coordinateProjector n k).IsHermitian := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [Matrix.conjTranspose_apply, coordinateProjector, hi, hj]

theorem mooreCofactor_diag (n : ℕ) (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) :
    (mooreCofactor n A k k).re =
      mooreDet n (A + coordinateProjector n k) - mooreDet n A := by
  have hd := (hasDerivAt_mooreDet_affine A (coordinateProjector n k) 0).unique
    (hasDerivAt_mooreDet_coordinate n A k 0)
  simp only [zero_smul, add_zero] at hd
  calc
    (mooreCofactor n A k k).re = realTrace (mooreCofactor n A * coordinateProjector n k) := by
      rw [coordinateProjector_eq_single, realTrace_mul_single, mul_one]
    _ = mooreDifferential n A (coordinateProjector n k) :=
      mooreCofactor_pairing n A _ (coordinateProjector_isHermitian n k)
    _ = _ := hd

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Outer
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Rank-one affine dependence in arbitrary quaternionic directions. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.Calculus.Quaternion

theorem exists_right_inverse_of_mulVec_injective {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hi : Function.Injective A.mulVec) :
    ∃ C : Matrix (Fin n) (Fin n) (Quaternion ℝ), A * C = 1 := by
  have hs : Function.Surjective (quaternionMulVecLinear A) :=
    LinearMap.surjective_of_injective hi
  choose v hv using hs
  let C : Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun i j ↦ v (Pi.single j 1) i
  refine ⟨C, ?_⟩
  apply Matrix.ext
  intro i j
  have h := congrFun (hv (Pi.single j 1)) i
  change (A *ᵥ v (Pi.single j 1)) i = (Pi.single j (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i at h
  change (A *ᵥ v (Pi.single j 1)) i = (1 : Matrix _ _ _) i j
  simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h

theorem columnExtension_mulVec {n : ℕ} (v x : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k *ᵥ x = fun i ↦ x i +
      (v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) * x k := by
  funext i
  rw [columnExtension, Matrix.add_mulVec, Matrix.one_mulVec]
  change x i + (∑ j, ((v i - (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) i) *
    (Pi.single k (1 : Quaternion ℝ) : Fin n → Quaternion ℝ) j) * x j) = _
  simp [Pi.single_apply, mul_ite, ite_mul]

theorem columnExtension_mulVec_injective {n : ℕ} (v : Fin n → Quaternion ℝ)
    (k : Fin n) (hk : v k ≠ 0) : Function.Injective (columnExtension v k).mulVec := by
  change Function.Injective (quaternionMulVecLinear (columnExtension v k))
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have he : columnExtension v k *ᵥ x = 0 := hx
  have hh := congrFun he k
  rw [columnExtension_mulVec] at hh
  simp only [Pi.single_eq_same, Pi.zero_apply] at hh
  have hvx : v k * x k = 0 := by
    calc
      v k * x k = x k + (v k - 1) * x k := by noncomm_ring
      _ = 0 := hh
  have hxk : x k = 0 := (mul_eq_zero.mp hvx).resolve_left hk
  funext i
  have hi := congrFun he i
  rw [columnExtension_mulVec] at hi
  simpa only [hxk, mul_zero, add_zero] using hi

theorem columnExtension_column {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k *ᵥ Pi.single k 1 = v := by
  rw [columnExtension_mulVec]
  funext i
  simp

theorem outer_congruence {n : ℕ} (B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (v : Fin n → Quaternion ℝ) : B * OAI.Analysis.Calculus.Quaternion.outer v * Bᴴ = OAI.Analysis.Calculus.Quaternion.outer (B *ᵥ v) := by
  change B * vecMulVec v (star v) * Bᴴ = vecMulVec (B *ᵥ v) (star (B *ᵥ v))
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

theorem coordinateProjector_eq_outer {n : ℕ} (k : Fin n) :
    coordinateProjector n k = OAI.Analysis.Calculus.Quaternion.outer (Pi.single k (1 : Quaternion ℝ)) := by
  apply Matrix.ext
  intro i j
  by_cases hi : i = k <;> by_cases hj : j = k <;>
    simp [coordinateProjector, OAI.Analysis.Calculus.Quaternion.outer, hi, hj]

theorem columnExtension_projector {n : ℕ} (v : Fin n → Quaternion ℝ) (k : Fin n) :
    columnExtension v k * coordinateProjector n k * (columnExtension v k)ᴴ = OAI.Analysis.Calculus.Quaternion.outer v := by
  rw [coordinateProjector_eq_outer, outer_congruence, columnExtension_column]

/-- Affineness in a completely arbitrary quaternionic rank-one direction. -/
theorem mooreDet_add_outer {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n A +
      t * (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A) := by
  by_cases hv : v = 0
  · subst v
    have hz : OAI.Analysis.Calculus.Quaternion.outer (0 : Fin n → Quaternion ℝ) = 0 := by ext i j <;> simp [OAI.Analysis.Calculus.Quaternion.outer]
    simp only [hz, smul_zero, add_zero, sub_self, mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    let B := columnExtension v k
    obtain ⟨C, hBC⟩ := exists_right_inverse_of_mulVec_injective B
      (columnExtension_mulVec_injective v k hk)
    let D := C * A * Cᴴ
    have hstar : Cᴴ * Bᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hBC, Matrix.conjTranspose_one]
    have hbase : B * D * Bᴴ = A := by
      calc
        B * D * Bᴴ = (B * C) * A * (Cᴴ * Bᴴ) := by simp only [D, Matrix.mul_assoc]
        _ = A := by rw [hBC, hstar, Matrix.one_mul, Matrix.mul_one]
    have hproj : B * coordinateProjector n k * Bᴴ = OAI.Analysis.Calculus.Quaternion.outer v := columnExtension_projector v k
    have hrep (s : ℝ) : B * (D + s • coordinateProjector n k) * Bᴴ = A + s • OAI.Analysis.Calculus.Quaternion.outer v := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hbase, hproj]
    have hf (s : ℝ) : mooreDet n (A + s • OAI.Analysis.Calculus.Quaternion.outer v) = (complexify B).det.re *
        (mooreDet n D + s * (mooreDet n (D + coordinateProjector n k) - mooreDet n D)) := by
      rw [← hrep s, mooreDet_congruence, mooreDet_add_coordinate]
    have h0 := hf 0
    have h1 := hf 1
    simp only [zero_smul, add_zero, zero_mul] at h0
    simp only [one_smul, one_mul] at h1
    linear_combination hf t - (1 - t) * h0 - t * h1

theorem mooreDifferential_outer {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A := by
  have hc : HasDerivAt (fun s : ℝ ↦ mooreDet n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
      (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A) 0 := by
    simp_rw [mooreDet_add_outer]
    convert! ((hasDerivAt_id (0 : ℝ)).mul_const
      (mooreDet n (A + OAI.Analysis.Calculus.Quaternion.outer v) - mooreDet n A)).const_add (mooreDet n A) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hd := hasDerivAt_mooreDet_affine A (OAI.Analysis.Calculus.Quaternion.outer v) 0
  simpa only [zero_smul, add_zero] using hd.unique hc

theorem mooreDet_add_outer_differential {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer v) := by
  rw [mooreDet_add_outer, mooreDifferential_outer]

end OAI.LinearAlgebra.Moore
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
-- module Solutions.OAIQ538LS.Moore_NullLagrangian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The rank-one differential identity of the Moore cofactor, the algebraic
null-Lagrangian input to cofactor divergence. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem outerVariation_isHermitian {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    (outerVariation v w).IsHermitian := by
  change (outerVariation v w)ᴴ = outerVariation v w
  simp only [outerVariation, Matrix.conjTranspose_add, Matrix.conjTranspose_vecMulVec,
    star_star, add_comm]

theorem hasDerivAt_outer {n : ℕ} (v w : Fin n → Quaternion ℝ) :
    HasDerivAt (fun s : ℝ ↦ OAI.Analysis.Calculus.Quaternion.outer (v + s • w)) (outerVariation v w) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hi : HasDerivAt (fun s : ℝ ↦ v i + s • w i) (w i) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (w i)).const_add (v i) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hj : HasDerivAt (fun s : ℝ ↦ v j + s • w j) (w j) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (w j)).const_add (v j) using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hstar := quaternionStarCLM.hasFDerivAt.comp_hasDerivAt 0 hj
  change HasDerivAt (fun s : ℝ ↦ star (v j + s • w j)) (star (w j)) 0 at hstar
  have hprod := hi.mul hstar
  change HasDerivAt (fun s : ℝ ↦ (v i + s • w i) * star (v j + s • w j))
    (w i * star (v j + 0 • w j) + (v i + 0 • w i) * star (w j)) 0 at hprod
  simpa only [OAI.Analysis.Calculus.Quaternion.outer, outerVariation, Matrix.add_apply, vecMulVec_apply, Pi.star_apply,
    zero_smul, add_zero, Pi.add_apply, Pi.smul_apply] using hprod

theorem mooreDifferential_outerVariation_update {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreDifferential n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) (outerVariation v w) =
      mooreDifferential n A (outerVariation v w) := by
  by_cases ht : t = 0
  · simp [ht]
  have hL : HasDerivAt (fun s : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w)))
      (mooreDifferential n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) (t • outerVariation v w)) 0 := by
    let F : ℝ → Matrix (Fin n) (Fin n) (Quaternion ℝ) := fun s ↦ A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w)
    have hentry (i j : Fin n) : HasDerivAt (fun s ↦ F s i j) ((t • outerVariation v w) i j) 0 := by
      have ho := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_outer v w) i) j
      change HasDerivAt (fun s ↦ A i j + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w) i j)
        (t • outerVariation v w i j) 0
      exact (ho.const_smul t).const_add (A i j)
    simpa only [F, zero_smul, add_zero] using
      hasDerivAt_mooreDet_path n F (t • outerVariation v w) 0 hentry
  have hR := (((mooreDifferentialCLM n A).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_outer v w)).const_mul t).const_add (mooreDet n A)
  change HasDerivAt (fun s : ℝ ↦ mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (v + s • w)))
    (t * mooreDifferential n A (outerVariation v w)) 0 at hR
  have heq : (fun s : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer (v + s • w))) =
      (fun s : ℝ ↦ mooreDet n A + t * mooreDifferential n A (OAI.Analysis.Calculus.Quaternion.outer (v + s • w))) := by
    funext s
    exact mooreDet_add_outer_differential A (v + s • w) t
  rw [heq] at hL
  have he := hL.unique hR
  rw [mooreDifferential_smul] at he
  exact mul_left_cancel₀ ht he

theorem realTrace_mul_vecMulVec {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v w : Fin n → Quaternion ℝ) :
    realTrace (C * vecMulVec v (star w)) = (star w ⬝ᵥ C *ᵥ v).re := by
  rw [Matrix.mul_vecMulVec]
  change (∑ i, (C *ᵥ v) i * star (w i)).re = (∑ i, star (w i) * (C *ᵥ v) i).re
  simp only [quaternion_re_sum]
  exact Finset.sum_congr rfl (fun i _ ↦ quaternion_re_mul_comm _ _)

theorem hermitian_dotProduct_real_swap {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (v w : Fin n → Quaternion ℝ) :
    (star v ⬝ᵥ C *ᵥ w).re = (star w ⬝ᵥ C *ᵥ v).re := by
  have hCe : Cᴴ = C := hC
  have hs : star (star w ⬝ᵥ C *ᵥ v) = star v ⬝ᵥ C *ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.star_dotProduct_star, Matrix.star_vecMul,
      star_star, hCe]
  rw [← hs]
  simp

theorem realTrace_mul_outerVariation {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (v w : Fin n → Quaternion ℝ) :
    realTrace (C * outerVariation v w) = 2 * (star w ⬝ᵥ C *ᵥ v).re := by
  rw [outerVariation, Matrix.mul_add, realTrace_add, realTrace_mul_vecMulVec,
    realTrace_mul_vecMulVec, hermitian_dotProduct_real_swap C hC v w]
  ring

/-- A rank-one cofactor update annihilates the updating vector exactly, before
taking any derivative. This includes singular and indefinite backgrounds. -/
theorem mooreCofactor_outer_mulVec {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) *ᵥ v = mooreCofactor n A *ᵥ v := by
  let C := mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) - mooreCofactor n A
  have hC : C.IsHermitian :=
    (mooreCofactor_isHermitian n _).sub (mooreCofactor_isHermitian n _)
  have hzero (w : Fin n → Quaternion ℝ) : 2 * (star w ⬝ᵥ C *ᵥ v).re = 0 := by
    rw [← realTrace_mul_outerVariation C hC v w]
    dsimp only [C]
    rw [Matrix.sub_mul, realTrace_sub,
      mooreCofactor_pairing n _ _ (outerVariation_isHermitian v w),
      mooreCofactor_pairing n _ _ (outerVariation_isHermitian v w),
      mooreDifferential_outerVariation_update, sub_self]
  have hz : C *ᵥ v = 0 := by
    by_contra hn
    have hI : (complexify (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))).PosDef := by
      rw [complexify_one]
      exact Matrix.PosDef.one
    have hp := (complexify_posDef_iff isHermitian_one).mp hI (C *ᵥ v) hn
    rw [quaternionForm_eq_dotProduct, Matrix.one_mulVec] at hp
    linarith [hzero (C *ᵥ v)]
  exact sub_eq_zero.mp (by simpa only [C, Matrix.sub_mulVec] using hz)

theorem mooreCofactor_outer_vecMul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) (t : ℝ) :
    star v ᵥ* mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) = star v ᵥ* mooreCofactor n A := by
  have h := congrArg star (mooreCofactor_outer_mulVec A v t)
  have hC₀ : (mooreCofactor n A)ᴴ = mooreCofactor n A := mooreCofactor_isHermitian n A
  have hC₁ : (mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v))ᴴ = mooreCofactor n (A + t • OAI.Analysis.Calculus.Quaternion.outer v) :=
    mooreCofactor_isHermitian n _
  simpa only [Matrix.star_mulVec, hC₀, hC₁] using h

/-- The cofactor's actual Fréchet differential satisfies the rank-one
annihilation identity in the left orientation of quaternionic divergence. -/
theorem mooreCofactor_fderiv_outer_vecMul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (v : Fin n → Quaternion ℝ) :
    star v ᵥ* (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v)) = 0 := by
  have hcurve : HasDerivAt (fun s : ℝ ↦ A + s • OAI.Analysis.Calculus.Quaternion.outer v) (OAI.Analysis.Calculus.Quaternion.outer v) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).smul_const (OAI.Analysis.Calculus.Quaternion.outer v)).const_add A using 1
    all_goals try with_reducible_and_instances rfl
    simp
  have hC := ((contDiff_mooreCofactor n 1).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) A
  have hC' : HasFDerivAt (mooreCofactor n) (fderiv ℝ (mooreCofactor n) A)
      (A + (0 : ℝ) • OAI.Analysis.Calculus.Quaternion.outer v) := by
    simpa only [zero_smul, add_zero] using! hC.hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
      (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v)) 0 := by
    simpa only [zero_smul, add_zero, Function.comp_def] using!
      hC'.comp_hasDerivAt 0 hcurve
  have hl := (fixedVecMulCLM (star v)).hasFDerivAt.comp_hasDerivAt 0 hd
  change HasDerivAt (fun s : ℝ ↦ star v ᵥ* mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v))
    (star v ᵥ* (fderiv ℝ (mooreCofactor n) A (OAI.Analysis.Calculus.Quaternion.outer v))) 0 at hl
  have hc : HasDerivAt (fun s : ℝ ↦ star v ᵥ* mooreCofactor n (A + s • OAI.Analysis.Calculus.Quaternion.outer v)) 0 0 := by
    simpa only [mooreCofactor_outer_vecMul] using
      hasDerivAt_const (0 : ℝ) (star v ᵥ* mooreCofactor n A)
  exact hl.unique hc

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CofactorDivergence
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The unconditional divergence identity for the actual Moore cofactor of a
quaternionic Hessian. No definiteness or nonsingularity hypothesis is used. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise

theorem mooreCofactor_directionalHessian_divergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
    (e : s → Q) (d : Fin n × s → E) {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 3 f x) (b : Fin n) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => OAI.LinearAlgebra.Moore.mooreCofactor n (directionalHessian e d f y)) x (d p))
      b = 0 := by
  apply directionalHessian_conservation e d hf (OAI.LinearAlgebra.Moore.mooreCofactor n)
  · exact (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).differentiable (by norm_num) _
  · intro g
    exact OAI.LinearAlgebra.Moore.mooreCofactor_fderiv_outer_vecMul _ g

/-- Proposition (cofactor-divergence): the Moore cofactor of a `C³` real
function's quaternionic Hessian has zero strong quaternionic divergence.
The slots may be either the manuscript's three-slot or four-slot system. -/
theorem mooreCofactor_quaternionHessian_divergence
    {n s : ℕ} (e : Fin s → Q) {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (hf : ContDiffAt ℝ 3 f x) (b : Fin n) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f y)) x
        (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 :=
  mooreCofactor_directionalHessian_divergence e OAI.Analysis.PDE.Dirichlet.coordinateVector hf b

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_IndexedCofactor
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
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

theorem vectorToFin_fromFin (v : Fin (Fintype.card ι) → Q) :
    vectorToFin (vectorFromFin (ι := ι) v) = v := by
  funext i
  simp [vectorToFin, vectorFromFin]

theorem matrixToFin_fromFin (A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q) :
    matrixToFin (matrixFromFin (ι := ι) A) = A := by
  apply Matrix.ext
  intro i j
  simp [matrixToFin, matrixFromFin]

theorem vectorToFin_injective : Function.Injective (vectorToFin (ι := ι)) := by
  intro u v h
  funext i
  simpa [vectorToFin] using congrFun h (Fintype.equivFin ι i)

theorem matrixToFin_mulVec (A : Matrix ι ι Q) (v : ι → Q) :
    matrixToFin A *ᵥ vectorToFin v = vectorToFin (A *ᵥ v) := by
  funext i
  simp only [matrixToFin, vectorToFin, Matrix.mulVec, dotProduct]
  exact (Fintype.equivFin ι).symm.sum_comp
    (fun j => A ((Fintype.equivFin ι).symm i) j * v j)

theorem star_vecMul_matrixFromFin (v : ι → Q)
    (A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Q) :
    star v ᵥ* matrixFromFin A =
      fun b => (star (vectorToFin v) ᵥ* A) (Fintype.equivFin ι b) := by
  funext b
  simp only [Matrix.vecMul, dotProduct, Pi.star_apply, matrixFromFin, vectorToFin]
  simpa only [Equiv.symm_apply_apply] using (Fintype.equivFin ι).sum_comp
    (fun i => star (v ((Fintype.equivFin ι).symm i)) * A i (Fintype.equivFin ι b))

theorem quaternionForm_matrixToFin (A : Matrix ι ι Q) (v : ι → Q) :
    OAI.Analysis.PDE.Dirichlet.quaternionForm (matrixToFin A) (vectorToFin v) =
      star v ⬝ᵥ (A *ᵥ v) := by
  rw [OAI.LinearAlgebra.Moore.quaternionForm_eq_dotProduct, matrixToFin_mulVec]
  exact (Fintype.equivFin ι).symm.sum_comp
    (fun i => star (v i) * (A *ᵥ v) i)

theorem complexify_matrixToFin_posSemidef (A : Matrix ι ι Q)
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef) : (OAI.LinearAlgebra.Moore.complexify (matrixToFin A)).PosSemidef :=
  hA.submatrix (fun i : Fin (Fintype.card ι) × Fin 2 =>
    ((Fintype.equivFin ι).symm i.1, i.2))

theorem indexed_complexify_posSemidef_iff (A : Matrix ι ι Q) (hA : A.IsHermitian) :
    (OAI.LinearAlgebra.Moore.complexify A).PosSemidef ↔ ∀ v, 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by
  constructor
  · intro h v
    have hh := (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff
      (hA.submatrix (Fintype.equivFin ι).symm)).mp
        (complexify_matrixToFin_posSemidef A h) (vectorToFin v)
    change 0 ≤ (OAI.Analysis.PDE.Dirichlet.quaternionForm (matrixToFin A) (vectorToFin v)).re at hh
    simpa only [quaternionForm_matrixToFin] using hh
  · intro h
    have hh : (OAI.LinearAlgebra.Moore.complexify (matrixToFin A)).PosSemidef := by
      apply (OAI.LinearAlgebra.Moore.complexify_posSemidef_iff (hA.submatrix (Fintype.equivFin ι).symm)).mpr
      intro v
      have hv := h (vectorFromFin v)
      rw [← quaternionForm_matrixToFin, vectorToFin_fromFin] at hv
      exact hv
    have hback := hh.submatrix (fun i : ι × Fin 2 => (Fintype.equivFin ι i.1, i.2))
    simpa only [Matrix.submatrix, OAI.LinearAlgebra.Moore.complexify, matrixToFin, Equiv.symm_apply_apply] using! hback

theorem indexedCofactor_isHermitian (A : Matrix ι ι Q) : (indexedCofactor A).IsHermitian := by
  exact (OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian (Fintype.card ι) (matrixToFin A)).submatrix
    (Fintype.equivFin ι)

theorem indexedCofactor_posSemidef (A : Matrix ι ι Q) (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef) :
    (OAI.LinearAlgebra.Moore.complexify (indexedCofactor A)).PosSemidef := by
  have hFin : (OAI.LinearAlgebra.Moore.complexify (matrixToFin A)).PosSemidef :=
    hA.submatrix (fun i : Fin (Fintype.card ι) × Fin 2 =>
      ((Fintype.equivFin ι).symm i.1, i.2))
  exact (OAI.LinearAlgebra.Moore.mooreCofactor_posSemidef _ hFin).submatrix
    (fun i : ι × Fin 2 => (Fintype.equivFin ι i.1, i.2))

theorem contDiff_indexedCofactor (k : ℕ∞ω) : ContDiff ℝ k (indexedCofactor (ι := ι)) := by
  change ContDiff ℝ k ((matrixFromFinCLM (ι := ι)) ∘
    (OAI.LinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) ∘ (matrixToFinCLM (ι := ι)))
  exact (matrixFromFinCLM (ι := ι)).contDiff.comp
    ((OAI.LinearAlgebra.Moore.contDiff_mooreCofactor (Fintype.card ι) k).comp (matrixToFinCLM (ι := ι)).contDiff)

theorem hasFDerivAt_indexedCofactor (A : Matrix ι ι Q) :
    HasFDerivAt indexedCofactor
      (matrixFromFinCLM.comp
        ((fderiv ℝ (OAI.LinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) (matrixToFin A)).comp matrixToFinCLM)) A := by
  have hC := ((OAI.LinearAlgebra.Moore.contDiff_mooreCofactor (Fintype.card ι) 1).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (matrixToFin A)
  simpa only using! matrixFromFinCLM.hasFDerivAt.comp A
    (hC.hasFDerivAt.comp A matrixToFinCLM.hasFDerivAt)

theorem fderiv_indexedCofactor (A B : Matrix ι ι Q) :
    fderiv ℝ indexedCofactor A B =
      matrixFromFin (fderiv ℝ (OAI.LinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) (matrixToFin A) (matrixToFin B)) := by
  have hF : fderiv ℝ indexedCofactor A = matrixFromFinCLM.comp
      ((fderiv ℝ (OAI.LinearAlgebra.Moore.mooreCofactor (Fintype.card ι)) (matrixToFin A)).comp matrixToFinCLM) := by
    simpa only using! (hasFDerivAt_indexedCofactor A).fderiv
  rw [hF]
  rfl

theorem indexedCofactor_fderiv_outer_vecMul (A : Matrix ι ι Q) (v : ι → Q) :
    star v ᵥ* fderiv ℝ indexedCofactor A (outer v) = 0 := by
  rw [fderiv_indexedCofactor, star_vecMul_matrixFromFin]
  have hout : matrixToFin (outer v) = outer (vectorToFin v) := rfl
  rw [hout, OAI.LinearAlgebra.Moore.mooreCofactor_fderiv_outer_vecMul]
  rfl

theorem indexedCofactor_directionalHessian_divergence
    [DecidableEq ι]
    {E s : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype s] [DecidableEq s] (e : s → Q) (d : ι × s → E)
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (b : ι) :
    strongDivergence e
      (fun p => fderiv ℝ (fun y => indexedCofactor (directionalHessian e d f y)) x (d p)) b = 0 := by
  apply directionalHessian_conservation e d hf indexedCofactor
  · exact (contDiff_indexedCofactor 1).differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) _
  · intro v
    exact indexedCofactor_fderiv_outer_vecMul _ v

theorem indexedMooreDet_zero_of_kernel (A : Matrix ι ι Q) (hA : A.IsHermitian)
    (v : ι → Q) (hv : v ≠ 0) (hAv : A *ᵥ v = 0) : indexedMooreDet A = 0 := by
  apply OAI.LinearAlgebra.Moore.mooreDet_zero_of_kernel (Fintype.card ι) (matrixToFin A)
    (hA.submatrix (Fintype.equivFin ι).symm) (vectorToFin v)
  · rw [matrixToFin_mulVec, hAv]
    rfl
  · intro hz
    apply hv
    apply vectorToFin_injective
    change vectorToFin v = 0
    exact hz

theorem indexedCofactor_image_in_kernel (A : Matrix ι ι Q) (hA : A.IsHermitian)
    (hdet : indexedMooreDet A = 0) (v : ι → Q) :
    A *ᵥ (indexedCofactor A *ᵥ v) = 0 := by
  apply vectorToFin_injective
  rw [← matrixToFin_mulVec, ← matrixToFin_mulVec]
  rw [indexedCofactor, matrixToFin_fromFin]
  exact OAI.LinearAlgebra.Moore.mooreCofactor_image_in_kernel (matrixToFin A)
    (hA.submatrix (Fintype.equivFin ι).symm) hdet (vectorToFin v)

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

theorem fiberHessian_isHermitian {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (fiberHessian w a z).IsHermitian := by
  rw [fiberHessian_factorization w a z hY]
  apply Matrix.ext
  intro i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Quaternion.star_smul,
    Matrix.mul_apply, star_sum, star_mul, star_star]

theorem fiberHessian_posSemidef {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (OAI.LinearAlgebra.Moore.complexify (fiberHessian w a z)).PosSemidef :=
  (OAI.Analysis.Calculus.Quaternion.indexed_complexify_posSemidef_iff _ (fiberHessian_isHermitian w a z hY)).mpr
    (fiberHessian_nonneg w a z hY)

theorem fiberHessian_mooreDet_zero {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : OAI.Analysis.Calculus.Quaternion.indexedMooreDet (fiberHessian w a z) = 0 := by
  apply OAI.Analysis.Calculus.Quaternion.indexedMooreDet_zero_of_kernel _ (fiberHessian_isHermitian w a z hY)
    (fun b => complexK (fiberKernelVector z b)) _ (fiberHessian_kernel w a z hY)
  intro hz
  have h := congrFun hz none
  simp [fiberKernelVector] at h

theorem fiberCofactor_isHermitian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    (fiberCofactor w a z).IsHermitian := OAI.Analysis.Calculus.Quaternion.indexedCofactor_isHermitian _

theorem fiberCofactor_posSemidef {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : (OAI.LinearAlgebra.Moore.complexify (fiberCofactor w a z)).PosSemidef :=
  OAI.Analysis.Calculus.Quaternion.indexedCofactor_posSemidef _ (fiberHessian_posSemidef w a z hY)

theorem fiberCofactor_nonneg {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    0 ≤ (star v ⬝ᵥ (fiberCofactor w a z *ᵥ v)).re :=
  (OAI.Analysis.Calculus.Quaternion.indexed_complexify_posSemidef_iff _ (fiberCofactor_isHermitian w a z)).mp
    (fiberCofactor_posSemidef w a z hY) v

theorem fiberCofactor_image_in_kernel {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    fiberHessian w a z *ᵥ (fiberCofactor w a z *ᵥ v) = 0 :=
  OAI.Analysis.Calculus.Quaternion.indexedCofactor_image_in_kernel _ (fiberHessian_isHermitian w a z hY)
    (fiberHessian_mooreDet_zero w a z hY) v

theorem fiberCofactor_tangent_phi {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (ha : a ≠ 0) (hY : z none ≠ 0) (v : Index d → Quaternion ℝ) :
    (∑ b, complexK (phaseRow (ratio z) b) * (fiberCofactor w a z *ᵥ v) b) = 0 :=
  fiberHessian_kernel_tangent_phi w a z _ ha hY (fiberCofactor_image_in_kernel w a z hY v)

theorem fiberCofactor_divergence_zero {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ (fiberCofactor w a) z
      (OAI.Analysis.Calculus.Quaternion.imaginaryDirection p.1 p.2)) b = 0 := by
  exact OAI.Analysis.Calculus.Quaternion.indexedCofactor_directionalHessian_divergence OAI.Analysis.Calculus.Quaternion.threeSlots
    (fun p => OAI.Analysis.Calculus.Quaternion.imaginaryDirection p.1 p.2)
    ((contDiffAt_fiberDefining w a z hY).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) b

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
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CurrentIntegral
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Bochner averaging preserves the actual current's algebraic constraints. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open _root_.MeasureTheory OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder Topology

variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

attribute [local instance] OAI.Analysis.Calculus.Quaternion.instNormedAddCommGroupMatrixQ
attribute [local instance] OAI.Analysis.Calculus.Quaternion.instNormedSpaceRealMatrixQ
attribute [local instance] OAI.Analysis.Calculus.Quaternion.instContinuousSMulRealMatrixQ
attribute [local instance] OAI.Analysis.Calculus.Quaternion.instContinuousENormMatrixQ
theorem integral_current_isHermitian {μ : Measure α} {A : α → Matrix ι ι Q}
    (hA : Integrable A μ) (hH : ∀ᵐ x ∂μ, (A x).IsHermitian) :
    (∫ x, A x ∂μ).IsHermitian := by
  change currentStarCLM (∫ x, A x ∂μ) = ∫ x, A x ∂μ
  have hc : currentStarCLM (∫ x, A x ∂μ) = ∫ x, currentStarCLM (A x) ∂μ := by
    simpa only using! (currentStarCLM.integral_comp_comm hA).symm
  rw [hc]
  exact integral_congr_ae hH

theorem integral_current_row_zero {μ : Measure α} {A : α → Matrix ι ι Q}
    (hA : Integrable A μ) (r v : ι → Q)
    (hzero : ∀ᵐ x ∂μ, r ⬝ᵥ (A x *ᵥ v) = 0) :
    r ⬝ᵥ ((∫ x, A x ∂μ) *ᵥ v) = 0 := by
  change currentRowCLM r v (∫ x, A x ∂μ) = 0
  have hc : currentRowCLM r v (∫ x, A x ∂μ) = ∫ x, currentRowCLM r v (A x) ∂μ := by
    simpa only using! ((currentRowCLM r v).integral_comp_comm hA).symm
  rw [hc]
  simpa using! integral_congr_ae hzero

theorem integral_current_quadratic_nonneg {μ : Measure α} {A : α → Matrix ι ι Q}
    (hA : Integrable A μ) (v : ι → Q)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ (star v ⬝ᵥ (A x *ᵥ v)).re) :
    0 ≤ (star v ⬝ᵥ ((∫ x, A x ∂μ) *ᵥ v)).re := by
  change 0 ≤ currentQuadraticCLM v (∫ x, A x ∂μ)
  have hc : currentQuadraticCLM v (∫ x, A x ∂μ) = ∫ x, currentQuadraticCLM v (A x) ∂μ := by
    simpa only using! ((currentQuadraticCLM v).integral_comp_comm hA).symm
  rw [hc]
  exact integral_nonneg_of_ae hpos

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Regularized
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The cutoff, spatially averaged, strictly positive regularized current. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix Matrix.Norms.Elementwise ComplexOrder

variable {d : ℕ} {ι α : Type*} [Fintype ι] [MeasurableSpace α]

attribute [local instance] OAI.Analysis.Calculus.Current.instContinuousENormMatrixIndexQuaternionReal
theorem averagedWaveCurrent_isHermitian (μ : Measure α) (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    (averagedWaveCurrent μ shift κ cR cI v x z).IsHermitian :=
  OAI.Analysis.Calculus.Quaternion.integral_current_isHermitian hA (Filter.Eventually.of_forall fun _ => waveCurrent_isHermitian ..)

theorem averagedWaveCurrent_nonneg (μ : Measure α) (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    0 ≤ (star ξ ⬝ᵥ (averagedWaveCurrent μ shift κ cR cI v x z *ᵥ ξ)).re :=
  OAI.Analysis.Calculus.Quaternion.integral_current_quadratic_nonneg hA ξ
    (Filter.Eventually.of_forall fun _ => waveCurrent_quadratic_nonneg ..)

theorem averagedWaveCurrent_tangent (μ : Measure α) (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    (∑ b, complexK (phaseRow (ratio z) b) *
      (averagedWaveCurrent μ shift κ cR cI v x z *ᵥ ξ) b) = 0 :=
  OAI.Analysis.Calculus.Quaternion.integral_current_row_zero hA _ ξ
    (Filter.Eventually.of_forall fun _ => waveCurrent_image_tangent ..)

theorem regularizedCurrent_isHermitian (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    (regularizedCurrent μ shift h a κ cR cI v x z).IsHermitian := by
  apply Matrix.IsHermitian.add
  · exact cutoffCurrent_isHermitian _ _ _ _ _
      (averagedWaveCurrent_isHermitian μ shift κ cR cI v x z hA)
  · apply Matrix.ext
    intro i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Quaternion.star_smul,
      (fiberCofactor_isHermitian (1 / 10) a z).apply]

theorem regularizedCurrent_nonneg (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hh : 0 ≤ h) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    0 ≤ (star ξ ⬝ᵥ (regularizedCurrent μ shift h a κ cR cI v x z *ᵥ ξ)).re := by
  simp only [regularizedCurrent, Matrix.add_mulVec, dotProduct_add, Quaternion.re_add,
    Matrix.smul_mulVec, dotProduct_smul, Quaternion.re_smul, smul_eq_mul]
  exact add_nonneg
    (cutoffCurrent_quadratic_nonneg _ _ _ _ _ (phaseCutoff_nonneg _)
      (averagedWaveCurrent_nonneg μ shift κ cR cI v x z hA) ξ)
    (mul_nonneg (pow_nonneg hh _) (fiberCofactor_nonneg _ a z hY ξ))

theorem regularizedCurrent_tangent (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    (∑ b, complexK (phaseRow (ratio z) b) *
      (regularizedCurrent μ shift h a κ cR cI v x z *ᵥ ξ) b) = 0 := by
  simp only [regularizedCurrent, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, mul_add, mul_smul_comm, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [cutoffCurrent_image_tangent _ _ _ _ _
    (averagedWaveCurrent_tangent μ shift κ cR cI v x z hA),
    fiberCofactor_tangent_phi _ a z ha hY ξ, smul_zero, add_zero]

theorem regularizedCurrent_posSemidef (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (hh : 0 ≤ h) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    (OAI.LinearAlgebra.Moore.complexify (regularizedCurrent μ shift h a κ cR cI v x z)).PosSemidef :=
  (OAI.Analysis.Calculus.Quaternion.indexed_complexify_posSemidef_iff _
    (regularizedCurrent_isHermitian μ shift h a κ cR cI v x z hA)).mpr
      (regularizedCurrent_nonneg μ shift h a κ cR cI v x z hh hY hA)

theorem regularizedCurrent_background_mulVec (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ)
    (ξ : Index d → Quaternion ℝ) :
    backgroundHessian z *ᵥ (regularizedCurrent μ shift h a κ cR cI v x z *ᵥ ξ) = 0 := by
  rw [backgroundHessian_formula z hY, Matrix.smul_mulVec]
  have hzero : OAI.Analysis.Calculus.Quaternion.outer (fun b => complexK (star (phaseRow (ratio z) b))) *ᵥ
      (regularizedCurrent μ shift h a κ cR cI v x z *ᵥ ξ) = 0 := by
    funext b
    rw [OAI.Analysis.Calculus.Quaternion.outer_mulVec]
    simp only [← complexK_star, star_star,
      regularizedCurrent_tangent μ shift h a κ cR cI v x z ha hY hA ξ,
      mul_zero, Pi.zero_apply]
  rw [hzero, smul_zero]

theorem regularizedCurrent_background_mul (μ : Measure α) (shift : α → Index d → ℝ)
    (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : Index d → ℝ) (z : Index d → ℂ) (ha : a ≠ 0) (hY : z none ≠ 0)
    (hA : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ) :
    backgroundHessian z * regularizedCurrent μ shift h a κ cR cI v x z = 0 := by
  apply Matrix.ext
  intro i j
  have hh := regularizedCurrent_background_mulVec μ shift h a κ cR cI v x z ha hY hA
    (Pi.single j 1)
  rw [Matrix.mulVec_mulVec] at hh
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, Matrix.zero_apply]
    using congrFun hh i

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Quaternion_CompactAverage
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Differentiation of averages over a compact parameter space. -/

noncomputable section
namespace OAI.Analysis.Calculus.Quaternion

open _root_.MeasureTheory
open scoped Topology

variable {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α]
  {μ : Measure α} [IsFiniteMeasure μ]

theorem integral_fderiv_linear_zero_compact {O : Set E} (ho : IsOpen O)
    (A : E → α → F) {x : E} (hx : x ∈ O)
    (hA : ContinuousOn (Function.uncurry A) (O ×ˢ Set.univ))
    (hDf : ContinuousOn (fun p : E × α => fderiv ℝ (fun y => A y p.2) p.1)
      (O ×ˢ Set.univ))
    (hD : ∀ y ∈ O, ∀ t, DifferentiableAt ℝ (fun z => A z t) y)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (L : (E →L[ℝ] F) →L[ℝ] Z)
    (hzero : ∀ᵐ t ∂μ, L (fderiv ℝ (fun y => A y t) x) = 0) :
    L (fderiv ℝ (fun y => ∫ t, A y t ∂μ) x) = 0 := by
  have hDiff := hasFDerivAt_integral_compact ho A hx hA hDf hD (μ := μ)
  have hDc : Continuous (fun t => fderiv ℝ (fun y => A y t) x) :=
    continuous_section_of_continuousOn (fun y t => fderiv ℝ (fun z => A z t) y) hDf hx
  have hDi : Integrable (fun t => fderiv ℝ (fun y => A y t) x) μ := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      hDc.continuousOn.integrableOn_compact (μ := μ) isCompact_univ
  rw [hDiff.fderiv, ← L.integral_comp_comm hDi]
  simpa using integral_congr_ae hzero

end OAI.Analysis.Calculus.Quaternion
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_AverageCompact
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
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

theorem waveField_divergence_zero (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (waveField κ cR cI v) q (currentDirection p)) b = 0 := by
  have hd := (contDiffAt_waveField κ cR cI v q hq).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  change OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
    (fun p => fderiv ℝ (fun y : CurrentSpace d => waveCurrent κ cR cI v y.1 y.2)
      (q.1, q.2) (currentDirection p)) b = 0
  simp_rw [fderiv_currentDirection hd]
  exact waveCurrent_strongDivergence κ cR cI v q.1 q.2 hq b

theorem shiftedWave_mem (shift : α → Index d → ℝ) (q : CurrentSpace d) (t : α)
    (hq : q ∈ currentNonzeroDomain d) : q + (shift t, 0) ∈ currentNonzeroDomain d := by
  simpa [currentNonzeroDomain] using hq

theorem hasFDerivAt_shiftedWave (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d) (t : α)
    (hq : q ∈ currentNonzeroDomain d) :
    HasFDerivAt (fun y => shiftedWave shift κ cR cI v y t)
      (fderiv ℝ (waveField κ cR cI v) (q + (shift t, 0))) q := by
  have hf := (contDiffAt_waveField κ cR cI v _ (shiftedWave_mem shift q t hq)).differentiableAt
    (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  simpa only [ContinuousLinearMap.comp_id] using!
    hf.hasFDerivAt.comp q ((hasFDerivAt_id q).add_const (shift t, 0))

theorem fderiv_shiftedWave (shift : α → Index d → ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d) (t : α)
    (hq : q ∈ currentNonzeroDomain d) :
    fderiv ℝ (fun y => shiftedWave shift κ cR cI v y t) q =
      fderiv ℝ (waveField κ cR cI v) (q + (shift t, 0)) := by
  simpa only using! (hasFDerivAt_shiftedWave shift κ cR cI v q t hq).fderiv

section Compact
variable [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]

attribute [local instance] OAI.Analysis.Calculus.Current.instContinuousENormMatrixIndexQuaternionReal_1
omit [CompactSpace α] [T2Space α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
theorem continuousOn_shiftedWave (shift : α → Index d → ℝ) (hshift : Continuous shift)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContinuousOn (Function.uncurry (shiftedWave shift κ cR cI v))
      (currentNonzeroDomain d ×ˢ Set.univ) := by
  exact (contDiffOn_waveField κ cR cI v).continuousOn.comp
    (continuous_fst.add ((hshift.comp continuous_snd).prodMk continuous_const)).continuousOn
    (fun p hp => shiftedWave_mem shift p.1 p.2 hp.1)

omit [CompactSpace α] [T2Space α] [SecondCountableTopology α] [MeasurableSpace α] [BorelSpace α] in
theorem continuousOn_fderiv_shiftedWave (shift : α → Index d → ℝ) (hshift : Continuous shift)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) :
    ContinuousOn (fun p : CurrentSpace d × α =>
      fderiv ℝ (fun y => shiftedWave shift κ cR cI v y p.2) p.1)
      (currentNonzeroDomain d ×ˢ Set.univ) := by
  have hc : ContinuousOn (fun p : CurrentSpace d × α =>
      fderiv ℝ (waveField κ cR cI v) (p.1 + (shift p.2, 0)))
      (currentNonzeroDomain d ×ˢ Set.univ) :=
    ((contDiffOn_waveField κ cR cI v).continuousOn_fderiv_of_isOpen
    isOpen_currentNonzeroDomain (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp
      (continuous_fst.add ((hshift.comp continuous_snd).prodMk continuous_const)).continuousOn
        (fun p hp => shiftedWave_mem shift p.1 p.2 hp.1)
  apply hc.congr
  intro p hp
  exact fderiv_shiftedWave shift κ cR cI v p.1 p.2 hp.1

theorem integrable_shiftedWave (shift : α → Index d → ℝ) (hshift : Continuous shift)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) : Integrable (shiftedWave shift κ cR cI v q) μ := by
  have hc := OAI.Analysis.Calculus.Quaternion.continuous_section_of_continuousOn _ (continuousOn_shiftedWave shift hshift κ cR cI v) hq
  simpa only [IntegrableOn, Measure.restrict_univ] using!
    hc.continuousOn.integrableOn_compact (μ := μ) isCompact_univ

theorem integrable_waveCurrent_translate (shift : α → Index d → ℝ) (hshift : Continuous shift)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : Index d → ℝ) (z : Index d → ℂ)
    (hY : z none ≠ 0) : Integrable (fun t => waveCurrent κ cR cI v (x + shift t) z) μ := by
  have hh := integrable_shiftedWave μ shift hshift κ cR cI v (x, z) hY
  have he : shiftedWave shift κ cR cI v (x, z) =
      (fun t => waveCurrent κ cR cI v (x + shift t) z) := by
    funext t
    simp [shiftedWave, waveField]
  rw [he] at hh
  exact hh

theorem differentiableAt_averagedWaveCurrent (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) :
    DifferentiableAt ℝ (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2) q := by
  have hd := OAI.Analysis.Calculus.Quaternion.hasFDerivAt_integral_compact isOpen_currentNonzeroDomain
    (shiftedWave shift κ cR cI v) hq
    (continuousOn_shiftedWave shift hshift κ cR cI v)
    (continuousOn_fderiv_shiftedWave shift hshift κ cR cI v)
    (fun y hy t => (hasFDerivAt_shiftedWave shift κ cR cI v y t hy).differentiableAt)
    (μ := μ)
  simpa only [shiftedWave, waveField, averagedWaveCurrent, Prod.fst_add, Prod.snd_add,
    add_zero] using! hd.differentiableAt

theorem averagedWaveCurrent_divergence_zero (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p =>
      fderiv ℝ (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2)
        q (currentDirection p)) b = 0 := by
  have hz : ∀ᵐ t ∂μ, OAI.Analysis.Calculus.Quaternion.currentDivergenceCLM OAI.Analysis.Calculus.Quaternion.threeSlots (currentDirection (d := d)) b
      (fderiv ℝ (fun y => shiftedWave shift κ cR cI v y t) q) = 0 := by
    apply Filter.Eventually.of_forall
    intro t
    rw [fderiv_shiftedWave shift κ cR cI v q t hq]
    exact waveField_divergence_zero κ cR cI v _ (shiftedWave_mem shift q t hq) b
  have hc := OAI.Analysis.Calculus.Quaternion.integral_fderiv_linear_zero_compact isOpen_currentNonzeroDomain
    (shiftedWave shift κ cR cI v) hq
    (continuousOn_shiftedWave shift hshift κ cR cI v)
    (continuousOn_fderiv_shiftedWave shift hshift κ cR cI v)
    (fun y hy t => (hasFDerivAt_shiftedWave shift κ cR cI v y t hy).differentiableAt)
    (OAI.Analysis.Calculus.Quaternion.currentDivergenceCLM OAI.Analysis.Calculus.Quaternion.threeSlots (currentDirection (d := d)) b) hz
  have he : (fun y => ∫ t, shiftedWave shift κ cR cI v y t ∂μ) =
      (fun y : CurrentSpace d => averagedWaveCurrent μ shift κ cR cI v y.1 y.2) := by
    funext y
    simp only [shiftedWave, waveField, averagedWaveCurrent, Prod.fst_add, Prod.snd_add, add_zero]
  rw [he] at hc
  exact hc

end Compact
end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_RegularizedDivergence
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Conservation of the actual compactly averaged, cut off, regularized current. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.Calculus.Current

open _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise Topology ContDiff

private theorem fderiv_snd_value {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (q : E × F) (hf : DifferentiableAt ℝ f q.2) :
    fderiv ℝ (fun y : E × F => f y.2) q =
      (fderiv ℝ f q.2).comp (ContinuousLinearMap.snd ℝ E F) := by
  simpa only using! (hf.hasFDerivAt.comp q (ContinuousLinearMap.snd ℝ E F).hasFDerivAt).fderiv

private theorem fderiv_add_smul_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {q : E} (hf : DifferentiableAt ℝ f q)
    (hg : DifferentiableAt ℝ g q) (c : ℝ) (v : E) :
    fderiv ℝ (fun y => f y + c • g y) q v =
      fderiv ℝ f q v + c • fderiv ℝ g q v := by
  simpa only [add_apply, smul_apply] using!
    congrArg (fun L => L v) (hf.hasFDerivAt.add (hg.hasFDerivAt.const_smul c)).fderiv

variable {d : ℕ} {ι α : Type*} [Fintype ι]

attribute [local instance] OAI.Analysis.Calculus.Current.instNormedAddCommGroupMatrixIndexQ
attribute [local instance] OAI.Analysis.Calculus.Current.instNormedSpaceRealMatrixIndexQ
local instance instContinuousSMulRealMatrixIndexQ_r7f49c2_1 : ContinuousSMul ℝ (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (ContinuousSMul ℝ (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))
local instance instContinuousConstSMulRealMatrixIndexQ_r7f49c2_1 : ContinuousConstSMul ℝ (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (ContinuousConstSMul ℝ (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))
theorem differentiableAt_cutoffCurrent (g : ℂ → ℝ) (a : ℝ)
    (A : (Index d → ℝ) → (Index d → ℂ) → Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q)
    (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d)
    (hg : DifferentiableAt ℝ g (phi q.2 / (a : ℂ)))
    (hA : DifferentiableAt ℝ (fun y : CurrentSpace d => A y.1 y.2) q) :
    DifferentiableAt ℝ (fun y : CurrentSpace d => cutoffCurrent g a A y.1 y.2) q := by
  have hφ := (differentiableAt_phi q.2 hq).restrictScalars ℝ
  have hscale : DifferentiableAt ℝ (fun z : ℂ => z / (a : ℂ)) (phi q.2) := by fun_prop
  have hgs : DifferentiableAt ℝ (fun z : Index d → ℂ => g (phi z / (a : ℂ))) q.2 :=
    hg.comp q.2 (hscale.comp q.2 hφ)
  exact (hgs.comp q differentiableAt_snd).smul hA

theorem differentiableAt_fiberCofactor_field (w a : ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) :
    DifferentiableAt ℝ (fun y : CurrentSpace d => fiberCofactor w a y.2) q :=
  ((contDiffAt_fiberCofactor w a q.2 hq).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp q
    differentiableAt_snd

theorem fiberCofactor_field_divergence_zero (w a : ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p =>
      fderiv ℝ (fun y : CurrentSpace d => fiberCofactor w a y.2) q
        (currentDirection p)) b = 0 := by
  have hC := (contDiffAt_fiberCofactor w a q.2 hq).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  change DifferentiableAt ℝ (fun z : Index d → ℂ =>
    (fiberCofactor w a z : Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q.2 at hC
  have hF : fderiv ℝ (fun y : CurrentSpace d => fiberCofactor w a y.2) q =
      (fderiv ℝ (fiberCofactor w a) q.2).comp
        (ContinuousLinearMap.snd ℝ (Index d → ℝ) (Index d → ℂ)) := by
    simpa only using! fderiv_snd_value q hC
  simp only [hF, ContinuousLinearMap.comp_apply]
  change OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p =>
    fderiv ℝ (fiberCofactor w a) q.2 ((currentDirection p).2)) b = 0
  simp only [currentDirection_snd]
  exact fiberCofactor_divergence_zero w a q.2 hq b

section Compact
attribute [local instance] OAI.Analysis.Calculus.Current.instNormedAddCommGroupMatrixIndexQ
attribute [local instance] OAI.Analysis.Calculus.Current.instNormedSpaceRealMatrixIndexQ
local instance instContinuousSMulRealMatrixIndexQ_r7f49c2_2 : ContinuousSMul ℝ (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (ContinuousSMul ℝ (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))
local instance instContinuousConstSMulRealMatrixIndexQ_r7f49c2_2 : ContinuousConstSMul ℝ (Matrix (Index d) (Index d) OAI.Analysis.Calculus.Quaternion.Q) :=
  inferInstanceAs (ContinuousConstSMul ℝ (Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q))
variable [TopologicalSpace α] [CompactSpace α] [T2Space α] [SecondCountableTopology α]
  [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]

theorem cutoff_averagedWaveCurrent_divergence_zero (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (g : ℂ → ℝ) (a : ℝ)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (q : CurrentSpace d)
    (hq : q ∈ currentNonzeroDomain d)
    (hg : DifferentiableAt ℝ g (phi q.2 / (a : ℂ))) (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ
      (fun y : CurrentSpace d =>
        cutoffCurrent g a (averagedWaveCurrent μ shift κ cR cI v) y.1 y.2) q
      (currentDirection p)) b = 0 := by
  have hA := differentiableAt_averagedWaveCurrent μ shift hshift κ cR cI v q hq
  have hcut := differentiableAt_cutoffCurrent g a _ q hq hg hA
  have hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (threeSlotMatrixDerivative (averagedWaveCurrent μ shift κ cR cI v) q.1 q.2) b = 0 := by
    intro j
    simpa only [fderiv_currentDirection hA] using
      averagedWaveCurrent_divergence_zero μ shift hshift κ cR cI v q hq j
  have htan : ∀ b, ∑ c, complexK (phaseRow (ratio q.2) c) *
      averagedWaveCurrent μ shift κ cR cI v q.1 q.2 c b = 0 := by
    intro j
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using
      averagedWaveCurrent_tangent μ shift κ cR cI v q.1 q.2
        (integrable_waveCurrent_translate μ shift hshift κ cR cI v q.1 q.2 hq)
        (Pi.single j 1)
  simpa only [fderiv_currentDirection hcut] using
    cutoffCurrent_divergence_zero g a hq hg hA htan hdiv b

/-- The divergence vanishes for the defined regularized current, with no
    conservation, tangency, or differentiation-under-integral premise. -/
theorem regularizedCurrent_divergence_zero (shift : α → Index d → ℝ)
    (hshift : Continuous shift) (h a : ℝ) (κ cR cI : ι → ℝ)
    (v : ι → Fin d → ℝ) (q : CurrentSpace d) (hq : q ∈ currentNonzeroDomain d)
    (b : Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2) q
      (currentDirection p)) b = 0 := by
  have hA := differentiableAt_averagedWaveCurrent μ shift hshift κ cR cI v q hq
  have hg := phaseCutoff_contDiff.differentiable (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (phi q.2 / (a : ℂ))
  have hcut := differentiableAt_cutoffCurrent phaseCutoff a _ q hq hg hA
  have hC := differentiableAt_fiberCofactor_field (1 / 10) a q hq
  change DifferentiableAt ℝ (fun y : CurrentSpace d =>
    (fiberCofactor (1 / 10) a y.2 : Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q at hC
  change DifferentiableAt ℝ (fun y : CurrentSpace d =>
    (cutoffCurrent phaseCutoff a (averagedWaveCurrent μ shift κ cR cI v) y.1 y.2 :
      Index d → Index d → OAI.Analysis.Calculus.Quaternion.Q)) q at hcut
  have hF (p : Index d × Fin 3) : fderiv ℝ
      (fun y : CurrentSpace d => regularizedCurrent μ shift h a κ cR cI v y.1 y.2) q
        (currentDirection p) =
      fderiv ℝ (fun y : CurrentSpace d => cutoffCurrent phaseCutoff a
        (averagedWaveCurrent μ shift κ cR cI v) y.1 y.2) q (currentDirection p) +
      h ^ (50 * (d + 1)) • fderiv ℝ
        (fun y : CurrentSpace d => fiberCofactor (1 / 10) a y.2) q (currentDirection p) := by
    simpa only using! fderiv_add_smul_value hcut hC (h ^ (50 * (d + 1))) (currentDirection p)
  simp only [hF, OAI.Analysis.Calculus.Quaternion.strongDivergence_add, OAI.Analysis.Calculus.Quaternion.strongDivergence_smul,
    cutoff_averagedWaveCurrent_divergence_zero μ shift hshift phaseCutoff a κ cR cI v q hq hg b,
    fiberCofactor_field_divergence_zero (1 / 10) a q hq b, smul_zero, add_zero]

end Compact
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
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Fiber
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The fixed physical imaginary-time fiber, with `Z=(Y+S₁)/√2`. -/

noncomputable section
namespace OAI.Analysis.Calculus.Current

theorem physicalFiberDefining_regular_boundary {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hr : physicalFiberDefining (1 / 10) a τ q = 0) :
    fderiv ℝ (physicalFiberDefining (1 / 10) a τ) q ≠ 0 := by
  have hd := fderiv_physicalFiberDefining_radial (1 / 10) a τ q hY
    (fiberDenominator_ne_zero_on_fiber a (physicalEmbedding τ q) hr.le)
  intro hz
  rw [hz, zero_apply, hr] at hd
  norm_num at hd

end OAI.Analysis.Calculus.Current
end
end

section
-- module Solutions.OAIQ538LS.Calculus_Current_Physical_Inverse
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

theorem isCompact_fiberParameterBall (d : ℕ) : IsCompact (fiberParameterBall d) := by
  have hp : Continuous (fun u : Option (Fin d) → ℂ => ∑ i, ‖u i‖ ^ 2) := by fun_prop
  have hc : IsClosed (fiberParameterBall d) := isClosed_le hp continuous_const
  apply (isCompact_closedBall (0 : Option (Fin d) → ℂ) 1).of_isClosed_subset hc
  intro u hu
  simp only [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  exact fun i => (fiberParameterBall_coordinate hu i).trans (by norm_num)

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
-- module Solutions.OAIQ538LS.Moore_Square
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.Moore_Blocks
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Normal/spatial block algebra for the signed quaternionic determinant. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder

theorem complexify_one_generic {I : Type*} [DecidableEq I] :
    complexify (1 : Matrix I I (Quaternion ℝ)) = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i = j
  · subst j
    simp [complexify, Matrix.one_apply, quaternionMatrix_one]
  · simp [complexify, hij, quaternionMatrix_zero]

theorem normalBlock_mul {n : ℕ}
    (A E : Matrix Unit Unit (Quaternion ℝ))
    (B F : Matrix Unit (Fin n) (Quaternion ℝ))
    (C G : Matrix (Fin n) Unit (Quaternion ℝ))
    (D H : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    normalBlock A B C D * normalBlock E F G H =
      normalBlock (A * E + B * G) (A * F + B * H)
        (C * E + D * G) (C * F + D * H) := by
  unfold normalBlock
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]

theorem normalBlock_star {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (normalBlock A B C D)ᴴ = normalBlock Aᴴ Cᴴ Bᴴ Dᴴ := by
  simp only [normalBlock, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose]

theorem complexify_normalBlock {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    complexify (normalBlock A B C D) =
      (Matrix.fromBlocks (complexify A) (complexify B) (complexify C) (complexify D)).submatrix
        (complexNormalSplit n) (complexNormalSplit n) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;> rfl

theorem complexify_normalBlock_det {n : ℕ}
    (A : Matrix Unit Unit (Quaternion ℝ))
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (C : Matrix (Fin n) Unit (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify (normalBlock A B C D)).det =
      (Matrix.fromBlocks (complexify A) (complexify B) (complexify C) (complexify D)).det := by
  rw [complexify_normalBlock, Matrix.det_submatrix_equiv_self]

theorem complexify_normalBlock_upper_det {n : ℕ}
    (B : Matrix Unit (Fin n) (Quaternion ℝ)) :
    (complexify (normalBlock (1 : Matrix Unit Unit (Quaternion ℝ)) B 0
      (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)))).det = 1 := by
  rw [complexify_normalBlock_det, complexify_one_generic, complexify_one_generic,
    complexify_zero, Matrix.det_fromBlocks_zero₂₁]
  simp

theorem normalDiagonal_isHermitian {n : ℕ} (s : ℝ)
    {D : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hD : D.IsHermitian) :
    (normalDiagonal s D).IsHermitian := by
  rw [Matrix.IsHermitian, normalDiagonal, normalBlock_star]
  simp only [quaternionMatrix_conjTranspose_real_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero]
  rw [hD]

theorem normalDiagonal_quaternionForm {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (z : Fin (n + 1) → Quaternion ℝ) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (normalDiagonal s D) z).re =
      s * Quaternion.normSq (z 0) + (OAI.Analysis.PDE.Dirichlet.quaternionForm D (fun i ↦ z i.succ)).re := by
  have h : OAI.Analysis.PDE.Dirichlet.quaternionForm (normalDiagonal s D) z =
      star (z 0) * (s • (1 : Quaternion ℝ)) * z 0 +
        OAI.Analysis.PDE.Dirichlet.quaternionForm D (fun i ↦ z i.succ) := by
    simp [OAI.Analysis.PDE.Dirichlet.quaternionForm, Fin.sum_univ_succ, normalDiagonal]
  rw [h]
  change (star (z 0) * (s • (1 : Quaternion ℝ)) * z 0).re + _ = _
  congr 1
  simp [Quaternion.star_mul_self]

theorem complexify_normalDiagonal_posDef {n : ℕ} {s : ℝ}
    (hs : 0 < s) (D : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) : (complexify (normalDiagonal s D)).PosDef := by
  have hDH := isHermitian_of_complexify hD.isHermitian
  apply (complexify_posDef_iff (normalDiagonal_isHermitian s hDH)).mpr
  intro z hz
  rw [normalDiagonal_quaternionForm]
  have hn : 0 ≤ s * Quaternion.normSq (z 0) := mul_nonneg hs.le Quaternion.normSq_nonneg
  have ht := (complexify_posSemidef_iff hDH).mp hD.posSemidef (fun i ↦ z i.succ)
  by_cases htail : (fun i : Fin n ↦ z i.succ) = 0
  · have hz0 : z 0 ≠ 0 := by
      intro he
      apply hz
      funext i
      refine Fin.cases he (fun j ↦ ?_) i
      exact congrFun htail j
    have hp : 0 < Quaternion.normSq (z 0) :=
      lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_ne_zero.mpr hz0))
    exact add_pos_of_pos_of_nonneg (mul_pos hs hp) ht
  · exact add_pos_of_nonneg_of_pos hn ((complexify_posDef_iff hDH).mp hD _ htail)

theorem complexify_normalDiagonal_one_det {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    (complexify (normalDiagonal 1 D)).det = (complexify D).det := by
  unfold normalDiagonal
  rw [one_smul, complexify_normalBlock_det, complexify_one_generic,
    complexify_zero, complexify_zero, Matrix.det_fromBlocks_zero₂₁]
  simp

theorem mooreDet_normalDiagonal_one {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef) :
    mooreDet (n + 1) (normalDiagonal 1 D) = mooreDet n D := by
  have hp := complexify_normalDiagonal_posDef (by norm_num : (0 : ℝ) < 1) D hD
  have hsq := mooreDet_sq_eq_complexify_det_of_posDef (normalDiagonal 1 D) hp
  rw [complexify_normalDiagonal_one_det] at hsq
  have hsqD := mooreDet_sq_eq_complexify_det_of_posDef D hD
  have ha := mooreDet_pos_of_complexify_posDef (normalDiagonal 1 D) hp
  have hb := mooreDet_pos_of_complexify_posDef D hD
  nlinarith

theorem normalDiagonal_add_coordinate {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    normalDiagonal s D = normalDiagonal 0 D + s • coordinateProjector (n + 1) 0 := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [normalDiagonal, coordinateProjector]

theorem mooreDet_normalDiagonal_zero {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : D.IsHermitian) :
    mooreDet (n + 1) (normalDiagonal 0 D) = 0 := by
  apply mooreDet_zero_of_normalized_kernel (n + 1) (normalDiagonal 0 D)
    (normalDiagonal_isHermitian 0 hD) (Pi.single 0 1) 0 (by simp)
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, normalDiagonal]

/-- Signed block factorization: the normal scalar is not assumed positive. -/
theorem mooreDet_normalDiagonal {n : ℕ} (s : ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef) :
    mooreDet (n + 1) (normalDiagonal s D) = s * mooreDet n D := by
  have h0 := mooreDet_normalDiagonal_zero D (isHermitian_of_complexify hD.isHermitian)
  have h1 : normalDiagonal 0 D + coordinateProjector (n + 1) 0 = normalDiagonal 1 D := by
    simpa using (normalDiagonal_add_coordinate 1 D).symm
  rw [normalDiagonal_add_coordinate, mooreDet_add_coordinate, h0, h1,
    mooreDet_normalDiagonal_one D hD]
  ring

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Normal
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Vanishing of the normal cofactor from a singular tangential restriction.
The full Hermitian matrix is allowed to be indefinite. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

theorem mulVec_right_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (v : Fin n → Quaternion ℝ) (q : Quaternion ℝ) :
    A *ᵥ (fun i ↦ v i * q) = fun i ↦ (A *ᵥ v) i * q := by
  funext i
  simp only [Matrix.mulVec, dotProduct, mul_assoc, Finset.sum_mul]

theorem dotProduct_right_mul {n : ℕ} (u v : Fin n → Quaternion ℝ)
    (q : Quaternion ℝ) :
    u ⬝ᵥ (fun i ↦ v i * q) = (u ⬝ᵥ v) * q := by
  simp only [dotProduct, Finset.sum_mul, mul_assoc]

theorem outer_mulVec_orthogonal {n : ℕ} (ν v : Fin n → Quaternion ℝ)
    (hv : star ν ⬝ᵥ v = 0) : OAI.Analysis.Calculus.Quaternion.outer ν *ᵥ v = 0 := by
  funext i
  change (∑ j, (ν i * star (ν j)) * v j) = 0
  simp only [mul_assoc, ← Finset.mul_sum]
  change ν i * (star ν ⬝ᵥ v) = 0
  rw [hv, mul_zero]

theorem mooreCofactor_normal_zero_of_kernel {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian)
    (ν v : Fin n → Quaternion ℝ) (hv : v ≠ 0)
    (hAv : A *ᵥ v = 0) (horth : star ν ⬝ᵥ v = 0) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (mooreCofactor n A) ν).re = 0 := by
  have hzero (t : ℝ) : mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer ν) = 0 := by
    apply mooreDet_zero_of_kernel n _ _ v _ hv
    · change (A + t • OAI.Analysis.Calculus.Quaternion.outer ν)ᴴ = A + t • OAI.Analysis.Calculus.Quaternion.outer ν
      rw [Matrix.conjTranspose_add, quaternionMatrix_conjTranspose_real_smul,
        hA, OAI.Analysis.Calculus.Quaternion.outer_isHermitian]
    · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hAv,
        outer_mulVec_orthogonal ν v horth, smul_zero, add_zero]
  have hd := hasDerivAt_mooreDet_affine A (OAI.Analysis.Calculus.Quaternion.outer ν) 0
  have hc : HasDerivAt (fun t : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer ν)) 0 0 := by
    simpa only [hzero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have he := hd.unique hc
  simp only [zero_smul, add_zero] at he
  rw [← mooreCofactor_pairing n A (OAI.Analysis.Calculus.Quaternion.outer ν) (OAI.Analysis.Calculus.Quaternion.outer_isHermitian ν),
    realTrace_mul_outer] at he
  exact he

/-- If the restriction of `A` to the normal orthogonal complement has a
nonzero null vector, its normal cofactor vanishes. No positivity is needed. -/
theorem mooreCofactor_normal_zero_of_tangential_kernel {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian)
    (ν v : Fin n → Quaternion ℝ) (hv : v ≠ 0)
    (horth : star ν ⬝ᵥ v = 0) (q : Quaternion ℝ)
    (hAv : A *ᵥ v = fun i ↦ ν i * q) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (mooreCofactor n A) ν).re = 0 := by
  by_cases hq : q = 0
  · apply mooreCofactor_normal_zero_of_kernel A hA ν v hv _ horth
    simpa only [hq, mul_zero, Pi.zero_def] using hAv
  · have hCV : (fun i ↦ (mooreCofactor n A *ᵥ ν) i * q) = mooreDet n A • v := by
      rw [← mulVec_right_mul, ← hAv, Matrix.mulVec_mulVec, mooreCofactor_mul A hA]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
    have hd := congrArg (fun w ↦ star ν ⬝ᵥ w) hCV
    rw [dotProduct_right_mul] at hd
    have hr : star ν ⬝ᵥ (mooreDet n A • v) = 0 := by
      change (∑ i, star (ν i) * (mooreDet n A • v i)) = 0
      simp only [mul_smul_comm, ← Finset.smul_sum]
      change mooreDet n A • (star ν ⬝ᵥ v) = 0
      rw [horth, smul_zero]
    rw [hr, ← quaternionForm_eq_dotProduct] at hd
    have hz := (mul_eq_zero.mp hd).resolve_right hq
    rw [hz]
    rfl

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_OuterPencil
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The arbitrary-rank-one determinant segment and its exact energy integral. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.Calculus.Quaternion
open scoped MatrixOrder ComplexOrder

theorem mooreDet_outer_zero (n : ℕ) (v : Fin (n + 2) → Quaternion ℝ) :
    mooreDet (n + 2) (OAI.Analysis.Calculus.Quaternion.outer v) = 0 := by
  rw [← columnExtension_projector v (0 : Fin (n + 2)), mooreDet_congruence,
    mooreDet_coordinateProjector_zero, mul_zero]

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Schur
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Signed Schur complementation with an arbitrary positive quaternionic spatial block. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet
open scoped MatrixOrder ComplexOrder

theorem hermitianBlock_reconstruct {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (hA : A.IsHermitian) :
    A = hermitianBlock (A 0 0).re (fun i ↦ A i.succ 0) (A.submatrix Fin.succ Fin.succ) := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
  · change A 0 0 = (A 0 0).re • (1 : Quaternion ℝ)
    rw [← Quaternion.coe_mul_eq_smul, mul_one]
    exact Quaternion.star_eq_self.mp (congrFun (congrFun hA 0) 0)
  · change A 0 j.succ = star (A j.succ 0)
    exact (congrFun (congrFun hA 0) j.succ).symm
  · rfl
  · rfl

theorem normalShear_congruence {n : ℕ} (s : ℝ)
    (B : Matrix Unit (Fin n) (Quaternion ℝ))
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    normalShear B * normalDiagonal s D * (normalShear B)ᴴ =
      normalBlock (s • 1 + B * D * Bᴴ) (B * D) (D * Bᴴ) D := by
  simp only [normalShear, normalDiagonal, normalBlock_star, normalBlock_mul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]

theorem quaternionColumn_pairing {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (c : Fin n → Quaternion ℝ) :
    ((quaternionColumn c)ᴴ * C * quaternionColumn c) () () = OAI.Analysis.PDE.Dirichlet.quaternionForm C c := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, quaternionColumn,
    OAI.Analysis.PDE.Dirichlet.quaternionForm, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem singleton_hermitian_eq_real (A : Matrix Unit Unit (Quaternion ℝ))
    (hA : A.IsHermitian) : A = (A () ()).re • 1 := by
  have hs : star (A () ()) = A () () := congrFun (congrFun hA ()) ()
  apply Matrix.ext
  rintro ⟨⟩ ⟨⟩
  change A () () = (A () ()).re • (1 : Quaternion ℝ)
  rw [← Quaternion.coe_mul_eq_smul, mul_one]
  exact Quaternion.star_eq_self.mp hs

theorem quaternionColumn_pairing_real {n : ℕ}
    (C : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hC : C.IsHermitian)
    (c : Fin n → Quaternion ℝ) :
    (quaternionColumn c)ᴴ * C * quaternionColumn c = (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re • 1 := by
  rw [← quaternionColumn_pairing]
  apply singleton_hermitian_eq_real
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hC, Matrix.mul_assoc]

/-- Exact completion of the square. The full matrix may be indefinite. -/
theorem hermitianBlock_schur_congruence {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hC : C.IsHermitian) (hDC : D * C = 1) (hCD : C * D = 1) :
    normalShear ((quaternionColumn c)ᴴ * C) *
      normalDiagonal (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) D *
        (normalShear ((quaternionColumn c)ᴴ * C))ᴴ = hermitianBlock ell c D := by
  rw [normalShear_congruence]
  have hr : ((quaternionColumn c)ᴴ * C) * D = (quaternionColumn c)ᴴ := by
    rw [Matrix.mul_assoc, hCD, Matrix.mul_one]
  have hl : D * ((quaternionColumn c)ᴴ * C)ᴴ = quaternionColumn c := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC,
      ← Matrix.mul_assoc, hDC, Matrix.one_mul]
  rw [hr, hl, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC,
    ← Matrix.mul_assoc, quaternionColumn_pairing_real C hC c]
  rw [← add_smul, sub_add_cancel]
  rfl

/-- The normal Schur complement factors the signed Moore determinant. -/
theorem mooreDet_hermitianBlock {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    mooreDet (n + 1) (hermitianBlock ell c D) =
      (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) * mooreDet n D := by
  have hC := isHermitian_of_complexify (complexify_inverse_posDef n D C hD hDC).isHermitian
  have h := mooreDet_congruence (n + 1)
    (normalDiagonal (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) D)
    (normalShear ((quaternionColumn c)ᴴ * C))
  rw [hermitianBlock_schur_congruence ell c D C hC hDC hCD] at h
  rw [normalShear, complexify_normalBlock_upper_det, Complex.one_re, one_mul,
    mooreDet_normalDiagonal _ D hD] at h
  exact h

theorem hermitianBlock_add_coordinate {n : ℕ} (ell t : ℝ)
    (c : Fin n → Quaternion ℝ) (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    hermitianBlock ell c D + t • coordinateProjector (n + 1) 0 =
      hermitianBlock (ell + t) c D := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;>
    refine Fin.cases ?_ (fun j ↦ ?_) j <;>
    simp [hermitianBlock, coordinateProjector, add_smul]

/-- The normal cofactor is the determinant of the positive spatial block,
even when the full matrix is indefinite. -/
theorem mooreCofactor_hermitianBlock_normal {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef) :
    (mooreCofactor (n + 1) (hermitianBlock ell c D) 0 0).re = mooreDet n D := by
  obtain ⟨C,hDC,hCD⟩ := exists_quaternion_inverse_of_complexify_posDef D hD
  rw [mooreCofactor_diag]
  have he := hermitianBlock_add_coordinate ell 1 c D
  simp only [one_smul] at he
  rw [he, mooreDet_hermitianBlock _ _ D C hD hDC hCD,
    mooreDet_hermitianBlock _ _ D C hD hDC hCD]
  ring

theorem complexify_normalDiagonal_zero_posSemidef {n : ℕ}
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosSemidef) :
    (complexify (normalDiagonal 0 D)).PosSemidef := by
  have hDH := isHermitian_of_complexify hD.isHermitian
  apply (complexify_posSemidef_iff (normalDiagonal_isHermitian 0 hDH)).mpr
  intro z
  rw [normalDiagonal_quaternionForm, zero_mul, zero_add]
  exact (complexify_posSemidef_iff hDH).mp hD _

/-- Subtracting the normal Schur complement leaves a positive semidefinite matrix. -/
theorem complexify_schur_remainder_posSemidef {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    (complexify (hermitianBlock ell c D -
      (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) • coordinateProjector (n + 1) 0)).PosSemidef := by
  have hC := isHermitian_of_complexify (complexify_inverse_posDef n D C hD hDC).isHermitian
  have he : hermitianBlock ell c D -
      (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) • coordinateProjector (n + 1) 0 =
        hermitianBlock (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re c D := by
    rw [sub_eq_add_neg, ← neg_smul, hermitianBlock_add_coordinate]
    congr 1
    ring
  rw [he, ← hermitianBlock_schur_congruence _ c D C hC hDC hCD, sub_self,
    complexify_mul, complexify_mul, complexify_star]
  exact (complexify_normalDiagonal_zero_posSemidef D hD.posSemidef).mul_mul_conjTranspose_same _

theorem realTrace_mul_nonneg {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (hB : (complexify B).PosSemidef) :
    0 ≤ realTrace (A * B) := by
  have h := complex_trace_mul_nonneg hA hB
  rw [← complexify_mul, complexify_trace_real] at h
  change 0 ≤ (∑ i, (A * B) i i).re
  simpa only [quaternion_re_sum] using (show 0 ≤ ∑ i, ((A * B) i i).re by linarith)

theorem realTrace_mul_coordinate {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (k : Fin n) :
    realTrace (A * coordinateProjector n k) = (A k k).re := by
  rw [coordinateProjector_eq_single, realTrace_mul_single, mul_one]

/-- The central pointwise Schur inequality used in the determinant energy. -/
theorem schur_trace_inequality {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D C : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hD : (complexify D).PosDef) (hDC : D * C = 1) (hCD : C * D = 1) :
    (ell - (OAI.Analysis.PDE.Dirichlet.quaternionForm C c).re) * (A 0 0).re ≤
      realTrace (A * hermitianBlock ell c D) := by
  have hp := realTrace_mul_nonneg A _ hA
    (complexify_schur_remainder_posSemidef ell c D C hD hDC hCD)
  rw [Matrix.mul_sub, realTrace_sub, Matrix.mul_smul, realTrace_smul,
    realTrace_mul_coordinate] at hp
  linarith

theorem schur_determinant_energy_inequality {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (hA : (complexify A).PosSemidef) (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosDef)
    (lambda : ℝ) (hlambda : 0 ≤ lambda)
    (hdet : mooreDet n D = lambda * (A 0 0).re) :
    mooreDet (n + 1) (hermitianBlock ell c D) ≤
      lambda * realTrace (A * hermitianBlock ell c D) := by
  obtain ⟨C,hDC,hCD⟩ := exists_quaternion_inverse_of_complexify_posDef D hD
  have hp := mul_le_mul_of_nonneg_left
    (schur_trace_inequality A hA ell c D C hD hDC hCD) hlambda
  rw [mooreDet_hermitianBlock ell c D C hD hDC hCD, hdet]
  nlinarith

end OAI.LinearAlgebra.Moore
end
end

section
-- module Solutions.OAIQ538LS.Moore_Variation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Cofactor restriction at singular spatial endpoints and exact path integrals. -/

noncomputable section

namespace OAI.LinearAlgebra.Moore

open Matrix Set Filter
open scoped MatrixOrder ComplexOrder Topology

theorem continuous_hermitianBlock {n : ℕ} (ell : ℝ) (c : Fin n → Quaternion ℝ) :
    Continuous (fun D : Matrix (Fin n) (Fin n) (Quaternion ℝ) ↦ hermitianBlock ell c D) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact (continuous_apply j).comp (continuous_apply i)

/-- Restriction to the spatial block remains valid at a singular PSD endpoint.
No positivity is required of the full normal/spatial matrix. -/
theorem mooreCofactor_hermitianBlock_normal_posSemidef {n : ℕ}
    (ell : ℝ) (c : Fin n → Quaternion ℝ)
    (D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hD : (complexify D).PosSemidef) :
    (mooreCofactor (n + 1) (hermitianBlock ell c D) 0 0).re = mooreDet n D := by
  let f : ℝ → ℝ := fun t ↦
    mooreDet (n + 1) (hermitianBlock ell c (D + t • 1) + coordinateProjector (n + 1) 0) -
      mooreDet (n + 1) (hermitianBlock ell c (D + t • 1)) - mooreDet n (D + t • 1)
  have hp : Continuous (fun t : ℝ ↦ D + t • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ))) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hb := (continuous_hermitianBlock ell c).comp hp
  have hf : Continuous f :=
    (((continuous_mooreDet (n + 1)).comp (hb.add continuous_const)).sub
      ((continuous_mooreDet (n + 1)).comp hb)).sub ((continuous_mooreDet n).comp hp)
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h := mooreCofactor_hermitianBlock_normal ell c (D + t • 1)
      (complexify_add_pos_identity D hD ht)
    rw [mooreCofactor_diag] at h
    exact sub_eq_zero.mpr h
  have htzero : Tendsto f (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr' (by
      filter_upwards [he] with t h
      exact h.symm)
  have hz : f 0 = 0 := tendsto_nhds_unique ht htzero
  rw [mooreCofactor_diag]
  simpa only [f, zero_smul, add_zero, sub_eq_zero] using hz

/-- The cofactor differential integrates exactly to the determinant change. -/
theorem integral_mooreDifferential_affine {n : ℕ}
    (A D : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (a b : ℝ) :
    (∫ t in a..b, mooreDifferential n (A + t • D) D) =
      mooreDet n (A + b • D) - mooreDet n (A + a • D) := by
  have hp : Continuous (fun t : ℝ ↦ (A + t • D, D)) :=
    (continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const
  have hc := (continuous_mooreDifferential n).comp hp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_mooreDet_affine A D t) (hc.intervalIntegrable a b)

end OAI.LinearAlgebra.Moore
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

theorem awayZeroCutoff_eq_one_near (a : ℝ) (ha : 0 < a) {z : ℂ} (hz : a ≤ ‖z‖) :
    awayZeroCutoff a ha =ᶠ[𝓝 z] 1 := by
  have hnorm : a / 2 < ‖z‖ := by linarith
  filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hnorm)] with w hw
  have hb : awayZeroBump a ha w = 0 := (awayZeroBump a ha).zero_of_le_dist
    (by simpa only [dist_zero_right, awayZeroBump] using hw.le)
  simp only [awayZeroCutoff, hb, sub_zero, Pi.one_apply]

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
theorem awayZeroExtension_eq_near (a : ℝ) (ha : 0 < a) {Y : E → ℂ}
    (hY : Continuous Y) (f : E → F) {x : E} (hx : a ≤ ‖Y x‖) :
    awayZeroExtension a ha Y f =ᶠ[𝓝 x] f := by
  filter_upwards [(awayZeroCutoff_eq_one_near a ha hx).comp_tendsto hY.continuousAt] with y hy
  change awayZeroCutoff a ha (Y y) = 1 at hy
  simp only [awayZeroExtension, hy, one_smul]

omit [NormedSpace ℝ E] in
theorem awayZeroExtension_periodic (a : ℝ) (ha : 0 < a) {Y : E → ℂ} {f : E → F} (p : E)
    (hY : ∀ x, Y (x + p) = Y x) (hf : ∀ x, f (x + p) = f x) (x : E) :
    awayZeroExtension a ha Y f (x + p) = awayZeroExtension a ha Y f x := by
  simp only [awayZeroExtension, hY, hf]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Estimates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Set
open scoped ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore

theorem quaternionHessian_const {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (c : ℝ) (x : CoordinateSpace n s) : quaternionHessian e (fun _ ↦ c) x = 0 := by
  unfold quaternionHessian realHessian OAI.Analysis.Calculus.Quaternion.hessianMap
  funext a b
  simp

theorem quaternionHessian_smul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : CoordinateSpace n s) :
    quaternionHessian e (fun y ↦ c • f y) x = c • quaternionHessian e f x := by
  simpa only [zero_add, quaternionHessian_const] using
    quaternionHessian_add_smul e (show ContDiff ℝ 2 (fun _ : CoordinateSpace n s ↦ (0 : ℝ)) from contDiff_const) hf c x

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Derivative
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

end Directional

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Covariance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open scoped Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

theorem realLift_apply {ι κ : Type*} (H : Matrix ι κ ℝ) (i : ι) (j : κ) :
    realLift H i j = H i j • (1 : Q) := by
  simp only [realLift, Matrix.map_apply, Algebra.algebraMap_eq_smul_one]

theorem realLift_mul {ι κ η : Type*} [Fintype κ]
    (H : Matrix ι κ ℝ) (B : Matrix κ η ℝ) : realLift (H * B) = realLift H * realLift B := by
  apply Matrix.ext
  intro i j
  simp only [realLift, Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

theorem slotMatrix_mul_apply {n s : ℕ} {ι : Type*} (e : Fin s → Q)
    (B : Matrix (Fin n × Fin s) ι Q) (a : Fin n) (j : ι) :
    (slotMatrix n s e * B) a j = ∑ α, e α * B (a, α) j := by
  classical
  simp [slotMatrix, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul]

theorem mul_starSlot_apply {n s : ℕ} {ι : Type*} (e : Fin s → Q)
    (B : Matrix ι (Fin n × Fin s) Q) (i : ι) (a : Fin n) :
    (B * (slotMatrix n s e)ᴴ) i a = ∑ α, B i (a, α) * star (e α) := by
  classical
  simp [slotMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, apply_ite]

/-- The quaternionic Hessian map is compression of the real Hessian by the
slot matrix. This also fixes the multiplication order in covariance. -/
theorem hessianMap_eq_slotMatrix {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e H = slotMatrix n s e * realLift H * (slotMatrix n s e)ᴴ := by
  classical
  apply Matrix.ext
  intro a b
  rw [mul_starSlot_apply]
  simp_rw [slotMatrix_mul_apply, realLift_apply, mul_smul_comm, mul_one,
    Finset.sum_mul, smul_mul_assoc]
  unfold OAI.Analysis.Calculus.Quaternion.hessianMap
  rw [Finset.sum_comm]

theorem realLift_transpose {ι κ : Type*} (H : Matrix ι κ ℝ) :
    realLift Hᵀ = (realLift H)ᴴ := by
  apply Matrix.ext
  intro i j
  simp [realLift, Matrix.conjTranspose_apply]

theorem hessianMap_transpose {n s : ℕ} (e : Fin s → Q)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e Hᵀ = (OAI.Analysis.Calculus.Quaternion.hessianMap e H)ᴴ := by
  rw [hessianMap_eq_slotMatrix, hessianMap_eq_slotMatrix]
  simp only [realLift_transpose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CurrentCovariance
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix

theorem slotLift_mul_starSlot {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    OAI.Analysis.PDE.Dirichlet.realLift (slotLift (s := s) R) * (OAI.Analysis.PDE.Dirichlet.slotMatrix n s e)ᴴ =
      (OAI.Analysis.PDE.Dirichlet.slotMatrix n s e)ᴴ * OAI.Analysis.PDE.Dirichlet.realLift R := by
  classical
  apply Matrix.ext
  intro p b
  rcases p with ⟨a, α⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, slotLift, OAI.Analysis.PDE.Dirichlet.slotMatrix,
    Matrix.conjTranspose_apply, OAI.Analysis.PDE.Dirichlet.realLift_apply, apply_ite, ite_mul]

theorem hessianMap_mul_slotLift {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e (H * slotLift R) = OAI.Analysis.Calculus.Quaternion.hessianMap e H * OAI.Analysis.PDE.Dirichlet.realLift R := by
  rw [OAI.Analysis.PDE.Dirichlet.hessianMap_eq_slotMatrix, OAI.Analysis.PDE.Dirichlet.hessianMap_eq_slotMatrix]
  rw [OAI.Analysis.PDE.Dirichlet.realLift_mul, Matrix.mul_assoc, Matrix.mul_assoc, slotLift_mul_starSlot]
  simp only [Matrix.mul_assoc]

/-- Quaternionic Hessian covariance for real index changes. This algebraic
identity does not require orthogonality, positivity, or invertibility. -/
theorem hessianMap_slotLift_congruence {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) :
    OAI.Analysis.Calculus.Quaternion.hessianMap e ((slotLift R)ᵀ * H * slotLift R) =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * OAI.Analysis.Calculus.Quaternion.hessianMap e H * OAI.Analysis.PDE.Dirichlet.realLift R := by
  rw [hessianMap_mul_slotLift]
  have he : (slotLift (s := s) R)ᵀ * H = (Hᵀ * slotLift R)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [he, OAI.Analysis.PDE.Dirichlet.hessianMap_transpose, hessianMap_mul_slotLift, Matrix.conjTranspose_mul,
    OAI.Analysis.PDE.Dirichlet.hessianMap_transpose, Matrix.conjTranspose_conjTranspose]

theorem realMatrixAction_coordinateVector {n s : ℕ}
    (Q : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (i j : Fin n × Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction Q (OAI.Analysis.PDE.Dirichlet.coordinateVector j) i = Q i j := by
  simp [OAI.Analysis.PDE.Dirichlet.realMatrixAction, OAI.Analysis.PDE.Dirichlet.coordinateVector, Matrix.mulVec, dotProduct]

end OAI.Analysis.PDE.Concentration
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CovarianceLocal
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix

theorem second_fderiv_comp_linear_on
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : F → ℝ} {U : Set F} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {x : E} (hx : L x ∈ U) (v w : E) :
    (fderiv ℝ (fderiv ℝ (f ∘ L)) x v) w =
      (fderiv ℝ (fderiv ℝ f) (L x) (L v)) (L w) := by
  have hpre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hpre.uniqueDiffOn hx
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hpre hx,
    iteratedFDerivWithin_of_isOpen 2 hU hx] at h
  have he := congrArg (fun T => T ![v, w]) h
  simpa only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using he

theorem realHessian_linear_comp_on {n s : ℕ} {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (Q : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : OAI.Analysis.PDE.Dirichlet.realMatrixAction Q x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.realHessian (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction Q) x =
      Qᵀ * OAI.Analysis.PDE.Dirichlet.realHessian f (OAI.Analysis.PDE.Dirichlet.realMatrixAction Q x) * Q := by
  apply Matrix.ext
  intro i j
  change (fderiv ℝ (fderiv ℝ (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction Q)) x (OAI.Analysis.PDE.Dirichlet.coordinateVector i))
    (OAI.Analysis.PDE.Dirichlet.coordinateVector j) = _
  rw [second_fderiv_comp_linear_on (OAI.Analysis.PDE.Dirichlet.realMatrixAction Q) hU hf hx,
    ← OAI.Analysis.PDE.Dirichlet.realHessian_bilinear]
  simp only [realMatrixAction_coordinateVector, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]

theorem quaternionHessian_slot_comp_on {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (R : Matrix (Fin n) (Fin n) ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hx : OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)) x =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) * OAI.Analysis.PDE.Dirichlet.realLift R := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian
  rw [realHessian_linear_comp_on hU hf _ _ hx, hessianMap_slotLift_congruence]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_CurrentDivergence
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix

theorem realLift_orthogonal {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R * Rᵀ = 1) : OAI.Analysis.PDE.Dirichlet.realLift R * (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ = 1 := by
  rw [← OAI.Analysis.PDE.Dirichlet.realLift_transpose, ← OAI.Analysis.PDE.Dirichlet.realLift_mul, hR]
  apply Matrix.ext
  intro i j
  simp [OAI.Analysis.PDE.Dirichlet.realLift, Matrix.one_apply, apply_ite]

theorem orthogonal_conjugate_row_sum {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R * Rᵀ = 1) (M : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (c b : Fin n) :
    (∑ a, R c a • ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R) a b) = (M * OAI.Analysis.PDE.Dirichlet.realLift R) c b := by
  have h : OAI.Analysis.PDE.Dirichlet.realLift R * ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R) = M * OAI.Analysis.PDE.Dirichlet.realLift R := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, realLift_orthogonal hR, Matrix.one_mul]
  have he := congrFun (congrFun h c) b
  simpa only [Matrix.mul_apply, OAI.Analysis.PDE.Dirichlet.realLift_apply, smul_mul_assoc, one_mul] using he

/-- Strong quaternionic divergence is covariant under real orthogonal
changes of the variable index, applied identically in every real slot. -/
theorem strongDivergence_rotatedCurrentDerivative {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R * Rᵀ = 1)
    (dA : Fin n × Fin s → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (b : Fin n) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (rotatedCurrentDerivative R dA) b =
      ∑ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e dA j * OAI.Analysis.PDE.Dirichlet.realLift R j b := by
  classical
  unfold OAI.Analysis.Calculus.Quaternion.strongDivergence rotatedCurrentDerivative
  simp only [Matrix.sum_apply, Matrix.smul_apply, Finset.mul_sum]
  calc
    (∑ a, ∑ α, ∑ c, star (e α) *
      (R c a • ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * dA (c, α) * OAI.Analysis.PDE.Dirichlet.realLift R) a b)) =
      ∑ α, ∑ c, star (e α) *
        (∑ a, R c a • ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * dA (c, α) * OAI.Analysis.PDE.Dirichlet.realLift R) a b) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro α hα
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    _ = ∑ α, ∑ c, star (e α) * (dA (c, α) * OAI.Analysis.PDE.Dirichlet.realLift R) c b := by
      simp_rw [orthogonal_conjugate_row_sum hR]
    _ = ∑ j, (∑ a, ∑ α, star (e α) * dA (a, α) a j) * OAI.Analysis.PDE.Dirichlet.realLift R j b := by
      simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      conv_lhs =>
        rw [Finset.sum_comm]
        arg 2
        ext c
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]

theorem strongDivergence_rotatedCurrentDerivative_zero {n s : ℕ}
    (e : Fin s → Quaternion ℝ) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R * Rᵀ = 1)
    (dA : Fin n × Fin s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence e dA b = 0) (b : Fin n) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (rotatedCurrentDerivative R dA) b = 0 := by
  rw [strongDivergence_rotatedCurrentDerivative e hR]
  simp_rw [hdiv]
  simp

end OAI.Analysis.PDE.Concentration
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
theorem integrable_latticeWave_translates (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    Integrable (fun t => OAI.Analysis.Calculus.Current.waveCurrent κ cR cI v (x + latticeCubeShift R t) z)
      (latticeKernelMeasure R h) := by
  let := latticeKernelMeasure_isProbability R h hh
  exact OAI.Analysis.Calculus.Current.integrable_waveCurrent_translate _ _ (continuous_latticeCubeShift R) κ cR cI v x z hY

theorem latticeRegularizedCurrent_contDiffAt (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : OAI.Analysis.Calculus.Current.CurrentSpace d) (hq : q ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) :
    ContDiffAt ℝ ∞ (fun y : OAI.Analysis.Calculus.Current.CurrentSpace d => latticeRegularizedCurrent R h a κ cR cI v y.1 y.2) q := by
  let := latticeKernelMeasure_isProbability R h hh
  exact OAI.Analysis.Calculus.Current.contDiffAt_regularizedCurrent _ _ (continuous_latticeCubeShift R) h a κ cR cI v q hq

theorem latticeRegularizedCurrent_divergence_zero (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (q : OAI.Analysis.Calculus.Current.CurrentSpace d) (hq : q ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) (b : OAI.Analysis.Calculus.Current.Index d) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ
      (fun y : OAI.Analysis.Calculus.Current.CurrentSpace d => latticeRegularizedCurrent R h a κ cR cI v y.1 y.2) q
      (OAI.Analysis.Calculus.Current.currentDirection p)) b = 0 := by
  let := latticeKernelMeasure_isProbability R h hh
  exact OAI.Analysis.Calculus.Current.regularizedCurrent_divergence_zero _ _ (continuous_latticeCubeShift R) h a κ cR cI v q hq b

theorem latticeRegularizedCurrent_isHermitian (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    (latticeRegularizedCurrent R h a κ cR cI v x z).IsHermitian :=
  OAI.Analysis.Calculus.Current.regularizedCurrent_isHermitian _ _ h a κ cR cI v x z
    (integrable_latticeWave_translates R h hh κ cR cI v x z hY)

theorem latticeRegularizedCurrent_posSemidef (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    (OAI.LinearAlgebra.Moore.complexify (latticeRegularizedCurrent R h a κ cR cI v x z)).PosSemidef :=
  OAI.Analysis.Calculus.Current.regularizedCurrent_posSemidef _ _ h a κ cR cI v x z hh.le hY
    (integrable_latticeWave_translates R h hh κ cR cI v x z hY)

theorem latticeRegularizedCurrent_background_mul (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.Calculus.Current.Index d → ℝ) (z : OAI.Analysis.Calculus.Current.Index d → ℂ) (hY : z none ≠ 0) :
    OAI.Analysis.Calculus.Current.backgroundHessian z * latticeRegularizedCurrent R h a κ cR cI v x z = 0 :=
  OAI.Analysis.Calculus.Current.regularizedCurrent_background_mul _ _ h a κ cR cI v x z ha hY
    (integrable_latticeWave_translates R h hh κ cR cI v x z hY)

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
-- module Solutions.OAIQ538LS.PDE_Concentration_CurrentTransform
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion Matrix
open scoped Matrix ContDiff

local instance instContinuousSMulRealMatrixFinQuaternion_solutions {n : ℕ} : ContinuousSMul ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousSMul ℝ (Fin n → Fin n → Quaternion ℝ))

local instance instContinuousConstSMulRealMatrixFinQuaternion_solutions_r7f49c2_1 {n : ℕ} : ContinuousConstSMul ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) :=
  inferInstanceAs (ContinuousConstSMul ℝ (Fin n → Fin n → Quaternion ℝ))
theorem matrixConjugationCLM_apply {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    matrixConjugationCLM R M = (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R := rfl

theorem slot_action_coordinateVector {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n × Fin s) :
    OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) (OAI.Analysis.PDE.Dirichlet.coordinateVector p) =
      ∑ c, R c p.1 • OAI.Analysis.PDE.Dirichlet.coordinateVector (c, p.2) := by
  ext q
  change OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) (OAI.Analysis.PDE.Dirichlet.coordinateVector p) q = _
  rw [realMatrixAction_coordinateVector]
  by_cases h : q.2 = p.2
  all_goals simp [slotLift, OAI.Analysis.PDE.Dirichlet.coordinateVector, Pi.single_apply, Prod.ext_iff, h]

attribute [local instance] OAI.Analysis.PDE.Concentration.instNormedAddCommGroupMatrixFinQuaternionReal_solutions
attribute [local instance] OAI.Analysis.PDE.Concentration.instNormedSpaceRealMatrixFinQuaternion_solutions
theorem contDiffAt_rotatedCurrent {n s : ℕ} {N : ℕ∞ω} (R : Matrix (Fin n) (Fin n) ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hA : ContDiffAt ℝ N A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)) :
    ContDiffAt ℝ N (rotatedCurrent R A) x :=
  (matrixConjugationCLM R).contDiff.contDiffAt.comp x
    (hA.comp x (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)).contDiff.contDiffAt)

theorem fderiv_rotatedCurrent_coordinate {n s : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hA : DifferentiableAt ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)) (p : Fin n × Fin s) :
    fderiv ℝ (rotatedCurrent R A) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) =
      rotatedCurrentDerivative R
        (fun q => fderiv ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) (OAI.Analysis.PDE.Dirichlet.coordinateVector q)) p := by
  have hd := (matrixConjugationCLM R).hasFDerivAt.comp x
    (hA.hasFDerivAt.comp x (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)).hasFDerivAt)
  have hderiv : fderiv ℝ (rotatedCurrent R A) x =
      (matrixConjugationCLM R).comp
        ((fderiv ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)).comp (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R))) :=
    hd.fderiv
  rw [hderiv]
  simp only [ContinuousLinearMap.comp_apply, slot_action_coordinateVector, map_sum,
    map_smul, matrixConjugationCLM_apply, rotatedCurrentDerivative]

theorem rotatedCurrent_strongDivergence_zero {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R * Rᵀ = 1)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hA : DifferentiableAt ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x))
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence e
      (fun p => fderiv ℝ A (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0)
    (b : Fin n) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ (rotatedCurrent R A) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 := by
  simp_rw [fderiv_rotatedCurrent_coordinate R hA]
  exact strongDivergence_rotatedCurrentDerivative_zero e hR _ hdiv b

end OAI.Analysis.PDE.Concentration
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
-- module Solutions.OAIQ538LS.PDE_Dirichlet_LevelSet
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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
-- module Solutions.OAIQ538LS.PDE_Green_GreenAlgebra
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Real coefficient contractions for the quaternionic Green identities. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

theorem quaternion_re_triple_cycle (p q r : Quaternion ℝ) :
    (p * (q * r)).re = (r * p * q).re := by
  rw [← mul_assoc, OAI.LinearAlgebra.Moore.quaternion_re_mul_comm]
  rw [mul_assoc]

theorem realTrace_hessianMap_transpose {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) :
    OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.Calculus.Quaternion.hessianMap e H) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * H q p := by
  simp only [OAI.LinearAlgebra.Moore.realTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, OAI.Analysis.Calculus.Quaternion.hessianMap,
    Finset.mul_sum, mul_smul_comm, OAI.LinearAlgebra.Moore.quaternion_re_sum, Quaternion.re_smul,
    OAI.Analysis.Calculus.Quaternion.realCoefficients, Fintype.sum_prod_type, quaternion_re_triple_cycle]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ j, ∑ α, ∑ β, H (j, α) (i, β) * (star (e β) * A i j * e α).re) =
        ∑ j, ∑ β, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ β, ∑ j, ∑ α, H (j, α) (i, β) * (star (e β) * A i j * e α).re :=
      Finset.sum_comm
    _ = _ := by simp_rw [mul_comm]

theorem realTrace_hessianMap {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ) (hH : H.IsSymm) :
    OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.Calculus.Quaternion.hessianMap e H) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * H p q := by
  rw [realTrace_hessianMap_transpose]
  have he (p q : Fin n × Fin s) : H q p = H p q := congrFun (congrFun hH p) q
  simp_rw [he]

theorem realCoefficients_quadratic {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (ξ : Fin n × Fin s → ℝ) :
    (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * (ξ p * ξ q)) =
      (OAI.Analysis.PDE.Dirichlet.quaternionForm A (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ)).re := by
  let H : Matrix (Fin n × Fin s) (Fin n × Fin s) ℝ := fun p q ↦ ξ p * ξ q
  have hH : H.IsSymm := by
    apply Matrix.ext
    intro p q
    exact mul_comm _ _
  have he := realTrace_hessianMap A e H hH
  rw [show OAI.Analysis.Calculus.Quaternion.hessianMap e H = OAI.Analysis.Calculus.Quaternion.outer (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ) from OAI.Analysis.Calculus.Quaternion.hessianMap_rankOne e ξ,
    OAI.LinearAlgebra.Moore.realTrace_mul_outer] at he
  exact he.symm

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenOperator
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Green's identity for actual divergence-free real second-order operators. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open _root_.MeasureTheory Measure

section Differential
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

theorem contDiff_realFlux (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v) (i : I) :
    ContDiff ℝ 1 (realFlux d K v i) := by
  apply ContDiff.sum
  intro j _
  exact (hK i j).mul ((hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)

theorem fderiv_realFlux (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v) (i : I) (x a : E) :
    fderiv ℝ (realFlux d K v i) x a =
      ∑ j, (fderiv ℝ (K i j) x a * fderiv ℝ v x (d j) +
        K i j x * fderiv ℝ (fderiv ℝ v) x a (d j)) := by
  have hV (j : I) : ContDiff ℝ 1 (fun y ↦ fderiv ℝ v y (d j)) :=
    (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  unfold realFlux
  rw [fderiv_fun_sum (fun j _ ↦ ((hK i j).mul (hV j)).differentiable (by norm_num) x)]
  simp only [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul ((hK i j).differentiable (by norm_num) x)
    ((hV j).differentiable (by norm_num) x)]
  simp only [_root_.add_apply, _root_.smul_apply,
    smul_eq_mul, directional_twice hv]
  ring

theorem realFlux_divergence (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (d i) = 0) (x : E) :
    (∑ i, fderiv ℝ (realFlux d K v i) x (d i)) =
      ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j) := by
  simp_rw [fderiv_realFlux d K hK hv, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ fderiv ℝ (K i j) x (d i) * fderiv ℝ v x (d j))]
  simp only [← Finset.sum_mul, hdiv, zero_mul, Finset.sum_const_zero, zero_add]

end Differential

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_GreenCofactor
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

theorem fderiv_realCoefficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n s : ℕ} (e : Fin s → Quaternion ℝ) (p q : Fin n × Fin s)
    {A : E → Matrix (Fin n) (Fin n) (Quaternion ℝ)} {x : E}
    (hA : DifferentiableAt ℝ A x) (v : E) :
    fderiv ℝ (fun y ↦ OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x v =
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (fderiv ℝ A x v) p q := by
  have h := ((realCoefficientCLM e p q).hasFDerivAt.comp x hA.hasFDerivAt).fderiv
  exact congrArg (fun L => L v) h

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
-- module Solutions.OAIQ538LS.PDE_Green_BoundedGreen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Localization removes support assumptions from Green's identity on bounded domains. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology ContDiff Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem realGradient_congr_nhds {n s : ℕ} {u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (h : u =ᶠ[𝓝 x] v) : OAI.Analysis.PDE.Dirichlet.realGradient u x = OAI.Analysis.PDE.Dirichlet.realGradient v x := by
  funext p
  exact congrArg (fun D ↦ D (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) (h.fderiv_eq (𝕜 := ℝ))

theorem quaternionHessian_congr_nhds {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (h : u =ᶠ[𝓝 x] v) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x = OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x := by
  have he := (h.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  rw [he]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Energy_Comparison
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The determinant-segment energy comparison, with the cofactor estimate
derived from actual zero-boundary integration by parts. -/

noncomputable section
namespace OAI.Analysis.PDE.Energy

open Matrix Set _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Green
open scoped MatrixOrder ComplexOrder

section HessianContinuity
open scoped Matrix.Norms.Elementwise

theorem continuous_quaternionHessian_three {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ) :
    Continuous (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ) :=
  (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one e hψ).continuous

end HessianContinuity

theorem hessian_sum {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x + OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x := by
  simpa only [one_smul] using OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hB hu 1 x

theorem hessian_segment {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + t • u y) x =
      t • OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y ↦ B y + u y) x +
        (1 - t) • OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x := by
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hB hu, hessian_sum e hB hu]
  module

end OAI.Analysis.PDE.Energy
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Cutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth defining-function cutoffs, including a uniformly bounded scaled
normal derivative. These are used for tangential-flux integration by parts. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem eventually_cutoff_argument_gt_one {r : ℝ} (hr : r < 0) :
    ∀ᶠ k : ℕ in atTop, 1 < -((k : ℝ) + 1) * r := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (-r))
  have hn : 1 < (N : ℝ) * (-r) := (div_lt_iff₀ (neg_pos.mpr hr)).mp hN
  filter_upwards [eventually_ge_atTop N] with k hk
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (neg_nonneg.mpr hr.le)
  nlinarith

theorem boundaryCutoff_tendsto {r : ℝ} (hr : r < 0) :
    Tendsto (boundaryCutoff r) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_cutoff_argument_gt_one hr] with k hk
  exact (Real.smoothTransition.one_of_one_le hk.le).symm

theorem transitionSlope_cutoff_tendsto (r : ℝ) :
    Tendsto (fun k : ℕ ↦ transitionSlope (-((k : ℝ) + 1) * r)) atTop (𝓝 0) := by
  by_cases hr : r < 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_cutoff_argument_gt_one hr] with k hk
    exact (transitionSlope_zero_right hk).symm
  · have hz (k : ℕ) : transitionSlope (-((k : ℝ) + 1) * r) = 0 := by
      apply transitionSlope_zero_nonpos
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (le_of_not_gt hr)
    simp only [hz]
    exact tendsto_const_nhds

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_CutoffIntegral
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Dominated-convergence statements for the defining-function cutoffs. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {S : Set E}

theorem integral_transitionSlope_tendsto_zero {r b : E → ℝ}
    (hr : Continuous r) (hbi : IntegrableOn b S μ) :
    Tendsto (fun k : ℕ ↦ ∫ x in S, transitionSlope (-((k : ℝ) + 1) * r x) * b x ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨C,hC0,hC⟩ := exists_transitionSlope_bound
  have h := tendsto_integral_of_dominated_convergence (μ := μ.restrict S)
    (F := fun k x ↦ transitionSlope (-((k : ℝ) + 1) * r x) * b x)
    (f := fun _ ↦ (0 : ℝ)) (fun x ↦ C * ‖b x‖) ?_ ?_ ?_ ?_
  · simpa only [integral_zero] using h
  · intro k
    exact (continuous_transitionSlope.comp (continuous_const.mul hr)).aestronglyMeasurable.mul
      hbi.aestronglyMeasurable
  · exact hbi.norm.const_mul C
  · intro k
    apply Filter.Eventually.of_forall
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg (b x))
  · apply Filter.Eventually.of_forall
    intro x
    simpa only [zero_mul] using (transitionSlope_cutoff_tendsto (r x)).mul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ b x) atTop (𝓝 (b x)))

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_RegularBoundary
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Regular level sets give the normal quotient bound needed by cutoff Green. -/

noncomputable section
open Set Filter _root_.MeasureTheory Measure
open scoped Topology NNReal

namespace OAI.Analysis.PDE.Green

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A function vanishing on a regular level set is bounded locally by the defining
function. The chart and its Lipschitz bound come from the inverse function theorem. -/
theorem implicit_zero_local_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (φ : ImplicitFunctionData ℝ E ℝ G) {q : E → ℝ} {q' : E →L[ℝ] ℝ}
    (hq : HasStrictFDerivAt q q' φ.pt)
    (hz : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → q y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 φ.pt,
      ‖q y‖ ≤ C * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
  have hG := φ.hasStrictFDerivAt.to_localInverse
  rw [HasStrictFDerivAt.localInverse_def] at hG
  change HasStrictFDerivAt φ.implicitFunction.uncurry _ _ at hG
  obtain ⟨K, U, hU, hKU⟩ := hG.exists_lipschitzOnWith
  obtain ⟨L, V, hV, hLV⟩ := hq.exists_lipschitzOnWith
  let R : E → E := fun y => φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun y)
  have hbase : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt :=
    φ.implicitFunction_apply_image.self_of_nhds
  have hfix : Tendsto (fun y => (φ.leftFun φ.pt, φ.rightFun y)) (𝓝 φ.pt)
      (𝓝 (φ.prodFun φ.pt)) :=
    continuousAt_const.prodMk φ.hasStrictFDerivAt_rightFun.continuousAt
  have hR : Tendsto R (𝓝 φ.pt) (𝓝 φ.pt) := by
    simpa only [R, Function.comp_def, Function.uncurry_apply_pair, ImplicitFunctionData.prodFun_apply, hbase]
      using hG.continuousAt.tendsto.comp hfix
  refine ⟨(L : ℝ) * K, by positivity, ?_⟩
  filter_upwards [hV, hR hV, φ.hasStrictFDerivAt.continuousAt.tendsto hU,
    hfix hU, φ.implicitFunction_apply_image,
    φ.leftFun_implicitFunction_eq_leftFun, hR hz] with y hy hRy hUy hUfy hIy hrY hzY
  have hqR : q (R y) = 0 := hzY hrY
  have hdist : dist y (R y) ≤ (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
    calc
      dist y (R y) = dist (φ.implicitFunction.uncurry (φ.prodFun y))
          (φ.implicitFunction.uncurry (φ.leftFun φ.pt, φ.rightFun y)) := by
            simpa only [Function.uncurry_apply_pair, ImplicitFunctionData.prodFun_apply, R] using
              congrArg (fun z => dist z (R y)) hIy.symm
      _ ≤ (K : ℝ) * dist (φ.prodFun y) (φ.leftFun φ.pt, φ.rightFun y) :=
        hKU.dist_le_mul _ hUy _ hUfy
      _ = (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
        simp [ImplicitFunctionData.prodFun_apply, dist_eq_norm]
  calc
    ‖q y‖ = dist (q y) (q (R y)) := by rw [hqR, dist_zero_right]
    _ ≤ (L : ℝ) * dist y (R y) := hLV.dist_le_mul _ hy _ hRy
    _ ≤ (L : ℝ) * ((K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖) :=
      mul_le_mul_of_nonneg_left hdist L.coe_nonneg
    _ = _ := by ring

/-- The local quotient estimate expressed without chart data. -/
theorem regular_zero_local_bound {r q : E → ℝ} {x : E}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : fderiv ℝ r x ≠ 0) (hrx : r x = 0)
    (hz : ∀ y, r y = 0 → q y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ C * ‖r y‖ := by
  let r' := fderiv ℝ r x
  let hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top r' hrne
  let φ := (hr.hasStrictFDerivAt (by norm_num) (x := x)).implicitFunctionDataOfComplemented
    r r' hsurj r'.ker_closedComplemented_of_finiteDimensional_range
  have hzero : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → q y = 0 := by
    apply Filter.Eventually.of_forall
    intro y hy
    apply hz y
    change r y = r x at hy
    exact hy.trans hrx
  simpa only [φ, HasStrictFDerivAt.implicitFunctionDataOfComplemented, hrx, sub_zero]
    using implicit_zero_local_bound φ (hq.hasStrictFDerivAt (by norm_num)) hzero

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Away from the zero set a continuous quotient is locally bounded. -/
theorem nonzero_local_bound {r q : E → ℝ} {x : E}
    (hr : Continuous r) (hq : Continuous q) (hrx : r x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ C * ‖r y‖ := by
  let C := ‖q x / r x‖ + 1
  have hc : ContinuousAt (fun y => ‖q y / r y‖) x :=
    ((hq.continuousAt).div hr.continuousAt hrx).norm
  have he : ∀ᶠ y in 𝓝 x, ‖q y / r y‖ < C :=
    hc.eventually (gt_mem_nhds (by dsimp [C] <;> linarith))
  have hn : ∀ᶠ y in 𝓝 x, r y ≠ 0 := hr.continuousAt.eventually_ne hrx
  refine ⟨C, by dsimp [C] <;> positivity, ?_⟩
  filter_upwards [he, hn] with y hy hyn
  rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hyn)] at hy
  exact hy.le

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Compactness upgrades pointwise local domination to a uniform estimate. -/
theorem compact_local_bound {K : Set E} (hK : IsCompact K) {q r : E → ℝ}
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ C * ‖r y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ C * ‖r y‖ := by
  classical
  choose C hC hloc using hlocal
  let U (x : E) (hx : x ∈ K) : Set E := {y | ‖q y‖ ≤ C x hx * ‖r y‖}
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hloc
  refine ⟨∑ x ∈ t, C x x.property, Finset.sum_nonneg (fun x _ => hC x x.property), ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht hy)
  have hle : C x x.property ≤ ∑ z ∈ t, C z z.property :=
    Finset.single_le_sum (f := fun z : K => C z z.property)
      (fun z _ => hC z z.property) hx
  exact hxy.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_BoxGreen
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Green identities on a periodic cell: opposite faces cancel before the
defining-function cutoff is removed. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem integral_boundaryCutoff_inter_tendsto
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {K : Set E} {r f : E → ℝ}
    (hr : Continuous r) (hf : Continuous f) (hfi : IntegrableOn f K μ) :
    Tendsto (fun k : ℕ => ∫ x in K, boundaryCutoff (r x) k * f x ∂μ) atTop
      (𝓝 (∫ x in K ∩ {x | r x < 0}, f x ∂μ)) := by
  have hN : MeasurableSet {x | r x < 0} := (isOpen_lt hr continuous_const).measurableSet
  have ht : Tendsto (fun k : ℕ => ∫ x in K, boundaryCutoff (r x) k * f x ∂μ) atTop
      (𝓝 (∫ x in K, {x | r x < 0}.indicator f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    · intro k
      exact ((Real.smoothTransition.continuous.comp (continuous_const.mul hr)).mul hf).aestronglyMeasurable
    · exact hfi.norm
    · intro k
      apply Filter.Eventually.of_forall
      intro x
      rw [norm_mul]
      have hc : ‖boundaryCutoff (r x) k‖ ≤ 1 := by
        unfold boundaryCutoff
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
        exact Real.smoothTransition.le_one _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (norm_nonneg (f x))
    · apply Filter.Eventually.of_forall
      intro x
      by_cases hx : r x < 0
      · rw [Set.indicator_of_mem (show x ∈ {x | r x < 0} from hx)]
        simpa only [one_mul] using (boundaryCutoff_tendsto hx).mul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x) atTop (𝓝 (f x)))
      · rw [Set.indicator_of_notMem (show x ∉ {x | r x < 0} from hx)]
        simpa only [boundaryCutoff_zero (le_of_not_gt hx), zero_mul]
          using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  simpa only [integral_indicator hN, Measure.restrict_restrict hN, Set.inter_comm] using ht

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Piola
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory

theorem coordinateDivergence_eq_trace {m : ℕ}
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (x : Fin m → ℝ) :
    coordinateDivergence F x = LinearMap.trace ℝ (Fin m → ℝ) (fderiv ℝ F x).toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin m))]
  simp [coordinateDivergence, Matrix.trace]

theorem coordinateDivergence_eq_components {m : ℕ}
    {F : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ} (hF : DifferentiableAt ℝ F x) :
    coordinateDivergence F x = ∑ i, fderiv ℝ (fun y => F y i) x (Pi.single i 1) := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := ((ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).hasFDerivAt.comp x
    hF.hasFDerivAt).fderiv
  exact (congrArg (fun D : (Fin m → ℝ) →L[ℝ] ℝ => D (Pi.single i 1)) h).symm

theorem coordinateDivergence_linearPiola {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    {F : (Fin m → ℝ) → (Fin m → ℝ)} {x : Fin m → ℝ}
    (hF : DifferentiableAt ℝ F (L x)) :
    coordinateDivergence (linearPiola L F) x = coordinateDivergence F (L x) := by
  have hd := L.symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hF.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt)
  have he : fderiv ℝ (linearPiola L F) x =
      L.symm.toContinuousLinearMap.comp ((fderiv ℝ F (L x)).comp L.toContinuousLinearMap) :=
    hd.fderiv
  rw [coordinateDivergence_eq_trace, coordinateDivergence_eq_trace]
  rw [he]
  exact LinearMap.trace_conj' (fderiv ℝ F (L x)).toLinearMap L.symm.toLinearEquiv

theorem contDiff_linearPiola {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    {F : (Fin m → ℝ) → (Fin m → ℝ)} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (linearPiola L F) :=
  L.symm.contDiff.comp (hF.comp L.contDiff)

theorem sum_fderiv_coordinate_mul {m : ℕ} (f : (Fin m → ℝ) → ℝ)
    (x v : Fin m → ℝ) :
    (∑ i, fderiv ℝ f x (Pi.single i 1) * v i) = fderiv ℝ f x v := by
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = fderiv ℝ f x (∑ i, v i • Pi.single i 1) := by
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = _ := congrArg (fderiv ℝ f x) hv

theorem fderiv_linearPiola_normal {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) (F : (Fin m → ℝ) → (Fin m → ℝ))
    {r : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ} (hr : DifferentiableAt ℝ r (L x)) :
    fderiv ℝ (r ∘ L) x (linearPiola L F x) = fderiv ℝ r (L x) (F (L x)) := by
  have hd : fderiv ℝ (r ∘ L) x = (fderiv ℝ r (L x)).comp L.toContinuousLinearMap :=
    (hr.hasFDerivAt.comp x L.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [hd]
  simp [linearPiola, Function.comp_def]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Faces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

theorem linearPiola_add_period {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ))
    (F : (Fin m → ℝ) → (Fin m → ℝ)) (v : Fin m → ℝ)
    (hF : ∀ x, F (x + L v) = F x) (x : Fin m → ℝ) :
    linearPiola L F (x + v) = linearPiola L F x := by
  simp [linearPiola, Function.comp_def, map_add, hF]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_SecondGreen
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The second Green identity when the normal quadratic coefficient vanishes. -/

noncomputable section
open Set Filter _root_.MeasureTheory Measure
open scoped Topology

namespace OAI.Analysis.PDE.Green

section Differential
variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

theorem contDiff_secondGreenFlux (d : I → E) (K : I → I → E → ℝ)
    {u v : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (i : I) :
    ContDiff ℝ 1 (secondGreenFlux d K u v i) :=
  ((hu.of_le (by norm_num)).mul (contDiff_realFlux d K hK hv i)).sub
    ((hv.of_le (by norm_num)).mul (contDiff_realFlux d K hK hu i))

theorem weightedFlux_divergence (d : I → E) (F : I → E → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) {u : E → ℝ} (hu : ContDiff ℝ 1 u) (x : E) :
    (∑ i, fderiv ℝ (fun y => u y * F i y) x (d i)) =
      (∑ i, fderiv ℝ u x (d i) * F i x) + u x * (∑ i, fderiv ℝ (F i) x (d i)) := by
  simp_rw [fderiv_fun_mul (hu.differentiable (by norm_num) x)
    ((hF _).differentiable (by norm_num) x), _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem secondGreenFlux_divergence (d : I → E) (K : I → I → E → ℝ)
    {u v : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hKs : ∀ i j x, K i j x = K j i x) (x : E) :
    (∑ i, fderiv ℝ (secondGreenFlux d K u v i) x (d i)) =
      u x * (∑ i, fderiv ℝ (realFlux d K v i) x (d i)) -
      v x * (∑ i, fderiv ℝ (realFlux d K u i) x (d i)) := by
  have hcross : (∑ i, fderiv ℝ u x (d i) * realFlux d K v i x) =
      ∑ i, fderiv ℝ v x (d i) * realFlux d K u i x := by
    simp only [realFlux, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hKs j i x]
    ring
  unfold secondGreenFlux
  simp_rw [fderiv_fun_sub
    (((hu.of_le (by norm_num)).mul (contDiff_realFlux d K hK hv _)).differentiable (by norm_num) x)
    (((hv.of_le (by norm_num)).mul (contDiff_realFlux d K hK hu _)).differentiable (by norm_num) x),
    _root_.sub_apply]
  rw [Finset.sum_sub_distrib,
    weightedFlux_divergence d _ (contDiff_realFlux d K hK hv) (hu.of_le (by norm_num)),
    weightedFlux_divergence d _ (contDiff_realFlux d K hK hu) (hv.of_le (by norm_num)), hcross]
  ring

end Differential

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_CellGreen
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The periodic-cell divergence and Green identities in volume-preserving coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem fderiv_comp_linear_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : F → ℝ} (hf : ContDiff ℝ 1 f) (x v : E) :
    fderiv ℝ (fun y => f (L y)) x v = fderiv ℝ f (L x) (L v) := by
  simpa [Function.comp_def] using congrArg (fun Q : E →L[ℝ] ℝ => Q v)
    (fderiv_comp x (hf.differentiable (by norm_num) (L x)) L.differentiableAt)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_EuclideanCell
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Periodic cells in Euclidean spaces with an arbitrary finite coordinate index. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem euclideanCoordinates_symm_single {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (i : Fin (m + 1)) :
    (euclideanCoordinates c).symm (Pi.single i 1) = EuclideanSpace.single (c.symm i) 1 := by
  ext j
  change ((Pi.single i (1 : ℝ)) : Fin (m + 1) → ℝ) (c j) =
    ((Pi.single (c.symm i) (1 : ℝ)) : ι → ℝ) j
  by_cases hj : j = c.symm i
  · subst j
    simp
  · have hcj : c j ≠ i := by
      intro hh
      apply hj
      exact c.injective (hh.trans (c.apply_symm_apply i).symm)
    simp [hj, hcj]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_EuclideanLattice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.PDE.Green

theorem measurableSet_euclideanLatticeCell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : MeasurableSet (euclideanLatticeCell c L a b) :=
  ((isCompact_Icc.image L.continuous).isClosed.preimage
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).continuous).measurableSet

theorem isBounded_euclideanLatticeCell {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : Bornology.IsBounded (euclideanLatticeCell c L a b) := by
  apply ((isCompact_Icc.image L.continuous).image
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.continuous).isBounded.subset
  intro x hx
  exact ⟨OAI.Analysis.PDE.Green.euclideanCoordinates c x, hx, (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm_apply_apply x⟩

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

theorem nullRotation_orthogonal (d : ℕ) : nullRotation d * (nullRotation d)ᵀ = 1 := by
  have hs : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;>
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  all_goals
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_succ, nullRotation, fin_cases_one_p0, pow_two, Fin.ext_iff] at *
  all_goals try simp only [← Fin.ext_iff]
  all_goals try simp
  all_goals nlinarith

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
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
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

theorem nullCoordinateProjection_coordinateVector (d : ℕ) (i : Fin (d + 2)) (α : Fin 3) :
    nullCoordinateProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) =
      OAI.Analysis.Calculus.Current.currentDirection (nullIndexEquiv d i, α) := by
  apply Prod.ext
  · funext j
    rw [nullCoordinateProjection_real]
    fin_cases α <;> simp [OAI.Analysis.Calculus.Current.currentDirection, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply,
      Pi.single_apply, Prod.ext_iff, Equiv.symm_apply_eq]
  · funext j
    rw [nullCoordinateProjection_imaginary]
    fin_cases α <;> simp [OAI.Analysis.Calculus.Current.currentDirection, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply,
      Pi.single_apply, Prod.ext_iff, Equiv.symm_apply_eq, apply_ite]
    tauto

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

theorem fderiv_nullIndexedCurrent_coordinate {d : ℕ}
    {A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hA : DifferentiableAt ℝ A (nullCoordinateProjection d x)) (i : Fin (d + 2)) (α : Fin 3) :
    fderiv ℝ (nullIndexedCurrent A) x (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) =
      nullMatrixReindex d (fderiv ℝ A (nullCoordinateProjection d x)
        (OAI.Analysis.Calculus.Current.currentDirection (nullIndexEquiv d i, α))) := by
  have hd := (nullMatrixReindex d).hasFDerivAt.comp x
    (hA.hasFDerivAt.comp x (nullCoordinateProjection d).hasFDerivAt)
  have he : fderiv ℝ (nullIndexedCurrent A) x =
      (nullMatrixReindex d).comp ((fderiv ℝ A (nullCoordinateProjection d x)).comp
        (nullCoordinateProjection d)) := hd.fderiv
  rw [he]
  simp only [ContinuousLinearMap.comp_apply, nullCoordinateProjection_coordinateVector]

theorem strongDivergence_nullMatrixReindex (d : ℕ) (e : Fin 3 → Quaternion ℝ)
    (D : OAI.Analysis.Calculus.Current.Index d × Fin 3 → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) (b : Fin (d + 2)) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p : Fin (d + 2) × Fin 3 =>
      nullMatrixReindex d (D (nullIndexEquiv d p.1, p.2))) b =
        OAI.Analysis.Calculus.Quaternion.strongDivergence e D (nullIndexEquiv d b) := by
  unfold OAI.Analysis.Calculus.Quaternion.strongDivergence
  simp only [nullMatrixReindex_apply]
  exact (nullIndexEquiv d).sum_comp (fun i =>
    ∑ α, star (e α) * D (i, α) i (nullIndexEquiv d b))

theorem nullIndexedCurrent_strongDivergence_zero {d : ℕ} (e : Fin 3 → Quaternion ℝ)
    {A : OAI.Analysis.Calculus.Current.CurrentSpace d → OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hA : DifferentiableAt ℝ A (nullCoordinateProjection d x))
    (hdiv : ∀ b, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p =>
      fderiv ℝ A (nullCoordinateProjection d x) (OAI.Analysis.Calculus.Current.currentDirection p)) b = 0)
    (b : Fin (d + 2)) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ (nullIndexedCurrent A) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 := by
  have he (p : Fin (d + 2) × Fin 3) := fderiv_nullIndexedCurrent_coordinate hA p.1 p.2
  simp only [Prod.mk.eta] at he
  simp_rw [he]
  exact (strongDivergence_nullMatrixReindex d e
    (fun p => fderiv ℝ A (nullCoordinateProjection d x) (OAI.Analysis.Calculus.Current.currentDirection p)) b).trans
    (hdiv _)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Energy_CurrentInequality
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The source's pointwise current/determinant inequality for actual Hessians. -/

noncomputable section
namespace OAI.Analysis.PDE.Energy

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

theorem current_hessian_energy_inequality {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (hA : (OAI.LinearAlgebra.Moore.complexify A).PosSemidef) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (hD : (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
      Fin.succ Fin.succ)).PosDef)
    {lam : ℝ} (hlam : 0 < lam)
    (hdet : OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
      Fin.succ Fin.succ) = lam * (A 0 0).re)
    (hann : OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0) :
    lam⁻¹ * OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) ≤
      OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  let Q := OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x
  have hQ : Q.IsHermitian := OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e (hB.add hu).contDiffAt
  have hs := OAI.LinearAlgebra.Moore.schur_determinant_energy_inequality A hA (Q 0 0).re (fun i => Q i.succ 0)
    (Q.submatrix Fin.succ Fin.succ) hD lam hlam.le hdet
  rw [← OAI.LinearAlgebra.Moore.hermitianBlock_reconstruct Q hQ] at hs
  change OAI.LinearAlgebra.Moore.mooreDet (n + 1) Q ≤ lam * OAI.LinearAlgebra.Moore.realTrace (A * Q) at hs
  have hpair : OAI.LinearAlgebra.Moore.realTrace (A * Q) = OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
    dsimp only [Q]
    rw [hessian_sum e hB hu, Matrix.mul_add, OAI.LinearAlgebra.Moore.realTrace_add, hann, zero_add]
  rw [hpair] at hs
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hlam).mpr (by simpa only [mul_comm] using hs)

end OAI.Analysis.PDE.Energy
end
end

section
-- module Solutions.OAIQ538LS.PDE_Dirichlet_Boundary_Hessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Filter Set
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A symmetric bilinear form vanishing on a hyperplane has only normal cross terms. -/
theorem bilinear_hyperplane_decomposition (H : E →L[ℝ] E →L[ℝ] ℝ)
    (g : E →L[ℝ] ℝ) (hg : g ≠ 0)
    (hsymm : ∀ v w, H v w = H w v)
    (htan : ∀ v w, g v = 0 → g w = 0 → H v w = 0) :
    ∃ l : E →L[ℝ] ℝ, ∀ v w, H v w = g v * l w + l v * g w := by
  obtain ⟨e₀, he₀⟩ := linear_form_exists_negative g hg
  let e := (g e₀)⁻¹ • e₀
  have he : g e = 1 := by simp [e, he₀.ne]
  refine ⟨H e - (H e e / 2) • g, ?_⟩
  intro v w
  have h := htan (v - g v • e) (w - g w • e) (by simp [he]) (by simp [he])
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h ⊢
  rw [hsymm e v]
  nlinarith [h]

/-- The exact second-order boundary identity. The unknown normal derivative
is confined to a pair of normal cross terms. -/
theorem boundary_hessian_decomposition [CompleteSpace E]
    {r u : E → ℝ} {x : E} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : E →L[ℝ] ℝ, ∀ v w,
      fderiv ℝ (fderiv ℝ u) x v w = a * fderiv ℝ (fderiv ℝ r) x v w +
        fderiv ℝ r x v * l w + l v * fderiv ℝ r x w := by
  let H := fderiv ℝ (fderiv ℝ u) x - a • fderiv ℝ (fderiv ℝ r) x
  have hs : ∀ v w, H v w = H w v := by
    intro v w
    simp only [H, sub_apply, smul_apply, smul_eq_mul]
    rw [(hu.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w,
      (hr.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w]
  have ht : ∀ v w, fderiv ℝ r x v = 0 → fderiv ℝ r x w = 0 → H v w = 0 := by
    intro v w hv hw
    simp only [H, sub_apply, smul_apply, smul_eq_mul]
    rw [level_set_tangent_hessian hr hu hrne hzero hfactor hv hw]
    ring
  obtain ⟨l, hl⟩ := bilinear_hyperplane_decomposition H (fderiv ℝ r x) hrne hs ht
  refine ⟨l, fun v w ↦ ?_⟩
  have h := hl v w
  simp only [H, sub_apply, smul_apply, smul_eq_mul] at h
  linarith

end Normed

theorem boundary_realHessian_decomposition {n s : ℕ}
    {r u : CoordinateSpace n s → ℝ} {x : CoordinateSpace n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : Fin n × Fin s → ℝ, realHessian u x = a • realHessian r x +
      Matrix.of (fun i j ↦ realGradient r x i * l j) +
      Matrix.of (fun i j ↦ l i * realGradient r x j) := by
  obtain ⟨l, hl⟩ := boundary_hessian_decomposition hr hu hrne hzero hfactor
  refine ⟨fun i ↦ l (coordinateVector i), ?_⟩
  ext i j
  exact hl (coordinateVector i) (coordinateVector j)

theorem boundary_quaternionHessian_decomposition {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u : CoordinateSpace n s → ℝ} {x : CoordinateSpace n s} {a : ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (hrne : fderiv ℝ r x ≠ 0)
    (hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0)
    (hfactor : fderiv ℝ u x = a • fderiv ℝ r x) :
    ∃ l : Fin n → Quaternion ℝ, quaternionHessian e u x = a • quaternionHessian e r x +
      Matrix.of (fun i j ↦ quaternionGradient e r x i * star (l j)) +
      Matrix.of (fun i j ↦ l i * star (quaternionGradient e r x j)) := by
  obtain ⟨l, hl⟩ := boundary_realHessian_decomposition hr hu hrne hzero hfactor
  refine ⟨OAI.Analysis.Calculus.Quaternion.gradientMap e l, ?_⟩
  simp only [quaternionHessian, quaternionGradient, hl, OAI.Analysis.Calculus.Quaternion.hessianMap_add,
    OAI.Analysis.Calculus.Quaternion.hessianMap_smul, OAI.Analysis.Calculus.Quaternion.hessianMap_tensor]

end OAI.Analysis.PDE.Dirichlet
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_PencilBoundary
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The common fiber/background null direction cancels every pencil's normal cofactor. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Green

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise

theorem quaternion_tensor_mulVec {n : ℕ} (p q v : Fin n → Quaternion ℝ) :
    (Matrix.of (fun i j => p i * star (q j))) *ᵥ v = fun i => p i * (star q ⬝ᵥ v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, Finset.mul_sum, Pi.star_apply]

theorem quaternionHessian_add_mul {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x + t • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x := by
  simpa only [smul_eq_mul] using OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hB hu t x

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_PencilIntegral
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Integrating the genuine second Green identity along a determinant pencil. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory Measure OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore

section Fubini
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [IsAddHaarMeasure (volume : Measure E)]

theorem integral_interval_swap_bounded {S : Set E} (hb : Bornology.IsBounded S)
    {f : ℝ × E → ℝ} (hf : Continuous f) :
    (∫ t in (0 : ℝ)..1, ∫ x in S, f (t, x)) =
      ∫ x in S, ∫ t in (0 : ℝ)..1, f (t, x) := by
  simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  apply integral_integral_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hbI : Bornology.IsBounded (Ioc (0 : ℝ) 1) :=
    isCompact_Icc.isBounded.subset Ioc_subset_Icc_self
  exact OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded (hbI.prod hb) hf

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure E)] in
theorem continuous_pencil_density {n : ℕ} {w : E → ℝ}
    {A D V : E → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hw : Continuous w) (hA : Continuous A) (hD : Continuous D) (hV : Continuous V) :
    Continuous (fun p : ℝ × E => w p.2 * OAI.LinearAlgebra.Moore.mooreDifferential n
      (A p.2 + p.1 • D p.2) (V p.2)) := by
  have hmat : Continuous (fun p : ℝ × E => A p.2 + p.1 • D p.2) :=
    (hA.comp continuous_snd).add (continuous_fst.smul (hD.comp continuous_snd))
  have hp : Continuous (fun p : ℝ × E =>
      (A p.2 + p.1 • D p.2, V p.2)) := hmat.prodMk (hV.comp continuous_snd)
  have hd : Continuous (fun p : ℝ × E =>
      OAI.LinearAlgebra.Moore.mooreDifferential n (A p.2 + p.1 • D p.2) (V p.2)) := by
    simpa only using! (OAI.LinearAlgebra.Moore.continuous_mooreDifferential n).comp hp
  exact (hw.comp continuous_snd).mul hd

theorem integrate_pencil_green {n : ℕ} {S : Set E} (hb : Bornology.IsBounded S)
    {u v : E → ℝ} {A D V : E → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hu : Continuous u) (hv : Continuous v)
    (hA : Continuous A) (hD : Continuous D) (hV : Continuous V)
    (hgreen : ∀ t : ℝ,
      (∫ x in S, u x * OAI.LinearAlgebra.Moore.mooreDifferential n (A x + t • D x) (V x)) =
      ∫ x in S, v x * OAI.LinearAlgebra.Moore.mooreDifferential n (A x + t • D x) (D x)) :
    (∫ x in S, ∫ t in (0 : ℝ)..1, u x * OAI.LinearAlgebra.Moore.mooreDifferential n (A x + t • D x) (V x)) =
      ∫ x in S, v x * (OAI.LinearAlgebra.Moore.mooreDet n (A x + D x) - OAI.LinearAlgebra.Moore.mooreDet n (A x)) := by
  rw [← integral_interval_swap_bounded hb (continuous_pencil_density hu hA hD hV)]
  simp_rw [hgreen]
  rw [integral_interval_swap_bounded hb (continuous_pencil_density hv hA hD hD)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [intervalIntegral.integral_const_mul, OAI.LinearAlgebra.Moore.integral_mooreDifferential_affine]
  simp

end Fubini

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_TimeTest
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Actual Hessians of test functions depending only on the extended time block. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

theorem timeProjection_coordinate_zero (n s : ℕ) (α : Fin s) :
    timeProjection n s (OAI.Analysis.PDE.Dirichlet.coordinateVector (0, α)) = OAI.Analysis.PDE.Dirichlet.coordinateVector (0, α) := by
  ext p
  obtain ⟨p, β⟩ := p
  have hp : p = 0 := Fin.eq_zero p
  subst p
  simp [timeProjection, timeProjectionLinear, OAI.Analysis.PDE.Dirichlet.coordinateVector, PiLp.single_apply]

theorem timeProjection_coordinate_succ (n s : ℕ) (i : Fin n) (α : Fin s) :
    timeProjection n s (OAI.Analysis.PDE.Dirichlet.coordinateVector (i.succ, α)) = 0 := by
  ext p
  simp [timeProjection, timeProjectionLinear, OAI.Analysis.PDE.Dirichlet.coordinateVector]

theorem quaternionHessian_time_zero_zero {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x 0 0 =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e η (timeProjection n s x) 0 0 := by
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    second_fderiv_comp_linear (timeProjection n s) hη, timeProjection_coordinate_zero]

theorem quaternionHessian_time_succ_row {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (i : Fin n) (j : Fin (n + 1)) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x i.succ j = 0 := by
  simp [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    second_fderiv_comp_linear (timeProjection n s) hη, timeProjection_coordinate_succ]

theorem quaternionHessian_time_succ_col {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (i : Fin (n + 1)) (j : Fin n) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x i j.succ = 0 := by
  simp [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.PDE.Dirichlet.realHessian,
    second_fderiv_comp_linear (timeProjection n s) hη, timeProjection_coordinate_succ]

/-- A time-only test has exactly one quaternionic Hessian entry, its ordinary
Euclidean Laplacian. This includes the three-slot extended time of the paper. -/
theorem quaternionHessian_time_only {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x =
      Laplacian.laplacian η (timeProjection n s x) • OAI.LinearAlgebra.Moore.coordinateProjector (n + 1) 0 := by
  apply Matrix.ext
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [quaternionHessian_time_zero_zero e hη]
      have ht := OAI.Analysis.PDE.Dirichlet.quaternionHessian_trace e he hη.contDiffAt (x := timeProjection n s x)
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_one] at ht
      rw [ht]
      ext <;> simp [OAI.LinearAlgebra.Moore.coordinateProjector]
    · rw [quaternionHessian_time_succ_col e hη]
      simp [OAI.LinearAlgebra.Moore.coordinateProjector]
  · rw [quaternionHessian_time_succ_row e hη]
    simp [OAI.LinearAlgebra.Moore.coordinateProjector]

theorem realTrace_mul_time_test {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.LinearAlgebra.Moore.realTrace (A * OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x) =
      Laplacian.laplacian η (timeProjection n s x) * (A 0 0).re := by
  rw [quaternionHessian_time_only e he hη, Matrix.mul_smul,
    OAI.LinearAlgebra.Moore.realTrace_smul, OAI.LinearAlgebra.Moore.realTrace_mul_coordinate]

theorem mooreCofactor_normal_of_spatial_posSemidef {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (hA : A.IsHermitian)
    (hD : (OAI.LinearAlgebra.Moore.complexify (A.submatrix Fin.succ Fin.succ)).PosSemidef) :
    (OAI.LinearAlgebra.Moore.mooreCofactor (n + 1) A 0 0).re = OAI.LinearAlgebra.Moore.mooreDet n (A.submatrix Fin.succ Fin.succ) := by
  have h := OAI.LinearAlgebra.Moore.mooreCofactor_hermitianBlock_normal_posSemidef (A 0 0).re
    (fun i => A i.succ 0) (A.submatrix Fin.succ Fin.succ) hD
  rw [← OAI.LinearAlgebra.Moore.hermitianBlock_reconstruct A hA] at h
  exact h

/-- The differential paired with an actual time test is its Laplacian times
the determinant of the spatial block, including a semidefinite endpoint. -/
theorem mooreDifferential_time_test {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 2 η)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)) (hA : A.IsHermitian)
    (hD : (OAI.LinearAlgebra.Moore.complexify (A.submatrix Fin.succ Fin.succ)).PosSemidef)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.LinearAlgebra.Moore.mooreDifferential (n + 1) A
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (timeProjection n s y)) x) =
      Laplacian.laplacian η (timeProjection n s x) *
        OAI.LinearAlgebra.Moore.mooreDet n (A.submatrix Fin.succ Fin.succ) := by
  have ht : ContDiff ℝ 2 (fun y => η (timeProjection n s y)) :=
    hη.comp (timeProjection n s).contDiff
  rw [← OAI.LinearAlgebra.Moore.mooreCofactor_pairing (n + 1) A _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e ht.contDiffAt),
    realTrace_mul_time_test e he hη, mooreCofactor_normal_of_spatial_posSemidef A hA hD]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_FiberIntegral
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Moving-fiber integration of the determinant energy. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

theorem continuous_spatialPencilEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u) :
    Continuous (spatialPencilEnergyDensity e B u) := by
  have hBH := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB
  have huH := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu
  have hmat : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1) :=
    (hBH.comp continuous_fst).add (continuous_snd.smul (huH.comp continuous_fst))
  have hsub : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
        Fin.succ Fin.succ) := by
    exact continuous_pi (fun i => continuous_pi (fun j =>
      (continuous_apply j.succ).comp ((continuous_apply i.succ).comp hmat)))
  have hdet : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B p.1 + p.2 • OAI.Analysis.PDE.Dirichlet.quaternionHessian e u p.1).submatrix
        Fin.succ Fin.succ)) := by
    simpa only using! (OAI.LinearAlgebra.Moore.continuous_mooreDet n).comp hsub
  have hp : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s × ℝ =>
      OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + p.2 * u y) p.1).submatrix
        Fin.succ Fin.succ)) := by
    simpa only [quaternionHessian_add_mul e (hB.of_le (by norm_num))
      (hu.of_le (by norm_num))] using hdet
  exact hu.continuous.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hp 0 1)

theorem continuous_time_laplacian {s : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ} (hη : ContDiff ℝ 3 η) :
    Continuous (Laplacian.laplacian η) := by
  have hc := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hη
  refine (Quaternion.continuous_re.comp
    ((continuous_apply 0).comp ((continuous_apply 0).comp hc))).congr ?_
  intro z
  have ht := OAI.Analysis.PDE.Dirichlet.quaternionHessian_trace e he (hη.of_le (by norm_num)).contDiffAt (x := z)
  simpa only [Function.comp_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_one, Quaternion.re_coe] using!
    congrArg (fun q : Quaternion ℝ => q.re) ht

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_CombinedDensity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The combined determinant/current fiber energy and its elementary regularity. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem continuous_quaternion_real : Continuous (fun q : Quaternion ℝ => q.re) := by
  let L : Quaternion ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun q => q.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.continuous_of_finiteDimensional

theorem continuous_current_mass {n s : ℕ}
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : Continuous A) : Continuous (fun x => (A x 0 0).re) := by
  apply continuous_quaternion_real.comp
  exact (continuous_apply 0).comp ((continuous_apply 0).comp hA)

theorem continuous_current_pairing {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : Continuous A) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hu : ContDiff ℝ 3 u) :
    Continuous (fun x => OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)) := by
  have hH := OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu
  change Continuous (fun x => (∑ i, ∑ j, A x i j * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x j i).re)
  apply continuous_quaternion_real.comp
  fun_prop

theorem continuous_combinedEnergyDensity {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : Continuous A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u) :
    Continuous (combinedEnergyDensity e lam A B u) :=
  (hu.continuous.neg.mul (continuous_current_mass hA)).add
    (continuous_const.mul (continuous_spatialPencilEnergyDensity e hB hu))

theorem spatial_hessian_segment_posSemidef {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} (hB : ContDiff ℝ 2 B) (hu : ContDiff ℝ 2 u)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (h0 : (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef)
    (h1 : (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
      Fin.succ Fin.succ)).PosSemidef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
      Fin.succ Fin.succ)).PosSemidef := by
  have h := OAI.Analysis.PDE.Energy.hessian_segment e hB hu t x
  simp only [smul_eq_mul] at h
  rw [h]
  change (OAI.LinearAlgebra.Moore.complexify (t • (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
    Fin.succ Fin.succ + (1 - t) • (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef
  rw [OAI.LinearAlgebra.Moore.complexify_add, OAI.LinearAlgebra.Moore.complexify_real_smul, OAI.LinearAlgebra.Moore.complexify_real_smul]
  exact (h1.smul ht.1).add (h0.smul (sub_nonneg.mpr ht.2))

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
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Fubini
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Identification of the real-coordinate fiber volume with the physical
periodic real / complex spatial volume. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped ContDiff

theorem isOpen_physical_fiber {d : ℕ} (a : ℝ) (τ : ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    IsOpen {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} := by
  apply (OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (1 / 10) a τ).continuousOn.isOpen_preimage
    (OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ) ?_ isOpen_Iio
  intro q hq
  change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 at hq
  exact OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht (by change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1; linarith)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ActualSmooth
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

theorem contDiff_energyComplexTime (k : ℕ∞ω) : ContDiff ℝ k energyComplexTime := by
  have h₁ : ContDiff ℝ k (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => z (0, 1)) := by fun_prop
  have h₂ : ContDiff ℝ k (fun z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 => z (0, 2)) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp h₁).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₂))

theorem physicalEnergyCell_fiber (d : ℕ) (a : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹' physicalEnergyCell d a =
      physicalSpatialFiber d a (energyComplexTime z) := by
  ext y
  change (timeSpaceEquiv (d + 1) 3 (fiberEmbedding (d + 1) 3 z y)).2 ∈
      physicalSpatialFiber d a
        (energyComplexTime (timeSpaceEquiv (d + 1) 3 (fiberEmbedding (d + 1) 3 z y)).1) ↔ _
  rw [← timeSpaceEquiv_symm_apply, MeasurableEquiv.apply_symm_apply]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Periodicity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Translation periodicity of derivatives and quaternionic Green fluxes. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore

theorem fderiv_periodic_add
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (w : E) (h : ∀ x, f (x + w) = f x) (x : E) :
    fderiv ℝ f (x + w) = fderiv ℝ f x := by
  rw [← fderiv_comp_add_right w]
  congr 1
  exact funext h

theorem second_fderiv_periodic_add
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (w : E) (h : ∀ x, f (x + w) = f x) (x : E) :
    fderiv ℝ (fderiv ℝ f) (x + w) = fderiv ℝ (fderiv ℝ f) x :=
  fderiv_periodic_add (fderiv ℝ f) w (fderiv_periodic_add f w h) x

theorem quaternionHessian_periodic_add {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (h : ∀ x, f (x + w) = f x) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian e f (x + w) = OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  rw [second_fderiv_periodic_add f w h]

theorem secondGreenFlux_periodic_add
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ) (w : E)
    (hK : ∀ i j x, K i j (x + w) = K i j x)
    (hu : ∀ x, u (x + w) = u x) (hv : ∀ x, v (x + w) = v x)
    (i : I) (x : E) :
    secondGreenFlux d K u v i (x + w) = secondGreenFlux d K u v i x := by
  simp only [secondGreenFlux, realFlux, hu, hv, hK,
    fderiv_periodic_add u w hu, fderiv_periodic_add v w hv]

theorem secondGreenFlux_zero_of_test_jet
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ) (x : E)
    (hv : v x = 0) (hdv : fderiv ℝ v x = 0) (i : I) :
    secondGreenFlux d K u v i x = 0 := by
  simp [secondGreenFlux, realFlux, hv, hdv]

theorem insertNth_eq_add_single {m : ℕ} (i : Fin (m + 1)) (a b : ℝ) (y : Fin m → ℝ) :
    i.insertNth b y = i.insertNth a y + (Pi.single i (b - a) : Fin (m + 1) → ℝ) := by
  ext j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
    simp

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_NormalCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A uniform integral bound for the normal derivative of the boundary cutoff. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem transitionSlope_nonneg (t : ℝ) : 0 ≤ transitionSlope t := by
  by_cases ht : 0 ≤ t
  · exact mul_nonneg ht Real.smoothTransition.monotone.deriv_nonneg
  · rw [transitionSlope_zero_nonpos (le_of_not_ge ht)]

theorem normalCutoffWeight_mul_norm (r : ℝ) (k : ℕ) :
    normalCutoffWeight r k * ‖r‖ = transitionSlope (-((k : ℝ) + 1) * r) := by
  calc
    _ = ‖normalCutoffWeight r k * r‖ := by
      rw [norm_mul, Real.norm_of_nonneg (normalCutoffWeight_nonneg r k)]
    _ = _ := by
      rw [normalCutoffWeight_mul, norm_neg, Real.norm_of_nonneg (transitionSlope_nonneg _)]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_BoundaryBound
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! A small value on a regular level set extends with an error linear in the
defining function. The constants come from the actual inverse function theorem. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem implicit_boundary_local_bound
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (φ : ImplicitFunctionData ℝ E ℝ G) {q : E → ℝ} {q' : E →L[ℝ] ℝ} {B : ℝ}
    (hq : HasStrictFDerivAt q q' φ.pt)
    (hz : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → ‖q y‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 φ.pt,
      ‖q y‖ ≤ B + C * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
  have hG := φ.hasStrictFDerivAt.to_localInverse
  rw [HasStrictFDerivAt.localInverse_def] at hG
  change HasStrictFDerivAt φ.implicitFunction.uncurry _ _ at hG
  obtain ⟨K, U, hU, hKU⟩ := hG.exists_lipschitzOnWith
  obtain ⟨L, V, hV, hLV⟩ := hq.exists_lipschitzOnWith
  let R : E → E := fun y => φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun y)
  have hbase : φ.implicitFunction (φ.leftFun φ.pt) (φ.rightFun φ.pt) = φ.pt :=
    φ.implicitFunction_apply_image.self_of_nhds
  have hfix : Tendsto (fun y => (φ.leftFun φ.pt, φ.rightFun y)) (𝓝 φ.pt)
      (𝓝 (φ.prodFun φ.pt)) :=
    continuousAt_const.prodMk φ.hasStrictFDerivAt_rightFun.continuousAt
  have hR : Tendsto R (𝓝 φ.pt) (𝓝 φ.pt) := by
    simpa only [R, Function.comp_def, Function.uncurry_apply_pair,
      ImplicitFunctionData.prodFun_apply, hbase] using hG.continuousAt.tendsto.comp hfix
  refine ⟨(L : ℝ) * K, by positivity, ?_⟩
  filter_upwards [hV, hR hV, φ.hasStrictFDerivAt.continuousAt.tendsto hU,
    hfix hU, φ.implicitFunction_apply_image,
    φ.leftFun_implicitFunction_eq_leftFun, hR hz] with y hy hRy hUy hUfy hIy hrY hzY
  have hqR : ‖q (R y)‖ ≤ B := hzY hrY
  have hdist : dist y (R y) ≤ (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
    calc
      dist y (R y) = dist (φ.implicitFunction.uncurry (φ.prodFun y))
          (φ.implicitFunction.uncurry (φ.leftFun φ.pt, φ.rightFun y)) := by
            simpa only [Function.uncurry_apply_pair, ImplicitFunctionData.prodFun_apply, R] using
              congrArg (fun z => dist z (R y)) hIy.symm
      _ ≤ (K : ℝ) * dist (φ.prodFun y) (φ.leftFun φ.pt, φ.rightFun y) :=
        hKU.dist_le_mul _ hUy _ hUfy
      _ = (K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖ := by
        simp [ImplicitFunctionData.prodFun_apply, dist_eq_norm]
  have hqdiff : dist (q y) (q (R y)) ≤
      (L : ℝ) * ((K : ℝ) * ‖φ.leftFun y - φ.leftFun φ.pt‖) :=
    (hLV.dist_le_mul _ hy _ hRy).trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  have htri : ‖q y‖ ≤ dist (q y) (q (R y)) + ‖q (R y)‖ := by
    simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (q y - q (R y)) (q (R y))
  nlinarith

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_CellGeometry
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual physical fiber as a regular sublevel in a rectangular periodic
cell. The rational defining function is replaced only outside its closed
sublevel; no boundary chart or defining-function regularity is assumed. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Topology ContDiff

theorem physicalOptionCoordinates_slot {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1)) (j : Fin (m + 1)) :
    ((physicalOptionCoordinates c).symm j).2 = (c.symm j).2 := rfl

theorem physicalSpatialFiber_eq_cell {d m : ℕ}
    (c : (Fin (d + 1) × Fin 3) ≃ Fin (m + 1))
    (a : ℝ) (τ : ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖) (ht' : ‖τ‖ ≤ 4)
    {R : (Option (Fin d) → ℂ) → ℝ}
    (hneg : ∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) :
    physicalSpatialFiber d a τ =
      (euclideanCoordinates c ⁻¹'
        Icc (physicalBoxLower (physicalOptionCoordinates c))
          (physicalBoxUpper (physicalOptionCoordinates c))) ∩
        {y | R (physicalSpatialProjection d y) < 0} := by
  ext y
  change ((physicalSpatialEquiv d y).1 ∈ Icc 0 1 ∧
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (physicalSpatialEquiv d y).2 < 0) ↔ _
  rw [← physicalSpatialProjection_eq]
  constructor
  · rintro ⟨hX, hq⟩
    refine ⟨?_, (hneg _).mpr hq⟩
    have hb : ‖physicalSpatialProjection d y‖ ≤ 28 := by
      have hh := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a τ (physicalSpatialProjection d y)
        ha ht (hq.le.trans (by norm_num))
      linarith
    constructor
    · intro j
      by_cases hj : (c.symm j).2 = 0
      · have hci : c.symm j = ((c.symm j).1, 0) := Prod.ext rfl hj
        simp only [physicalBoxLower, physicalOptionCoordinates_slot, hj, ite_true, if_true,
          physical_euclideanCoordinates_apply]
        rw [hci]
        simpa only [physicalSpatialEquiv_fst, Pi.zero_apply] using hX.1 (c.symm j).1
      · have hh := abs_coordinate_le_complexProjection_norm
          (physicalOptionCoordinates c) (euclideanCoordinates c y) j hj
        rw [complexSpatialProjection_euclidean] at hh
        have hl := (abs_le.mp ((Real.norm_eq_abs _ ▸ hh).trans hb)).1
        simpa [physicalBoxLower, physicalOptionCoordinates_slot, hj] using
          (show (-29 : ℝ) ≤ euclideanCoordinates c y j by linarith)
    · intro j
      by_cases hj : (c.symm j).2 = 0
      · have hci : c.symm j = ((c.symm j).1, 0) := Prod.ext rfl hj
        simp only [physicalBoxUpper, physicalOptionCoordinates_slot, hj, ite_true, if_true,
          physical_euclideanCoordinates_apply]
        rw [hci]
        simpa only [physicalSpatialEquiv_fst, Pi.one_apply] using hX.2 (c.symm j).1
      · have hh := abs_coordinate_le_complexProjection_norm
          (physicalOptionCoordinates c) (euclideanCoordinates c y) j hj
        rw [complexSpatialProjection_euclidean] at hh
        have hl := (abs_le.mp ((Real.norm_eq_abs _ ▸ hh).trans hb)).2
        simpa [physicalBoxUpper, physicalOptionCoordinates_slot, hj] using
          (show euclideanCoordinates c y j ≤ (29 : ℝ) by linarith)
  · rintro ⟨hbox, hr⟩
    refine ⟨⟨?_, ?_⟩, (hneg _).mp hr⟩
    · intro i
      have h := hbox.1 (c (i, 0))
      simpa [physicalBoxLower, physicalOptionCoordinates_slot, physicalSpatialEquiv_fst,
        physical_euclideanCoordinates_apply] using h
    · intro i
      have h := hbox.2 (c (i, 0))
      simpa [physicalBoxUpper, physicalOptionCoordinates_slot, physicalSpatialEquiv_fst,
        physical_euclideanCoordinates_apply] using h

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_ParameterExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Smooth sublevel localization on an active parameter set.  The extension
is exact on those fibers; outside them it may have a degenerate zero level,
which is harmless for the localized Green theorem. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter
open scoped Topology

theorem exists_active_sublevel_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {r : E → ℝ} {k : ℕ∞} (hr : ContDiffOn ℝ k r U)
    (hcover : ∀ x ∈ S, r x ≤ 0 → x ∈ K) :
    ∃ R : E → ℝ, ContDiff ℝ k R ∧
      (∀ x ∈ S, r x ≤ 0 → R =ᶠ[𝓝 x] r) ∧
      (∀ x ∈ S, R x < 0 ↔ r x < 0) ∧
      (∀ x ∈ S, R x ≤ 0 ↔ r x ≤ 0) ∧
      (∀ x, 0 < r x → 0 < R x) := by
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ :=
    exists_smooth_cutoff_near_compact hK hU hKU (k := k)
  let R : E → ℝ := fun x => χ x * (r x - 1) + 1
  have hR : ContDiff ℝ k R :=
    (contDiff_cutoff_smul hU hχ hχzero (hr.sub contDiffOn_const)).add contDiff_const
  have hsame (x : E) (hx : x ∈ S) (hrx : r x ≤ 0) : R =ᶠ[𝓝 x] r := by
    filter_upwards [hχone x (hcover x hx hrx)] with y hy
    dsimp only [R]
    rw [hy]
    ring
  have hpos (x : E) (hx : 0 < r x) : 0 < R x := by
    have hχ0 := (hχrange x).1
    have hχ1 := (hχrange x).2
    dsimp only [R]
    by_cases hc : χ x = 1
    · simpa only [hc, one_mul, sub_add_cancel] using hx
    · have hlt : χ x < 1 := lt_of_le_of_ne hχ1 hc
      have hn := mul_nonneg hχ0 hx.le
      nlinarith
  refine ⟨R, hR, hsame, ?_, ?_, hpos⟩
  · intro x hx
    by_cases hrx : r x ≤ 0
    · rw [(hsame x hx hrx).eq_of_nhds]
    · have hp := hpos x (lt_of_not_ge hrx)
      exact iff_of_false (not_lt.mpr hp.le) (not_lt.mpr (lt_of_not_ge hrx).le)
  · intro x hx
    by_cases hrx : r x ≤ 0
    · rw [(hsame x hx hrx).eq_of_nhds]
    · exact iff_of_false (not_le.mpr (hpos x (lt_of_not_ge hrx))) hrx

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_JointExtension
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_one _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_transverse _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_zero _root_.OAI.Analysis.PDE.Concentration.nullMatrixReindex_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero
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

theorem isCompact_physicalJointSublevel {d : ℕ} (a : ℝ) (ha : 0 < a)
    {T : Set ℂ} (hT : IsCompact T) (ht : ∀ τ ∈ T, a ≤ ‖τ‖) :
    IsCompact (physicalJointSublevel (d := d) a T) := by
  let f : (ℂ × (Option (Fin d) → ℂ)) → (ℂ × (Option (Fin d) → ℂ)) :=
    fun p => (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse a p.1 p.2)
  have hf : ContinuousOn f (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) := by
    intro p hp
    exact (continuousAt_fst.prodMk
      (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a p.1 p.2
        (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hp.2)).continuousAt).continuousWithinAt
  have heq : f '' (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) = physicalJointSublevel a T := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨hq.1, ?_⟩
      have hm : OAI.Analysis.Calculus.Current.physicalFiberInverse a q.1 q.2 ∈
          OAI.Analysis.Calculus.Current.physicalFiberInverse a q.1 '' OAI.Analysis.Calculus.Current.fiberParameterBall d := ⟨q.2, hq.2, rfl⟩
      rw [physicalFiberInverse_image_closed_ball a q.1 ha (ht q.1 hq.1)] at hm
      exact hm
    · rintro ⟨hp, hq⟩
      have hm : p.2 ∈ OAI.Analysis.Calculus.Current.physicalFiberInverse a p.1 '' OAI.Analysis.Calculus.Current.fiberParameterBall d := by
        rw [physicalFiberInverse_image_closed_ball a p.1 ha (ht p.1 hp)]
        exact hq
      obtain ⟨u, hu, he⟩ := hm
      exact ⟨(p.1, u), ⟨hp, hu⟩, Prod.ext rfl he⟩
  rw [← heq]
  exact (hT.prod (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d)).image_of_continuousOn hf

theorem isOpen_physicalJointRegularDomain (d : ℕ) :
    IsOpen (physicalJointRegularDomain d) :=
  isOpen_ne.preimage ((continuous_apply none).comp (contDiff_physicalEmbedding_joint d 0).continuous)

theorem contDiffOn_physicalJointDefining (d : ℕ) (a : ℝ) :
    ContDiffOn ℝ 3
      (fun p : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)
      (physicalJointRegularDomain d) := by
  intro p hp
  exact (((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hp).of_le (by norm_num)).comp p
    (contDiff_physicalEmbedding_joint d 3).contDiffAt).contDiffWithinAt

theorem physicalJointDefining_regular_boundary {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q = 0) :
    fderiv ℝ (fun p : ℂ × (Option (Fin d) → ℂ) =>
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2) (τ, q) ≠ 0 := by
  have hd := (((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hY).of_le (by norm_num) :
      ContDiffAt ℝ 1 (OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)).comp (τ, q)
        (contDiff_physicalEmbedding_joint d 1).contDiffAt).differentiableAt (by norm_num)
  have hi : HasFDerivAt (fun p : Option (Fin d) → ℂ => (τ, p))
      ((0 : (Option (Fin d) → ℂ) →L[ℝ] ℂ).prod
        (ContinuousLinearMap.id ℝ (Option (Fin d) → ℂ))) q :=
    (hasFDerivAt_const τ q).prodMk (hasFDerivAt_id q)
  have hcomp := hd.hasFDerivAt.comp q hi
  intro hz
  apply OAI.Analysis.Calculus.Current.physicalFiberDefining_regular_boundary a τ q hY hr
  have heq : fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ) q =
      (fderiv ℝ (fun p : ℂ × (Option (Fin d) → ℂ) =>
        OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2) (τ, q)).comp
        ((0 : (Option (Fin d) → ℂ) →L[ℝ] ℂ).prod
          (ContinuousLinearMap.id ℝ (Option (Fin d) → ℂ))) := hcomp.fderiv
  simpa only [hz, ContinuousLinearMap.zero_comp] using heq

theorem exists_physical_joint_extension {d : ℕ} (a : ℝ) (ha : 0 < a)
    {T : Set ℂ} (hT : IsCompact T) (ht : ∀ τ ∈ T, a ≤ ‖τ‖) :
    ∃ R : (ℂ × (Option (Fin d) → ℂ)) → ℝ, ContDiff ℝ 3 R ∧
      (∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) := by
  have hKU : physicalJointSublevel (d := d) a T ⊆ physicalJointRegularDomain d := by
    intro p hp
    exact (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a p.1 ha (ht p.1 hp.1)
      (hp.2.trans (by norm_num))).1
  obtain ⟨R, hR, hg, hn, hnn, _⟩ := exists_active_sublevel_extension
    (S := {p : ℂ × (Option (Fin d) → ℂ) | p.1 ∈ T})
    (isCompact_physicalJointSublevel a ha hT ht)
    (isOpen_physicalJointRegularDomain d) hKU (contDiffOn_physicalJointDefining d a)
    (fun p hp hq => ⟨hp, hq⟩)
  exact ⟨R, hR, fun τ hτ q hq => hg (τ, q) hτ hq,
    fun τ hτ q => hn (τ, q) hτ, fun τ hτ q => hnn (τ, q) hτ⟩

theorem exists_physical_joint_regular_extension {d : ℕ} (a : ℝ) (ha : 0 < a)
    {T : Set ℂ} (hT : IsCompact T) (ht : ∀ τ ∈ T, a ≤ ‖τ‖) :
    ∃ R : (ℂ × (Option (Fin d) → ℂ)) → ℝ, ContDiff ℝ 3 R ∧
      (∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) = 0 → fderiv ℝ R (τ, q) ≠ 0) := by
  obtain ⟨R, hR, hg, hn, hnn⟩ := exists_physical_joint_extension (d := d) a ha hT ht
  refine ⟨R, hR, hg, hn, hnn, ?_⟩
  intro τ hτ q hq
  have hraw := (hnn τ hτ q).mp hq.le
  have heq := hg τ hτ q hraw
  rw [heq.fderiv_eq]
  exact physicalJointDefining_regular_boundary a τ q
    (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha (ht τ hτ)
      (hraw.trans (by norm_num))).1 (heq.eq_of_nhds.symm.trans hq)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_FullProjection
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The exact physical complex coordinates as a surjective real-linear map
from all three-slot spacetime coordinates. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Topology

theorem fullPhysicalProjection_eq (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    fullPhysicalProjection d x =
      (energyComplexTime (timeSpaceEquiv (d + 1) 3 x).1,
        physicalSpatialProjection d (timeSpaceEquiv (d + 1) 3 x).2) := by
  have h := fullPhysicalProjection_fiber d (timeSpaceEquiv (d + 1) 3 x).1
    (timeSpaceEquiv (d + 1) 3 x).2
  simpa only [← timeSpaceEquiv_symm_apply, Prod.mk.eta,
    MeasurableEquiv.symm_apply_apply] using h

theorem fullPhysicalProjection_fst (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (fullPhysicalProjection d x).1 = energyComplexTime (timeProjection (d + 1) 3 x) := by
  rw [fullPhysicalProjection_eq, timeSpaceEquiv_fst]

theorem fullPhysicalProjection_real_translation (d : ℕ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : Fin (d + 2)) :
    fullPhysicalProjection d (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (i, 0)) = fullPhysicalProjection d x := by
  rw [map_add]
  have hz : fullPhysicalProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, 0)) = 0 := by
    apply Prod.ext
    · simp [fullPhysicalProjection, OAI.Analysis.PDE.Dirichlet.coordinateVector]
    · ext j
      simp [fullPhysicalProjection, OAI.Analysis.PDE.Dirichlet.coordinateVector]
  rw [hz, add_zero]

theorem fullPhysicalProjection_surjective (d : ℕ) :
    Function.Surjective (fullPhysicalProjection d) := by
  rintro ⟨τ, q⟩
  let z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 := WithLp.toLp 2 (fun p => ![(0 : ℝ), τ.re, τ.im] p.2)
  refine ⟨fiberEmbedding (d + 1) 3 z (physicalSpatialEmbedding d 0 q), ?_⟩
  rw [fullPhysicalProjection_fiber, physicalSpatialProjection_embedding]
  apply Prod.ext
  · change (τ.re : ℂ) + Complex.I * (τ.im : ℂ) = τ
    apply Complex.ext <;> simp
  · rfl

theorem fderiv_comp_surjective_ne_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : Function.Surjective L) {f : F → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f (L x)) (hne : fderiv ℝ f (L x) ≠ 0) :
    fderiv ℝ (fun y => f (L y)) x ≠ 0 := by
  intro hz
  apply hne
  ext v
  obtain ⟨w, rfl⟩ := hL v
  have h := congrArg (fun D : E →L[ℝ] ℝ => D w)
    ((hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv.symm.trans hz)
  simpa only [ContinuousLinearMap.comp_apply, zero_apply] using h

theorem fullPhysical_extension_regular {d : ℕ}
    {R : (ℂ × (Option (Fin d) → ℂ)) → ℝ} (hR : ContDiff ℝ 1 R)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3}
    (hne : fderiv ℝ R (fullPhysicalProjection d x) ≠ 0) :
    fderiv ℝ (fun y => R (fullPhysicalProjection d y)) x ≠ 0 :=
  fderiv_comp_surjective_ne_zero (fullPhysicalProjection d)
    (fullPhysicalProjection_surjective d) (hR.differentiable (by norm_num) _) hne

theorem time_test_eventually_zero_of_notMem {d : ℕ}
    {T : Set ℂ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ}
    (hs : energyComplexTime '' tsupport η ⊆ T)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hx : (fullPhysicalProjection d x).1 ∉ T) :
    (fun y => η (timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
  have ht : timeProjection (d + 1) 3 x ∉ tsupport η := by
    intro h
    apply hx
    rw [fullPhysicalProjection_fst]
    exact hs (mem_image_of_mem energyComplexTime h)
  have hzero : η =ᶠ[𝓝 (timeProjection (d + 1) 3 x)] (fun _ => 0) := by
    have hU : IsOpen ((tsupport η)ᶜ) := isClosed_closure.isOpen_compl
    filter_upwards [hU.mem_nhds ht] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hzero.comp_tendsto ((timeProjection (d + 1) 3).continuous.tendsto x)

theorem fullPhysical_extension_regular_or_test_zero {d : ℕ}
    {R : (ℂ × (Option (Fin d) → ℂ)) → ℝ} (hR : ContDiff ℝ 1 R)
    {T : Set ℂ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ}
    (hs : energyComplexTime '' tsupport η ⊆ T)
    (hreg : ∀ τ ∈ T, ∀ q, R (τ, q) = 0 → fderiv ℝ R (τ, q) ≠ 0)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : R (fullPhysicalProjection d x) = 0) :
    fderiv ℝ (fun y => R (fullPhysicalProjection d y)) x ≠ 0 ∨
      (fun y => η (timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
  by_cases ht : (fullPhysicalProjection d x).1 ∈ T
  · exact Or.inl (fullPhysical_extension_regular hR
      (hreg _ ht (fullPhysicalProjection d x).2 hx))
  · exact Or.inr (time_test_eventually_zero_of_notMem hs ht)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Coordinates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

/-- The complex variables in the rotated packet current are exactly the
physical fiber embedding, not a separately chosen coordinate model. -/
theorem physicalToNullCurrentPoint_imaginary (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (physicalToNullCurrentPoint d x).2 =
      OAI.Analysis.Calculus.Current.physicalEmbedding (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 := by
  funext i
  change (nullCoordinateProjection d
    (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)).2 i = _
  rw [nullCoordinateProjection_imaginary]
  cases i with
  | none =>
    simp only [nullIndexEquiv_symm_none, nullRotation_action_time]
    apply Complex.ext <;>
      simp [OAI.Analysis.Calculus.Current.physicalEmbedding, OAI.Analysis.Calculus.Current.physicalLift, OAI.Analysis.Calculus.Current.physicalTimeOffset, OAI.Analysis.PDE.Green.fullPhysicalProjection,
        Complex.real_smul, div_eq_mul_inv] <;> ring
  | some i =>
    cases i with
    | none =>
      simp only [nullIndexEquiv_symm_some_none, nullRotation_action_longitudinal]
      apply Complex.ext <;>
        simp [OAI.Analysis.Calculus.Current.physicalEmbedding, OAI.Analysis.Calculus.Current.physicalLift, OAI.Analysis.Calculus.Current.physicalTimeOffset, OAI.Analysis.PDE.Green.fullPhysicalProjection,
          Complex.real_smul, div_eq_mul_inv] <;> ring
    | some i =>
      simp [nullIndexEquiv_symm_some_some, nullRotation_action_transverse,
        OAI.Analysis.Calculus.Current.physicalEmbedding, OAI.Analysis.Calculus.Current.physicalLift, OAI.Analysis.Calculus.Current.physicalTimeOffset, OAI.Analysis.PDE.Green.fullPhysicalProjection]

theorem imaginaryTime_physicalToNullCurrentPoint (d : ℕ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.Calculus.Current.imaginaryTime (physicalToNullCurrentPoint d x).2 = (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 := by
  rw [physicalToNullCurrentPoint_imaginary, OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_BoundaryTransfer
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Exact boundary jets under extension of the rational physical defining function. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open scoped Topology Matrix.Norms.Elementwise

theorem quaternionGradient_congr_nhds {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s} (h : f =ᶠ[𝓝 x] g) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient e f x = OAI.Analysis.PDE.Dirichlet.quaternionGradient e g x := by
  unfold OAI.Analysis.PDE.Dirichlet.quaternionGradient
  rw [realGradient_congr_nhds h]

theorem physical_extension_boundary_germ {d : ℕ} (a : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hnonpos : ∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hxT : (fullPhysicalProjection d x).1 ∈ T)
    (hx : R (fullPhysicalProjection d x) = 0) :
    (fun y => R (fullPhysicalProjection d y)) =ᶠ[𝓝 x] physicalFullDefining d a := by
  have hraw := (hnonpos _ hxT _).mp hx.le
  exact (heq _ hxT _ hraw).comp_tendsto ((fullPhysicalProjection d).continuous.tendsto x)

theorem physical_extension_local_boundary_data {d : ℕ} (a : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hnonpos : ∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0)
    (hT : ∀ τ ∈ T, a < ‖τ‖ ∧ ‖τ‖ < 4)
    (e : Fin 3 → Quaternion ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) (ε G : ℝ)
    (hdata : ∀ x, (a < ‖(fullPhysicalProjection d x).1‖ ∧ ‖(fullPhysicalProjection d x).1‖ < 4) →
      physicalFullDefining d a x = 0 → u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (physicalFullDefining d a) x) ᵥ* A x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hxT : (fullPhysicalProjection d x).1 ∈ T)
    (hx : R (fullPhysicalProjection d x) = 0) :
    ∀ᶠ y in 𝓝 x, R (fullPhysicalProjection d y) = 0 → u y = 0 ∧
      ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (fun z => R (fullPhysicalProjection d z)) y) ᵥ* A y‖ ≤ ε ∧
      ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G := by
  have hg := physical_extension_boundary_germ a R heq hnonpos hxT hx
  have hg' := eventually_eventually_nhds.mpr hg
  have hc : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 => ‖(fullPhysicalProjection d y).1‖) :=
    (continuous_fst.comp (fullPhysicalProjection d).continuous).norm
  have hann : ∀ᶠ y in 𝓝 x,
      a < ‖(fullPhysicalProjection d y).1‖ ∧ ‖(fullPhysicalProjection d y).1‖ < 4 :=
    ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).mem_nhds (hT _ hxT)
  filter_upwards [hg', hann] with y hy hya hyr
  change (fun z => R (fullPhysicalProjection d z)) =ᶠ[𝓝 y] physicalFullDefining d a at hy
  have hd := hdata y hya (hy.eq_of_nhds.symm.trans hyr)
  rw [quaternionGradient_congr_nhds e hy]
  exact hd

theorem physical_extension_common_kernel {d : ℕ} (a : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) {T : Set ℂ}
    (heq : ∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2))
    (hnonpos : ∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0)
    (e : Fin 3 → Quaternion ℝ) (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hxT : (fullPhysicalProjection d x).1 ∈ T)
    (hx : R (fullPhysicalProjection d x) = 0)
    (hker : ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (physicalFullDefining d a) x *ᵥ w = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (physicalFullDefining d a) x) ⬝ᵥ w = 0) :
    ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => R (fullPhysicalProjection d y)) x *ᵥ w = 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (fun y => R (fullPhysicalProjection d y)) x) ⬝ᵥ w = 0 := by
  have hg := physical_extension_boundary_germ a R heq hnonpos hxT hx
  rw [quaternionHessian_congr_nhds e hg, quaternionGradient_congr_nhds e hg]
  exact hker

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Chart
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

theorem fullPhysicalProjection_latticeEquiv {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.fullPhysicalProjection d (physicalLatticeEquiv L x) =
      OAI.Analysis.PDE.Green.fullPhysicalProjection d x := by
  apply Prod.ext
  · change ((physicalLatticeEquiv L x (0, 1) : ℂ) +
      Complex.I * (physicalLatticeEquiv L x (0, 2) : ℂ)) = _
    simp only [physicalLatticeEquiv_apply]
    rfl
  · funext i
    change ((physicalLatticeEquiv L x (((finSuccEquiv d).symm i).succ, 1) : ℂ) +
      Complex.I * (physicalLatticeEquiv L x (((finSuccEquiv d).symm i).succ, 2) : ℂ)) = _
    simp only [physicalLatticeEquiv_apply]
    rfl

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullHessian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_none _root_.OAI.Analysis.PDE.Concentration.nullIndexEquiv_symm_some_some _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.physicalMatrix_zero _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix

theorem nullImaginaryProjection_apply (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    nullImaginaryProjection d x = (nullCoordinateProjection d x).2 := rfl

theorem nullImaginaryProjection_coordinateVector (d : ℕ) (i : Fin (d + 2)) (α : Fin 3) :
    nullImaginaryProjection d (OAI.Analysis.PDE.Dirichlet.coordinateVector (i, α)) =
      OAI.Analysis.Calculus.Quaternion.imaginaryDirection (nullIndexEquiv d i) α := by
  rw [nullImaginaryProjection_apply, nullCoordinateProjection_coordinateVector]
  fin_cases α <;> simp [OAI.Analysis.Calculus.Current.currentDirection, OAI.Analysis.Calculus.Quaternion.imaginaryDirection, OAI.Analysis.Calculus.Quaternion.imaginarySlot]
  ext j
  by_cases hj : j = nullIndexEquiv d i <;> simp [hj]

theorem quaternionHessian_nullImaginary {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    {U : Set (OAI.Analysis.Calculus.Current.Index d → ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : nullImaginaryProjection d x ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d) x =
      nullMatrixReindex d (OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (nullImaginaryProjection d x)) := by
  apply Matrix.ext
  intro a b
  change OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d) x a b =
    OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (nullImaginaryProjection d x) (nullIndexEquiv d a) (nullIndexEquiv d b)
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.Calculus.Quaternion.hessianMap, OAI.Analysis.Calculus.Quaternion.imaginaryHessian]
  apply Finset.sum_congr rfl
  intro α hα
  apply Finset.sum_congr rfl
  intro β hβ
  rw [second_fderiv_comp_linear_on (nullImaginaryProjection d) hU hf hx,
    nullImaginaryProjection_coordinateVector, nullImaginaryProjection_coordinateVector]

/-- Full spacetime covariance of the actual differentiated Hessian of a
function of the source's complex null coordinates, locally on its domain. -/
theorem quaternionHessian_physical_null {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    {U : Set (OAI.Analysis.Calculus.Current.Index d → ℂ)} (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 ∈ U) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => f (physicalToNullCurrentPoint d y).2) x =
      matrixConjugationCLM (nullRotation d)
        (nullMatrixReindex d (OAI.Analysis.Calculus.Quaternion.imaginaryHessian f (physicalToNullCurrentPoint d x).2)) := by
  have hpre : IsOpen ((nullImaginaryProjection d) ⁻¹' U) :=
    hU.preimage (nullImaginaryProjection d).continuous
  have hfc := hf.comp_continuousLinearMap (nullImaginaryProjection d)
  have hcov := quaternionHessian_slot_comp_on OAI.Analysis.Calculus.Quaternion.threeSlots hpre hfc (nullRotation d) x hx
  change OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
    ((f ∘ nullImaginaryProjection d) ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d))) x = _
  rw [hcov]
  change matrixConjugationCLM (nullRotation d)
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d)
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)) = _
  congr 1
  exact quaternionHessian_nullImaginary hU hf _ hx

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Matrix
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix

theorem physicalMatrix_mul {d : ℕ} (M N : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    physicalMatrix M * physicalMatrix N = physicalMatrix (M * N) := by
  have hR := realLift_orthogonal (nullRotation_orthogonal d)
  unfold physicalMatrix
  calc
    _ = (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * M.submatrix (nullIndexEquiv d) (nullIndexEquiv d) *
        (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) * (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ) *
        N.submatrix (nullIndexEquiv d) (nullIndexEquiv d) * OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) := by
      simp only [Matrix.mul_assoc]
    _ = (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ *
        (M.submatrix (nullIndexEquiv d) (nullIndexEquiv d) *
          N.submatrix (nullIndexEquiv d) (nullIndexEquiv d)) * OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) := by
      rw [hR, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.submatrix_mul_equiv]

theorem physicalMatrix_mul_zero {d : ℕ} {M N : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)}
    (hMN : M * N = 0) : physicalMatrix M * physicalMatrix N = 0 := by
  rw [physicalMatrix_mul, hMN, physicalMatrix_zero]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Background
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix ContDiff

theorem physicalBackground_hessian (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x =
      physicalMatrix (OAI.Analysis.Calculus.Current.backgroundHessian (physicalToNullCurrentPoint d x).2) := by
  have hU : IsOpen {z : OAI.Analysis.Calculus.Current.Index d → ℂ | z none ≠ 0} :=
    isOpen_ne.preimage (continuous_apply none)
  have hf : ContDiffOn ℝ 2 (fun z : OAI.Analysis.Calculus.Current.Index d → ℂ => ‖OAI.Analysis.Calculus.Current.phi z‖ ^ 2) {z | z none ≠ 0} := by
    intro z hz
    exact (((OAI.Analysis.Calculus.Current.contDiffAt_phi_real z hz).norm_sq ℂ).of_le (by norm_num)).contDiffWithinAt
  exact quaternionHessian_physical_null hU hf x hx

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_RankOne
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.physicalVector_zero _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Matrix

theorem physicalMatrix_smul {d : ℕ} (c : ℝ) (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) :
    physicalMatrix (c • M) = c • physicalMatrix M := by
  simp [physicalMatrix, Matrix.submatrix_smul]

theorem physicalMatrix_outer {d : ℕ} (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    physicalMatrix (OAI.Analysis.Calculus.Quaternion.outer v) = OAI.Analysis.Calculus.Quaternion.outer (physicalVector v) := by
  change (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ * OAI.Analysis.Calculus.Quaternion.outer (v ∘ nullIndexEquiv d) *
    OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) = _
  simpa only [Matrix.conjTranspose_conjTranspose, physicalVector] using!
    OAI.LinearAlgebra.Moore.outer_congruence (OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ (v ∘ nullIndexEquiv d)

theorem physicalBackground_hessian_rank_one (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x = (4 : ℝ) •
      OAI.Analysis.Calculus.Quaternion.outer (physicalVector (fun b =>
        OAI.Analysis.Calculus.Current.complexK (star (OAI.Analysis.Calculus.Current.phaseRow (OAI.Analysis.Calculus.Current.ratio (physicalToNullCurrentPoint d x).2) b)))) := by
  rw [physicalBackground_hessian d x hx, OAI.Analysis.Calculus.Current.backgroundHessian_formula _ hx,
    physicalMatrix_smul, physicalMatrix_outer]

theorem physicalBackground_mooreDet_zero (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.LinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x) = 0 := by
  rw [physicalBackground_hessian_rank_one d x hx, OAI.LinearAlgebra.Moore.mooreDet_smul, OAI.LinearAlgebra.Moore.mooreDet_outer_zero]
  simp

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Vector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet
open scoped Matrix

theorem physicalVector_injective (d : ℕ) :
    Function.Injective (physicalVector : (OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) → _) := by
  intro v w h
  have hh := congrArg (fun y => OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) *ᵥ y) h
  simp only [physicalVector, Matrix.mulVec_mulVec,
    realLift_orthogonal (nullRotation_orthogonal d), Matrix.one_mulVec] at hh
  funext i
  have hi := congrFun hh ((nullIndexEquiv d).symm i)
  simpa using hi

theorem physicalMatrix_mulVec {d : ℕ} (M : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ))
    (v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    physicalMatrix M *ᵥ physicalVector v = physicalVector (M *ᵥ v) := by
  unfold physicalMatrix physicalVector
  have hc (u : Fin (d + 2) → Quaternion ℝ) :
      OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d) *ᵥ ((OAI.Analysis.PDE.Dirichlet.realLift (nullRotation d))ᴴ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, realLift_orthogonal (nullRotation_orthogonal d), Matrix.one_mulVec]
  simp only [← Matrix.mulVec_mulVec]
  rw [hc, Matrix.submatrix_mulVec_equiv]
  simp [Function.comp_def]

theorem physicalVector_dot {d : ℕ} (v w : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ) :
    star (physicalVector v) ⬝ᵥ physicalVector w = star v ⬝ᵥ w := by
  unfold physicalVector
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, realLift_orthogonal (nullRotation_orthogonal d), Matrix.one_mulVec]
  exact (nullIndexEquiv d).sum_comp (fun i => star (v i) * w i)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_NullGradient
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion
open scoped Matrix

theorem quaternionGradient_slot_comp {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (R : Matrix (Fin n) (Fin n) ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hf : DifferentiableAt ℝ f (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x)) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient e (f ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)) x =
      (OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ *ᵥ OAI.Analysis.PDE.Dirichlet.quaternionGradient e f (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R) x) := by
  have hd := (hf.hasFDerivAt.comp x (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift R)).hasFDerivAt).fderiv
  funext a
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.PDE.Dirichlet.realGradient, hd,
    ContinuousLinearMap.comp_apply, slot_action_coordinateVector, map_sum, map_smul,
    Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, OAI.Analysis.PDE.Dirichlet.realLift_apply]
  simp only [smul_eq_mul, Finset.sum_smul,
    Quaternion.star_smul, star_one, smul_mul_assoc, one_mul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem quaternionGradient_nullImaginary {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hf : DifferentiableAt ℝ f (nullImaginaryProjection d x)) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (f ∘ nullImaginaryProjection d) x =
      OAI.Analysis.Calculus.Quaternion.imaginaryGradient f (nullImaginaryProjection d x) ∘ nullIndexEquiv d := by
  have hd := (hf.hasFDerivAt.comp x (nullImaginaryProjection d).hasFDerivAt).fderiv
  funext a
  simp only [OAI.Analysis.PDE.Dirichlet.quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.PDE.Dirichlet.realGradient, hd,
    ContinuousLinearMap.comp_apply, nullImaginaryProjection_coordinateVector,
    Function.comp_apply, OAI.Analysis.Calculus.Quaternion.imaginaryGradient]

theorem quaternionGradient_physical_null {d : ℕ} {f : (OAI.Analysis.Calculus.Current.Index d → ℂ) → ℝ}
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hf : DifferentiableAt ℝ f (physicalToNullCurrentPoint d x).2) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => f (physicalToNullCurrentPoint d y).2) x =
      physicalVector (OAI.Analysis.Calculus.Quaternion.imaginaryGradient f (physicalToNullCurrentPoint d x).2) := by
  change OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots
    ((f ∘ nullImaginaryProjection d) ∘ OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d))) x = _
  have hf' : DifferentiableAt ℝ f
      (nullImaginaryProjection d (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x)) := hf
  have hc : DifferentiableAt ℝ (f ∘ nullImaginaryProjection d)
      (OAI.Analysis.PDE.Dirichlet.realMatrixAction (slotLift (nullRotation d)) x) :=
    hf'.comp _ (nullImaginaryProjection d).differentiableAt
  rw [quaternionGradient_slot_comp OAI.Analysis.Calculus.Quaternion.threeSlots _ _ hc,
    quaternionGradient_nullImaginary _ hf']
  rfl

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Geometry
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green
open scoped Matrix

theorem physicalFullDefining_eq_null (d : ℕ) (a : ℝ) :
    OAI.Analysis.PDE.Green.physicalFullDefining d a =
      fun x => OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a (physicalToNullCurrentPoint d x).2 := by
  funext x
  rw [physicalToNullCurrentPoint_imaginary]
  rfl

theorem physicalFullDefining_hessian (d : ℕ) (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x =
      physicalMatrix (OAI.Analysis.Calculus.Current.fiberHessian (1 / 10) a (physicalToNullCurrentPoint d x).2) := by
  rw [physicalFullDefining_eq_null]
  have hU : IsOpen {z : OAI.Analysis.Calculus.Current.Index d → ℂ | z none ≠ 0} :=
    isOpen_ne.preimage (continuous_apply none)
  have hf : ContDiffOn ℝ 2 (OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a) {z : OAI.Analysis.Calculus.Current.Index d → ℂ | z none ≠ 0} := by
    intro z hz
    exact ((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a z hz).of_le (by norm_num)).contDiffWithinAt
  exact quaternionHessian_physical_null hU hf x hx

theorem physicalFullDefining_gradient (d : ℕ) (a : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x =
      physicalVector (OAI.Analysis.Calculus.Current.fiberGradient (1 / 10) a (physicalToNullCurrentPoint d x).2) := by
  rw [physicalFullDefining_eq_null]
  exact quaternionGradient_physical_null x
    ((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hx).differentiableAt (by norm_num))

/-- The actual physical defining function and actual background have a common
nonzero Hessian null direction tangent to the defining function. -/
theorem physicalFullDefining_common_kernel (d : ℕ) (a : ℝ) (ha : a ≠ 0)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x *ᵥ w = 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x *ᵥ w = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ⬝ᵥ w = 0 := by
  let z := (physicalToNullCurrentPoint d x).2
  let v : OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ := fun b => OAI.Analysis.Calculus.Current.complexK (OAI.Analysis.Calculus.Current.fiberKernelVector z b)
  have hv : v ≠ 0 := by
    intro he
    have hn := congrFun he none
    norm_num [v, OAI.Analysis.Calculus.Current.fiberKernelVector, OAI.Analysis.Calculus.Current.complexK] at hn
    have hr := congrArg (fun q : Quaternion ℝ => q.re) hn
    norm_num at hr
  have hH : OAI.Analysis.Calculus.Current.fiberHessian (1 / 10) a z *ᵥ v = 0 := OAI.Analysis.Calculus.Current.fiberHessian_kernel _ _ _ hx
  refine ⟨physicalVector v, ?_, ?_, ?_, ?_⟩
  · intro he
    exact hv ((physicalVector_injective d) (he.trans (physicalVector_zero d).symm))
  · rw [physicalFullDefining_hessian d a x hx, physicalMatrix_mulVec, hH, physicalVector_zero]
  · rw [physicalBackground_hessian d x hx, physicalMatrix_mulVec,
      OAI.Analysis.Calculus.Current.fiberHessian_kernel_background (1 / 10) a z v ha hx hH, physicalVector_zero]
  · rw [physicalFullDefining_gradient d a x hx, physicalVector_dot]
    exact OAI.Analysis.Calculus.Current.fiberHessian_kernel_orthogonal_gradient (1 / 10) a z hx v hH

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_Positivity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix ComplexOrder

theorem nullMatrixReindex_isHermitian {d : ℕ}
    {M : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} (hM : Matrix.IsHermitian M) :
    Matrix.IsHermitian (nullMatrixReindex d M) :=
  hM.submatrix (nullIndexEquiv d)

theorem nullMatrixReindex_posSemidef {d : ℕ}
    {M : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ} (hM : (OAI.LinearAlgebra.Moore.complexify M).PosSemidef) :
    (OAI.LinearAlgebra.Moore.complexify (nullMatrixReindex d M)).PosSemidef :=
  hM.submatrix (fun p : Fin (d + 2) × Fin 2 => (nullIndexEquiv d p.1, p.2))

theorem matrixConjugationCLM_isHermitian {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hM : Matrix.IsHermitian M) :
    Matrix.IsHermitian (matrixConjugationCLM R M) :=
  Matrix.isHermitian_conjTranspose_mul_mul (OAI.Analysis.PDE.Dirichlet.realLift R) hM

theorem matrixConjugationCLM_posSemidef {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) (Quaternion ℝ)} (hM : (OAI.LinearAlgebra.Moore.complexify M).PosSemidef) :
    (OAI.LinearAlgebra.Moore.complexify (matrixConjugationCLM R M)).PosSemidef := by
  change (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.realLift R)ᴴ * M * OAI.Analysis.PDE.Dirichlet.realLift R)).PosSemidef
  rw [OAI.LinearAlgebra.Moore.complexify_mul, OAI.LinearAlgebra.Moore.complexify_mul, OAI.LinearAlgebra.Moore.complexify_star]
  exact hM.conjTranspose_mul_mul_same _

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_LatticeCurrent
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.physicalSpatialTranslate_imaginary _root_.OAI.Analysis.PDE.Concentration.physicalSpatialTranslate_spatial _root_.OAI.Analysis.PDE.Concentration.physicalSpatialTranslate_time _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialFramePi_apply _root_.OAI.Analysis.PDE.Concentration.spatialPiCoordinates_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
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

theorem physicalLatticeCurrent_strongDivergence_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalToNullCurrentPoint d x ∈ OAI.Analysis.Calculus.Current.currentNonzeroDomain d) (b : Fin (d + 2)) :
    OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots
      (fun p => fderiv ℝ (physicalLatticeCurrent R h a κ cR cI v) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) b = 0 := by
  have hA : ContDiffAt ℝ ∞ (fun q : OAI.Analysis.Calculus.Current.CurrentSpace d =>
      (latticeRegularizedCurrent R h a κ cR cI v q.1 q.2 : OAI.Analysis.Calculus.Current.Index d → OAI.Analysis.Calculus.Current.Index d → Quaternion ℝ))
      (physicalToNullCurrentPoint d x) :=
    latticeRegularizedCurrent_contDiffAt R h a hh κ cR cI v _ hx
  apply rotatedCurrent_strongDivergence_zero OAI.Analysis.Calculus.Quaternion.threeSlots (nullRotation_orthogonal d)
    ((contDiffAt_nullIndexedCurrent hA).differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  intro j
  apply nullIndexedCurrent_strongDivergence_zero OAI.Analysis.Calculus.Quaternion.threeSlots (hA.differentiableAt (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
  intro k
  exact latticeRegularizedCurrent_divergence_zero R h a hh κ cR cI v _ hx k

theorem physicalLatticeCurrent_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    Matrix.IsHermitian (physicalLatticeCurrent R h a κ cR cI v x) := by
  apply matrixConjugationCLM_isHermitian
  apply nullMatrixReindex_isHermitian
  exact latticeRegularizedCurrent_isHermitian R h a hh κ cR cI v _ _ hx

theorem physicalLatticeCurrent_posSemidef {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    (OAI.LinearAlgebra.Moore.complexify (physicalLatticeCurrent R h a κ cR cI v x)).PosSemidef := by
  apply matrixConjugationCLM_posSemidef
  apply nullMatrixReindex_posSemidef
  exact latticeRegularizedCurrent_posSemidef R h a hh κ cR cI v _ _ hx

theorem physicalBackground_mul_latticeCurrent_zero {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (h a : ℝ) (hh : 0 < h) (ha : a ≠ 0) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : (physicalToNullCurrentPoint d x).2 none ≠ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x *
      physicalLatticeCurrent R h a κ cR cI v x = 0 := by
  rw [physicalBackground_hessian d x hx, physicalLatticeCurrent_eq_physicalMatrix]
  apply physicalMatrix_mul_zero
  exact latticeRegularizedCurrent_background_mul R h a hh ha κ cR cI v _ _ hx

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
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_LatticeChart
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem physicalLatticeEquiv_timeProjection {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 (physicalLatticeEquiv L x) = OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x := by
  ext ⟨i, α⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change physicalLatticeEquiv L x (0, α) = x (0, α)
  rw [physicalLatticeEquiv_apply]
  by_cases hα : α = 0
  · subst α
    exact spatialRealChange_time L _
  · exact spatialRealChange_other L _ _ _ hα

theorem physicalCellLatticeMap_fullProjection {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (x : Fin (m + 1) → ℝ) :
    OAI.Analysis.PDE.Green.fullPhysicalProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x)) =
      OAI.Analysis.PDE.Green.fullPhysicalProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x) := by
  rw [physicalCellLatticeMap_apply, fullPhysicalProjection_latticeEquiv]

theorem physicalCellLatticeMap_timeProjection {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (x : Fin (m + 1) → ℝ) :
    OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x)) =
      OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x) := by
  rw [physicalCellLatticeMap_apply, physicalLatticeEquiv_timeProjection]

/-- The pullback of the weighted cutoff mass is exactly the existing unit
cell integrand: only the overall Jacobian changes. -/
theorem physicalCellLatticeMap_cutoff_weight {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) (k : ℕ) (x : Fin (m + 1) → ℝ) :
    OAI.Analysis.PDE.Green.normalCutoffWeight (r (OAI.Analysis.PDE.Green.fullPhysicalProjection d
      ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x)))) k *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R x)))‖ =
    OAI.Analysis.PDE.Green.normalCutoffWeight (r (OAI.Analysis.PDE.Green.fullPhysicalProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x))) k *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm x))‖ := by
  rw [physicalCellLatticeMap_fullProjection, physicalCellLatticeMap_timeProjection]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_TimeBox
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

theorem physicalTimeBoxLower_le_upper {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) {L : ℝ} (hL : 0 ≤ L) :
    physicalTimeBoxLower c L ≤ physicalTimeBoxUpper c L := by
  intro j
  simp only [physicalTimeBoxLower, physicalTimeBoxUpper]
  split_ifs <;> linarith

theorem fiberEmbedding_apply_zero {n s : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (j : Fin s) :
    fiberEmbedding n s z y (0, j) = z (0, j) := by
  simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear]

theorem fiberEmbedding_apply_succ {n s : ℕ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s)
    (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (i : Fin n) (j : Fin s) :
    fiberEmbedding n s z y (i.succ, j) = y (i, j) := by
  simp [fiberEmbedding, timeInjection, spatialInjection, spatialInjectionLinear]

theorem physicalTimeBox_fiber_subset {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹'
      (euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) ⊆
    euclideanCoordinates b ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates b))
      (physicalBoxUpper (physicalOptionCoordinates b)) := by
  intro y hy
  constructor
  · intro j
    have h := hy.1 (c ((b.symm j).1.succ, (b.symm j).2))
    simpa only [physicalTimeBoxLower, Equiv.symm_apply_apply, Fin.succ_ne_zero, ite_false, if_false,
      physical_euclideanCoordinates_apply, fiberEmbedding_apply_succ,
      physicalBoxLower, physicalOptionCoordinates_slot, Prod.mk.eta] using! h
  · intro j
    have h := hy.2 (c ((b.symm j).1.succ, (b.symm j).2))
    simpa only [physicalTimeBoxUpper, Equiv.symm_apply_apply, Fin.succ_ne_zero, ite_false, if_false,
      physical_euclideanCoordinates_apply, fiberEmbedding_apply_succ,
      physicalBoxUpper, physicalOptionCoordinates_slot, Prod.mk.eta] using! h

theorem physicalTimeBox_fiber_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : ∀ j : Fin 3, -L ≤ z (0, j) ∧ z (0, j) ≤ L) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹'
      (euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) =
    euclideanCoordinates b ⁻¹' Icc (physicalBoxLower (physicalOptionCoordinates b))
      (physicalBoxUpper (physicalOptionCoordinates b)) := by
  apply Subset.antisymm (physicalTimeBox_fiber_subset c b L z)
  intro y hy
  constructor
  · intro j
    obtain ⟨⟨i, s⟩, rfl⟩ := c.surjective j
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [physicalTimeBoxLower, Equiv.symm_apply_apply, ite_true, if_true,
        physical_euclideanCoordinates_apply, fiberEmbedding_apply_zero] using (hz s).1
    · have h := hy.1 (b (i, s))
      simpa only [physicalTimeBoxLower, physicalBoxLower, physicalOptionCoordinates_slot,
        Equiv.symm_apply_apply, Fin.succ_ne_zero, ite_false, if_false, physical_euclideanCoordinates_apply,
        fiberEmbedding_apply_succ] using h
  · intro j
    obtain ⟨⟨i, s⟩, rfl⟩ := c.surjective j
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [physicalTimeBoxUpper, Equiv.symm_apply_apply, ite_true, if_true,
        physical_euclideanCoordinates_apply, fiberEmbedding_apply_zero] using (hz s).2
    · have h := hy.2 (b (i, s))
      simpa only [physicalTimeBoxUpper, physicalBoxUpper, physicalOptionCoordinates_slot,
        Equiv.symm_apply_apply, Fin.succ_ne_zero, ite_false, if_false, physical_euclideanCoordinates_apply,
        fiberEmbedding_apply_succ] using h

theorem physicalTimeBox_sublevel_fiber_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1)) (L a : ℝ) (ha : 0 < a)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (ht : a ≤ ‖energyComplexTime z‖) (ht' : ‖energyComplexTime z‖ ≤ 4)
    (hz : ∀ j : Fin 3, -L ≤ z (0, j) ∧ z (0, j) ≤ L)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (hneg : ∀ q, R (energyComplexTime z, q) < 0 ↔
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (energyComplexTime z) q < 0) :
    (fiberEmbedding (d + 1) 3 z) ⁻¹'
      ((euclideanCoordinates c ⁻¹' Icc (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)) ∩
        {x | R (fullPhysicalProjection d x) < 0}) =
      physicalSpatialFiber d a (energyComplexTime z) := by
  rw [Set.preimage_inter, physicalTimeBox_fiber_eq c b L z hz]
  rw [physicalSpatialFiber_eq_cell b a (energyComplexTime z) ha ht ht' hneg]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, fullPhysicalProjection_fiber]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_TimeSupport
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Compact time tests can be compared with the actual moving-fiber energy
without assigning an artificial boundary condition outside their support. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
open scoped Topology

theorem laplacian_nonzero_mem_tsupport
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x : E} (hx : Laplacian.laplacian f x ≠ 0) : x ∈ tsupport f := by
  by_contra hn
  have hz : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have hh := (InnerProductSpace.laplacian_congr_nhds hz).eq_of_nhds
  apply hx
  simpa only [InnerProductSpace.laplacian_const, Pi.zero_apply] using hh

theorem exists_time_test_box {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : HasCompactSupport η) :
    ∃ L : ℝ, 0 < L ∧ ∀ z ∈ tsupport η, ∀ j : Fin 3, -L < z (0, j) ∧ z (0, j) < L := by
  obtain ⟨C, hC⟩ := hη.isBounded.exists_norm_le
  refine ⟨|C| + 1, by positivity, ?_⟩
  intro z hz j
  have hh : ‖z (0, j)‖ ≤ C := (PiLp.norm_apply_le z (0, j)).trans (hC z hz)
  rw [Real.norm_eq_abs, abs_le] at hh
  constructor <;> linarith [le_abs_self C]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_EnergyCell
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem fiberEmbedding_timeSpace {n s : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
    OAI.Analysis.PDE.Green.fiberEmbedding n s (OAI.Analysis.PDE.Green.timeProjection n s x) (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2 = x := by
  rw [← OAI.Analysis.PDE.Green.timeSpaceEquiv_fst, ← OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply]
  exact (OAI.Analysis.PDE.Green.timeSpaceEquiv n s).symm_apply_apply x

theorem fiber_image_congr {n s : ℕ}
    (L : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s ≃L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)
    (hL : ∀ x, OAI.Analysis.PDE.Green.timeProjection n s (L x) = OAI.Analysis.PDE.Green.timeProjection n s x)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s) {S T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)}
    (hST : (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' S = (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' T) :
    (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' (L '' S) = (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' (L '' T) := by
  have hm (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) (hx : OAI.Analysis.PDE.Green.timeProjection n s x = z) :
      x ∈ S ↔ x ∈ T := by
    have hh := Set.ext_iff.mp hST (OAI.Analysis.PDE.Green.timeSpaceEquiv n s x).2
    simpa only [Set.mem_preimage, ← hx, fiberEmbedding_timeSpace] using hh
  ext y
  have ht : OAI.Analysis.PDE.Green.timeProjection n s (L.symm (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) = z := by
    rw [← hL, ContinuousLinearEquiv.apply_symm_apply, OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding]
  have him (V : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s)) :
      OAI.Analysis.PDE.Green.fiberEmbedding n s z y ∈ L '' V ↔ L.symm (OAI.Analysis.PDE.Green.fiberEmbedding n s z y) ∈ V := by
    constructor
    · rintro ⟨x, hx, heq⟩
      rw [← heq, ContinuousLinearEquiv.symm_apply_apply]
      exact hx
    · intro hx
      exact ⟨_, hx, L.apply_symm_apply _⟩
  exact (him S).trans ((hm _ ht).trans (him T).symm)

theorem physicalLattice_sublevel_image {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (lo hi : Fin (m + 1) → ℝ)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ) :
    euclideanLatticeCell c (physicalCellLatticeMap c R) lo hi ∩
        {x | r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) < 0} =
      physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)) ''
        ((OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi) ∩ {x | r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) < 0}) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, heq⟩, hr⟩
    refine ⟨(OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y, ⟨?_, ?_⟩, ?_⟩
    · simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hy
    · have hx : physicalLatticeEquiv (sideHundredLattice (spatialFramePi R))
          ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y) = x := by
        rw [← physicalCellLatticeMap_apply, heq, ContinuousLinearEquiv.symm_apply_apply]
      change r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) < 0 at hr
      rw [← hx, fullPhysicalProjection_latticeEquiv] at hr
      exact hr
    · rw [← physicalCellLatticeMap_apply, heq, ContinuousLinearEquiv.symm_apply_apply]
  · rintro ⟨y, ⟨hy, hr⟩, rfl⟩
    refine ⟨⟨OAI.Analysis.PDE.Green.euclideanCoordinates c y, hy, ?_⟩, ?_⟩
    · apply (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm.injective
      rw [physicalCellLatticeMap_apply, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.symm_apply_apply]
    · simpa only [Set.mem_ofPred_eq, fullPhysicalProjection_latticeEquiv] using hr

theorem physicalLatticeTimeBox_weak_energy_eq {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (H a : ℝ) (ha : 0 < a)
    (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (ht : ∀ z ∈ tsupport η, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4)
    (hz : ∀ z ∈ tsupport η, ∀ j : Fin 3, -H ≤ z (0, j) ∧ z (0, j) ≤ H)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ)
    (hneg : ∀ z ∈ tsupport η, ∀ q, r (OAI.Analysis.PDE.Green.energyComplexTime z, q) < 0 ↔
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
      (euclideanLatticeCell c (physicalCellLatticeMap c R)
        (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H) ∩
        {x | r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) < 0}) A B u z) =
      ∫ z, Laplacian.laplacian η z *
        OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z := by
  rw [physicalLattice_sublevel_image]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  by_cases hΔ : Laplacian.laplacian η z = 0
  · simp only [hΔ, zero_mul]
  · have hzs := OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hΔ
    have hs := OAI.Analysis.PDE.Green.physicalTimeBox_sublevel_fiber_eq c b H a ha z
      (ht z hzs).1 (ht z hzs).2 (hz z hzs) r (hneg z hzs)
    have heq := fiber_image_congr (physicalLatticeEquiv (sideHundredLattice (spatialFramePi R)))
      (physicalLatticeEquiv_timeProjection _) z (hs.trans (OAI.Analysis.PDE.Green.physicalEnergyCell_fiber d a z).symm)
    simp only [OAI.Analysis.PDE.Green.setFiberCombinedEnergy, physicalLatticeEnergyCell, heq]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_FiberMap
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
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

theorem physicalLatticeEquiv_fiberEmbedding {d : ℕ}
    (L : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ))
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalLatticeEquiv L (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) =
      OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (spatialFiberEquiv L y) := by
  ext ⟨i, α⟩
  rw [physicalLatticeEquiv_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · by_cases hα : α = 0 <;> simp [spatialRealChange, hα, OAI.Analysis.PDE.Green.fiberEmbedding_apply_zero]
  · by_cases hα : α = 0 <;>
      simp [spatialRealChange, spatialFiberEquiv_apply, spatialFiberChange, hα,
        OAI.Analysis.PDE.Green.fiberEmbedding_apply_succ]

theorem physicalLatticeEnergyCell_fiber {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) ⁻¹' physicalLatticeEnergyCell R a =
      spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) ''
        OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z) := by
  let L := sideHundredLattice (spatialFramePi R)
  have hs : ∀ y, OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y ∈ OAI.Analysis.PDE.Green.physicalEnergyCell d a ↔
      y ∈ OAI.Analysis.PDE.Green.physicalSpatialFiber d a (OAI.Analysis.PDE.Green.energyComplexTime z) := by
    intro y
    exact Set.ext_iff.mp (OAI.Analysis.PDE.Green.physicalEnergyCell_fiber d a z) y
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    have ht : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x = z := by
      rw [← physicalLatticeEquiv_timeProjection L, hxy, OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding]
    have hx' : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2 = x := by
      rw [← ht, fiberEmbedding_timeSpace]
    have hmem : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2 ∈
        OAI.Analysis.PDE.Green.physicalEnergyCell d a := by
      rw [hx']
      exact hx
    refine ⟨(OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2, (hs _).mp hmem, ?_⟩
    have he : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (spatialFiberEquiv L (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3 x).2) =
        OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y := by
      rw [← physicalLatticeEquiv_fiberEmbedding, hx']
      exact hxy
    have hp := congrArg (OAI.Analysis.PDE.Green.timeSpaceEquiv (d + 1) 3) he
    simpa only [← OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply, MeasurableEquiv.apply_symm_apply, Prod.mk.injEq,
      true_and] using hp
  · rintro ⟨y, hy, rfl⟩
    refine ⟨OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y, (hs y).mpr hy, ?_⟩
    exact physicalLatticeEquiv_fiberEmbedding L z y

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
-- module Solutions.OAIQ538LS.PDE_Concentration_Input_Integrability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff Matrix Matrix.Norms.Elementwise

theorem isCompact_closedPhysicalSpatialCell {d : ℕ} (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) :
    IsCompact (closedPhysicalSpatialCell R) :=
  isCompact_Icc.image ((spatialCellMap R).continuous.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option (Fin d) => ℝ)).symm.continuous)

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
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Coordinates
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialFramePi_apply _root_.OAI.Analysis.PDE.Concentration.spatialPiCoordinates_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem spatialPacketEmbedding_projection (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.PDE.Green.physicalSpatialProjection d (spatialPacketEmbedding d y q) = q :=
  OAI.Analysis.PDE.Green.physicalSpatialProjection_embedding d _ q

theorem spatialPacketEmbedding_real (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    physicalSpatialRealVector d (spatialPacketEmbedding d y q) = y := by
  ext i
  simp [physicalSpatialRealVector, spatialPacketEmbedding, OAI.Analysis.PDE.Green.physicalSpatialEmbedding_eq,
    OAI.Analysis.PDE.Green.spatialRealComplexEmbedding_apply]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Measure
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

theorem physicalPacketSplit_symm (d : ℕ) (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ) :
    (physicalPacketSplit d).symm (y, q) = spatialPacketEmbedding d y q := by
  change OAI.Analysis.PDE.Green.physicalSpatialEmbedding d (spatialPiCoordinates d y) q = _
  unfold spatialPacketEmbedding
  congr 1
  ext i
  exact spatialPiCoordinates_apply y i

theorem physicalPacketSplit_apply (d : ℕ) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    physicalPacketSplit d y = (physicalSpatialRealVector d y, OAI.Analysis.PDE.Green.physicalSpatialProjection d y) := by
  apply (physicalPacketSplit d).symm.injective
  rw [MeasurableEquiv.symm_apply_apply, physicalPacketSplit_symm]
  apply (OAI.Analysis.PDE.Green.physicalSpatialEquiv d).injective
  change OAI.Analysis.PDE.Green.physicalSpatialEquiv d y =
    OAI.Analysis.PDE.Green.physicalSpatialEquiv d ((OAI.Analysis.PDE.Green.physicalSpatialEquiv d).symm _)
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · ext i
    simp [OAI.Analysis.PDE.Green.physicalSpatialEquiv_fst, physicalSpatialRealVector]
  · exact (OAI.Analysis.PDE.Green.physicalSpatialProjection_eq d y).symm

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_FluxPullback
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.PDE.Green

theorem compatibleLatticeFaces_iff_pullback {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (r : EuclideanSpace ℝ ι → ℝ)
    (F : ι → EuclideanSpace ℝ ι → ℝ) :
    CompatibleLatticeFaces c L a b r F ↔
      OAI.Analysis.PDE.Green.CompatibleCellFaces c a b
        (fun x => r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (OAI.Analysis.PDE.Green.euclideanCoordinates c x))))
        (pulledLatticeFlux c L F) := by
  simp only [CompatibleLatticeFaces, OAI.Analysis.PDE.Green.CompatibleCellFaces, pulledLatticeFlux,
    ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem pulledLatticeFlux_periodic {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : ι → EuclideanSpace ℝ ι → ℝ) (w : EuclideanSpace ℝ ι)
    (hF : ∀ p x, F p (x + (OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (OAI.Analysis.PDE.Green.euclideanCoordinates c w))) = F p x)
    (p : ι) (x : EuclideanSpace ℝ ι) :
    pulledLatticeFlux c L F p (x + w) = pulledLatticeFlux c L F p x := by
  have hp (y : Fin (m + 1) → ℝ) :
      latticeCoordinateField c F (y + L (OAI.Analysis.PDE.Green.euclideanCoordinates c w)) = latticeCoordinateField c F y := by
    funext j
    simp only [latticeCoordinateField, map_add]
    exact hF _ _
  simp only [pulledLatticeFlux, map_add]
  exact congrFun (linearPiola_add_period L (latticeCoordinateField c F) _ hp _) (c p)

theorem pulledLatticeFlux_zero {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (F : ι → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (hF : ∀ p, F p ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L (OAI.Analysis.PDE.Green.euclideanCoordinates c x))) = 0)
    (p : ι) : pulledLatticeFlux c L F p x = 0 := by
  have hz : latticeCoordinateField c F (L (OAI.Analysis.PDE.Green.euclideanCoordinates c x)) = 0 := funext (fun j => hF _)
  simp only [pulledLatticeFlux, linearPiola, Function.comp_apply, hz, map_zero, Pi.zero_apply]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_Cell
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

theorem spatialPiCoordinates_mem_unitCube {d : ℕ} (y : OAI.Analysis.Calculus.Current.SpatialSpace d) :
    spatialPiCoordinates d y ∈ Icc (0 : Fin (d + 1) → ℝ) 1 ↔
      y.ofLp ∈ Icc (0 : Option (Fin d) → ℝ) 1 := by
  constructor
  · rintro ⟨hl, hu⟩
    constructor
    · intro i
      simpa only [Pi.zero_apply, spatialPiCoordinates_apply, Equiv.apply_symm_apply] using
        hl ((finSuccEquiv d).symm i)
    · intro i
      simpa only [Pi.one_apply, spatialPiCoordinates_apply, Equiv.apply_symm_apply] using
        hu ((finSuccEquiv d).symm i)
  · rintro ⟨hl, hu⟩
    constructor
    · intro i
      simpa only [Pi.zero_apply, spatialPiCoordinates_apply] using hl (finSuccEquiv d i)
    · intro i
      simpa only [Pi.one_apply, spatialPiCoordinates_apply] using hu (finSuccEquiv d i)

/-- Exact equality of the closed physical Green cell and the product cell
in packet coordinates. The only later change is its null boundary. -/
theorem physicalPacketSplit_latticeCell {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (τ : ℂ) :
    spatialFiberEquiv (sideHundredLattice (spatialFramePi R)) '' OAI.Analysis.PDE.Green.physicalSpatialFiber d a τ =
      (physicalPacketSplit d) ⁻¹' (closedPhysicalSpatialCell R ×ˢ
        {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}) := by
  let L := sideHundredLattice (spatialFramePi R)
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    let x := (physicalPacketSplit d v).1
    let q := (physicalPacketSplit d v).2
    have hv' : v = spatialPacketEmbedding d x q := by
      rw [← physicalPacketSplit_symm]
      exact ((physicalPacketSplit d).symm_apply_apply v).symm
    change physicalPacketSplit d (spatialFiberEquiv L v) ∈
      closedPhysicalSpatialCell R ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}
    rw [hv', spatialPacketEmbedding_lattice, physicalPacketSplit_apply,
      spatialPacketEmbedding_real, spatialPacketEmbedding_projection]
    have hc : spatialPiCoordinates d x ∈ Icc 0 1 ∧ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 := by
      rw [hv', spatialPacketEmbedding_eq_coordinates] at hv
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d ((OAI.Analysis.PDE.Green.physicalSpatialEquiv d).symm _) ∈
        Icc (0 : Fin (d + 1) → ℝ) 1 ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} at hv
      simpa only [MeasurableEquiv.apply_symm_apply, Set.mem_prod, Set.mem_ofPred_eq] using hv
    exact ⟨⟨x.ofLp, (spatialPiCoordinates_mem_unitCube x).mp hc.1, rfl⟩, hc.2⟩
  · intro hw
    change physicalPacketSplit d w ∈
      closedPhysicalSpatialCell R ×ˢ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} at hw
    rw [physicalPacketSplit_apply] at hw
    obtain ⟨⟨x, hx, hxeq⟩, hq⟩ := hw
    let v := spatialPacketEmbedding d (spatialFromCoordinates x) (OAI.Analysis.PDE.Green.physicalSpatialProjection d w)
    refine ⟨v, ?_, ?_⟩
    · change OAI.Analysis.PDE.Green.physicalSpatialEquiv d v ∈ Icc 0 1 ×ˢ _
      rw [show v = OAI.Analysis.PDE.Green.physicalSpatialEmbedding d
        (spatialPiCoordinates d (spatialFromCoordinates x)) (OAI.Analysis.PDE.Green.physicalSpatialProjection d w)
        from spatialPacketEmbedding_eq_coordinates _ _ _]
      change OAI.Analysis.PDE.Green.physicalSpatialEquiv d ((OAI.Analysis.PDE.Green.physicalSpatialEquiv d).symm _) ∈ _
      rw [MeasurableEquiv.apply_symm_apply]
      exact ⟨(spatialPiCoordinates_mem_unitCube _).mpr hx, hq⟩
    · change spatialFiberEquiv L (spatialPacketEmbedding d (spatialFromCoordinates x)
        (OAI.Analysis.PDE.Green.physicalSpatialProjection d w)) = w
      rw [spatialPacketEmbedding_lattice, show (100 : ℝ) • R (spatialFromCoordinates x) =
        physicalSpatialRealVector d w from hxeq, ← physicalPacketSplit_symm,
        ← physicalPacketSplit_apply, MeasurableEquiv.symm_apply_apply]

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

theorem physicalNullHeight_on_closed_fiber (d : ℕ) (a : ℝ) (ha : 0 < a)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖)
    (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) : a ≤ ‖physicalNullHeight d x‖ := by
  apply (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (physicalToNullCurrentPoint d x).2 ha _ _).1
  · rwa [imaginaryTime_physicalToNullCurrentPoint]
  · rw [physicalFullDefining_eq_null] at hr
    exact hr.trans (by norm_num)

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

/-- Both extensions agree on a full neighborhood of every point in every
closed physical fiber. Thus all differential identities there are preserved. -/
theorem extendedPhysical_fields_eq_near {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v =ᶠ[𝓝 x] physicalLatticeCurrent R h a κ cR cI v ∧
    extendedPhysicalBackground d a ha =ᶠ[𝓝 x] physicalBackground d := by
  have hy := physicalNullHeight_on_closed_fiber d a ha x ht hr
  exact ⟨awayZeroExtension_eq_near a ha (contDiff_physicalNullHeight d).continuous _ hy,
    awayZeroExtension_eq_near a ha (contDiff_physicalNullHeight d).continuous _ hy⟩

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
-- module Solutions.OAIQ538LS.PDE_Concentration_ExtendedEnergy
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology Matrix.Norms.Elementwise

theorem combinedEnergyDensity_congr_germ {n s : ℕ} (e : Fin s → Quaternion ℝ) (lam : ℝ)
    {A A' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    {B B' u u' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s}
    (hA : A x = A' x) (hB : B =ᶠ[𝓝 x] B') (hu : u =ᶠ[𝓝 x] u') :
    OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x = OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A' B' u' x := by
  have hH (t : ℝ) : OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B' y + t * u' y) x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [hB, hu] with y hBy huy
    rw [hBy, huy]
  simp only [OAI.Analysis.PDE.Green.combinedEnergyDensity, OAI.Analysis.PDE.Green.spatialPencilEnergyDensity, hH, hA, hu.eq_of_nhds]

theorem physicalLatticeEnergyCell_fiber_defining_neg {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3}
    (hy : y ∈ (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) ⁻¹' physicalLatticeEnergyCell R a) :
    OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) < 0 := by
  rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell] at hy
  change physicalPacketSplit d y ∈ closedPhysicalSpatialCell R ×ˢ
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.energyComplexTime z) q < 0} at hy
  rw [physicalPacketSplit_apply] at hy
  simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, Set.mem_ofPred_eq] using hy.2

theorem extendedPhysical_fields_eq_near_fiber {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3}
    (hy : y ∈ (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z) ⁻¹' physicalLatticeEnergyCell R a) :
    extendedPhysicalLatticeCurrent R h a ha κ cR cI v =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)]
      physicalLatticeCurrent R h a κ cR cI v ∧
    extendedPhysicalBackground d a ha =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)]
      physicalBackground d := by
  apply extendedPhysical_fields_eq_near R h a ha κ cR cI v
  · simpa only [OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using ht
  · exact (physicalLatticeEnergyCell_fiber_defining_neg R a z hy).le

/-- The smooth extensions change neither term of the actual moving-fiber
energy. Equality holds without an integrability hypothesis. -/
theorem extendedPhysical_energy_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (extendedPhysicalLatticeCurrent R h a ha κ cR cI v)
      (fun x => lam * extendedPhysicalBackground d a ha x) u z =
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a)
      (physicalLatticeCurrent R h a κ cR cI v)
      (fun x => lam * physicalBackground d x) u z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  obtain ⟨hA, hB⟩ := extendedPhysical_fields_eq_near_fiber R h a ha κ cR cI v z ht hy
  apply combinedEnergyDensity_congr_germ e lam hA.eq_of_nhds _ Filter.EventuallyEq.rfl
  filter_upwards [hB] with x hx
  rw [hx]

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Localized_Divergence
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Localized Green infrastructure. Regularity of the defining function is
needed only where the flux is active; it may be degenerate away from the
support of a time test. The proof uses the same actual cutoff limit. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem regular_or_locally_zero_compact_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) {r q : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hreg : ∀ x ∈ K, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ q =ᶠ[𝓝 x] (fun _ => 0))
    (hz : ∀ x, r x = 0 → q x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ C * ‖r y‖ := by
  apply compact_local_bound hK
  intro x hx
  by_cases hrx : r x = 0
  · rcases hreg x hx hrx with h | h
    · exact regular_zero_local_bound hr hq h hrx hz
    · refine ⟨0, le_rfl, ?_⟩
      filter_upwards [h] with y hy
      simp only [hy, norm_zero, zero_mul, le_refl]
  · exact nonzero_local_bound hr.continuous hq.continuous hrx

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Localized_Green
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coordinate-invariant localized divergence and second Green identities. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem secondGreenFlux_eventually_zero
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) (u v : E → ℝ) (x : E)
    (hv : v =ᶠ[𝓝 x] (fun _ => 0)) :
    ∀ᶠ y in 𝓝 x, ∀ i, secondGreenFlux d K u v i y = 0 := by
  have hloc : ∀ᶠ y in 𝓝 x, v =ᶠ[𝓝 y] (fun _ => 0) := eventually_eventually_nhds.mpr hv
  filter_upwards [hloc] with y hy i
  apply secondGreenFlux_zero_of_test_jet d K u v y hy.eq_of_nhds
  rw [hy.fderiv_eq]
  simp

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_Faces
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Coordinate facts for cancellation of the auxiliary finite-box faces. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Dirichlet
open scoped Topology

theorem fullPhysicalProjection_spatial_coordinate_norm {d : ℕ}
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (i : Fin (d + 1)) (j : Fin 3) (hj : j ≠ 0) :
    ‖x (i.succ, j)‖ ≤ ‖(fullPhysicalProjection d x).2‖ := by
  let q := (fullPhysicalProjection d x).2 (finSuccEquiv d i)
  have hr : q.re = x (i.succ, 1) := by simp [q, fullPhysicalProjection]
  have hi : q.im = x (i.succ, 2) := by simp [q, fullPhysicalProjection]
  have hb : ‖q‖ ≤ ‖(fullPhysicalProjection d x).2‖ := by
    exact norm_le_pi_norm ((fullPhysicalProjection d x).2) (finSuccEquiv d i)
  fin_cases j
  · exact (hj rfl).elim
  · change ‖x (i.succ, 1)‖ ≤ ‖(fullPhysicalProjection d x).2‖
    rw [← hr, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm q).trans hb
  · change ‖x (i.succ, 2)‖ ≤ ‖(fullPhysicalProjection d x).2‖
    rw [← hi, Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm q).trans hb

theorem physical_face_coordinate {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    (euclideanCoordinates c).symm (i.insertNth t y) (c.symm i) = t := by
  have h := physical_euclideanCoordinates_apply c
    ((euclideanCoordinates c).symm (i.insertNth t y)) i
  simpa only [ContinuousLinearEquiv.apply_symm_apply, Fin.insertNth_apply_same] using h.symm

theorem euclideanCoordinates_symm_single_scalar
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (i : Fin (m + 1)) (t : ℝ) :
    (euclideanCoordinates c).symm (Pi.single i t) = t • EuclideanSpace.single (c.symm i) 1 := by
  have h : (Pi.single i t : Fin (m + 1) → ℝ) = t • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  rw [h, map_smul, euclideanCoordinates_symm_single]

theorem physical_spatial_faces_time_eq {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (i : Fin (m + 1)) (y : Fin m → ℝ) (a b : ℝ)
    (j : Fin (d + 1)) (s : Fin 3) (hci : c.symm i = (j.succ, s)) :
    timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth b y)) =
      timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth a y)) := by
  rw [insertNth_eq_add_single, map_add, euclideanCoordinates_symm_single_scalar, map_add,
    map_smul, hci]
  change _ + (b - a) • timeProjection (d + 1) 3 (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, s)) = _
  rw [timeProjection_coordinate_succ, smul_zero, add_zero]

theorem physical_time_face_notMem_tsupport {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (i : Fin (m + 1)) (y : Fin m → ℝ) (s : Fin 3) (hci : c.symm i = (0, s))
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} {L : ℝ}
    (hL : ∀ z ∈ tsupport η, -L < z (0, s) ∧ z (0, s) < L) :
    timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth L y)) ∉ tsupport η ∧
      timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth (-L) y)) ∉ tsupport η := by
  have hp (t : ℝ) :
      timeProjection (d + 1) 3 ((euclideanCoordinates c).symm (i.insertNth t y)) (0, s) = t := by
    change (euclideanCoordinates c).symm (i.insertNth t y) (0, s) = t
    rw [← hci]
    exact physical_face_coordinate c i y t
  constructor
  · intro h
    have hh := (hL _ h).2
    rw [hp] at hh
    exact (lt_irrefl _ hh)
  · intro h
    have hh := (hL _ h).1
    rw [hp] at hh
    exact (lt_irrefl _ hh)

/-- Real spatial faces cancel by periodicity; imaginary faces lie outside the
fiber; time faces lie outside the test support. -/
theorem physical_time_box_compatible_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1)) (L : ℝ)
    (R : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hL : ∀ z ∈ tsupport η, ∀ s, -L < z (0, s) ∧ z (0, s) < L)
    (hbounded : ∀ x, timeProjection (d + 1) 3 x ∈ tsupport η →
      R (fullPhysicalProjection d x) ≤ 0 → ‖(fullPhysicalProjection d x).2‖ ≤ 28)
    (F : (Fin (d + 2) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hperiod : ∀ p (j : Fin (d + 1)) x, F p (x + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) = F p x)
    (hzero : ∀ x, timeProjection (d + 1) 3 x ∉ tsupport η → ∀ p, F p x = 0) :
    CompatibleCellFaces c (physicalTimeBoxLower c L) (physicalTimeBoxUpper c L)
      (fun x => R (fullPhysicalProjection d x)) F := by
  intro i y hy
  by_cases hi : (c.symm i).1 = 0
  · apply Or.inr ∘ Or.inr
    have hci : c.symm i = (0, (c.symm i).2) := Prod.ext hi rfl
    have hz := physical_time_face_notMem_tsupport c i y (c.symm i).2 hci
      (fun z hz => hL z hz (c.symm i).2)
    constructor
    · simpa only [physicalTimeBoxUpper, hi, ite_true, if_true] using hzero _ hz.1 (c.symm i)
    · simpa only [physicalTimeBoxLower, hi, ite_true, if_true] using hzero _ hz.2 (c.symm i)
  · obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hi
    have hci : c.symm i = (j.succ, (c.symm i).2) := Prod.ext hj.symm rfl
    let xu := (euclideanCoordinates c).symm (i.insertNth (physicalTimeBoxUpper c L i) y)
    let xl := (euclideanCoordinates c).symm (i.insertNth (physicalTimeBoxLower c L i) y)
    have ht : timeProjection (d + 1) 3 xu = timeProjection (d + 1) 3 xl :=
      physical_spatial_faces_time_eq c i y _ _ j _ hci
    by_cases hs : (c.symm i).2 = 0
    · have hc0 : c.symm i = (j.succ, 0) := hci.trans (Prod.ext rfl hs)
      have hd : physicalTimeBoxUpper c L i - physicalTimeBoxLower c L i = 1 := by
        simp [physicalTimeBoxUpper, physicalTimeBoxLower, hi, hs]
      have hxeq : xu = xl + OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0) := by
        dsimp only [xu, xl]
        rw [insertNth_eq_add_single, hd, map_add, euclideanCoordinates_symm_single, hc0]
        rfl
      apply Or.inl
      change R (fullPhysicalProjection d xu) = R (fullPhysicalProjection d xl) ∧
        F (c.symm i) xu = F (c.symm i) xl
      rw [hxeq, fullPhysicalProjection_real_translation, hperiod]
      exact ⟨rfl, rfl⟩
    · by_cases hz : timeProjection (d + 1) 3 xu ∈ tsupport η
      · apply Or.inr ∘ Or.inl
        change 0 ≤ R (fullPhysicalProjection d xu) ∧ 0 ≤ R (fullPhysicalProjection d xl)
        have hxl : timeProjection (d + 1) 3 xl ∈ tsupport η := ht ▸ hz
        have hcu : xu (j.succ, (c.symm i).2) = 29 := by
          have h := physical_face_coordinate c i y (physicalTimeBoxUpper c L i)
          change xu (c.symm i) = physicalTimeBoxUpper c L i at h
          have h' : xu (c.symm i) = 29 := by
            simpa only [physicalTimeBoxUpper, hi, hs, ite_false, if_false] using h
          rw [hci] at h'
          exact h'
        have hcl : xl (j.succ, (c.symm i).2) = -29 := by
          have h := physical_face_coordinate c i y (physicalTimeBoxLower c L i)
          change xl (c.symm i) = physicalTimeBoxLower c L i at h
          have h' : xl (c.symm i) = -29 := by
            simpa only [physicalTimeBoxLower, hi, hs, ite_false, if_false] using h
          rw [hci] at h'
          exact h'
        constructor
        · by_contra hn
          have hb := hbounded xu hz (le_of_lt (lt_of_not_ge hn))
          have hc := fullPhysicalProjection_spatial_coordinate_norm xu j _ hs
          rw [hcu] at hc
          norm_num at hc
          linarith
        · by_contra hn
          have hb := hbounded xl hxl (le_of_lt (lt_of_not_ge hn))
          have hc := fullPhysicalProjection_spatial_coordinate_norm xl j _ hs
          rw [hcl] at hc
          norm_num at hc
          linarith
      · apply Or.inr ∘ Or.inr
        exact ⟨hzero xu hz _, hzero xl (fun h => hz (ht.symm ▸ h)) _⟩

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Physical_FluxFaces
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The actual current and determinant Green fluxes have compatible artificial
box faces: periodic real faces cancel and all other active faces miss the fiber. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise

theorem time_test_zero_off_tsupport {n s : ℕ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s} (hx : timeProjection n s x ∉ tsupport η) :
    (fun y => η (timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0) := by
  have hz : η =ᶠ[𝓝 (timeProjection n s x)] (fun _ => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hz.comp_tendsto ((timeProjection n s).continuous.tendsto x)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_LatticeFaces
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
  OAI.Analysis.Calculus.Quaternion OAI.LinearAlgebra.Moore
open scoped Topology

@[simp] theorem timeProjection_physicalCellPeriod {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 (physicalCellPeriod c R j) = 0 := by
  rw [physicalCellPeriod, physicalCellLatticeMap_timeProjection,
    ContinuousLinearEquiv.symm_apply_apply, OAI.Analysis.PDE.Green.timeProjection_coordinate_succ]

theorem physical_lattice_time_test_periodic {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (j : Fin (d + 1)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 (x + physicalCellPeriod c R j)) =
      η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x) := by
  rw [map_add, timeProjection_physicalCellPeriod, add_zero]

/-- On the genuine rotated side-100 torus, the Piola normal fluxes cancel
on real faces. The remaining faces are outside the fiber or test support. -/
theorem physical_lattice_compatible_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (H : ℝ)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hH : ∀ z ∈ tsupport η, ∀ s, -H < z (0, s) ∧ z (0, s) < H)
    (hbounded : ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η →
      r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) ≤ 0 → ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28)
    (F : (Fin (d + 2) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hperiod : ∀ p (j : Fin (d + 1)) x, F p (x + physicalCellPeriod c R j) = F p x)
    (hzero : ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∉ tsupport η → ∀ p, F p x = 0) :
    CompatibleLatticeFaces c (physicalCellLatticeMap c R)
      (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H)
      (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x)) F := by
  apply (compatibleLatticeFaces_iff_pullback _ _ _ _ _ _).mpr
  have hr : (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm
      (physicalCellLatticeMap c R (OAI.Analysis.PDE.Green.euclideanCoordinates c x))))) =
      (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x)) := by
    funext x
    rw [physicalCellLatticeMap_fullProjection, ContinuousLinearEquiv.symm_apply_apply]
  rw [hr]
  apply OAI.Analysis.PDE.Green.physical_time_box_compatible_faces c H r η hH hbounded
  · intro p j x
    exact pulledLatticeFlux_periodic c (physicalCellLatticeMap c R) F
      (OAI.Analysis.PDE.Dirichlet.coordinateVector (j.succ, 0)) (fun p x => hperiod p j x) p x
  · intro x hx p
    apply pulledLatticeFlux_zero
    intro q
    apply hzero _ _ q
    simpa only [physicalCellLatticeMap_timeProjection,
      ContinuousLinearEquiv.symm_apply_apply] using hx

theorem physical_lattice_secondGreen_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (H : ℝ)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hH : ∀ z ∈ tsupport η, ∀ s, -H < z (0, s) ∧ z (0, s) < H)
    (hbounded : ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η →
      r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) ≤ 0 → ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28)
    (K : (Fin (d + 2) × Fin 3) → (Fin (d + 2) × Fin 3) → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hK : ∀ p q j x, K p q (x + physicalCellPeriod c R j) = K p q x)
    (hu : ∀ j x, u (x + physicalCellPeriod c R j) = u x) :
    CompatibleLatticeFaces c (physicalCellLatticeMap c R)
      (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H)
      (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x))
      (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector K u (fun x => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x))) := by
  apply physical_lattice_compatible_faces c R H r η hH hbounded
  · intro p j x
    exact OAI.Analysis.PDE.Green.secondGreenFlux_periodic_add OAI.Analysis.PDE.Dirichlet.coordinateVector K u _ (physicalCellPeriod c R j)
      (fun p q => hK p q j) (hu j) (physical_lattice_time_test_periodic c R η j) p x
  · intro x hx p
    exact (OAI.Analysis.PDE.Green.secondGreenFlux_eventually_zero OAI.Analysis.PDE.Dirichlet.coordinateVector K u _ x
      (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hx)).self_of_nhds p

theorem physical_lattice_cofactor_faces {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (H : ℝ)
    (r : (ℂ × (Option (Fin d) → ℂ)) → ℝ) (η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ)
    (hH : ∀ z ∈ tsupport η, ∀ s, -H < z (0, s) ∧ z (0, s) < H)
    (hbounded : ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η →
      r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x) ≤ 0 → ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28)
    (e : Fin 3 → Quaternion ℝ) (B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    (hB : ∀ j x, B (x + physicalCellPeriod c R j) = B x)
    (hu : ∀ j x, u (x + physicalCellPeriod c R j) = u x) (t : ℝ) :
    CompatibleLatticeFaces c (physicalCellLatticeMap c R)
      (OAI.Analysis.PDE.Green.physicalTimeBoxLower c H) (OAI.Analysis.PDE.Green.physicalTimeBoxUpper c H)
      (fun x => r (OAI.Analysis.PDE.Green.fullPhysicalProjection d x))
      (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor (d + 2)
          (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q)
        u (fun x => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x))) := by
  apply physical_lattice_secondGreen_faces c R H r η hH hbounded _ u _ hu
  intro p q j x
  rw [OAI.Analysis.PDE.Green.quaternionHessian_periodic_add e (fun y => B y + t * u y)
    (physicalCellPeriod c R j) (fun y => by rw [hB j y, hu j y])]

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
-- module Solutions.OAIQ538LS.PDE_Green_WeightedFlux
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Weighted small-flux estimates for time test functions. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem normalCutoffWeight_weighted_flux_bound {m : ℕ} (a b : Fin (m + 1) → ℝ)
    {r q v : (Fin (m + 1) → ℝ) → ℝ} (hr : Continuous r) (hv : Continuous v)
    {ε C W : ℝ} (hε : 0 ≤ ε)
    (hq : ∀ x ∈ Icc a b, ‖q x‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hW : ∀ k : ℕ, (∫ x in Icc a b, normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (k : ℕ) :
    ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖ ≤
      ε * W + ∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * C := by
  have hw : Continuous (fun x => ε * (normalCutoffWeight (r x) k * ‖v x‖)) :=
    continuous_const.mul (((continuous_normalCutoffWeight k).comp hr).mul hv.norm)
  have hs : Continuous (fun x => transitionSlope (-((k : ℝ) + 1) * r x) * C) :=
    (continuous_transitionSlope.comp (continuous_const.mul hr)).mul continuous_const
  have hbound : ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖ ≤
      ∫ x in Icc a b, ε * (normalCutoffWeight (r x) k * ‖v x‖) +
        transitionSlope (-((k : ℝ) + 1) * r x) * C := by
    apply norm_integral_le_of_norm_le (hw.add hs).integrableOn_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul, Real.norm_of_nonneg (normalCutoffWeight_nonneg (r x) k)]
    calc
      _ ≤ normalCutoffWeight (r x) k * (ε * ‖v x‖ + C * ‖r x‖) :=
        mul_le_mul_of_nonneg_left (hq x hx) (normalCutoffWeight_nonneg (r x) k)
      _ = _ := by
        dsimp only [Pi.add_apply]
        rw [← normalCutoffWeight_mul_norm]
        ring
  rw [integral_add hw.integrableOn_Icc hs.integrableOn_Icc, integral_const_mul] at hbound
  exact hbound.trans (add_le_add (mul_le_mul_of_nonneg_left (hW k) hε) le_rfl)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Localized_Flux
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Quantitative small-flux estimates localized to an active time test. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem regular_boundary_eventual_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r q : E → ℝ} {x : E} {B : ℝ}
    (hr : ContDiff ℝ 1 r) (hq : ContDiff ℝ 1 q)
    (hrne : fderiv ℝ r x ≠ 0) (hrx : r x = 0)
    (hz : ∀ᶠ y in 𝓝 x, r y = 0 → ‖q y‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ B + C * ‖r y‖ := by
  let r' := fderiv ℝ r x
  let hsurj := OAI.Analysis.PDE.Dirichlet.real_linear_form_range_top r' hrne
  let φ := (hr.hasStrictFDerivAt (by norm_num) (x := x)).implicitFunctionDataOfComplemented
    r r' hsurj r'.ker_closedComplemented_of_finiteDimensional_range
  have hzero : ∀ᶠ y in 𝓝 φ.pt, φ.leftFun y = φ.leftFun φ.pt → ‖q y‖ ≤ B := by
    change ∀ᶠ y in 𝓝 x, r y = r x → ‖q y‖ ≤ B
    exact hz.mono (fun y hy hyr => hy (hyr.trans hrx))
  simpa only [φ, HasStrictFDerivAt.implicitFunctionDataOfComplemented, hrx, sub_zero]
    using implicit_boundary_local_bound φ (hq.hasStrictFDerivAt (by norm_num)) hzero

theorem compact_offset_local_bound
    {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K) {q r g : E → ℝ}
    (hlocal : ∀ x ∈ K, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ y in 𝓝 x, ‖q y‖ ≤ g y + C * ‖r y‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K, ‖q y‖ ≤ g y + C * ‖r y‖ := by
  classical
  choose C hC hloc using hlocal
  let U (x : E) (hx : x ∈ K) : Set E := {y | ‖q y‖ ≤ g y + C x hx * ‖r y‖}
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' U hloc
  refine ⟨∑ x ∈ t, C x x.property, Finset.sum_nonneg (fun x _ => hC x x.property), ?_⟩
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (ht hy)
  have hle : C x x.property ≤ ∑ z ∈ t, C z z.property :=
    Finset.single_le_sum (f := fun z : K => C z z.property) (fun z _ => hC z z.property) hx
  exact hxy.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))

theorem localized_product_boundary_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} (hK : IsCompact K) {r q₀ q₁ v : E → ℝ}
    (hr : ContDiff ℝ 1 r) (hq₀ : ContDiff ℝ 1 q₀) (hq₁ : ContDiff ℝ 1 q₁)
    (hv : Continuous v) {ε : ℝ} (hε : 0 ≤ ε)
    (hloc : ∀ x ∈ K, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ (∀ᶠ y in 𝓝 x, r y = 0 → ‖q₀ y‖ ≤ ε) ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → q₁ y = 0)) ∨
      (v =ᶠ[𝓝 x] (fun _ => 0)) ∧ (q₁ =ᶠ[𝓝 x] (fun _ => 0))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K,
      ‖v x * q₀ x + q₁ x‖ ≤ ε * ‖v x‖ + C * ‖r x‖ := by
  apply compact_offset_local_bound hK
  intro x hx
  by_cases hrx : r x = 0
  · rcases hloc x hx hrx with ⟨hreg, hzero, hone⟩ | ⟨hzero, hone⟩
    · obtain ⟨C₀, hC₀, hc₀⟩ := regular_boundary_eventual_bound hr hq₀ hreg hrx hzero
      have hone' : ∀ᶠ y in 𝓝 x, r y = 0 → ‖q₁ y‖ ≤ 0 := by
        filter_upwards [hone] with y hy hyr
        simp only [hy hyr, norm_zero, le_refl]
      obtain ⟨C₁, hC₁, hc₁⟩ := regular_boundary_eventual_bound hr hq₁ hreg hrx hone'
      have hV : ∀ᶠ y in 𝓝 x, ‖v y‖ < ‖v x‖ + 1 :=
        hv.norm.continuousAt.eventually (gt_mem_nhds (by linarith))
      refine ⟨C₀ * (‖v x‖ + 1) + C₁, by positivity, ?_⟩
      filter_upwards [hc₀, hc₁, hV] with y hy₀ hy₁ hyV
      calc
        ‖v y * q₀ y + q₁ y‖ ≤ ‖v y‖ * ‖q₀ y‖ + ‖q₁ y‖ := by
          simpa only [norm_mul] using norm_add_le (v y * q₀ y) (q₁ y)
        _ ≤ ‖v y‖ * (ε + C₀ * ‖r y‖) + (0 + C₁ * ‖r y‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hy₀ (norm_nonneg _)) hy₁
        _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_right hyV.le (mul_nonneg hC₀ (norm_nonneg (r y)))]
    · refine ⟨0, le_rfl, ?_⟩
      filter_upwards [hzero, hone] with y hyv hyq
      simp only [hyv, hyq, zero_mul, add_zero, norm_zero, mul_zero, le_refl]
  · obtain ⟨C, hC, hc⟩ := nonzero_local_bound hr.continuous
      ((hv.mul hq₀.continuous).add hq₁.continuous) hrx
    refine ⟨C, hC, hc.mono (fun y hy => ?_)⟩
    exact hy.trans (le_add_of_nonneg_left (mul_nonneg hε (norm_nonneg _)))

theorem weighted_small_divergence_of_normal_bound {m : ℕ}
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r v : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b, normalCutoffWeight (r x) k * ‖v x‖) ≤ W)
    (hbound : ∀ x ∈ Icc a b, ‖∑ i, fderiv ℝ r x (Pi.single i 1) * F i x‖ ≤
      ε * ‖v x‖ + C * ‖r x‖)
    (hface : CompatibleBoxFaces a b r F) :
    ‖∫ x in (Icc a b) ∩ {x | r x < 0}, ∑ i, fderiv ℝ (F i) x (Pi.single i 1)‖ ≤ ε * W := by
  let q := fun x => ∑ i, fderiv ℝ r x (Pi.single i 1) * F i x
  let divF := fun x => ∑ i, fderiv ℝ (F i) x (Pi.single i 1)
  have hdc : Continuous divF := continuous_finsetSum _
    (fun i _ => continuous_directional (hF i) (Pi.single i 1))
  have ht := integral_boundaryCutoff_inter_tendsto (μ := volume) (K := Icc a b)
    hr.continuous hdc hdc.integrableOn_Icc
  have hnorm : Tendsto (fun k : ℕ => ‖∫ x in Icc a b, normalCutoffWeight (r x) k * q x‖)
      atTop (𝓝 ‖∫ x in (Icc a b) ∩ {x | r x < 0}, divF x‖) := by
    simpa only [divF, cutoff_divergence_formula a b hab F hF hr hface] using ht.norm
  have hres := integral_transitionSlope_tendsto_zero (μ := volume) (S := Icc a b)
    hr.continuous (continuous_const : Continuous (fun _ : Fin (m + 1) → ℝ => C)).integrableOn_Icc
  have hright : Tendsto (fun k : ℕ => ε * W +
      ∫ x in Icc a b, transitionSlope (-((k : ℝ) + 1) * r x) * C)
      atTop (𝓝 (ε * W)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hres
  exact le_of_tendsto_of_tendsto' hnorm hright
    (fun k => normalCutoffWeight_weighted_flux_bound a b hr.continuous hv hε hbound hW k)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_SmallGreen
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The quantitative second Green identity on periodic cells. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory

section NormalFlux
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

theorem contDiff_normalRealFlux (d : ι → E) (K : ι → ι → E → ℝ)
    {r u : E → ℝ} (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (normalRealFlux d K r u) :=
  ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul
      (contDiff_realFlux d K hK hu i))

theorem secondGreenFlux_normal_decomposition (d : ι → E) (K : ι → ι → E → ℝ)
    (r u v : E → ℝ) (x : E) :
    (∑ i, fderiv ℝ r x (d i) * secondGreenFlux d K u v i x) =
      v x * (-normalRealFlux d K r u x) + u x * normalRealFlux d K r v x := by
  calc
    _ = u x * normalRealFlux d K r v x - v x * normalRealFlux d K r u x := by
      simp only [normalRealFlux, secondGreenFlux, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by ring

end NormalFlux

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Localized_SmallGreen
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The quantitative Green estimate with boundary data localized to the test. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter _root_.MeasureTheory
open scoped Topology

theorem realFlux_divergence_at
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) {v : E → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j)) (hv : ContDiff ℝ 2 v) (x : E)
    (hdiv : ∀ j, ∑ i, fderiv ℝ (K i j) x (d i) = 0) :
    (∑ i, fderiv ℝ (realFlux d K v i) x (d i)) =
      ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j) := by
  simp_rw [fderiv_realFlux d K hK hv, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => fderiv ℝ (K i j) x (d i) * fderiv ℝ v x (d j))]
  simp only [← Finset.sum_mul, hdiv, zero_mul, Finset.sum_const_zero, zero_add]

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_NormalPairing
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.timeProjection_physicalCellPeriod _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The real conormal flux equals the quaternionic normal-row pairing. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise

theorem realCoefficients_bilinear {n s : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (e : Fin s → Quaternion ℝ)
    (ξ η : Fin n × Fin s → ℝ) :
    (∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e A p q * (ξ p * η q)) =
      ((star (OAI.Analysis.Calculus.Quaternion.gradientMap e ξ) ᵥ* A) ⬝ᵥ OAI.Analysis.Calculus.Quaternion.gradientMap e η).re := by
  simp only [dotProduct, Matrix.vecMul, OAI.Analysis.Calculus.Quaternion.gradientMap, Pi.star_apply, star_sum,
    Quaternion.star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, OAI.LinearAlgebra.Moore.quaternion_re_sum, Quaternion.re_smul, OAI.Analysis.Calculus.Quaternion.realCoefficients,
    Fintype.sum_prod_type, smul_eq_mul]
  symm
  calc
    _ = ∑ j, ∑ i, ∑ α, ∑ β,
        ξ (i, α) * (η (j, β) * (star (e α) * A i j * e β).re) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro β _
      ring
    _ = ∑ i, ∑ j, ∑ α, ∑ β,
        ξ (i, α) * (η (j, β) * (star (e α) * A i j * e β).re) := by
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ α, ∑ j, ∑ β,
        ξ (i, α) * (η (j, β) * (star (e α) * A i j * e β).re) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro β _
      ring

theorem normalRealFlux_quaternion {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x =
      ((star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x) ⬝ᵥ OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x).re := by
  change normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x =
    ((star (OAI.Analysis.Calculus.Quaternion.gradientMap e (fun p => fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p))) ᵥ* A x) ⬝ᵥ
      OAI.Analysis.Calculus.Quaternion.gradientMap e (fun p => fderiv ℝ u x (OAI.Analysis.PDE.Dirichlet.coordinateVector p))).re
  rw [← realCoefficients_bilinear]
  simp only [normalRealFlux, realFlux, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem norm_quaternion_re_le (q : Quaternion ℝ) : ‖q.re‖ ≤ ‖q‖ := by
  simpa only [Quaternion.inner_def, star_one, mul_one, norm_one, mul_one] using
    norm_inner_le_norm (𝕜 := ℝ) q (1 : Quaternion ℝ)

theorem quaternion_dotProduct_norm_le {ι : Type*} [Fintype ι]
    (u v : ι → Quaternion ℝ) :
    ‖u ⬝ᵥ v‖ ≤ (Fintype.card ι : ℝ) * ‖u‖ * ‖v‖ := by
  classical
  calc
    _ ≤ ∑ i, ‖u i * v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖u‖ * ‖v‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem normalRealFlux_norm_le {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
    ‖normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x‖ ≤
      (n : ℝ) * ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x‖ * ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ := by
  rw [normalRealFlux_quaternion]
  exact (norm_quaternion_re_le _).trans (by
    simpa using quaternion_dotProduct_norm_le
      (star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x) (OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x))

theorem normalRealFlux_bound {n s : ℕ} (e : Fin s → Quaternion ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    {ε G : ℝ} (hrow : ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ᵥ* A x‖ ≤ ε)
    (hgrad : ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G) :
    ‖normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u x‖ ≤
      (n : ℝ) * ε * G := by
  apply (normalRealFlux_norm_le e A r u x).trans
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hrow hgrad (norm_nonneg _) ((norm_nonneg _).trans hrow)) (Nat.cast_nonneg n)

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Localized_Boundary
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.timeProjection_physicalCellPeriod _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Pointwise boundary cancellation needs zero Dirichlet data only locally.
This permits compact time tests and an arbitrary extension away from them. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Green

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise

theorem secondGreenFlux_tangent_local
    {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype I]
    (d : I → E) (K : I → I → E → ℝ) {r u v : E → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 2 u) (x : E) (hx : r x = 0)
    (huz : ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0)
    (hnormal : (∑ i, ∑ j, K i j x *
      (fderiv ℝ r x (d i) * fderiv ℝ r x (d j))) = 0) :
    (∑ i, fderiv ℝ r x (d i) * secondGreenFlux d K u v i x) = 0 := by
  by_cases hd : fderiv ℝ r x = 0
  · simp only [hd, _root_.zero_apply, zero_mul, Finset.sum_const_zero]
  have hz : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0 :=
    huz.mono (fun y hy hyr => hy (hyr.trans hx))
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor
    (hr.hasStrictFDerivAt (by norm_num)) hd (hu.differentiable (by norm_num) x) hz
  have hux : u x = 0 := huz.self_of_nhds hx
  have hflux (i : I) : secondGreenFlux d K u v i x =
      -v x * (∑ j, K i j x * (a * fderiv ℝ r x (d j))) := by
    unfold secondGreenFlux
    rw [hux, zero_mul, zero_sub]
    simp only [realFlux, ha, _root_.smul_apply, smul_eq_mul]
    ring
  calc
    _ = -(v x * a) * (∑ i, ∑ j, K i j x *
        (fderiv ℝ r x (d i) * fderiv ℝ r x (d j))) := by
      simp only [hflux, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := by rw [hnormal]; ring

theorem boundary_pencil_tangential_kernel_local {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (t : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hrne : fderiv ℝ r x ≠ 0) (hx : r x = 0)
    (huz : ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) (v : Fin n → Quaternion ℝ)
    (hRv : OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ v = 0)
    (hBv : OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ v = 0)
    (horth : star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ v = 0) :
    ∃ a : Quaternion ℝ, OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x *ᵥ v =
      fun i => OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * a := by
  have hz : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0 :=
    huz.mono (fun y hy hyr => hy (hyr.trans hx))
  obtain ⟨a, ha⟩ := OAI.Analysis.PDE.Dirichlet.level_set_gradient_factor (hr.hasStrictFDerivAt (by norm_num))
    hrne (hu.differentiable (by norm_num) x) hz
  obtain ⟨l, hl⟩ := OAI.Analysis.PDE.Dirichlet.boundary_quaternionHessian_decomposition e hr hu hrne hz ha
  refine ⟨t • (star l ⬝ᵥ v), ?_⟩
  rw [quaternionHessian_add_mul e hB hu t x, hl]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hBv, hRv,
    quaternion_tensor_mulVec, horth, mul_zero, smul_zero, zero_add]
  funext i
  change t • (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * (star l ⬝ᵥ v) + 0) =
    OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i * (t • (star l ⬝ᵥ v))
  rw [add_zero]
  exact (mul_smul_comm t (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x i) (star l ⬝ᵥ v)).symm

theorem boundary_pencil_normal_cofactor_zero_local {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (t : ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (hx : r x = 0)
    (huz : ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0)
    (hcommon : ∃ v : Fin n → Quaternion ℝ, v ≠ 0 ∧
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ v = 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ v = 0 ∧
      star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ v = 0) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x))
      (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x)).re = 0 := by
  by_cases hd : fderiv ℝ r x = 0
  · have hg : OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x = 0 := by
      funext i
      simp [OAI.Analysis.PDE.Dirichlet.quaternionGradient, OAI.Analysis.Calculus.Quaternion.gradientMap, OAI.Analysis.PDE.Dirichlet.realGradient, hd]
    simp [hg, OAI.Analysis.PDE.Dirichlet.quaternionForm]
  obtain ⟨v, hv, hRv, hBv, horth⟩ := hcommon
  obtain ⟨a, ha⟩ := boundary_pencil_tangential_kernel_local e hr hu hB t x hd hx huz v hRv hBv horth
  exact OAI.LinearAlgebra.Moore.mooreCofactor_normal_zero_of_tangential_kernel _
    (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e (hB.add (contDiff_const.mul hu)).contDiffAt)
    _ v hv horth a ha

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_Localized_Laplacian
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The weak determinant-energy identity with all boundary hypotheses
localized to the test and spatial positivity only where its Laplacian is active. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem mooreDifferential_zero_direction (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : OAI.LinearAlgebra.Moore.mooreDifferential n A 0 = 0 :=
  (OAI.LinearAlgebra.Moore.mooreDifferentialLinear n A).map_zero

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Green_WeakPropagation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Distributional propagation of the actual combined moving-fiber energy. -/

noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem reverse_sub_le_of_norm_sub_le {x y c : ℝ} (h : ‖x - y‖ ≤ c) : y - x ≤ c := by
  have hh := neg_le_abs (x - y)
  rw [← Real.norm_eq_abs] at hh
  linarith

end OAI.Analysis.PDE.Green
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_ExtendedCurrentFacts
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

theorem extendedPhysicalLatticeCurrent_isHermitian {d : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (extendedPhysicalLatticeCurrent R h a ha κ cR cI v x).IsHermitian := by
  by_cases hx : physicalNullHeight d x = 0
  · have hz := (awayZeroCutoff_eq_zero_near a ha).eq_of_nhds
    simp only [extendedPhysicalLatticeCurrent, awayZeroExtension, hx, hz, Pi.zero_apply,
      zero_smul]
    exact isHermitian_zero
  · have hA := physicalLatticeCurrent_isHermitian R h a hh κ cR cI v x hx
    change (awayZeroCutoff a ha (physicalNullHeight d x) •
      physicalLatticeCurrent R h a κ cR cI v x)ᴴ = _
    apply funext
    intro i
    apply funext
    intro j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Quaternion.star_smul]
    exact congrArg (fun q : Quaternion ℝ => awayZeroCutoff a ha (physicalNullHeight d x) • q)
      (congrFun (congrFun hA i) j)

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

theorem physicalNullHeight_ne_zero_on_domain {d : ℕ} {a : ℝ} (ha : 0 < a)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3} (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
    physicalNullHeight d x ≠ 0 :=
  norm_pos_iff.mp (ha.trans_le (physicalNullHeight_on_closed_fiber d a ha x hx.1.1.le hx.2.le))

theorem extendedPhysicalBackground_scaled_hessian {d : ℕ} (a : ℝ) (ha : 0 < a)
    (lam : ℝ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * extendedPhysicalBackground d a ha y) x =
      lam • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x := by
  have hg := awayZeroExtension_eq_near a ha (contDiff_physicalNullHeight d).continuous
    (physicalBackground d) (physicalNullHeight_on_closed_fiber d a ha x ht hr)
  rw [show (fun y => lam * extendedPhysicalBackground d a ha y) =
    (fun y => lam • extendedPhysicalBackground d a ha y) from rfl,
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_smul OAI.Analysis.Calculus.Quaternion.threeSlots ((contDiff_extendedPhysicalBackground d a ha).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))]
  change extendedPhysicalBackground d a ha =ᶠ[𝓝 x] physicalBackground d at hg
  rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.threeSlots hg]

theorem physicalBackground_hessian_posSemidef {d : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
    (hx : physicalNullHeight d x ≠ 0) :
    (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x)).PosSemidef := by
  rw [physicalBackground_hessian_rank_one d x hx, OAI.LinearAlgebra.Moore.complexify_real_smul]
  exact (OAI.LinearAlgebra.Moore.complexify_outer_posSemidef _).smul (by norm_num)

end OAI.Analysis.PDE.Concentration
end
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

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_PeriodBasis
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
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

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_FullSplit
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff

theorem fullPhysicalSplit_snd_fst (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    (fullPhysicalSplit d x).2.1 = OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x := OAI.Analysis.PDE.Green.timeSpaceEquiv_fst _ _ _

theorem fullPhysicalSplit_symm (d : ℕ) (p : Fin (d + 1) → ℝ)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (q : Option (Fin d) → ℂ) :
    (fullPhysicalSplit d).symm (p, z, q) =
      OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z (OAI.Analysis.PDE.Green.physicalSpatialEmbedding d p q) := OAI.Analysis.PDE.Green.timeSpaceEquiv_symm_apply _ _ _ _

theorem fullPhysicalSplit_fullProjection (d : ℕ) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    OAI.Analysis.PDE.Green.fullPhysicalProjection d x =
      (OAI.Analysis.PDE.Green.energyComplexTime (fullPhysicalSplit d x).2.1, (fullPhysicalSplit d x).2.2) := by
  obtain ⟨⟨p, z, q⟩, rfl⟩ := (fullPhysicalSplit d).symm.surjective x
  rw [ContinuousLinearEquiv.apply_symm_apply, fullPhysicalSplit_symm,
    OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber, OAI.Analysis.PDE.Green.physicalSpatialProjection_embedding]

theorem fullPhysicalSplit_period {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (j : Fin (d + 1)) :
    (fullPhysicalSplit d).symm (packetSpatialBasis R j, 0) = physicalCellPeriod c R j := by
  rw [show (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) = (0, 0) from rfl,
    fullPhysicalSplit_symm, ← physicalSpatialSplit_symm, packetSpatialBasis_period]
  rw [spatial_coordinateVector_eq_packetEmbedding, spatialPacketEmbedding_lattice]
  have he := fiberEmbedding_add_packetEmbedding_real (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) ((100 : ℝ) • R (EuclideanSpace.single (finSuccEquiv d j) 1))
  have hz : OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 0 0 = 0 := by
    ext ⟨i, α⟩
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [OAI.Analysis.PDE.Green.fiberEmbedding_apply_zero, OAI.Analysis.PDE.Green.fiberEmbedding_apply_succ, PiLp.zero_apply]
  simpa only [zero_add, hz, zero_sub, physicalCellPeriod_eq] using he

theorem latticePeriodic_full_of_cell_period {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (fullPhysicalSplit d) (packetSpatialBasis R) u := by
  apply latticePeriodic_of_basis_periods
  intro j
  rw [fullPhysicalSplit_period c R j]
  exact hp j

theorem cell_period_of_latticePeriodic_full {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (fullPhysicalSplit d) (packetSpatialBasis R) u)
    (j : Fin (d + 1)) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) :
    u (x + physicalCellPeriod c R j) = u x := by
  let z : Submodule.span ℤ (range (packetSpatialBasis R)) :=
    ⟨packetSpatialBasis R j, Submodule.subset_span (mem_range_self j)⟩
  have he : x + physicalCellPeriod c R j = (fullPhysicalSplit d).symm
      (((fullPhysicalSplit d) x).1 + (z : Fin (d + 1) → ℝ), ((fullPhysicalSplit d) x).2) := by
    rw [← fullPhysicalSplit_period c R j]
    apply (fullPhysicalSplit d).injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> simp [z]
  rw [he]
  exact hp x z

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_WeightedLattice
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set _root_.MeasureTheory OAI.Analysis.PDE.Green

theorem integral_linear_image {m : ℕ}
    (L : (Fin m → ℝ) ≃L[ℝ] (Fin m → ℝ)) {S : Set (Fin m → ℝ)}
    (hS : MeasurableSet S) (f : (Fin m → ℝ) → ℝ) :
    (∫ x in L '' S, f x) = |L.toLinearEquiv.toLinearMap.det| * ∫ y in S, f (L y) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := fun x => L x) (f' := fun _ => L.toContinuousLinearMap) (s := S) hS
    (fun x hx => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    L.injective.injOn f
  rw [h]
  simp only [smul_eq_mul, integral_const_mul]
  rfl

/-- Quantitative Piola transport. The normal error is unchanged by the
linear chart; the only scale factor is its actual volume Jacobian. -/
theorem weighted_parallelepiped_divergence_bound {m : ℕ}
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) (hF : ContDiff ℝ 1 F)
    {r v : (Fin (m + 1) → ℝ) → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b, OAI.Analysis.PDE.Green.normalCutoffWeight (r (L x)) k * ‖v (L x)‖) ≤ W)
    (hbound : ∀ x ∈ L '' Icc a b, ‖fderiv ℝ r x (F x)‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hface : OAI.Analysis.PDE.Green.CompatibleBoxFaces a b (r ∘ L) (fun i x => linearPiola L F x i)) :
    ‖∫ x in L '' Icc a b ∩ {x | r x < 0}, coordinateDivergence F x‖ ≤
      |L.toLinearEquiv.toLinearMap.det| * (ε * W) := by
  let G := linearPiola L F
  have hG := contDiff_linearPiola L hF
  have hG' (i) : ContDiff ℝ 1 (fun x => G x i) :=
    (ContinuousLinearMap.proj i : (Fin (m + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp hG
  have hbound' (x : Fin (m + 1) → ℝ) (hx : x ∈ Icc a b) :
      ‖∑ i, fderiv ℝ (r ∘ L) x (Pi.single i 1) * G x i‖ ≤
        ε * ‖v (L x)‖ + C * ‖r (L x)‖ := by
    rw [sum_fderiv_coordinate_mul]
    rw [fderiv_linearPiola_normal L F (hr.differentiable (by norm_num) _)]
    exact hbound _ (mem_image_of_mem L hx)
  have hz := OAI.Analysis.PDE.Green.weighted_small_divergence_of_normal_bound a b hab
    (fun i x => G x i) hG' (hr.comp L.contDiff) (hv.comp L.continuous) hε hW hbound' hface
  have hd (x : Fin (m + 1) → ℝ) :
      (∑ i, fderiv ℝ (fun y => G y i) x (Pi.single i 1)) = coordinateDivergence F (L x) := by
    rw [← coordinateDivergence_eq_components (hG.differentiable (by norm_num) x)]
    exact coordinateDivergence_linearPiola L (hF.differentiable (by norm_num) _)
  simp_rw [hd] at hz
  have hset : L '' (Icc a b ∩ {x | r (L x) < 0}) = L '' Icc a b ∩ {x | r x < 0} := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, hrx⟩, rfl⟩
      exact ⟨mem_image_of_mem L hx, hrx⟩
    · rintro ⟨⟨x, hx, rfl⟩, hrx⟩
      exact ⟨x, ⟨hx, hrx⟩, rfl⟩
  have hS : MeasurableSet (Icc a b ∩ {x | r (L x) < 0}) :=
    measurableSet_Icc.inter ((isOpen_lt (hr.continuous.comp L.continuous) continuous_const).measurableSet)
  have hJ := integral_linear_image L hS (coordinateDivergence F)
  rw [← hset, hJ]
  rw [norm_mul, Real.norm_eq_abs, abs_abs]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

theorem weighted_euclidean_lattice_divergence_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r v : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 1 r) (hv : Continuous v)
    {ε W C : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))‖) ≤ W)
    (hbound : ∀ x ∈ euclideanLatticeCell c L a b,
      ‖∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x‖ ≤ ε * ‖v x‖ + C * ‖r x‖)
    (hface : CompatibleLatticeFaces c L a b r F) :
    ‖∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)‖ ≤
        |L.toLinearEquiv.toLinearMap.det| * (ε * W) := by
  let e := OAI.Analysis.PDE.Green.euclideanCoordinates c
  let G := latticeCoordinateField c F
  have hG : ContDiff ℝ 1 G := contDiff_pi.mpr (fun i => (hF (c.symm i)).comp e.symm.contDiff)
  have hdr (y w : Fin (m + 1) → ℝ) :
      fderiv ℝ (r ∘ e.symm) y w = fderiv ℝ r (e.symm y) (e.symm w) :=
    OAI.Analysis.PDE.Green.fderiv_comp_linear_apply e.symm.toContinuousLinearMap hr y w
  have hs (i) : e.symm (Pi.single i 1) = EuclideanSpace.single (c.symm i) 1 :=
    OAI.Analysis.PDE.Green.euclideanCoordinates_symm_single c i
  have hb (y : Fin (m + 1) → ℝ) (hy : y ∈ L '' Icc a b) :
      ‖fderiv ℝ (r ∘ e.symm) y (G y)‖ ≤ ε * ‖v (e.symm y)‖ + C * ‖r (e.symm y)‖ := by
    rw [← sum_fderiv_coordinate_mul]
    simp_rw [hdr, hs]
    change ‖∑ i, fderiv ℝ r (e.symm y) (EuclideanSpace.single (c.symm i) 1) *
      F (c.symm i) (e.symm y)‖ ≤ _
    rw [c.symm.sum_comp (fun i => fderiv ℝ r (e.symm y) (EuclideanSpace.single i 1) * F i (e.symm y))]
    exact hbound _ (by simpa [euclideanLatticeCell, e] using hy)
  have hz := weighted_parallelepiped_divergence_bound L a b hab G hG
    (hr.comp e.symm.contDiff) (hv.comp e.symm.continuous) hε hW hb hface
  have hd (y : Fin (m + 1) → ℝ) : coordinateDivergence G y =
      ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1) := by
    rw [coordinateDivergence_eq_components (hG.differentiable (by norm_num) y)]
    have hi (i : Fin (m + 1)) : fderiv ℝ (fun z => G z i) y (Pi.single i 1) =
        fderiv ℝ (F (c.symm i)) (e.symm y) (EuclideanSpace.single (c.symm i) 1) := by
      have heq : fderiv ℝ (fun z => F (c.symm i) (e.symm z)) y (Pi.single i 1) =
          fderiv ℝ (F (c.symm i)) (e.symm y) (e.symm (Pi.single i 1)) :=
        OAI.Analysis.PDE.Green.fderiv_comp_linear_apply e.symm.toContinuousLinearMap (hF (c.symm i)) y _
      exact heq.trans (congrArg (fderiv ℝ (F (c.symm i)) (e.symm y)) (hs i))
    simp_rw [hi]
    exact c.symm.sum_comp (fun i => fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1))
  simp_rw [hd] at hz
  have hme : MeasurePreserving e := OAI.Analysis.PDE.Green.measurePreserving_euclideanCoordinates c
  have hm := hme.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
    (fun y => ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1))
    (L '' Icc a b ∩ {y | r (e.symm y) < 0})
  have hEq : (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) =
      ∫ y in L '' Icc a b ∩ {y | r (e.symm y) < 0},
        ∑ i, fderiv ℝ (F i) (e.symm y) (EuclideanSpace.single i 1) := by
    simpa only [euclideanLatticeCell, Set.preimage_inter, Set.preimage_ofPred_eq, e.symm_apply_apply] using hm
  rw [hEq]
  exact hz

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Localized
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Green
open scoped Topology

theorem integral_divergence_euclidean_lattice_localized
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (F : ι → EuclideanSpace ℝ ι → ℝ) (hF : ∀ i, ContDiff ℝ 1 (F i))
    {r : EuclideanSpace ℝ ι → ℝ} (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, ∀ i, F i y = 0)
    (hzero : ∀ x, r x = 0 →
      ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x = 0)
    (hface : CompatibleLatticeFaces c L a b r F) :
    (∫ x in euclideanLatticeCell c L a b ∩ {x | r x < 0},
      ∑ i, fderiv ℝ (F i) x (EuclideanSpace.single i 1)) = 0 := by
  let q := fun x => ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) * F i x
  have hq : ContDiff ℝ 1 q := ContDiff.sum (fun i _ =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).mul (hF i))
  have hregq : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ q =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx hz
    rcases hreg x hx hz with h | h
    · exact Or.inl h
    · apply Or.inr
      filter_upwards [h] with y hy
      simp only [q, hy, mul_zero, Finset.sum_const_zero]
  have hcompact : IsCompact (euclideanLatticeCell c L a b) :=
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.image L.continuous)
  obtain ⟨C, hC0, hC⟩ := OAI.Analysis.PDE.Green.regular_or_locally_zero_compact_bound hcompact
    (hr.of_le (by norm_num)) hq hregq hzero
  have hh := weighted_euclidean_lattice_divergence_bound c L a b hab F hF
    (hr.of_le (by norm_num)) (continuous_const : Continuous (fun _ : EuclideanSpace ℝ ι => (0 : ℝ)))
    (ε := 0) (W := 0) (C := C) le_rfl (by intro k; simp)
    (by intro x hx; simpa only [norm_zero, mul_zero, zero_add] using hC x hx) hface
  apply norm_le_zero_iff.mp
  simpa only [zero_mul, mul_zero] using hh

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_LocalGreen
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Green
open scoped Topology

theorem real_operator_second_green_lattice_localized
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ i, fderiv ℝ r x (EuclideanSpace.single i 1) *
      OAI.Analysis.PDE.Green.secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v i x = 0)
    (hface : CompatibleLatticeFaces c L a b r
      (OAI.Analysis.PDE.Green.secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) ⊆ _)
  have hvF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hv
  have huF := OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hu
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i))
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (hvF i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K u i) x (d i))
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (huF i) (d i))))
  have hreg' : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ ∀ᶠ y in 𝓝 x, ∀ i, OAI.Analysis.PDE.Green.secondGreenFlux d K u v i y = 0 := by
    intro x hx hrx
    rcases hreg x hx hrx with h | h
    · exact Or.inl h
    · exact Or.inr (OAI.Analysis.PDE.Green.secondGreenFlux_eventually_zero d K u v x h)
  have he := integral_divergence_euclidean_lattice_localized c L a b hab
    (OAI.Analysis.PDE.Green.secondGreenFlux d K u v) (OAI.Analysis.PDE.Green.contDiff_secondGreenFlux d K hK hu hv) hr hreg' hzero hface
  change (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i) x (d i)) = 0 at he
  simp_rw [OAI.Analysis.PDE.Green.secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have heq := sub_eq_zero.mp he
  simpa only [OAI.Analysis.PDE.Green.realFlux_divergence d K hK hv hdiv,
    OAI.Analysis.PDE.Green.realFlux_divergence d K hK hu hdiv] using heq

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_LocalPencil
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.timeProjection_physicalCellPeriod _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The determinant-pencil identity with boundary assumptions localized to
the support of the time test. -/

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem quaternion_current_second_green_lattice_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hdiv : ∀ x j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ p, fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) *
      OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) u v p x = 0)
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      v x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hK (p q : Fin n × Fin s) : ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (OAI.Analysis.PDE.Green.realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) (q : Fin n × Fin s) :
      (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0 := by
    simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
    exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ (hdiv x) q
  have h := real_operator_second_green_lattice_localized c L a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd hreg hzero hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    OAI.Analysis.PDE.Green.realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h

theorem moore_cofactor_second_green_lattice_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {ψ r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hψ : ContDiff ℝ 3 ψ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hzero : ∀ x, r x = 0 → ∑ p, fderiv ℝ r x (OAI.Analysis.PDE.Dirichlet.coordinateVector p) *
      OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
        (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ y)) p q) u v p x = 0)
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) p q) u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  have hA : ContDiff ℝ 1 (fun x => OAI.LinearAlgebra.Moore.mooreCofactor n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e ψ x)) :=
    (OAI.LinearAlgebra.Moore.contDiff_mooreCofactor n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one e hψ)
  have h := quaternion_current_second_green_lattice_localized e c L a b hab hA
    (fun _ => OAI.LinearAlgebra.Moore.mooreCofactor_isHermitian n _)
    (fun x j => OAI.Analysis.Calculus.Quaternion.mooreCofactor_quaternionHessian_divergence e hψ.contDiffAt j)
    hu hv hr hreg hzero hface
  simpa only [OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hv.contDiffAt),
    OAI.LinearAlgebra.Moore.mooreCofactor_pairing n _ _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hu.contDiffAt)] using h

theorem pencil_second_green_lattice_localized {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 2 v) (t : ℝ)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, u x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      OAI.LinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x) := by
  apply moore_cofactor_second_green_lattice_localized e c L a b hab
    (hB.add (contDiff_const.mul hu)) (hu.of_le (by norm_num)) hv hr hreg _ hface
  intro x hx
  rcases hboundary x hx with ⟨hz, hc⟩ | hz
  · apply OAI.Analysis.PDE.Green.secondGreenFlux_tangent_local OAI.Analysis.PDE.Dirichlet.coordinateVector _ hr (hu.of_le (by norm_num)) x hx hz
    rw [OAI.Analysis.PDE.Green.realCoefficients_quadratic]
    exact OAI.Analysis.PDE.Green.boundary_pencil_normal_cofactor_zero_local e hr (hu.of_le (by norm_num))
      (hB.of_le (by norm_num)) t x hx hz hc
  · have hf := (OAI.Analysis.PDE.Green.secondGreenFlux_eventually_zero OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v x hz).self_of_nhds
    simp only [hf, mul_zero, Finset.sum_const_zero]

theorem determinant_pencil_variation_lattice_localized {n s m : ℕ}
    (e : Fin s → Quaternion ℝ) (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} (hr : ContDiff ℝ 2 r)
    (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B) (hv : ContDiff ℝ 3 v)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ v =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin n → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : ∀ t : ℝ, CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v)) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      ∫ t in (0 : ℝ)..1, u x * OAI.LinearAlgebra.Moore.mooreDifferential n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      (OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.LinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) ⊆ _)
  have hgreen (t : ℝ) := pencil_second_green_lattice_localized e c L a b hab hr hu hB
    (hv.of_le (by norm_num)) t hreg hboundary (hface t)
  simp_rw [OAI.Analysis.PDE.Green.quaternionHessian_add_mul e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] at hgreen ⊢
  have he := OAI.Analysis.PDE.Green.integrate_pencil_green hb hu.continuous hv.continuous
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hB)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hu)
    (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e hv) hgreen
  simpa only [OAI.Analysis.PDE.Energy.hessian_sum e (hB.of_le (by norm_num))
    (hu.of_le (by norm_num))] using he

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_LocalLaplacian
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.timeProjection_physicalCellPeriod _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem determinant_energy_weak_time_laplacian_lattice_localized {n s m : ℕ}
    (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {r u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hr : ContDiff ℝ 2 r) (hu : ContDiff ℝ 3 u) (hB : ContDiff ℝ 3 B)
    (hη : ContDiff ℝ 3 η)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hboundary : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hspatial : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    (hface : ∀ t : ℝ, CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x)))) :
    (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * OAI.Analysis.PDE.Green.spatialPencilEnergyDensity e B u x) =
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) *
      (OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x) -
        OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x)) := by
  have htest : ContDiff ℝ 3 (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) :=
    hη.comp (OAI.Analysis.PDE.Green.timeProjection n s).contDiff
  have hv := determinant_pencil_variation_lattice_localized e c L a b hab hr hu hB htest
    hreg hboundary hface
  rw [← hv]
  apply setIntegral_congr_fun ((measurableSet_euclideanLatticeCell c L a b).inter
    (isOpen_lt hr.continuous continuous_const).measurableSet)
  intro x hx
  dsimp only
  unfold OAI.Analysis.PDE.Green.spatialPencilEnergyDensity
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    simpa [uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using ht
  have hp : ContDiff ℝ 2 (fun y => B y + t * u y) :=
    (hB.of_le (by norm_num)).add (contDiff_const.mul (hu.of_le (by norm_num)))
  dsimp only
  by_cases hΔ : Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) = 0
  · rw [OAI.Analysis.PDE.Green.quaternionHessian_time_only e he (hη.of_le (by norm_num)), hΔ, zero_smul,
      OAI.Analysis.PDE.Green.mooreDifferential_zero_direction]
    ring
  · rw [OAI.Analysis.PDE.Green.mooreDifferential_time_test e he (hη.of_le (by norm_num)) _
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian e hp.contDiffAt) (hspatial x hx hΔ t ht')]
    ring

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_SmallGreen
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceC2HolderOfFactIsOpen _root_.OAI.Analysis.Normed.Function.Holder.instCompleteSpaceHolderMap _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.PDE.Green
open scoped Topology

theorem real_operator_second_green_lattice_localized_bound
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    (K : ι → ι → EuclideanSpace ℝ ι → ℝ) {r u v : EuclideanSpace ℝ ι → ℝ}
    (hK : ∀ i j, ContDiff ℝ 1 (K i j))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    (hKs : ∀ i j x, K i j x = K j i x)
    (hdiv : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ j, ∑ i, fderiv ℝ (K i j) x (EuclideanSpace.single i 1) = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    {ε W : ℝ} (hε : 0 ≤ ε)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖OAI.Analysis.PDE.Green.normalRealFlux (fun i => EuclideanSpace.single i 1) K r u y‖ ≤ ε) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleLatticeFaces c L a b r
      (OAI.Analysis.PDE.Green.secondGreenFlux (fun i => EuclideanSpace.single i 1) K u v)) :
    ‖(∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, u x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) -
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0}, v x *
      (∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))‖ ≤ |L.toLinearEquiv.toLinearMap.det| * (ε * W) := by
  let d : ι → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single i 1
  have hq₀ : ContDiff ℝ 1 (fun x => -OAI.Analysis.PDE.Green.normalRealFlux d K r u x) :=
    (OAI.Analysis.PDE.Green.contDiff_normalRealFlux d K hK hr hu).neg
  have hq₁ : ContDiff ℝ 1 (fun x => u x * OAI.Analysis.PDE.Green.normalRealFlux d K r v x) :=
    (hu.of_le (by norm_num)).mul (OAI.Analysis.PDE.Green.contDiff_normalRealFlux d K hK hr hv)
  have hloc : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → ‖-OAI.Analysis.PDE.Green.normalRealFlux d K r u y‖ ≤ ε) ∧
        (∀ᶠ y in 𝓝 x, r y = 0 → u y * OAI.Analysis.PDE.Green.normalRealFlux d K r v y = 0)) ∨
      (v =ᶠ[𝓝 x] (fun _ => 0)) ∧
      ((fun y => u y * OAI.Analysis.PDE.Green.normalRealFlux d K r v y) =ᶠ[𝓝 x] (fun _ => 0)) := by
    intro x hx hrx
    rcases hboundary x hx hrx with ⟨hreg, hlocal⟩ | hz
    · refine Or.inl ⟨hreg, ?_, ?_⟩
      · filter_upwards [hlocal] with y hy hyr
        simpa only [norm_neg] using (hy hyr).2
      · filter_upwards [hlocal] with y hy hyr
        simp only [(hy hyr).1, zero_mul]
    · refine Or.inr ⟨hz, ?_⟩
      filter_upwards [hz, OAI.Analysis.PDE.Green.secondGreenFlux_eventually_zero d K u v x hz] with y hyv hyF
      have hh := OAI.Analysis.PDE.Green.secondGreenFlux_normal_decomposition d K r u v y
      simp only [hyF, mul_zero, Finset.sum_const_zero, hyv, zero_mul, zero_add] at hh
      exact hh.symm
  have hcompact : IsCompact (euclideanLatticeCell c L a b) :=
    (OAI.Analysis.PDE.Green.euclideanCoordinates c).toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.image L.continuous)
  obtain ⟨C, hC, hbound⟩ := OAI.Analysis.PDE.Green.localized_product_boundary_bound hcompact
    (hr.of_le (by norm_num)) hq₀ hq₁ hv.continuous hε hloc
  have he := weighted_euclidean_lattice_divergence_bound c L a b hab
    (OAI.Analysis.PDE.Green.secondGreenFlux d K u v) (OAI.Analysis.PDE.Green.contDiff_secondGreenFlux d K hK hu hv)
    (hr.of_le (by norm_num)) hv.continuous hε hW
    (fun x hx => by
      rw [OAI.Analysis.PDE.Green.secondGreenFlux_normal_decomposition]
      exact hbound x hx) hface
  have hb := (isBounded_euclideanLatticeCell c L a b).subset
    (inter_subset_left : ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) ⊆ _)
  have hvi : IntegrableOn (fun x => u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i))
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hu.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hv i) (d i))))
  have hui : IntegrableOn (fun x => v x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K u i) x (d i))
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hv.continuous.mul
      (continuous_finsetSum _ (fun i _ => OAI.Analysis.PDE.Green.continuous_directional (OAI.Analysis.PDE.Green.contDiff_realFlux d K hK hu i) (d i))))
  change ‖∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
    ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.secondGreenFlux d K u v i) x (d i)‖ ≤ |L.toLinearEquiv.toLinearMap.det| * (ε * W) at he
  simp_rw [OAI.Analysis.PDE.Green.secondGreenFlux_divergence d K hK hu hv hKs] at he
  rw [integral_sub hvi hui] at he
  have hS : MeasurableSet ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) :=
    (measurableSet_euclideanLatticeCell c L a b).inter
      (isOpen_lt hr.continuous continuous_const).measurableSet
  have hvEq : (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      u x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K v i) x (d i)) =
      ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
        u x * ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ v) x (d i) (d j) := by
    apply setIntegral_congr_fun hS
    intro x hx
    rcases hdiv x hx with hd | hz
    · exact congrArg (fun t : ℝ => u x * t) (OAI.Analysis.PDE.Green.realFlux_divergence_at d K hK hv x hd)
    · have hfirst : fderiv ℝ v x = 0 := by simpa using hz.fderiv_eq (𝕜 := ℝ)
      have hsecond : fderiv ℝ (fderiv ℝ v) x = 0 := by
        simpa using (hz.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
      simp [OAI.Analysis.PDE.Green.fderiv_realFlux d K hK hv, hfirst, hsecond]
  have huEq : (∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      v x * ∑ i, fderiv ℝ (OAI.Analysis.PDE.Green.realFlux d K u i) x (d i)) =
      ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
        v x * ∑ i, ∑ j, K i j x * fderiv ℝ (fderiv ℝ u) x (d i) (d j) := by
    apply setIntegral_congr_fun hS
    intro x hx
    rcases hdiv x hx with hd | hz
    · exact congrArg (fun t : ℝ => v x * t) (OAI.Analysis.PDE.Green.realFlux_divergence_at d K hK hu x hd)
    · simp only [hz.eq_of_nhds, zero_mul]
  rw [hvEq, huEq] at he
  exact he

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_SmallCurrent
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.timeProjection_physicalCellPeriod _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! The time-test current identity with only local lateral boundary assumptions. -/

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Matrix.Norms.Elementwise Topology

theorem quaternion_current_second_green_lattice_localized_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → Matrix (Fin n) (Fin n) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hdiv : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (hr : ContDiff ℝ 2 r)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖v ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      v =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u v)) :
    ‖(∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e v x)) -
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      v x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤ |L.toLinearEquiv.toLinearMap.det| * ((n : ℝ) * ε * G * W) := by
  have hK (p q : Fin n × Fin s) :
      ContDiff ℝ 1 (fun x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) :=
    (OAI.Analysis.PDE.Green.realCoefficientCLM e p q).contDiff.comp hA
  have hKs (p q : Fin n × Fin s) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q = OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) q p :=
    (congrFun (congrFun (OAI.Analysis.Calculus.Quaternion.realCoefficients_isSymm e (A x) (hAh x)) p) q).symm
  have hd : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ q, (∑ p, fderiv ℝ (fun y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) = 0) ∨
      v =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx
    rcases hdiv x hx with h | h
    · apply Or.inl
      intro q
      simp_rw [OAI.Analysis.PDE.Green.fderiv_realCoefficient e _ _ (hA.differentiable (by norm_num) x)]
      exact OAI.Analysis.Calculus.Quaternion.realCoefficients_divergence_zero e _ h q
    · exact Or.inr h
  have hlocal : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖OAI.Analysis.PDE.Green.normalRealFlux OAI.Analysis.PDE.Dirichlet.coordinateVector (fun p q y => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A y) p q) r u y‖ ≤
          (n : ℝ) * ε * G) ∨ v =ᶠ[𝓝 x] (fun _ => 0) := by
    intro x hx hrx
    rcases hboundary x hx hrx with ⟨hreg, hlocal⟩ | hz
    · refine Or.inl ⟨hreg, ?_⟩
      filter_upwards [hlocal] with y hy hyr
      exact ⟨(hy hyr).1, OAI.Analysis.PDE.Green.normalRealFlux_bound e A r u y (hy hyr).2.1 (hy hyr).2.2⟩
    · exact Or.inr hz
  have h := real_operator_second_green_lattice_localized_bound c L a b hab
    (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) hK hu hv hr hKs hd
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hε) hG) hW hlocal hface
  have hform (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hf : ContDiff ℝ 2 f) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x) =
      ∑ p, ∑ q, OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q * OAI.Analysis.PDE.Dirichlet.realHessian f x p q :=
    OAI.Analysis.PDE.Green.realTrace_hessianMap (A x) e (OAI.Analysis.PDE.Dirichlet.realHessian f x) (OAI.Analysis.PDE.Dirichlet.realHessian_isSymm hf.contDiffAt)
  simpa only [hform u hu, hform v hv, OAI.Analysis.PDE.Dirichlet.realHessian, OAI.Analysis.PDE.Dirichlet.coordinateVector] using h

theorem current_time_test_lattice_localized_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hdiv : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hu : ContDiff ℝ 2 u) (hη : ContDiff ℝ 2 η) (hr : ContDiff ℝ 2 r)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖η (OAI.Analysis.PDE.Green.timeProjection n s ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x)))‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hface : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x)))) :
    ‖(∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * (u x * (A x 0 0).re)) -
    ∫ x in (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)‖ ≤
        |L.toLinearEquiv.toLinearMap.det| * ((n + 1 : ℕ) * ε * G * W) := by
  have h := quaternion_current_second_green_lattice_localized_bound e c L a b hab hA hAh hdiv hu
    (hη.comp (OAI.Analysis.PDE.Green.timeProjection n s).contDiff) hr hε hG hW hboundary hface
  have hid (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s) :
      u x * OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) x) =
        Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * (u x * (A x 0 0).re) := by
    rw [OAI.Analysis.PDE.Green.realTrace_mul_time_test e he hη]
    ring
  simpa only [Function.comp_def, hid] using h

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Lattice_Propagation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Concentration.physicalCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.spatialCellLatticeMap_apply _root_.OAI.Analysis.PDE.Concentration.timeProjection_physicalCellPeriod _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Weak propagation localized to the time test, including both the current
and determinant terms and the actual moving-fiber integral. -/

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem combined_fiber_energy_lattice_weak_bound {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (c : (Fin (n + 1) × Fin s) ≃ Fin (m + 1)) (L : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) (hab : a ≤ b)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → Matrix (Fin (n + 1)) (Fin (n + 1)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    {r B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) s → ℝ} {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 s → ℝ}
    (hdiv : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hr : ContDiff ℝ 2 r) (hB : ContDiff ℝ 3 B) (hu : ContDiff ℝ 3 u)
    (hη : ContDiff ℝ 3 η) (hηpos : ∀ z, 0 ≤ η z)
    (hreg : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hcommon : ∀ x, r x = 0 →
      ((∀ᶠ y in 𝓝 x, r y = 0 → u y = 0) ∧
        ∃ w : Fin (n + 1) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hDpos : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 →
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 →
      OAI.LinearAlgebra.Moore.mooreDet n ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix
        Fin.succ Fin.succ) = lam * (A x 0 0).re)
    (hann : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hspatial : ∀ x ∈ (euclideanLatticeCell c L a b) ∩ {x | r x < 0},
      Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x).submatrix
        Fin.succ Fin.succ)).PosSemidef)
    {ε G W : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hW : ∀ k : ℕ, (∫ x in Icc a b,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x))) k *
        ‖η (OAI.Analysis.PDE.Green.timeProjection n s ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (L x)))‖) ≤ W)
    (hboundary : ∀ x ∈ euclideanLatticeCell c L a b, r x = 0 →
      (fderiv ℝ r x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, r y = 0 → u y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u y‖ ≤ G) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection n s y)) =ᶠ[𝓝 x] (fun _ => 0))
    (hfaceA : CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x))))
    (hfaceC : ∀ t : ℝ, CompatibleLatticeFaces c L a b r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.LinearAlgebra.Moore.mooreCofactor (n + 1)
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u
      (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x)))) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
      ((euclideanLatticeCell c L a b) ∩ {x | r x < 0}) A B u z) ≤
        |L.toLinearEquiv.toLinearMap.det| * ((n + 1 : ℕ) * ε * G * W) := by
  let S := (euclideanLatticeCell c L a b) ∩ {x | r x < 0}
  let P := OAI.Analysis.PDE.Green.spatialPencilEnergyDensity e B u
  let D := fun x => OAI.LinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x)
  let J := fun x => OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e u x)
  let U := fun x => u x * (A x 0 0).re
  have hbox : MeasurableSet (euclideanLatticeCell c L a b) :=
    measurableSet_euclideanLatticeCell c L a b
  have hS : MeasurableSet S := hbox.inter (isOpen_lt hr.continuous continuous_const).measurableSet
  have hb : Bornology.IsBounded S := (isBounded_euclideanLatticeCell c L a b).subset inter_subset_left
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B := hB.of_le (by norm_num)
  have hP : Continuous P := OAI.Analysis.PDE.Green.continuous_spatialPencilEnergyDensity e hB hu
  have hD : Continuous D := by
    simpa only [D] using! (OAI.LinearAlgebra.Moore.continuous_mooreDet (n + 1)).comp
      (OAI.Analysis.PDE.Energy.continuous_quaternionHessian_three e (hB.add hu))
  have hJ : Continuous J := OAI.Analysis.PDE.Green.continuous_current_pairing e hA.continuous hu
  have hU : Continuous U := hu.continuous.mul (OAI.Analysis.PDE.Green.continuous_current_mass hA.continuous)
  have hΔ : Continuous (fun x => Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x)) :=
    (OAI.Analysis.PDE.Green.continuous_time_laplacian e he hη).comp (OAI.Analysis.PDE.Green.timeProjection n s).continuous
  have hηc : Continuous (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x)) :=
    hη.continuous.comp (OAI.Analysis.PDE.Green.timeProjection n s).continuous
  have hIP : IntegrableOn (fun x => Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hΔ.mul hP)
  have hIU : IntegrableOn (fun x => Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hΔ.mul hU)
  have hID : IntegrableOn (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x) * D x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hηc.mul hD)
  have hIJ : IntegrableOn (fun x => η (OAI.Analysis.PDE.Green.timeProjection n s x) * J x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb (hηc.mul hJ)
  have hgreen := current_time_test_lattice_localized_bound e he c L a b hab hA hAh hdiv hu2
    (hη.of_le (by norm_num)) hr hε hG hW hboundary hfaceA
  change ‖(∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x) -
    ∫ x in S, η (OAI.Analysis.PDE.Green.timeProjection n s x) * J x‖ ≤ |L.toLinearEquiv.toLinearMap.det| * ((n + 1 : ℕ) * ε * G * W) at hgreen
  have henergy : (∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x) =
      ∫ x in S, η (OAI.Analysis.PDE.Green.timeProjection n s x) * D x := by
    have hh := determinant_energy_weak_time_laplacian_lattice_localized e he c L a b hab
      hr hu hB hη hreg hcommon hspatial hfaceC
    apply hh.trans
    apply setIntegral_congr_fun hS
    intro x hx
    by_cases hz : η (OAI.Analysis.PDE.Green.timeProjection n s x) = 0
    · simp only [hz, zero_mul]
    · dsimp only [D]
      rw [hBdet x hx hz, sub_zero]
  have hinterior : lam⁻¹ * (∫ x in S, η (OAI.Analysis.PDE.Green.timeProjection n s x) * D x) ≤
      ∫ x in S, η (OAI.Analysis.PDE.Green.timeProjection n s x) * J x := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hID.const_mul _) hIJ hS
    intro x hx
    by_cases hz : η (OAI.Analysis.PDE.Green.timeProjection n s x) = 0
    · simp only [hz, zero_mul, mul_zero, le_refl]
    have hh := OAI.Analysis.PDE.Energy.current_hessian_energy_inequality e hB2 hu2 (A x) (hApos x hx hz) x
      (hDpos x hx hz) hlam (hequation x hx hz) (hann x hx hz)
    change lam⁻¹ * (η (OAI.Analysis.PDE.Green.timeProjection n s x) * D x) ≤ η (OAI.Analysis.PDE.Green.timeProjection n s x) * J x
    calc
      _ = η (OAI.Analysis.PDE.Green.timeProjection n s x) * (lam⁻¹ * D x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (hηpos _)
  have hsplit : (∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) *
      OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x) =
      -(∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x) +
        lam⁻¹ * (∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x) := by
    calc
      _ = ∫ x in S, -(Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x) +
          lam⁻¹ * (Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp only [OAI.Analysis.PDE.Green.combinedEnergyDensity, U, P]
        ring
      _ = _ := by
        have hiu : IntegrableOn (fun x => -(Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * U x)) S :=
          hIU.neg
        have hip : IntegrableOn (fun x => lam⁻¹ * (Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) * P x)) S :=
          hIP.const_mul lam⁻¹
        rw [integral_add hiu hip, integral_neg, integral_const_mul]
  have hfull : (∫ x in S, Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) *
      OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x) ≤ |L.toLinearEquiv.toLinearMap.det| * ((n + 1 : ℕ) * ε * G * W) := by
    rw [hsplit, henergy]
    have hnorm := OAI.Analysis.PDE.Green.reverse_sub_le_of_norm_sub_le hgreen
    linarith
  have hIF : IntegrableOn (fun x => Laplacian.laplacian η (OAI.Analysis.PDE.Green.timeProjection n s x) *
      OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u x) S :=
    OAI.Analysis.PDE.Energy.continuous_integrableOn_bounded hb
      (hΔ.mul (OAI.Analysis.PDE.Green.continuous_combinedEnergyDensity e lam hA.continuous hB hu))
  change (∫ z, Laplacian.laplacian η z * ∫ y in (OAI.Analysis.PDE.Green.fiberEmbedding n s z) ⁻¹' S,
    OAI.Analysis.PDE.Green.combinedEnergyDensity e lam A B u (OAI.Analysis.PDE.Green.fiberEmbedding n s z y)) ≤ _
  rw [← OAI.Analysis.PDE.Green.integral_set_time_weight hS _ hIF]
  exact hfull

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_LocalRegularity
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

theorem isCompact_packetCompactTransverse (d : ℕ) (a : ℝ) (ha : 0 < a)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (ht : ∀ z ∈ T, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    IsCompact (packetCompactTransverse d a T) := by
  let f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) →
      (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ)) :=
    fun p => (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2)
  have hf : ContinuousOn f (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) := by
    intro p hp
    have hc : Continuous (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ) =>
        (OAI.Analysis.PDE.Green.energyComplexTime p.1, p.2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).continuous.comp continuous_fst).prodMk continuous_snd
    have hi : ContinuousAt (fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ) =>
        OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2) p :=
      ((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2
        (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hp.2)).continuousAt).comp
          (f := fun p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × (Option (Fin d) → ℂ) =>
            (OAI.Analysis.PDE.Green.energyComplexTime p.1, p.2)) hc.continuousAt
    exact (continuousAt_fst.prodMk hi).continuousWithinAt
  have heq : f '' (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) = packetCompactTransverse d a T := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨hq.1, ?_⟩
      have hm : OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2 ∈
          OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime q.1) '' OAI.Analysis.Calculus.Current.fiberParameterBall d := ⟨q.2, hq.2, rfl⟩
      rw [OAI.Analysis.PDE.Green.physicalFiberInverse_image_closed_ball a (OAI.Analysis.PDE.Green.energyComplexTime q.1) ha (ht q.1 hq.1)] at hm
      exact hm
    · rintro ⟨hp, hq⟩
      have hm : p.2 ∈ OAI.Analysis.Calculus.Current.physicalFiberInverse a (OAI.Analysis.PDE.Green.energyComplexTime p.1) '' OAI.Analysis.Calculus.Current.fiberParameterBall d := by
        rw [OAI.Analysis.PDE.Green.physicalFiberInverse_image_closed_ball a (OAI.Analysis.PDE.Green.energyComplexTime p.1) ha (ht p.1 hp)]
        exact hq
      obtain ⟨v, hv, he⟩ := hm
      exact ⟨(p.1, v), ⟨hp, hv⟩, Prod.ext rfl he⟩
  rw [← heq]
  exact (hT.prod (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d)).image_of_continuousOn hf

/-- A locally smooth periodic packet admits a genuine smooth periodic
extension near each compact set of admissible closed fibers. The extension
is chosen after the compact time set, never across its degenerate boundary. -/
theorem exists_packet_local_extension {d m : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {a : ℝ} (ha : 0 < a)
    {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (hu : PacketLocalSmooth d a u)
    (hp : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (ht : ∀ z ∈ T, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    ∃ g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ, ContDiff ℝ ∞ g ∧
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic (fullPhysicalSplit d) (packetSpatialBasis R) g ∧
      ∀ x, OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ T → OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 →
        g =ᶠ[𝓝 x] u := by
  obtain ⟨U, hU, hu, hcontains⟩ := hu
  have hCU (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hx : (fullPhysicalSplit d x).2 ∈ packetCompactTransverse d a T) : x ∈ U := by
    apply hcontains x
    · rw [fullPhysicalSplit_fullProjection]
      exact ht _ hx.1
    · change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1
        (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 ≤ 0
      rw [fullPhysicalSplit_fullProjection]
      exact hx.2
  obtain ⟨g, hg, hgp, hgu⟩ := exists_smooth_lattice_extension_near
    (fullPhysicalSplit d) (packetSpatialBasis R)
    (isCompact_packetCompactTransverse d a ha hT (fun z hz => (ht z hz).1.le)) hU hCU u hu
    (latticePeriodic_full_of_cell_period c R hp)
  refine ⟨g, hg, hgp, ?_⟩
  intro x hx hr
  apply hgu
  refine ⟨?_, ?_⟩
  · simpa only [fullPhysicalSplit_snd_fst] using hx
  · change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1
      (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 ≤ 0 at hr
    rwa [fullPhysicalSplit_fullProjection] at hr

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_LocalEnergy
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem physicalLatticeEnergy_congr_germs {d : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    (A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ))
    (B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ)
    {u g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ} (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    (heq : ∀ y, OAI.Analysis.PDE.Green.physicalFullDefining d a (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) ≤ 0 →
      u =ᶠ[𝓝 (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y)] g) :
    OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B u z =
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R a) A B g z := by
  apply setIntegral_congr_fun (by
    rw [physicalLatticeEnergyCell_fiber, physicalPacketSplit_latticeCell]
    exact ((isCompact_closedPhysicalSpatialCell R).measurableSet.prod
      (OAI.Analysis.PDE.Green.isOpen_physical_fiber a (OAI.Analysis.PDE.Green.energyComplexTime z) ha ht).measurableSet).preimage
        (physicalPacketSplit d).measurable)
  intro y hy
  exact combinedEnergyDensity_congr_germ e lam rfl Filter.EventuallyEq.rfl
    (heq y (physicalLatticeEnergyCell_fiber_defining_neg R a z hy).le)

end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Physical_LatticeLocalPropagation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.PDE.Energy OAI.Analysis.PDE.Green OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open scoped Topology Matrix.Norms.Elementwise MatrixOrder ComplexOrder

theorem physical_lattice_combined_energy_local_weak_bound {d m k : ℕ}
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R₀ : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d)
    (e : Fin 3 → Quaternion ℝ)
    (he : ∀ α β, (e α * star (e β)).re = if α = β then 1 else 0)
    (a : ℝ) (ha : 0 < a)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ 1 A) (hAh : ∀ x, (A x).IsHermitian)
    (hAp : ∀ (j : Fin (d + 1)) x, A (x + physicalCellPeriod c R₀ j) = A x)
    (hdiv : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, ∀ j,
      OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ 3 B) (hu : PacketLocalSmooth d a u)
    (hBp : ∀ (j : Fin (d + 1)) x, B (x + physicalCellPeriod c R₀ j) = B x)
    (hup : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R₀ j) = u x)
    (hcommon : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 → ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x *ᵥ w = 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧
        star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ⬝ᵥ w = 0)
    {lam : ℝ} (hlam : 0 < lam)
    (hApos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef)
    (hBpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x).submatrix Fin.succ Fin.succ)).PosSemidef)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      OAI.LinearAlgebra.Moore.mooreDet (d + 1) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x).submatrix Fin.succ Fin.succ) =
        lam * (A x 0 0).re)
    (hann : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    (hBdet : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a, OAI.LinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x) = 0)
    {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hboundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 → u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ* A x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u x‖ ≤ G)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : ContDiff ℝ 3 η) (hηs : HasCompactSupport η)
    (hηpos : ∀ z, 0 ≤ η z)
    (hηann : ∀ z ∈ tsupport η, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (physicalLatticeEnergyCell R₀ a) A B u z) ≤
      |(physicalCellLatticeMap c R₀).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, η z) := by

  obtain ⟨u', huSmooth, huPeriod, hugu⟩ := exists_packet_local_extension c R₀ ha hu hup hηs hηann
  have hu' : ContDiff ℝ 3 u' := huSmooth.of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  have hup' := cell_period_of_latticePeriodic_full c R₀ huPeriod
  have hH (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u' y) x =
        OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + u y) x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [hugu x hz hx.2.le] with y hy
    rw [hy]
  let T := OAI.Analysis.PDE.Green.energyComplexTime '' tsupport η
  have hT : IsCompact T := hηs.image (by unfold OAI.Analysis.PDE.Green.energyComplexTime; fun_prop)
  have hTann : ∀ τ ∈ T, a < ‖τ‖ ∧ ‖τ‖ < 4 := by
    rintro τ ⟨z, hz, rfl⟩
    exact hηann z hz
  obtain ⟨R, hR, hReq, hRneg, hRnonpos, hRreg⟩ :=
    OAI.Analysis.PDE.Green.exists_physical_joint_regular_extension (d := d) a ha hT (fun τ hτ => (hTann τ hτ).1.le)
  obtain ⟨L, hL, hLs⟩ := OAI.Analysis.PDE.Green.exists_time_test_box hηs
  let lo := OAI.Analysis.PDE.Green.physicalTimeBoxLower c L
  let hi := OAI.Analysis.PDE.Green.physicalTimeBoxUpper c L
  let r := fun x => R (OAI.Analysis.PDE.Green.fullPhysicalProjection d x)
  let S := euclideanLatticeCell c (physicalCellLatticeMap c R₀) lo hi ∩ {x | r x < 0}
  have hr : ContDiff ℝ 2 r := (hR.of_le (by norm_num)).comp (OAI.Analysis.PDE.Green.fullPhysicalProjection d).contDiff
  have hbox : MeasurableSet (OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi) :=
    (isClosed_Icc.preimage (OAI.Analysis.PDE.Green.euclideanCoordinates c).continuous).measurableSet
  have hTmem (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hx : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) : (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1 ∈ T := by
    rw [OAI.Analysis.PDE.Green.fullPhysicalProjection_fst]
    exact mem_image_of_mem OAI.Analysis.PDE.Green.energyComplexTime hx
  have hactive (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ S)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a := by
    exact ⟨hTann _ (hTmem x hz), (hRneg _ (hTmem x hz) _).mp hx.2⟩
  have hbound (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) (hx : r x ≤ 0) :
      ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2‖ ≤ 28 := by
    have ht := hTann _ (hTmem x hz)
    have hraw := (hRnonpos _ (hTmem x hz) _).mp hx
    have hh := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1
      (OAI.Analysis.PDE.Green.fullPhysicalProjection d x).2 ha ht.1.le (hraw.trans (by norm_num))
    linarith
  have hboundary' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η) (hx : r x = 0) :
      ∀ᶠ y in 𝓝 x, r y = 0 → u' y = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r y) ᵥ* A y‖ ≤ ε ∧ ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient e u' y‖ ≤ G := by
    have hxT := hTmem x hz
    have hb := OAI.Analysis.PDE.Green.physical_extension_local_boundary_data a R hReq hRnonpos hTann e A u ε G
      hboundary hxT hx
    have hraw : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0 := (hRnonpos _ hxT _).mp hx.le
    have hg := eventually_eventually_nhds.mpr (hugu x hz hraw)
    filter_upwards [hb, hg] with y hy hgy hyr
    change u' =ᶠ[𝓝 y] u at hgy
    rw [hgy.eq_of_nhds, OAI.Analysis.PDE.Green.quaternionGradient_congr_nhds e hgy]
    exact hy hyr
  have hreg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      fderiv ℝ r x ≠ 0 ∨ (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) :=
    OAI.Analysis.PDE.Green.fullPhysical_extension_regular_or_test_zero (hR.of_le (by norm_num)) (Subset.refl T) hRreg x hx
  have hcommon' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : r x = 0) :
      ((∀ᶠ y in 𝓝 x, r y = 0 → u' y = 0) ∧
        ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧ OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x *ᵥ w = 0 ∧
          OAI.Analysis.PDE.Dirichlet.quaternionHessian e B x *ᵥ w = 0 ∧ star (OAI.Analysis.PDE.Dirichlet.quaternionGradient e r x) ⬝ᵥ w = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η
    · have hxT := hTmem x hz
      refine Or.inl ⟨(hboundary' x hz hx).mono (fun y hy hy0 => (hy hy0).1), ?_⟩
      apply OAI.Analysis.PDE.Green.physical_extension_common_kernel a R hReq hRnonpos e B hxT hx
      exact hcommon x (hTann _ hxT)
        ((OAI.Analysis.PDE.Green.physical_extension_boundary_germ a R hReq hRnonpos hxT hx).eq_of_nhds.symm.trans hx)
    · exact Or.inr (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hz)
  have hdiv' (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ S) :
      (∀ j, OAI.Analysis.Calculus.Quaternion.strongDivergence e (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0) ∨
      (fun y => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    by_cases hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η
    · exact Or.inl (hdiv x (hactive x hx hz))
    · exact Or.inr (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hz)
  have hWbase : ∀ j : ℕ, (∫ x in OAI.Analysis.PDE.Green.euclideanCoordinates c ⁻¹' Icc lo hi,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r x) j * ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x)‖) ≤
      OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖ :=
    (Classical.choose_spec (OAI.Analysis.PDE.Green.exists_uniform_physical_weighted_cutoff_bound b)).2
      a ha T (fun τ hτ => ⟨(hTann τ hτ).1.le, (hTann τ hτ).2.le⟩)
      R hR.continuous hReq hRneg _ hbox (OAI.Analysis.PDE.Green.isBounded_euclidean_cell c lo hi)
      (OAI.Analysis.PDE.Green.physicalTimeBox_fiber_subset c b L) η hη.continuous
      (hη.continuous.integrable_of_hasCompactSupport hηs) (Subset.refl T)
  have hW : ∀ j : ℕ, (∫ x in Icc lo hi,
      OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R₀ x))) j *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm (physicalCellLatticeMap c R₀ x)))‖) ≤
      OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖ := by
    intro j
    simp_rw [r, physicalCellLatticeMap_cutoff_weight]
    have heq := (OAI.Analysis.PDE.Green.measurePreserving_euclideanCoordinates c).setIntegral_preimage_emb
      (OAI.Analysis.PDE.Green.euclideanCoordinates c).toHomeomorph.measurableEmbedding
      (fun y => OAI.Analysis.PDE.Green.normalCutoffWeight (r ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y)) j *
        ‖η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 ((OAI.Analysis.PDE.Green.euclideanCoordinates c).symm y))‖) (Icc lo hi)
    simp only [ContinuousLinearEquiv.symm_apply_apply] at heq
    rw [← heq]
    exact hWbase j
  have hfaceA : CompatibleLatticeFaces c (physicalCellLatticeMap c R₀) lo hi r (OAI.Analysis.PDE.Green.secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (A x) p q) u' (fun x => η (OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x))) := by
    apply physical_lattice_secondGreen_faces c R₀ L R η hLs hbound _ u' _ hup'
    intro p q j x
    rw [hAp j x]
  have hfaceC := physical_lattice_cofactor_faces c R₀ L R η hLs hbound e B u' hBp hup'
  have hweak := combined_fiber_energy_lattice_weak_bound e he c (physicalCellLatticeMap c R₀) lo hi
    (OAI.Analysis.PDE.Green.physicalTimeBoxLower_le_upper c hL.le) hA hAh hdiv' hr hB hu' hη hηpos
    (fun x _ hx => hreg x hx) hcommon' hlam
    (fun x hx hz => hApos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => by
      rw [hH x (hactive x hx (subset_tsupport η hz)) (subset_tsupport η hz)]
      exact hDpos x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => by
      rw [hH x (hactive x hx (subset_tsupport η hz)) (subset_tsupport η hz)]
      exact hequation x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hann x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz => hBdet x (hactive x hx (subset_tsupport η hz)))
    (fun x hx hz t ht => OAI.Analysis.PDE.Green.spatial_hessian_segment_posSemidef e
      (hB.of_le (by norm_num)) (hu'.of_le (by norm_num)) x
      (hBpos x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)))
      (by
        rw [hH x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)) (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)]
        exact (hDpos x (hactive x hx (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz))).posSemidef) ht)
    hε hG hW
    (fun x _ hx => by
      by_cases hz : OAI.Analysis.PDE.Green.timeProjection (d + 1) 3 x ∈ tsupport η
      · have hxT := hTmem x hz
        exact Or.inl ⟨OAI.Analysis.PDE.Green.fullPhysical_extension_regular (hR.of_le (by norm_num))
          (hRreg _ hxT _ hx), hboundary' x hz hx⟩
      · exact Or.inr (OAI.Analysis.PDE.Green.time_test_zero_off_tsupport hz))
    hfaceA hfaceC
  have heq := physicalLatticeTimeBox_weak_energy_eq c b R₀ L a ha η
    (fun z hz => ⟨(hηann z hz).1.le, (hηann z hz).2.le⟩)
    (fun z hz j => ⟨(hLs z hz j).1.le, (hLs z hz j).2.le⟩) R
    (fun z hz q => hRneg _ (mem_image_of_mem OAI.Analysis.PDE.Green.energyComplexTime hz) q) e lam A B u'
  change (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
    (euclideanLatticeCell c (physicalCellLatticeMap c R₀) lo hi ∩ {x | r x < 0}) A B u' z) ≤
      |(physicalCellLatticeMap c R₀).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * (OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, ‖η z‖)) at hweak
  rw [heq] at hweak
  have henergy :
      (fun z => Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
        (physicalLatticeEnergyCell R₀ a) A B u' z) =
      (fun z => Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam
        (physicalLatticeEnergyCell R₀ a) A B u z) := by
    funext z
    by_cases hz : Laplacian.laplacian η z = 0
    · simp only [hz, zero_mul]
    · congr 1
      apply physicalLatticeEnergy_congr_germs R₀ a ha e lam A B z
        (hηann z (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)).1.le
      intro y hy
      exact hugu _ (by simpa only [OAI.Analysis.PDE.Green.timeProjection_fiberEmbedding] using OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz) hy
  rw [henergy] at hweak
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hηpos _), mul_assoc] using hweak


end OAI.Analysis.PDE.Concentration
end
end

section
-- module Solutions.OAIQ538LS.PDE_Concentration_Packet_LocalPropagation
attribute [-instance] _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedAddCommGroup _root_.OAI.Analysis.Normed.Function.Holder.instC2HolderNormedSpace _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedGroup _root_.OAI.Analysis.PDE.Schauder.instEuclideanHessianNormedSpace _root_.OAI.Analysis.PDE.Schauder.instGlobalC2HolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedGroup _root_.OAI.Analysis.PDE.Schauder.instSupportedHolderNormedSpace
attribute [-simp] _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_apply _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_castSucc _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_coordinate_last _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.dropFourth_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourSlots_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_apply _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_fourthInjection _root_.OAI.Analysis.Fourier.WavePackets.fourthCoordinates_insertFourth _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_castSucc _root_.OAI.Analysis.Fourier.WavePackets.fourthInjection_last _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_castSucc _root_.OAI.Analysis.Fourier.WavePackets.insertFourth_last _root_.OAI.Analysis.Normed.Function.Holder.value_mooreDetField _root_.OAI.Analysis.PDE.Concentration.cylinderEnergyEquiv_apply _root_.OAI.Analysis.PDE.Dirichlet.mooreCoefficientJetMap_actual
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.Analysis.PDE.Concentration

open Set Filter Matrix _root_.MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.LinearAlgebra.Moore
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexOrder MatrixOrder

/-- The actual packet energy satisfies weak propagation. Divergence,
Hermitian symmetry, positivity of the current/background, common boundary
kernel, and background annihilation are proved here from their concrete
formulas, rather than included among the hypotheses. -/
theorem packet_combined_energy_local_weak_bound_oai {d m k : ℕ} {ι : Type*} [Fintype ι]
    (c : (Fin (d + 2) × Fin 3) ≃ Fin (m + 1))
    (b : (Fin (d + 1) × Fin 3) ≃ Fin (k + 1))
    (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv d j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    {lam : ℝ} (hlam : 0 < lam) {u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hu : PacketLocalSmooth d a u)
    (hup : ∀ (j : Fin (d + 1)) x, u (x + physicalCellPeriod c R j) = u x)
    (hDpos : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground d y + u y) x).submatrix Fin.succ Fin.succ)).PosDef)
    (hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a,
      OAI.LinearAlgebra.Moore.mooreDet (d + 1) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => lam * physicalBackground d y + u y) x).submatrix Fin.succ Fin.succ) =
          lam * (physicalLatticeCurrent R h a κ cR cI v x 0 0).re)
    {ε G : ℝ} (hε : 0 ≤ ε) (hG : 0 ≤ G)
    (hboundary : ∀ x, (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4) → OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0 →
      u x = 0 ∧
        ‖star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ᵥ*
          physicalLatticeCurrent R h a κ cR cI v x‖ ≤ ε ∧
        ‖OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots u x‖ ≤ G)
    {η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} (hη : ContDiff ℝ 3 η) (hηs : HasCompactSupport η)
    (hηpos : ∀ z, 0 ≤ η z)
    (hηann : ∀ z ∈ tsupport η, a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4) :
    (∫ z, Laplacian.laplacian η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy OAI.Analysis.Calculus.Quaternion.threeSlots lam
      (physicalLatticeEnergyCell R a) (physicalLatticeCurrent R h a κ cR cI v)
        (fun y => lam * physicalBackground d y) u z) ≤
      |(physicalCellLatticeMap c R).toLinearEquiv.toLinearMap.det| *
        ((d + 2 : ℕ) * ε * G * OAI.Analysis.PDE.Green.physicalCutoffConstant b * ∫ z, η z) := by
  let A := extendedPhysicalLatticeCurrent R h a ha κ cR cI v
  let B := fun y => lam * extendedPhysicalBackground d a ha y
  have hBgerm (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
      B =ᶠ[𝓝 x] (fun y => lam * physicalBackground d y) := by
    have hg := (extendedPhysical_fields_eq_near R h a ha κ cR cI v x ht hr).2
    filter_upwards [hg] with y hy
    exact congrArg (fun q : ℝ => lam * q) hy
  have hD (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => B y + u y) x =
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => lam * physicalBackground d y + u y) x := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [hBgerm x hx.1.1.le hx.2.le] with y hy
    exact congrArg (fun q : ℝ => q + u y) hy
  have hB (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x =
        lam • OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (physicalBackground d) x :=
    extendedPhysicalBackground_scaled_hessian a ha lam x ht hr
  have hAeq (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a ≤ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖) (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x ≤ 0) :
      A x = physicalLatticeCurrent R h a κ cR cI v x :=
    (extendedPhysical_fields_eq_near R h a ha κ cR cI v x ht hr).1.eq_of_nhds
  have hdiv (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) (j) :
      OAI.Analysis.Calculus.Quaternion.strongDivergence OAI.Analysis.Calculus.Quaternion.threeSlots (fun p => fderiv ℝ A x (OAI.Analysis.PDE.Dirichlet.coordinateVector p)) j = 0 := by
    have hg := (extendedPhysical_fields_eq_near R h a ha κ cR cI v x hx.1.1.le hx.2.le).1
    change A =ᶠ[𝓝 x] physicalLatticeCurrent R h a κ cR cI v at hg
    rw [hg.fderiv_eq]
    exact physicalLatticeCurrent_strongDivergence_zero R h a hh κ cR cI v x
      (physicalNullHeight_ne_zero_on_domain ha hx) j
  have hcommon (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3)
      (ht : a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ ∧ ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection d x).1‖ < 4)
      (hr : OAI.Analysis.PDE.Green.physicalFullDefining d a x = 0) :
      ∃ w : Fin (d + 2) → Quaternion ℝ, w ≠ 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x *ᵥ w = 0 ∧
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x *ᵥ w = 0 ∧
        star (OAI.Analysis.PDE.Dirichlet.quaternionGradient OAI.Analysis.Calculus.Quaternion.threeSlots (OAI.Analysis.PDE.Green.physicalFullDefining d a) x) ⬝ᵥ w = 0 := by
    have hy : physicalNullHeight d x ≠ 0 := norm_pos_iff.mp
      (ha.trans_le (physicalNullHeight_on_closed_fiber d a ha x ht.1.le hr.le))
    obtain ⟨w, hw, hrw, hBw, hgw⟩ := physicalFullDefining_common_kernel d a ha.ne' x hy
    refine ⟨w, hw, hrw, ?_, hgw⟩
    rw [hB x ht.1.le hr.le, Matrix.smul_mulVec, hBw, smul_zero]
  have hApos (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      (OAI.LinearAlgebra.Moore.complexify (A x)).PosSemidef := by
    rw [hAeq x hx.1.1.le hx.2.le]
    exact physicalLatticeCurrent_posSemidef R h a hh κ cR cI v x
      (physicalNullHeight_ne_zero_on_domain ha hx)
  have hBpos (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      (OAI.LinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x).submatrix Fin.succ Fin.succ)).PosSemidef := by
    have hp : (OAI.LinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x)).PosSemidef := by
      rw [hB x hx.1.1.le hx.2.le, OAI.LinearAlgebra.Moore.complexify_real_smul]
      exact (physicalBackground_hessian_posSemidef x
        (physicalNullHeight_ne_zero_on_domain ha hx)).smul hlam.le
    exact hp.submatrix (fun i : Fin (d + 1) × Fin 2 => (i.1.succ, i.2))
  have hann (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      OAI.LinearAlgebra.Moore.realTrace (A x * OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x) = 0 := by
    rw [OAI.LinearAlgebra.Moore.realTrace_mul_comm, hAeq x hx.1.1.le hx.2.le, hB x hx.1.1.le hx.2.le,
      Matrix.smul_mul, physicalBackground_mul_latticeCurrent_zero R h a hh ha.ne' κ cR cI v x
        (physicalNullHeight_ne_zero_on_domain ha hx), smul_zero]
    simp [OAI.LinearAlgebra.Moore.realTrace] <;> rfl
  have hBdet (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) (hx : x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain d a) :
      OAI.LinearAlgebra.Moore.mooreDet (d + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots B x) = 0 := by
    rw [hB x hx.1.1.le hx.2.le, OAI.LinearAlgebra.Moore.mooreDet_smul,
      physicalBackground_mooreDet_zero d x (physicalNullHeight_ne_zero_on_domain ha hx), mul_zero]
  have hw := physical_lattice_combined_energy_local_weak_bound c b R OAI.Analysis.Calculus.Quaternion.threeSlots
    OAI.Analysis.Calculus.Quaternion.threeSlots_orthonormal a ha
    ((contDiff_extendedPhysicalLatticeCurrent R h a hh ha κ cR cI v).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top))
    (extendedPhysicalLatticeCurrent_isHermitian R h a hh ha κ cR cI v)
    (fun j x => extendedPhysicalLatticeCurrent_cellPeriod c R h a ha κ cR cI v j
      (fun i => hfreq i j) x) hdiv
    ((contDiff_const.mul (contDiff_extendedPhysicalBackground d a ha)).of_le (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)) hu
    (fun j x => congrArg (fun q : ℝ => lam * q) (extendedPhysicalBackground_cellPeriod c R a ha j x))
    hup hcommon hlam hApos hBpos
    (fun x hx => by rw [hD x hx]; exact hDpos x hx)
    (fun x hx => by
      have hAx := hAeq x hx.1.1.le hx.2.le
      dsimp only [A] at hAx
      rw [hD x hx, hAx]
      exact hequation x hx)
    hann hBdet hε hG
    (fun x ht hr => by
      have hAx := hAeq x ht.1.le hr.le
      dsimp only [A] at hAx
      rw [hAx]
      exact hboundary x ht hr)
    hη hηs hηpos hηann
  convert hw using 1
  all_goals try with_reducible_and_instances rfl
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : Laplacian.laplacian η z = 0
  · simp only [hz, zero_mul]
  · rw [extendedPhysical_energy_eq R h a ha κ cR cI v OAI.Analysis.Calculus.Quaternion.threeSlots lam u z
      (hηann z (OAI.Analysis.PDE.Green.laplacian_nonzero_mem_tsupport hz)).1.le]

end OAI.Analysis.PDE.Concentration
end
end

theorem solution.{u_1} : type_of% @OAI.Analysis.PDE.Concentration.packet_combined_energy_local_weak_bound_oai.{u_1} := @OAI.Analysis.PDE.Concentration.packet_combined_energy_local_weak_bound_oai.{u_1}
