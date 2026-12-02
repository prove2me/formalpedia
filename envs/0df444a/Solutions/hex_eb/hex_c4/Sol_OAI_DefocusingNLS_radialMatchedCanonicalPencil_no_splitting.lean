-- Prove2me | solution 1 for OAI.DefocusingNLS.radialMatchedCanonicalPencil_no_splitting
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T06:43:18.588452+00:00
-- url     : https://prove2.me/submissions/cb562e4c-4106-444b-b4f2-c7f1f70b9922

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Polynomial.Fourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus
import Definitions.hex_d6.hex_66.Def_OAIQ533NLSB011
import Theorems.hex_78.hex_d5.Thm_OAI_DefocusingNLS_radialFree_spectral_order
import Theorems.hex_63.hex_6f.Thm_OAI_DefocusingNLS_radialMatchedCanonicalPencil_locallyUniform
import Theorems.hex_5d.hex_e8.Thm_OAI_DefocusingNLS_radialMatchedCanonical_analytic_neighborhood
import Theorems.hex_d0.hex_4d.Thm_OAI_DefocusingNLS_radialMatchedFreePencil_chain_lift
import Theorems.hex_2a.hex_a6.Thm_OAI_DefocusingNLS_radialMatchedFreePencil_kernel_line
import Theorems.hex_0d.hex_78.Thm_OAI_DefocusingNLS_radialMatchedWeak_chain_physical_extension
import Theorems.hex_46.hex_0b.Thm_OAI_DefocusingNLS_radialMatchedWeak_core
import Theorems.hex_07.hex_6e.Thm_OAI_DefocusingNLS_radialMatchedWeak_free_coefficients

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_AnalyticMatchingColumn
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The analytic boundary column and its normalized tail representation -/

open Matrix

namespace DefocusingNLS

theorem differentiableAt_slowBoundaryColumn (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    DifferentiableAt ℂ (fun z => slowBoundaryColumn z m s) q := by
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => hsim (by simp [h]))
  have hq' : -1 < (q + 1).re := by change -1 < q.re + 1; linarith
  have h₀ := differentiableAt_regularizedSlowSolution_parameter_closed q m (-s) hq
    (by simp [hsre]) hs0
  have h₁ := differentiableAt_regularizedSlowSolution_parameter_closed (q + 1) (m + 1)
    (-s) hq' (by simp [hsre]) hs0
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · change DifferentiableAt ℂ (fun z => regularizedSlowSolution z m (-s)) q
    exact h₀
  · change DifferentiableAt ℂ (fun z => z * regularizedSlowSolution (z + 1) (m + 1) (-s)) q
    convert! differentiableAt_id.mul (h₁.comp q (differentiableAt_id.add_const 1)) using 1
    all_goals try with_reducible_and_instances rfl

theorem analyticOnNhd_slowBoundaryColumn (m : ℕ) (s : ℂ)
    (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    AnalyticOnNhd ℂ (fun q => slowBoundaryColumn q m s) {q : ℂ | -1 < q.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro q hq
  exact (differentiableAt_slowBoundaryColumn q m s hq hsre hsim).differentiableWithinAt

theorem slowBoundaryColumn_ne_zero (q : ℂ) (m : ℕ) (s : ℂ)
    (hq : -1 < q.re) (hsre : s.re = 0) (hsim : s.im ≠ 0) :
    slowBoundaryColumn q m s ≠ 0 := by
  rw [slowBoundaryColumn_eq_jet q m s hq hsre hsim]
  intro hz
  have h₀ := congrFun hz 0
  have h₁ := congrFun hz 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h₀ h₁
  have hs0 : -s ≠ 0 := neg_ne_zero.mpr (fun h => hsim (by simp [h]))
  exact (regularizedSlowSolution_jet_nonzero q m (-s) hq (by simp [hsre]) hs0).elim
    (fun h => h h₀) (fun h => h (neg_eq_zero.mp h₁))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A finite-dimensional criterion excluding matching zeros

Positivity of the sum of forward cone forms excludes two dependent nonzero
matching columns with nonpositive individual forms.
-/

open Matrix

namespace DefocusingNLS

theorem matchingColumnDeterminant_eq_zero_imp_smul (u v : Fin 2 → ℂ)
    (hu : u ≠ 0) (hdet : matchingColumnDeterminant u v = 0) :
    ∃ a : ℂ, v = a • u := by
  change u 0 * v 1 - u 1 * v 0 = 0 at hdet
  by_cases h₀ : u 0 = 0
  · have h₁ : u 1 ≠ 0 := by
      intro hz
      apply hu
      ext i
      fin_cases i <;> simp [h₀, hz]
    have hv₀ : v 0 = 0 := by
      rw [h₀, zero_mul, zero_sub, neg_eq_zero] at hdet
      exact (mul_eq_zero.mp hdet).resolve_left h₁
    refine ⟨v 1 / u 1, ?_⟩
    ext i
    fin_cases i <;> simp [h₀, hv₀, h₁]
  · refine ⟨v 0 / u 0, ?_⟩
    ext i
    fin_cases i
    · simp [h₀]
    · change v 1 = (v 0 / u 0) * u 1
      field_simp [h₀]
      linear_combination hdet

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHomotopyHolomorphy
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Holomorphy in the actual spectral variable -/

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn spectralHomotopyDeterminant

theorem analyticAt_spectralQ (ell : ℕ) (h b : ℝ) (z : ℂ) :
    AnalyticAt ℂ (spectralQ ell h b) z := by
  unfold spectralQ
  fun_prop

theorem spectralQ_re (ell : ℕ) (h b : ℝ) (z : ℂ) :
    (spectralQ ell h b z).re = z.re + (ell : ℝ) / 2 := by simp [spectralQ]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralEndpointMultiplicity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The outgoing normalization preserves zero multiplicities -/

open Filter Topology

namespace DefocusingNLS

attribute [local irreducible] matchingHomotopyColumn normalizedMatchingC slowBoundaryColumn

theorem analyticAt_matchingColumnDeterminant {u v : ℂ → Fin 2 → ℂ} {z : ℂ}
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w => matchingColumnDeterminant (u w) (v w)) z := by
  have h := (((analyticAt_pi_iff.mp hu) 0).mul ((analyticAt_pi_iff.mp hv) 1)).sub
    (((analyticAt_pi_iff.mp hu) 1).mul ((analyticAt_pi_iff.mp hv) 0))
  convert! h using 1
  all_goals try with_reducible_and_instances rfl

theorem analyticAt_spectralSlowColumn (ell : ℕ) (h b Z : ℝ) (z : ℂ)
    (hh : h ≠ 0) (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    AnalyticAt ℂ (fun w => slowBoundaryColumn (spectralQ ell h b w) (ell + 6)
      ((h : ℂ) * Complex.I * Z)) z := by
  have hq : -1 < (spectralQ ell h b z).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  exact ((analyticOnNhd_slowBoundaryColumn (ell + 6) ((h : ℂ) * Complex.I * Z)
    (by simp) (by simpa using mul_ne_zero hh hZ)) _ hq).comp
      (analyticAt_spectralQ ell h b z)

theorem analyticAt_spectralSlowDeterminant (ell : ℕ) (b Z : ℝ) (z : ℂ)
    (hZ : Z ≠ 0) (hz : -(1 / 32 : ℝ) ≤ z.re) :
    AnalyticAt ℂ (spectralSlowDeterminant ell b Z) z := by
  have hp := analyticAt_spectralSlowColumn ell 1 b Z z (by norm_num) hZ hz
  have hm := analyticAt_spectralSlowColumn ell (-1) b Z z (by norm_num) hZ hz
  have hd := analyticAt_matchingColumnDeterminant hp hm
  unfold spectralSlowDeterminant
  simpa only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul] using hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MatchingSimpleZero
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A simple two-column determinant zero excludes a differentiated matching
chain. This is the finite boundary calculation needed for generalized modes. -/

namespace DefocusingNLS

theorem matchingColumn_no_chain (u v du dv : Fin 2 → ℂ) (hu : u≠0)
    (hz : matchingColumnDeterminant u v=0)
    (hd : matchingColumnDeterminant du v+matchingColumnDeterminant u dv≠0)
    (a b A B : ℂ) (hab : a≠0 ∨ b≠0)
    (he : a • u+b • v=0) : A • u+B • v+a • du+b • dv≠0 := by
  obtain ⟨c,hv⟩ := matchingColumnDeterminant_eq_zero_imp_smul u v hu hz
  have hc : a+b*c=0 := by
    apply (smul_eq_zero.mp ?_).resolve_right hu
    calc
      (a+b*c) • u = a • u+b • v := by rw [hv,smul_smul,add_smul]
      _ = 0 := he
  have hb : b≠0 := by
    intro hb
    have ha : a=0 := by simpa only [hb,zero_mul,add_zero] using hc
    exact hab.elim (fun h => h ha) (fun h => h hb)
  intro hchain
  have hd0 := congrArg (matchingColumnDeterminant u) hchain
  have hv0 := congrFun hv 0
  have hv1 := congrFun hv 1
  simp only [Pi.smul_apply,smul_eq_mul] at hv0 hv1
  simp only [matchingColumnDeterminant,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Pi.zero_apply,hv0,hv1,mul_zero,sub_zero] at hd0
  have hprod : b*(matchingColumnDeterminant du v+matchingColumnDeterminant u dv)=0 := by
    simp only [matchingColumnDeterminant,hv0,hv1]
    linear_combination hd0-(u 0*du 1-u 1*du 0)*hc
  exact hd ((mul_eq_zero.mp hprod).resolve_left hb)

theorem matchingColumnDeterminant_hasDerivAt
    (U V : ℂ → Fin 2 → ℂ) (du dv : Fin 2 → ℂ) (z : ℂ)
    (hU : HasDerivAt U du z) (hV : HasDerivAt V dv z) :
    HasDerivAt (fun w => matchingColumnDeterminant (U w) (V w))
      (matchingColumnDeterminant du (V z)+matchingColumnDeterminant (U z) dv) z := by
  have hu0 := (hasDerivAt_pi.mp hU) 0
  have hu1 := (hasDerivAt_pi.mp hU) 1
  have hv0 := (hasDerivAt_pi.mp hV) 0
  have hv1 := (hasDerivAt_pi.mp hV) 1
  have he : matchingColumnDeterminant du (V z)+matchingColumnDeterminant (U z) dv =
      (du 0*V z 1+U z 0*dv 1)-(du 1*V z 0+U z 1*dv 0) := by
    simp only [matchingColumnDeterminant]
    ring
  rw [he]
  exact (hu0.mul hv1).sub (hu1.mul hv0)

theorem matchingColumn_simple_zero_no_chain
    (U V : ℂ → Fin 2 → ℂ) (z : ℂ)
    (hU : AnalyticAt ℂ U z) (hV : AnalyticAt ℂ V z) (hu : U z≠0)
    (hsimple : analyticOrderAt (fun w => matchingColumnDeterminant (U w) (V w)) z=1)
    (a b A B : ℂ) (hab : a≠0 ∨ b≠0) (he : a • U z+b • V z=0) :
    A • U z+B • V z+a • deriv U z+b • deriv V z≠0 := by
  let D := fun w => matchingColumnDeterminant (U w) (V w)
  have hD : AnalyticAt ℂ D z := analyticAt_matchingColumnDeterminant hU hV
  have hz : D z=0 := apply_eq_zero_of_analyticOrderAt_ne_zero
    (by rw [show analyticOrderAt D z=1 from hsimple]; exact one_ne_zero)
  have hdord : analyticOrderAt (deriv D) z=0 :=
    analyticOrderAt_deriv_of_pos hD (n := 0) (by simpa using hsimple)
  have hd : deriv D z≠0 := hD.deriv.analyticOrderAt_eq_zero.mp hdord
  have hder := matchingColumnDeterminant_hasDerivAt U V (deriv U z) (deriv V z) z
    hU.differentiableAt.hasDerivAt hV.differentiableAt.hasDerivAt
  rw [hder.deriv] at hd
  exact matchingColumn_no_chain (U z) (V z) (deriv U z) (deriv V z) hu hz hd a b A B hab he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_SlowConjugation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Schwarz conjugation of the actual regularized H integral and its boundary column. -/

open MeasureTheory
namespace DefocusingNLS

theorem star_cpow_of_mem_slit (x q : ℂ) (hx : x ∈ Complex.slitPlane) :
    star (x^q)=(star x)^(star q) := by
  simpa only [Complex.star_def,Complex.conj_conj] using
    (Complex.conj_cpow x (star q) (Complex.slitPlane_arg_ne_pi hx)).symm

theorem regularizedSlowKernel_star (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : x ∈ Complex.slitPlane) (u : ℝ) (hu : 0 < u) :
    star (regularizedSlowKernel q m x u)=regularizedSlowKernel (star q) m (star x) u := by
  have hp := star_cpow_of_mem_slit (u : ℂ) (q-1) (Complex.ofReal_mem_slitPlane.mpr hu)
  have hb := star_cpow_of_mem_slit (1+(u : ℂ)/x) ((m : ℂ)-1-q)
    (one_add_real_div_mem_slitPlane_of_slit x hx hu.le)
  simp only [regularizedSlowKernel,regularizingBracket,star_mul,star_sub,star_one,hp,hb]
  simp only [star_natCast,star_one,star_add,star_div₀,Complex.star_def,
    Complex.conj_ofReal,← Complex.exp_conj,map_neg]
  ring

theorem regularizedSlowSolution_star (q : ℂ) (m : ℕ) (x : ℂ)
    (hx : x ∈ Complex.slitPlane) :
    star (regularizedSlowSolution q m x)=regularizedSlowSolution (star q) m (star x) := by
  have hi : star (∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel q m x u)=
      ∫ u : ℝ in Set.Ioi 0, regularizedSlowKernel (star q) m (star x) u := by
    rw [Complex.star_def,← integral_conj]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact regularizedSlowKernel_star q m x hx u hu
  simp only [regularizedSlowSolution,star_mul,star_add,star_one,star_inv₀,hi,
    star_cpow_of_mem_slit x (-q) hx,star_neg]
  rw [Complex.star_def,← Complex.Gamma_conj]
  ring

theorem slowBoundaryColumn_star (q : ℂ) (m : ℕ) (s : ℂ)
    (hs : -s ∈ Complex.slitPlane) :
    star (slowBoundaryColumn q m s)=slowBoundaryColumn (star q) m (star s) := by
  ext i
  fin_cases i
  · change star (regularizedSlowSolution q m (-s))=regularizedSlowSolution (star q) m (-star s)
    simpa only [star_neg] using regularizedSlowSolution_star q m (-s) hs
  · change star (q*regularizedSlowSolution (q+1) (m+1) (-s))=
      star q*regularizedSlowSolution (star q+1) (m+1) (-star s)
    rw [star_mul,regularizedSlowSolution_star (q+1) (m+1) (-s) hs]
    simp only [star_add,star_one,star_neg]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialResidual
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Triangular polynomial residuals for the two circular spectral channels. -/

open Polynomial
namespace DefocusingNLS

theorem spectralPolynomialResidual_low_difference (h ν η : ℂ) (A B U V U' V' : ℂ[X])
    (k : ℕ) (hU : X^(k+1) ∣ U'-U) (hV : X^(k+1) ∣ V'-V) :
    (spectralPolynomialResidual h ν η A B U' V').coeff k-
      (spectralPolynomialResidual h ν η A B U V).coeff k=
        -h*Complex.I*((U'-U).coeff (k+1)*(k+1 : ℕ)) := by
  have he : U'.coeff k=U.coeff k := by
    have he := (X_pow_dvd_iff.mp hU) k (Nat.lt_succ_self k)
    rw [coeff_sub] at he
    exact sub_eq_zero.mp he
  have hAU : (A*U').coeff k=(A*U).coeff k := by
    have hd : X^(k+1) ∣ A*U'-A*U := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hU A
    have he := (X_pow_dvd_iff.mp hd) k (Nat.lt_succ_self k)
    rw [coeff_sub] at he
    exact sub_eq_zero.mp he
  have hBV : (B*V').coeff k=(B*V).coeff k := by
    have hd : X^(k+1) ∣ B*V'-B*V := by
      rw [← mul_sub]
      exact dvd_mul_of_dvd_right hV B
    have he := (X_pow_dvd_iff.mp hd) k (Nat.lt_succ_self k)
    rw [coeff_sub] at he
    exact sub_eq_zero.mp he
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,he,hAU,hBV]
  push_cast
  ring

theorem spectralPolynomialResidual_update (h ν η : ℂ) (A B U V : ℂ[X])
    (j k : ℕ) (c d : ℂ) (hk : k ≤ j) :
    (spectralPolynomialResidual h ν η A B (U+monomial (j+1) c) (V+monomial (j+1) d)).coeff k=
      (spectralPolynomialResidual h ν η A B U V).coeff k-
        if k=j then h*Complex.I*((j+1 : ℕ)*c) else 0 := by
  have hU : X^(k+1) ∣ U+monomial (j+1) c-U := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hne : j+1 ≠ i := by omega
    simp [coeff_monomial,hne]
  have hV : X^(k+1) ∣ V+monomial (j+1) d-V := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have hne : j+1 ≠ i := by omega
    simp [coeff_monomial,hne]
  have he := spectralPolynomialResidual_low_difference h ν η A B U V
    (U+monomial (j+1) c) (V+monomial (j+1) d) k hU hV
  by_cases hkj : k=j
  · subst k
    simp only [coeff_monomial,ite_true, if_true,add_sub_cancel_left] at he ⊢
    linear_combination he
  · have hne : j+1 ≠ k+1 := by omega
    simp only [coeff_monomial,hne,ite_false, if_false,add_sub_cancel_left,zero_mul,mul_zero] at he
    simp only [hkj,ite_false, if_false,sub_zero]
    exact sub_eq_zero.mp he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialExpansion
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two normalized slow polynomial columns for the actual odd-power coefficients. -/

open Polynomial
namespace DefocusingNLS

theorem spectralOutgoingPolynomial_constant (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    (spectralOutgoingPolynomial νp νm η m P c j).1.coeff 0=c.1 ∧
      (spectralOutgoingPolynomial νp νm η m P c j).2.coeff 0=c.2 := by
  induction j with
  | zero => simp [spectralOutgoingPolynomial]
  | succ j ih => simpa [spectralOutgoingPolynomial] using ih

theorem spectralOutgoingPolynomial_degree (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    (spectralOutgoingPolynomial νp νm η m P c j).1.natDegree ≤ j ∧
      (spectralOutgoingPolynomial νp νm η m P c j).2.natDegree ≤ j := by
  induction j with
  | zero => simp [spectralOutgoingPolynomial]
  | succ j ih =>
    constructor
    · exact (natDegree_add_le _ _).trans
        (max_le (ih.1.trans (Nat.le_succ j)) (natDegree_monomial_le _))
    · exact (natDegree_add_le _ _).trans
        (max_le (ih.2.trans (Nat.le_succ j)) (natDegree_monomial_le _))

theorem spectralOutgoingPolynomial_residual (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) :
    X^j ∣ (spectralPolynomialResidualPair νp νm η m P
      (spectralOutgoingPolynomial νp νm η m P c j)).1 ∧
    X^j ∣ (spectralPolynomialResidualPair νp νm η m P
      (spectralOutgoingPolynomial νp νm η m P c j)).2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : (j+1 : ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero j
    constructor
    · apply X_pow_dvd_iff.mpr
      intro k hk
      have hkj : k ≤ j := by omega
      change (spectralPolynomialResidual 1 νp η _ _ _ _).coeff k=0
      rw [spectralOutgoingPolynomial]
      rw [spectralPolynomialResidual_update _ _ _ _ _ _ _ j k _ _ hkj]
      by_cases he : k=j
      · subst k
        simp only [ite_true, if_true,one_mul]
        change (spectralPolynomialResidualPair νp νm η m P
          (spectralOutgoingPolynomial νp νm η m P c j)).1.coeff j-
          Complex.I*((j+1 : ℕ)*((spectralPolynomialResidualPair νp νm η m P
            (spectralOutgoingPolynomial νp νm η m P c j)).1.coeff j/(Complex.I*(j+1 : ℕ))))=0
        field_simp [Complex.I_ne_zero,hj]
        ring
      · simp only [he,ite_false, if_false,sub_zero]
        exact X_pow_dvd_iff.mp ih.1 k (by omega)
    · apply X_pow_dvd_iff.mpr
      intro k hk
      have hkj : k ≤ j := by omega
      change (spectralPolynomialResidual (-1) νm η _ _ _ _).coeff k=0
      rw [spectralOutgoingPolynomial]
      rw [spectralPolynomialResidual_update _ _ _ _ _ _ _ j k _ _ hkj]
      by_cases he : k=j
      · subst k
        simp only [ite_true, if_true,neg_one_mul]
        change (spectralPolynomialResidualPair νp νm η m P
          (spectralOutgoingPolynomial νp νm η m P c j)).2.coeff j-
          -Complex.I*((j+1 : ℕ)*((spectralPolynomialResidualPair νp νm η m P
            (spectralOutgoingPolynomial νp νm η m P c j)).2.coeff j/(-Complex.I*(j+1 : ℕ))))=0
        field_simp [Complex.I_ne_zero,hj]
        ring
      · simp only [he,ite_false, if_false,sub_zero]
        exact X_pow_dvd_iff.mp ih.2 k (by omega)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowPolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The angular H coefficients are the coefficients of the free outgoing construction. -/

open Polynomial
namespace DefocusingNLS

theorem spectralFreeSlowCoefficient_zero (ell : ℕ) (q c : ℂ) :
    spectralFreeSlowCoefficient ell q c 0=c := by
  simp [spectralFreeSlowCoefficient,slowAsymptoticJet]

theorem spectralFreeSlowCoefficient_succ (ell : ℕ) (q c : ℂ) (k : ℕ) :
    spectralFreeSlowCoefficient ell q c (k+1)=
      (((ell : ℂ)-2*q-2*k)*((ell : ℂ)-2*q+10-2*k)-
        ((ell*(ell+10) : ℕ) : ℂ))*spectralFreeSlowCoefficient ell q c k/
          (Complex.I*(k+1 : ℕ)) := by
  have hk : (k+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  simp only [spectralFreeSlowCoefficient,slowAsymptoticJet_succ_right,pow_succ,
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem spectralFreeSlowPolynomial_zero (ell : ℕ) (q c : ℂ) :
    spectralFreeSlowPolynomial ell q c 0=C c := by
  simp [spectralFreeSlowPolynomial,spectralFreeSlowCoefficient_zero,monomial_zero_left]

theorem spectralFreeSlowPolynomial_succ (ell : ℕ) (q c : ℂ) (j : ℕ) :
    spectralFreeSlowPolynomial ell q c (j+1)=spectralFreeSlowPolynomial ell q c j+
      monomial (j+1) (spectralFreeSlowCoefficient ell q c (j+1)) := by
  exact Finset.sum_range_succ _ _

theorem spectralFreeSlowPolynomial_degree (ell : ℕ) (q c : ℂ) (j : ℕ) :
    (spectralFreeSlowPolynomial ell q c j).natDegree ≤ j := by
  induction j with
  | zero => rw [spectralFreeSlowPolynomial_zero]; simp
  | succ j ih =>
    rw [spectralFreeSlowPolynomial_succ]
    exact (natDegree_add_le _ _).trans
      (max_le (ih.trans (Nat.le_succ j)) (natDegree_monomial_le _))

theorem spectralFreeSlowPolynomial_coefficient (ell : ℕ) (q c : ℂ) (j k : ℕ)
    (hk : k ≤ j) :
    (spectralFreeSlowPolynomial ell q c j).coeff k=spectralFreeSlowCoefficient ell q c k := by
  classical
  simp [spectralFreeSlowPolynomial,coeff_monomial,hk]

theorem spectralFreeSlowPolynomial_residual_top (ell : ℕ) (q c : ℂ) (j : ℕ) :
    (spectralPolynomialResidual 1 ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
      0 0 (spectralFreeSlowPolynomial ell q c j) 0).coeff j=
      (((ell : ℂ)-2*q-2*j)*((ell : ℂ)-2*q+10-2*j)-
        ((ell*(ell+10) : ℕ) : ℂ))*spectralFreeSlowCoefficient ell q c j := by
  have hz : (spectralFreeSlowPolynomial ell q c j).coeff (j+1)=0 :=
    coeff_eq_zero_of_natDegree_lt
      ((spectralFreeSlowPolynomial_degree ell q c j).trans_lt (Nat.lt_succ_self j))
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,hz,zero_mul,mul_zero,sub_zero,
    spectralFreeSlowPolynomial_coefficient ell q c j j le_rfl]
  push_cast
  ring

theorem spectralOutgoingPolynomial_free_first (ell : ℕ) (q νm c : ℂ) (j : ℕ) :
    spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
      1 0 (c,0) j=(spectralFreeSlowPolynomial ell q c j,0) := by
  induction j with
  | zero => simp [spectralOutgoingPolynomial,spectralFreeSlowPolynomial_zero]
  | succ j ih =>
    rw [spectralOutgoingPolynomial,ih]
    have hp : spectralDiagonalPolynomial 1 0=0 := by simp [spectralDiagonalPolynomial]
    have hc : spectralCrossPolynomial 1 0=0 := by simp [spectralCrossPolynomial]
    simp only [spectralPolynomialResidualPair,hp,hc,map_zero]
    rw [spectralFreeSlowPolynomial_residual_top,← spectralFreeSlowCoefficient_succ,
      ← spectralFreeSlowPolynomial_succ]
    simp [spectralPolynomialResidual,radialPolynomialEuler]

theorem spectralFreeSlowPolynomial_eval (ell : ℕ) (q c x z : ℂ) (j : ℕ)
    (hxz : (4*Complex.I*z)*x=1) :
    (spectralFreeSlowPolynomial ell q c j).eval z=
      c*slowAsymptoticPolynomial q (ell+6) j x := by
  have hx : x ≠ 0 := by intro h; simp [h] at hxz
  have hi : x⁻¹=4*Complex.I*z := by
    have h := (div_eq_iff hx).mpr hxz.symm
    simpa only [one_div] using h
  simp only [spectralFreeSlowPolynomial,eval_finsetSum,eval_monomial,
    slowAsymptoticPolynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [spectralFreeSlowCoefficient,Complex.real_smul,Complex.ofReal_inv,
    Complex.ofReal_natCast,div_eq_mul_inv,← inv_pow,hi,mul_pow]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeConjugatePolynomial
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The second free channel has the conjugate angular H expansion. -/

open Polynomial
namespace DefocusingNLS

theorem spectralPolynomialResidual_free_top (h ν η : ℂ) (P : ℂ[X]) (j : ℕ)
    (hP : P.natDegree ≤ j) :
    (spectralPolynomialResidual h ν η 0 0 P 0).coeff j=
      ((ν-2*j)*(ν+10-2*j)-η)*P.coeff j := by
  have hz : P.coeff (j+1)=0 :=
    coeff_eq_zero_of_natDegree_lt (hP.trans_lt (Nat.lt_succ_self j))
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,hz,zero_mul,mul_zero,sub_zero]
  ring

theorem spectralFreeSlowCoefficient_star_succ (ell : ℕ) (q : ℂ) (k : ℕ) :
    star (spectralFreeSlowCoefficient ell (star q) 1 (k+1))=
      (((ell : ℂ)-2*q-2*k)*((ell : ℂ)-2*q+10-2*k)-((ell*(ell+10) : ℕ) : ℂ))*
        star (spectralFreeSlowCoefficient ell (star q) 1 k)/(-Complex.I*(k+1 : ℕ)) := by
  have hh := congrArg star (spectralFreeSlowCoefficient_succ ell (star q) 1 k)
  simp only [star_mul,star_sub,star_add,star_div₀,star_natCast,star_ofNat,
    Complex.star_def,Complex.conj_I,Complex.conj_conj] at hh
  simp only [Complex.star_def]
  rw [hh]
  ring

theorem spectralOutgoingPolynomial_free_second (ell : ℕ) (q νp : ℂ) (j : ℕ) :
    spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
      1 0 (0,1) j=
        (0,(spectralFreeSlowPolynomial ell (star q) 1 j).map (starRingEnd ℂ)) := by
  induction j with
  | zero => simp [spectralOutgoingPolynomial,spectralFreeSlowPolynomial_zero]
  | succ j ih =>
    rw [spectralOutgoingPolynomial,ih]
    have hp : spectralDiagonalPolynomial 1 0=0 := by simp [spectralDiagonalPolynomial]
    have hc : spectralCrossPolynomial 1 0=0 := by simp [spectralCrossPolynomial]
    have hd : ((spectralFreeSlowPolynomial ell (star q) 1 j).map (starRingEnd ℂ)).natDegree ≤ j :=
      (natDegree_map_le).trans (spectralFreeSlowPolynomial_degree _ _ _ _)
    simp only [spectralPolynomialResidualPair,hp,hc,map_zero]
    rw [spectralPolynomialResidual_free_top _ _ _ _ _ hd]
    rw [coeff_map,spectralFreeSlowPolynomial_coefficient _ _ _ _ _ le_rfl]
    change (_, _+monomial _ (_*star _/(-Complex.I*_)))=(_, _)
    rw [← spectralFreeSlowCoefficient_star_succ,spectralFreeSlowPolynomial_succ,
      Polynomial.map_add,Polynomial.map_monomial]
    simp [spectralPolynomialResidual,radialPolynomialEuler]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularTail
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward weighted integral for the two circular spectral channels. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularTail_hasDerivAt (κ : ℝ) (hκ : 0 < κ) (g : CircularTailSpace) (t : ℝ) :
    let v := circularTail κ hκ g
    HasDerivAt (circularTailEvaluation v)
      ((κ • (v.1 t)+(0,-Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.1 t).2)+g.1 t),
       (κ • (v.2 t)+(0,Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.2 t).2)+g.2 t)) t := by
  intro v
  have hp := radialExteriorTailIntegral_hasDerivAt κ ‖g.1‖ t hκ g.1
    g.1.continuous g.1.norm_coe_le_norm
  have hm := (radialExteriorTailIntegral_hasDerivAt κ ‖star g.2‖ t hκ (star g.2)
    (star g.2).continuous (star g.2).norm_coe_le_norm).star
  change HasDerivAt (fun s => v.1 s) _ t at hp
  change HasDerivAt (fun s => v.2 s) _ t at hm
  have hs (w y : ℂ × ℂ) (c : ℝ) :
      star (κ • w+(0,-Complex.I*(c : ℂ)*w.2)+star y)=
        κ • star w+(0,Complex.I*(c : ℂ)*(star w).2)+y := by
    simp only [star_add,star_smul,star_trivial,star_star]
    congr 1
    apply Prod.ext <;> simp [Prod.star_def]
  have hm' : HasDerivAt (fun s => v.2 s)
      (κ • (v.2 t)+(0,Complex.I*(Real.exp (2*t)/2 : ℝ)*(v.2 t).2)+g.2 t) t :=
    hm.congr_deriv (hs _ _ _)
  exact hp.prodMk hm'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Exact evaluation of the circular polynomial residual and odd-power coefficients. -/

open Polynomial
namespace DefocusingNLS

theorem spectralDiagonalPolynomial_eval (m : ℕ) (P : ℂ[X]) (x : ℝ) :
    (spectralDiagonalPolynomial m P).eval (x : ℂ)=
      spectralDiagonalCoefficient m (P.eval (x : ℂ)) := by
  have hc : (Polynomial.mapRingHom (starRingEnd ℂ) P).eval (x : ℂ)=star (P.eval (x : ℂ)) := by
    simpa only [Polynomial.coe_mapRingHom,Complex.star_def,Complex.conj_ofReal] using
      (Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (x : ℂ))
  simp only [spectralDiagonalPolynomial,spectralDiagonalCoefficient,eval_mul,eval_C,eval_pow,hc]

theorem spectralCrossPolynomial_eval (m : ℕ) (P : ℂ[X]) (x : ℝ) :
    (spectralCrossPolynomial m P).eval (x : ℂ)=
      spectralCrossCoefficient m (P.eval (x : ℂ)) := by
  have hc : (Polynomial.mapRingHom (starRingEnd ℂ) P).eval (x : ℂ)=star (P.eval (x : ℂ)) := by
    simpa only [Polynomial.coe_mapRingHom,Complex.star_def,Complex.conj_ofReal] using
      (Polynomial.eval_map_apply (p := P) (starRingEnd ℂ) (x : ℂ))
  simp only [spectralCrossPolynomial,spectralCrossCoefficient,eval_mul,eval_C,eval_pow,hc]

theorem spectralPolynomialResidual_equation (h ν η : ℂ) (A B U V : ℂ[X]) (t : ℝ) :
    radialExteriorPolynomialFunction (radialPolynomialEuler (radialPolynomialEuler U)) t+
      (2*ν+10)*radialExteriorPolynomialFunction (radialPolynomialEuler U) t+
      (ν*(ν+10)-η)*radialExteriorPolynomialFunction U t+
      h*Complex.I*(Real.exp (2*t)/2 : ℝ)*radialExteriorPolynomialFunction (radialPolynomialEuler U) t-
      radialExteriorPolynomialFunction A t*radialExteriorPolynomialFunction U t-
      radialExteriorPolynomialFunction B t*radialExteriorPolynomialFunction V t=
      radialExteriorPolynomialFunction (spectralPolynomialResidual h ν η A B U V) t := by
  have he : Real.exp (2*t)*Real.exp (-2*t)=1 := by
    rw [← Real.exp_add]
    simp
  have hei : (Real.exp (2*t) : ℂ)*(Real.exp (-2*t) : ℂ)=1 := by exact_mod_cast he
  simp only [radialExteriorPolynomialFunction,spectralPolynomialResidual,eval_add,eval_sub,
    eval_mul,eval_C]
  simp only [radialPolynomialEuler,eval_mul,eval_C,eval_X]
  simp only [Complex.ofReal_div,Complex.ofReal_ofNat]
  linear_combination -h*Complex.I*U.derivative.eval (Real.exp (-2*t) : ℂ)*hei

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularUnweight
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Removing the exponential weight from the coupled spectral correction. -/

open Filter
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularUnweight_hasDerivAt (κ t : ℝ) (νp νm η : ℂ) (m : ℕ)
    (q : ℂ) (v : CircularTailSpace) (R : E₄)
    (hv : HasDerivAt (circularTailEvaluation v)
      (κ • circularTailEvaluation v t+circularLeadingField t (circularTailEvaluation v t)+
        circularBoundedField νp νm η m q (circularTailEvaluation v t)+R) t) :
    HasDerivAt (circularUnweight κ v)
      (circularLeadingField t (circularUnweight κ v t)+
        circularBoundedField νp νm η m q (circularUnweight κ v t)+Real.exp (-κ*t) • R) t := by
  have he : HasDerivAt (fun s : ℝ => Real.exp (-κ*s)) (-κ*Real.exp (-κ*t)) t := by
    convert ((hasDerivAt_id t).const_mul (-κ)).exp using 1 <;> first | (with_reducible_and_instances rfl) | (simp [mul_comm])
  apply (he.smul hv).congr_deriv
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularUnweight,circularLeadingField,circularBoundedField,
      Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Complex.real_smul]
  all_goals push_cast; ring

theorem circularUnweight_norm (κ t : ℝ) (v : CircularTailSpace) :
    ‖circularUnweight κ v t‖ ≤ Real.exp (-κ*t)*‖v‖ := by
  rw [circularUnweight,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (circularTailEvaluation_norm v t) (Real.exp_nonneg _)

theorem circularUnweight_tendsto (κ : ℝ) (hκ : 0 < κ) (v : CircularTailSpace) :
    Tendsto (circularUnweight κ v) atTop (nhds 0) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-κ*t)) atTop (nhds 0) := by
    simpa only [Function.comp_def,neg_mul,id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
  apply squeeze_zero_norm (fun t => circularUnweight_norm κ t v)
  simpa only [zero_mul] using he.mul_const ‖v‖

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Polynomial approximate solutions of the full two-channel spectral equation. -/

open Polynomial Filter
namespace DefocusingNLS

theorem circularPolynomialJet_hasDerivAt (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (U : ℂ[X] × ℂ[X]) (t : ℝ) :
    HasDerivAt (circularPolynomialJet U)
      (circularLeadingField t (circularPolynomialJet U t)+
        circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
          (circularPolynomialJet U t)+circularPolynomialResidualJet νp νm η m P U t) t := by
  have hp := spectralPolynomialResidual_equation 1 νp η
    (spectralDiagonalPolynomial m P) (spectralCrossPolynomial m P) U.1 U.2 t
  have hm := spectralPolynomialResidual_equation (-1) νm η
    (Polynomial.mapRingHom (starRingEnd ℂ) (spectralDiagonalPolynomial m P))
    (Polynomial.mapRingHom (starRingEnd ℂ) (spectralCrossPolynomial m P)) U.2 U.1 t
  have hs (Q : ℂ[X]) :
      radialExteriorPolynomialFunction (Polynomial.mapRingHom (starRingEnd ℂ) Q) t=
        star (radialExteriorPolynomialFunction Q t) := by
    simpa only [radialExteriorPolynomialFunction,Polynomial.coe_mapRingHom,
      Complex.star_def,Complex.conj_ofReal] using
      (Polynomial.eval_map_apply (p := Q) (starRingEnd ℂ) (Real.exp (-2*t) : ℂ))
  have hA : radialExteriorPolynomialFunction (spectralDiagonalPolynomial m P) t=
      spectralDiagonalCoefficient m (radialExteriorPolynomialFunction P t) :=
    spectralDiagonalPolynomial_eval m P (Real.exp (-2*t))
  have hB : radialExteriorPolynomialFunction (spectralCrossPolynomial m P) t=
      spectralCrossCoefficient m (radialExteriorPolynomialFunction P t) :=
    spectralCrossPolynomial_eval m P (Real.exp (-2*t))
  rw [hs,hs,hA,hB] at hm
  rw [hA,hB] at hp
  apply (((radialExteriorPolynomialFunction_hasDerivAt U.1 t).prodMk
    (radialExteriorPolynomialFunction_hasDerivAt (radialPolynomialEuler U.1) t)).prodMk
    ((radialExteriorPolynomialFunction_hasDerivAt U.2 t).prodMk
      (radialExteriorPolynomialFunction_hasDerivAt (radialPolynomialEuler U.2) t))).congr_deriv
  apply Prod.ext <;> apply Prod.ext
  · simp [circularPolynomialJet,circularLeadingField,circularBoundedField,
      circularPolynomialResidualJet]
  · simp only [circularPolynomialJet,circularLeadingField,circularBoundedField,
      circularPolynomialResidualJet,Prod.fst_add,Prod.snd_add,
      spectralPolynomialResidualPair]
    linear_combination hp
  · simp [circularPolynomialJet,circularLeadingField,circularBoundedField,
      circularPolynomialResidualJet]
  · simp only [circularPolynomialJet,circularLeadingField,circularBoundedField,
      circularPolynomialResidualJet,Prod.snd_add,
      spectralPolynomialResidualPair]
    linear_combination hm

theorem circularPolynomialJet_tendsto (U : ℂ[X] × ℂ[X]) :
    Tendsto (circularPolynomialJet U) atTop
      (nhds ((U.1.coeff 0,0),(U.2.coeff 0,0))) := by
  have hzero (P : ℂ[X]) : (radialPolynomialEuler P).coeff 0=0 := by
    simp [radialPolynomialEuler_coeff]
  unfold circularPolynomialJet
  simpa only [hzero] using
    ((radialExteriorPolynomialFunction_tendsto U.1).prodMk_nhds
      (radialExteriorPolynomialFunction_tendsto (radialPolynomialEuler U.1))).prodMk_nhds
      ((radialExteriorPolynomialFunction_tendsto U.2).prodMk_nhds
        (radialExteriorPolynomialFunction_tendsto (radialPolynomialEuler U.2)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialCorrection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Adding a decaying correction to a polynomial spectral column. -/

open Polynomial
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularPolynomial_corrected (νp νm η : ℂ) (m : ℕ) (P : ℂ[X])
    (U : ℂ[X] × ℂ[X]) (Y : ℝ → E₄) (q : ℂ) (t : ℝ)
    (hY : HasDerivAt Y
      (circularLeadingField t (Y t)+circularBoundedField νp νm η m q (Y t)+
        (circularBoundedField νp νm η m q (circularPolynomialJet U t)-
         circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
           (circularPolynomialJet U t))-
        circularPolynomialResidualJet νp νm η m P U t) t) :
    HasDerivAt (fun s => circularPolynomialJet U s+Y s)
      (circularLeadingField t (circularPolynomialJet U t+Y t)+
        circularBoundedField νp νm η m q (circularPolynomialJet U t+Y t)) t := by
  apply ((circularPolynomialJet_hasDerivAt νp νm η m P U t).add hY).congr_deriv
  rw [circularLeadingField_add,circularBoundedField_add]
  abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The unitary circular gauge and uniqueness of a sufficiently rapidly decaying tail. -/

open Set
namespace DefocusingNLS
local notation "E₂" => ℂ × ℂ
local notation "E₄" => E₂ × E₂

theorem circularGauge_norm (t : ℝ) (z : E₄) : ‖circularGauge t z‖=‖z‖ := by
  simp only [circularGauge,Prod.norm_def,norm_mul,norm_star,radialExteriorPhase_norm,one_mul]

theorem circularGauge_hasDerivAt (Z : ℝ → E₄) (t : ℝ) (F : E₄)
    (hZ : HasDerivAt Z (circularLeadingField t (Z t)+F) t) :
    HasDerivAt (fun s => circularGauge s (Z s)) (circularGauge t F) t := by
  have hZp := (ContinuousLinearMap.fst ℝ E₂ E₂).hasFDerivAt.comp_hasDerivAt t hZ
  have hZm := (ContinuousLinearMap.snd ℝ E₂ E₂).hasFDerivAt.comp_hasDerivAt t hZ
  have hZp0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZp
  have hZp1 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZp
  have hZm0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZm
  have hZm1 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hZm
  change HasDerivAt (fun s => (Z s).1.1) (0+F.1.1) t at hZp0
  change HasDerivAt (fun s => (Z s).1.2)
    (-Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).1.2+F.1.2) t at hZp1
  change HasDerivAt (fun s => (Z s).2.1) (0+F.2.1) t at hZm0
  change HasDerivAt (fun s => (Z s).2.2)
    (Complex.I*(Real.exp (2*t)/2 : ℝ)*(Z t).2.2+F.2.2) t at hZm1
  have hp := radialExteriorPhase_second_hasDerivAt 0 t
  have hm : HasDerivAt (fun s => star (radialExteriorPhase 0 s))
      (-Complex.I*(Real.exp (2*t)/2 : ℝ)*star (radialExteriorPhase 0 t)) t := by
    apply hp.star.congr_deriv
    simp only [star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
    ring
  apply ((hZp0.prodMk (hp.mul hZp1)).prodMk (hZm0.prodMk (hm.mul hZm1))).congr_deriv
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularGauge]
  all_goals ring

theorem circularLeadingField_sub (t : ℝ) (z w : E₄) :
    circularLeadingField t (z-w)=circularLeadingField t z-circularLeadingField t w := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [circularLeadingField,mul_sub]

theorem circular_fast_decay_zero (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (M κ C T : ℝ) (q : ℝ → ℂ) (Z : ℝ → E₄)
    (hq : ∀ t, T ≤ t → ‖q t‖ ≤ M)
    (hZ : ∀ t, T ≤ t → HasDerivAt Z
      (circularLeadingField t (Z t)+circularBoundedField νp νm η m (q t) (Z t)) t)
    (hdec : ∀ t, T ≤ t → ‖Z t‖ ≤ C*Real.exp (-κ*t))
    (hκ : circularFieldBound νp νm η m M < κ) (t : ℝ) (ht : T ≤ t) : Z t=0 := by
  let W := fun s => circularGauge s (Z s)
  let W' := fun s => circularGauge s (circularBoundedField νp νm η m (q s) (Z s))
  have hd : ∀ s, T ≤ s → HasDerivAt W (W' s) s := by
    intro s hs
    exact circularGauge_hasDerivAt Z s _ (hZ s hs)
  have hb : ∀ s, T ≤ s → ‖W' s‖ ≤ circularFieldBound νp νm η m M*‖W s‖ := by
    intro s hs
    simpa only [W,W',circularGauge_norm] using
      circularBoundedField_norm νp νm η m hm M (q s) (hq s hs) (Z s)
  have he := eq_zero_of_fast_exponential_decay W W' (circularFieldBound νp νm η m M)
    κ C T (fun s hs => (hd s hs).continuousAt.continuousWithinAt) hd hb
    (fun s hs => by simpa only [W,circularGauge_norm] using hdec s hs) hκ t ht
  apply norm_eq_zero.mp
  rw [← circularGauge_norm t (Z t)]
  exact norm_eq_zero.mpr he

theorem circular_fast_decay_unique (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (M κ C T : ℝ) (q : ℝ → ℂ) (Z W : ℝ → E₄)
    (hq : ∀ t, T ≤ t → ‖q t‖ ≤ M)
    (hZ : ∀ t, T ≤ t → HasDerivAt Z
      (circularLeadingField t (Z t)+circularBoundedField νp νm η m (q t) (Z t)) t)
    (hW : ∀ t, T ≤ t → HasDerivAt W
      (circularLeadingField t (W t)+circularBoundedField νp νm η m (q t) (W t)) t)
    (hdec : ∀ t, T ≤ t → ‖Z t-W t‖ ≤ C*Real.exp (-κ*t))
    (hκ : circularFieldBound νp νm η m M < κ) (t : ℝ) (ht : T ≤ t) : Z t=W t := by
  apply sub_eq_zero.mp
  apply circular_fast_decay_zero νp νm η m hm M κ C T q (fun s => Z s-W s) hq _ hdec hκ t ht
  intro s hs
  apply ((hZ s hs).sub (hW s hs)).congr_deriv
  rw [circularLeadingField_sub,circularBoundedField_sub]
  abel


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Returning a normalized circular spectral solution to the physical radial variable. -/

namespace DefocusingNLS

theorem spectralPhysicalJet_hasDerivAt (h ν η : ℂ) (Y : ℝ → ℂ × ℂ)
    (r : ℝ) (hr : 0 < r) (F : ℂ)
    (hY : HasDerivAt Y ((Y (Real.log r)).2,
      -(2*ν+10)*(Y (Real.log r)).2-(ν*(ν+10)-η)*(Y (Real.log r)).1-
        h*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).2+F) (Real.log r)) :
    HasDerivAt (spectralPhysicalJet ν Y)
      ((spectralPhysicalJet ν Y r).2,
        -(11/(r : ℂ)+h*Complex.I*(r : ℂ)/2)*(spectralPhysicalJet ν Y r).2-
          (-h*Complex.I*ν/2-η/(r : ℂ)^2)*(spectralPhysicalJet ν Y r).1+
          Complex.exp (ν*(Real.log r : ℂ))/(r : ℂ)^2*F) r := by
  let A := Complex.exp (ν*(Real.log r : ℂ))
  let f := (Y (Real.log r)).1
  let g := (Y (Real.log r)).2
  let g' := -(2*ν+10)*g-(ν*(ν+10)-η)*f-
    h*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*g+F
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hlog := Real.hasDerivAt_log hr.ne'
  have hA := (hlog.ofReal_comp.const_mul ν).cexp
  have hf := hY.fst
  have hg := hY.snd
  change HasDerivAt (fun t => (Y t).1) g (Real.log r) at hf
  change HasDerivAt (fun t => (Y t).2) g' (Real.log r) at hg
  have hfr : HasDerivAt (fun t => (Y (Real.log t)).1) (g/(r : ℂ)) r := by
    simpa only [Function.comp_def,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm] using
      hf.scomp r hlog
  have hgr : HasDerivAt (fun t => (Y (Real.log t)).2) (g'/(r : ℂ)) r := by
    simpa only [Function.comp_def,Complex.real_smul,div_eq_mul_inv,Complex.ofReal_inv,mul_comm] using
      hg.scomp r hlog
  have hfac : HasDerivAt (fun t : ℝ => Complex.exp (ν*(Real.log t : ℂ))/(t : ℂ))
      (A*(ν-1)/(r : ℂ)^2) r := by
    refine (hA.div (hasDerivAt_id r).ofReal_comp hrC).congr_deriv (Eq.symm ?_)
    · dsimp only [A,id_eq]
      push_cast
      field_simp
  have hvalue : HasDerivAt (fun t => Complex.exp (ν*(Real.log t : ℂ))*(Y (Real.log t)).1)
      (A/(r : ℂ)*(ν*f+g)) r := by
    apply (hA.mul hfr).congr_deriv
    change A*(ν*(r⁻¹ : ℝ))*f+A*(g/(r : ℂ)) = _
    push_cast
    field_simp
  have hh := hvalue.prodMk (hfac.mul ((hfr.const_mul ν).add hgr))
  apply hh.congr_deriv
  apply Prod.ext
  · rfl
  · have hexp : Real.exp (2*Real.log r)=r^2 := by
      rw [two_mul,Real.exp_add,Real.exp_log hr]
      ring
    change A*(ν-1)/(r : ℂ)^2*(ν*f+g)+(A/(r : ℂ))*(ν*(g/(r : ℂ))+g'/(r : ℂ)) = _
    dsimp only [spectralPhysicalJet]
    change _=-(11/(r : ℂ)+h*Complex.I*(r : ℂ)/2)*(A/(r : ℂ)*(ν*f+g))-
      (-h*Complex.I*ν/2-η/(r : ℂ)^2)*(A*f)+A/(r : ℂ)^2*F
    dsimp only [g']
    rw [hexp]
    push_cast
    field_simp
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowJet
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing H solution in every angular mode of the free spectral equation. -/

namespace DefocusingNLS

theorem spectralFreeSlowJet_hasDerivAt (q : ℂ) (M : ℕ) (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (spectralFreeSlowJet q M)
      ((spectralFreeSlowJet q M t).2,
       -(2*(M : ℂ)-2-4*q+Complex.I*(Real.exp (2*t)/2 : ℝ))*
          (spectralFreeSlowJet q M t).2-
        4*q*(q+1-M)*(spectralFreeSlowJet q M t).1) t := by
  have hx := hasDerivAt_radialFreeSlowArgument t
  have hF := (hasDerivAt_normalizedSlowFirst_value q M (radialFreeSlowArgument t) hq
    (radialFreeSlowArgument_mem_slit t)).scomp t hx
  have hFd : HasDerivAt (fun s => normalizedSlowFirst q M (radialFreeSlowArgument s))
      (deriv (normalizedSlowFirst q M) (radialFreeSlowArgument t)*
        (2*radialFreeSlowArgument t)) t := by
    refine ((hasDerivAt_normalizedSlowFirst q M (radialFreeSlowArgument t) hq
      (radialFreeSlowArgument_mem_slit t)).scomp t hx).congr_deriv (Eq.symm ?_)
    · rw [(hasDerivAt_normalizedSlowFirst q M (radialFreeSlowArgument t) hq
        (radialFreeSlowArgument_mem_slit t)).deriv]
      simp only [smul_eq_mul]
      ring
  have hv : HasDerivAt (fun s => normalizedSlowSolution q M (radialFreeSlowArgument s))
      (spectralFreeSlowJet q M t).2 t := by
    exact hF
  have hd := (hx.const_mul 2).mul hFd
  have hK := normalizedSlowSolution_equation q M (radialFreeSlowArgument t) hq
    (by rw [radialFreeSlowArgument_re]) (radialFreeSlowArgument_ne_zero t)
  have hX : Complex.I*(Real.exp (2*t)/2 : ℝ) = -2*radialFreeSlowArgument t := by
    simp only [radialFreeSlowArgument]
    push_cast
    ring
  apply (hv.prodMk hd).congr_deriv
  apply Prod.ext
  · rfl
  · rw [hX]
    dsimp only [spectralFreeSlowJet]
    linear_combination 4*hK

theorem spectralFreeAngularJet_hasDerivAt (ell : ℕ) (q : ℂ)
    (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (spectralFreeSlowJet q (ell+6))
      ((spectralFreeSlowJet q (ell+6) t).2,
       -(2*((ell : ℂ)-2*q)+10)*(spectralFreeSlowJet q (ell+6) t).2-
        (((ell : ℂ)-2*q)*((ell : ℂ)-2*q+10)-((ell*(ell+10) : ℕ) : ℂ))*
          (spectralFreeSlowJet q (ell+6) t).1-
        Complex.I*(Real.exp (2*t)/2 : ℝ)*(spectralFreeSlowJet q (ell+6) t).2) t := by
  apply (spectralFreeSlowJet_hasDerivAt q (ell+6) hq t).congr_deriv
  apply Prod.ext
  · rfl
  · push_cast
    ring

theorem spectralFreeAngularPhysical_hasDerivAt (ell : ℕ) (q : ℂ)
    (hq : -1 < q.re) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralPhysicalJet ((ell : ℂ)-2*q) (spectralFreeSlowJet q (ell+6)))
      ((spectralPhysicalJet ((ell : ℂ)-2*q) (spectralFreeSlowJet q (ell+6)) r).2,
       -(11/(r : ℂ)+Complex.I*(r : ℂ)/2)*
          (spectralPhysicalJet ((ell : ℂ)-2*q) (spectralFreeSlowJet q (ell+6)) r).2-
        (-Complex.I*((ell : ℂ)-2*q)/2-((ell*(ell+10) : ℕ) : ℂ)/(r : ℂ)^2)*
          (spectralPhysicalJet ((ell : ℂ)-2*q) (spectralFreeSlowJet q (ell+6)) r).1) r := by
  simpa only [one_mul,mul_one,add_zero,mul_zero,zero_div,neg_mul] using
    spectralPhysicalJet_hasDerivAt 1 ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
      (spectralFreeSlowJet q (ell+6)) r hr 0
      (by simpa only [one_mul,add_zero] using spectralFreeAngularJet_hasDerivAt ell q hq (Real.log r))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowAsymptotic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Actual remainder estimates for the free angular H columns. -/

open Polynomial
namespace DefocusingNLS

theorem spectralFreeSlowPolynomial_euler_shift (ell : ℕ) (q c : ℂ) (j : ℕ) :
    radialPolynomialEuler (spectralFreeSlowPolynomial ell q c (j+1))=
      C (-8*Complex.I*c*q*((ell : ℂ)+5-q))*
        (X*spectralFreeSlowPolynomial ell (q+1) 1 j) := by
  ext k
  rw [radialPolynomialEuler_coeff,coeff_C_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul]
    by_cases hk : k ≤ j
    · rw [spectralFreeSlowPolynomial_coefficient _ _ _ _ _ (Nat.succ_le_succ hk),
        spectralFreeSlowPolynomial_coefficient _ _ _ _ _ hk]
      simp only [spectralFreeSlowCoefficient,slowAsymptoticJet,
        Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
      field_simp
      ring
    · have hk' : j < k := Nat.lt_of_not_ge hk
      rw [coeff_eq_zero_of_natDegree_lt ((spectralFreeSlowPolynomial_degree _ _ _ _).trans_lt
          (Nat.succ_lt_succ hk')),
        coeff_eq_zero_of_natDegree_lt ((spectralFreeSlowPolynomial_degree _ _ _ _).trans_lt hk'),
        mul_zero,mul_zero]

theorem spectralFreeSlowValue_remainder (ell : ℕ) (q : ℂ) (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖(spectralFreeSlowJet q (ell+6) t).1-
        radialExteriorPolynomialFunction (spectralFreeSlowPolynomial ell q 1 j) t‖ ≤
          C*Real.exp (-(2*((j+1 : ℕ) : ℝ))*t) := by
  obtain ⟨A,hA,hb⟩ := regularizedSlowSolution_allOrders_remainder j q (ell+6) hq
  refine ⟨A*4^(j+1),by positivity,?_⟩
  intro t ht
  have he := spectralFreeSlowPolynomial_eval ell q 1 (radialFreeSlowArgument t)
    (Real.exp (-2*t) : ℂ) j (radialFreeSlowArgument_reciprocal t)
  change ‖normalizedSlowSolution q (ell+6) (radialFreeSlowArgument t)-
    (spectralFreeSlowPolynomial ell q 1 j).eval (Real.exp (-2*t) : ℂ)‖ ≤ _
  rw [he,one_mul]
  calc
    _ ≤ A/‖radialFreeSlowArgument t‖^(j+1) :=
      hb _ (by rw [radialFreeSlowArgument_re]) (radialFreeSlowArgument_large t ht)
    _ = _ := by rw [div_eq_mul_one_div,radialFreeSlowArgument_inverse_power]; ring

theorem spectralFreeSlowVelocity_remainder (ell : ℕ) (q : ℂ) (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖(spectralFreeSlowJet q (ell+6) t).2-
        radialExteriorPolynomialFunction
          (radialPolynomialEuler (spectralFreeSlowPolynomial ell q 1 (j+1))) t‖ ≤
          C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*t) := by
  have hq1 : -1 < (q+1).re := by change -1 < q.re+1; linarith
  obtain ⟨A,hA,hb⟩ := regularizedSlowSolution_allOrders_remainder j (q+1) (ell+6) hq1
  let c : ℂ := -2*q*((ell : ℂ)+5-q)
  refine ⟨‖c‖*A*4^(j+2),by positivity,?_⟩
  intro t ht
  let x := radialFreeSlowArgument t
  have hx : x ≠ 0 := radialFreeSlowArgument_ne_zero t
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hv : (spectralFreeSlowJet q (ell+6) t).2=
      c/x*normalizedSlowSolution (q+1) (ell+6) x := by
    rw [spectralFreeSlowJet,normalizedSlowFirst_eq_shift q (ell+6) _ hq
      (by rw [radialFreeSlowArgument_re]) hx]
    dsimp only [c,x]
    push_cast
    field_simp
    ring
  have hrec : 4*Complex.I*(Real.exp (-2*t) : ℂ)=1/x :=
    (eq_div_iff hx).mpr (radialFreeSlowArgument_reciprocal t)
  have hp : radialExteriorPolynomialFunction
      (radialPolynomialEuler (spectralFreeSlowPolynomial ell q 1 (j+1))) t=
      c/x*slowAsymptoticPolynomial (q+1) (ell+6) j x := by
    rw [radialExteriorPolynomialFunction,spectralFreeSlowPolynomial_euler_shift,
      eval_mul,eval_C,eval_mul,eval_X,spectralFreeSlowPolynomial_eval ell (q+1) 1 x _ j
        (radialFreeSlowArgument_reciprocal t),one_mul]
    calc
      _ = c*(4*Complex.I*(Real.exp (-2*t) : ℂ))*
          slowAsymptoticPolynomial (q+1) (ell+6) j x := by dsimp [c] <;> ring
      _ = _ := by rw [hrec]; ring
  rw [hv,hp,← mul_sub,norm_mul,norm_div]
  calc
    _ ≤ (‖c‖/‖x‖)*(A/‖x‖^(j+1)) :=
      mul_le_mul_of_nonneg_left (hb x (by rw [radialFreeSlowArgument_re])
        (radialFreeSlowArgument_large t ht)) (by positivity)
    _ = (‖c‖*A)*(1/‖x‖^(j+2)) := by
      rw [show j+2=(j+1)+1 by omega,pow_succ]
      field_simp
      ring
    _ = _ := by rw [radialFreeSlowArgument_inverse_power]; ring

theorem spectralFreeSlowJet_remainder (ell : ℕ) (q : ℂ) (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖spectralFreeSlowJet q (ell+6) t-
        radialPolynomialJet (spectralFreeSlowPolynomial ell q 1 (j+1)) t‖ ≤
          C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*t) := by
  obtain ⟨A,hA,hv⟩ := spectralFreeSlowValue_remainder ell q hq (j+1)
  obtain ⟨B,hB,hw⟩ := spectralFreeSlowVelocity_remainder ell q hq j
  refine ⟨max A B,le_max_of_le_left hA,?_⟩
  intro t ht
  change max ‖(spectralFreeSlowJet q (ell+6) t).1-
      radialExteriorPolynomialFunction _ t‖
    ‖(spectralFreeSlowJet q (ell+6) t).2-radialExteriorPolynomialFunction _ t‖ ≤ _
  exact max_le
    ((hv t ht).trans (mul_le_mul_of_nonneg_right (le_max_left A B) (Real.exp_nonneg _)))
    ((hw t ht).trans (mul_le_mul_of_nonneg_right (le_max_right A B) (Real.exp_nonneg _)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual free outgoing correction equals the explicit angular H column. -/

open Set
namespace DefocusingNLS

theorem spectralFreeFirstColumn_hasDerivAt (ell : ℕ) (q νm : ℂ)
    (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (spectralFreeFirstColumn ell q)
      (circularLeadingField t (spectralFreeFirstColumn ell q t)+
        circularBoundedField ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (spectralFreeFirstColumn ell q t)) t := by
  have h := (spectralFreeAngularJet_hasDerivAt ell q hq t).prodMk
    (hasDerivAt_const t (0 : ℂ × ℂ))
  apply h.congr_deriv
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralFreeFirstColumn,circularLeadingField,circularBoundedField,
      spectralDiagonalCoefficient,spectralCrossCoefficient,Prod.fst_add,Prod.snd_add,
      Prod.fst_zero,Prod.snd_zero,zero_pow (by omega : 1 ≠ 0),zero_pow (by omega : 1+1 ≠ 0),
      mul_zero,zero_mul,star_zero,add_zero,zero_add,sub_zero]
  ring

theorem spectralFreeFirstColumn_remainder (ell : ℕ) (q νm : ℂ)
    (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖spectralFreeFirstColumn ell q t-circularPolynomialJet
        (spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (1,0) (j+1)) t‖ ≤ C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*t) := by
  obtain ⟨C,hC,hb⟩ := spectralFreeSlowJet_remainder ell q hq j
  refine ⟨C,hC,?_⟩
  intro t ht
  rw [spectralOutgoingPolynomial_free_first]
  simpa [spectralFreeFirstColumn,circularPolynomialJet,radialPolynomialJet,
    radialExteriorPolynomialFunction,radialPolynomialEuler,Prod.norm_def] using hb t ht

theorem spectralFreeFirstColumn_eq_correction (ell : ℕ) (q νm : ℂ)
    (hq : -1 < q.re) (j : ℕ) (w : CircularTailSpace) (T : ℝ)
    (hgap : circularFieldBound ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
      1 0 < 2*((j+1 : ℕ) : ℝ))
    (hY : ∀ t, T ≤ t → HasDerivAt
      (fun s => circularPolynomialJet
        (spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (1,0) (j+1)) s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s)
      (circularLeadingField t (circularPolynomialJet
        (spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (1,0) (j+1)) t+circularUnweight (2*((j+1 : ℕ) : ℝ)) w t)+
       circularBoundedField ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ) 1 0
        (circularPolynomialJet
          (spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
            1 0 (1,0) (j+1)) t+circularUnweight (2*((j+1 : ℕ) : ℝ)) w t)) t) :
    ∀ t, max T (max 0 (Real.log 4/2)) ≤ t →
      circularPolynomialJet
        (spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (1,0) (j+1)) t+circularUnweight (2*((j+1 : ℕ) : ℝ)) w t=
        spectralFreeFirstColumn ell q t := by
  let P := spectralOutgoingPolynomial ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
    1 0 (1,0) (j+1)
  let Y := fun s => circularPolynomialJet P s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s
  let S := max T (max 0 (Real.log 4/2))
  obtain ⟨C,hC,hb⟩ := spectralFreeFirstColumn_remainder ell q νm hq j
  intro t ht
  apply circular_fast_decay_unique ((ell : ℂ)-2*q) νm ((ell*(ell+10) : ℕ) : ℂ)
    1 (by omega) 0 (2*((j+1 : ℕ) : ℝ)) (C+‖w‖) S (fun _ => 0) Y
    (spectralFreeFirstColumn ell q) (by simp) (fun s hs => hY s ((le_max_left _ _).trans hs))
    (fun s _ => spectralFreeFirstColumn_hasDerivAt ell q νm hq s) _ hgap t ht
  intro s hs
  have hs0 : 0 ≤ s := (le_max_left 0 _).trans ((le_max_right T _).trans hs)
  have hsl : Real.log 4/2 ≤ s := (le_max_right 0 _).trans ((le_max_right T _).trans hs)
  have he : Real.exp (-(2*((j+2 : ℕ) : ℝ))*s) ≤
      Real.exp (-(2*((j+1 : ℕ) : ℝ))*s) := by
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  change ‖(circularPolynomialJet P s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s)-
    spectralFreeFirstColumn ell q s‖ ≤ _
  calc
    _ ≤ ‖circularPolynomialJet P s-spectralFreeFirstColumn ell q s‖+
        ‖circularUnweight (2*((j+1 : ℕ) : ℝ)) w s‖ := by
      rw [show circularPolynomialJet P s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s-
        spectralFreeFirstColumn ell q s=(circularPolynomialJet P s-
          spectralFreeFirstColumn ell q s)+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s by abel]
      exact norm_add_le _ _
    _ ≤ C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*s)+
        Real.exp (-(2*((j+1 : ℕ) : ℝ))*s)*‖w‖ :=
      add_le_add (by simpa only [norm_sub_rev] using hb s hsl) (circularUnweight_norm _ _ _)
    _ ≤ C*Real.exp (-(2*((j+1 : ℕ) : ℝ))*s)+
        Real.exp (-(2*((j+1 : ℕ) : ℝ))*s)*‖w‖ :=
      add_le_add (mul_le_mul_of_nonneg_left he hC) le_rfl
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSecondColumn
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The opposite circular H solution and its actual outgoing remainder. -/

open Polynomial
namespace DefocusingNLS

theorem radialPolynomialEuler_map_star (P : ℂ[X]) :
    radialPolynomialEuler (P.map (starRingEnd ℂ))=
      (radialPolynomialEuler P).map (starRingEnd ℂ) := by
  ext k
  simp only [radialPolynomialEuler_coeff,coeff_map,map_mul,map_neg,map_natCast,map_ofNat]

theorem radialPolynomialJet_map_star (P : ℂ[X]) (t : ℝ) :
    radialPolynomialJet (P.map (starRingEnd ℂ)) t=star (radialPolynomialJet P t) := by
  have he (Q : ℂ[X]) : radialExteriorPolynomialFunction (Q.map (starRingEnd ℂ)) t=
      star (radialExteriorPolynomialFunction Q t) := by
    simpa only [radialExteriorPolynomialFunction,Complex.star_def,Complex.conj_ofReal] using
      Q.eval_map_apply (starRingEnd ℂ) (Real.exp (-2*t) : ℂ)
  simp only [radialPolynomialJet,radialPolynomialEuler_map_star,he,Prod.star_def]

theorem spectralFreeSecondColumn_hasDerivAt (ell : ℕ) (q νp : ℂ)
    (hq : -1 < q.re) (t : ℝ) :
    HasDerivAt (spectralFreeSecondColumn ell q)
      (circularLeadingField t (spectralFreeSecondColumn ell q t)+
        circularBoundedField νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (spectralFreeSecondColumn ell q t)) t := by
  have hq' : -1 < (star q).re := by simpa only [Complex.star_def,Complex.conj_re] using hq
  have h := spectralFreeAngularJet_hasDerivAt ell (star q) hq' t
  have hs := HasDerivAt.star h
  have hd := (hasDerivAt_const t (0 : ℂ × ℂ)).prodMk hs
  apply hd.congr_deriv
  apply Prod.ext <;> apply Prod.ext <;>
    simp [spectralFreeSecondColumn,circularLeadingField,circularBoundedField,
      spectralDiagonalCoefficient,spectralCrossCoefficient,Prod.star_def,
      star_add,star_sub,star_mul,star_neg,Complex.conj_I,
      ← Complex.exp_conj,Complex.conj_ofReal,map_ofNat,mul_comm]
  ring

theorem spectralFreeSecondColumn_remainder (ell : ℕ) (q νp : ℂ)
    (hq : -1 < q.re) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, Real.log 4/2 ≤ t →
      ‖spectralFreeSecondColumn ell q t-circularPolynomialJet
        (spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (0,1) (j+1)) t‖ ≤ C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*t) := by
  have hq' : -1 < (star q).re := by simpa only [Complex.star_def,Complex.conj_re] using hq
  obtain ⟨C,hC,hb⟩ := spectralFreeSlowJet_remainder ell (star q) hq' j
  refine ⟨C,hC,?_⟩
  intro t ht
  rw [spectralOutgoingPolynomial_free_second]
  have hz : radialPolynomialJet (0 : ℂ[X]) t=0 := by
    simp [radialPolynomialJet,radialExteriorPolynomialFunction,radialPolynomialEuler]
  change ‖((0 : ℂ × ℂ),star (spectralFreeSlowJet (star q) (ell+6) t))-
    (radialPolynomialJet 0 t,radialPolynomialJet ((spectralFreeSlowPolynomial ell (star q) 1 (j+1)).map
      (starRingEnd ℂ)) t)‖ ≤ _
  rw [hz,radialPolynomialJet_map_star]
  rw [Prod.norm_def]
  change max ‖(0 : ℂ × ℂ)-0‖ ‖star (spectralFreeSlowJet (star q) (ell+6) t)-
    star (radialPolynomialJet (spectralFreeSlowPolynomial ell (star q) 1 (j+1)) t)‖ ≤ _
  rw [sub_self,norm_zero,← star_sub,norm_star,max_eq_right (norm_nonneg _)]
  exact hb t ht

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSlowBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical free column and the H/H' column used by the certified determinant. -/

namespace DefocusingNLS

theorem spectralFreeAngularPhysical_eq_H_jet (ell : ℕ) (q : ℂ) (r : ℝ) :
    let x := radialFreeSlowArgument (Real.log r)
    let a := Complex.exp (((ell : ℂ)-2*q)*(Real.log r : ℂ))*x^q
    spectralPhysicalJet ((ell : ℂ)-2*q) (spectralFreeSlowJet q (ell+6)) r=
      (a*regularizedSlowSolution q (ell+6) x,
       a/(r : ℂ)*((ell : ℂ)*regularizedSlowSolution q (ell+6) x+
         2*x*deriv (regularizedSlowSolution q (ell+6)) x)) := by
  dsimp only
  let x := radialFreeSlowArgument (Real.log r)
  have hx : x ≠ 0 := radialFreeSlowArgument_ne_zero _
  have he : x^(q-1)*x=x^q := by
    calc
      _ = x^(q-1)*x^(1 : ℂ) := by rw [Complex.cpow_one]
      _ = x^((q-1)+1) := (Complex.cpow_add _ _ hx).symm
      _ = _ := by congr 1; ring
  apply Prod.ext
  · dsimp only [spectralPhysicalJet,spectralFreeSlowJet,normalizedSlowSolution]
    ring
  · change Complex.exp (((ell : ℂ)-2*q)*(Real.log r : ℂ))/(r : ℂ)*
        (((ell : ℂ)-2*q)*(x^q*regularizedSlowSolution q (ell+6) x)+
          2*x*(q*x^(q-1)*regularizedSlowSolution q (ell+6) x+
            x^q*deriv (regularizedSlowSolution q (ell+6)) x)) = _
    linear_combination 2*Complex.exp (((ell : ℂ)-2*q)*(Real.log r : ℂ))/(r : ℂ)*
      q*regularizedSlowSolution q (ell+6) x*he

theorem spectralFreeAngularPhysical_eq_boundaryColumn (ell : ℕ) (q : ℂ)
    (hq : -1 < q.re) (r : ℝ) :
    let x := radialFreeSlowArgument (Real.log r)
    let a := Complex.exp (((ell : ℂ)-2*q)*(Real.log r : ℂ))*x^q
    let u := slowBoundaryColumn q (ell+6) (-x)
    a ≠ 0 ∧
      spectralPhysicalJet ((ell : ℂ)-2*q) (spectralFreeSlowJet q (ell+6)) r=
        (a*u 0,a/(r : ℂ)*((ell : ℂ)*u 0-2*x*u 1)) := by
  dsimp only
  let x := radialFreeSlowArgument (Real.log r)
  have hx : x ≠ 0 := radialFreeSlowArgument_ne_zero _
  have hrx : x.re=0 := radialFreeSlowArgument_re _
  have hix : x.im ≠ 0 := by
    intro h
    exact hx (Complex.ext hrx h)
  have hu := slowBoundaryColumn_eq_jet q (ell+6) (-x) hq (by simp [hrx])
    (by simpa only [Complex.neg_im,neg_ne_zero] using hix)
  change _ ≠ 0 ∧ _
  constructor
  · exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.cpow_ne_zero_iff.mpr (Or.inl hx))
  · rw [spectralFreeAngularPhysical_eq_H_jet]
    rw [hu]
    simp only [neg_neg,Matrix.cons_val_zero,Matrix.cons_val_one]
    apply Prod.ext
    · rfl
    · ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSecondBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The second physical free column has the opposite imaginary H argument. -/

namespace DefocusingNLS

theorem spectralPhysicalJet_star (ν : ℂ) (Y : ℝ → ℂ × ℂ) (r : ℝ) :
    spectralPhysicalJet (star ν) (fun t => star (Y t)) r=star (spectralPhysicalJet ν Y r) := by
  apply Prod.ext <;>
    simp [spectralPhysicalJet,Prod.star_def,star_add,star_mul,star_div₀,
      ← Complex.exp_conj]
  all_goals ring

theorem radialFreeSlowArgument_star (t : ℝ) :
    star (radialFreeSlowArgument t)=-radialFreeSlowArgument t := by
  apply Complex.ext
  · simp [radialFreeSlowArgument_re]
  · simp

theorem spectralFreeSecondPhysical_eq_boundaryColumn (ell : ℕ) (q : ℂ)
    (hq : -1 < q.re) (r : ℝ) :
    let x := radialFreeSlowArgument (Real.log r)
    let a := star (Complex.exp (((ell : ℂ)-2*star q)*(Real.log r : ℂ))*x^(star q))
    let u := slowBoundaryColumn q (ell+6) x
    a ≠ 0 ∧
      spectralPhysicalJet ((ell : ℂ)-2*q) (fun t => (spectralFreeSecondColumn ell q t).2) r=
        (a*u 0,a/(r : ℂ)*((ell : ℂ)*u 0+2*x*u 1)) := by
  dsimp only
  let x := radialFreeSlowArgument (Real.log r)
  let A := Complex.exp (((ell : ℂ)-2*star q)*(Real.log r : ℂ))*x^(star q)
  let u := slowBoundaryColumn (star q) (ell+6) (-x)
  let v := slowBoundaryColumn q (ell+6) x
  have hq' : -1 < (star q).re := by simpa only [Complex.star_def,Complex.conj_re] using hq
  have hh := spectralFreeAngularPhysical_eq_boundaryColumn ell (star q) hq' r
  have hxs : star x=-x := radialFreeSlowArgument_star _
  have hu := slowBoundaryColumn_star (star q) (ell+6) (-x)
    (by simpa only [neg_neg] using radialFreeSlowArgument_mem_slit (Real.log r))
  have hpar : star ((ell : ℂ)-2*star q)=(ell : ℂ)-2*q := by
    simp [star_sub,star_mul]
    ring
  refine ⟨star_ne_zero.mpr hh.1,?_⟩
  have hu' : star u=v := by
    simpa only [star_star,star_neg,hxs,neg_neg] using hu
  have h0 := congrFun hu' 0
  have h1 := congrFun hu' 1
  change star (u 0)=v 0 at h0
  change star (u 1)=v 1 at h1
  have hrstar : star (r : ℂ)=(r : ℂ) := Complex.conj_ofReal r
  calc
    _ = star (spectralPhysicalJet ((ell : ℂ)-2*star q)
        (spectralFreeSlowJet (star q) (ell+6)) r) := by
      rw [← spectralPhysicalJet_star,hpar]
      rfl
    _ = star (A*u 0,A/(r : ℂ)*((ell : ℂ)*u 0-2*x*u 1)) := congrArg star hh.2
    _ = _ := by
      apply Prod.ext
      · change star (A*u 0)=star A*v 0
        rw [star_mul,h0]
        ring
      · change star (A/(r : ℂ)*((ell : ℂ)*u 0-2*x*u 1))=
          star A/(r : ℂ)*((ell : ℂ)*v 0+2*x*v 1)
        simp only [star_mul,star_div₀,star_sub,star_natCast,star_ofNat,h0,h1,hxs,hrstar]
        ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeCoreBoundary
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The constrained free core conditions give exactly the certified H determinant. -/

namespace DefocusingNLS

theorem spectralFreeCoreBoundary_determinant (ell : ℕ) (r : ℝ)
    (x a b : ℂ) (u v : Fin 2 → ℂ) :
    matchingColumnDeterminant
      (spectralFreeCoreBoundary ell r
        ((a*u 0,a/(r : ℂ)*((ell : ℂ)*u 0-2*x*u 1)),0))
      (spectralFreeCoreBoundary ell r
        (0,(b*v 0,b/(r : ℂ)*((ell : ℂ)*v 0+2*x*v 1))))=
      (-2*x*a*b/(r : ℂ))*matchingColumnDeterminant u v := by
  simp only [matchingColumnDeterminant,spectralFreeCoreBoundary,
    Matrix.cons_val_zero,Matrix.cons_val_one,Prod.fst_zero,Prod.snd_zero]
  ring

theorem radialFreeSlowArgument_log (r : ℝ) (hr : 0 < r) :
    radialFreeSlowArgument (Real.log r)=-Complex.I*(r^2/4 : ℝ) := by
  have he : Real.exp (2*Real.log r)=r^2 := by
    rw [two_mul,Real.exp_add,Real.exp_log hr]
    ring
  rw [radialFreeSlowArgument,he]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoreBoundaryLinear
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The two free core conditions form a fixed continuous complex linear map. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFreeCoreBoundaryCLM_apply (ell : ℕ) (r : ℝ) (U : E₄) :
    spectralFreeCoreBoundaryCLM ell r U = spectralFreeCoreBoundary ell r U := by
  funext i
  fin_cases i <;>
    simp [spectralFreeCoreBoundaryCLM,spectralFreeCoreBoundary]

theorem spectralFreeCoreBoundary_hasDerivAt (ell : ℕ) (r : ℝ) (U : ℂ → E₄)
    (D : E₄) (z : ℂ) (hU : HasDerivAt U D z) :
    HasDerivAt (fun lam => spectralFreeCoreBoundary ell r (U lam))
      (spectralFreeCoreBoundary ell r D) z := by
  simpa only [Function.comp_def,spectralFreeCoreBoundaryCLM_apply] using
    (spectralFreeCoreBoundaryCLM ell r).hasFDerivAt.comp_hasDerivAt z hU

theorem spectralFreeCoreBoundary_analyticAt (ell : ℕ) (r : ℝ) (U : ℂ → E₄)
    (z : ℂ) (hU : AnalyticAt ℂ U z) :
    AnalyticAt ℂ (fun lam => spectralFreeCoreBoundary ell r (U lam)) z := by
  simpa only [Function.comp_def,spectralFreeCoreBoundaryCLM_apply] using
    ((spectralFreeCoreBoundaryCLM ell r).analyticAt (U z)).comp hU

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialExteriorTailData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded polynomial residual data and decay after removing the exterior weight. -/

open Set Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem boundedRadialResidual_apply (P : ℂ[X]) (t : ℝ) :
    boundedRadialResidual P t=(0,-boundedRadialPolynomial P t) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianFourier
attribute [-instance] _root_.OAI.DefocusingNLS.frequencyLattice_vaddInvariant_volume _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Almost-sure Sobolev summability of the Gaussian Fourier coefficients

The underlying independent coefficients are constructed using Mathlib's
countable product measure. Their weighted square sum is almost surely finite
at the exact threshold `α > k + 6` from Corollary 1.2.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace DefocusingNLS

instance instIsProbabilityMeasureForallSubtypeEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexFourierGaussianLaw : IsProbabilityMeasure fourierGaussianLaw := by
  unfold fourierGaussianLaw
  first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreePhysicalEquation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual free H profile solves the stationary radial equation in physical radius. -/

open Set Filter
namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingFreeJet_hasDerivAt (z : ProfileMatchingBall) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialShootingFreeJet z)
      ((radialShootingFreeJet z r).2,
       -radialFreeCoefficient r*(radialShootingFreeJet z r).2-
         (radialShootingB (profileMatchingParameter z) : ℂ)*(radialShootingFreeJet z r).1) r := by
  let q := radialShootingQ z
  let J := radialFreeSlowJet q (radialShootingM z)
  have hq : -1 < q.re := by simp [q,radialShootingQ]
  have hJ : HasDerivAt J ((J (Real.log r)).2,
      -(2*(-2*q)+10)*(J (Real.log r)).2-
      ((-2*q)*((-2*q)+10)-0)*(J (Real.log r)).1-
      1*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(J (Real.log r)).2+0) (Real.log r) := by
    apply (radialFreeSlowJet_hasDerivAt q (radialShootingM z) hq (Real.log r)).congr_deriv
    apply Prod.ext
    · simp [J,radialExteriorErrorMatrix]
    · simp only [Prod.snd_add,radialExteriorErrorMatrix,ContinuousLinearMap.prod_apply,
        neg_apply,add_apply,smul_apply,ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd',smul_eq_mul]
      dsimp only [J]
      ring
  apply (spectralPhysicalJet_hasDerivAt 1 (-2*q) 0 J r hr 0 hJ).congr_deriv
  apply Prod.ext
  · rfl
  · dsimp only [radialFreeCoefficient,radialShootingFreeJet,J,q,radialShootingQ]
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring

theorem radialShootingFreeExterior_hasDerivAt (z : ProfileMatchingBall) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (radialShootingFreeExterior z) (radialShootingFreeJet z r).2 r :=
  (radialShootingFreeJet_hasDerivAt z r hr).fst

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialFreePhysicalLog
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonvanishing and the exact logarithmic derivative of the physical free profile. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialShootingFreeSlowValue_ne_zero (z : ProfileMatchingBall) (r : ℝ)
    (hr : radialShootingR (profileMatchingParameter z) ≤ r) :
    (radialFreeSlowJet (radialShootingQ z) (radialShootingM z) (Real.log r)).1 ≠ 0 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by linarith [(radialShooting_geometry (profileMatchingParameter z)).2.1]) hr
  have he : Real.exp (2*Real.log r)=r^2 := by rw [two_mul,Real.exp_add,Real.exp_log hr0]; ring
  have harg : radialFreeSlowArgument (Real.log r)=freeRadialArgument r := by
    simp only [radialFreeSlowArgument,freeRadialArgument,he]
  have hx : freeRadialArgument r ≠ 0 := Complex.slitPlane_ne_zero (freeRadialArgument_mem_slit hr0)
  change radialShootingM z*(radialFreeSlowArgument (Real.log r)^radialShootingQ z*
    regularizedSlowSolution (radialShootingQ z) 6 (radialFreeSlowArgument (Real.log r))) ≠ 0
  rw [harg]
  exact mul_ne_zero (radialShootingM_ne_zero z)
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hx))
      (radialShootingRaw_ne_zero (profileMatchingParameter z) r hr))

theorem radialShootingFreeExterior_ne_zero (z : ProfileMatchingBall) (r : ℝ)
    (hr : radialShootingR (profileMatchingParameter z) ≤ r) :
    radialShootingFreeExterior z r ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (radialShootingFreeSlowValue_ne_zero z r hr)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralObservedComplexLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complex observation operators for the compact-pencil construction. -/

open Set Filter Topology InnerProductSpace
namespace DefocusingNLS

theorem spectralRieszObservation_tendsto {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : ℕ → StrongDual ℝ E →L[ℝ] Z) (T₀ : StrongDual ℝ E →L[ℝ] Z)
    (hT : Tendsto T atTop (𝓝 T₀)) :
    Tendsto (fun n => (T n).comp (spectralRealRiesz E))
      atTop (𝓝 (T₀.comp (spectralRealRiesz E))) := by
  exact ((ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) Z).continuous₂.continuousAt.tendsto).comp
    (hT.prodMk_nhds tendsto_const_nhds)

namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem observedComplexInverse_tendsto (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R) :
    Tendsto (s.observedComplexInverse ell (hl.trans hlR)) atTop
      (𝓝 (s.observedComplexLimit ell hl hlR)) := by
  have h := spectralRieszObservation_tendsto (E := SpectralHarmonicPair ell R)
    (Z := SpectralRadialObservationSpace R) _ _ (s.observedInverse_tendsto ell hl hlR)
  let A := ContinuousLinearMap.restrictScalarsIsometry ℂ
    (SpectralHarmonicPair ell R) (SpectralRadialObservationSpace R) ℝ ℝ
  apply A.isometry.tendsto_nhds_iff.mpr
  exact h

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactPencil
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The compact analytic pencil produced by the weighted pressure inverse. -/

open Filter Topology
namespace DefocusingNLS
theorem spectralComposition_tendsto {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : ℕ → F →L[ℂ] G) (T₀ : F →L[ℂ] G)
    (K : ℕ → E →L[ℂ] F) (K₀ : E →L[ℂ] F)
    (hT : Tendsto T atTop (𝓝 T₀)) (hK : Tendsto K atTop (𝓝 K₀)) :
    Tendsto (fun n => (T n).comp (K n)) atTop (𝓝 (T₀.comp K₀)) := by
  exact ((ContinuousLinearMap.compL ℂ E F G).continuous₂.continuousAt.tendsto).comp
    (hT.prodMk_nhds hK)

namespace SpectralPenaltyFamily
variable {R l : ℝ}

theorem compactPencil_compact (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hR : 0 < R) (n : ℕ)
    (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) :
    IsCompactOperator (s.compactPencil ell hR n K) := by
  exact (spectralHarmonicObservation_compact ell R hR).comp_clm
    ((spectralHarmonicPenaltyInverseComplex ell R (s.weight n) s.lower s.lower_pos
      (s.radial_lower n) (s.angular_lower n) (s.pressure n) (s.pressure_measurable n)
      (s.pressure_bound n) (s.pressure_nonneg n) (s.scale n) (s.scale_pos n)).comp K)

theorem compactPencil_tendsto (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (K : ℕ → SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (K₀ : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (hK : Tendsto K atTop (𝓝 K₀)) :
    Tendsto (fun n => s.compactPencil ell (hl.trans hlR) n (K n)) atTop
      (𝓝 (s.limitPencil ell hl hlR K₀)) := by
  let : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  let : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  change Tendsto (fun n => (s.observedComplexInverse ell (hl.trans hlR) n).comp (K n))
    atTop (𝓝 ((s.observedComplexLimit ell hl hlR).comp K₀))
  exact spectralComposition_tendsto (E := SpectralRadialObservationSpace R)
    (F := SpectralHarmonicPair ell R) (G := SpectralRadialObservationSpace R)
    _ _ K K₀ (s.observedComplexInverse_tendsto ell hl hlR) hK

attribute [local instance] OAI.DefocusingNLS.SpectralPenaltyFamily.spectralCoefficientSpaceNormed
attribute [local instance] OAI.DefocusingNLS.SpectralPenaltyFamily.spectralPencilSpaceNormed
theorem compactPencil_analyticAt (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hR : 0 < R) (n : ℕ)
    (K : ℂ → SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (z : ℂ) (hK : AnalyticAt ℂ K z) :
    AnalyticAt ℂ (fun w => s.compactPencil ell hR n (K w)) z := by
  let L := ContinuousLinearMap.compL ℂ (SpectralRadialObservationSpace R)
    (SpectralHarmonicPair ell R) (SpectralRadialObservationSpace R)
      (s.observedComplexInverse ell hR n)
  exact (L.analyticAt (K z)).comp hK

end SpectralPenaltyFamily
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFiniteUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Backward uniqueness on a finite radial annulus, used for regular spectral columns. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectral_zero_on_annulus (Z Z' : ℝ → E₄) (L R B : ℝ)
    (hZ : ContinuousOn Z (Icc L R))
    (hD : ∀ r ∈ Icc L R, HasDerivAt Z (Z' r) r)
    (hB : ∀ r ∈ Icc L R, ‖Z' r‖ ≤ B*‖Z r‖)
    (hz : Z R=0) (r : ℝ) (hr : r ∈ Icc L R) : Z r=0 := by
  let V : ℝ → E₄ := fun t => Z (R-t)
  let V' : ℝ → E₄ := fun t => -Z' (R-t)
  have hmem (t : ℝ) (ht : t ∈ Icc 0 (R-r)) : R-t ∈ Icc L R := by
    constructor <;> linarith [hr.1,ht.1,ht.2]
  have hc : ContinuousOn V (Icc 0 (R-r)) := hZ.comp
    (continuous_const.sub continuous_id).continuousOn hmem
  have hd : ∀ t ∈ Ico 0 (R-r), HasDerivWithinAt V (V' t) (Ici t) t := by
    intro t ht
    have hh := (hD (R-t) (hmem t ⟨ht.1,ht.2.le⟩)).scomp t ((hasDerivAt_id t).const_sub R)
    simpa only [V,V',Function.comp_def,neg_one_smul] using! hh.hasDerivWithinAt
  have hb : ∀ t ∈ Ico 0 (R-r), ‖V' t‖ ≤ B*‖V t‖+0 := by
    intro t ht
    simpa only [V,V',norm_neg,add_zero] using hB (R-t) (hmem t ⟨ht.1,ht.2.le⟩)
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hd
    (show ‖V 0‖ ≤ 0 by simp [V,hz]) hb (R-r) ⟨by linarith [hr.2],le_rfl⟩
  have he : gronwallBound 0 B 0 (R-r)=0 := by
    by_cases hB0 : B=0 <;> simp [gronwallBound,hB0]
  rw [sub_zero,he] at h
  apply norm_le_zero_iff.mp
  simpa only [V,sub_sub_cancel] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClosedStateExtension
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Endpoint extension and backward uniqueness for continuous four-component ODE states. -/

open Set MeasureTheory
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralClosedState_extension (a b : ℝ) (hab : a < b) (F G : ℝ → E₄)
    (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (G x) x) :
    ∃ U : ℝ → E₄, Continuous U ∧
      (∀ x ∈ Icc a b, HasDerivAt U (G x) x) ∧ EqOn U F (Icc a b) := by
  let m := (a+b)/2
  have hm : m ∈ Ioo a b := by dsimp only [m]; constructor <;> linarith
  let clamp := fun x : ℝ => max a (min b x)
  have hc (x : ℝ) : clamp x ∈ Icc a b :=
    ⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩
  have hfix (x : ℝ) (hx : x ∈ Icc a b) : clamp x=x := by
    dsimp only [clamp]
    rw [min_eq_right hx.2,max_eq_right hx.1]
  let G₀ := fun x => G (clamp x)
  have hG₀ : Continuous G₀ := hG.comp_continuous (by fun_prop) hc
  let U := fun x => F m+∫ t in m..x, G₀ t
  have hU (x : ℝ) : HasDerivAt U (G₀ x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hG₀.intervalIntegrable m x)
      hG₀.aestronglyMeasurable.stronglyMeasurableAtFilter hG₀.continuousAt).const_add _
  have hUc : Continuous U := continuous_iff_continuousAt.mpr (fun x => (hU x).continuousAt)
  have he : EqOn F U (Ioo a b) := by
    apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x _ => (hU x).differentiableAt.differentiableWithinAt) _ hm
    · simp only [U,intervalIntegral.integral_same,add_zero]
    · intro x hx
      rw [(hd x hx).deriv,(hU x).deriv]
      exact (congrArg G (hfix x ⟨hx.1.le,hx.2.le⟩)).symm
  refine ⟨U,hUc,fun x hx => ?_,?_⟩
  · simpa only [G₀,hfix x hx] using hU x
  · apply he.symm.of_subset_closure hUc.continuousOn hF Ioo_subset_Icc_self
    rw [closure_Ioo hab.ne]

theorem spectral_zero_on_open_annulus (Z G : ℝ → E₄) (L R B : ℝ) (hLR : L < R)
    (hZ : ContinuousOn Z (Icc L R)) (hG : ContinuousOn G (Icc L R))
    (hD : ∀ r ∈ Ioo L R, HasDerivAt Z (G r) r)
    (hB : ∀ r ∈ Icc L R, ‖G r‖ ≤ B*‖Z r‖)
    (hz : Z R=0) (r : ℝ) (hr : r ∈ Icc L R) : Z r=0 := by
  obtain ⟨U,hU,hd,he⟩ := spectralClosedState_extension L R hLR Z G hZ hG hD
  have huR : U R=0 := (he ⟨hLR.le,le_rfl⟩).trans hz
  have hu := spectral_zero_on_annulus U G L R B hU.continuousOn hd
    (fun t ht => by rw [he ht]; exact hB t ht) huR r hr
  exact (he hr).symm.trans hu

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRegularUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Uniqueness of the regular four-component equation on an annulus away from zero. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

private theorem fourTerm_bound (k A B c u v w : ℂ) (M : ℝ)
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (hw : ‖w‖ ≤ M) :
    ‖-k*u+A*v+B*w-c*v‖ ≤ (‖k‖+‖A‖+‖B‖+‖c‖)*M := by
  calc
    _ ≤ (‖-k*u‖+‖A*v‖+‖B*w‖)+‖c*v‖ :=
      (norm_sub_le _ _).trans (add_le_add norm_add₃_le le_rfl)
    _ = ‖k‖*‖u‖+‖A‖*‖v‖+‖B‖*‖w‖+‖c‖*‖v‖ := by simp only [norm_mul,norm_neg]
    _ ≤ ‖k‖*M+‖A‖*M+‖B‖*M+‖c‖*M := by gcongr
    _ = _ := by ring

theorem spectralRegularField_norm (d : ℕ) (A B cp cm : ℂ) (r : ℝ) (Z : E₄) :
    ‖spectralRegularField d A B cp cm r Z‖ ≤ spectralRegularFieldBound d A B cp cm r*‖Z‖ := by
  have hpv := (norm_fst_le Z.1).trans (norm_fst_le Z)
  have hpd := (norm_snd_le Z.1).trans (norm_fst_le Z)
  have hmv := (norm_fst_le Z.2).trans (norm_snd_le Z)
  have hmd := (norm_snd_le Z.2).trans (norm_snd_le Z)
  have hp := fourTerm_bound ((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2)
    A B cp Z.1.2 Z.1.1 Z.2.1 ‖Z‖ hpd hpv hmv
  have hm := fourTerm_bound ((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)
    (star A) (star B) cm Z.2.2 Z.2.1 Z.1.1 ‖Z‖ hmd hmv hpv
  simp only [norm_star] at hm
  have hb : 1 ≤ spectralRegularFieldBound d A B cp cm r := by
    unfold spectralRegularFieldBound
    linarith [norm_nonneg ((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2),
      norm_nonneg ((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2),
      norm_nonneg A,norm_nonneg B,norm_nonneg cp,norm_nonneg cm]
  apply max_le <;> apply max_le
  · exact hpd.trans (le_mul_of_one_le_left (norm_nonneg Z) hb)
  · exact hp.trans (by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg Z)
      unfold spectralRegularFieldBound
      linarith [norm_nonneg ((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2),norm_nonneg cm])
  · exact hmd.trans (le_mul_of_one_le_left (norm_nonneg Z) hb)
  · have he : -((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
        star B*Z.1.1+star A*Z.2.1-cm*Z.2.1=
      -((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
        star A*Z.2.1+star B*Z.1.1-cm*Z.2.1 := by ring
    change ‖-((d : ℂ)/(r : ℂ)-Complex.I*(r : ℂ)/2)*Z.2.2+
        star B*Z.1.1+star A*Z.2.1-cm*Z.2.1‖ ≤ _
    rw [he]
    exact hm.trans (by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg Z)
      unfold spectralRegularFieldBound
      linarith [norm_nonneg ((d : ℂ)/(r : ℂ)+Complex.I*(r : ℂ)/2),norm_nonneg cp])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeODEUniqueness
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Backward propagation of the free physical equation from its outer trace. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFreePhysicalPairField_eq (b ζ η : ℂ) (r : ℝ) (Z : E₄) :
    spectralFreePhysicalPairField b ζ η r Z=
      spectralRegularField 11 0 0 (b+Complex.I*ζ-η/(r : ℂ)^2)
        (b-Complex.I*ζ-η/(r : ℂ)^2) r Z := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralRegularField]
  ring

theorem spectralFreePhysicalPairField_sub (b ζ η : ℂ) (r : ℝ) (X Y : E₄) :
    spectralFreePhysicalPairField b ζ η r (X-Y)=
      spectralFreePhysicalPairField b ζ η r X-spectralFreePhysicalPairField b ζ η r Y := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralFreePhysicalPairField,spectralFreePhysicalField,Prod.fst_sub,Prod.snd_sub] <;> ring

theorem spectralFree_zero_on_annulus (b ζ η : ℂ) (Z : ℝ → E₄) (L R : ℝ)
    (hL : 0 < L) (hLR : L < R) (hZ : ContinuousOn Z (Icc L R))
    (hD : ∀ r ∈ Ioo L R, HasDerivAt Z (spectralFreePhysicalPairField b ζ η r (Z r)) r)
    (hz : Z R=0) (r : ℝ) (hr : r ∈ Icc L R) : Z r=0 := by
  have hn (t : ℝ) (ht : t ∈ Icc L R) : (t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hL.trans_le ht.1).ne'
  have ht : ContinuousOn (fun t : ℝ => (t : ℂ)) (Icc L R) := Complex.continuous_ofReal.continuousOn
  have hk : ContinuousOn (fun t : ℝ => 11/(t : ℂ)) (Icc L R) := continuousOn_const.div ht hn
  have hi : ContinuousOn (fun t : ℝ => Complex.I*(t : ℂ)/2) (Icc L R) := by fun_prop
  have he : ContinuousOn (fun t : ℝ => η/(t : ℂ)^2) (Icc L R) :=
    continuousOn_const.div (ht.pow 2) (fun t ht => pow_ne_zero 2 (hn t ht))
  have hp : ContinuousOn (fun t : ℝ => b+Complex.I*ζ-η/(t : ℂ)^2) (Icc L R) :=
    continuousOn_const.sub he
  have hm : ContinuousOn (fun t : ℝ => b-Complex.I*ζ-η/(t : ℂ)^2) (Icc L R) :=
    continuousOn_const.sub he
  have hG : ContinuousOn (fun t : ℝ => spectralFreePhysicalPairField b ζ η t (Z t)) (Icc L R) := by
    simpa only [spectralFreePhysicalPairField,spectralFreePhysicalField,one_mul,neg_mul,
      neg_neg,sub_eq_add_neg,neg_div,Pi.neg_apply,Pi.add_apply,Pi.mul_apply,Pi.sub_apply] using
      (hZ.fst.snd.prodMk (((hk.add hi).neg.mul hZ.fst.snd).sub (hp.mul hZ.fst.fst))).prodMk
        (hZ.snd.snd.prodMk (((hk.sub hi).neg.mul hZ.snd.snd).sub (hm.mul hZ.snd.fst)))
  have hB : ContinuousOn (fun t : ℝ => spectralRegularFieldBound 11 0 0
      (b+Complex.I*ζ-η/(t : ℂ)^2) (b-Complex.I*ζ-η/(t : ℂ)^2) t) (Icc L R) := by
    exact ((((((continuousOn_const.add (hk.add hi).norm).add (hk.sub hi).norm).add
      continuousOn_const).add continuousOn_const).add hp.norm).add hm.norm)
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc L R)).exists_bound_of_continuousOn hB
  apply spectral_zero_on_open_annulus Z _ L R C hLR hZ hG hD _ hz r hr
  intro t ht
  rw [spectralFreePhysicalPairField_eq]
  apply (spectralRegularField_norm 11 0 0 _ _ t (Z t)).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (le_abs_self _).trans ((by simpa only [Real.norm_eq_abs] using hC t ht))

theorem spectralFree_eq_on_annulus (b ζ η : ℂ) (X Y : ℝ → E₄) (L R : ℝ)
    (hL : 0 < L) (hLR : L < R) (hX : ContinuousOn X (Icc L R)) (hY : ContinuousOn Y (Icc L R))
    (hDX : ∀ r ∈ Ioo L R, HasDerivAt X (spectralFreePhysicalPairField b ζ η r (X r)) r)
    (hDY : ∀ r ∈ Ioo L R, HasDerivAt Y (spectralFreePhysicalPairField b ζ η r (Y r)) r)
    (hXY : X R=Y R) : EqOn X Y (Icc L R) := by
  intro r hr
  apply sub_eq_zero.mp
  exact spectralFree_zero_on_annulus b ζ η (fun t => X t-Y t) L R hL hLR
    (hX.sub hY) (fun t ht => by
      have hd : HasDerivAt (fun s => X s-Y s)
          (spectralFreePhysicalPairField b ζ η t (X t)-spectralFreePhysicalPairField b ζ η t (Y t)) t :=
        (hDX t ht).sub (hDY t ht)
      exact hd.congr_deriv (spectralFreePhysicalPairField_sub b ζ η t (X t) (Y t)).symm)
    (by simp only [hXY,sub_self]) r hr

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreePhysicalBasis
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The certified H columns solve exactly the physical free system. -/

namespace DefocusingNLS

theorem spectralFreeNegativePhysical_eq (ell : ℕ) (b : ℝ) (ζ : ℂ) (r : ℝ) :
    spectralFreeNegativePhysical ell b ζ r=
      (0,spectralPhysicalJet ((ell : ℂ)-2*spectralQ ell (-1) b ζ)
        (fun t => (spectralFreeSecondColumn ell (spectralQ ell (-1) b ζ) t).2) r) := by
  unfold spectralFreeNegativePhysical
  rw [← spectralPhysicalJet_star]
  congr 2
  simp

theorem spectralFreePositivePhysical_hasDerivAt (ell : ℕ) (b : ℝ) (ζ : ℂ)
    (hζ : -(1/32 : ℝ) ≤ ζ.re) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralFreePositivePhysical ell b ζ)
      (spectralFreePhysicalPairField b ζ ((ell : ℂ)*((ell : ℂ)+10)) r
        (spectralFreePositivePhysical ell b ζ r)) r := by
  have hq : -1 < (spectralQ ell 1 b ζ).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have he : -Complex.I*((ell : ℂ)-2*spectralQ ell 1 b ζ)/2=(b : ℂ)+Complex.I*ζ := by
    unfold spectralQ
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hd := (spectralFreeAngularPhysical_hasDerivAt ell (spectralQ ell 1 b ζ) hq r hr).prodMk
    (hasDerivAt_const r (0 : ℂ × ℂ))
  apply hd.congr_deriv
  apply Prod.ext <;> apply Prod.ext
  · rfl
  · simp only [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreePositivePhysical,
      one_mul,he]
    push_cast
    ring
  · simp [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreePositivePhysical]
  · simp [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreePositivePhysical]

theorem spectralFreeNegativePhysical_hasDerivAt (ell : ℕ) (b : ℝ) (ζ : ℂ)
    (hζ : -(1/32 : ℝ) ≤ ζ.re) (r : ℝ) (hr : 0 < r) :
    HasDerivAt (spectralFreeNegativePhysical ell b ζ)
      (spectralFreePhysicalPairField b ζ ((ell : ℂ)*((ell : ℂ)+10)) r
        (spectralFreeNegativePhysical ell b ζ r)) r := by
  have hq : -1 < (star (spectralQ ell (-1) b ζ)).re := by
    simp only [Complex.star_def,Complex.conj_re,spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have he : Complex.I*((ell : ℂ)-2*spectralQ ell (-1) b ζ)/2=(b : ℂ)-Complex.I*ζ := by
    unfold spectralQ
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hk : star (11/(r : ℂ)+Complex.I*(r : ℂ)/2)=11/(r : ℂ)-Complex.I*(r : ℂ)/2 := by
    simp [sub_eq_add_neg,neg_div]
  have hc : star (-Complex.I*((ell : ℂ)-2*star (spectralQ ell (-1) b ζ))/2-
      ((ell*(ell+10) : ℕ) : ℂ)/(r : ℂ)^2)=
      (b : ℂ)-Complex.I*ζ-(ell : ℂ)*((ell : ℂ)+10)/(r : ℂ)^2 := by
    calc
      _ = Complex.I*((ell : ℂ)-2*spectralQ ell (-1) b ζ)/2-
          ((ell*(ell+10) : ℕ) : ℂ)/(r : ℂ)^2 := by simp
      _ = _ := by rw [he]; push_cast <;> ring
  have hd := (hasDerivAt_const r (0 : ℂ × ℂ)).prodMk
    (spectralFreeAngularPhysical_hasDerivAt ell (star (spectralQ ell (-1) b ζ)) hq r hr).star
  apply hd.congr_deriv
  apply Prod.ext <;> apply Prod.ext
  · simp [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreeNegativePhysical]
  · simp [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreeNegativePhysical]
  · rfl
  · dsimp only [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreeNegativePhysical,
      Prod.star_def]
    rw [star_sub,star_mul,star_mul,star_neg,hk,hc]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreePhysicalCoordinates
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Identification of the zero-profile physical change of coordinates with
exactly the free H columns used by the matching determinant. -/

namespace DefocusingNLS

theorem spectralFreePositive_q (ell : ℕ) (b : ℝ) (z : ℂ) :
    ((ell : ℂ)-2*Complex.I*(b : ℂ))/2+z = spectralQ ell 1 b z := by
  unfold spectralQ
  push_cast
  ring

theorem spectralFreeNegative_q (ell : ℕ) (b : ℝ) (z : ℂ) :
    ((ell : ℂ)-(-2*Complex.I*(b : ℂ)))/2+z = spectralQ ell (-1) b z := by
  unfold spectralQ
  push_cast
  ring

theorem spectralPhysicalPair_free_positive (ell : ℕ) (b : ℝ) (z : ℂ) (r : ℝ) :
    spectralPhysicalPair (2*Complex.I*(b : ℂ)-2*z) (-2*Complex.I*(b : ℂ)-2*z)
      (spectralFreeFirstColumn ell (spectralQ ell 1 b z)) r =
      spectralFreePositivePhysical ell b z r := by
  have he : (ell : ℂ)-2*spectralQ ell 1 b z = 2*Complex.I*(b : ℂ)-2*z := by
    unfold spectralQ
    push_cast
    ring
  simp only [spectralPhysicalPair,spectralFreePositivePhysical,spectralFreeFirstColumn,he]
  apply Prod.ext
  · rfl
  · simp [spectralPhysicalJet]

theorem spectralPhysicalPair_free_negative (ell : ℕ) (b : ℝ) (z : ℂ) (r : ℝ) :
    spectralPhysicalPair (2*Complex.I*(b : ℂ)-2*z) (-2*Complex.I*(b : ℂ)-2*z)
      (spectralFreeSecondColumn ell (spectralQ ell (-1) b z)) r =
      spectralFreeNegativePhysical ell b z r := by
  have he : (ell : ℂ)-2*spectralQ ell (-1) b z = -2*Complex.I*(b : ℂ)-2*z := by
    unfold spectralQ
    push_cast
    ring
  rw [spectralFreeNegativePhysical_eq]
  simp only [spectralPhysicalPair,he]
  apply Prod.ext
  · simp [spectralFreeSecondColumn,spectralPhysicalJet]
  · rfl

theorem spectralPhysicalCircularField_free (b : ℝ) (z η : ℂ) (r : ℝ)
    (V : (ℂ × ℂ) × (ℂ × ℂ)) :
    spectralPhysicalCircularField (2*Complex.I*(b : ℂ)-2*z) (-2*Complex.I*(b : ℂ)-2*z) η 1 0 r V =
      spectralFreePhysicalPairField b z η r V := by
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [spectralPhysicalCircularField,spectralFreePhysicalPairField,spectralFreePhysicalField,
      spectralDiagonalCoefficient,spectralCrossCoefficient,star_zero,
      zero_pow (by omega : 1 ≠ 0),zero_pow (by omega : 2 ≠ 0),mul_zero,zero_mul,
      add_zero,one_mul,neg_mul]
  all_goals
    ring_nf
    simp only [Complex.I_sq]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoefficientContinuity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Local Lipschitz control of the actual odd-power coefficient pair. -/

open Set
open scoped ContDiff
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralCoefficient_lipschitz (m : ℕ) (M : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q p : ℂ, ‖q‖ ≤ M → ‖p‖ ≤ M →
      ‖(spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p,
        spectralCrossCoefficient m q-spectralCrossCoefficient m p)‖ ≤ K*‖q-p‖ := by
  let F := fun q : ℂ => (spectralDiagonalCoefficient m q,spectralCrossCoefficient m q)
  have hF : ContDiff ℝ 1 F := by
    have hi : ContDiff ℝ 1 (fun q : ℂ => q) := contDiff_id
    have hs : ContDiff ℝ 1 (fun q : ℂ => star q) := (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff
    exact ((contDiff_const.mul (hi.pow m)).mul (hs.pow m)).prodMk
      ((contDiff_const.mul (hi.pow (m+1))).mul (hs.pow (m-1)))
  obtain ⟨K,hK⟩ := hF.contDiffOn.exists_lipschitzOnWith (by norm_num : (1 : ℕ∞ω)≠0)
    (convex_closedBall (0 : ℂ) M) (isCompact_closedBall (0 : ℂ) M)
  refine ⟨K,K.coe_nonneg,?_⟩
  intro q p hq hp
  exact hK.norm_sub_le (by simpa only [Metric.mem_closedBall,dist_zero_right] using hq)
    (by simpa only [Metric.mem_closedBall,dist_zero_right] using hp)

theorem circularBoundedField_coefficient_difference (νp νm η : ℂ) (m : ℕ)
    (q p : ℂ) (z : E₄) :
    circularBoundedField νp νm η m q z-circularBoundedField νp νm η m p z=
      circularCoefficientAction
        (spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p)
        (spectralCrossCoefficient m q-spectralCrossCoefficient m p) z := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularBoundedField,circularCoefficientAction,Prod.fst_sub,Prod.snd_sub,star_sub]
  all_goals ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralTailLinear
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward circular integral is a bounded complex-linear operator. -/

open Set MeasureTheory
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularTailCLM_norm (κ : ℝ) (hκ : 0 < κ) :
    ‖circularTailCLM κ hκ‖ ≤ 1/κ := by
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFieldOperator
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Complex-linear coefficient operators and their polynomial dependence on the spectral parameter. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularFieldOperator_evaluation (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) (v : CircularTailSpace) (t : ℝ) :
    circularTailEvaluation (circularFieldOperator νp νm η m hm q v) t=
      circularBoundedField νp νm η m (q t) (circularTailEvaluation v t) := rfl

theorem circularFieldOperator_norm (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) :
    ‖circularFieldOperator νp νm η m hm q‖ ≤ circularFieldBound νp νm η m ‖q‖ := by
  exact LinearMap.mkContinuous_norm_le _ (circularFieldBound_nonneg νp νm η m ‖q‖) _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFieldAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic dependence of the actual coupled coefficient operator on the spectral parameter. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

local instance instIsBoundedSMulComplexContinuousLinearMapIdCircularTailSpace : IsBoundedSMul ℂ (CircularTailSpace →L[ℂ] CircularTailSpace) := by
  convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℂ)
    (E := CircularTailSpace →L[ℂ] CircularTailSpace))

theorem circularBoundedField_shift_eq (νp νm η lam : ℂ) (m : ℕ) (q : ℂ) (z : E₄) :
    circularBoundedField (νp-2*lam) (νm-2*lam) η m q z=
      circularBoundedField νp νm η m q z+
      (lam/2) • (circularBoundedField (νp-2) (νm-2) η m q z-
        circularBoundedField (νp+2) (νm+2) η m q z)+
      (lam^2/2) • (circularBoundedField (νp-2) (νm-2) η m q z+
        circularBoundedField (νp+2) (νm+2) η m q z-
        (2 : ℂ) • circularBoundedField νp νm η m q z) := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularBoundedField,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  all_goals ring

theorem circularFieldOperator_shift_eq (νp νm η lam : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) :
    circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q=
      circularFieldOperator νp νm η m hm q+
      (lam/2) • (circularFieldOperator (νp-2) (νm-2) η m hm q-
        circularFieldOperator (νp+2) (νm+2) η m hm q)+
      (lam^2/2) • (circularFieldOperator (νp-2) (νm-2) η m hm q+
        circularFieldOperator (νp+2) (νm+2) η m hm q-
        (2 : ℂ) • circularFieldOperator νp νm η m hm q) := by
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · apply BoundedContinuousFunction.ext
    intro t
    exact congrArg Prod.fst (circularBoundedField_shift_eq νp νm η lam m (q t)
      (circularTailEvaluation v t))
  · apply BoundedContinuousFunction.ext
    intro t
    exact congrArg Prod.snd (circularBoundedField_shift_eq νp νm η lam m (q t)
      (circularTailEvaluation v t))

theorem circularFieldOperator_analyticAt (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun lam => circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q) z := by
  simp_rw [circularFieldOperator_shift_eq]
  have hi : AnalyticAt ℂ (fun lam : ℂ => lam) z := analyticAt_id
  exact (analyticAt_const.add (hi.div_const.smul analyticAt_const)).add
    ((hi.pow 2).div_const.smul analyticAt_const)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralResolventAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The weighted spectral correction resolvent is holomorphic wherever the tail contracts. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularCorrection_isUnit (κ : ℝ) (hκ : 0 < κ) (νp νm η : ℂ)
    (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (hgap : circularFieldBound νp νm η m ‖q‖ < κ) :
    IsUnit (1-circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q) := by
  have hn : ‖circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q‖ < 1 := by
    calc
      _ ≤ ‖circularTailCLM κ hκ‖*‖circularFieldOperator νp νm η m hm q‖ :=
        (circularTailCLM κ hκ).opNorm_comp_le (circularFieldOperator νp νm η m hm q)
      _ ≤ (1/κ)*circularFieldBound νp νm η m ‖q‖ :=
        mul_le_mul (circularTailCLM_norm κ hκ) (circularFieldOperator_norm νp νm η m hm q)
          (ContinuousLinearMap.opNorm_nonneg _) (by positivity)
      _ < 1 := by rw [one_div_mul_eq_div]; exact (div_lt_one hκ).mpr hgap
  convert! (isUnit_one_sub_of_norm_lt_one
    (R := CircularTailSpace →L[ℂ] CircularTailSpace)
    (x := circularTailCLM κ hκ*circularFieldOperator νp νm η m hm q) (by convert! hn))

theorem circularCorrectionResolvent_analyticAt (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (z : ℂ)
    (hgap : circularFieldBound (νp-2*z) (νm-2*z) η m ‖q‖ < κ) :
    AnalyticAt ℂ (circularCorrectionResolvent κ hκ νp νm η m hm q) z := by
  let D := fun lam => 1-circularTailCLM κ hκ*
    circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q
  have hp : AnalyticAt ℂ (fun lam => circularTailCLM κ hκ*
      circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q) z := by
    convert! (AnalyticAt.mul (𝕜 := ℂ) (A := CircularTailSpace →L[ℂ] CircularTailSpace) (z := z)
      (f := fun _ : ℂ => circularTailCLM κ hκ)
      (g := fun lam => circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q)
      (by exact analyticAt_const)
      (by convert! circularFieldOperator_analyticAt νp νm η m hm q z))
  have hD : AnalyticAt ℂ D z := by
    convert! (analyticAt_const (v := (1 : CircularTailSpace →L[ℂ] CircularTailSpace))).sub
      hp
  have hu : IsUnit (D z) := circularCorrection_isUnit κ hκ _ _ η m hm q hgap
  have hi : AnalyticAt ℂ Ring.inverse (D z) := by
    have hi := analyticAt_inverse (𝕜 := ℂ)
      (A := CircularTailSpace →L[ℂ] CircularTailSpace)
      (by convert! hu.unit)
    convert! hi using 1
    all_goals try with_reducible_and_instances rfl
  exact hi.comp hD

theorem circularCorrectionResolvent_solve (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (lam : ℂ)
    (hgap : circularFieldBound (νp-2*lam) (νm-2*lam) η m ‖q‖ < κ)
    (r : CircularTailSpace) :
    let v := circularCorrectionResolvent κ hκ νp νm η m hm q lam (circularTailCLM κ hκ r)
    v=circularTailCLM κ hκ (circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q v+r) := by
  intro v
  have hu := circularCorrection_isUnit κ hκ (νp-2*lam) (νm-2*lam) η m hm q hgap
  have he := congrArg (fun A : CircularTailSpace →L[ℂ] CircularTailSpace =>
    A (circularTailCLM κ hκ r)) (Ring.mul_inverse_cancel _ hu)
  change v-circularTailCLM κ hκ
    (circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q v)=circularTailCLM κ hκ r at he
  rw [map_add]
  simpa only [add_comm] using sub_eq_iff_eq_add.mp he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAnalyticCorrection
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic forcing gives the actual bounded spectral correction, with its equation and estimate. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "End₄" => CircularTailSpace →L[ℂ] CircularTailSpace

theorem circularResolvedCorrection_analyticAt (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (z : ℂ) (hr : AnalyticAt ℂ r z)
    (hgap : circularFieldBound (νp-2*z) (νm-2*z) η m ‖q‖ < κ) :
    AnalyticAt ℂ (circularResolvedCorrection κ hκ νp νm η m hm q r) z := by
  have hi := circularCorrectionResolvent_analyticAt κ hκ νp νm η m hm q z hgap
  have ht : AnalyticAt ℂ (fun lam => circularTailCLM κ hκ (r lam)) z := by
    convert! ((circularTailCLM κ hκ).analyticAt (r z)).comp hr
  have ha : AnalyticAt ℂ (fun p : End₄ × CircularTailSpace => p.1 p.2)
      (circularCorrectionResolvent κ hκ νp νm η m hm q z,circularTailCLM κ hκ (r z)) := by
    convert! ((ContinuousLinearMap.apply ℂ CircularTailSpace).flip).analyticAt_bilinear
      (circularCorrectionResolvent κ hκ νp νm η m hm q z,circularTailCLM κ hκ (r z))
  exact ha.comp₂ hi ht

theorem circularResolvedCorrection_hasDerivAt (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (lam : ℂ)
    (hgap : circularFieldBound (νp-2*lam) (νm-2*lam) η m ‖q‖ < κ) (t : ℝ) :
    let v := circularResolvedCorrection κ hκ νp νm η m hm q r lam
    HasDerivAt (circularTailEvaluation v)
      (κ • circularTailEvaluation v t+circularLeadingField t (circularTailEvaluation v t)+
        circularBoundedField (νp-2*lam) (νm-2*lam) η m (q t) (circularTailEvaluation v t)+
        circularTailEvaluation (r lam) t) t := by
  intro v
  let B := circularFieldOperator (νp-2*lam) (νm-2*lam) η m hm q
  have hv : circularTail κ hκ (B v+r lam)=v :=
    (circularCorrectionResolvent_solve κ hκ νp νm η m hm q lam hgap (r lam)).symm
  have hd := circularTail_hasDerivAt κ hκ (B v+r lam) t
  dsimp only at hd
  rw [hv] at hd
  apply hd.congr_deriv
  have he := circularFieldOperator_evaluation (νp-2*lam) (νm-2*lam) η m hm q v t
  change circularTailEvaluation (B v) t=_ at he
  rw [← he]
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [circularTailEvaluation,circularLeadingField,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,BoundedContinuousFunction.add_apply]
    abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic coefficients of the finite slow-column expansions. -/

open Polynomial
namespace DefocusingNLS

theorem polynomial_mul_coeff_analytic (A : ℂ[X]) (U : ℂ → ℂ[X]) (z : ℂ)
    (hU : ∀ k, AnalyticAt ℂ (fun lam => (U lam).coeff k) z) (k : ℕ) :
    AnalyticAt ℂ (fun lam => (A*U lam).coeff k) z := by
  simp_rw [Polynomial.coeff_mul]
  exact (Finset.HasAntidiagonal.antidiagonal k).analyticAt_fun_sum (fun i _ => analyticAt_const.mul (hU i.2))

theorem spectralPolynomialResidual_coeff_analytic (h η : ℂ) (ν : ℂ → ℂ)
    (A B : ℂ[X]) (U V : ℂ → ℂ[X]) (z : ℂ) (hν : AnalyticAt ℂ ν z)
    (hU : ∀ k, AnalyticAt ℂ (fun lam => (U lam).coeff k) z)
    (hV : ∀ k, AnalyticAt ℂ (fun lam => (V lam).coeff k) z) (k : ℕ) :
    AnalyticAt ℂ (fun lam => (spectralPolynomialResidual h (ν lam) η A B (U lam) (V lam)).coeff k) z := by
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative]
  exact (((((analyticAt_const.mul (analyticAt_const.mul (hU k))).add
    (((analyticAt_const.mul hν).add analyticAt_const).mul (analyticAt_const.mul (hU k)))).add
    ((hν.mul (hν.add analyticAt_const) |>.sub analyticAt_const).mul (hU k))).sub
    (analyticAt_const.mul ((hU (k+1)).mul analyticAt_const))).sub
    (polynomial_mul_coeff_analytic A U z hU k)).sub
    (polynomial_mul_coeff_analytic B V z hV k)

theorem spectralOutgoingPolynomial_coeff_analytic (νp νm : ℂ → ℂ) (η : ℂ)
    (m : ℕ) (P : ℂ[X]) (c : ℂ × ℂ) (z : ℂ)
    (hp : AnalyticAt ℂ νp z) (hm : AnalyticAt ℂ νm z) (j k : ℕ) :
    AnalyticAt ℂ (fun lam => (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j).1.coeff k) z ∧
    AnalyticAt ℂ (fun lam => (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j).2.coeff k) z := by
  induction j generalizing k with
  | zero => exact ⟨analyticAt_const,analyticAt_const⟩
  | succ j ih =>
    let Up := fun lam => (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j).1
    let Um := fun lam => (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j).2
    have hRp := spectralPolynomialResidual_coeff_analytic 1 η νp
      (spectralDiagonalPolynomial m P) (spectralCrossPolynomial m P) Up Um z hp
      (fun k => (ih k).1) (fun k => (ih k).2) j
    have hRm := spectralPolynomialResidual_coeff_analytic (-1) η νm
      (Polynomial.mapRingHom (starRingEnd ℂ) (spectralDiagonalPolynomial m P))
      (Polynomial.mapRingHom (starRingEnd ℂ) (spectralCrossPolynomial m P)) Um Up z hm
      (fun k => (ih k).2) (fun k => (ih k).1) j
    constructor
    · change AnalyticAt ℂ (fun lam => (Up lam).coeff k+
        (monomial (j+1) ((spectralPolynomialResidualPair (νp lam) (νm lam) η m P
          (Up lam,Um lam)).1.coeff j/(Complex.I*(j+1 : ℕ)))).coeff k) z
      simp only [coeff_monomial]
      by_cases he : j+1=k
      · simp only [he,ite_true, if_true]
        exact (ih k).1.add hRp.div_const
      · simp only [he,ite_false, if_false,add_zero]
        exact (ih k).1
    · change AnalyticAt ℂ (fun lam => (Um lam).coeff k+
        (monomial (j+1) ((spectralPolynomialResidualPair (νp lam) (νm lam) η m P
          (Up lam,Um lam)).2.coeff j/(-Complex.I*(j+1 : ℕ)))).coeff k) z
      simp only [coeff_monomial]
      by_cases he : j+1=k
      · simp only [he,ite_true, if_true]
        exact (ih k).2.add hRm.div_const
      · simp only [he,ite_false, if_false,add_zero]
        exact (ih k).2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralBoundedPolynomialAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Finite holomorphic coefficient families define holomorphic bounded exterior data. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem boundedRadialPolynomial_finite (P : ℂ[X]) (d : ℕ) (hd : P.natDegree ≤ d) :
    boundedRadialPolynomial P=
      ∑ k ∈ Finset.range (d+1), P.coeff k • boundedRadialPolynomial (X^k) := by
  apply BoundedContinuousFunction.ext
  intro t
  change P.eval (radialExteriorClampedVariable t : ℂ)=
    (BoundedContinuousFunction.evalCLM ℂ t)
      (∑ k ∈ Finset.range (d+1), P.coeff k • boundedRadialPolynomial (X^k))
  simp only [map_sum,map_smul,BoundedContinuousFunction.evalCLM_apply,
    boundedRadialPolynomial_apply,smul_eq_mul,eval_pow,eval_X]
  exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd) _

theorem boundedRadialPolynomial_analyticAt (P : ℂ → ℂ[X]) (d : ℕ) (z : ℂ)
    (hd : ∀ lam, (P lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    AnalyticAt ℂ (fun lam => boundedRadialPolynomial (P lam)) z := by
  have he : (fun lam => boundedRadialPolynomial (P lam))=
      fun lam => ∑ k ∈ Finset.range (d+1), (P lam).coeff k • boundedRadialPolynomial (X^k) := by
    funext lam
    exact boundedRadialPolynomial_finite (P lam) d (hd lam)
  rw [he]
  exact (Finset.range (d+1)).analyticAt_fun_sum (fun k _ => (hP k).smul analyticAt_const)

theorem polynomial_eval_analyticAt (P : ℂ → ℂ[X]) (d : ℕ) (z x : ℂ)
    (hd : ∀ lam, (P lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    AnalyticAt ℂ (fun lam => (P lam).eval x) z := by
  have he : (fun lam => (P lam).eval x)=
      fun lam => ∑ k ∈ Finset.range (d+1), (P lam).coeff k*x^k := by
    funext lam
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hd lam)) x
  rw [he]
  exact (Finset.range (d+1)).analyticAt_fun_sum (fun k _ => (hP k).mul analyticAt_const)

theorem spectralPolynomialJet_analyticAt (νp νm : ℂ → ℂ) (η : ℂ)
    (m : ℕ) (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (z : ℂ) (t : ℝ)
    (hp : AnalyticAt ℂ νp z) (hm : AnalyticAt ℂ νm z) :
    AnalyticAt ℂ (fun lam => circularPolynomialJet
      (spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j) t) z := by
  let U := fun lam => spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j
  have hd (lam : ℂ) := spectralOutgoingPolynomial_degree (νp lam) (νm lam) η m P c j
  have hc (k : ℕ) := spectralOutgoingPolynomial_coeff_analytic νp νm η m P c z hp hm j k
  have hEuler (Q : ℂ[X]) (hQ : Q.natDegree ≤ j) : (radialPolynomialEuler Q).natDegree ≤ j := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [radialPolynomialEuler_coeff,coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hk),mul_zero]
  have h1 := polynomial_eval_analyticAt (fun lam => (U lam).1) j z
    (Real.exp (-2*t) : ℂ) (fun lam => (hd lam).1) (fun k => (hc k).1)
  have h2 := polynomial_eval_analyticAt (fun lam => (U lam).2) j z
    (Real.exp (-2*t) : ℂ) (fun lam => (hd lam).2) (fun k => (hc k).2)
  have h1' := polynomial_eval_analyticAt (fun lam => radialPolynomialEuler (U lam).1) j z
    (Real.exp (-2*t) : ℂ) (fun lam => hEuler _ (hd lam).1) (fun k => by
      simp only [radialPolynomialEuler_coeff]
      exact analyticAt_const.mul (hc k).1)
  have h2' := polynomial_eval_analyticAt (fun lam => radialPolynomialEuler (U lam).2) j z
    (Real.exp (-2*t) : ℂ) (fun lam => hEuler _ (hd lam).2) (fun k => by
      simp only [radialPolynomialEuler_coeff]
      exact analyticAt_const.mul (hc k).2)
  exact (h1.prod h1').prod (h2.prod h2')

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCoefficientForcing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded coefficient functions for the normalized actual-profile error. -/

open Set
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem exists_bounded_normalized_coefficients (m : ℕ) (κ : ℝ)
    (q p e : ℝ →ᵇ ℂ)
    (hqe : ∀ t, 0 ≤ t → q t-p t=(Real.exp (-κ*t) : ℂ)*e t) :
    ∃ A B : ℝ →ᵇ ℂ, ∀ t, 0 ≤ t →
      A t=(Real.exp (κ*t) : ℂ)*(spectralDiagonalCoefficient m (q t)-
        spectralDiagonalCoefficient m (p t)) ∧
      B t=(Real.exp (κ*t) : ℂ)*(spectralCrossCoefficient m (q t)-
        spectralCrossCoefficient m (p t)) := by
  let M := max ‖q‖ ‖p‖
  obtain ⟨K,hK,hLip⟩ := spectralCoefficient_lipschitz m M
  let F : ℝ → ℂ × ℂ := fun t => Real.exp (κ*max t 0) •
    (spectralDiagonalCoefficient m (q (max t 0))-spectralDiagonalCoefficient m (p (max t 0)),
     spectralCrossCoefficient m (q (max t 0))-spectralCrossCoefficient m (p (max t 0)))
  have hF : Continuous F := by
    dsimp [F,spectralDiagonalCoefficient,spectralCrossCoefficient]
    fun_prop
  have hbound (t : ℝ) : ‖F t‖ ≤ K*‖e‖ := by
    let s := max t 0
    have hs : 0 ≤ s := le_max_right t 0
    have he : Real.exp (κ*s)*Real.exp (-κ*s)=1 := by
      rw [← Real.exp_add]
      simp
    have hdiff : ‖q s-p s‖ ≤ Real.exp (-κ*s)*‖e‖ := by
      rw [hqe s hs,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (e.norm_coe_le_norm s) (Real.exp_nonneg _)
    change ‖Real.exp (κ*s) • (_ : ℂ × ℂ)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (κ*s)*(K*‖q s-p s‖) :=
        mul_le_mul_of_nonneg_left (hLip (q s) (p s)
          ((q.norm_coe_le_norm s).trans (le_max_left _ _))
          ((p.norm_coe_le_norm s).trans (le_max_right _ _))) (Real.exp_nonneg _)
      _ ≤ Real.exp (κ*s)*(K*(Real.exp (-κ*s)*‖e‖)) := by gcongr
      _ = K*‖e‖ := by
        calc
          _ = (Real.exp (κ*s)*Real.exp (-κ*s))*(K*‖e‖) := by ring
          _ = _ := by rw [he,one_mul]
  let G : ℝ →ᵇ ℂ × ℂ := BoundedContinuousFunction.ofNormedAddCommGroup F hF (K*‖e‖) hbound
  refine ⟨(ContinuousLinearMap.fst ℂ ℂ ℂ).compLeftContinuousBounded ℝ G,
    (ContinuousLinearMap.snd ℂ ℂ ℂ).compLeftContinuousBounded ℝ G,?_⟩
  intro t ht
  change (F t).1=_ ∧ (F t).2=_
  simp [F,max_eq_left ht,Complex.real_smul]

theorem circularCoefficientForcing_analyticAt (A B : ℝ →ᵇ ℂ)
    (f g : ℂ → ℝ →ᵇ ℂ) (z : ℂ) (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun lam => circularCoefficientForcing A B (f lam) (g lam)) z := by
  have hp : AnalyticAt ℂ (fun lam => A*f lam+B*g lam) z :=
    (analyticAt_const.mul hf).add (analyticAt_const.mul hg)
  have hm : AnalyticAt ℂ (fun lam => star A*g lam+star B*f lam) z :=
    (analyticAt_const.mul hg).add (analyticAt_const.mul hf)
  exact (((boundedZeroFirst).analyticAt _).comp hp).prod
    (((boundedZeroFirst).analyticAt _).comp hm)

theorem circularCoefficientForcing_evaluation (A B f g : ℝ →ᵇ ℂ) (t : ℝ) :
    circularTailEvaluation (circularCoefficientForcing A B f g) t=
      circularCoefficientAction (A t) (B t) ((f t,0),(g t,0)) := rfl

theorem circularCoefficientForcing_normalized (A B f g : ℝ →ᵇ ℂ)
    (νp νm η : ℂ) (m : ℕ) (κ t : ℝ) (q p : ℂ)
    (Z : (ℂ × ℂ) × (ℂ × ℂ)) (hf : f t=Z.1.1) (hg : g t=Z.2.1)
    (hA : A t=(Real.exp (κ*t) : ℂ)*
      (spectralDiagonalCoefficient m q-spectralDiagonalCoefficient m p))
    (hB : B t=(Real.exp (κ*t) : ℂ)*
      (spectralCrossCoefficient m q-spectralCrossCoefficient m p)) :
    circularTailEvaluation (circularCoefficientForcing A B f g) t=
      Real.exp (κ*t) • (circularBoundedField νp νm η m q Z-
        circularBoundedField νp νm η m p Z) := by
  rw [circularCoefficientForcing_evaluation,circularBoundedField_coefficient_difference,hA,hB,hf,hg]
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [circularCoefficientAction,Prod.smul_mk,Complex.real_smul,star_mul,
      Complex.star_def,Complex.conj_ofReal]
  all_goals ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNormalizedResidual
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A canonical, holomorphic choice of the normalized finite spectral residual. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem spectralDropPolynomial_coeff (P : ℂ[X]) (j k : ℕ) :
    (spectralDropPolynomial P j).coeff k=P.coeff (k+j) := by
  induction j generalizing k with
  | zero => rfl
  | succ j ih =>
    rw [spectralDropPolynomial,Function.iterate_succ_apply',coeff_divX]
    change (spectralDropPolynomial P j).coeff (k+1)=_
    rw [ih]
    congr 1
    omega

theorem spectralDropPolynomial_factor (P : ℂ[X]) (j : ℕ) (hj : X^j ∣ P) :
    X^j*spectralDropPolynomial P j=P := by
  obtain ⟨Q,hQ⟩ := hj
  have hdrop : spectralDropPolynomial P j=Q := by
    ext k
    rw [spectralDropPolynomial_coeff,hQ,coeff_X_pow_mul]
  rw [hdrop]
  exact hQ.symm

theorem spectralDropPolynomial_degree (P : ℂ[X]) (j : ℕ) :
    (spectralDropPolynomial P j).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [spectralDropPolynomial_coeff]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem spectralPolynomialResidual_degree (h ν η : ℂ) (A B U V : ℂ[X])
    (j : ℕ) (hU : U.natDegree ≤ j) (hV : V.natDegree ≤ j) :
    (spectralPolynomialResidual h ν η A B U V).natDegree ≤ j+A.natDegree+B.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  have hu : U.coeff k=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hu' : U.coeff (k+1)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have ha : (A*U).coeff k=0 := coeff_eq_zero_of_natDegree_lt
    (natDegree_mul_le.trans_lt (by omega))
  have hb : (B*V).coeff k=0 := coeff_eq_zero_of_natDegree_lt
    (natDegree_mul_le.trans_lt (by omega))
  simp only [spectralPolynomialResidual,coeff_sub,coeff_add,coeff_C_mul,
    radialPolynomialEuler_coeff,coeff_derivative,hu,hu',ha,hb,mul_zero,zero_mul,
    add_zero,sub_zero]

theorem boundedRadialResidual_finite (P : ℂ[X]) (d : ℕ) (hd : P.natDegree ≤ d) :
    boundedRadialResidual P=
      ∑ k ∈ Finset.range (d+1), P.coeff k • boundedRadialResidual (X^k) := by
  apply BoundedContinuousFunction.ext
  intro t
  change (0,-P.eval (radialExteriorClampedVariable t : ℂ))=
    (BoundedContinuousFunction.evalCLM ℂ t)
      (∑ k ∈ Finset.range (d+1), P.coeff k • boundedRadialResidual (X^k))
  rw [map_sum]
  simp only [map_smul,BoundedContinuousFunction.evalCLM_apply,boundedRadialResidual_apply,
    boundedRadialPolynomial_apply,eval_pow,eval_X,Prod.smul_mk,
    smul_eq_mul,mul_neg]
  apply Prod.ext
  · rw [Prod.fst_sum]
    simp
  · simp only [Prod.snd_sum,Finset.sum_neg_distrib]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]

theorem boundedRadialResidual_analyticAt (P : ℂ → ℂ[X]) (d : ℕ) (z : ℂ)
    (hd : ∀ lam, (P lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    AnalyticAt ℂ (fun lam => boundedRadialResidual (P lam)) z := by
  have he : (fun lam => boundedRadialResidual (P lam))=
      fun lam => ∑ k ∈ Finset.range (d+1), (P lam).coeff k • boundedRadialResidual (X^k) := by
    funext lam
    exact boundedRadialResidual_finite (P lam) d (hd lam)
  rw [he]
  exact (Finset.range (d+1)).analyticAt_fun_sum (fun k _ => (hP k).smul analyticAt_const)

theorem spectralNormalizedResidual_eq (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(2*(j : ℝ))*t) •
        circularTailEvaluation (spectralNormalizedResidual νp νm η m P c j) t=
      -circularPolynomialResidualJet νp νm η m P
        (spectralOutgoingPolynomial νp νm η m P c j) t := by
  let R := spectralPolynomialResidualPair νp νm η m P
    (spectralOutgoingPolynomial νp νm η m P c j)
  have hd := spectralOutgoingPolynomial_residual νp νm η m P c j
  have hp := spectralDropPolynomial_factor R.1 j hd.1
  have hm := spectralDropPolynomial_factor R.2 j hd.2
  have he : (Real.exp (-(2*(j : ℝ))*t) : ℂ)=
      (Real.exp (-2*t) : ℂ)^j := by
    rw [← Complex.ofReal_pow,← Real.exp_nat_mul]
    congr 2
    ring
  have hfactor (Q : ℂ[X]) (hQ : X^j*spectralDropPolynomial Q j=Q) :
      radialExteriorPolynomialFunction Q t=
        (Real.exp (-(2*(j : ℝ))*t) : ℂ)*
          radialExteriorPolynomialFunction (spectralDropPolynomial Q j) t := by
    conv_lhs => rw [← hQ]
    simp only [radialExteriorPolynomialFunction,eval_mul,eval_pow,eval_X,he]
  have hp' := hfactor R.1 hp
  have hm' := hfactor R.2 hm
  change Real.exp (-(2*(j : ℝ))*t) •
    ((0,-boundedRadialPolynomial (spectralDropPolynomial R.1 j) t),
     (0,-boundedRadialPolynomial (spectralDropPolynomial R.2 j) t))=
    -((0,radialExteriorPolynomialFunction R.1 t),(0,radialExteriorPolynomialFunction R.2 t))
  simp only [boundedRadialPolynomial_nonneg _ t ht,Prod.smul_mk,Prod.neg_mk,
    smul_zero,neg_zero,Complex.real_smul,mul_neg,hp',hm']

theorem spectralNormalizedResidual_analyticAt (νp νm : ℂ → ℂ) (η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (z : ℂ)
    (hp : AnalyticAt ℂ νp z) (hm : AnalyticAt ℂ νm z) :
    AnalyticAt ℂ (fun lam => spectralNormalizedResidual (νp lam) (νm lam) η m P c j) z := by
  let U := fun lam => spectralOutgoingPolynomial (νp lam) (νm lam) η m P c j
  let A := spectralDiagonalPolynomial m P
  let B := spectralCrossPolynomial m P
  let A' := Polynomial.mapRingHom (starRingEnd ℂ) A
  let B' := Polynomial.mapRingHom (starRingEnd ℂ) B
  have hU (k : ℕ) := spectralOutgoingPolynomial_coeff_analytic νp νm η m P c z hp hm j k
  have hUd (lam : ℂ) := spectralOutgoingPolynomial_degree (νp lam) (νm lam) η m P c j
  have hplus : AnalyticAt ℂ (fun lam => boundedRadialResidual
      (spectralDropPolynomial (spectralPolynomialResidual 1 (νp lam) η A B
        (U lam).1 (U lam).2) j)) z := by
    apply boundedRadialResidual_analyticAt _ (j+A.natDegree+B.natDegree) z
    · intro lam
      exact (spectralDropPolynomial_degree _ j).trans
        (spectralPolynomialResidual_degree _ _ _ _ _ _ _ j (hUd lam).1 (hUd lam).2)
    · intro k
      simp only [spectralDropPolynomial_coeff]
      exact spectralPolynomialResidual_coeff_analytic 1 η νp A B
        (fun lam => (U lam).1) (fun lam => (U lam).2) z hp
        (fun k => (hU k).1) (fun k => (hU k).2) (k+j)
  have hminus : AnalyticAt ℂ (fun lam => boundedRadialResidual
      (spectralDropPolynomial (spectralPolynomialResidual (-1) (νm lam) η A' B'
        (U lam).2 (U lam).1) j)) z := by
    apply boundedRadialResidual_analyticAt _ (j+A'.natDegree+B'.natDegree) z
    · intro lam
      exact (spectralDropPolynomial_degree _ j).trans
        (spectralPolynomialResidual_degree _ _ _ _ _ _ _ j (hUd lam).2 (hUd lam).1)
    · intro k
      simp only [spectralDropPolynomial_coeff]
      exact spectralPolynomialResidual_coeff_analytic (-1) η νm A' B'
        (fun lam => (U lam).2) (fun lam => (U lam).1) z hm
        (fun k => (hU k).2) (fun k => (hU k).1) (k+j)
  exact hplus.prod hminus

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralAnalyticTailData
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The entire bounded forcing family for the actual-profile slow-column construction. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem spectralAnalyticTailData_analyticAt (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (A B : ℝ →ᵇ ℂ) (z : ℂ) :
    AnalyticAt ℂ (spectralAnalyticTailData νp νm η m P c j A B) z := by
  have hp : AnalyticAt ℂ (fun lam : ℂ => νp-2*lam) z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hm : AnalyticAt ℂ (fun lam : ℂ => νm-2*lam) z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hc (k : ℕ) := spectralOutgoingPolynomial_coeff_analytic
    (fun lam => νp-2*lam) (fun lam => νm-2*lam) η m P c z hp hm j k
  have hd (lam : ℂ) := spectralOutgoingPolynomial_degree (νp-2*lam) (νm-2*lam) η m P c j
  exact (circularCoefficientForcing_analyticAt A B _ _ z
    (boundedRadialPolynomial_analyticAt _ j z (fun lam => (hd lam).1) (fun k => (hc k).1))
    (boundedRadialPolynomial_analyticAt _ j z (fun lam => (hd lam).2) (fun k => (hc k).2))).add
      (spectralNormalizedResidual_analyticAt _ _ η m P c j z hp hm)

theorem spectralAnalyticTailData_normalized (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (A B q : ℝ →ᵇ ℂ)
    (hAB : ∀ t, 0 ≤ t →
      A t=(Real.exp ((2*(j : ℝ))*t) : ℂ)*(spectralDiagonalCoefficient m (q t)-
        spectralDiagonalCoefficient m (boundedRadialPolynomial P t)) ∧
      B t=(Real.exp ((2*(j : ℝ))*t) : ℂ)*(spectralCrossCoefficient m (q t)-
        spectralCrossCoefficient m (boundedRadialPolynomial P t)))
    (lam : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    let U := spectralOutgoingPolynomial (νp-2*lam) (νm-2*lam) η m P c j
    Real.exp (-(2*(j : ℝ))*t) •
        circularTailEvaluation (spectralAnalyticTailData νp νm η m P c j A B lam) t=
      (circularBoundedField (νp-2*lam) (νm-2*lam) η m (q t) (circularPolynomialJet U t)-
        circularBoundedField (νp-2*lam) (νm-2*lam) η m
          (radialExteriorPolynomialFunction P t) (circularPolynomialJet U t))-
        circularPolynomialResidualJet (νp-2*lam) (νm-2*lam) η m P U t := by
  intro U
  have he := circularCoefficientForcing_normalized A B
    (boundedRadialPolynomial U.1) (boundedRadialPolynomial U.2)
    (νp-2*lam) (νm-2*lam) η m (2*(j : ℝ)) t (q t) (boundedRadialPolynomial P t)
    (circularPolynomialJet U t)
    (boundedRadialPolynomial_nonneg U.1 t ht) (boundedRadialPolynomial_nonneg U.2 t ht)
    (hAB t ht).1 (hAB t ht).2
  have hexp : Real.exp (-(2*(j : ℝ))*t)*Real.exp ((2*(j : ℝ))*t)=1 := by
    rw [← Real.exp_add]
    simp
  change Real.exp (-(2*(j : ℝ))*t) •
    (circularTailEvaluation (circularCoefficientForcing A B
      (boundedRadialPolynomial U.1) (boundedRadialPolynomial U.2)) t+
     circularTailEvaluation (spectralNormalizedResidual (νp-2*lam) (νm-2*lam) η m P c j) t)=_
  rw [smul_add,he,smul_smul,hexp,one_smul,spectralNormalizedResidual_eq _ _ _ _ _ _ _ t ht,
    boundedRadialPolynomial_nonneg P t ht]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHolomorphicOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing columns are locally holomorphic on every contracting parameter region. -/

open Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularUnweight_analyticAt (κ t : ℝ) (v : ℂ → CircularTailSpace) (z : ℂ)
    (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun lam => circularUnweight κ (v lam) t) z := by
  have he : (fun lam => circularUnweight κ (v lam) t)=
      fun lam => (Real.exp (-κ*t) : ℂ) • circularTailEvaluationCLM t (v lam) := by
    funext lam
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [circularUnweight,circularTailEvaluation,circularTailEvaluationCLM,
        ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',
        BoundedContinuousFunction.evalCLM_apply,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd,
        Complex.real_smul,smul_eq_mul]
  rw [he]
  have hc : AnalyticAt ℂ (fun _ : ℂ => (Real.exp (-κ*t) : ℂ)) z := analyticAt_const
  convert! hc.smul (((circularTailEvaluationCLM t).analyticAt (v z)).comp hv)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCorrectionParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Differentiating the actual outgoing correction in its weighted Banach
space. This retains the source term needed for generalized eigenvectors. -/

open Filter Topology
open scoped BoundedContinuousFunction
namespace DefocusingNLS

local instance instIsBoundedSMulComplexContinuousLinearMapIdCircularTailSpace_1 : IsBoundedSMul ℂ (CircularTailSpace →L[ℂ] CircularTailSpace) := by
  convert! (NormedSpace.toIsBoundedSMul (𝕜 := ℂ)
    (E := CircularTailSpace →L[ℂ] CircularTailSpace))

theorem circularFieldParameterSlope_evaluation (νp νm η : ℂ) (m : ℕ)
    (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (z : ℂ) (v : CircularTailSpace) (t : ℝ) :
    circularTailEvaluation (circularFieldParameterSlope νp νm η m hm q z v) t =
      ((0, 4 * (circularTailEvaluation v t).1.2 +
        (4 * (νp - 2 * z) + 20) * (circularTailEvaluation v t).1.1),
       (0, 4 * (circularTailEvaluation v t).2.2 +
        (4 * (νm - 2 * z) + 20) * (circularTailEvaluation v t).2.1)) := by
  change (1 / 2 : ℂ) •
      (circularBoundedField (νp - 2) (νm - 2) η m (q t) (circularTailEvaluation v t) -
       circularBoundedField (νp + 2) (νm + 2) η m (q t) (circularTailEvaluation v t)) +
    z • (circularBoundedField (νp - 2) (νm - 2) η m (q t) (circularTailEvaluation v t) +
      circularBoundedField (νp + 2) (νm + 2) η m (q t) (circularTailEvaluation v t) -
      (2 : ℂ) • circularBoundedField νp νm η m (q t) (circularTailEvaluation v t)) = _
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [circularBoundedField, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

theorem circularFieldOperator_hasParameterDerivAt (νp νm η : ℂ) (m : ℕ)
    (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (z : ℂ) :
    HasDerivAt (fun lam => circularFieldOperator (νp - 2 * lam) (νm - 2 * lam) η m hm q)
      (circularFieldParameterSlope νp νm η m hm q z) z := by
  simp_rw [circularFieldOperator_shift_eq]
  have h1 := (hasDerivAt_id z).div_const (2 : ℂ)
  have h2 : HasDerivAt (fun lam : ℂ => lam ^ 2 / 2) z z := by
    apply (((hasDerivAt_id z).pow 2).div_const (2 : ℂ)).congr_deriv
    simp only [id_eq]
    ring
  have hh := ((hasDerivAt_const z (circularFieldOperator νp νm η m hm q)).add
    (h1.smul_const (circularFieldOperator (νp - 2) (νm - 2) η m hm q -
      circularFieldOperator (νp + 2) (νm + 2) η m hm q))).add
    (h2.smul_const (circularFieldOperator (νp - 2) (νm - 2) η m hm q +
      circularFieldOperator (νp + 2) (νm + 2) η m hm q -
      (2 : ℂ) • circularFieldOperator νp νm η m hm q))
  simp only [zero_add, id_eq, one_div] at hh
  convert! hh using 1
  all_goals try with_reducible_and_instances rfl
  simp only [circularFieldParameterSlope, one_div]

theorem circularResolvedCorrection_parameter_equation (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (z : ℂ) (hr : AnalyticAt ℂ r z)
    (hgap : circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < κ) :
    let v := circularResolvedCorrection κ hκ νp νm η m hm q r
    deriv v z = circularTailCLM κ hκ
      (circularFieldOperator (νp - 2 * z) (νm - 2 * z) η m hm q (deriv v z) +
        circularFieldParameterSlope νp νm η m hm q z (v z) + deriv r z) := by
  let v := circularResolvedCorrection κ hκ νp νm η m hm q r
  have hv : HasDerivAt v (deriv v z) z :=
    (circularResolvedCorrection_analyticAt κ hκ νp νm η m hm q r z hr hgap).differentiableAt.hasDerivAt
  have hf := ((circularFieldOperator_hasParameterDerivAt νp νm η m hm q z).clm_apply hv).add
    hr.differentiableAt.hasDerivAt
  have hk := (circularTailCLM κ hκ).hasFDerivAt.comp_hasDerivAt z hf
  have hg : Continuous (fun lam : ℂ => circularFieldBound (νp - 2 * lam)
      (νm - 2 * lam) η m ‖q‖) := by unfold circularFieldBound; fun_prop
  have he : v =ᶠ[𝓝 z] fun lam => circularTailCLM κ hκ
      (circularFieldOperator (νp - 2 * lam) (νm - 2 * lam) η m hm q (v lam) + r lam) := by
    filter_upwards [hg.continuousAt.eventually (gt_mem_nhds hgap)] with lam hlam
    exact circularCorrectionResolvent_solve κ hκ νp νm η m hm q lam hlam (r lam)
  have hd := hv.unique (hk.congr_of_eventuallyEq he)
  change deriv v z = circularTailCLM κ hκ
    (circularFieldOperator (νp - 2 * z) (νm - 2 * z) η m hm q (deriv v z) +
      circularFieldParameterSlope νp νm η m hm q z (v z) + deriv r z)
  calc
    deriv v z = circularTailCLM κ hκ
        (circularFieldParameterSlope νp νm η m hm q z (v z) +
          circularFieldOperator (νp - 2 * z) (νm - 2 * z) η m hm q (deriv v z) +
          deriv r z) := by convert! hd using 1
    _ = _ := by congr 1; abel

theorem circularResolvedCorrection_parameter_time_equation (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (z : ℂ) (hr : AnalyticAt ℂ r z)
    (hgap : circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < κ) (t : ℝ) :
    let v := circularResolvedCorrection κ hκ νp νm η m hm q r
    let dv := deriv v z
    HasDerivAt (circularTailEvaluation dv)
      (κ • circularTailEvaluation dv t + circularLeadingField t (circularTailEvaluation dv t) +
        circularBoundedField (νp - 2 * z) (νm - 2 * z) η m (q t) (circularTailEvaluation dv t) +
        circularTailEvaluation (circularFieldParameterSlope νp νm η m hm q z (v z) +
          deriv r z) t) t := by
  let v := circularResolvedCorrection κ hκ νp νm η m hm q r
  let dv := deriv v z
  let B := circularFieldOperator (νp - 2 * z) (νm - 2 * z) η m hm q
  let f := circularFieldParameterSlope νp νm η m hm q z (v z) + deriv r z
  have he : circularTail κ hκ (B dv + f) = dv := by
    have hh := circularResolvedCorrection_parameter_equation κ hκ νp νm η m hm q r z hr hgap
    simp only [add_assoc] at hh
    convert! hh.symm using 1
    all_goals try with_reducible_and_instances rfl
  have hd := circularTail_hasDerivAt κ hκ (B dv + f) t
  dsimp only at hd
  rw [he] at hd
  apply hd.congr_deriv
  have hB := circularFieldOperator_evaluation (νp - 2 * z) (νm - 2 * z) η m hm q dv t
  change circularTailEvaluation (B dv) t = _ at hB
  rw [← hB]
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [v, dv, f, circularTailEvaluation, circularLeadingField, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, BoundedContinuousFunction.add_apply]
    abel

theorem circularUnweight_hasParameterDerivAt (κ t : ℝ)
    (v : ℂ → CircularTailSpace) (dv : CircularTailSpace) (z : ℂ)
    (hv : HasDerivAt v dv z) :
    HasDerivAt (fun lam => circularUnweight κ (v lam) t) (circularUnweight κ dv t) z := by
  have he := (circularTailEvaluationCLM t).hasFDerivAt.comp_hasDerivAt z hv
  have hh := he.const_smul (Real.exp (-κ * t) : ℂ)
  convert! hh using 1
  all_goals try with_reducible_and_instances rfl

theorem circularResolvedCorrection_parameter_unweight_equation (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (r : ℂ → CircularTailSpace) (z : ℂ) (hr : AnalyticAt ℂ r z)
    (hgap : circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < κ) (t : ℝ) :
    let v := circularResolvedCorrection κ hκ νp νm η m hm q r
    let dv := deriv v z
    HasDerivAt (circularUnweight κ dv)
      (circularLeadingField t (circularUnweight κ dv t) +
        circularBoundedField (νp - 2 * z) (νm - 2 * z) η m (q t) (circularUnweight κ dv t) +
        Real.exp (-κ * t) • circularTailEvaluation
          (circularFieldParameterSlope νp νm η m hm q z (v z) + deriv r z) t) t := by
  exact circularUnweight_hasDerivAt κ t (νp - 2 * z) (νm - 2 * z) η m (q t) _ _
    (circularResolvedCorrection_parameter_time_equation κ hκ νp νm η m hm q r z hr hgap t)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPointFieldParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The pointwise parameter derivative of the normalized spectral equation. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularPointFieldCLM_hasParameterDerivAt (νp νm η : ℂ) (m : ℕ)
    (q z : ℂ) :
    HasDerivAt (fun lam => circularPointFieldCLM (νp - 2 * lam) (νm - 2 * lam) η m q)
      (circularPointSlopeCLM νp νm z) z := by
  have he (lam : ℂ) :
      circularPointFieldCLM (νp - 2 * lam) (νm - 2 * lam) η m q =
        circularPointFieldCLM νp νm η m q +
          (lam / 2) • (circularPointFieldCLM (νp - 2) (νm - 2) η m q -
            circularPointFieldCLM (νp + 2) (νm + 2) η m q) +
          (lam ^ 2 / 2) • (circularPointFieldCLM (νp - 2) (νm - 2) η m q +
            circularPointFieldCLM (νp + 2) (νm + 2) η m q -
            (2 : ℂ) • circularPointFieldCLM νp νm η m q) := by
    apply ContinuousLinearMap.ext
    intro v
    exact circularBoundedField_shift_eq νp νm η lam m q v
  simp_rw [he]
  have h1 := (hasDerivAt_id z).div_const (2 : ℂ)
  have h2 : HasDerivAt (fun lam : ℂ => lam ^ 2 / 2) z z := by
    apply (((hasDerivAt_id z).pow 2).div_const (2 : ℂ)).congr_deriv
    simp only [id_eq]
    ring
  have hh := ((hasDerivAt_const z (circularPointFieldCLM νp νm η m q)).add
    (h1.smul_const (circularPointFieldCLM (νp - 2) (νm - 2) η m q -
      circularPointFieldCLM (νp + 2) (νm + 2) η m q))).add
    (h2.smul_const (circularPointFieldCLM (νp - 2) (νm - 2) η m q +
      circularPointFieldCLM (νp + 2) (νm + 2) η m q -
      (2 : ℂ) • circularPointFieldCLM νp νm η m q))
  apply hh.congr_deriv
  apply ContinuousLinearMap.ext
  intro v
  change (0 : E₄) + (1 / 2 : ℂ) •
      (circularBoundedField (νp - 2) (νm - 2) η m q v -
        circularBoundedField (νp + 2) (νm + 2) η m q v) +
      z • (circularBoundedField (νp - 2) (νm - 2) η m q v +
        circularBoundedField (νp + 2) (νm + 2) η m q v -
        (2 : ℂ) • circularBoundedField νp νm η m q v) =
      ((0, 4 * v.1.2 + (4 * (νp - 2 * z) + 20) * v.1.1),
       (0, 4 * v.2.2 + (4 * (νm - 2 * z) + 20) * v.2.1))
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [circularBoundedField, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.fst_zero, Prod.snd_zero,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

theorem circularPointField_hasParameterDerivAt (νp νm η : ℂ) (m : ℕ)
    (q z : ℂ) (v : ℂ → E₄) (dv : E₄) (hv : HasDerivAt v dv z) :
    HasDerivAt (fun lam => circularBoundedField (νp - 2 * lam) (νm - 2 * lam) η m q (v lam))
      (circularBoundedField (νp - 2 * z) (νm - 2 * z) η m q dv +
        circularPointSlopeCLM νp νm z (v z)) z := by
  have hh := (circularPointFieldCLM_hasParameterDerivAt νp νm η m q z).clm_apply hv
  convert! hh using 1
  all_goals try with_reducible_and_instances rfl
  exact add_comm _ _

theorem circularPointLeading_hasParameterDerivAt (t : ℝ) (v : ℂ → E₄)
    (dv : E₄) (z : ℂ) (hv : HasDerivAt v dv z) :
    HasDerivAt (fun lam => circularLeadingField t (v lam)) (circularLeadingField t dv) z := by
  exact (circularPointLeadingCLM t).hasFDerivAt.comp_hasDerivAt z hv

theorem circularPointSlope_tail (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (q : ℝ →ᵇ ℂ) (z : ℂ) (v : CircularTailSpace) (t : ℝ) :
    circularTailEvaluation (circularFieldParameterSlope νp νm η m hm q z v) t =
      circularPointSlopeCLM νp νm z (circularTailEvaluation v t) :=
  circularFieldParameterSlope_evaluation νp νm η m hm q z v t

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Coefficientwise parameter derivatives of the finite outgoing expansions. -/

open Polynomial
namespace DefocusingNLS

theorem polynomialParameterDerivative_coeff (P : ℂ → ℂ[X]) (d : ℕ) (z : ℂ) (k : ℕ) :
    (polynomialParameterDerivative P d z).coeff k =
      if k < d + 1 then deriv (fun lam => (P lam).coeff k) z else 0 := by
  simp [polynomialParameterDerivative, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range]

theorem polynomial_eval_hasParameterDerivAt (P : ℂ → ℂ[X]) (d : ℕ) (z x : ℂ)
    (hd : ∀ lam, (P lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    HasDerivAt (fun lam => (P lam).eval x) (polynomialParameterDerivative P d z |>.eval x) z := by
  have he : (fun lam => (P lam).eval x) =
      fun lam => ∑ k ∈ Finset.range (d + 1), (P lam).coeff k * x ^ k := by
    funext lam
    exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hd lam)) x
  rw [he]
  have hh := HasDerivAt.fun_sum (u := Finset.range (d + 1))
    (fun k _ => (hP k).differentiableAt.hasDerivAt.mul_const (x ^ k))
  convert! hh using 1
  all_goals try with_reducible_and_instances rfl
  simp only [polynomialParameterDerivative, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

theorem polynomialParameterDerivative_euler (P : ℂ → ℂ[X]) (d : ℕ) (z : ℂ)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z) :
    polynomialParameterDerivative (fun lam => radialPolynomialEuler (P lam)) d z =
      radialPolynomialEuler (polynomialParameterDerivative P d z) := by
  ext k
  rw [polynomialParameterDerivative_coeff, radialPolynomialEuler_coeff,
    polynomialParameterDerivative_coeff]
  by_cases hk : k < d + 1
  · simp only [hk, ite_true, if_true]
    simp_rw [radialPolynomialEuler_coeff]
    exact ((hP k).differentiableAt.hasDerivAt.const_mul _).deriv
  · simp only [hk, ite_false, if_false, mul_zero]

theorem circularPolynomialJet_hasParameterDerivAt (P Q : ℂ → ℂ[X]) (d : ℕ) (z : ℂ)
    (hPd : ∀ lam, (P lam).natDegree ≤ d) (hQd : ∀ lam, (Q lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z)
    (hQ : ∀ k, AnalyticAt ℂ (fun lam => (Q lam).coeff k) z) (t : ℝ) :
    HasDerivAt (fun lam => circularPolynomialJet (P lam, Q lam) t)
      (circularPolynomialJet (polynomialParameterDerivative P d z,
        polynomialParameterDerivative Q d z) t) z := by
  have hEd (A : ℂ[X]) (hA : A.natDegree ≤ d) : (radialPolynomialEuler A).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [radialPolynomialEuler_coeff, coeff_eq_zero_of_natDegree_lt (hA.trans_lt hk), mul_zero]
  have hPe (k : ℕ) : AnalyticAt ℂ (fun lam => (radialPolynomialEuler (P lam)).coeff k) z := by
    simp only [radialPolynomialEuler_coeff]
    exact analyticAt_const.mul (hP k)
  have hQe (k : ℕ) : AnalyticAt ℂ (fun lam => (radialPolynomialEuler (Q lam)).coeff k) z := by
    simp only [radialPolynomialEuler_coeff]
    exact analyticAt_const.mul (hQ k)
  have hp := polynomial_eval_hasParameterDerivAt P d z (Real.exp (-2 * t)) hPd hP
  have hq := polynomial_eval_hasParameterDerivAt Q d z (Real.exp (-2 * t)) hQd hQ
  have hpe := polynomial_eval_hasParameterDerivAt (fun lam => radialPolynomialEuler (P lam))
    d z (Real.exp (-2 * t)) (fun lam => hEd _ (hPd lam)) hPe
  have hqe := polynomial_eval_hasParameterDerivAt (fun lam => radialPolynomialEuler (Q lam))
    d z (Real.exp (-2 * t)) (fun lam => hEd _ (hQd lam)) hQe
  rw [polynomialParameterDerivative_euler P d z hP] at hpe
  rw [polynomialParameterDerivative_euler Q d z hQ] at hqe
  exact (hp.prodMk hpe).prodMk (hq.prodMk hqe)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPolynomialMixedDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Mixed derivatives of the finite outgoing expansion commute by the finite
coefficient formula, before adding the weighted correction. -/

open Polynomial
namespace DefocusingNLS

theorem circularPolynomialJet_time_hasDerivAt (P Q : ℂ[X]) (t : ℝ) :
    HasDerivAt (circularPolynomialJet (P, Q))
      (circularPolynomialJet (radialPolynomialEuler P, radialPolynomialEuler Q) t) t :=
  ((radialExteriorPolynomialFunction_hasDerivAt P t).prodMk
    (radialExteriorPolynomialFunction_hasDerivAt (radialPolynomialEuler P) t)).prodMk
    ((radialExteriorPolynomialFunction_hasDerivAt Q t).prodMk
      (radialExteriorPolynomialFunction_hasDerivAt (radialPolynomialEuler Q) t))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralOutgoingParameterBalance
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The differentiated polynomial and correction sources cancel in the actual
outgoing construction. -/

open Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS

theorem circularPolynomial_source_balance (νp νm η : ℂ) (m : ℕ)
    (P : ℂ[X]) (U : ℂ[X] × ℂ[X]) (q : ℂ) (κ t : ℝ)
    (r : CircularTailSpace)
    (hr : circularUnweight κ r t =
      (circularBoundedField νp νm η m q (circularPolynomialJet U t) -
        circularBoundedField νp νm η m (radialExteriorPolynomialFunction P t)
          (circularPolynomialJet U t)) - circularPolynomialResidualJet νp νm η m P U t) :
    circularUnweight κ r t +
        circularPolynomialJet (radialPolynomialEuler U.1, radialPolynomialEuler U.2) t =
      circularLeadingField t (circularPolynomialJet U t) +
        circularBoundedField νp νm η m q (circularPolynomialJet U t) := by
  have hd := (circularPolynomialJet_time_hasDerivAt U.1 U.2 t).unique
    (circularPolynomialJet_hasDerivAt νp νm η m P U t)
  rw [hr, hd]
  abel

theorem circularPolynomial_source_parameter_balance (νp νm η : ℂ) (m : ℕ)
    (q z : ℂ) (κ t : ℝ) (P Q : ℂ → ℂ[X]) (d : ℕ)
    (hPd : ∀ lam, (P lam).natDegree ≤ d) (hQd : ∀ lam, (Q lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z)
    (hQ : ∀ k, AnalyticAt ℂ (fun lam => (Q lam).coeff k) z)
    (r : ℂ → CircularTailSpace) (hr : AnalyticAt ℂ r z)
    (hsource : ∀ lam, circularUnweight κ (r lam) t +
        circularPolynomialJet (radialPolynomialEuler (P lam), radialPolynomialEuler (Q lam)) t =
      circularLeadingField t (circularPolynomialJet (P lam, Q lam) t) +
        circularBoundedField (νp - 2 * lam) (νm - 2 * lam) η m q
          (circularPolynomialJet (P lam, Q lam) t)) :
    let D := (polynomialParameterDerivative P d z, polynomialParameterDerivative Q d z)
    circularUnweight κ (deriv r z) t +
        circularPolynomialJet (radialPolynomialEuler D.1, radialPolynomialEuler D.2) t =
      circularLeadingField t (circularPolynomialJet D t) +
        circularBoundedField (νp - 2 * z) (νm - 2 * z) η m q (circularPolynomialJet D t) +
        circularPointSlopeCLM νp νm z (circularPolynomialJet (P z, Q z) t) := by
  let D := (polynomialParameterDerivative P d z, polynomialParameterDerivative Q d z)
  have hEd (A : ℂ[X]) (hA : A.natDegree ≤ d) : (radialPolynomialEuler A).natDegree ≤ d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [radialPolynomialEuler_coeff, coeff_eq_zero_of_natDegree_lt (hA.trans_lt hk), mul_zero]
  have hPe (k : ℕ) : AnalyticAt ℂ (fun lam => (radialPolynomialEuler (P lam)).coeff k) z := by
    simp only [radialPolynomialEuler_coeff]
    exact analyticAt_const.mul (hP k)
  have hQe (k : ℕ) : AnalyticAt ℂ (fun lam => (radialPolynomialEuler (Q lam)).coeff k) z := by
    simp only [radialPolynomialEuler_coeff]
    exact analyticAt_const.mul (hQ k)
  have hu := circularPolynomialJet_hasParameterDerivAt P Q d z hPd hQd hP hQ t
  have he := circularPolynomialJet_hasParameterDerivAt
    (fun lam => radialPolynomialEuler (P lam)) (fun lam => radialPolynomialEuler (Q lam))
    d z (fun lam => hEd _ (hPd lam)) (fun lam => hEd _ (hQd lam)) hPe hQe t
  rw [polynomialParameterDerivative_euler P d z hP, polynomialParameterDerivative_euler Q d z hQ] at he
  have hl := (circularUnweight_hasParameterDerivAt κ t r (deriv r z) z
    hr.differentiableAt.hasDerivAt).add he
  have hright := (circularPointLeading_hasParameterDerivAt t _ _ z hu).add
    (circularPointField_hasParameterDerivAt νp νm η m q z _ _ hu)
  have hleft := hl.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun lam => (hsource lam).symm))
  have hh := hleft.unique hright
  change circularUnweight κ (deriv r z) t +
        circularPolynomialJet (radialPolynomialEuler D.1, radialPolynomialEuler D.2) t = _
  simpa only [add_assoc] using hh

theorem circularCorrection_parameter_source (κ : ℝ) (νp νm η : ℂ) (m : ℕ)
    (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ) (z : ℂ) (v r : CircularTailSpace) (t : ℝ) :
    Real.exp (-κ * t) • circularTailEvaluation
        (circularFieldParameterSlope νp νm η m hm q z v + r) t =
      circularPointSlopeCLM νp νm z (circularUnweight κ v t) + circularUnweight κ r t := by
  change Real.exp (-κ * t) •
      (circularTailEvaluation (circularFieldParameterSlope νp νm η m hm q z v) t +
        circularTailEvaluation r t) = _
  rw [smul_add, circularPointSlope_tail]
  change Real.exp (-κ * t) • circularPointSlopeCLM νp νm z (circularTailEvaluation v t) +
      circularUnweight κ r t =
    circularPointSlopeCLM νp νm z (Real.exp (-κ * t) • circularTailEvaluation v t) +
      circularUnweight κ r t
  exact congrArg (fun w => w + circularUnweight κ r t)
    (((circularPointSlopeCLM νp νm z).restrictScalars ℝ).map_smul
      (Real.exp (-κ * t)) (circularTailEvaluation v t)).symm

theorem circularOutgoing_parameter_equation (κ : ℝ) (hκ : 0 < κ)
    (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m) (q : ℝ →ᵇ ℂ)
    (P Q : ℂ → ℂ[X]) (d : ℕ) (z : ℂ)
    (hPd : ∀ lam, (P lam).natDegree ≤ d) (hQd : ∀ lam, (Q lam).natDegree ≤ d)
    (hP : ∀ k, AnalyticAt ℂ (fun lam => (P lam).coeff k) z)
    (hQ : ∀ k, AnalyticAt ℂ (fun lam => (Q lam).coeff k) z)
    (r : ℂ → CircularTailSpace) (hr : AnalyticAt ℂ r z)
    (hgap : circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < κ)
    (t : ℝ)
    (hsource : ∀ lam, circularUnweight κ (r lam) t +
        circularPolynomialJet (radialPolynomialEuler (P lam), radialPolynomialEuler (Q lam)) t =
      circularLeadingField t (circularPolynomialJet (P lam, Q lam) t) +
        circularBoundedField (νp - 2 * lam) (νm - 2 * lam) η m (q t)
          (circularPolynomialJet (P lam, Q lam) t)) :
    let v := circularResolvedCorrection κ hκ νp νm η m hm q r
    let D := (polynomialParameterDerivative P d z, polynomialParameterDerivative Q d z)
    let dY := fun s => circularPolynomialJet D s + circularUnweight κ (deriv v z) s
    let Y := circularPolynomialJet (P z, Q z) t + circularUnweight κ (v z) t
    HasDerivAt dY
      (circularLeadingField t (dY t) +
        circularBoundedField (νp - 2 * z) (νm - 2 * z) η m (q t) (dY t) +
        circularPointSlopeCLM νp νm z Y) t := by
  let v := circularResolvedCorrection κ hκ νp νm η m hm q r
  let D := (polynomialParameterDerivative P d z, polynomialParameterDerivative Q d z)
  have hb := circularPolynomial_source_parameter_balance νp νm η m (q t) z κ t
    P Q d hPd hQd hP hQ r hr hsource
  have hc := circularResolvedCorrection_parameter_unweight_equation κ hκ
    νp νm η m hm q r z hr hgap t
  dsimp only at hc
  rw [circularCorrection_parameter_source] at hc
  have hp := circularPolynomialJet_time_hasDerivAt D.1 D.2 t
  apply (hp.add hc).congr_deriv
  dsimp only
  rw [circularLeadingField_add, circularBoundedField_add, map_add]
  change circularPolynomialJet (radialPolynomialEuler D.1, radialPolynomialEuler D.2) t +
      (circularLeadingField t (circularUnweight κ (deriv v z) t) +
        circularBoundedField (νp - 2 * z) (νm - 2 * z) η m (q t)
          (circularUnweight κ (deriv v z) t) +
        (circularPointSlopeCLM νp νm z (circularUnweight κ (v z) t) +
          circularUnweight κ (deriv r z) t)) = _
  calc
    _ = (circularUnweight κ (deriv r z) t +
        circularPolynomialJet (radialPolynomialEuler D.1, radialPolynomialEuler D.2) t) +
        (circularLeadingField t (circularUnweight κ (deriv v z) t) +
          circularBoundedField (νp - 2 * z) (νm - 2 * z) η m (q t)
            (circularUnweight κ (deriv v z) t) +
          circularPointSlopeCLM νp νm z (circularUnweight κ (v z) t)) := by abel
    _ = _ := by rw [hb]; abel

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDifferentiatedOutgoing
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual outgoing construction solves the differentiated spectral
equation on its open contraction region. -/

open Filter Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem exists_differentiated_circular_outgoing (νp νm η : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (P : ℂ[X]) (c : ℂ × ℂ) (j : ℕ) (hj : 0 < j)
    (q e : ℝ →ᵇ ℂ)
    (hqe : ∀ t, 0 ≤ t → q t - radialExteriorPolynomialFunction P t =
      (Real.exp (-(2 * (j : ℝ)) * t) : ℂ) * e t) :
    ∃ Y : ℂ → ℝ → E₄,
      (∀ z, circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < 2 * (j : ℝ) →
        ∀ t, AnalyticAt ℂ (fun lam => Y lam t) z) ∧
      (∀ lam, circularFieldBound (νp - 2 * lam) (νm - 2 * lam) η m ‖q‖ < 2 * (j : ℝ) →
        ∀ t, 0 ≤ t → HasDerivAt (Y lam)
          (circularLeadingField t (Y lam t) +
            circularBoundedField (νp - 2 * lam) (νm - 2 * lam) η m (q t) (Y lam t)) t) ∧
      (∀ lam, Tendsto (Y lam) atTop (nhds ((c.1, 0), (c.2, 0)))) ∧
      (∀ lam, ∃ v : CircularTailSpace, ∀ t,
        Y lam t = circularPolynomialJet
          (spectralOutgoingPolynomial (νp - 2 * lam) (νm - 2 * lam) η m P c j) t +
          circularUnweight (2 * (j : ℝ)) v t) ∧
      (∀ z, circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < 2 * (j : ℝ) →
        ∀ t, 0 ≤ t → HasDerivAt (fun s => deriv (fun lam => Y lam s) z)
          (circularLeadingField t (deriv (fun lam => Y lam t) z) +
            circularBoundedField (νp - 2 * z) (νm - 2 * z) η m (q t)
              (deriv (fun lam => Y lam t) z) + circularPointSlopeCLM νp νm z (Y z t)) t) := by
  let κ : ℝ := 2 * (j : ℝ)
  have hκ : 0 < κ := by dsimp [κ] <;> positivity
  obtain ⟨A, B, hAB⟩ := exists_bounded_normalized_coefficients m κ q (boundedRadialPolynomial P) e (by
    intro t ht
    simpa only [boundedRadialPolynomial_nonneg P t ht] using hqe t ht)
  let r := spectralAnalyticTailData νp νm η m P c j A B
  let v := circularResolvedCorrection κ hκ νp νm η m hm q r
  let U := fun lam => spectralOutgoingPolynomial (νp - 2 * lam) (νm - 2 * lam) η m P c j
  let Y := fun lam t => circularPolynomialJet (U lam) t + circularUnweight κ (v lam) t
  have hr (z : ℂ) : AnalyticAt ℂ r z := spectralAnalyticTailData_analyticAt νp νm η m P c j A B z
  have hcoef (z : ℂ) (k : ℕ) := spectralOutgoingPolynomial_coeff_analytic
    (fun lam => νp - 2 * lam) (fun lam => νm - 2 * lam) η m P c z
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) j k
  have hdeg (lam : ℂ) := spectralOutgoingPolynomial_degree
    (νp - 2 * lam) (νm - 2 * lam) η m P c j
  have hpoly (z : ℂ) (t : ℝ) := circularPolynomialJet_hasParameterDerivAt
    (fun lam => (U lam).1) (fun lam => (U lam).2) j z
    (fun lam => (hdeg lam).1) (fun lam => (hdeg lam).2)
    (fun k => (hcoef z k).1) (fun k => (hcoef z k).2) t
  have hvan (z : ℂ) (hz : circularFieldBound (νp - 2 * z) (νm - 2 * z) η m ‖q‖ < κ) :
      AnalyticAt ℂ v z := circularResolvedCorrection_analyticAt κ hκ νp νm η m hm q r z (hr z) hz
  refine ⟨Y, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz t
    have hp : AnalyticAt ℂ (fun lam : ℂ => νp - 2 * lam) z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hm' : AnalyticAt ℂ (fun lam : ℂ => νm - 2 * lam) z :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    exact (spectralPolynomialJet_analyticAt _ _ η m P c j z t hp hm').add
      (circularUnweight_analyticAt κ t v z (hvan z hz))
  · intro lam hlam t ht
    apply circularPolynomial_corrected (νp - 2 * lam) (νm - 2 * lam) η m P (U lam)
      (circularUnweight κ (v lam)) (q t) t
    have hd := circularResolvedCorrection_hasDerivAt κ hκ νp νm η m hm q r lam hlam t
    have hu := circularUnweight_hasDerivAt κ t (νp - 2 * lam) (νm - 2 * lam) η m (q t)
      (v lam) (circularTailEvaluation (r lam) t) hd
    have he := spectralAnalyticTailData_normalized νp νm η m P c j A B q hAB lam t ht
    change Real.exp (-κ * t) • circularTailEvaluation (r lam) t = _ at he
    simpa only [he, add_sub_assoc] using hu
  · intro lam
    have hc := spectralOutgoingPolynomial_constant (νp - 2 * lam) (νm - 2 * lam) η m P c j
    have he := (circularPolynomialJet_tendsto (U lam)).add (circularUnweight_tendsto κ hκ (v lam))
    simpa only [U, hc.1, hc.2, add_zero] using he
  · intro lam
    exact ⟨v lam, fun _ => rfl⟩
  · intro z hz t ht
    have heq : (fun s => deriv (fun lam => Y lam s) z) =
        fun s => circularPolynomialJet
          (polynomialParameterDerivative (fun lam => (U lam).1) j z,
            polynomialParameterDerivative (fun lam => (U lam).2) j z) s +
          circularUnweight κ (deriv v z) s := by
      funext s
      exact ((hpoly z s).add (circularUnweight_hasParameterDerivAt κ s v (deriv v z) z
        (hvan z hz).differentiableAt.hasDerivAt)).deriv
    have hs (lam : ℂ) := circularPolynomial_source_balance (νp - 2 * lam) (νm - 2 * lam)
      η m P (U lam) (q t) κ t (r lam)
      (spectralAnalyticTailData_normalized νp νm η m P c j A B q hAB lam t ht)
    have hd := circularOutgoing_parameter_equation κ hκ νp νm η m hm q
      (fun lam => (U lam).1) (fun lam => (U lam).2) j z
      (fun lam => (hdeg lam).1) (fun lam => (hdeg lam).2)
      (fun k => (hcoef z k).1) (fun k => (hcoef z k).2) r (hr z) hz t hs
    simp only [heq, congrFun heq t]
    simpa only [Y] using hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSecondIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Identification of the opposite free outgoing correction with its H column. -/

open Set
namespace DefocusingNLS

theorem spectralFreeSecondColumn_eq_correction (ell : ℕ) (q νp : ℂ)
    (hq : -1 < q.re) (j : ℕ) (w : CircularTailSpace) (T : ℝ)
    (hgap : circularFieldBound νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
      1 0 < 2*((j+1 : ℕ) : ℝ))
    (hY : ∀ t, T ≤ t → HasDerivAt
      (fun s => circularPolynomialJet
        (spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (0,1) (j+1)) s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s)
      (circularLeadingField t (circularPolynomialJet
        (spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (0,1) (j+1)) t+circularUnweight (2*((j+1 : ℕ) : ℝ)) w t)+
       circularBoundedField νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ) 1 0
        (circularPolynomialJet
          (spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
            1 0 (0,1) (j+1)) t+circularUnweight (2*((j+1 : ℕ) : ℝ)) w t)) t) :
    ∀ t, max T (max 0 (Real.log 4/2)) ≤ t →
      circularPolynomialJet
        (spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
          1 0 (0,1) (j+1)) t+circularUnweight (2*((j+1 : ℕ) : ℝ)) w t=
        spectralFreeSecondColumn ell q t := by
  let P := spectralOutgoingPolynomial νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
    1 0 (0,1) (j+1)
  let Y := fun s => circularPolynomialJet P s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s
  let S := max T (max 0 (Real.log 4/2))
  obtain ⟨C,hC,hb⟩ := spectralFreeSecondColumn_remainder ell q νp hq j
  intro t ht
  apply circular_fast_decay_unique νp ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ)
    1 (by omega) 0 (2*((j+1 : ℕ) : ℝ)) (C+‖w‖) S (fun _ => 0) Y
    (spectralFreeSecondColumn ell q) (by simp) (fun s hs => hY s ((le_max_left _ _).trans hs))
    (fun s _ => spectralFreeSecondColumn_hasDerivAt ell q νp hq s) _ hgap t ht
  intro s hs
  have hs0 : 0 ≤ s := (le_max_left 0 _).trans ((le_max_right T _).trans hs)
  have hsl : Real.log 4/2 ≤ s := (le_max_right 0 _).trans ((le_max_right T _).trans hs)
  have he : Real.exp (-(2*((j+2 : ℕ) : ℝ))*s) ≤
      Real.exp (-(2*((j+1 : ℕ) : ℝ))*s) := by
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  change ‖(circularPolynomialJet P s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s)-
    spectralFreeSecondColumn ell q s‖ ≤ _
  calc
    _ ≤ ‖circularPolynomialJet P s-spectralFreeSecondColumn ell q s‖+
        ‖circularUnweight (2*((j+1 : ℕ) : ℝ)) w s‖ := by
      rw [show circularPolynomialJet P s+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s-
        spectralFreeSecondColumn ell q s=(circularPolynomialJet P s-
          spectralFreeSecondColumn ell q s)+circularUnweight (2*((j+1 : ℕ) : ℝ)) w s by abel]
      exact norm_add_le _ _
    _ ≤ C*Real.exp (-(2*((j+2 : ℕ) : ℝ))*s)+
        Real.exp (-(2*((j+1 : ℕ) : ℝ))*s)*‖w‖ :=
      add_le_add (by simpa only [norm_sub_rev] using hb s hsl) (circularUnweight_norm _ _ _)
    _ ≤ C*Real.exp (-(2*((j+1 : ℕ) : ℝ))*s)+
        Real.exp (-(2*((j+1 : ℕ) : ℝ))*s)*‖w‖ :=
      add_le_add (mul_le_mul_of_nonneg_left he hC) le_rfl
    _ = _ := by ring


end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeTailIdentification
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Identify a zero-profile outgoing expansion without unfolding its construction. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFreeFirst_eq_of_tail (ell : ℕ) (q ν : ℂ)
    (hq : -1 < q.re) (j : ℕ) (Y : ℝ → E₄) (v : CircularTailSpace)
    (hgap : circularFieldBound ((ell : ℂ)-2*q) ν ((ell*(ell+10) : ℕ) : ℂ) 1 0 < 2*((j+1 : ℕ) : ℝ))
    (hYd : ∀ t, 0 ≤ t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField ((ell : ℂ)-2*q) ν ((ell*(ell+10) : ℕ) : ℂ) 1 0 (Y t)) t)
    (hYe : ∀ t, Y t = circularPolynomialJet
      (spectralOutgoingPolynomial ((ell : ℂ)-2*q) ν ((ell*(ell+10) : ℕ) : ℂ) 1 0 (1,0) (j+1)) t +
        circularUnweight (2*((j+1 : ℕ) : ℝ)) v t) :
    ∀ t, max 0 (Real.log 4/2) ≤ t → Y t = spectralFreeFirstColumn ell q t := by
  have hf : Y = (fun t => circularPolynomialJet
      (spectralOutgoingPolynomial ((ell : ℂ)-2*q) ν ((ell*(ell+10) : ℕ) : ℂ) 1 0 (1,0) (j+1)) t +
      circularUnweight (2*((j+1 : ℕ) : ℝ)) v t) := funext hYe
  subst Y
  have hi := spectralFreeFirstColumn_eq_correction ell q ν hq j v 0 hgap hYd
  intro t ht
  exact hi t ((max_le (le_max_left 0 _) le_rfl).trans ht)

theorem spectralFreeSecond_eq_of_tail (ell : ℕ) (q ν : ℂ)
    (hq : -1 < q.re) (j : ℕ) (Y : ℝ → E₄) (v : CircularTailSpace)
    (hgap : circularFieldBound ν ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ) 1 0 < 2*((j+1 : ℕ) : ℝ))
    (hYd : ∀ t, 0 ≤ t → HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField ν ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ) 1 0 (Y t)) t)
    (hYe : ∀ t, Y t = circularPolynomialJet
      (spectralOutgoingPolynomial ν ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ) 1 0 (0,1) (j+1)) t +
        circularUnweight (2*((j+1 : ℕ) : ℝ)) v t) :
    ∀ t, max 0 (Real.log 4/2) ≤ t → Y t = spectralFreeSecondColumn ell q t := by
  have hf : Y = (fun t => circularPolynomialJet
      (spectralOutgoingPolynomial ν ((ell : ℂ)-2*q) ((ell*(ell+10) : ℕ) : ℂ) 1 0 (0,1) (j+1)) t +
      circularUnweight (2*((j+1 : ℕ) : ℝ)) v t) := funext hYe
  subst Y
  have hi := spectralFreeSecondColumn_eq_correction ell q ν hq j v 0 hgap hYd
  intro t ht
  exact hi t ((max_le (le_max_left 0 _) le_rfl).trans ht)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeParameterLocal
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The zero-profile weighted resolvent provides the actual local holomorphic
free H column and its parameter derivative equation. -/

open Filter Topology Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFreeFirst_local_differentiated (ell : ℕ) (νp νm z : ℂ)
    (hq : -1 < (((ell : ℂ)-νp)/2+z).re) :
    ∃ Y : ℂ → ℝ → E₄,
      (∀ᶠ lam in 𝓝 z, ∀ t, max 0 (Real.log 4/2) ≤ t →
        Y lam t = spectralFreeFirstColumn ell (((ell : ℂ)-νp)/2+lam) t) ∧
      (∀ t, AnalyticAt ℂ (fun lam => Y lam t) z) ∧
      ∀ t, 0 ≤ t → HasDerivAt (fun s => deriv (fun lam => Y lam s) z)
        (circularLeadingField t (deriv (fun lam => Y lam t) z) +
          circularBoundedField (νp-2*z) (νm-2*z) ((ell*(ell+10) : ℕ) : ℂ) 1 0
            (deriv (fun lam => Y lam t) z) + circularPointSlopeCLM νp νm z (Y z t)) t := by
  let η : ℂ := ((ell*(ell+10) : ℕ) : ℂ)
  obtain ⟨j,hj⟩ := exists_nat_gt (circularFieldBound (νp-2*z) (νm-2*z) η 1 0)
  have hgap : circularFieldBound (νp-2*z) (νm-2*z) η 1 0 < 2*((j+1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨Y,hYa,hYd,_,hYe,hYp⟩ := exists_differentiated_circular_outgoing
    νp νm η 1 (by omega) 0 (1,0) (j+1) (by omega)
    (0 : ℝ →ᵇ ℂ) (0 : ℝ →ᵇ ℂ) (by
      intro t _
      simp [radialExteriorPolynomialFunction])
  have hnorm : ‖(0 : ℝ →ᵇ ℂ)‖ = 0 := norm_zero
  have hcont : Continuous (fun lam : ℂ => circularFieldBound (νp-2*lam) (νm-2*lam) η 1 0) := by
    unfold circularFieldBound
    fun_prop
  have hqc : Continuous (fun lam : ℂ => (((ell : ℂ)-νp)/2+lam).re) := by fun_prop
  have hnear : ∀ᶠ lam in 𝓝 z,
      circularFieldBound (νp-2*lam) (νm-2*lam) η 1 0 < 2*((j+1 : ℕ) : ℝ) ∧
      -1 < (((ell : ℂ)-νp)/2+lam).re :=
    (hcont.continuousAt.eventually (gt_mem_nhds hgap)).and
      (hqc.continuousAt.eventually (lt_mem_nhds hq))
  refine ⟨Y,?_,?_,?_⟩
  · filter_upwards [hnear] with lam hlam
    obtain ⟨v,hv⟩ := hYe lam
    have he : (ell : ℂ)-2*(((ell : ℂ)-νp)/2+lam)=νp-2*lam := by ring
    apply spectralFreeFirst_eq_of_tail ell (((ell : ℂ)-νp)/2+lam) (νm-2*lam) hlam.2 j (Y lam) v
    · simpa only [he] using hlam.1
    · simpa only [he,BoundedContinuousFunction.coe_zero,Pi.zero_apply,η] using
        hYd lam (by simpa only [hnorm] using hlam.1)
    · simpa only [he,η] using hv
  · exact hYa z (by simpa only [hnorm] using hgap)
  · simpa only [BoundedContinuousFunction.coe_zero,Pi.zero_apply,η] using
      hYp z (by simpa only [hnorm] using hgap)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeSecondParameterLocal
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The zero-profile weighted resolvent provides the actual local holomorphic
free H column and its parameter derivative equation. -/

open Filter Topology Polynomial
open scoped BoundedContinuousFunction
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFreeSecond_local_differentiated (ell : ℕ) (νp νm z : ℂ)
    (hq : -1 < (((ell : ℂ)-νm)/2+z).re) :
    ∃ Y : ℂ → ℝ → E₄,
      (∀ᶠ lam in 𝓝 z, ∀ t, max 0 (Real.log 4/2) ≤ t →
        Y lam t = spectralFreeSecondColumn ell (((ell : ℂ)-νm)/2+lam) t) ∧
      (∀ t, AnalyticAt ℂ (fun lam => Y lam t) z) ∧
      ∀ t, 0 ≤ t → HasDerivAt (fun s => deriv (fun lam => Y lam s) z)
        (circularLeadingField t (deriv (fun lam => Y lam t) z) +
          circularBoundedField (νp-2*z) (νm-2*z) ((ell*(ell+10) : ℕ) : ℂ) 1 0
            (deriv (fun lam => Y lam t) z) + circularPointSlopeCLM νp νm z (Y z t)) t := by
  let η : ℂ := ((ell*(ell+10) : ℕ) : ℂ)
  obtain ⟨j,hj⟩ := exists_nat_gt (circularFieldBound (νp-2*z) (νm-2*z) η 1 0)
  have hgap : circularFieldBound (νp-2*z) (νm-2*z) η 1 0 < 2*((j+1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨Y,hYa,hYd,_,hYe,hYp⟩ := exists_differentiated_circular_outgoing
    νp νm η 1 (by omega) 0 (0,1) (j+1) (by omega)
    (0 : ℝ →ᵇ ℂ) (0 : ℝ →ᵇ ℂ) (by
      intro t _
      simp [radialExteriorPolynomialFunction])
  have hnorm : ‖(0 : ℝ →ᵇ ℂ)‖ = 0 := norm_zero
  have hcont : Continuous (fun lam : ℂ => circularFieldBound (νp-2*lam) (νm-2*lam) η 1 0) := by
    unfold circularFieldBound
    fun_prop
  have hqc : Continuous (fun lam : ℂ => (((ell : ℂ)-νm)/2+lam).re) := by fun_prop
  have hnear : ∀ᶠ lam in 𝓝 z,
      circularFieldBound (νp-2*lam) (νm-2*lam) η 1 0 < 2*((j+1 : ℕ) : ℝ) ∧
      -1 < (((ell : ℂ)-νm)/2+lam).re :=
    (hcont.continuousAt.eventually (gt_mem_nhds hgap)).and
      (hqc.continuousAt.eventually (lt_mem_nhds hq))
  refine ⟨Y,?_,?_,?_⟩
  · filter_upwards [hnear] with lam hlam
    obtain ⟨v,hv⟩ := hYe lam
    have he : (ell : ℂ)-2*(((ell : ℂ)-νm)/2+lam)=νm-2*lam := by ring
    apply spectralFreeSecond_eq_of_tail ell (((ell : ℂ)-νm)/2+lam) (νp-2*lam) hlam.2 j (Y lam) v
    · simpa only [he] using hlam.1
    · simpa only [he,BoundedContinuousFunction.coe_zero,Pi.zero_apply,η] using
        hYd lam (by simpa only [hnorm] using hlam.1)
    · simpa only [he,η] using hv
  · exact hYa z (by simpa only [hnorm] using hgap)
  · simpa only [BoundedContinuousFunction.coe_zero,Pi.zero_apply,η] using
      hYp z (by simpa only [hnorm] using hgap)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeParameterEquation
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Differentiated equations for the actual H columns, identified from their
local holomorphic weighted-resolvent construction. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralFreeFirst_parameter_equation (ell : ℕ) (νp νm z : ℂ)
    (hq : -1 < (((ell : ℂ)-νp)/2+z).re) :
    (∀ t, max 0 (Real.log 4/2) ≤ t →
      AnalyticAt ℂ (fun lam => spectralFreeFirstColumn ell (((ell : ℂ)-νp)/2+lam) t) z) ∧
    ∀ t, max 0 (Real.log 4/2) < t →
      HasDerivAt (fun s => deriv (fun lam => spectralFreeFirstColumn ell (((ell : ℂ)-νp)/2+lam) s) z)
        (circularLeadingField t (deriv (fun lam => spectralFreeFirstColumn ell (((ell : ℂ)-νp)/2+lam) t) z) +
          circularBoundedField (νp-2*z) (νm-2*z) ((ell*(ell+10) : ℕ) : ℂ) 1 0
            (deriv (fun lam => spectralFreeFirstColumn ell (((ell : ℂ)-νp)/2+lam) t) z) +
          circularPointSlopeCLM νp νm z (spectralFreeFirstColumn ell (((ell : ℂ)-νp)/2+z) t)) t := by
  obtain ⟨Y,hnear,hYa,hYd⟩ := spectralFreeFirst_local_differentiated ell νp νm z hq
  have he (s : ℝ) (hs : max 0 (Real.log 4/2) ≤ s) :
      (fun lam => spectralFreeFirstColumn ell (((ell : ℂ)-νp)/2+lam) s) =ᶠ[𝓝 z] (fun lam => Y lam s) :=
    hnear.mono (fun _ h => (h s hs).symm)
  have hd (s : ℝ) (hs : max 0 (Real.log 4/2) ≤ s) := (he s hs).deriv_eq
  constructor
  · intro t ht
    exact (hYa t).congr (he t ht).symm
  · intro t ht
    have htime : (fun s => deriv (fun lam => spectralFreeFirstColumn ell (((ell : ℂ)-νp)/2+lam) s) z) =ᶠ[𝓝 t]
        (fun s => deriv (fun lam => Y lam s) z) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      exact hd s hs.le
    have h := (hYd t ((le_max_left 0 _).trans ht.le)).congr_of_eventuallyEq htime
    apply h.congr_deriv
    rw [hd t ht.le,(he t ht.le).eq_of_nhds]

theorem spectralFreeSecond_parameter_equation (ell : ℕ) (νp νm z : ℂ)
    (hq : -1 < (((ell : ℂ)-νm)/2+z).re) :
    (∀ t, max 0 (Real.log 4/2) ≤ t →
      AnalyticAt ℂ (fun lam => spectralFreeSecondColumn ell (((ell : ℂ)-νm)/2+lam) t) z) ∧
    ∀ t, max 0 (Real.log 4/2) < t →
      HasDerivAt (fun s => deriv (fun lam => spectralFreeSecondColumn ell (((ell : ℂ)-νm)/2+lam) s) z)
        (circularLeadingField t (deriv (fun lam => spectralFreeSecondColumn ell (((ell : ℂ)-νm)/2+lam) t) z) +
          circularBoundedField (νp-2*z) (νm-2*z) ((ell*(ell+10) : ℕ) : ℂ) 1 0
            (deriv (fun lam => spectralFreeSecondColumn ell (((ell : ℂ)-νm)/2+lam) t) z) +
          circularPointSlopeCLM νp νm z (spectralFreeSecondColumn ell (((ell : ℂ)-νm)/2+z) t)) t := by
  obtain ⟨Y,hnear,hYa,hYd⟩ := spectralFreeSecond_local_differentiated ell νp νm z hq
  have he (s : ℝ) (hs : max 0 (Real.log 4/2) ≤ s) :
      (fun lam => spectralFreeSecondColumn ell (((ell : ℂ)-νm)/2+lam) s) =ᶠ[𝓝 z] (fun lam => Y lam s) :=
    hnear.mono (fun _ h => (h s hs).symm)
  have hd (s : ℝ) (hs : max 0 (Real.log 4/2) ≤ s) := (he s hs).deriv_eq
  constructor
  · intro t ht
    exact (hYa t).congr (he t ht).symm
  · intro t ht
    have htime : (fun s => deriv (fun lam => spectralFreeSecondColumn ell (((ell : ℂ)-νm)/2+lam) s) z) =ᶠ[𝓝 t]
        (fun s => deriv (fun lam => Y lam s) z) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      exact hd s hs.le
    have h := (hYd t ((le_max_left 0 _).trans ht.le)).congr_of_eventuallyEq htime
    apply h.congr_deriv
    rw [hd t ht.le,(he t ht.le).eq_of_nhds]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreePhysicalSource
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical coordinate change with the acceleration sources required
by the differentiated outgoing equation. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalFreePair_source_hasDerivAt (νp νm η : ℂ) (Y : ℝ → E₄) (r : ℝ) (hr : 0 < r) (F G : ℂ)
    (hY : HasDerivAt Y (circularLeadingField (Real.log r) (Y (Real.log r))+
      circularBoundedField νp νm η 1 0
        (Y (Real.log r)) + ((0, F), (0, G))) (Real.log r)) :
    HasDerivAt (spectralPhysicalPair νp νm Y)
      (spectralPhysicalCircularField νp νm η 1 0 r
        (spectralPhysicalPair νp νm Y r) +
        ((0, Complex.exp (νp*(Real.log r : ℂ))/(r : ℂ)^2*F),
         (0, Complex.exp (νm*(Real.log r : ℂ))/(r : ℂ)^2*G))) r := by
  have hdP : HasDerivAt (fun t => (Y t).1)
      ((Y (Real.log r)).1.2,-(2*νp+10)*(Y (Real.log r)).1.2-
      (νp*(νp+10)-η)*(Y (Real.log r)).1.1-
      (1 : ℂ)*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).1.2+F)
      (Real.log r) := by
    apply ((ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt
      (Real.log r) hY).congr_deriv
    rw [ContinuousLinearMap.coe_fst']
    apply Prod.ext
    · simp [circularLeadingField, circularBoundedField]
    · simp [circularLeadingField, circularBoundedField,spectralDiagonalCoefficient,
        spectralCrossCoefficient]
      ring
  have hdM : HasDerivAt (fun t => (Y t).2)
      ((Y (Real.log r)).2.2,-(2*νm+10)*(Y (Real.log r)).2.2-
      (νm*(νm+10)-η)*(Y (Real.log r)).2.1-
      (-1 : ℂ)*Complex.I*(Real.exp (2*Real.log r)/2 : ℝ)*(Y (Real.log r)).2.2+G)
      (Real.log r) := by
    apply ((ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt
      (Real.log r) hY).congr_deriv
    rw [ContinuousLinearMap.coe_snd']
    apply Prod.ext
    · simp [circularLeadingField, circularBoundedField]
    · simp [circularLeadingField, circularBoundedField,spectralDiagonalCoefficient,
        spectralCrossCoefficient]
      ring
  apply ((spectralPhysicalJet_hasDerivAt 1 νp η _ r hr F hdP).prodMk
    (spectralPhysicalJet_hasDerivAt (-1) νm η _ r hr G hdM)).congr_deriv
  apply Prod.ext <;> apply Prod.ext
  · simp only [Prod.fst_add,add_zero]
    rfl
  · dsimp only [spectralPhysicalPair,spectralPhysicalCircularField,spectralPhysicalJet,
      Prod.fst_add,Prod.snd_add,spectralDiagonalCoefficient,spectralCrossCoefficient]
    simp only [star_zero,zero_pow (by omega : 1 ≠ 0),zero_pow (by omega : 2 ≠ 0),
      mul_zero,zero_mul,add_zero,one_mul]
    ring
  · simp only [Prod.fst_add,Prod.snd_add,add_zero]
    rfl
  · dsimp only [spectralPhysicalPair,spectralPhysicalCircularField,spectralPhysicalJet,
      Prod.fst_add,Prod.snd_add,spectralDiagonalCoefficient,spectralCrossCoefficient]
    simp only [star_zero,zero_pow (by omega : 1 ≠ 0),zero_pow (by omega : 2 ≠ 0),
      mul_zero,zero_mul,add_zero,neg_mul,one_mul,neg_neg]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralParameterShear
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Removing the parameter derivative of the radial power converts the
normalized source to the physical Jordan source. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem circularParameterShear_hasDerivAt (νp νm η : ℂ) (m : ℕ) (q : ℂ)
    (Y D : ℝ → E₄) (t : ℝ)
    (hY : HasDerivAt Y (circularLeadingField t (Y t) +
      circularBoundedField νp νm η m q (Y t)) t)
    (hD : HasDerivAt D (circularLeadingField t (D t) +
      circularBoundedField νp νm η m q (D t) + circularPointSlopeCLM νp νm 0 (Y t)) t) :
    HasDerivAt (fun s => circularParameterShear s (Y s) (D s))
      (circularLeadingField t (circularParameterShear t (Y t) (D t)) +
        circularBoundedField νp νm η m q (circularParameterShear t (Y t) (D t)) +
        ((0, -Complex.I * (Real.exp (2 * t) : ℂ) * (Y t).1.1),
         (0, Complex.I * (Real.exp (2 * t) : ℂ) * (Y t).2.1))) t := by
  have hp := (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hY
  have hm := (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt t hY
  have hp0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hp
  have hm0 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t hm
  have he := ((hasDerivAt_const t (0 : ℂ)).prodMk (hp0.const_mul 2)).prodMk
    ((hasDerivAt_const t (0 : ℂ)).prodMk (hm0.const_mul 2))
  have hs := (hasDerivAt_id t).ofReal_comp.const_mul (2 : ℂ)
  have hd := (hD.sub (hs.smul hY)).sub he
  apply hd.congr_deriv
  simp only [id_eq, Complex.ofReal_one, mul_one, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  change (circularLeadingField t (D t) + circularBoundedField νp νm η m q (D t) +
      circularPointSlopeCLM νp νm 0 (Y t)) -
      ((2 * (t : ℂ)) •
        (circularLeadingField t (Y t) + circularBoundedField νp νm η m q (Y t)) + (2 : ℂ) • Y t) -
      ((0, 2 * (circularLeadingField t (Y t) + circularBoundedField νp νm η m q (Y t)).1.1),
       (0, 2 * (circularLeadingField t (Y t) + circularBoundedField νp νm η m q (Y t)).2.1)) = _
  change (circularLeadingField t (D t) + circularBoundedField νp νm η m q (D t) +
      ((0, 4 * (Y t).1.2 + (4 * (νp - 2 * 0) + 20) * (Y t).1.1),
       (0, 4 * (Y t).2.2 + (4 * (νm - 2 * 0) + 20) * (Y t).2.1))) -
      ((2 * (t : ℂ)) •
        (circularLeadingField t (Y t) + circularBoundedField νp νm η m q (Y t)) + (2 : ℂ) • Y t) -
      ((0, 2 * (circularLeadingField t (Y t) + circularBoundedField νp νm η m q (Y t)).1.1),
       (0, 2 * (circularLeadingField t (Y t) + circularBoundedField νp νm η m q (Y t)).2.1)) = _
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [circularParameterShear, circularLeadingField, circularBoundedField,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    push_cast
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical coordinate change preserves holomorphic dependence on the spectral parameter. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalPair_analyticAt (νp νm : ℂ → ℂ) (Y : ℂ → ℝ → E₄)
    (z : ℂ) (r : ℝ) (hp : AnalyticAt ℂ νp z) (hm : AnalyticAt ℂ νm z)
    (hY : AnalyticAt ℂ (fun lam => Y lam (Real.log r)) z) :
    AnalyticAt ℂ (fun lam => spectralPhysicalPair (νp lam) (νm lam) (Y lam) r) z := by
  have h1 : AnalyticAt ℂ (fun lam => (Y lam (Real.log r)).1) z := by
    convert! ((ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)).analyticAt _).comp hY
  have h2 : AnalyticAt ℂ (fun lam => (Y lam (Real.log r)).2) z := by
    convert! ((ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)).analyticAt _).comp hY
  have h11 : AnalyticAt ℂ (fun lam => (Y lam (Real.log r)).1.1) z := by
    convert! ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp h1
  have h12 : AnalyticAt ℂ (fun lam => (Y lam (Real.log r)).1.2) z := by
    convert! ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp h1
  have h21 : AnalyticAt ℂ (fun lam => (Y lam (Real.log r)).2.1) z := by
    convert! ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp h2
  have h22 : AnalyticAt ℂ (fun lam => (Y lam (Real.log r)).2.2) z := by
    convert! ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp h2
  have hAp : AnalyticAt ℂ (fun lam => Complex.exp (νp lam*(Real.log r : ℂ))) z :=
    (hp.mul analyticAt_const).cexp'
  have hAm : AnalyticAt ℂ (fun lam => Complex.exp (νm lam*(Real.log r : ℂ))) z :=
    (hm.mul analyticAt_const).cexp'
  exact ((hAp.mul h11).prod (hAp.div_const.mul ((hp.mul h11).add h12))).prod
    ((hAm.mul h21).prod (hAm.div_const.mul ((hm.mul h21).add h22)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The logarithmic correction in differentiating the physical radial power
is exactly the normalized parameter shear. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

private theorem physicalJet_parameter (ν z : ℂ) (Y : ℂ → ℝ → ℂ × ℂ)
    (D : ℂ × ℂ) (r : ℝ)
    (hY : HasDerivAt (fun lam => Y lam (Real.log r)) D z) :
    HasDerivAt (fun lam => spectralPhysicalJet (ν - 2 * lam) (Y lam) r)
      (spectralPhysicalJet (ν - 2 * z)
        (fun t => (D.1 - 2 * (t : ℂ) * (Y z t).1,
          D.2 - 2 * (t : ℂ) * (Y z t).2 - 2 * (Y z t).1)) r) z := by
  have hp := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z hY
  have hq := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt z hY
  have hν : HasDerivAt (fun lam : ℂ => ν - 2 * lam) (-2) z := by
    convert! (((hasDerivAt_id z).const_mul 2).const_sub ν) using 1
    all_goals try with_reducible_and_instances rfl
    simp only [mul_one]
  have hA := (hν.mul_const (Real.log r : ℂ)).cexp
  have hh := (hA.mul hp).prodMk
    ((hA.div_const (r : ℂ)).mul ((hν.mul hp).add hq))
  apply hh.congr_deriv
  apply Prod.ext
  all_goals
    dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply]
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      spectralPhysicalJet, div_eq_mul_inv]
    ring

theorem spectralPhysicalPair_hasParameterDerivAt (νp νm z : ℂ)
    (Y : ℂ → ℝ → E₄) (D : ℝ → E₄) (r : ℝ)
    (hY : HasDerivAt (fun lam => Y lam (Real.log r)) (D (Real.log r)) z) :
    HasDerivAt (fun lam => spectralPhysicalPair (νp - 2 * lam) (νm - 2 * lam) (Y lam) r)
      (spectralPhysicalPair (νp - 2 * z) (νm - 2 * z)
        (fun t => circularParameterShear t (Y z t) (D t)) r) z := by
  have hp := (ContinuousLinearMap.fst ℂ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt z hY
  have hm := (ContinuousLinearMap.snd ℂ (ℂ × ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivAt z hY
  have hdp := physicalJet_parameter νp z (fun lam t => (Y lam t).1)
    (D (Real.log r)).1 r hp
  have hdm := physicalJet_parameter νm z (fun lam t => (Y lam t).2)
    (D (Real.log r)).2 r hm
  apply (hdp.prodMk hdm).congr_deriv
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [spectralPhysicalPair, spectralPhysicalJet, circularParameterShear,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      sub_zero]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreePhysicalShear
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical outgoing parameter derivative has precisely the Jordan
source, including the logarithmic derivative of the radial power. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralPhysicalFreeShear_hasDerivAt (νp νm lam η : ℂ) (Y D : ℝ → E₄) (r : ℝ) (hr : 0 < r)
    (hY : HasDerivAt Y (circularLeadingField (Real.log r) (Y (Real.log r)) +
      circularBoundedField (νp - 2 * lam) (νm - 2 * lam) η 1 0
        (Y (Real.log r))) (Real.log r))
    (hD : HasDerivAt D (circularLeadingField (Real.log r) (D (Real.log r)) +
      circularBoundedField (νp - 2 * lam) (νm - 2 * lam) η 1 0
        (D (Real.log r)) + circularPointSlopeCLM νp νm lam (Y (Real.log r))) (Real.log r)) :
    let Z := fun t => circularParameterShear t (Y t) (D t)
    let V := spectralPhysicalPair (νp - 2 * lam) (νm - 2 * lam) Y r
    HasDerivAt (spectralPhysicalPair (νp - 2 * lam) (νm - 2 * lam) Z)
      (spectralPhysicalCircularField (νp - 2 * lam) (νm - 2 * lam) η 1 0 r
        (spectralPhysicalPair (νp - 2 * lam) (νm - 2 * lam) Z r) +
        ((0, -Complex.I * V.1.1), (0, Complex.I * V.2.1))) r := by
  have hs : circularPointSlopeCLM (νp - 2 * lam) (νm - 2 * lam) 0 (Y (Real.log r)) =
      circularPointSlopeCLM νp νm lam (Y (Real.log r)) := by
    change ((0, 4 * (Y (Real.log r)).1.2 +
        (4 * ((νp - 2 * lam) - 2 * 0) + 20) * (Y (Real.log r)).1.1),
      (0, 4 * (Y (Real.log r)).2.2 +
        (4 * ((νm - 2 * lam) - 2 * 0) + 20) * (Y (Real.log r)).2.1)) = _
    simp only [mul_zero, sub_zero]
    rfl
  have hd := circularParameterShear_hasDerivAt (νp - 2 * lam) (νm - 2 * lam) η 1 0 Y D (Real.log r) hY (by simpa only [hs] using hD)
  have hp := spectralPhysicalFreePair_source_hasDerivAt (νp - 2 * lam) (νm - 2 * lam) η _ r hr
    (-Complex.I * (Real.exp (2 * Real.log r) : ℂ) * (Y (Real.log r)).1.1)
    (Complex.I * (Real.exp (2 * Real.log r) : ℂ) * (Y (Real.log r)).2.1) hd
  apply hp.congr_deriv
  have he : Real.exp (2 * Real.log r) = r ^ 2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hr]
    ring
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  congr 1
  apply Prod.ext <;> apply Prod.ext
  · rfl
  · dsimp only [spectralPhysicalPair, spectralPhysicalJet]
    rw [he]
    push_cast
    field_simp
  · rfl
  · dsimp only [spectralPhysicalPair, spectralPhysicalJet]
    rw [he]
    push_cast
    field_simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreePhysicalParameter
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The certified free H columns have the actual forced physical parameter equation. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralFreeFirstPhysical_parameter_equation (ell : ℕ) (νp νm z : ℂ)
    (hq : -1 < (((ell : ℂ)-νp)/2+z).re) (r : ℝ) (hr : 0 < r)
    (hrt : max 0 (Real.log 4/2) < Real.log r) :
    let Y := fun lam => spectralFreeFirstColumn ell (((ell : ℂ)-νp)/2+lam)
    let V := fun lam => spectralPhysicalPair (νp-2*lam) (νm-2*lam) (Y lam)
    HasDerivAt (fun s => deriv (fun lam => V lam s) z)
      (spectralPhysicalCircularField (νp-2*z) (νm-2*z) ((ell*(ell+10) : ℕ) : ℂ) 1 0 r
        (deriv (fun lam => V lam r) z) +
        ((0,-Complex.I*(V z r).1.1),(0,Complex.I*(V z r).2.1))) r := by
  let Y := fun lam => spectralFreeFirstColumn ell (((ell : ℂ)-νp)/2+lam)
  let V := fun lam => spectralPhysicalPair (νp-2*lam) (νm-2*lam) (Y lam)
  let D := fun t => deriv (fun lam => Y lam t) z
  let W := spectralPhysicalPair (νp-2*z) (νm-2*z)
    (fun t => circularParameterShear t (Y z t) (D t))
  have hP := spectralFreeFirst_parameter_equation ell νp νm z hq
  have he (s : ℝ) (hs : max 0 (Real.log 4/2) ≤ Real.log s) :
      deriv (fun lam => V lam s) z = W s := by
    exact (spectralPhysicalPair_hasParameterDerivAt νp νm z Y D s
      (hP.1 (Real.log s) hs).differentiableAt.hasDerivAt).deriv
  have hparam : (ell : ℂ)-2*(((ell : ℂ)-νp)/2+z)=νp-2*z := by ring
  have hY := spectralFreeFirstColumn_hasDerivAt ell (((ell : ℂ)-νp)/2+z) (νm-2*z) hq (Real.log r)
  rw [hparam] at hY
  have hd := spectralPhysicalFreeShear_hasDerivAt νp νm z ((ell*(ell+10) : ℕ) : ℂ)
    (Y z) D r hr hY (hP.2 (Real.log r) hrt)
  have htime : (fun s => deriv (fun lam => V lam s) z) =ᶠ[𝓝 r] W := by
    filter_upwards [(Real.continuousAt_log hr.ne').eventually (lt_mem_nhds hrt)] with s hs
    exact he s hs.le
  have hh := hd.congr_of_eventuallyEq htime
  change HasDerivAt (fun s => deriv (fun lam => V lam s) z)
    (spectralPhysicalCircularField (νp-2*z) (νm-2*z) ((ell*(ell+10) : ℕ) : ℂ) 1 0 r
      (deriv (fun lam => V lam r) z) +
      ((0,-Complex.I*(V z r).1.1),(0,Complex.I*(V z r).2.1))) r
  rw [he r hrt.le]
  exact hh

theorem spectralFreeSecondPhysical_parameter_equation (ell : ℕ) (νp νm z : ℂ)
    (hq : -1 < (((ell : ℂ)-νm)/2+z).re) (r : ℝ) (hr : 0 < r)
    (hrt : max 0 (Real.log 4/2) < Real.log r) :
    let Y := fun lam => spectralFreeSecondColumn ell (((ell : ℂ)-νm)/2+lam)
    let V := fun lam => spectralPhysicalPair (νp-2*lam) (νm-2*lam) (Y lam)
    HasDerivAt (fun s => deriv (fun lam => V lam s) z)
      (spectralPhysicalCircularField (νp-2*z) (νm-2*z) ((ell*(ell+10) : ℕ) : ℂ) 1 0 r
        (deriv (fun lam => V lam r) z) +
        ((0,-Complex.I*(V z r).1.1),(0,Complex.I*(V z r).2.1))) r := by
  let Y := fun lam => spectralFreeSecondColumn ell (((ell : ℂ)-νm)/2+lam)
  let V := fun lam => spectralPhysicalPair (νp-2*lam) (νm-2*lam) (Y lam)
  let D := fun t => deriv (fun lam => Y lam t) z
  let W := spectralPhysicalPair (νp-2*z) (νm-2*z)
    (fun t => circularParameterShear t (Y z t) (D t))
  have hP := spectralFreeSecond_parameter_equation ell νp νm z hq
  have he (s : ℝ) (hs : max 0 (Real.log 4/2) ≤ Real.log s) :
      deriv (fun lam => V lam s) z = W s := by
    exact (spectralPhysicalPair_hasParameterDerivAt νp νm z Y D s
      (hP.1 (Real.log s) hs).differentiableAt.hasDerivAt).deriv
  have hparam : (ell : ℂ)-2*(((ell : ℂ)-νm)/2+z)=νm-2*z := by ring
  have hY := spectralFreeSecondColumn_hasDerivAt ell (((ell : ℂ)-νm)/2+z) (νp-2*z) hq (Real.log r)
  rw [hparam] at hY
  have hd := spectralPhysicalFreeShear_hasDerivAt νp νm z ((ell*(ell+10) : ℕ) : ℂ)
    (Y z) D r hr hY (hP.2 (Real.log r) hrt)
  have htime : (fun s => deriv (fun lam => V lam s) z) =ᶠ[𝓝 r] W := by
    filter_upwards [(Real.continuousAt_log hr.ne').eventually (lt_mem_nhds hrt)] with s hs
    exact he s hs.le
  have hh := hd.congr_of_eventuallyEq htime
  change HasDerivAt (fun s => deriv (fun lam => V lam s) z)
    (spectralPhysicalCircularField (νp-2*z) (νm-2*z) ((ell*(ell+10) : ℕ) : ℂ) 1 0 r
      (deriv (fun lam => V lam r) z) +
      ((0,-Complex.I*(V z r).1.1),(0,Complex.I*(V z r).2.1))) r
  rw [he r hrt.le]
  exact hh

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeBasisParameter
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic free H basis columns and their actual parameter-forced physical equations. -/

namespace DefocusingNLS

theorem spectralFreePositivePhysical_analyticAt (ell : ℕ) (b : ℝ) (z : ℂ)
    (hq : -1 < (spectralQ ell 1 b z).re) (r : ℝ)
    (hrt : max 0 (Real.log 4/2) ≤ Real.log r) :
    AnalyticAt ℂ (fun lam => spectralFreePositivePhysical ell b lam r) z := by
  have hP := spectralFreeFirst_parameter_equation ell (2*Complex.I*(b : ℂ))
    (-2*Complex.I*(b : ℂ)) z (by simpa only [spectralFreePositive_q] using hq)
  have hA := spectralPhysicalPair_analyticAt
    (fun lam => 2*Complex.I*(b : ℂ)-2*lam) (fun lam => -2*Complex.I*(b : ℂ)-2*lam)
    (fun lam => spectralFreeFirstColumn ell (((ell : ℂ)-(2*Complex.I*(b : ℂ)))/2+lam)) z r
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (hP.1 (Real.log r) hrt)
  simpa only [spectralFreePositive_q,spectralPhysicalPair_free_positive] using hA

theorem spectralFreePositivePhysical_parameter_hasDerivAt (ell : ℕ) (b : ℝ) (z : ℂ)
    (hq : -1 < (spectralQ ell 1 b z).re) (r : ℝ) (hr : 0 < r)
    (hrt : max 0 (Real.log 4/2) < Real.log r) :
    HasDerivAt (fun s => deriv (fun lam => spectralFreePositivePhysical ell b lam s) z)
      (spectralFreePhysicalPairField b z ((ell : ℂ)*((ell : ℂ)+10)) r
        (deriv (fun lam => spectralFreePositivePhysical ell b lam r) z) +
        ((0,-Complex.I*(spectralFreePositivePhysical ell b z r).1.1),
         (0,Complex.I*(spectralFreePositivePhysical ell b z r).2.1))) r := by
  have h := spectralFreeFirstPhysical_parameter_equation ell (2*Complex.I*(b : ℂ))
    (-2*Complex.I*(b : ℂ)) z (by simpa only [spectralFreePositive_q] using hq) r hr hrt
  dsimp only at h
  simpa only [spectralFreePositive_q,spectralPhysicalPair_free_positive,spectralPhysicalCircularField_free,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using h

theorem spectralFreeNegativePhysical_analyticAt (ell : ℕ) (b : ℝ) (z : ℂ)
    (hq : -1 < (spectralQ ell (-1) b z).re) (r : ℝ)
    (hrt : max 0 (Real.log 4/2) ≤ Real.log r) :
    AnalyticAt ℂ (fun lam => spectralFreeNegativePhysical ell b lam r) z := by
  have hP := spectralFreeSecond_parameter_equation ell (2*Complex.I*(b : ℂ))
    (-2*Complex.I*(b : ℂ)) z (by simpa only [spectralFreeNegative_q] using hq)
  have hA := spectralPhysicalPair_analyticAt
    (fun lam => 2*Complex.I*(b : ℂ)-2*lam) (fun lam => -2*Complex.I*(b : ℂ)-2*lam)
    (fun lam => spectralFreeSecondColumn ell (((ell : ℂ)-(-2*Complex.I*(b : ℂ)))/2+lam)) z r
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (hP.1 (Real.log r) hrt)
  simpa only [spectralFreeNegative_q,spectralPhysicalPair_free_negative] using hA

theorem spectralFreeNegativePhysical_parameter_hasDerivAt (ell : ℕ) (b : ℝ) (z : ℂ)
    (hq : -1 < (spectralQ ell (-1) b z).re) (r : ℝ) (hr : 0 < r)
    (hrt : max 0 (Real.log 4/2) < Real.log r) :
    HasDerivAt (fun s => deriv (fun lam => spectralFreeNegativePhysical ell b lam s) z)
      (spectralFreePhysicalPairField b z ((ell : ℂ)*((ell : ℂ)+10)) r
        (deriv (fun lam => spectralFreeNegativePhysical ell b lam r) z) +
        ((0,-Complex.I*(spectralFreeNegativePhysical ell b z r).1.1),
         (0,Complex.I*(spectralFreeNegativePhysical ell b z r).2.1))) r := by
  have h := spectralFreeSecondPhysical_parameter_equation ell (2*Complex.I*(b : ℂ))
    (-2*Complex.I*(b : ℂ)) z (by simpa only [spectralFreeNegative_q] using hq) r hr hrt
  dsimp only at h
  simpa only [spectralFreeNegative_q,spectralPhysicalPair_free_negative,spectralPhysicalCircularField_free,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeBoundaryMultiplicity
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Passing from the H matching determinant to the physical core boundary
preserves analytic vanishing order. The normalization factor is entire and
nonzero, including at the symmetry roots. -/

open Filter Topology
namespace DefocusingNLS

private theorem conjugate_core_factor (ell : ℕ) (q : ℂ) (r : ℝ) :
    star (Complex.exp (((ell : ℂ)-2*star q)*(Real.log r : ℂ))*
      (radialFreeSlowArgument (Real.log r))^(star q)) =
    Complex.exp (((ell : ℂ)-2*q)*(Real.log r : ℂ))*
      Complex.exp (star (Complex.log (radialFreeSlowArgument (Real.log r)))*q) := by
  rw [Complex.cpow_def_of_ne_zero (radialFreeSlowArgument_ne_zero _) ]
  simp only [star_mul,Complex.star_def,← Complex.exp_conj,map_mul,map_sub,
    Complex.conj_natCast,Complex.conj_ofNat,Complex.conj_conj,Complex.conj_ofReal]
  ring

theorem spectralFreeCoreDeterminant_factor (ell : ℕ) (b r : ℝ) (z : ℂ)
    (hr : 0 < r) (hz : -(1/32 : ℝ)≤z.re) :
    spectralFreeCoreDeterminant ell b r z =
      spectralFreeCoreFactor ell b r z*spectralSlowDeterminant ell b (r^2/4) z := by
  have hq (h : ℝ) : -1<(spectralQ ell h b z).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  obtain ⟨_,hp⟩ := spectralFreeAngularPhysical_eq_boundaryColumn ell
    (spectralQ ell 1 b z) (hq 1) r
  obtain ⟨_,hm⟩ := spectralFreeSecondPhysical_eq_boundaryColumn ell
    (spectralQ ell (-1) b z) (hq (-1)) r
  unfold spectralFreeCoreDeterminant
  rw [spectralFreePositivePhysical,spectralFreeNegativePhysical_eq,hp,hm,
    spectralFreeCoreBoundary_determinant,conjugate_core_factor]
  rw [Complex.cpow_def_of_ne_zero (radialFreeSlowArgument_ne_zero _)]
  simp only [spectralFreeCoreFactor,spectralSlowDeterminant,
    radialFreeSlowArgument_log r hr,neg_mul,neg_neg]

theorem spectralFreeCoreFactor_analytic_ne_zero (ell : ℕ) (b r : ℝ) (z : ℂ)
    (hr : 0 < r) :
    AnalyticAt ℂ (spectralFreeCoreFactor ell b r) z ∧
      spectralFreeCoreFactor ell b r z≠0 := by
  have hp := analyticAt_spectralQ ell 1 b z
  have hm := analyticAt_spectralQ ell (-1) b z
  dsimp only [spectralFreeCoreFactor]
  constructor
  · exact ((analyticAt_const.mul
      (((analyticAt_const.sub (analyticAt_const.mul hp)).mul analyticAt_const).cexp.mul
        (analyticAt_const.mul hp).cexp)).mul
      (((analyticAt_const.sub (analyticAt_const.mul hm)).mul analyticAt_const).cexp.mul
        (analyticAt_const.mul hm).cexp)).div_const
  · exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (radialFreeSlowArgument_ne_zero _))
        (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)))
        (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)))
      (Complex.ofReal_ne_zero.mpr hr.ne')

theorem spectralFreeCoreDeterminant_order (ell : ℕ) (b r : ℝ) (z : ℂ)
    (hr : 0 < r) (hz : -(1/32 : ℝ)<z.re) :
    analyticOrderAt (spectralFreeCoreDeterminant ell b r) z =
      analyticOrderAt (spectralSlowDeterminant ell b (r^2/4)) z := by
  have he : spectralFreeCoreDeterminant ell b r =ᶠ[𝓝 z]
      spectralFreeCoreFactor ell b r*spectralSlowDeterminant ell b (r^2/4) := by
    have hn := Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds hz)
    filter_upwards [hn] with w hw
    exact spectralFreeCoreDeterminant_factor ell b r w hr hw.le
  obtain ⟨ha,hne⟩ := spectralFreeCoreFactor_analytic_ne_zero ell b r z hr
  have hZ : r^2/4≠0 := div_ne_zero (pow_ne_zero 2 hr.ne') (by norm_num)
  rw [analyticOrderAt_congr he,analyticOrderAt_mul ha
    (analyticAt_spectralSlowDeterminant ell b (r^2/4) z hZ hz.le),
    ha.analyticOrderAt_eq_zero.mpr hne,zero_add]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeRadiusLog
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace DefocusingNLS

theorem spectralFreeRadius_log (r : ℝ) (hr : 3 ≤ r) :
    max 0 (Real.log 4/2) < Real.log r := by
  have h1 : 1 < r := by linarith
  have h2 : 2 < r := by linarith
  apply max_lt (Real.log_pos h1)
  have he : Real.log (4 : ℝ)/2 = Real.log 2 := by
    rw [show (4 : ℝ)=2^2 by norm_num,Real.log_pow]
    ring
  rw [he]
  exact Real.log_lt_log (by norm_num) h2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralKernelCoefficientLine
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The free boundary conditions have at most one independent coefficient
vector. Nonvanishing is proved for the actual normalized H column. -/

namespace DefocusingNLS

theorem spectralFreePositivePhysical_core_ne_zero (ell : ℕ) (b r : ℝ)
    (z : ℂ) (hr : 0 < r) (hz : -(1/32 : ℝ) ≤ z.re) :
    spectralFreeCoreBoundary ell r (spectralFreePositivePhysical ell b z r) ≠ 0 := by
  let q := spectralQ ell 1 b z
  let x := radialFreeSlowArgument (Real.log r)
  let a := Complex.exp (((ell : ℂ) - 2 * q) * (Real.log r : ℂ)) * x ^ q
  let u := slowBoundaryColumn q (ell + 6) (-x)
  have hq : -1 < q.re := by
    dsimp only [q]
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  obtain ⟨ha, he⟩ := spectralFreeAngularPhysical_eq_boundaryColumn ell q hq r
  change a ≠ 0 at ha
  have hx : x ≠ 0 := radialFreeSlowArgument_ne_zero _
  have hxim : x.im ≠ 0 := by
    intro h
    exact hx (Complex.ext (radialFreeSlowArgument_re _) h)
  have hu : u ≠ 0 := slowBoundaryColumn_ne_zero q (ell + 6) (-x) hq
    (by simp only [Complex.neg_re, x, radialFreeSlowArgument_re, neg_zero])
    (by simpa only [Complex.neg_im, neg_ne_zero] using hxim)
  intro hzero
  have h0 := congrFun hzero 0
  have h1 := congrFun hzero 1
  simp only [spectralFreeCoreBoundary, spectralFreePositivePhysical,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_zero, Prod.snd_zero,
    Pi.zero_apply, add_zero, sub_zero] at h0 h1
  change (spectralPhysicalJet ((ell : ℂ) - 2 * q) (spectralFreeSlowJet q (ell + 6)) r).1 = 0 at h0
  change (spectralPhysicalJet ((ell : ℂ) - 2 * q) (spectralFreeSlowJet q (ell + 6)) r).2 -
    (ell : ℂ) / (r : ℂ) *
      (spectralPhysicalJet ((ell : ℂ) - 2 * q) (spectralFreeSlowJet q (ell + 6)) r).1 = 0 at h1
  rw [he] at h0 h1
  change a * u 0 = 0 at h0
  change a / (r : ℂ) * ((ell : ℂ) * u 0 - 2 * x * u 1) -
    (ell : ℂ) / (r : ℂ) * (a * u 0) = 0 at h1
  have hu0 : u 0 = 0 := (mul_eq_zero.mp h0).resolve_left ha
  have hu1 : u 1 = 0 := by
    rw [hu0] at h1
    simp only [mul_zero, zero_sub, sub_zero, mul_neg, neg_eq_zero] at h1
    have hfac : a / (r : ℂ) * (2 * x) ≠ 0 :=
      mul_ne_zero (div_ne_zero ha (Complex.ofReal_ne_zero.mpr hr.ne'))
        (mul_ne_zero (by norm_num) hx)
    exact (mul_eq_zero.mp (by simpa only [mul_assoc] using h1)).resolve_left hfac
  apply hu
  funext j
  fin_cases j
  · exact hu0
  · exact hu1

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreePhysicalSymmetryNoChain
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A simple determinant zero excludes chains of the physical H columns
at every symmetry root, assuming the rectangle form of Rouché's theorem. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialFreePhysical_symmetry_no_chain (hR : RectangleRouche) (w : RadialShootingDisk)
    (hw : diskProfile w=0) (ell : ℕ) (lam : ℂ)
    (hs : (ell=0 ∧ (lam=0 ∨ lam=1)) ∨ (ell=1 ∧ lam=1/2)) :
    let r := radialShootingR w
    let b := radialShootingB w
    let U := fun z => spectralFreeCoreBoundary ell r (spectralFreePositivePhysical ell b z r)
    let V := fun z => spectralFreeCoreBoundary ell r (spectralFreeNegativePhysical ell b z r)
    ∀ a b A B : ℂ, (a≠0 ∨ b≠0) → a • U lam+b • V lam=0 →
      A • U lam+B • V lam+a • deriv U lam+b • deriv V lam≠0 := by
  let r := radialShootingR w
  let b := radialShootingB w
  let U := fun z => spectralFreeCoreBoundary ell r (spectralFreePositivePhysical ell b z r)
  let V := fun z => spectralFreeCoreBoundary ell r (spectralFreeNegativePhysical ell b z r)
  have hgeom : 3 ≤ r := (radialShooting_geometry w).2.1
  have hr : 0 < r := by linarith
  have hlog := spectralFreeRadius_log r hgeom
  have hhalf : -(1/32 : ℝ)<lam.re := by
    rcases hs with ⟨_,rfl | rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  have hq (h : ℝ) : -1 < (spectralQ ell h b lam).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have hU : AnalyticAt ℂ U lam := spectralFreeCoreBoundary_analyticAt ell r _ lam
    (spectralFreePositivePhysical_analyticAt ell b lam (hq 1) r hlog.le)
  have hV : AnalyticAt ℂ V lam := spectralFreeCoreBoundary_analyticAt ell r _ lam
    (spectralFreeNegativePhysical_analyticAt ell b lam (hq (-1)) r hlog.le)
  have hu : U lam ≠ 0 := spectralFreePositivePhysical_core_ne_zero ell b r lam hr hhalf.le
  have horder : analyticOrderAt (fun z => matchingColumnDeterminant (U z) (V z)) lam=1 := by
    change analyticOrderAt (spectralFreeCoreDeterminant ell b r) lam=1
    rw [spectralFreeCoreDeterminant_order ell b r lam hr hhalf]
    simpa only [ite_eq_left hs] using radialFree_spectral_order hR w hw ell lam hhalf.le
  exact matchingColumn_simple_zero_no_chain U V lam hU hV hu horder

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeChainDifference
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Subtracting an outgoing parameter derivative removes the physical chain source. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFreeChain_difference (b ζ η a c : ℂ)
    (U₀ U₁ P N DP DN : ℝ → E₄) (r : ℝ)
    (hU₀ : U₀ r = a • P r + c • N r)
    (hU₁ : HasDerivAt U₁ (spectralFreePhysicalPairField b ζ η r (U₁ r) +
      spectralFreeChainSource (U₀ r)) r)
    (hDP : HasDerivAt DP (spectralFreePhysicalPairField b ζ η r (DP r) +
      spectralFreeChainSource (P r)) r)
    (hDN : HasDerivAt DN (spectralFreePhysicalPairField b ζ η r (DN r) +
      spectralFreeChainSource (N r)) r) :
    HasDerivAt (fun s => U₁ s - (a • DP s + c • DN s))
      (spectralFreePhysicalPairField b ζ η r (U₁ r - (a • DP r + c • DN r))) r := by
  apply (hU₁.sub ((hDP.const_smul a).add (hDN.const_smul c))).congr_deriv
  rw [hU₀]
  apply Prod.ext <;> apply Prod.ext
  all_goals
    simp only [spectralFreePhysicalPairField,spectralFreePhysicalField,spectralFreeChainSource,
      Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinMatrix
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing Robin operator obtained from two value/derivative columns.
Only the nonzero value determinant is needed for the local construction. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralTwoColumns_apply (u v z : ℂ × ℂ) :
    spectralTwoColumns u v z=z.1 • u+z.2 • v := rfl

theorem spectralValueInverse_apply_columns (u v z : ℂ × ℂ)
    (h : spectralValueDet u v ≠ 0) :
    spectralValueInverse u v (spectralTwoColumns u v z)=z := by
  rcases u with ⟨a,c⟩
  rcases v with ⟨b,d⟩
  rcases z with ⟨x,y⟩
  change a*d-c*b ≠ 0 at h
  apply Prod.ext
  · change (a*d-c*b)⁻¹*((x*a+y*b)*d+(x*c+y*d)*(-b))=x
    field_simp [h]
    ring
  · change (a*d-c*b)⁻¹*((x*a+y*b)*(-c)+(x*c+y*d)*a)=y
    field_simp [h]
    ring

theorem spectralRobinOperator_columns (u v du dv z : ℂ × ℂ)
    (h : spectralValueDet u v ≠ 0) :
    spectralRobinOperator u v du dv (spectralTwoColumns u v z)=spectralTwoColumns du dv z := by
  rw [spectralRobinOperator,ContinuousLinearMap.comp_apply,spectralValueInverse_apply_columns u v z h]

theorem spectralTwoColumns_analyticAt (u v : ℂ → ℂ × ℂ) (z : ℂ)
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w => spectralTwoColumns (u w) (v w)) z := by
  exact (((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)
    (ContinuousLinearMap.fst ℂ ℂ ℂ)).analyticAt (u z)).comp hu).add
    (((ContinuousLinearMap.smulRightL ℂ (ℂ × ℂ) (ℂ × ℂ)
      (ContinuousLinearMap.snd ℂ ℂ ℂ)).analyticAt (v z)).comp hv)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinRegularity
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Continuity and holomorphy of the exact outgoing Robin matrix, on the
open set where the value columns are invertible. -/

open Filter Topology
namespace DefocusingNLS

theorem spectralValueInverse_analyticAt (u v : ℂ → ℂ × ℂ) (z : ℂ)
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z)
    (h : spectralValueDet (u z) (v z) ≠ 0) :
    AnalyticAt ℂ (fun w => spectralValueInverse (u w) (v w)) z := by
  have hu₁ : AnalyticAt ℂ (fun w => (u w).1) z :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (u z)).comp hu
  have hu₂ : AnalyticAt ℂ (fun w => (u w).2) z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (u z)).comp hu
  have hv₁ : AnalyticAt ℂ (fun w => (v w).1) z :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (v z)).comp hv
  have hv₂ : AnalyticAt ℂ (fun w => (v w).2) z :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (v z)).comp hv
  have hd : AnalyticAt ℂ (fun w => spectralValueDet (u w) (v w)) z :=
    (hu₁.mul hv₂).sub (hu₂.mul hv₁)
  have hc := spectralTwoColumns_analyticAt
    (fun w => ((v w).2,-(u w).2)) (fun w => (-(v w).1,(u w).1)) z
    (hv₂.prod hu₂.neg) (hv₁.neg.prod hu₁)
  exact (hd.inv h).smul hc

theorem spectralRobinOperator_analyticAt (u v du dv : ℂ → ℂ × ℂ) (z : ℂ)
    (hu : AnalyticAt ℂ u z) (hv : AnalyticAt ℂ v z)
    (hdu : AnalyticAt ℂ du z) (hdv : AnalyticAt ℂ dv z)
    (h : spectralValueDet (u z) (v z) ≠ 0) :
    AnalyticAt ℂ (fun w => spectralRobinOperator (u w) (v w) (du w) (dv w)) z := by
  have hc := spectralTwoColumns_analyticAt du dv z hdu hdv
  have hi := spectralValueInverse_analyticAt u v z hu hv h
  exact ((ContinuousLinearMap.compL ℂ (ℂ × ℂ) (ℂ × ℂ) (ℂ × ℂ)).analyticAt_bilinear _).comp
    (hc.prod hi)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinPlane
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The Robin condition is precisely the two-column outgoing plane whenever
the value columns are invertible. -/

namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralTwoColumns_apply_inverse (u v z : ℂ × ℂ)
    (h : spectralValueDet u v ≠ 0) :
    spectralTwoColumns u v (spectralValueInverse u v z)=z := by
  rcases u with ⟨a,c⟩
  rcases v with ⟨b,d⟩
  rcases z with ⟨x,y⟩
  change a*d-c*b ≠ 0 at h
  apply Prod.ext
  · change ((a*d-c*b)⁻¹*(x*d+y*(-b)))*a+((a*d-c*b)⁻¹*(x*(-c)+y*a))*b=x
    field_simp [h]
    ring
  · change ((a*d-c*b)⁻¹*(x*d+y*(-b)))*c+((a*d-c*b)⁻¹*(x*(-c)+y*a))*d=y
    field_simp [h]
    ring

theorem spectralJetRobin_plane (U V W : E₄)
    (h : spectralValueDet (spectralPhysicalValueMap U) (spectralPhysicalValueMap V) ≠ 0) :
    spectralPhysicalDerivativeMap W=spectralJetRobin U V (spectralPhysicalValueMap W) ↔
      ∃ c : ℂ × ℂ, W=c.1 • U+c.2 • V := by
  constructor
  · intro hW
    let c := spectralValueInverse (spectralPhysicalValueMap U) (spectralPhysicalValueMap V)
      (spectralPhysicalValueMap W)
    have hv : spectralPhysicalValueMap (c.1 • U+c.2 • V)=spectralPhysicalValueMap W := by
      rw [map_add,map_smul,map_smul]
      exact spectralTwoColumns_apply_inverse _ _ _ h
    have hd : spectralPhysicalDerivativeMap (c.1 • U+c.2 • V)=spectralPhysicalDerivativeMap W := by
      rw [map_add,map_smul,map_smul,hW]
      rfl
    change ((c.1 • U+c.2 • V).1.1,(c.1 • U+c.2 • V).2.1)=(W.1.1,W.2.1) at hv
    change ((c.1 • U+c.2 • V).1.2,(c.1 • U+c.2 • V).2.2)=(W.1.2,W.2.2) at hd
    have h11 := congrArg (fun x : ℂ × ℂ => x.1) hv.symm
    have h12 := congrArg (fun x : ℂ × ℂ => x.1) hd.symm
    have h21 := congrArg (fun x : ℂ × ℂ => x.2) hv.symm
    have h22 := congrArg (fun x : ℂ × ℂ => x.2) hd.symm
    exact ⟨c,Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)⟩
  · rintro ⟨c,rfl⟩
    change spectralPhysicalDerivativeMap (c.1 • U+c.2 • V)=
      spectralRobinOperator (spectralPhysicalValueMap U) (spectralPhysicalValueMap V)
        (spectralPhysicalDerivativeMap U) (spectralPhysicalDerivativeMap V)
        (spectralPhysicalValueMap (c.1 • U+c.2 • V))
    convert (spectralRobinOperator_columns (spectralPhysicalValueMap U)
      (spectralPhysicalValueMap V) (spectralPhysicalDerivativeMap U)
      (spectralPhysicalDerivativeMap V) c h).symm using 1 <;>
      simp only [spectralTwoColumns_apply,map_add,map_smul]

theorem spectralJetRobin_analyticAt (U V : ℂ → E₄) (z : ℂ)
    (hU : AnalyticAt ℂ U z) (hV : AnalyticAt ℂ V z)
    (h : spectralValueDet (spectralPhysicalValueMap (U z)) (spectralPhysicalValueMap (V z)) ≠ 0) :
    AnalyticAt ℂ (fun w => spectralJetRobin (U w) (V w)) z := by
  exact spectralRobinOperator_analyticAt _ _ _ _ z
    ((spectralPhysicalValueMap.analyticAt _).comp hU)
    ((spectralPhysicalValueMap.analyticAt _).comp hV)
    ((spectralPhysicalDerivativeMap.analyticAt _).comp hU)
    ((spectralPhysicalDerivativeMap.analyticAt _).comp hV) h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeRobinPropagation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Propagation of the outer outgoing Robin plane through the free radial equation. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFreePhysicalPairField_smul (b ζ η : ℂ) (r : ℝ) (c : ℂ) (X : E₄) :
    spectralFreePhysicalPairField b ζ η r (c • X)=c • spectralFreePhysicalPairField b ζ η r X := by
  apply Prod.ext <;> apply Prod.ext
  · rfl
  · change -(11/(r : ℂ)+1*Complex.I*(r : ℂ)/2)*(c*X.1.2)-
        (b+1*Complex.I*ζ-η/(r : ℂ)^2)*(c*X.1.1)=
      c*(-(11/(r : ℂ)+1*Complex.I*(r : ℂ)/2)*X.1.2-
        (b+1*Complex.I*ζ-η/(r : ℂ)^2)*X.1.1)
    ring
  · rfl
  · change -(11/(r : ℂ)+(-1)*Complex.I*(r : ℂ)/2)*(c*X.2.2)-
        (b+(-1)*Complex.I*ζ-η/(r : ℂ)^2)*(c*X.2.1)=
      c*(-(11/(r : ℂ)+(-1)*Complex.I*(r : ℂ)/2)*X.2.2-
        (b+(-1)*Complex.I*ζ-η/(r : ℂ)^2)*X.2.1)
    ring

theorem spectralFreePhysicalPairField_add (b ζ η : ℂ) (r : ℝ) (X Y : E₄) :
    spectralFreePhysicalPairField b ζ η r (X+Y)=
      spectralFreePhysicalPairField b ζ η r X+spectralFreePhysicalPairField b ζ η r Y := by
  apply Prod.ext <;> apply Prod.ext <;>
    simp only [spectralFreePhysicalPairField,spectralFreePhysicalField,Prod.fst_add,Prod.snd_add] <;> ring

theorem spectralFreeCombination_hasDerivAt (b ζ η : ℂ) (P N : ℝ → E₄)
    (a c : ℂ) (r : ℝ)
    (hP : HasDerivAt P (spectralFreePhysicalPairField b ζ η r (P r)) r)
    (hN : HasDerivAt N (spectralFreePhysicalPairField b ζ η r (N r)) r) :
    HasDerivAt (fun s => a • P s+c • N s)
      (spectralFreePhysicalPairField b ζ η r (a • P r+c • N r)) r := by
  have hd : HasDerivAt (fun s => a • P s+c • N s)
      (a • spectralFreePhysicalPairField b ζ η r (P r)+
        c • spectralFreePhysicalPairField b ζ η r (N r)) r :=
    (hP.const_smul a).add (hN.const_smul c)
  apply hd.congr_deriv
  rw [spectralFreePhysicalPairField_add,spectralFreePhysicalPairField_smul,spectralFreePhysicalPairField_smul]

theorem spectralFreeCoreBoundary_linear (ell : ℕ) (r : ℝ) (a b : ℂ) (X Y : E₄) :
    spectralFreeCoreBoundary ell r (a • X+b • Y)=
      a • spectralFreeCoreBoundary ell r X+b • spectralFreeCoreBoundary ell r Y := by
  funext j
  fin_cases j <;>
    simp [spectralFreeCoreBoundary,smul_eq_mul] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFreeChainCore
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A forced free solution differs from its outgoing parameter correction by
an ordinary homogeneous solution. -/

open Set
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralFreeChain_core_coefficients (β lam η : ℂ) (L R : ℝ)
    (hL : 0 < L) (hR : L < R) (a b : ℂ)
    (U₀ U₁ P N DP DN : ℝ → E₄) (C : E₄ →L[ℂ] (Fin 2 → ℂ))
    (hU₀ : ∀ r ∈ Icc L R, U₀ r = a • P r + b • N r)
    (hC₀ : C (U₀ L)=0) (hC₁ : C (U₁ L)=0)
    (hcont : ContinuousOn U₁ (Icc L R))
    (hD : ∀ r ∈ Ioo L R, HasDerivAt U₁
      (spectralFreePhysicalPairField β lam η r (U₁ r)+spectralFreeChainSource (U₀ r)) r)
    (hP : ∀ r ∈ Icc L R, HasDerivAt P (spectralFreePhysicalPairField β lam η r (P r)) r)
    (hN : ∀ r ∈ Icc L R, HasDerivAt N (spectralFreePhysicalPairField β lam η r (N r)) r)
    (hDP : ∀ r ∈ Icc L R, HasDerivAt DP
      (spectralFreePhysicalPairField β lam η r (DP r)+spectralFreeChainSource (P r)) r)
    (hDN : ∀ r ∈ Icc L R, HasDerivAt DN
      (spectralFreePhysicalPairField β lam η r (DN r)+spectralFreeChainSource (N r)) r)
    (c : ℂ × ℂ) (hc : U₁ R = a • DP R+b • DN R+(c.1 • P R+c.2 • N R)) :
    a • C (P L)+b • C (N L)=0 ∧
      c.1 • C (P L)+c.2 • C (N L)+a • C (DP L)+b • C (DN L)=0 := by
  have hPc : ContinuousOn P (Icc L R) := fun r hr => (hP r hr).continuousAt.continuousWithinAt
  have hNc : ContinuousOn N (Icc L R) := fun r hr => (hN r hr).continuousAt.continuousWithinAt
  have hDPc : ContinuousOn DP (Icc L R) := fun r hr => (hDP r hr).continuousAt.continuousWithinAt
  have hDNc : ContinuousOn DN (Icc L R) := fun r hr => (hDN r hr).continuousAt.continuousWithinAt
  let Z := fun r => U₁ r - (a • DP r + b • DN r)
  let W := fun r => c.1 • P r + c.2 • N r
  have hZc : ContinuousOn Z (Icc L R) := hcont.sub
    ((hDPc.const_smul a).add (hDNc.const_smul b))
  have hWc : ContinuousOn W (Icc L R) :=
    (hPc.const_smul c.1).add (hNc.const_smul c.2)
  have hZd (r : ℝ) (hr : r ∈ Ioo L R) : HasDerivAt Z
      (spectralFreePhysicalPairField β lam η r (Z r)) r :=
    spectralFreeChain_difference β lam _ a b U₀ U₁ P N DP DN r
      (hU₀ r (Ioo_subset_Icc_self hr)) (hD r hr) (hDP r (Ioo_subset_Icc_self hr)) (hDN r (Ioo_subset_Icc_self hr))
  have hWd (r : ℝ) (hr : r ∈ Ioo L R) : HasDerivAt W
      (spectralFreePhysicalPairField β lam η r (W r)) r :=
    spectralFreeCombination_hasDerivAt β lam η P N c.1 c.2 r
      (hP r (Ioo_subset_Icc_self hr)) (hN r (Ioo_subset_Icc_self hr))
  have hZR : Z R = W R := by
    change U₁ R - (a • DP R + b • DN R) = W R
    change U₁ R = a • DP R + b • DN R + W R at hc
    rw [hc]
    abel
  have he := spectralFree_eq_on_annulus β lam η Z W L R hL hR
    hZc hWc hZd hWd hZR
  have hLL : L ∈ Icc L R := ⟨le_rfl,hR.le⟩
  have hC₀' := hC₀
  have hC₁' := hC₁
  have hbase : a • C (P L) + b • C (N L)=0 := by
    rw [hU₀ L hLL,map_add,map_smul,map_smul] at hC₀'
    exact hC₀'
  have hchain := congrArg C (he hLL)
  change C (U₁ L - (a • DP L + b • DN L)) = C (c.1 • P L + c.2 • N L) at hchain
  simp only [map_sub,map_add,map_smul,hC₁'] at hchain
  have hzero : c.1 • C (P L) + c.2 • C (N L) + a • C (DP L) + b • C (DN L)=0 := by
    ext j
    have hj := congrFun hchain j
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hj ⊢
    linear_combination -hj
  exact ⟨hbase,hzero⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The derivative of an outgoing plane has exactly the differentiated Robin data. -/

open Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralRobin_parameter_column (U : ℂ → E₄)
    (M : ℂ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)) (D : E₄) (M' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z : ℂ)
    (hU : HasDerivAt U D z) (hM : HasDerivAt M M' z)
    (he : ∀ᶠ lam in 𝓝 z, spectralPhysicalDerivativeMap (U lam) = M lam (spectralPhysicalValueMap (U lam))) :
    spectralPhysicalDerivativeMap D = M z (spectralPhysicalValueMap D) + M' (spectralPhysicalValueMap (U z)) := by
  have hl := spectralPhysicalDerivativeMap.hasFDerivAt.comp_hasDerivAt z hU
  have hr := hM.clm_apply (spectralPhysicalValueMap.hasFDerivAt.comp_hasDerivAt z hU)
  have he' : (spectralPhysicalDerivativeMap ∘ U) =ᶠ[𝓝 z]
      (fun lam => M lam (spectralPhysicalValueMap (U lam))) := he
  have hh := hl.unique (hr.congr_of_eventuallyEq he')
  simpa only [Function.comp_def,add_comm] using hh

theorem spectralJetRobin_chain_plane (U V DU DV W₀ W : E₄) (a b : ℂ)
    (M' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hdet : spectralValueDet (spectralPhysicalValueMap U) (spectralPhysicalValueMap V) ≠ 0)
    (hW₀ : W₀ = a • U + b • V)
    (hDU : spectralPhysicalDerivativeMap DU = spectralJetRobin U V (spectralPhysicalValueMap DU) +
      M' (spectralPhysicalValueMap U))
    (hDV : spectralPhysicalDerivativeMap DV = spectralJetRobin U V (spectralPhysicalValueMap DV) +
      M' (spectralPhysicalValueMap V))
    (hW : spectralPhysicalDerivativeMap W = spectralJetRobin U V (spectralPhysicalValueMap W) +
      M' (spectralPhysicalValueMap W₀)) :
    ∃ c : ℂ × ℂ, W = a • DU + b • DV + (c.1 • U + c.2 • V) := by
  have he : spectralPhysicalDerivativeMap (W - (a • DU + b • DV)) =
      spectralJetRobin U V (spectralPhysicalValueMap (W - (a • DU + b • DV))) := by
    rw [map_sub,map_add,map_smul,map_smul,hW,hDU,hDV,hW₀]
    simp only [map_sub,map_add,map_smul,smul_add]
    abel
  obtain ⟨c,hc⟩ := (spectralJetRobin_plane U V (W - (a • DU + b • DV)) hdet).mp he
  refine ⟨c,?_⟩
  have hh := sub_eq_iff_eq_add.mp hc
  calc
    W = (c.1 • U + c.2 • V) + (a • DU + b • DV) := hh
    _ = _ := add_comm _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRobinColumnDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Analytic outgoing columns satisfy the derivative of their exact Robin plane. -/

open Filter Topology
namespace DefocusingNLS
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem spectralJetRobin_column_derivatives (U V : ℂ → E₄) (z : ℂ)
    (hU : AnalyticAt ℂ U z) (hV : AnalyticAt ℂ V z)
    (hdet : spectralValueDet (spectralPhysicalValueMap (U z)) (spectralPhysicalValueMap (V z)) ≠ 0) :
    let M := fun lam => spectralJetRobin (U lam) (V lam)
    spectralPhysicalDerivativeMap (deriv U z) = M z (spectralPhysicalValueMap (deriv U z)) +
      deriv M z (spectralPhysicalValueMap (U z)) ∧
    spectralPhysicalDerivativeMap (deriv V z) = M z (spectralPhysicalValueMap (deriv V z)) +
      deriv M z (spectralPhysicalValueMap (V z)) := by
  let M := fun lam => spectralJetRobin (U lam) (V lam)
  have hM : HasDerivAt M (deriv M z) z := (spectralJetRobin_analyticAt U V z hU hV hdet).differentiableAt.hasDerivAt
  have hu := spectralPhysicalValueMap.continuous.continuousAt.comp hU.continuousAt
  have hv := spectralPhysicalValueMap.continuous.continuousAt.comp hV.continuousAt
  have hc : ContinuousAt (fun lam => spectralValueDet (spectralPhysicalValueMap (U lam))
      (spectralPhysicalValueMap (V lam))) z := (hu.fst.mul hv.snd).sub (hu.snd.mul hv.fst)
  have hn := hc.eventually (eventually_ne_nhds hdet)
  constructor
  · apply spectralRobin_parameter_column U M _ _ z hU.differentiableAt.hasDerivAt hM
    filter_upwards [hn] with lam hlam
    apply (spectralJetRobin_plane (U lam) (V lam) (U lam) hlam).mpr
    exact ⟨(1,0),by simp⟩
  · apply spectralRobin_parameter_column V M _ _ z hV.differentiableAt.hasDerivAt hM
    filter_upwards [hn] with lam hlam
    apply (spectralJetRobin_plane (U lam) (V lam) (V lam) hlam).mpr
    exact ⟨(0,1),by simp⟩

theorem spectralJetRobin_derivative_plane (U V : ℂ → E₄) (z : ℂ)
    (hU : AnalyticAt ℂ U z) (hV : AnalyticAt ℂ V z)
    (hdet : spectralValueDet (spectralPhysicalValueMap (U z)) (spectralPhysicalValueMap (V z)) ≠ 0)
    (a b : ℂ) (W₀ W : E₄) (hW₀ : W₀ = a • U z + b • V z)
    (hW : spectralPhysicalDerivativeMap W = spectralJetRobin (U z) (V z) (spectralPhysicalValueMap W) +
      deriv (fun lam => spectralJetRobin (U lam) (V lam)) z (spectralPhysicalValueMap W₀)) :
    ∃ c : ℂ × ℂ, W = a • deriv U z + b • deriv V z + (c.1 • U z + c.2 • V z) := by
  obtain ⟨hu,hv⟩ := spectralJetRobin_column_derivatives U V z hU hV hdet
  exact spectralJetRobin_chain_plane (U z) (V z) (deriv U z) (deriv V z) W₀ W a b _ hdet hW₀ hu hv hW

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_FreePhysicalGeneralizedExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The physical free boundary problem has no first generalized eigenvector
at a symmetry root, assuming the rectangle form of Rouché's theorem. -/

open Set
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

theorem radialFreePhysical_generalized_exclusion (hRou : RectangleRouche) (w : RadialShootingDisk)
    (hw : diskProfile w=0) (ell : ℕ) (lam : ℂ)
    (hs : (ell=0 ∧ (lam=0 ∨ lam=1)) ∨ (ell=1 ∧ lam=1/2))
    (R : ℝ) (hR : radialShootingR w < R) (a b : ℂ) (hab : a ≠ 0 ∨ b ≠ 0)
    (U₀ U₁ : ℝ → E₄)
    (hU₀ : ∀ r ∈ Icc (radialShootingR w) R,
      U₀ r = a • spectralFreePositivePhysical ell (radialShootingB w) lam r +
        b • spectralFreeNegativePhysical ell (radialShootingB w) lam r)
    (hC₀ : spectralFreeCoreBoundary ell (radialShootingR w) (U₀ (radialShootingR w))=0)
    (hC₁ : spectralFreeCoreBoundary ell (radialShootingR w) (U₁ (radialShootingR w))=0)
    (hcont : ContinuousOn U₁ (Icc (radialShootingR w) R))
    (hD : ∀ r ∈ Ioo (radialShootingR w) R, HasDerivAt U₁
      (spectralFreePhysicalPairField (radialShootingB w) lam ((ell : ℂ)*((ell : ℂ)+10)) r (U₁ r) +
        spectralFreeChainSource (U₀ r)) r)
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralFreePositivePhysical ell (radialShootingB w) lam R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell (radialShootingB w) lam R)) ≠ 0)
    (hRobin : spectralPhysicalDerivativeMap (U₁ R) =
      spectralJetRobin (spectralFreePositivePhysical ell (radialShootingB w) lam R)
        (spectralFreeNegativePhysical ell (radialShootingB w) lam R) (spectralPhysicalValueMap (U₁ R)) +
      deriv (fun z => spectralJetRobin (spectralFreePositivePhysical ell (radialShootingB w) z R)
        (spectralFreeNegativePhysical ell (radialShootingB w) z R)) lam (spectralPhysicalValueMap (U₀ R))) : False := by
  let L := radialShootingR w
  let β := radialShootingB w
  let P := spectralFreePositivePhysical ell β lam
  let N := spectralFreeNegativePhysical ell β lam
  let DP := fun r => deriv (fun z => spectralFreePositivePhysical ell β z r) lam
  let DN := fun r => deriv (fun z => spectralFreeNegativePhysical ell β z r) lam
  have hL : 0 < L := by have := (radialShooting_geometry w).2.1; dsimp [L] <;> linarith
  have hhalf : -(1/32 : ℝ) ≤ lam.re := by
    rcases hs with ⟨_,rfl | rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  have hq (h : ℝ) : -1 < (spectralQ ell h β lam).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have hlog (r : ℝ) (hr : r ∈ Icc L R) : max 0 (Real.log 4/2) < Real.log r :=
    spectralFreeRadius_log r ((radialShooting_geometry w).2.1.trans hr.1)
  have hDP (r : ℝ) (hr : r ∈ Icc L R) : HasDerivAt DP
      (spectralFreePhysicalPairField β lam ((ell : ℂ)*((ell : ℂ)+10)) r (DP r) +
        spectralFreeChainSource (P r)) r :=
    spectralFreePositivePhysical_parameter_hasDerivAt ell β lam (hq 1) r
      (hL.trans_le hr.1) (hlog r hr)
  have hDN (r : ℝ) (hr : r ∈ Icc L R) : HasDerivAt DN
      (spectralFreePhysicalPairField β lam ((ell : ℂ)*((ell : ℂ)+10)) r (DN r) +
        spectralFreeChainSource (N r)) r :=
    spectralFreeNegativePhysical_parameter_hasDerivAt ell β lam (hq (-1)) r
      (hL.trans_le hr.1) (hlog r hr)
  have hP (r : ℝ) (hr : r ∈ Icc L R) :=
    spectralFreePositivePhysical_hasDerivAt ell β lam hhalf r (hL.trans_le hr.1)
  have hN (r : ℝ) (hr : r ∈ Icc L R) :=
    spectralFreeNegativePhysical_hasDerivAt ell β lam hhalf r (hL.trans_le hr.1)
  have hRR : R ∈ Icc L R := ⟨hR.le,le_rfl⟩
  obtain ⟨c,hc⟩ := spectralJetRobin_derivative_plane
    (fun z => spectralFreePositivePhysical ell β z R) (fun z => spectralFreeNegativePhysical ell β z R) lam
    (spectralFreePositivePhysical_analyticAt ell β lam (hq 1) R (hlog R hRR).le)
    (spectralFreeNegativePhysical_analyticAt ell β lam (hq (-1)) R (hlog R hRR).le)
    hdet a b (U₀ R) (U₁ R) (hU₀ R hRR) hRobin
  obtain ⟨hbase,hzero⟩ := spectralFreeChain_core_coefficients β lam
    ((ell : ℂ)*((ell : ℂ)+10)) L R hL hR a b U₀ U₁ P N DP DN
    (spectralFreeCoreBoundaryCLM ell L) hU₀
    (by simpa only [spectralFreeCoreBoundaryCLM_apply] using hC₀)
    (by simpa only [spectralFreeCoreBoundaryCLM_apply] using hC₁)
    hcont hD hP hN hDP hDN c hc
  simp only [spectralFreeCoreBoundaryCLM_apply] at hbase hzero
  have hLL : L ∈ Icc L R := ⟨le_rfl,hR.le⟩
  have hCP := (spectralFreeCoreBoundary_hasDerivAt ell L
    (fun z => spectralFreePositivePhysical ell β z L) (DP L) lam
      (spectralFreePositivePhysical_analyticAt ell β lam (hq 1) L (hlog L hLL).le).differentiableAt.hasDerivAt).deriv
  have hCN := (spectralFreeCoreBoundary_hasDerivAt ell L
    (fun z => spectralFreeNegativePhysical ell β z L) (DN L) lam
      (spectralFreeNegativePhysical_analyticAt ell β lam (hq (-1)) L (hlog L hLL).le).differentiableAt.hasDerivAt).deriv
  have hno := radialFreePhysical_symmetry_no_chain hRou w hw ell lam hs a b c.1 c.2 hab hbase
  apply hno
  rw [hCP,hCN]
  exact hzero

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPhysicalGaugePair
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Value, slope and core traces of the physical two-channel profile gauge. -/

open Set
namespace DefocusingNLS

theorem spectralPhysicalGaugePair_value (Q f g : ℝ → ℂ) (r : ℝ) :
    spectralPhysicalValueMap (spectralPhysicalGaugePair Q f g r)=
      spectralGaugeColumns (Q r) (f r,g r) := by
  apply Prod.ext <;>
    simp [spectralPhysicalValueMap,spectralPhysicalGaugePair,spectralGaugeColumns,
      spectralTwoColumns] <;> ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralClosedSource
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The source of the scalar flux equation is continuous through the finite endpoint. -/

open Set
namespace DefocusingNLS

theorem spectralHarmonicRepresentative_continuousOn_closed (ell : ℕ) (R a : ℝ)
    (hR : 0 < R) (ha : 0 < a) (u : SpectralHarmonicEnergy ell R) :
    ContinuousOn (spectralHarmonicRepresentative ell R hR u) (Icc a R) :=
  spectralRadialRepresentative_continuousOn R a hR ha (spectralHarmonicRadialForget ell R u)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralRepresentativeTrace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The positive-radius representative agrees with the completed outer trace. -/

namespace DefocusingNLS

theorem spectralRadialRepresentative_trace (R : ℝ) (hR : 0 < R)
    (u : SpectralRadialEnergy R) :
    spectralRadialRepresentative R hR u R=spectralRadialTrace R hR u := by
  have hnorm : ‖spectralPrimitiveKernel R R hR‖^2=0 := by
    simpa only [intervalIntegral.integral_same] using spectralPrimitiveKernel_norm_sq R R hR le_rfl
  have hz : spectralPrimitiveKernel R R hR=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  rw [spectralRadialRepresentative,dite_eq_left hR]
  change spectralRadialTrace R hR u-inner ℂ (spectralPrimitiveKernel R R hR)
    (spectralRadialDerivative R u)=spectralRadialTrace R hR u
  rw [hz,inner_zero_left,sub_zero]

theorem spectralHarmonicRepresentative_trace (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R) :
    (spectralHarmonicRepresentative ell R hR u.fst R,
      spectralHarmonicRepresentative ell R hR u.snd R)=spectralHarmonicPairTraces ell R hR u := by
  change (spectralRadialRepresentative R hR (spectralHarmonicRadialForget ell R u.fst) R,
    spectralRadialRepresentative R hR (spectralHarmonicRadialForget ell R u.snd) R)=_
  rw [spectralRadialRepresentative_trace,spectralRadialRepresentative_trace]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralObservationZero
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Vanishing positive-radius representatives annihilate the compact observation. -/

open Set MeasureTheory
namespace DefocusingNLS

theorem spectralHarmonicValue_zero_of_representative (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicEnergy ell R)
    (hu : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u r=0) :
    spectralHarmonicValue ell R u=0 := by
  apply Lp.ext
  filter_upwards [spectralRadialRepresentative_ae R hR (spectralHarmonicRadialForget ell R u),
    radialPressureMeasure_ae_positive R, Lp.coeFn_zero ℂ 2 (radialPressureMeasure R)] with r hr hp hz
  change spectralRadialValue R (spectralHarmonicRadialForget ell R u) r=_
  rw [← hr]
  exact (hu r hp).trans hz.symm

theorem spectralHarmonicObservation_coordinates (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R) :
    spectralHarmonicObservation ell R hR u=
      ((spectralHarmonicValue ell R u.fst,spectralHarmonicValue ell R u.snd),
        (spectralHarmonicRepresentative ell R hR u.fst R,
          spectralHarmonicRepresentative ell R hR u.snd R)) := by
  rw [spectralHarmonicRepresentative_trace]
  rfl

theorem spectralHarmonicObservation_zero_of_representatives (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (u : SpectralHarmonicPair ell R)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r=0)
    (hg : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.snd r=0) :
    spectralHarmonicObservation ell R hR u=0 := by
  rw [spectralHarmonicObservation_coordinates,
    spectralHarmonicValue_zero_of_representative ell R hR u.fst hf,
    spectralHarmonicValue_zero_of_representative ell R hR u.snd hg,
    hf R ⟨hR,le_rfl⟩,hg R ⟨hR,le_rfl⟩]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeObservation
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A nonzero weak observation cannot vanish in the exterior physical gauge. -/

open Set
namespace DefocusingNLS

theorem spectralPhysicalGaugePair_values_zero (Q f g : ℝ → ℂ) (r : ℝ)
    (hQ : Q r ≠ 0) (hz : spectralPhysicalGaugePair Q f g r=0) : f r=0 ∧ g r=0 := by
  have hp := congrArg (fun v : (ℂ × ℂ) × (ℂ × ℂ) => v.1.1) hz
  have hm := congrArg (fun v : (ℂ × ℂ) × (ℂ × ℂ) => v.2.1) hz
  change Q r*(f r+Complex.I*g r)=0 at hp
  change star (Q r)*(f r-Complex.I*g r)=0 at hm
  have ha := (mul_eq_zero.mp hp).resolve_left hQ
  have hb := (mul_eq_zero.mp hm).resolve_left (star_ne_zero.mpr hQ)
  have hf : f r=0 := by linear_combination ha/2+hb/2
  have hg : Complex.I*g r=0 := by linear_combination ha/2-hb/2
  exact ⟨hf,(mul_eq_zero.mp hg).resolve_left Complex.I_ne_zero⟩

theorem spectralHarmonicObservation_zero_of_exterior_gauge (ell : ℕ) (L R : ℝ)
    (hL : 0 < L) (hLR : L < R) (u : SpectralHarmonicPair ell R) (Q : ℝ → ℂ)
    (hQ : ∀ r ∈ Ioo L R, Q r ≠ 0)
    (hf : ∀ r ∈ Ioc 0 L,
      spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst r=0)
    (C : ℂ) (hg : ∀ r ∈ Ioc 0 L,
      spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd r=C*(r : ℂ)^ell)
    (he : ∀ r ∈ Ioo L R, spectralPhysicalGaugePair Q
      (spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst)
      (spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd) r=0) :
    spectralHarmonicObservation ell R (hL.trans hLR) u=0 := by
  let f := spectralHarmonicRepresentative ell R (hL.trans hLR) u.fst
  let g := spectralHarmonicRepresentative ell R (hL.trans hLR) u.snd
  have hz (r : ℝ) (hr : r ∈ Ioo L R) : f r=0 ∧ g r=0 :=
    spectralPhysicalGaugePair_values_zero Q f g r (hQ r hr) (he r hr)
  have hfc : ContinuousOn f (Icc L R) :=
    spectralHarmonicRepresentative_continuousOn_closed ell R L (hL.trans hLR) hL u.fst
  have hgc : ContinuousOn g (Icc L R) :=
    spectralHarmonicRepresentative_continuousOn_closed ell R L (hL.trans hLR) hL u.snd
  have hcl : Icc L R ⊆ closure (Ioo L R) := by rw [closure_Ioo hLR.ne]
  have hF : EqOn f 0 (Icc L R) :=
    (show EqOn f 0 (Ioo L R) from fun r hr => (hz r hr).1).of_subset_closure
      hfc continuousOn_const Ioo_subset_Icc_self hcl
  have hG : EqOn g 0 (Icc L R) :=
    (show EqOn g 0 (Ioo L R) from fun r hr => (hz r hr).2).of_subset_closure
      hgc continuousOn_const Ioo_subset_Icc_self hcl
  have hC : C=0 := by
    have hc : C*(L : ℂ)^ell=0 := (hg L ⟨hL,le_rfl⟩).symm.trans (hG ⟨le_rfl,hLR.le⟩)
    exact (mul_eq_zero.mp hc).resolve_right
      (pow_ne_zero ell (Complex.ofReal_ne_zero.mpr hL.ne'))
  apply spectralHarmonicObservation_zero_of_representatives
  · intro r hr
    by_cases hrl : r ≤ L
    · exact hf r ⟨hr.1,hrl⟩
    · exact hF ⟨(lt_of_not_ge hrl).le,hr.2⟩
  · intro r hr
    by_cases hrl : r ≤ L
    · rw [hg r ⟨hr.1,hrl⟩,hC,zero_mul]
    · exact hG ⟨(lt_of_not_ge hrl).le,hr.2⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralPencilLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Compactness and holomorphy also hold for the constrained limiting pencil. -/

open Filter Topology
namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

theorem limitPencil_compact (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (K : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R) :
    IsCompactOperator (s.limitPencil ell hl hlR K) := by
  let : NormedAddCommGroup (SpectralHarmonicPair ell R) := inferInstance
  let : NormedSpace ℂ (SpectralHarmonicPair ell R) := inferInstance
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  apply isCompactOperator_of_tendsto
    (s.compactPencil_tendsto ell hl hlR (fun _ => K) K tendsto_const_nhds)
  exact Eventually.of_forall (fun n => s.compactPencil_compact ell (hl.trans hlR) n K)

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactKernelLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Normalized kernel vectors persist under operator-norm convergence to a compact operator. -/

open Set Filter Topology
namespace DefocusingNLS

theorem compact_kernel_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hc : IsCompactOperator K₀)
    (v : ℕ → E) (hv : ∀ n, ‖v n‖=1) (he : ∀ n, K n (v n)=v n) :
    ∃ v₀ : E, ‖v₀‖=1 ∧ K₀ v₀=v₀ := by
  have hb (n : ℕ) : v n ∈ Metric.closedBall (0 : E) 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right,hv n] using (le_refl (1 : ℝ))
  have hcomp := hc.isCompact_closure_image_closedBall 1
  obtain ⟨v₀,_,φ,hφ,ht⟩ := hcomp.tendsto_subseq
    (fun n => subset_closure (mem_image_of_mem K₀ (hb n)))
  have hzero : Tendsto (fun n => v n-K₀ (v n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => ‖K n-K₀‖)
    · intro n
      have hn := (K n-K₀).le_opNorm (v n)
      simpa only [FunLike.coe_sub,Pi.sub_apply,he n,hv n,mul_one] using hn
    · have hconst : Tendsto (fun _ : ℕ => K₀) atTop (𝓝 K₀) := tendsto_const_nhds
      simpa only [sub_self,norm_zero] using (hK.sub hconst).norm
  have ht' : Tendsto (fun n => v (φ n)) atTop (𝓝 v₀) := by
    have hs := (hzero.comp hφ.tendsto_atTop).add ht
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using hs
  have hn : ‖v₀‖=1 := by
    apply tendsto_nhds_unique ht'.norm
    simpa only [hv] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hfix : K₀ v₀=v₀ :=
    tendsto_nhds_unique (K₀.continuous.continuousAt.tendsto.comp ht') ht
  exact ⟨v₀,hn,hfix⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSimpleKernelEstimate
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The estimate on a fixed complement of a simple compact-pencil kernel.
This is the quantitative input for excluding nearby additional roots. -/

open Set Filter Topology
namespace DefocusingNLS

theorem compact_approximate_kernel_limit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : E →L[ℂ] E) (hK : IsCompactOperator K) (v : ℕ → E)
    (hv : ∀ n, ‖v n‖ = 1) (he : Tendsto (fun n => v n - K (v n)) atTop (𝓝 0)) :
    ∃ v₀ : E, ‖v₀‖ = 1 ∧ K v₀ = v₀ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => v (φ n)) atTop (𝓝 v₀) := by
  have hb (n : ℕ) : v n ∈ Metric.closedBall (0 : E) 1 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hv n] using (le_refl (1 : ℝ))
  have hcomp := hK.isCompact_closure_image_closedBall 1
  obtain ⟨v₀, _, φ, hφ, ht⟩ := hcomp.tendsto_subseq
    (fun n => subset_closure (mem_image_of_mem K (hb n)))
  have ht' : Tendsto (fun n => v (φ n)) atTop (𝓝 v₀) := by
    have hs := (he.comp hφ.tendsto_atTop).add ht
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using hs
  have hn : ‖v₀‖ = 1 := by
    apply tendsto_nhds_unique ht'.norm
    simpa only [hv] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  have hfix : K v₀ = v₀ :=
    tendsto_nhds_unique (K.continuous.continuousAt.tendsto.comp ht') ht
  exact ⟨v₀, hn, hfix, φ, hφ, ht'⟩

theorem compact_simple_kernel_estimate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : E →L[ℂ] E) (hK : IsCompactOperator K) (v : E)
    (L : E →L[ℂ] ℂ) (hLv : L v ≠ 0)
    (hker : ∀ u : E, K u = u → ∃ a : ℂ, u = a • v) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : E, L u = 0 → c * ‖u‖ ≤ ‖u - K u‖ := by
  by_contra hfail
  push Not at hfail
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε] <;> positivity
  choose u hu using fun n => hfail (ε n) (hε n)
  have hu0 (n : ℕ) : u n ≠ 0 := by
    intro h
    have hh := (hu n).2
    simp [h] at hh
  have hun (n : ℕ) : ‖u n‖ ≠ 0 := norm_ne_zero_iff.mpr (hu0 n)
  let w := fun n => ((‖u n‖ : ℂ)⁻¹) • u n
  have hw (n : ℕ) : ‖w n‖ = 1 := by
    dsimp [w]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (hun n)]
  have hLw (n : ℕ) : L (w n) = 0 := by
    dsimp only [w]
    rw [map_smul, (hu n).1, smul_zero]
  have hres (n : ℕ) : ‖w n - K (w n)‖ ≤ ε n := by
    have hn : 0 < ‖u n‖ := norm_pos_iff.mpr (hu0 n)
    have hid : w n - K (w n) = ((‖u n‖ : ℂ)⁻¹) • (u n - K (u n)) := by
      simp only [w, map_smul, smul_sub]
    rw [hid, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hn.le]
    calc
      ‖u n‖⁻¹ * ‖u n - K (u n)‖ ≤ ‖u n‖⁻¹ * (ε n * ‖u n‖) :=
        mul_le_mul_of_nonneg_left (hu n).2.le (inv_nonneg.mpr hn.le)
      _ = ε n := by field_simp
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => by simp only [le_add_iff_nonneg_right] <;> norm_num)
        tendsto_natCast_atTop_atTop
    simpa only [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  obtain ⟨v₀, hv₀, hfix, φ, _hφ, ht⟩ := compact_approximate_kernel_limit K hK w hw
    (squeeze_zero_norm hres hεlim)
  have hL₀ : L v₀ = 0 := by
    apply tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp ht)
    change Tendsto (fun n => L (w (φ n))) atTop (𝓝 (0 : ℂ))
    simpa only [hLw] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  obtain ⟨a, ha⟩ := hker v₀ hfix
  have ha0 : a = 0 := by
    rw [ha, map_smul, smul_eq_mul] at hL₀
    exact (mul_eq_zero.mp hL₀).resolve_right hLv
  rw [ha, ha0, zero_smul, norm_zero] at hv₀
  norm_num at hv₀

theorem kernel_complement_perturbation_estimate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K₀ K : E →L[ℂ] E) (L : E →L[ℂ] ℂ) (c : ℝ)
    (hbase : ∀ u : E, L u = 0 → c * ‖u‖ ≤ ‖u - K₀ u‖)
    (hK : ‖K - K₀‖ ≤ c / 2) (u : E) (hu : L u = 0) :
    c / 2 * ‖u‖ ≤ ‖u - K u‖ := by
  have hb := hbase u hu
  have hop := (K - K₀).le_opNorm u
  have he : u - K₀ u = (u - K u) + (K - K₀) u := by
    simp only [sub_apply]
    abel
  have ht := norm_add_le (u - K u) ((K - K₀) u)
  rw [← he] at ht
  have hm := mul_le_mul_of_nonneg_right hK (norm_nonneg u)
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralGaugeRobinDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Parameter differentiation commutes with the fixed profile gauge. -/

namespace DefocusingNLS

theorem spectralGaugeRobin_hasDerivAt (q dq : ℂ)
    (M : ℂ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)) (M' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z : ℂ)
    (hM : HasDerivAt M M' z) :
    HasDerivAt (fun t => spectralGaugeRobin q dq (M t)) (spectralGaugeRobinSlope q M') z := by
  have h := (hasDerivAt_const z (spectralGaugeInverse q)).clm_comp
    ((hM.clm_comp (hasDerivAt_const z (spectralGaugeColumns q))).sub_const (spectralGaugeColumns dq))
  simpa only [ContinuousLinearMap.comp_zero,ContinuousLinearMap.zero_comp,add_zero,zero_add,
    spectralGaugeRobin,spectralGaugeRobinSlope] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDividedDifferenceEstimate
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A derivative estimate controls normalized differences of nearby
spectral operator values. -/

open Set
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem spectral_divided_difference_estimate (f f' : ℂ → E) (D : E)
    (s : Set ℂ) (hs : Convex ℝ s) (ε : ℝ)
    (hf : ∀ z ∈ s, HasDerivAt f (f' z) z)
    (hbound : ∀ z ∈ s, ‖f' z-D‖ ≤ ε)
    (x y : ℂ) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    ‖(x-y)⁻¹ • (f x-f y)-D‖ ≤ ε := by
  let g := fun z => f z-z • D
  have hg (z : ℂ) (hz : z ∈ s) : HasDerivAt g (f' z-D) z := by
    have he : g = f - (fun t : ℂ => t • D) := by funext t; rfl
    rw [he]
    simpa only [one_smul,id_eq] using (hf z hz).sub ((hasDerivAt_id z).smul_const D)
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hg z hz).hasDerivWithinAt) hbound hs hy hx
  have hd : x-y ≠ 0 := sub_ne_zero.mpr hne
  have he : g x-g y = (f x-f y)-(x-y) • D := by
    simp only [g,sub_smul]
    abel
  have he' : (x-y)⁻¹ • (g x-g y) = (x-y)⁻¹ • (f x-f y)-D := by
    rw [he,smul_sub,smul_smul,inv_mul_cancel₀ hd,one_smul]
  rw [← he',norm_smul]
  calc
    ‖(x-y)⁻¹‖ * ‖g x-g y‖ ≤ ‖(x-y)⁻¹‖ * (ε * ‖x-y‖) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = ε := by rw [norm_inv]; field_simp [norm_ne_zero_iff.mpr hd]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralDividedDifferenceLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing _root_.OAI.DefocusingNLS.spectralHarmonicPair_realInner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Joint convergence of derivatives controls spectral divided differences
even when both endpoints vary. -/

open Set Filter Topology Metric
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem spectral_divided_difference_tendsto
    (F F' : ℕ → ℂ → E) (U : Set ℂ) (hU : IsOpen U) (z : ℂ) (hz : z ∈ U) (D : E)
    (hF : ∀ᶠ n in atTop, ∀ w ∈ U, HasDerivAt (F n) (F' n w) w)
    (hD : Tendsto (fun p : ℕ × ℂ => F' p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 D))
    (x y : ℕ → ℂ) (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z))
    (hne : ∀ᶠ n in atTop, x n ≠ y n) :
    Tendsto (fun n => (x n-y n)⁻¹ • (F n (x n)-F n (y n))) atTop (𝓝 D) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hb : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, ‖F' p.1 p.2-D‖ < ε/2 :=
    by simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hD (ε/2) (half_pos hε)
  obtain ⟨A,hA,B,hB,hAB⟩ := Filter.mem_prod_iff.mp hb
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp (inter_mem hB (hU.mem_nhds hz))
  filter_upwards [hA,hF,hne,hx.eventually (ball_mem_nhds z hr),hy.eventually (ball_mem_nhds z hr)]
    with n hn hd hnxy hnx hny
  have hbound (w : ℂ) (hw : w ∈ ball z r) : ‖F' n w-D‖ ≤ ε/2 :=
    (hAB (show (n,w) ∈ A ×ˢ B from ⟨hn,(hrB hw).1⟩)).le
  have hest := spectral_divided_difference_estimate (F n) (F' n) D (ball z r)
    (convex_ball z r) (ε/2) (fun w hw => hd w (hrB hw).2) hbound (x n) (y n) hnx hny hnxy
  rw [dist_eq_norm]
  exact hest.trans_lt (half_lt_self hε)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHolomorphicDifference
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Locally uniform holomorphic convergence supplies the derivative convergence
needed for moving spectral divided differences. -/

open Set Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E]

theorem spectral_locallyUniform_joint_tendsto
    (F : ℕ → ℂ → E) (f : ℂ → E) (U : Set ℂ) (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f atTop U)
    (z : ℂ) (hz : z ∈ U) (hf : ContinuousAt f z) :
    Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlocal := (tendstoLocallyUniformlyOn_iff_filter.mp hF) z hz
  rw [hU.nhdsWithin_eq hz] at hlocal
  have herror := Metric.tendstoUniformlyOnFilter_iff.mp hlocal (ε/2) (half_pos hε)
  have hp : Tendsto (fun p : ℕ × ℂ => f p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) :=
    hf.tendsto.comp tendsto_snd
  have hcont := Metric.tendsto_nhds.mp hp (ε/2) (half_pos hε)
  filter_upwards [herror,hcont] with p he hc
  have hc' : dist (f p.2) (f z) < ε/2 := hc
  calc
    dist (F p.1 p.2) (f z) ≤ dist (F p.1 p.2) (f p.2) + dist (f p.2) (f z) :=
      dist_triangle _ _ _
    _ < ε/2+ε/2 := add_lt_add (by simpa only [dist_comm] using he) hc'
    _ = ε := add_halves ε

variable [NormedSpace ℂ E] [CompleteSpace E]

theorem spectral_holomorphic_divided_difference_tendsto
    (F : ℕ → ℂ → E) (f : ℂ → E) (U : Set ℂ) (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f atTop U)
    (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U)
    (z : ℂ) (hz : z ∈ U)
    (x y : ℕ → ℂ) (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z))
    (hne : ∀ᶠ n in atTop, x n ≠ y n) :
    Tendsto (fun n => (x n-y n)⁻¹ • (F n (x n)-F n (y n)))
      atTop (𝓝 (deriv f z)) := by
  have hdf : DifferentiableOn ℂ f U := hF.differentiableOn hd hU
  have hderiv := hF.deriv hd hU
  have hj := spectral_locallyUniform_joint_tendsto (fun n => deriv (F n)) (deriv f)
    U hU hderiv z hz ((hdf.deriv hU).continuousOn.continuousAt (hU.mem_nhds hz))
  apply spectral_divided_difference_tendsto F (fun n => deriv (F n)) U hU z hz
    (deriv f z) _ hj x y hx hy hne
  filter_upwards [hd] with n hn w hw
  exact (hn.differentiableAt (hU.mem_nhds hw)).hasDerivAt

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralLowerOrderAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphic dependence of the weak lower-order operator on the spectral
parameter and on the outgoing boundary matrix. -/

namespace DefocusingNLS

theorem spectralSandwich_analyticAt {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : F →L[ℂ] G) (B : E →L[ℂ] F)
    (Q : ℂ → F →L[ℂ] F) (z : ℂ) (hQ : AnalyticAt ℂ Q z) :
    AnalyticAt ℂ (fun w => (A.comp (Q w)).comp B) z := by
  let L : (F →L[ℂ] F) →L[ℂ] E →L[ℂ] G :=
    ((ContinuousLinearMap.compL ℂ E F G).flip B).comp
      (ContinuousLinearMap.compL ℂ F F G A)
  exact (L.analyticAt (Q z)).comp hQ

theorem spectralWeakOperator_analyticAt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (V D : E →L[ℂ] F × F) (T : E →L[ℂ] ℂ × ℂ)
    (Q A : F →L[ℂ] F) (c : ℂ) (B : ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (z : ℂ) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => spectralWeakOperator V D T Q A c w (B w)) z := by
  let : NormedAddCommGroup ((F × F) × (ℂ × ℂ) →L[ℂ] E) := inferInstance
  let : NormedSpace ℂ ((F × F) × (ℂ × ℂ) →L[ℂ] E) := inferInstance
  let P := ContinuousLinearMap.fst ℂ (F × F) (ℂ × ℂ)
  let H := ContinuousLinearMap.snd ℂ (F × F) (ℂ × ℂ)
  have hboundary := spectralSandwich_analyticAt (spectralPairRiesz T) H B z hB
  have hrotation : AnalyticAt ℂ
      (fun w : ℂ => (c-w) • (((spectralPairRiesz V).comp (Q.prodMap Q)).comp
        ((spectralPairSkew F).comp P))) z :=
    (analyticAt_const.sub analyticAt_id).smul analyticAt_const
  exact ((analyticAt_const.add hrotation).add analyticAt_const).add hboundary

attribute [local instance] OAI.DefocusingNLS.lowerOrderSpaceNormed
theorem spectralLowerOrderOperator_analyticAt (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (Q A : SpectralRadialL2 R →L[ℂ] SpectralRadialL2 R) (c : ℂ)
    (B : ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (z : ℂ) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => spectralLowerOrderOperator ell R hR Q A c w (B w)) z := by
  unfold spectralLowerOrderOperator
  exact spectralWeakOperator_analyticAt _ _ _ _ _ _ _ _ hB

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralFluxBoundaryDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The parameter derivative of the weighted Robin boundary operator. -/

namespace DefocusingNLS

theorem spectralFluxBoundary_hasDerivAt (R μ A : ℝ)
    (M : ℂ → (ℂ × ℂ →L[ℂ] ℂ × ℂ)) (M' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (z : ℂ)
    (hM : HasDerivAt M M' z) :
    HasDerivAt (fun t => spectralFluxBoundary R μ A (M t)) (spectralFluxBoundarySlope R μ M') z := by
  exact ((hM.const_smul (μ : ℂ)).sub_const ((A : ℂ) • spectralPairSkew ℂ)).const_smul ((R : ℂ)^11)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedFreeBoundaryDerivative
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The exact free weak boundary matrix has the expected parameter derivative. -/

namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedFreeBoundary_hasDerivAt (ell : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (hLR : radialShootingR (profileMatchingParameter z) < R)
    (lam : ℂ) (hhalf : -(1/32 : ℝ) ≤ lam.re)
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) lam R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) lam R)) ≠ 0) :
    let Q := radialShootingFreeExterior z
    let M := fun t => spectralJetRobin
      (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) t R)
      (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) t R)
    HasDerivAt (radialMatchedFreeBoundary ell z R)
      (spectralFluxBoundarySlope R (radialMatchedFreeMassFunction z R)
        (spectralGaugeRobinSlope (Q R) (deriv M lam))) lam := by
  let β := radialShootingB (profileMatchingParameter z)
  have hq (h : ℝ) : -1 < (spectralQ ell h β lam).re := by
    rw [spectralQ_re]
    linarith [Nat.cast_nonneg (α := ℝ) ell]
  have hlog : max 0 (Real.log 4/2) < Real.log R :=
    spectralFreeRadius_log R ((radialShooting_geometry (profileMatchingParameter z)).2.1.trans hLR.le)
  have hM := spectralJetRobin_analyticAt
    (fun t => spectralFreePositivePhysical ell β t R)
    (fun t => spectralFreeNegativePhysical ell β t R) lam
    (spectralFreePositivePhysical_analyticAt ell β lam (hq 1) R hlog.le)
    (spectralFreeNegativePhysical_analyticAt ell β lam (hq (-1)) R hlog.le) hdet
  exact spectralFluxBoundary_hasDerivAt R (radialMatchedFreeMassFunction z R)
    (radialMatchedFreeTransportFunction z R) _ _ lam
    (spectralGaugeRobin_hasDerivAt _ _ _ _ lam hM.differentiableAt.hasDerivAt)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakCoefficientTrace
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The outgoing representation determines the physical value trace at the
outer endpoint, where the weak derivative need not be used. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeak_coefficient_trace (ell : ℕ) (z : ProfileMatchingBall)
    (R : ℝ) (hLR : radialShootingR (profileMatchingParameter z) < R)
    (ζ : ℂ) (hζ : -(1/32 : ℝ) ≤ ζ.re) (u : SpectralHarmonicPair ell R) (c : ℂ × ℂ)
    (he : let L := radialShootingR (profileMatchingParameter z)
      let hR := (radialMatchedCore_radius_pos z).trans hLR
      EqOn (spectralPhysicalGaugePair (radialShootingFreeExterior z)
        (spectralHarmonicRepresentative ell R hR u.fst) (spectralHarmonicRepresentative ell R hR u.snd))
        (fun r => c.1 • spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ r +
          c.2 • spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ r) (Ioo L R)) :
    spectralPhysicalValueMap
      (c.1 • spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R +
        c.2 • spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R) =
      spectralGaugeColumns (radialShootingFreeExterior z R)
        (spectralHarmonicPairTraces ell R ((radialMatchedCore_radius_pos z).trans hLR) u) := by
  let L := radialShootingR (profileMatchingParameter z)
  have hL : 0 < L := radialMatchedCore_radius_pos z
  let hR := hL.trans hLR
  let Q := radialShootingFreeExterior z
  let f := spectralHarmonicRepresentative ell R hR u.fst
  let g := spectralHarmonicRepresentative ell R hR u.snd
  let V := fun r => c.1 • spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ r +
    c.2 • spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ r
  have hVc : ContinuousOn V (Icc L R) := fun r hr =>
    (spectralFreeCombination_hasDerivAt _ ζ _ _ _ c.1 c.2 r
      (spectralFreePositivePhysical_hasDerivAt ell _ ζ hζ r (hL.trans_le hr.1))
      (spectralFreeNegativePhysical_hasDerivAt ell _ ζ hζ r (hL.trans_le hr.1))).continuousAt.continuousWithinAt
  have hQc : ContinuousOn Q (Icc L R) := fun r hr =>
    (radialShootingFreeExterior_hasDerivAt z r (hL.trans_le hr.1)).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Icc L R) := spectralHarmonicRepresentative_continuousOn_closed ell R L hR hL u.fst
  have hgc : ContinuousOn g (Icc L R) := spectralHarmonicRepresentative_continuousOn_closed ell R L hR hL u.snd
  have hright : ContinuousOn (fun r => spectralGaugeColumns (Q r) (f r,g r)) (Icc L R) := by
    simp only [spectralGaugeColumns,spectralTwoColumns_apply]
    fun_prop
  have hv : EqOn (fun r => spectralPhysicalValueMap (V r))
      (fun r => spectralGaugeColumns (Q r) (f r,g r)) (Ioo L R) := by
    intro r hr
    change spectralPhysicalValueMap (V r) = spectralGaugeColumns (Q r) (f r,g r)
    have hh : spectralPhysicalGaugePair Q f g r = V r := he hr
    rw [← hh,spectralPhysicalGaugePair_value]
  have hclosed : Icc L R ⊆ closure (Ioo L R) := by rw [closure_Ioo hLR.ne]
  have heR := hv.of_subset_closure
    (spectralPhysicalValueMap.continuous.comp_continuousOn hVc) hright Ioo_subset_Icc_self hclosed
      (show R ∈ Icc L R from ⟨hLR.le,le_rfl⟩)
  change spectralPhysicalValueMap (V R) = spectralGaugeColumns (Q R) (f R,g R) at heR
  have ht : (f R,g R)=spectralHarmonicPairTraces ell R hR u := spectralHarmonicRepresentative_trace ell R hR u
  rw [ht] at heR
  exact heR

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedWeakChainExclusion
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The constrained weak free pencil has no first chain at a symmetry root. -/

open Set
namespace DefocusingNLS
open ProfileCertificate

theorem radialMatchedWeak_chain_exclusion (hRou : RectangleRouche) (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (w : SpectralHarmonicWeight R) (hw : w.density=radialMatchedFreeMassFunction z)
    (ζ : ℂ) (B B' : ℂ × ℂ →L[ℂ] ℂ × ℂ) (u₀ u₁ : SpectralHarmonicPair ell R)
    (hu₀ : u₀ ∈ spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)))
    (hu₁ : u₁ ∈ spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)))
    (hs : (ell=0 ∧ (ζ=0 ∨ ζ=1)) ∨ (ell=1 ∧ ζ=1/2))
    (hne : spectralHarmonicObservation ell R ((radialMatchedCore_radius_pos z).trans hLR) u₀ ≠ 0)
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R)) ≠ 0)
    (hB : B = spectralFluxBoundary R (radialMatchedFreeMassFunction z R)
      (radialMatchedFreeTransportFunction z R)
      (spectralGaugeRobin (radialShootingFreeExterior z R) (deriv (radialShootingFreeExterior z) R) (spectralJetRobin
        (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R)
        (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) ζ R))))
    (hB' : B' = spectralFluxBoundarySlope R (radialMatchedFreeMassFunction z R)
      (spectralGaugeRobinSlope (radialShootingFreeExterior z R) (deriv (fun lam => spectralJetRobin
        (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) lam R)
        (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) lam R)) ζ)))
    (he₀ : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w u₀ v =
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR u₀)) v)
    (he₁ : let hR := (radialMatchedCore_radius_pos z).trans hLR
      ∀ v : spectralHarmonicCoreSubspace ell R (radialShootingR (profileMatchingParameter z)),
        spectralHarmonicPairComplexForm ell R w u₁ v =
          inner ℂ (radialMatchedLimitWeakOperator ell z hc R hR ζ B
            (spectralHarmonicObservation ell R hR u₁) +
            spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w) B'
              (spectralHarmonicObservation ell R hR u₀)) v) :
    False := by
  let L := radialShootingR (profileMatchingParameter z)
  have hL : 0 < L := radialMatchedCore_radius_pos z
  let hR := hL.trans hLR
  let β := radialShootingB (profileMatchingParameter z)
  let P := spectralFreePositivePhysical ell β ζ
  let N := spectralFreeNegativePhysical ell β ζ
  let M := spectralJetRobin (P R) (N R)
  let M' := deriv (fun lam => spectralJetRobin
    (spectralFreePositivePhysical ell β lam R) (spectralFreeNegativePhysical ell β lam R)) ζ
  have hζ : -(1/32 : ℝ) ≤ ζ.re := by
    rcases hs with ⟨_,rfl | rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  obtain ⟨c,hcore,hrep⟩ := radialMatchedWeak_free_coefficients ell z hz₁ hz hc R hLR w hw
    ζ hζ u₀ hu₀ hdet B hB he₀
  have hcne : c ≠ 0 := by
    intro hzC
    obtain ⟨hf,_,C,hg,_⟩ := radialMatchedWeak_core ell z hc R hLR w hw ζ B u₀ hu₀ he₀
    apply hne
    apply spectralHarmonicObservation_zero_of_exterior_gauge ell L R hL hLR u₀
      (radialShootingFreeExterior z) (fun r hr => radialShootingFreeExterior_ne_zero z r hr.1.le)
      hf C hg
    intro r hr
    rw [hrep hr,hzC]
    simp only [Prod.fst_zero,Prod.snd_zero,zero_smul,add_zero]
  have hab : c.1 ≠ 0 ∨ c.2 ≠ 0 := by
    by_cases h : c.1=0
    · right
      intro hh
      exact hcne (Prod.ext h hh)
    · exact Or.inl h
  obtain ⟨X,hXc,_,hCX,hDX,hRX⟩ := radialMatchedWeak_chain_physical_extension ell z hz₁ hz hc R hLR
    w hw ζ B B' u₀ u₁ hu₀ hu₁ M M' hB hB' he₀ he₁
  let U₀ := fun r => c.1 • P r+c.2 • N r
  have hvR := radialMatchedWeak_coefficient_trace ell z R hLR ζ hζ u₀ c hrep
  apply radialFreePhysical_generalized_exclusion hRou (profileMatchingParameter z) hz ell ζ hs R hLR
    c.1 c.2 hab U₀ X (fun _ _ => rfl) _ hCX hXc _ hdet _
  · simpa only [U₀,spectralFreeCoreBoundary_linear] using hcore
  · intro r hr
    have h := hDX r hr
    rw [hrep hr] at h
    exact h
  · change spectralPhysicalDerivativeMap (X R) = M (spectralPhysicalValueMap (X R)) +
      M' (spectralPhysicalValueMap (U₀ R))
    rw [hvR]
    exact hRX

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedFreePencilNoChain
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual constrained free compact pencil has no first analytic chain,
as used in the paper's spectral simplicity argument. -/

namespace DefocusingNLS
open ProfileCertificate

noncomputable local instance freePencilNoChainNormed_r788cc5_1 (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R) := by
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup
theorem radialMatchedFreePencil_no_chain (hRou : RectangleRouche) (ell : ℕ) (z : ProfileMatchingBall)
    (hz₁ : z.val.1=0) (hz : diskProfile (profileMatchingParameter z)=0)
    (hc : Continuous (radialMatchedFreeMassFunction z)) (R : ℝ)
    (hLR : radialShootingR (profileMatchingParameter z) < R)
    (s : SpectralPenaltyFamily R (radialShootingR (profileMatchingParameter z)))
    (hmass : s.limitWeight.density=radialMatchedFreeMassFunction z)
    (lam : ℂ) (hs : (ell=0 ∧ (lam=0 ∨ lam=1)) ∨ (ell=1 ∧ lam=1/2))
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralFreePositivePhysical ell (radialShootingB (profileMatchingParameter z)) lam R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell (radialShootingB (profileMatchingParameter z)) lam R)) ≠ 0)
    (v₀ v₁ : SpectralRadialObservationSpace R) (hv₀ : v₀ ≠ 0)
    (h₀ : radialMatchedFreePencil ell z hc R hLR s lam v₀ = v₀) :
    v₁-radialMatchedFreePencil ell z hc R hLR s lam v₁ ≠
      deriv (radialMatchedFreePencil ell z hc R hLR s) lam v₀ := by
  intro h₁
  have hhalf : -(1/32 : ℝ) ≤ lam.re := by
    rcases hs with ⟨_,rfl | rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  obtain ⟨u₀,u₁,hu₀,hu₁,ho₀,ho₁,he₀,he₁⟩ :=
    radialMatchedFreePencil_chain_lift ell z hc R hLR s hmass lam hhalf hdet v₀ v₁ h₀ h₁
  clear h₀ h₁
  subst v₀
  subst v₁
  refine radialMatchedWeak_chain_exclusion hRou ell z hz₁ hz hc R hLR s.limitWeight hmass
    lam (radialMatchedFreeBoundary ell z R lam) (deriv (radialMatchedFreeBoundary ell z R) lam)
    u₀ u₁ hu₀ hu₁ hs hv₀ hdet rfl ?_ ?_ ?_
  · exact (radialMatchedFreeBoundary_hasDerivAt ell z R hLR lam hhalf hdet).deriv
  · exact he₀
  · exact he₁

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedPencilAnalytic
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Holomorphy of the finite-power matched pencil follows from its actual
mass and transport coefficients and the outgoing Robin family. -/

namespace DefocusingNLS
open ProfileCertificate

attribute [local instance] OAI.DefocusingNLS.matchedWeakAnalyticNormed
attribute [local instance] OAI.DefocusingNLS.matchedPencilAnalyticNormed
theorem radialMatchedWeakOperator_analyticAt (n ell : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hm : radialMatchingMap n z=0) (R : ℝ) (hR : 0 < R)
    (B : ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (lam : ℂ) (hB : AnalyticAt ℂ B lam) :
    AnalyticAt ℂ (fun t => radialMatchedWeakOperator n ell z hX hm R hR t (B t)) lam := by
  unfold radialMatchedWeakOperator
  exact spectralLowerOrderOperator_analyticAt ell R hR _ _ _ B lam hB

theorem radialMatchedPencil_analyticAt (n ell i : ℕ) (z : ProfileMatchingBall)
    (hX : HasRadialExterior (radialShootingNu (n+radialInnerShootingThreshold) z)
      (n+radialInnerShootingThreshold) (radialShootingM z) (Real.log innerBoundaryRadius))
    (hm : radialMatchingMap n z=0) (R l : ℝ) (hR : 0 < R)
    (s : SpectralPenaltyFamily R l)
    (B : ℂ → ℂ × ℂ →L[ℂ] ℂ × ℂ) (lam : ℂ) (hB : AnalyticAt ℂ B lam) :
    AnalyticAt ℂ (fun t => s.compactPencil ell hR i
      (radialMatchedWeakOperator n ell z hX hm R hR t (B t))) lam := by
  exact s.compactPencil_analyticAt ell hR i _ lam
    (radialMatchedWeakOperator_analyticAt n ell z hX hm R hR B lam hB)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactForcedLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Bounded solutions of compact equations converge when their forcing does.
This also applies to divided differences of normalized pencil eigenvectors. -/

open Set Filter Topology
namespace DefocusingNLS

theorem compact_forced_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : E →L[ℂ] E) (hK : IsCompactOperator K) (v : ℕ → E)
    (M : ℝ) (hM : ∀ n, ‖v n‖ ≤ M) (f : E)
    (hf : Tendsto (fun n => v n - K (v n)) atTop (𝓝 f)) :
    ∃ v₀ : E, v₀ - K v₀ = f ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => v (φ n)) atTop (𝓝 v₀) := by
  have hb (n : ℕ) : v n ∈ Metric.closedBall (0 : E) M := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hM n
  have hcomp := hK.isCompact_closure_image_closedBall M
  obtain ⟨w₀, _, φ, hφ, ht⟩ := hcomp.tendsto_subseq
    (fun n => subset_closure (mem_image_of_mem K (hb n)))
  have hv : Tendsto (fun n => v (φ n)) atTop (𝓝 (f + w₀)) := by
    have hh := (hf.comp hφ.tendsto_atTop).add ht
    simpa only [Function.comp_def, sub_add_cancel] using hh
  have he : (f + w₀) - K (f + w₀) = f :=
    tendsto_nhds_unique (hv.sub (K.continuous.continuousAt.tendsto.comp hv))
      (hf.comp hφ.tendsto_atTop)
  exact ⟨f + w₀, he, φ, hφ, hv⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCompactChainLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Divided differences of normalized pencil eigenvectors produce an actual
first chain in the compact limit. -/

open Set Filter Topology
namespace DefocusingNLS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem compact_variable_forced_limit (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hc : IsCompactOperator K₀)
    (v : ℕ → E) (M : ℝ) (hM : ∀ n, ‖v n‖ ≤ M) (f : E)
    (hf : Tendsto (fun n => v n - K n (v n)) atTop (𝓝 f)) :
    ∃ v₀ : E, v₀ - K₀ v₀ = f ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => v (φ n)) atTop (𝓝 v₀) := by
  have hsmall : Tendsto (fun n => (K n - K₀) (v n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n => ‖K n - K₀‖ * M)
    · intro n
      exact ((K n - K₀).le_opNorm (v n)).trans
        (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))
    · have hn : Tendsto (fun n => ‖K n - K₀‖) atTop (𝓝 0) := by
        simpa only [sub_self, norm_zero] using (hK.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => K₀) atTop (𝓝 K₀))).norm
      simpa only [zero_mul] using hn.mul_const M
  apply compact_forced_limit K₀ hc v M hM f
  have hh := hf.add hsmall
  convert hh using 1
  · funext n
    simp only [sub_apply]
    abel
  · simp only [add_zero]

theorem compact_complement_forced_limit (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hc : IsCompactOperator K₀)
    (L : E →L[ℂ] ℂ) (c : ℝ) (hpos : 0 < c)
    (hbase : ∀ u : E, L u = 0 → c * ‖u‖ ≤ ‖u - K₀ u‖)
    (hclose : ∀ n, ‖K n - K₀‖ ≤ c / 2)
    (v : ℕ → E) (hL : ∀ n, L (v n) = 0) (f : E)
    (hf : Tendsto (fun n => v n - K n (v n)) atTop (𝓝 f)) :
    ∃ v₀ : E, L v₀ = 0 ∧ v₀ - K₀ v₀ = f := by
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hf).exists_norm_le
  have hv (n : ℕ) : ‖v n‖ ≤ M / (c / 2) := by
    apply (le_div_iff₀ (half_pos hpos)).mpr
    calc
      ‖v n‖ * (c / 2) = c / 2 * ‖v n‖ := mul_comm _ _
      _ ≤ ‖v n - K n (v n)‖ :=
        kernel_complement_perturbation_estimate K₀ (K n) L c hbase (hclose n) (v n) (hL n)
      _ ≤ M := hM _ (mem_range_self n)
  obtain ⟨v₀, he, φ, _hφ, ht⟩ := compact_variable_forced_limit K K₀ hK hc v _ hv f hf
  refine ⟨v₀, ?_, he⟩
  apply tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp ht)
  change Tendsto (fun n => L (v (φ n))) atTop (𝓝 (0 : ℂ))
  simpa only [hL] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))

theorem pencil_divided_difference_equation (K J : E →L[ℂ] E)
    (u v : E) (δ : ℂ) (hu : K u = u) (hv : J v = v) :
    δ⁻¹ • (u - v) - K (δ⁻¹ • (u - v)) = (δ⁻¹ • (K - J)) v := by
  simp only [map_smul, map_sub, hu, smul_apply,
    sub_apply, hv, smul_sub]
  abel

theorem compact_pencil_no_splitting
    (K J D : ℕ → E →L[ℂ] E) (K₀ D₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hc : IsCompactOperator K₀)
    (hD : Tendsto D atTop (𝓝 D₀)) (L : E →L[ℂ] ℂ)
    (c : ℝ) (hpos : 0 < c)
    (hbase : ∀ u : E, L u = 0 → c * ‖u‖ ≤ ‖u - K₀ u‖)
    (hclose : ∀ n, ‖K n - K₀‖ ≤ c / 2)
    (u v : ℕ → E) (v₀ : E) (hvlim : Tendsto v atTop (𝓝 v₀))
    (hu : ∀ n, K n (u n) = u n) (hv : ∀ n, J n (v n) = v n)
    (hL : ∀ n, L (u n) = L (v n))
    (δ : ℕ → ℂ) (hDdef : ∀ n, D n = (δ n)⁻¹ • (K n - J n))
    (hno : ∀ w : E, w - K₀ w ≠ D₀ v₀) : False := by
  let w := fun n => (δ n)⁻¹ • (u n - v n)
  have hLw (n : ℕ) : L (w n) = 0 := by
    simp only [w, map_smul, map_sub, hL n, sub_self, smul_zero]
  have hw (n : ℕ) : w n - K n (w n) = D n (v n) := by
    rw [hDdef]
    exact pencil_divided_difference_equation (K n) (J n) (u n) (v n) (δ n) (hu n) (hv n)
  have hf : Tendsto (fun n => w n - K n (w n)) atTop (𝓝 (D₀ v₀)) := by
    simp only [hw]
    exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)).continuous.continuousAt.tendsto.comp
      (hD.prodMk_nhds hvlim)
  obtain ⟨w₀, _, he⟩ := compact_complement_forced_limit K K₀ hK hc L c hpos hbase
    hclose w hLw (D₀ v₀) hf
  exact hno w₀ he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNormalizedKernelLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Normalization by a fixed functional converts the complement estimate
into convergence of the perturbed kernel vector. -/

open Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem spectral_normalized_kernel_distance
    (K₀ K : E →L[ℂ] E) (L : E →L[ℂ] ℂ) (c : ℝ) (hc : 0 < c)
    (hbase : ∀ w : E, L w=0 → c * ‖w‖ ≤ ‖w-K₀ w‖)
    (hclose : ‖K-K₀‖ ≤ c/2) (u v : E)
    (hu : K₀ u=u) (hv : K v=v) (hL : L v=L u) :
    ‖v-u‖ ≤ (‖K-K₀‖ * ‖u‖)/(c/2) := by
  have hw : L (v-u)=0 := by rw [map_sub,hL,sub_self]
  have hb := kernel_complement_perturbation_estimate K₀ K L c hbase hclose (v-u) hw
  have he : (v-u)-K (v-u)=(K-K₀) u := by
    simp only [map_sub,sub_apply,hu,hv]
    abel
  rw [he] at hb
  apply (le_div_iff₀ (half_pos hc)).mpr
  exact (mul_comm _ _).trans_le (hb.trans ((K-K₀).le_opNorm u))

theorem spectral_normalized_kernel_tendsto
    (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (L : E →L[ℂ] ℂ) (c : ℝ) (hc : 0 < c)
    (hbase : ∀ w : E, L w=0 → c * ‖w‖ ≤ ‖w-K₀ w‖)
    (hclose : ∀ n, ‖K n-K₀‖ ≤ c/2) (u : E) (v : ℕ → E)
    (hu : K₀ u=u) (hv : ∀ n, K n (v n)=v n) (hL : ∀ n, L (v n)=L u) :
    Tendsto v atTop (𝓝 u) := by
  have hn : Tendsto (fun n => ‖K n-K₀‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using
      (hK.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => K₀) atTop (𝓝 K₀))).norm
  have hb : Tendsto (fun n => (‖K n-K₀‖ * ‖u‖)/(c/2)) atTop (𝓝 0) := by
    simpa only [zero_mul,zero_div] using (hn.mul_const ‖u‖).div_const (c/2)
  have ht : Tendsto (fun n => v n-u) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => spectral_normalized_kernel_distance K₀ (K n) L c hc
      hbase (hclose n) u (v n) hu (hv n) (hL n)) hb
  simpa only [sub_add_cancel,zero_add] using ht.add_const u

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralHolomorphicNoSplitting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The local compact-pencil simplicity argument: normalized distinct roots
cannot approach a simple limiting root without producing a first chain. -/

open Set Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem spectral_holomorphic_no_splitting
    (F : ℕ → ℂ → E →L[ℂ] E) (f : ℂ → E →L[ℂ] E)
    (U : Set ℂ) (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f atTop U)
    (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U)
    (z : ℂ) (hz : z ∈ U) (hcompact : IsCompactOperator (f z))
    (x y : ℕ → ℂ) (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z))
    (hne : ∀ᶠ n in atTop, x n ≠ y n)
    (L : E →L[ℂ] ℂ) (c : ℝ) (hc : 0 < c)
    (hbase : ∀ w : E, L w=0 → c * ‖w‖ ≤ ‖w-f z w‖)
    (hclosex : ∀ n, ‖F n (x n)-f z‖ ≤ c/2)
    (hclosey : ∀ n, ‖F n (y n)-f z‖ ≤ c/2)
    (u₀ : E) (hu₀ : f z u₀=u₀) (hL₀ : L u₀=1)
    (u v : ℕ → E) (hu : ∀ n, F n (x n) (u n)=u n)
    (hv : ∀ n, F n (y n) (v n)=v n)
    (hLu : ∀ n, L (u n)=1) (hLv : ∀ n, L (v n)=1)
    (hno : ∀ w : E, w-f z w ≠ deriv f z u₀) : False := by
  have hdf : DifferentiableOn ℂ f U := hF.differentiableOn hd hU
  have hj := spectral_locallyUniform_joint_tendsto F f U hU hF z hz
    (hdf.differentiableAt (hU.mem_nhds hz)).continuousAt
  have hK : Tendsto (fun n => F n (x n)) atTop (𝓝 (f z)) :=
    hj.comp (tendsto_id.prodMk hx)
  have hJ : Tendsto (fun n => F n (y n)) atTop (𝓝 (f z)) :=
    hj.comp (tendsto_id.prodMk hy)
  have hvlim := spectral_normalized_kernel_tendsto (fun n => F n (y n)) (f z)
    hJ L c hc hbase hclosey u₀ v hu₀ hv (fun n => (hLv n).trans hL₀.symm)
  have hD := spectral_holomorphic_divided_difference_tendsto F f U hU hF hd z hz x y hx hy hne
  exact compact_pencil_no_splitting (fun n => F n (x n)) (fun n => F n (y n))
    (fun n => (x n-y n)⁻¹ • (F n (x n)-F n (y n))) (f z) (deriv f z)
    hK hcompact hD L c hc hbase hclosex u v u₀ hvlim hu hv
    (fun n => (hLu n).trans (hLv n).symm) (fun n => x n-y n) (fun _ => rfl) hno

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralKernelNormalization
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nearby nonzero kernel vectors admit the fixed functional normalization. -/

namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem spectral_kernel_functional_ne_zero (K₀ K : E →L[ℂ] E)
    (L : E →L[ℂ] ℂ) (c : ℝ) (hc : 0 < c)
    (hbase : ∀ w : E, L w=0 → c * ‖w‖ ≤ ‖w-K₀ w‖)
    (hclose : ‖K-K₀‖ ≤ c/2) (v : E) (hv : K v=v) (hv₀ : v ≠ 0) : L v ≠ 0 := by
  intro hL
  have hb := kernel_complement_perturbation_estimate K₀ K L c hbase hclose v hL
  rw [hv,sub_self,norm_zero] at hb
  have hp := mul_pos (half_pos hc) (norm_pos_iff.mpr hv₀)
  exact (not_le_of_gt hp) hb

theorem spectral_normalize_kernel (K : E →L[ℂ] E) (L : E →L[ℂ] ℂ)
    (v : E) (hv : K v=v) (hL : L v ≠ 0) :
    K ((L v)⁻¹ • v)=(L v)⁻¹ • v ∧ L ((L v)⁻¹ • v)=1 := by
  constructor
  · rw [map_smul,hv]
  · rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hL]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralEventualNoSplitting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Nonzero nearby kernels cannot split a simple limiting holomorphic root. -/

open Set Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem spectral_eventual_no_splitting
    (F : ℕ → ℂ → E →L[ℂ] E) (f : ℂ → E →L[ℂ] E)
    (U : Set ℂ) (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f atTop U)
    (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U)
    (z : ℂ) (hz : z ∈ U) (hcompact : IsCompactOperator (f z))
    (x y : ℕ → ℂ) (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z))
    (hne : ∀ᶠ n in atTop, x n ≠ y n)
    (L : E →L[ℂ] ℂ) (c : ℝ) (hc : 0 < c)
    (hbase : ∀ w : E, L w=0 → c * ‖w‖ ≤ ‖w-f z w‖)
    (u₀ : E) (hu₀ : f z u₀=u₀) (hL₀ : L u₀=1)
    (u v : ℕ → E)
    (hu : ∀ᶠ n in atTop, F n (x n) (u n)=u n ∧ u n ≠ 0)
    (hv : ∀ᶠ n in atTop, F n (y n) (v n)=v n ∧ v n ≠ 0)
    (hno : ∀ w : E, w-f z w ≠ deriv f z u₀) : False := by
  have hdf := hF.differentiableOn hd hU
  have hj := spectral_locallyUniform_joint_tendsto F f U hU hF z hz
    (hdf.differentiableAt (hU.mem_nhds hz)).continuousAt
  have hK := hj.comp (tendsto_id.prodMk hx)
  have hJ := hj.comp (tendsto_id.prodMk hy)
  have heK : ∀ᶠ n in atTop, ‖F n (x n)-f z‖ ≤ c/2 := by
    have ht := tendsto_iff_norm_sub_tendsto_zero.mp hK
    exact (ht.eventually (gt_mem_nhds (half_pos hc))).mono (fun _ h => h.le)
  have heJ : ∀ᶠ n in atTop, ‖F n (y n)-f z‖ ≤ c/2 := by
    have ht := tendsto_iff_norm_sub_tendsto_zero.mp hJ
    exact (ht.eventually (gt_mem_nhds (half_pos hc))).mono (fun _ h => h.le)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (heK.and (heJ.and (hu.and hv)))
  let k := fun n => n+N
  have hk : Tendsto k atTop atTop := tendsto_add_atTop_nat N
  have hg (n : ℕ) := hN (n+N) (Nat.le_add_left N n)
  let a := fun n => (L (u (k n)))⁻¹ • u (k n)
  let b := fun n => (L (v (k n)))⁻¹ • v (k n)
  have ha (n : ℕ) : F (k n) (x (k n)) (a n)=a n ∧ L (a n)=1 := by
    apply spectral_normalize_kernel _ L _ (hg n).2.2.1.1
    exact spectral_kernel_functional_ne_zero (f z) _ L c hc hbase
      (hg n).1 _ (hg n).2.2.1.1 (hg n).2.2.1.2
  have hb (n : ℕ) : F (k n) (y (k n)) (b n)=b n ∧ L (b n)=1 := by
    apply spectral_normalize_kernel _ L _ (hg n).2.2.2.1
    exact spectral_kernel_functional_ne_zero (f z) _ L c hc hbase
      (hg n).2.1 _ (hg n).2.2.2.1 (hg n).2.2.2.2
  have hFk : TendstoLocallyUniformlyOn (fun n => F (k n)) f atTop U := by
    intro V hV w hw
    obtain ⟨S,hS,hFS⟩ := hF V hV w hw
    exact ⟨S,hS,hk.eventually hFS⟩
  exact spectral_holomorphic_no_splitting (fun n => F (k n)) f U hU
    hFk (hk.eventually hd) z hz hcompact
    (fun n => x (k n)) (fun n => y (k n)) (hx.comp hk) (hy.comp hk)
    (hk.eventually hne) L c hc hbase (fun n => (hg n).1) (fun n => (hg n).2.1)
    u₀ hu₀ hL₀ a b (fun n => (ha n).1) (fun n => (hb n).1)
    (fun n => (ha n).2) (fun n => (hb n).2) hno

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralNonzeroKernelLimit
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! Normalize an eventual sequence of nonzero kernels before taking its compact limit. -/

open Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem compact_kernel_limit_of_eventually_nonzero
    (K : ℕ → E →L[ℂ] E) (K₀ : E →L[ℂ] E)
    (hK : Tendsto K atTop (𝓝 K₀)) (hc : IsCompactOperator K₀)
    (v : ℕ → E) (hv : ∀ᶠ n in atTop, K n (v n)=v n ∧ v n ≠ 0) :
    ∃ v₀ : E, ‖v₀‖=1 ∧ K₀ v₀=v₀ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  let w := fun n => ((‖v (n+N)‖ : ℂ)⁻¹) • v (n+N)
  have hne (n : ℕ) : ‖v (n+N)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hN (n+N) (Nat.le_add_left N n)).2
  have hw (n : ℕ) : ‖w n‖=1 := by
    dsimp [w]
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (hne n)]
  have he (n : ℕ) : K (n+N) (w n)=w n := by
    dsimp [w]
    rw [map_smul,(hN (n+N) (Nat.le_add_left N n)).1]
  exact compact_kernel_limit (fun n => K (n+N)) K₀
    (hK.comp (tendsto_add_atTop_nat N)) hc w hw he

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralSimpleLimitNoSplitting
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! A one-dimensional limiting kernel with no first chain prevents distinct nearby roots. -/

open Set Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem spectral_simple_limit_no_splitting
    (F : ℕ → ℂ → E →L[ℂ] E) (f : ℂ → E →L[ℂ] E)
    (U : Set ℂ) (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f atTop U)
    (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U)
    (z : ℂ) (hz : z ∈ U) (hcompact : IsCompactOperator (f z))
    (x y : ℕ → ℂ) (hx : Tendsto x atTop (𝓝 z)) (hy : Tendsto y atTop (𝓝 z))
    (hne : ∀ᶠ n in atTop, x n ≠ y n)
    (u v : ℕ → E)
    (hu : ∀ᶠ n in atTop, F n (x n) (u n)=u n ∧ u n ≠ 0)
    (hv : ∀ᶠ n in atTop, F n (y n) (v n)=v n ∧ v n ≠ 0)
    (hker : ∀ u₀ : E, u₀ ≠ 0 → f z u₀=u₀ →
      ∀ w : E, f z w=w → ∃ a : ℂ, w=a • u₀)
    (hno : ∀ u₀ : E, u₀ ≠ 0 → f z u₀=u₀ →
      ∀ w : E, w-f z w ≠ deriv f z u₀) : False := by
  have hdf := hF.differentiableOn hd hU
  have hj := spectral_locallyUniform_joint_tendsto F f U hU hF z hz
    (hdf.differentiableAt (hU.mem_nhds hz)).continuousAt
  obtain ⟨u₀,hnorm,hfix⟩ := compact_kernel_limit_of_eventually_nonzero
    (fun n => F n (x n)) (f z) (hj.comp (tendsto_id.prodMk hx)) hcompact u hu
  have hu₀ : u₀ ≠ 0 := by
    intro he
    rw [he,norm_zero] at hnorm
    norm_num at hnorm
  obtain ⟨L,_hLnorm,hLu⟩ := exists_dual_vector ℂ u₀ (by rw [hnorm]; norm_num)
  have hL₀ : L u₀=1 := by simpa [hnorm] using hLu
  obtain ⟨c,hc,hbase⟩ := compact_simple_kernel_estimate (f z) hcompact u₀ L
    (by rw [hL₀]; norm_num) (hker u₀ hu₀ hfix)
  exact spectral_eventual_no_splitting F f U hU hF hd z hz hcompact x y hx hy hne
    L c hc hbase u₀ hfix hL₀ u v hu hv (hno u₀ hu₀ hfix)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadialMatchedCanonicalNoSplitting
attribute [-instance] _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The actual finite-power canonical pencils cannot split a free symmetry root. -/

open Filter Topology Set
namespace DefocusingNLS
open ProfileCertificate
local notation "E₄" => (ℂ × ℂ) × (ℂ × ℂ)

noncomputable local instance canonicalNoSplitNormed_r788cc5_1 (R : ℝ) :
    NormedAddCommGroup (SpectralRadialObservationSpace R →L[ℂ] SpectralRadialObservationSpace R) := by
  let : NormedAddCommGroup (SpectralRadialObservationSpace R) := inferInstance
  let : NormedSpace ℂ (SpectralRadialObservationSpace R) := inferInstance
  exact ContinuousLinearMap.toNormedAddCommGroup
theorem radialMatchedCanonicalPencil_no_splitting_oai (hRou : RectangleRouche)
    (s : ℕ → ℕ) (hs : StrictMono s)
    (z : ℕ → ProfileMatchingBall) (z₀ : ProfileMatchingBall)
    (hz : Tendsto z atTop (𝓝 z₀))
    (hz₁ : z₀.val.1=0) (hz₀ : diskProfile (profileMatchingParameter z₀)=0)
    (hX : ∀ i, HasRadialExterior (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      (s i+radialInnerShootingThreshold) (radialShootingM (z i)) (Real.log innerBoundaryRadius))
    (hm : ∀ i, radialMatchingMap (s i) (z i)=0) (ell : ℕ)
    (Y Z : ℕ → ℂ → ℝ → E₄)
    (hY : ∀ i, IsCanonicalHolomorphicColumn
      (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z i))
      (s i+radialInnerShootingThreshold) (Real.log innerBoundaryRadius) (1,0) (Y i))
    (hZ : ∀ i, IsCanonicalHolomorphicColumn
      (radialShootingNu (s i+radialInnerShootingThreshold) (z i))
      ((ell*(ell+10) : ℕ) : ℂ) (radialShootingM (z i))
      (s i+radialInnerShootingThreshold) (Real.log innerBoundaryRadius) (0,1) (Z i))
    (R : ℝ) (hR : innerBoundaryRadius < R)
    (hLR : radialShootingR (profileMatchingParameter z₀) < R)
    (F : SpectralPenaltyFamily R (radialShootingR (profileMatchingParameter z₀)))
    (hmass : F.limitWeight.density=radialMatchedFreeMassFunction z₀)
    (lam₀ : ℂ) (hsym : (ell=0 ∧ (lam₀=0 ∨ lam₀=1)) ∨ (ell=1 ∧ lam₀=1/2))
    (hdet : spectralValueDet
      (spectralPhysicalValueMap (spectralFreePositivePhysical ell
        (radialShootingB (profileMatchingParameter z₀)) lam₀ R))
      (spectralPhysicalValueMap (spectralFreeNegativePhysical ell
        (radialShootingB (profileMatchingParameter z₀)) lam₀ R)) ≠ 0)
    (x y : ℕ → ℂ) (hx : Tendsto x atTop (𝓝 lam₀)) (hy : Tendsto y atTop (𝓝 lam₀))
    (hne : ∀ᶠ i in atTop, x i ≠ y i) :
    let hR₀ := (radialMatchedCore_radius_pos z₀).trans hLR
    let P := fun i lam => F.compactPencil ell hR₀ i
      (radialMatchedWeakOperator (s i) ell (z i) (hX i) (hm i) R hR₀ lam
        (radialMatchedCanonicalFlux (s i) (z i) R (Y i) (Z i) lam))
    ∀ u v : ℕ → SpectralRadialObservationSpace R,
      (∀ᶠ i in atTop, P i (x i) (u i)=u i ∧ u i ≠ 0) →
      (∀ᶠ i in atTop, P i (y i) (v i)=v i ∧ v i ≠ 0) → False := by
  dsimp only
  let hR₀ := (radialMatchedCore_radius_pos z₀).trans hLR
  let P := fun i lam => F.compactPencil ell hR₀ i
    (radialMatchedWeakOperator (s i) ell (z i) (hX i) (hm i) R hR₀ lam
      (radialMatchedCanonicalFlux (s i) (z i) R (Y i) (Z i) lam))
  let hc := radialMatchedFreeMassFunction_continuous s hs z z₀ hz hX hm
  let f := radialMatchedFreePencil ell z₀ hc R hLR F
  intro u v hu hv
  have hhalf : -(1/32 : ℝ) < lam₀.re := by
    rcases hsym with ⟨_,rfl | rfl⟩ | ⟨_,rfl⟩ <;> norm_num
  obtain ⟨U,hU,hlam,hfree,hBA⟩ := radialMatchedCanonical_analytic_neighborhood
    s hs z z₀ hz ell Y Z hY hZ R hR hLR lam₀ hhalf hdet
  have hP : TendstoLocallyUniformlyOn P f atTop U :=
    radialMatchedCanonicalPencil_locallyUniform s hs z z₀ hz hX hm ell Y Z hY hZ
      R hR hLR F U hU (fun w hw => (hfree w hw).1) (fun w hw => (hfree w hw).2)
  have hPd : ∀ᶠ i in atTop, DifferentiableOn ℂ (P i) U := by
    filter_upwards [hBA] with i hi w hw
    exact (radialMatchedPencil_analyticAt (s i) ell i (z i) (hX i) (hm i) R
      (radialShootingR (profileMatchingParameter z₀)) hR₀ F
      (radialMatchedCanonicalFlux (s i) (z i) R (Y i) (Z i)) w (hi w hw)).differentiableAt.differentiableWithinAt
  have hcomp : IsCompactOperator (f lam₀) :=
    F.limitPencil_compact ell (radialMatchedCore_radius_pos z₀) hLR _
  apply spectral_simple_limit_no_splitting P f U hU hP hPd lam₀ hlam hcomp
    x y hx hy hne u v hu hv
  · intro u₀ hne₀ hfix w hw
    exact radialMatchedFreePencil_kernel_line ell z₀ hz₁ hz₀ hc R hLR F hmass
      lam₀ hhalf.le hdet u₀ w hne₀ hfix hw
  · intro u₀ hne₀ hfix w
    exact radialMatchedFreePencil_no_chain hRou ell z₀ hz₁ hz₀ hc R hLR F hmass
      lam₀ hsym hdet u₀ w hne₀ hfix

end DefocusingNLS

end OAI
end

theorem solution : type_of% @OAI.DefocusingNLS.radialMatchedCanonicalPencil_no_splitting_oai := @OAI.DefocusingNLS.radialMatchedCanonicalPencil_no_splitting_oai
