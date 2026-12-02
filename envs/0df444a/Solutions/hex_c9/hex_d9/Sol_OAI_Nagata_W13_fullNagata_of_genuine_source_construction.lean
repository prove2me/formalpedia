-- Prove2me | solution 1 for OAI.Nagata.W13.fullNagata_of_genuine_source_construction
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T09:58:01.468887+00:00
-- url     : https://prove2.me/submissions/802597cd-a1af-4e28-b483-71b1aa58777c

import Lean
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Action.Units
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Monomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Definitions.hex_e1.hex_88.Def_Nagata
import Definitions.hex_4c.hex_9a.Def_NagataCurves
import Definitions.hex_0e.hex_6c.Def_OAIQ540NAGB000

section
-- module Solutions.OAIQ540NAG.Compat
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
/-- Mathlib d13f23b's `MvPolynomial.monomial_mul_monomial`; ours is `MvPolynomial.monomial_mul`. -/
theorem _root_.MvPolynomial.monomial_mul_monomial {σ R : Type*} [CommSemiring R] {s s' : σ →₀ ℕ}
    {a b : R} : MvPolynomial.monomial s a * MvPolynomial.monomial s' b =
      MvPolynomial.monomial (s + s') (a * b) := MvPolynomial.monomial_mul
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AffineMultiplicity
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Affine maximal ideals, local rings, and multiplicity predicates
-/

section

/-!
# Affine polynomial multiplicity lower bounds
-/

namespace Nagata.AffineMultiplicity

variable {σ K : Type*} [CommRing K]

/-- Multiplication adds lower bounds for affine vanishing order. -/
theorem orderAtLeast_mul {p : σ → K} {m n : ℕ} {f g : MvPolynomial σ K}
    (hf : orderAtLeast p m f) (hg : orderAtLeast p n g) :
    orderAtLeast p (m + n) (f * g) := by
  change f * g ∈ pointIdeal p ^ (m + n)
  rw [pow_add]
  exact Ideal.mul_mem_mul hf hg

/-- An isomorphism of polynomial coordinate rings carrying evaluation at `q`
to evaluation at `p` carries the actual point ideal to the actual point ideal. -/
theorem pointIdeal_map_of_eval_compatible {τ : Type*}
    (p : σ → K) (q : τ → K)
    (e : MvPolynomial σ K ≃+* MvPolynomial τ K)
    (h : ∀ f, MvPolynomial.eval q (e f) = MvPolynomial.eval p f) :
    Ideal.map e (pointIdeal p) = pointIdeal q := by
  ext g
  rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [pointIdeal_mem_iff, h]
    exact (pointIdeal_mem_iff p f).mp hf
  · intro hg
    refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
    rw [pointIdeal_mem_iff, ← h, e.apply_symm_apply]
    exact (pointIdeal_mem_iff q g).mp hg

/-- Algebraic coordinate-ring isomorphisms preserve ideal-power multiplicity.
The compatibility hypothesis concerns evaluation, not any order bound. -/
theorem orderAtLeast_equiv_iff {τ : Type*}
    (p : σ → K) (q : τ → K)
    (e : MvPolynomial σ K ≃+* MvPolynomial τ K)
    (h : ∀ f, MvPolynomial.eval q (e f) = MvPolynomial.eval p f)
    (m : ℕ) (f : MvPolynomial σ K) :
    orderAtLeast q m (e f) ↔ orderAtLeast p m f := by
  unfold orderAtLeast
  rw [← pointIdeal_map_of_eval_compatible p q e h, ← Ideal.map_pow]
  exact Ideal.apply_mem_of_equiv_iff

end Nagata.AffineMultiplicity

end

section

/-!
# Affine polynomial order and the actual local ring

The crucial contraction statement uses primary powers of a maximal ideal.
It is false for arbitrary powers of a prime ideal. All required maximality
hypotheses are proved for the evaluation ideals used here.
-/

namespace Nagata.AffineMultiplicity

section MaximalIdeal

variable {R : Type*} [CommRing R] (I : Ideal R) (hI : I.IsMaximal)

include hI

theorem maximalIdeal_power_radical {m : ℕ} (hm : m ≠ 0) :
    (I ^ m).radical = I := by
  rw [Ideal.radical_pow I hm, hI.isPrime.radical]

theorem maximalIdeal_power_isPrimary {m : ℕ} (hm : m ≠ 0) :
    (I ^ m).IsPrimary := by
  apply Ideal.isPrimary_of_isMaximal_radical
  rwa [maximalIdeal_power_radical I hI hm]

theorem maximalIdeal_power_comap_map
    [I.IsPrime] (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.AtPrime S I] (m : ℕ) :
    Ideal.comap (algebraMap R S) (Ideal.map (algebraMap R S) (I ^ m)) = I ^ m := by
  by_cases hm : m = 0
  · simp [hm, Ideal.map_top]
  apply IsLocalization.under_map_of_isPrimary_disjoint I.primeCompl S
    (maximalIdeal_power_isPrimary I hI hm)
  apply Set.disjoint_left.mpr
  intro x hx hxm
  exact hx (Ideal.pow_le_self hm hxm)

/-- Affine maximal-ideal power membership equals membership after passing to
the actual local ring at that ideal. -/
theorem maximalIdeal_power_localization_iff
    [I.IsPrime] (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.AtPrime S I] [IsLocalRing S] (m : ℕ) (f : R) :
    algebraMap R S f ∈ IsLocalRing.maximalIdeal S ^ m ↔ f ∈ I ^ m := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I S, ← Ideal.map_pow]
  change f ∈ Ideal.comap (algebraMap R S) (Ideal.map (algebraMap R S) (I ^ m)) ↔ _
  rw [maximalIdeal_power_comap_map I hI S m]

end MaximalIdeal

section AffinePoint

variable {σ F : Type*} [Field F]

/-- The affine ideal-power definition is faithfully identified with local
maximal-ideal power membership; no extra geometric assumption is used. -/
theorem localOrderAtLeast_iff (p : σ → F) (m : ℕ) (f : MvPolynomial σ F) :
    localOrderAtLeast p m f ↔ orderAtLeast p m f :=
  maximalIdeal_power_localization_iff (pointIdeal p) (pointIdeal_isMaximal p)
    (PointLocalRing p) m f

end AffinePoint

end Nagata.AffineMultiplicity

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AnalyticFactorization
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic factorization, punctured identities, and holomorphic divisibility
-/

section

/-! Genuine holomorphic division used in the collision argument. No Rouché theorem
or assumption of holomorphic quotients appears in these statements. -/

namespace Nagata.W19

open scoped BigOperators Topology
open Filter Set

/-- The divided slope of an analytic function extends analytically at its center. -/
theorem analyticOnNhd_dslope {U : Set ℂ} {h : ℂ → ℂ}
    (hh : AnalyticOnNhd ℂ h U) (a : ℂ) (ha : a ∈ U) :
    AnalyticOnNhd ℂ (dslope h a) U := by
  intro z hz
  by_cases hza : z = a
  · subst z
    obtain ⟨P, hP⟩ := hh a ha
    exact ⟨P.fslope, hP.has_fpower_series_dslope_fslope⟩
  · have hquot : AnalyticAt ℂ (fun w => (h w - h a) / (w - a)) z :=
      ((hh z hz).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
        (sub_ne_zero.mpr hza)
    apply hquot.congr
    filter_upwards [isOpen_ne.mem_nhds hza] with w hw
    simp [dslope_of_ne h hw, slope, div_eq_mul_inv, smul_eq_mul, mul_comm]

/-- Divide out one centered zero while preserving holomorphicity on an open set. -/
theorem exists_analytic_centered_factor
    {U : Set ℂ} (hU : IsOpen U) (h : ℂ → ℂ)
    (hh : AnalyticOnNhd ℂ h U) (a : ℂ) (ha : a ∈ U)
    (k : ℕ) (ho : (k : ℕ∞) ≤ analyticOrderAt h a) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧
      ∀ z, h z = (z - a) ^ k * g z := by
  induction k generalizing h with
  | zero => exact ⟨h, hh, fun z => by simp⟩
  | succ k ih =>
    have hzero : h a = 0 := by
      apply apply_eq_zero_of_analyticOrderAt_ne_zero
      intro hz
      rw [hz] at ho
      simp at ho
    let g := dslope h a
    have hg : AnalyticOnNhd ℂ g U := analyticOnNhd_dslope hh a ha
    have heq : ∀ z, h z = (z - a) * g z := by
      intro z
      simpa [g, hzero, smul_eq_mul] using (sub_smul_dslope h a z).symm
    have hfun : h = (fun z => z - a) * g := funext heq
    have hlin : analyticOrderAt (fun z : ℂ => z - a) a = 1 := by
      simp
    have horder : analyticOrderAt h a = 1 + analyticOrderAt g a := by
      rw [hfun, analyticOrderAt_mul (by fun_prop)
        (hg.differentiableOn.analyticAt (hU.mem_nhds ha)), hlin]
    have hgo : (k : ℕ∞) ≤ analyticOrderAt g a := by
      rw [horder] at ho
      apply (ENat.add_le_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp
      simpa [Nat.cast_add, add_comm] using ho
    obtain ⟨G, hG, heG⟩ := ih g hg hgo
    refine ⟨G, hG, fun z => ?_⟩
    rw [heq z, heG z, pow_succ]
    ac_rfl

/-- A factor nonvanishing at a point contributes zero to analytic vanishing order. -/
theorem analytic_order_of_nonvanishing_analytic_factor
    {U : Set ℂ} (hU : IsOpen U) {h g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g U) {a b : ℂ} (hb : b ∈ U)
    (hab : b ≠ a) (k : ℕ) (heq : ∀ z, h z = (z - a) ^ k * g z) :
    analyticOrderAt h b = analyticOrderAt g b := by
  have hfun : h = (fun z => (z - a) ^ k) * g := funext heq
  have hfac : AnalyticAt ℂ (fun z => (z - a) ^ k) b := by fun_prop
  rw [hfun, analyticOrderAt_mul hfac (hg.differentiableOn.analyticAt (hU.mem_nhds hb))]
  have hz : analyticOrderAt (fun z => (z - a) ^ k) b = 0 :=
    hfac.analyticOrderAt_eq_zero.mpr (pow_ne_zero k (sub_ne_zero.mpr hab))
  rw [hz, zero_add]

/-- Simultaneously divide out finitely many distinct centers with prescribed order. -/
theorem exists_analytic_finset_factorization
    {I : Type*} (s : Finset I) {U : Set ℂ} (hU : IsOpen U)
    (h : ℂ → ℂ) (hh : AnalyticOnNhd ℂ h U)
    (ξ : I → ℂ) (hξ : Function.Injective ξ) (hmem : ∀ i ∈ s, ξ i ∈ U)
    (k : ℕ) (ho : ∀ i ∈ s, (k : ℕ∞) ≤ analyticOrderAt h (ξ i)) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧
      ∀ z, h z = (∏ i ∈ s, (z - ξ i) ^ k) * g z := by
  classical
  induction s using Finset.induction_on generalizing h with
  | empty => exact ⟨h, hh, fun z => by simp⟩
  | @insert i s his ih =>
    obtain ⟨g, hg, hfg⟩ := exists_analytic_centered_factor hU h hh (ξ i)
      (hmem i (Finset.mem_insert_self i s)) k (ho i (Finset.mem_insert_self i s))
    have hmems : ∀ j ∈ s, ξ j ∈ U := fun j hj =>
      hmem j (Finset.mem_insert_of_mem hj)
    have hgos : ∀ j ∈ s, (k : ℕ∞) ≤ analyticOrderAt g (ξ j) := by
      intro j hj
      have hji : ξ j ≠ ξ i := hξ.ne (fun e => his (e ▸ hj))
      rw [← analytic_order_of_nonvanishing_analytic_factor hU hg (hmems j hj) hji k hfg]
      exact ho j (Finset.mem_insert_of_mem hj)
    obtain ⟨G, hG, heG⟩ := ih g hg hmems hgos
    refine ⟨G, hG, fun z => ?_⟩
    rw [hfg z, heG z, Finset.prod_insert his, mul_assoc]

/-- Interface consumed by the holomorphic collision estimate. -/
theorem exists_analytic_factorization
    {q : ℕ} {U : Set ℂ} (hU : IsOpen U) (h : ℂ → ℂ)
    (hh : AnalyticOnNhd ℂ h U) (ξ : Fin q → ℂ)
    (hξ : Function.Injective ξ) (hmem : ∀ i, ξ i ∈ U)
    (k : ℕ) (ho : ∀ i, (k : ℕ∞) ≤ analyticOrderAt h (ξ i)) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g U ∧
      ∀ z, h z = (∏ i, (z - ξ i) ^ k) * g z := by
  exact exists_analytic_finset_factorization Finset.univ hU h hh ξ hξ
    (fun i _ => hmem i) k (fun i _ => ho i)

end Nagata.W19

end

section

/-! Holomorphic wrappers for the checked analytic factorization core. -/
namespace Nagata.W19
open scoped BigOperators

/-- Interface consumed by the holomorphic collision estimate. -/
theorem exists_holomorphic_factorization
    {q : ℕ} {U : Set ℂ} (hU : IsOpen U) (h : ℂ → ℂ)
    (hh : DifferentiableOn ℂ h U) (ξ : Fin q → ℂ)
    (hξ : Function.Injective ξ) (hmem : ∀ i, ξ i ∈ U)
    (k : ℕ) (ho : ∀ i, (k : ℕ∞) ≤ analyticOrderAt h (ξ i)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧
      ∀ z, h z = (∏ i, (z - ξ i) ^ k) * g z := by
  obtain ⟨g, hg, heq⟩ := exists_analytic_factorization hU h
    (hh.analyticOnNhd hU) ξ hξ hmem k ho
  exact ⟨g, hg.differentiableOn, heq⟩

end Nagata.W19

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AnalyticScaling
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic jet composition, normal scaling, and normal velocity limits; Preservation of local order by variable analytic units
-/

section

/-!
# Analytic Taylor order and local coordinate changes

`HasAnalyticOrderAtLeast` refers to an actual convergent local multilinear
power-series expansion, with every coefficient of degree below m zero.
The expansion is existential: multilinear expansions need not be
symmetric or unique, unlike their diagonal homogeneous polynomials.
-/

noncomputable section
namespace Nagata.Workers.W28

open scoped Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Low Taylor coefficients of the outer series remain zero after substitution. -/
theorem comp_coeff_eq_zero_below
    (q : FormalMultilinearSeries 𝕜 F G) (p : FormalMultilinearSeries 𝕜 E F)
    (m : ℕ) (hq : ∀ n < m, q n = 0) :
    ∀ n < m, (q.comp p) n = 0 := by
  intro n hn
  ext v
  simp only [FormalMultilinearSeries.comp, sum_apply,
    FormalMultilinearSeries.compAlongComposition_apply,
    zero_apply]
  apply Finset.sum_eq_zero
  intro c hc
  rw [hq c.length (lt_of_le_of_lt c.length_le hn)]
  rfl

/-- Analytic substitution preserves the lower bound on Taylor order. -/
theorem HasAnalyticOrderAtLeast.comp {g : F → G} {f : E → F} {x : E} {m : ℕ}
    (hg : HasAnalyticOrderAtLeast (𝕜 := 𝕜) g (f x) m)
    (hf : AnalyticAt 𝕜 f x) :
    HasAnalyticOrderAtLeast (𝕜 := 𝕜) (g ∘ f) x m := by
  obtain ⟨q, hq, hzero⟩ := hg
  obtain ⟨p, hp⟩ := hf
  exact ⟨q.comp p, hq.comp hp, comp_coeff_eq_zero_below q p m hzero⟩

/-- Taylor vanishing depends only on the actual local function germ. -/
theorem HasAnalyticOrderAtLeast.congr {f g : E → F} {x : E} {m : ℕ}
    (hf : HasAnalyticOrderAtLeast (𝕜 := 𝕜) f x m)
    (hfg : f =ᶠ[𝓝 x] g) : HasAnalyticOrderAtLeast (𝕜 := 𝕜) g x m := by
  obtain ⟨p, hp, hzero⟩ := hf
  exact ⟨p, hp.congr hfg, hzero⟩

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology

/-- The actual nonlinear defining equation has divided normal displacement
converging to its actual derivative applied to the chosen affine velocity. -/
theorem normal_equation_affine_velocity_limit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : E → ℂ) (L : E →L[ℂ] ℂ) (p V : E)
    (hG : HasFDerivAt G L p) (hp : G p = 0) :
    Filter.Tendsto (fun s : ℂ => s⁻¹ * G (p + s • V)) (𝓝[≠] 0) (𝓝 (L V)) := by
  have hm : HasDerivAt (fun s : ℂ => p + s • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add p
  have hd : HasDerivAt (fun s : ℂ => G (p + s • V)) (L V) 0 := by
    have hh : HasFDerivAt G L (p + (0 : ℂ) • V) := by simpa using hG
    exact hh.comp_hasDerivAt 0 hm
  simpa only [zero_add, zero_smul, add_zero, hp, sub_zero, smul_eq_mul] using
    hd.tendsto_slope_zero

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28

theorem analyticNormalScale_analyticAt (s : ℂ) (x : ℂ × ℂ) :
    AnalyticAt ℂ (analyticNormalScale s) x := by
  have hh := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x).const_smul (c := s)
  exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x).prod (by
    simpa only [Pi.smul_def, smul_eq_mul, ContinuousLinearMap.coe_snd'] using hh)

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AnalyticJets
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic scalar families, moving jets, and cofinite jet limits
-/

section

/-!
# Cofinite parameter specialization of actual derivative jets
-/

namespace Nagata.Workers.W17

open Filter
open scoped Topology

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace V] [T2Space V] [Zero V]

/-- Local version: only a neighborhood of the limiting parameter is needed. -/
theorem continuous_value_zero_of_eventually_cofinite
    (f : 𝕜 → V) (x : 𝕜) (exceptional : Finset 𝕜)
    (hf : ContinuousAt f x)
    (hzero : ∀ᶠ s in 𝓝 x, s ∉ exceptional → f s = 0) : f x = 0 := by
  have he : ∀ᶠ s in 𝓝[≠] x, s ∉ exceptional :=
    exceptional.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite x)
  have hlocal : ∀ᶠ s in 𝓝[≠] x, s ∉ exceptional → f s = 0 :=
    hzero.filter_mono nhdsWithin_le_nhds
  have hz : f =ᶠ[𝓝[≠] x] fun _ => 0 :=
    (he.and hlocal).mono fun s hs => hs.2 hs.1
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hz

variable {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The source application: the holomorphic family and its jet identities
need only hold near the limiting parameter outside finitely many values. -/
theorem local_cofinite_moving_derivative_jets
    (family : 𝕜 → E → F) (center : 𝕜 → E) (x : 𝕜)
    (exceptional : Finset 𝕜) (m : Nat)
    (hcontinuous : ∀ n < m,
      ContinuousAt (fun s => iteratedFDeriv 𝕜 n (family s) (center s)) x)
    (hjets : ∀ᶠ s in 𝓝 x, s ∉ exceptional → ∀ n < m,
      iteratedFDeriv 𝕜 n (family s) (center s) = 0) :
    ∀ n < m, iteratedFDeriv 𝕜 n (family x) (center x) = 0 := by
  intro n hn
  exact continuous_value_zero_of_eventually_cofinite
    (fun s => iteratedFDeriv 𝕜 n (family s) (center s)) x exceptional
    (hcontinuous n hn) (hjets.mono fun s hs hE => hs hE n hn)

end Nagata.Workers.W17

end

section

/-! Vanishing derivatives imply genuine Taylor order in characteristic zero.
Multilinear expansions need not be symmetric; only their diagonals are forced
zero. Erasing those low diagonal-zero maps produces the required expansion. -/

noncomputable section
namespace Nagata.Workers.W17
open Nagata.Workers.W28

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- The diagonal of a Taylor coefficient vanishes when its derivative does. -/
theorem powerSeries_diagonal_zero_of_iteratedFDeriv_zero
    {f : E → F} {x : E} {p : FormalMultilinearSeries 𝕜 E F} {n : ℕ}
    (hp : HasFPowerSeriesAt f p x) (hn : iteratedFDeriv 𝕜 n f x = 0) (v : E) :
    p n (fun _ => v) = 0 := by
  obtain ⟨r, hr⟩ := hp
  have he := hr.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin n => v)
  have hz : n.factorial • p n (fun _ => v) = 0 := by
    simpa only [hn, zero_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using he.symm
  have hz' : (n.factorial : 𝕜) • p n (fun _ => v) = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul] using hz
  exact (smul_eq_zero.mp hz').resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- Actual analytic derivatives detect the existential convergent Taylor order. -/
theorem analytic_order_of_iteratedFDeriv_zero
    {f : E → F} {x : E} (hf : AnalyticAt 𝕜 f x) (m : ℕ)
    (hz : ∀ n < m, iteratedFDeriv 𝕜 n f x = 0) :
    HasAnalyticOrderAtLeast (𝕜 := 𝕜) f x m := by
  obtain ⟨p, r, hp⟩ := hf
  let q : FormalMultilinearSeries 𝕜 E F := fun n => if n < m then 0 else p n
  have hnorm : ∀ n, ‖q n‖ ≤ ‖p n‖ := by
    intro n
    by_cases hn : n < m
    · simp [q, hn]
    · simp [q, hn]
  have hdiag : ∀ n v, q n (fun _ => v) = p n (fun _ => v) := by
    intro n v
    by_cases hn : n < m
    · simp [q, hn, powerSeries_diagonal_zero_of_iteratedFDeriv_zero
        hp.hasFPowerSeriesAt (hz n hn) v]
    · simp [q, hn]
  refine ⟨q, ⟨r, ?_⟩, ?_⟩
  · refine ⟨hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le hnorm), hp.r_pos, ?_⟩
    intro y hy
    simpa only [hdiag] using hp.hasSum hy
  · intro n hn
    simp [q, hn]

end Nagata.Workers.W17

end
end

section

/-!
# Removing a nonzero scalar from analytic order conditions

This is the analytic order step used after dividing the substituted family
by s^u for a fixed nonzero parameter s. It uses actual convergent multilinear
power-series expansions and does not assume a multiplicity invariance field.
-/

namespace Nagata.Workers.W17

open Nagata.Workers.W28

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Multiplication by a constant preserves lower Taylor order. -/
theorem analytic_order_const_smul {f : E → F} {x : E} {m : Nat}
    (hf : HasAnalyticOrderAtLeast (𝕜 := 𝕜) f x m) (c : 𝕜) :
    HasAnalyticOrderAtLeast (𝕜 := 𝕜) (c • f) x m := by
  obtain ⟨p, hp, hz⟩ := hf
  refine ⟨c • p, hp.const_smul, ?_⟩
  intro n hn
  simp [hz n hn]

/-- A nonzero scalar preserves and reflects analytic Taylor order. -/
theorem analytic_order_const_smul_iff (f : E → F) (x : E) (m : Nat)
    (c : 𝕜) (hc : c ≠ 0) :
    HasAnalyticOrderAtLeast (𝕜 := 𝕜) (c • f) x m ↔
      HasAnalyticOrderAtLeast (𝕜 := 𝕜) f x m := by
  constructor
  · intro h
    have hi := analytic_order_const_smul h c⁻¹
    simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hi
  · intro h
    exact analytic_order_const_smul h c

/-- Scalar multiplication of a scalar-valued section in a local frame. -/
theorem analytic_order_const_mul_iff (f : E → 𝕜) (x : E) (m : Nat)
    (c : 𝕜) (hc : c ≠ 0) :
    HasAnalyticOrderAtLeast (𝕜 := 𝕜) (fun y => c * f y) x m ↔
      HasAnalyticOrderAtLeast (𝕜 := 𝕜) f x m :=
  analytic_order_const_smul_iff f x m c hc

end Nagata.Workers.W17

end

section

/-!
# Continuity of derivative jets in a joint analytic family

The derivatives here are taken in the fiber variable only. Parameterized
Fréchet differentiation proves that they depend smoothly on both variables,
so a continuous moving center gives precisely the continuity needed for the
cofinite central-limit theorem. No derivative-continuity field is assumed.
-/

namespace Nagata.Workers.W17

open scoped ContDiff

variable {𝕜 P E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup P] [NormedSpace 𝕜 P]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Fiber-variable iterated derivatives of a jointly smooth family are
jointly smooth, proved by parameterized differentiation. -/
theorem contDiffAt_parameter_iteratedFDeriv
    (family : P → E → F) (p : P × E)
    (hf : ContDiffAt 𝕜 ∞ (Function.uncurry family) p) (n : Nat) :
    ContDiffAt 𝕜 ∞ (fun q : P × E => iteratedFDeriv 𝕜 n (family q.1) q.2) p := by
  induction n with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.coe_coe'', Function.uncurry_def] using
      hf.continuousLinearMap_comp
        ((continuousMultilinearCurryFin0 𝕜 E F).symm :
          F →L[𝕜] E [×0]→L[𝕜] F)
  | succ n ih =>
    have hprojection : ContDiffAt 𝕜 ∞
        (fun q : (P × E) × E => (q.1.1, q.2)) (p, p.2) :=
      contDiffAt_fst.fst.prodMk contDiffAt_snd
    have hjoint : ContDiffAt 𝕜 ∞
        (fun q : (P × E) × E => iteratedFDeriv 𝕜 n (family q.1.1) q.2) (p, p.2) :=
      by
        have ih' : ContDiffAt 𝕜 ∞
            (fun q : P × E => iteratedFDeriv 𝕜 n (family q.1) q.2) (p.1, p.2) := by
          simpa only [Prod.eta] using ih
        simpa only [Function.comp_def] using ih'.comp (p, p.2) hprojection
    have hd : ContDiffAt 𝕜 ∞
        (fun q : P × E => fderiv 𝕜 (iteratedFDeriv 𝕜 n (family q.1)) q.2) p :=
      hjoint.fderiv contDiffAt_snd (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def] using
      (continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin (n + 1) => E) F).symm.contDiff.contDiffAt.comp
        p hd

/-- Joint analyticity supplies continuity of all ordinary fiber jets along
any continuous moving center. -/
theorem analytic_moving_derivative_continuousAt [CompleteSpace F]
    (family : P → E → F) (center : P → E) (s₀ : P)
    (hf : AnalyticAt 𝕜 (Function.uncurry family) (s₀, center s₀))
    (hc : ContinuousAt center s₀) (n : Nat) :
    ContinuousAt (fun s => iteratedFDeriv 𝕜 n (family s) (center s)) s₀ := by
  have hpartial : ContinuousAt
      (fun q : P × E => iteratedFDeriv 𝕜 n (family q.1) q.2) (s₀, center s₀) :=
    (contDiffAt_parameter_iteratedFDeriv family (s₀, center s₀) hf.contDiffAt n).continuousAt
  have hcurve : ContinuousAt (fun s : P => (s, center s)) s₀ :=
    continuousAt_id.prodMk hc
  simpa only [Function.comp_def] using hpartial.comp (f := fun s : P => (s, center s)) hcurve

/-- Thus actual cofinite jet vanishing specializes in a jointly analytic
family without any separately assumed derivative-continuity hypothesis. -/
theorem analytic_local_cofinite_moving_derivative_jets [CompleteSpace F]
    (family : 𝕜 → E → F) (center : 𝕜 → E) (s₀ : 𝕜)
    (exceptional : Finset 𝕜) (m : Nat)
    (hf : AnalyticAt 𝕜 (Function.uncurry family) (s₀, center s₀))
    (hc : ContinuousAt center s₀)
    (hjets : ∀ᶠ s in nhds s₀, s ∉ exceptional → ∀ n < m,
      iteratedFDeriv 𝕜 n (family s) (center s) = 0) :
    ∀ n < m, iteratedFDeriv 𝕜 n (family s₀) (center s₀) = 0 := by
  exact local_cofinite_moving_derivative_jets family center s₀ exceptional m
    (fun n _ => analytic_moving_derivative_continuousAt family center s₀ hf hc n) hjets

end Nagata.Workers.W17

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_PolynomialJets
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Two-generator ideal powers, monomial membership, and polynomial jet ideals
-/

section

/-!
# Membership in a monomial ideal
-/

namespace Nagata.Workers.W30

open MvPolynomial
open scoped Pointwise

variable {σ R : Type*} [CommRing R]

/-- A polynomial lies in a monomial ideal iff each support exponent dominates
one of the generating exponents. -/
theorem mem_monomial_span_iff {p : MvPolynomial σ R} {s : Set (σ →₀ ℕ)} :
    p ∈ Ideal.span ((fun a => monomial a (1 : R)) '' s) ↔
      ∀ a ∈ p.support, ∃ g ∈ s, g ≤ a := by
  classical
  let J : Ideal (MvPolynomial σ R) :=
    { carrier := {f | ∀ a ∈ f.support, ∃ g ∈ s, g ≤ a}
      add_mem' {x y} hx hy a ha :=
        (Finset.mem_union.mp (Finsupp.support_add ha)).elim (hx a) (hy a)
      zero_mem' := by simp
      smul_mem' x y hy a ha := by
        change a ∈ (x*y).support at ha
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
        obtain ⟨g,hg,hgv⟩ := hy v hv
        exact ⟨g,hg,hgv.trans (le_add_of_nonneg_left zero_le)⟩ }
  change _ ↔ p ∈ J
  constructor
  · suffices Ideal.span ((fun a => monomial a (1 : R)) '' s) ≤ J from @this p
    rw [Ideal.span_le]
    rintro _ ⟨g,hg,rfl⟩ a ha
    have heq : a = g := Finset.mem_singleton.mp (support_monomial_subset ha)
    exact ⟨g,hg,heq ▸ le_rfl⟩
  · intro hp
    rw [p.as_sum]
    apply Submodule.sum_mem _
    intro a ha
    obtain ⟨g,hg,hga⟩ := hp a ha
    obtain ⟨c,hc⟩ := le_iff_exists_add.mp hga
    have hgen : monomial g (1:R) ∈ Ideal.span ((fun a => monomial a (1:R)) '' s) :=
      Ideal.subset_span ⟨g,hg,rfl⟩
    have hprod := Ideal.mul_mem_left _ (monomial c (p.coeff a)) hgen
    simpa [monomial_mul_monomial, hc, add_comm] using hprod

end Nagata.Workers.W30

end

section

/-!
# The monomial exponent arithmetic behind `(x^q,y)^m`
-/

namespace Nagata.Workers.W30

/-- A generator divides precisely when the exponent escapes the finite jet region. -/
theorem generatorDivides_iff {q m ell b : Nat} :
    GeneratorDivides q m ell b ↔ m ≤ b ∨ q * (m - b) ≤ ell := by
  constructor
  · rintro ⟨k, hkm, hell, hkb⟩
    right
    have hsub : m - b ≤ m - k := by omega
    exact Nat.le_trans (Nat.mul_le_mul_left q hsub) hell
  · rintro (hmb | hell)
    · exact ⟨m, Nat.le_refl m, by simp, hmb⟩
    · by_cases hbm : b ≤ m
      · exact ⟨b, hbm, hell, Nat.le_refl b⟩
      · exact ⟨m, Nat.le_refl m, by simp, by omega⟩

/-- The complement of the monomial-generator divisibility region is exactly
`I={(ell,b):b < m,ell<q*(m-b)}` from the manuscript. -/
theorem not_generatorDivides_iff {q m ell b : Nat} :
    ¬ GeneratorDivides q m ell b ↔ b < m ∧ ell < q * (m - b) := by
  rw [generatorDivides_iff]
  omega

end Nagata.Workers.W30

end

section

/-! An explicit generator formula for a power of a two-generated ideal. -/

namespace Nagata.Workers.W30

open scoped Pointwise

variable {A : Type*} [CommRing A]

/-- The products of `m` choices from `{x,y}` are precisely `x^(m-k)*y^k`. -/
theorem pair_set_pow (x y : A) (m : ℕ) :
    ({x,y} : Set A) ^ m = {z | ∃ k ≤ m, z = x ^ (m - k) * y ^ k} := by
  induction m with
  | zero =>
    ext z
    simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext z
    simp only [Set.mem_mul, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ⟨k, hk, rfl⟩, c, hc, rfl⟩
      rcases hc with rfl | rfl
      · refine ⟨k, by omega, ?_⟩
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub, pow_succ]
        ac_rfl
      · refine ⟨k + 1, by omega, ?_⟩
        rw [Nat.add_sub_add_right, pow_succ]
        ac_rfl
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero =>
        refine ⟨x ^ m * y ^ 0, ⟨0, Nat.zero_le m, by simp⟩, x, Or.inl rfl, ?_⟩
        simp [pow_succ]
      | succ k =>
        refine ⟨x ^ (m - k) * y ^ k, ⟨k, by omega, rfl⟩, y, Or.inr rfl, ?_⟩
        rw [Nat.add_sub_add_right, pow_succ]
        ac_rfl

/-- Exact generating set for the genuine ideal power. -/
theorem pair_ideal_pow (x y : A) (m : ℕ) :
    (Ideal.span {x,y}) ^ m =
      Ideal.span {z | ∃ k ≤ m, z = x ^ (m - k) * y ^ k} := by
  rw [Ideal.span, Submodule.span_pow, pair_set_pow]

end Nagata.Workers.W30

end

section

namespace Nagata.Workers.W30

lemma exponentPair_eta (a : Fin 2 →₀ ℕ) : exponentPair (a 0) (a 1) = a := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp

lemma exponentPair_le_iff {ell b : ℕ} {a : Fin 2 →₀ ℕ} :
    exponentPair ell b ≤ a ↔ ell ≤ a 0 ∧ b ≤ a 1 := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0,h1⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h0
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      simpa using h1

end Nagata.Workers.W30

end

section

/-! The actual ideal `(X^q,Y)^m` and its finite coefficient conditions. -/

namespace Nagata.Workers.W30

open MvPolynomial

variable {R : Type*} [CommRing R]

lemma monomial_exponentPair (ell b : ℕ) :
    (monomial (exponentPair ell b) 1 : Bivariate R) = X 0 ^ ell * X 1 ^ b := by
  rw [exponentPair, monomial_add_single, ← X_pow_eq_monomial]

/-- The ordinary power ideal is exactly the monomial ideal with these generators. -/
theorem collisionIdeal_eq_monomial_span (q m : ℕ) :
    collisionIdeal R q m =
      Ideal.span ((fun a => monomial a (1 : R)) '' collisionGenerators q m) := by
  rw [collisionIdeal, pair_ideal_pow]
  congr 1
  ext p
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨exponentPair (q * (m-k)) k, ⟨k,hk,rfl⟩, ?_⟩
    simp only [monomial_exponentPair, pow_mul]
  · rintro ⟨a, ⟨k,hk,rfl⟩, rfl⟩
    exact ⟨k,hk, by simp only [monomial_exponentPair, pow_mul]⟩

lemma exists_collisionGenerator_le_iff (q m : ℕ) (a : Fin 2 →₀ ℕ) :
    (∃ g ∈ collisionGenerators q m, g ≤ a) ↔ GeneratorDivides q m (a 0) (a 1) := by
  constructor
  · rintro ⟨g, ⟨k,hk,rfl⟩, hle⟩
    exact ⟨k,hk,(exponentPair_le_iff.mp hle).1,(exponentPair_le_iff.mp hle).2⟩
  · rintro ⟨k,hk,h0,h1⟩
    exact ⟨exponentPair (q*(m-k)) k, ⟨k,hk,rfl⟩, exponentPair_le_iff.mpr ⟨h0,h1⟩⟩

/-- Membership in the genuine ideal power is the support divisibility criterion. -/
theorem mem_collisionIdeal_iff_support (q m : ℕ) (p : Bivariate R) :
    p ∈ collisionIdeal R q m ↔
      ∀ a ∈ p.support, GeneratorDivides q m (a 0) (a 1) := by
  rw [collisionIdeal_eq_monomial_span, mem_monomial_span_iff]
  simp only [exists_collisionGenerator_le_iff]

/-- The exact coefficient-vanishing characterization of `(X^q,Y)^m`.
No positive-parameter assumption is needed, including the zero ideal-power case. -/
theorem mem_collisionIdeal_iff_coefficients (q m : ℕ) (p : Bivariate R) :
    p ∈ collisionIdeal R q m ↔
      ∀ b < m, ∀ ell < q * (m-b), p.coeff (exponentPair ell b) = 0 := by
  rw [mem_collisionIdeal_iff_support]
  constructor
  · intro h b hb ell hell
    by_contra hne
    have hm := h (exponentPair ell b) (mem_support_iff.mpr hne)
    exact (not_generatorDivides_iff.mpr ⟨hb,hell⟩) (by simpa using hm)
  · intro h a ha
    by_contra hn
    obtain ⟨hb,hell⟩ := not_generatorDivides_iff.mp hn
    have heq := h (a 1) hb (a 0) hell
    rw [exponentPair_eta] at heq
    exact (mem_support_iff.mp ha) heq

end Nagata.Workers.W30

end

section

/-! The ordinary bivariate maximal-ideal specialization of the collision ideal. -/

namespace Nagata.Workers.W30

open MvPolynomial

variable {R : Type*} [CommRing R]

lemma range_X_fin_two :
    Set.range (X : Fin 2 → Bivariate R) = {X 0, X 1} := by
  ext p
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Or.inl rfl
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

/-- Membership in the ordinary origin maximal ideal to power `m` is exactly
vanishing of every coefficient of total degree less than `m`. -/
theorem mem_originIdeal_pow_iff (m : ℕ) (p : Bivariate R) :
    p ∈ (Ideal.span (Set.range (X : Fin 2 → Bivariate R))) ^ m ↔
      ∀ ell b : ℕ, ell + b < m → p.coeff (exponentPair ell b) = 0 := by
  have hbase := mem_collisionIdeal_iff_coefficients (R := R) 1 m p
  simp only [collisionIdeal, pow_one, Nat.one_mul, range_X_fin_two] at hbase ⊢
  rw [hbase]
  constructor
  · intro h ell b hlt
    exact h b (by omega) ell (by omega)
  · intro h b hb ell hell
    exact h ell b (by omega)

end Nagata.Workers.W30

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_TaylorMultiplicity
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Translation, Taylor coefficients, and ordinary multiplicity
-/

section

/-! Concrete polynomial coordinate translation and its proved inverse. -/

namespace Nagata.AffineMultiplicity

variable {σ R : Type*} [CommRing R]

theorem eval_zero_translate (p : σ → R) (f : MvPolynomial σ R) :
    MvPolynomial.eval (0 : σ → R) (translateHom p f) = MvPolynomial.eval p f := by
  have h : (MvPolynomial.eval (0 : σ → R)).comp (translateHom p) =
      MvPolynomial.eval p := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp
  exact RingHom.congr_fun h f

end Nagata.AffineMultiplicity

end

section

namespace Nagata.AffineMultiplicity

variable {σ R : Type*} [CommRing R]

/-- Actual polynomial evaluation intertwines coordinate translation with
translation of the input point, at every point, not only at the origin. -/
theorem eval_translate (p x : σ → R) (f : MvPolynomial σ R) :
    MvPolynomial.eval x (translateHom p f) = MvPolynomial.eval (x + p) f := by
  have h : (MvPolynomial.eval x).comp (translateHom p) =
      MvPolynomial.eval (x + p) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp
  exact RingHom.congr_fun h f

end Nagata.AffineMultiplicity

end

section

namespace Nagata.AffineMultiplicity

variable {R : Type*} [CommRing R]

theorem pointIdeal_finTwo_zero :
    pointIdeal (0 : Fin 2 → R) =
      Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R)) := by
  ext f
  rw [pointIdeal_mem_iff, MvPolynomial.eval_zero]
  change f.coeff 0 = 0 ↔ _
  have h := Nagata.Workers.W30.mem_originIdeal_pow_iff 1 f
  simp only [pow_one] at h
  rw [h]
  constructor
  · intro hf ell b hlt
    have he : ell = 0 := by omega
    have hb : b = 0 := by omega
    subst ell
    subst b
    simpa [Nagata.Workers.W30.exponentPair] using hf
  · intro hf
    simpa [Nagata.Workers.W30.exponentPair] using hf 0 0 (by decide)

/-- Exact ordinary multiplicity criterion for a plane polynomial, including
mixed Taylor coefficients and order zero. -/
theorem orderAtLeast_finTwo_iff_taylor_coeff
    (p : Fin 2 → R) (m : ℕ) (f : MvPolynomial (Fin 2) R) :
    orderAtLeast p m f ↔ ∀ ell b : ℕ, ell + b < m →
      (translateHom p f).coeff (Nagata.Workers.W30.exponentPair ell b) = 0 := by
  have h := orderAtLeast_equiv_iff p (0 : Fin 2 → R) (translateEquiv p)
    (fun g => eval_zero_translate p g) m f
  rw [← h]
  unfold orderAtLeast
  rw [pointIdeal_finTwo_zero]
  exact Nagata.Workers.W30.mem_originIdeal_pow_iff m (translateHom p f)

end Nagata.AffineMultiplicity

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AnalyticTaylor
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial Taylor expansions and analytic multiplicity
-/

section

/-! Explicit genuine Taylor expansions for bivariate monomials. Each monomial
is a continuous multilinear product composed with a coordinate-repetition map,
so its expansion has only its actual total-degree term. -/

noncomputable section
namespace Nagata.Workers.W28
open scoped BigOperators

private theorem analytic_order_zero (m : ℕ) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ) (fun _ : ℂ × ℂ => (0 : ℂ)) 0 m := by
  refine ⟨constFormalMultilinearSeries ℂ (ℂ × ℂ) 0, hasFPowerSeriesAt_const, ?_⟩
  intro n hn
  cases n <;> ext v <;> rfl

private theorem analytic_order_add {f g : ℂ × ℂ → ℂ} {m : ℕ}
    (hf : HasAnalyticOrderAtLeast (𝕜 := ℂ) f 0 m)
    (hg : HasAnalyticOrderAtLeast (𝕜 := ℂ) g 0 m) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ) (f + g) 0 m := by
  obtain ⟨p, hp, hz⟩ := hf
  obtain ⟨q, hq, hqz⟩ := hg
  refine ⟨p + q, hp.add hq, ?_⟩
  intro n hn
  simp [hz n hn, hqz n hn]

theorem analytic_order_const_smul {f : ℂ × ℂ → ℂ} {m : ℕ}
    (hf : HasAnalyticOrderAtLeast (𝕜 := ℂ) f 0 m) (c : ℂ) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ) (c • f) 0 m := by
  obtain ⟨p, hp, hz⟩ := hf
  refine ⟨c • p, hp.const_smul, ?_⟩
  intro n hn
  simp [hz n hn]

/-- A bivariate monomial has a convergent power series with every coefficient
below its total degree zero. -/
theorem monomial_hasAnalyticOrderAtLeast (a b m : ℕ) (hm : m ≤ a + b) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun x : ℂ × ℂ => x.1 ^ a * x.2 ^ b) 0 m := by
  let q := ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin (a + b)) ℂ
  let u : (ℂ × ℂ) →L[ℂ] (Fin (a + b) → ℂ) :=
    ContinuousLinearMap.pi (fun i =>
      if i.val < a then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hq : HasFPowerSeriesAt q q.toFormalMultilinearSeries (u 0) := by
    simpa only [map_zero] using q.hasFiniteFPowerSeriesOnBall.toHasFPowerSeriesOnBall.hasFPowerSeriesAt
  have hfun : (q ∘ u) = (fun x : ℂ × ℂ => x.1 ^ a * x.2 ^ b) := by
    funext x
    simp only [q, u, Function.comp_apply, ContinuousMultilinearMap.mkPiAlgebra_apply,
      ContinuousLinearMap.pi_apply]
    rw [Fin.prod_univ_add]
    simp
  refine ⟨q.toFormalMultilinearSeries.compContinuousLinearMap u, ?_, ?_⟩
  · rw [← hfun]
    exact hq.compContinuousLinearMap
  · intro n hn
    have hne : a + b ≠ n := by omega
    ext v
    simp [FormalMultilinearSeries.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.toFormalMultilinearSeries, hne]

/-- Finite sums of actual analytic Taylor expansions with the same vanishing
range retain that range. -/
theorem analytic_order_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℂ × ℂ → ℂ) (m : ℕ)
    (hf : ∀ i ∈ s, HasAnalyticOrderAtLeast (𝕜 := ℂ) (f i) 0 m) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ) (fun x => ∑ i ∈ s, f i x) 0 m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analytic_order_zero m
  | @insert i s hi ih =>
      have hsum := analytic_order_add (hf i (Finset.mem_insert_self i s))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
      simpa only [Finset.sum_insert hi, Pi.add_def] using hsum

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped BigOperators

/-- The actual low-degree coefficient criterion for a centered bivariate
polynomial yields a genuine convergent Taylor expansion with those terms zero. -/
theorem eval_hasAnalyticOrderAtLeast_of_coeff
    (P : MvPolynomial (Fin 2) ℂ) (m : ℕ)
    (hcoeff : ∀ ell b, ell + b < m → P.coeff (Nagata.Workers.W30.exponentPair ell b) = 0) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun x : ℂ × ℂ => MvPolynomial.eval (fun i => if i = 0 then x.1 else x.2) P) 0 m := by
  have hterm (d : Fin 2 →₀ ℕ) (hd : d ∈ P.support) :
      HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (fun x : ℂ × ℂ => P.coeff d * (x.1 ^ d 0 * x.2 ^ d 1)) 0 m := by
    have hdegree : m ≤ d 0 + d 1 := by
      have hnonzero : P.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have hnot : ¬d 0 + d 1 < m := by
        intro h
        apply hnonzero
        simpa only [Nagata.Workers.W30.exponentPair_eta] using hcoeff (d 0) (d 1) h
      omega
    simpa only [Pi.smul_def, smul_eq_mul] using
      analytic_order_const_smul (monomial_hasAnalyticOrderAtLeast (d 0) (d 1) m hdegree) (P.coeff d)
  have hsum := analytic_order_finset_sum P.support
    (fun d (x : ℂ × ℂ) => P.coeff d * (x.1 ^ d 0 * x.2 ^ d 1)) m hterm
  convert hsum using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  rw [MvPolynomial.eval_eq']
  simp [Fin.prod_univ_two]

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28

/-- The actual polynomial evaluated on the affine complex plane has the
analytic Taylor vanishing forced by its actual maximal-ideal-power order. -/
theorem polynomial_order_implies_analytic_order
    (P : MvPolynomial (Fin 2) ℂ) (p : ℂ × ℂ) (m : ℕ)
    (hP : Nagata.AffineMultiplicity.orderAtLeast
      (fun i : Fin 2 => if i = 0 then p.1 else p.2) m P) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun x : ℂ × ℂ => MvPolynomial.eval (fun i => if i = 0 then x.1 else x.2) P) p m := by
  let pv : Fin 2 → ℂ := fun i => if i = 0 then p.1 else p.2
  have hc := (Nagata.AffineMultiplicity.orderAtLeast_finTwo_iff_taylor_coeff pv m P).mp hP
  obtain ⟨q, hq, hz⟩ := eval_hasAnalyticOrderAtLeast_of_coeff
    (Nagata.AffineMultiplicity.translateHom pv P) m hc
  refine ⟨q, ?_, hz⟩
  have hs := hq.comp_sub p
  simp only [zero_add] at hs
  apply hs.congr
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [Nagata.AffineMultiplicity.eval_translate]
    apply congrArg (fun v : Fin 2 → ℂ => MvPolynomial.eval v P)
    funext i
    by_cases hi : i = 0 <;> simp [pv, hi]

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_FrechetMultiplicity
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Frechet derivatives, transverse jets, and analytic multiplicity
-/

section

/-!
# Analytic Taylor-derivative form of multiplicity descent

The hypotheses use the total Fréchet derivatives. Their vanishing implies
the univariate jet condition after restriction to a transverse line.
-/
namespace Nagata.W19

open scoped Topology
open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- One constant directional derivative lowers total Taylor vanishing order by at most one. -/
theorem directional_derivative_taylor_vanishing
    {H : E → ℂ} {p : E} (hH : AnalyticAt ℂ H p) (v : E) (m : ℕ)
    (hvan : ∀ n < m, iteratedFDeriv ℂ n H p = 0) :
    ∀ n, n + 1 < m →
      iteratedFDeriv ℂ n (fun z => fderiv ℂ H z v) p = 0 := by
  intro n hn
  have hz : iteratedFDeriv ℂ n (fderiv ℂ H) p = 0 := by
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_fderiv, hvan (n + 1) hn, norm_zero]
  change iteratedFDeriv ℂ n ((ContinuousLinearMap.apply ℂ ℂ v) ∘ fderiv ℂ H) p = 0
  rw [(ContinuousLinearMap.apply ℂ ℂ v).iteratedFDeriv_comp_left
    (hH.fderiv.contDiffAt (n := (n : WithTop ℕ∞))) le_rfl, hz]
  ext w
  simp

theorem directionalIterate_analyticAt {H : E → ℂ} {p : E}
    (hH : AnalyticAt ℂ H p) (v : E) (b : ℕ) :
    AnalyticAt ℂ (directionalIterate v b H) p := by
  induction b generalizing H with
  | zero => exact hH
  | succ b ih =>
    apply ih
    exact ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hH.fderiv

/-- Any number of directional derivatives reduces the total Taylor order by at most that number. -/
theorem directionalIterate_taylor_vanishing {H : E → ℂ} {p : E}
    (hH : AnalyticAt ℂ H p) (v : E) (m b : ℕ)
    (hvan : ∀ n < m, iteratedFDeriv ℂ n H p = 0) :
    ∀ n, n + b < m → iteratedFDeriv ℂ n (directionalIterate v b H) p = 0 := by
  induction b generalizing H m with
  | zero => simpa [directionalIterate] using hvan
  | succ b ih =>
    have ha : AnalyticAt ℂ (fun z => fderiv ℂ H z v) p :=
      ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hH.fderiv
    have hv : ∀ n < m - 1, iteratedFDeriv ℂ n (fun z => fderiv ℂ H z v) p = 0 := by
      intro n hn
      exact directional_derivative_taylor_vanishing hH v m hvan n (by omega)
    intro n hn
    exact ih ha (m - 1) hv n (by omega)

/-- Analytic pullback preserves vanishing of total Taylor derivatives. -/
theorem analytic_pullback_taylor_vanishing
    [CompleteSpace E]
    {H : E → ℂ} {p : ℂ} {γ : ℂ → E}
    (hH : AnalyticAt ℂ H (γ p)) (hγ : AnalyticAt ℂ γ p)
    (m : ℕ) (hvan : ∀ n < m, iteratedFDeriv ℂ n H (γ p) = 0) :
    ∀ n < m, iteratedFDeriv ℂ n (H ∘ γ) p = 0 := by
  intro n hn
  rw [iteratedFDeriv_comp (hH.contDiffAt (n := (n : WithTop ℕ∞)))
    (hγ.contDiffAt (n := (n : WithTop ℕ∞))) le_rfl]
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_eq_zero
  intro c _
  ext
  simp only [FormalMultilinearSeries.compAlongOrderedFinpartition_apply, ftaylorSeries]
  rw [hvan c.length (lt_of_le_of_lt c.length_le hn)]
  simp

/-- The Taylor-derivative form of ordinary bivariate multiplicity yields the
required univariate analytic order after transverse differentiation. -/
theorem transverse_restriction_order_of_total_taylor_vanishing
    {H : (ℂ × ℂ) → ℂ} (ξ : ℂ)
    (hH : AnalyticAt ℂ H (ξ, 0)) (m b : ℕ)
    (hvan : ∀ n < m, iteratedFDeriv ℂ n H (ξ, 0) = 0) :
    (m - b : ℕ) ≤ analyticOrderAt
      (fun x => directionalIterate (0, 1) b H (x, 0)) ξ := by
  let G := directionalIterate (0, 1) b H
  have hG : AnalyticAt ℂ G (ξ, 0) := directionalIterate_analyticAt hH (0, 1) b
  have hγ : AnalyticAt ℂ (fun x : ℂ => (x, (0 : ℂ))) ξ := by fun_prop
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hG.comp (f := fun x : ℂ => (x, (0 : ℂ))) (x := ξ) hγ)).mpr
  intro n hn
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have hv : ∀ j < m - b, iteratedFDeriv ℂ j G (ξ, 0) = 0 := by
    intro j hj
    exact directionalIterate_taylor_vanishing hH (0, 1) m b hvan j (by omega)
  have hz := analytic_pullback_taylor_vanishing (γ := fun x : ℂ => (x, (0 : ℂ))) (p := ξ) hG hγ (m - b) hv n hn
  simpa only [Function.comp_def, zero_apply] using congrArg (fun L => L (fun _ => (1 : ℂ))) hz

/-- Repeated transverse Fréchet differentiation is the ordinary repeated
one-variable derivative in the second coordinate. -/
theorem directionalIterate_vertical_eq_iteratedDeriv
    {H : (ℂ × ℂ) → ℂ} {x y : ℂ} (hH : AnalyticAt ℂ H (x, y)) (b : ℕ) :
    directionalIterate (0, 1) b H (x, y) =
      iteratedDeriv b (fun t => H (x, t)) y := by
  induction b generalizing H with
  | zero => simp [directionalIterate]
  | succ b ih =>
    let G : (ℂ × ℂ) → ℂ := fun z => fderiv ℂ H z (0, 1)
    have hG : AnalyticAt ℂ G (x, y) := by
      change AnalyticAt ℂ ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)) ∘
        fderiv ℂ H) (x, y)
      exact ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : ℂ × ℂ)).analyticAt _).comp hH.fderiv
    have hc : ContinuousAt (fun t : ℂ => (x, t)) y := by fun_prop
    have hev : ∀ᶠ t in 𝓝 y, AnalyticAt ℂ H (x, t) :=
      hc.tendsto.eventually hH.eventually_analyticAt
    have heq : (fun t => deriv (fun u => H (x, u)) t) =ᶠ[𝓝 y]
        (fun t => G (x, t)) := by
      filter_upwards [hev] with t ht
      have hline : HasDerivAt (fun u : ℂ => (x, u)) (0, 1) t :=
        by simpa using ((hasFDerivAt_const (𝕜 := ℂ) x t).prodMk
          (hasFDerivAt_id t)).hasDerivAt
      exact (ht.differentiableAt.hasFDerivAt.comp_hasDerivAt t hline).deriv
    change directionalIterate (0, 1) b G (x, y) = _
    rw [ih hG, iteratedDeriv_succ']
    exact (Filter.EventuallyEq.iteratedDeriv_eq b heq).symm

/-- Actual transverse iterated derivatives satisfy the collision order bound
from total Fréchet Taylor vanishing, including identically zero functions. -/
theorem transverse_iteratedDeriv_order_of_total_taylor_vanishing
    {H : (ℂ × ℂ) → ℂ} (ξ : ℂ)
    (hH : AnalyticAt ℂ H (ξ, 0)) (m b : ℕ)
    (hvan : ∀ n < m, iteratedFDeriv ℂ n H (ξ, 0) = 0) :
    (m - b : ℕ) ≤ analyticOrderAt
      (fun x => iteratedDeriv b (fun y => H (x, y)) 0) ξ := by
  have hc : ContinuousAt (fun x : ℂ => (x, (0 : ℂ))) ξ := by fun_prop
  have hev : ∀ᶠ x in 𝓝 ξ, AnalyticAt ℂ H (x, 0) :=
    hc.tendsto.eventually hH.eventually_analyticAt
  have heq : (fun x => directionalIterate (0, 1) b H (x, 0)) =ᶠ[𝓝 ξ]
      (fun x => iteratedDeriv b (fun y => H (x, y)) 0) := by
    filter_upwards [hev] with x hx
    exact directionalIterate_vertical_eq_iteratedDeriv hx b
  rw [← analyticOrderAt_congr heq]
  exact transverse_restriction_order_of_total_taylor_vanishing ξ hH m b hvan

end Nagata.W19

end

section

namespace Nagata.W19

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem derivSeries_coeff_zero
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : FormalMultilinearSeries ℂ E F) (n : ℕ) (hzero : P (n + 1) = 0) :
    P.derivSeries n = 0 := by
  have hz' : ∀ j, j = n + 1 → P j = 0 := by
    intro j hj
    subst j
    exact hzero
  have hz : P (1 + n) = 0 := hz' (1 + n) (Nat.add_comm 1 n)
  ext v w
  simp [FormalMultilinearSeries.derivSeries,
    ContinuousLinearMap.compFormalMultilinearSeries_apply,
    FormalMultilinearSeries.changeOriginSeries,
    FormalMultilinearSeries.changeOriginSeriesTerm, hz]

private theorem iteratedFDeriv_zero_of_series_coeff (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {H : E → F} {p : E} {P : FormalMultilinearSeries ℂ E F},
      HasFPowerSeriesAt H P p → P n = 0 → iteratedFDeriv ℂ n H p = 0 := by
  induction n with
  | zero =>
    intro F _ _ _ H p P hP hzero
    ext v
    simpa [hzero] using (hP.coeff_zero v).symm
  | succ n ih =>
    intro F _ _ _ H p P hP hzero
    obtain ⟨r, hr⟩ := hP
    have hd : P.derivSeries n = 0 := derivSeries_coeff_zero P n hzero
    have hi := ih (F := E →L[ℂ] F) hr.fderiv.hasFPowerSeriesAt hd
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_fderiv, hi, norm_zero]

/-- Vanishing actual convergent power-series coefficients implies vanishing
of total derivatives below that order. -/
theorem total_taylor_vanishing_of_powerSeries
    {H : E → ℂ} {p : E} {P : FormalMultilinearSeries ℂ E ℂ}
    (hP : HasFPowerSeriesAt H P p) (m : ℕ) (hzero : ∀ n < m, P n = 0) :
    ∀ n < m, iteratedFDeriv ℂ n H p = 0 := by
  intro n hn
  exact iteratedFDeriv_zero_of_series_coeff n hP (hzero n hn)

/-- Ordinary analytic power-series multiplicity gives the transverse order
needed by the moving-center collision theorem. -/
theorem transverse_iteratedDeriv_order_of_powerSeries
    {H : (ℂ × ℂ) → ℂ} {P : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ}
    (ξ : ℂ) (hP : HasFPowerSeriesAt H P (ξ, 0))
    (m b : ℕ) (hzero : ∀ n < m, P n = 0) :
    (m - b : ℕ) ≤ analyticOrderAt
      (fun x => iteratedDeriv b (fun y => H (x, y)) 0) ξ := by
  apply transverse_iteratedDeriv_order_of_total_taylor_vanishing ξ ⟨P, hP⟩ m b
  exact total_taylor_vanishing_of_powerSeries hP m hzero

end Nagata.W19

end

section

namespace Nagata.W19
open scoped Topology
open Filter

/-- Transverse derivatives restricted to the horizontal line are analytic. -/
theorem analyticAt_transverse_iteratedDeriv
    {H : (ℂ × ℂ) → ℂ} (ξ : ℂ) (hH : AnalyticAt ℂ H (ξ, 0)) (b : ℕ) :
    AnalyticAt ℂ (fun x => iteratedDeriv b (fun y => H (x, y)) 0) ξ := by
  have hγ : AnalyticAt ℂ (fun x : ℂ => (x, (0 : ℂ))) ξ := by fun_prop
  have hG := (directionalIterate_analyticAt hH (0, 1) b).comp
    (f := fun x : ℂ => (x, (0 : ℂ))) (x := ξ) hγ
  apply hG.congr
  have hev : ∀ᶠ x in 𝓝 ξ, AnalyticAt ℂ H (x, 0) :=
    hγ.continuousAt.tendsto.eventually hH.eventually_analyticAt
  filter_upwards [hev] with x hx
  exact directionalIterate_vertical_eq_iteratedDeriv hx b

/-- Explicit mixed derivative vanishing from actual convergent Taylor coefficients. -/
theorem mixed_iteratedDeriv_zero_of_powerSeries
    {H : (ℂ × ℂ) → ℂ} {P : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ}
    (ξ : ℂ) (hP : HasFPowerSeriesAt H P (ξ, 0)) (m : ℕ)
    (hzero : ∀ n < m, P n = 0) (ell b : ℕ) (hlt : ell + b < m) :
    iteratedDeriv ell (fun x => iteratedDeriv b (fun y => H (x, y)) 0) ξ = 0 := by
  have ha := analyticAt_transverse_iteratedDeriv ξ ⟨P, hP⟩ b
  have ho := transverse_iteratedDeriv_order_of_powerSeries ξ hP m b hzero
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp ho ell (by omega)

end Nagata.W19

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MixedDerivatives
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Mixed partial derivatives and ordinary polynomial jets
-/

section

/-! Genuine ordinary mixed analytic derivatives of complex plane polynomials. -/

namespace Nagata.Workers.W30

open MvPolynomial
open scoped BigOperators

lemma planeValue_monomial (a : Fin 2 →₀ ℕ) (c x y : ℂ) :
    planeValue (monomial a c) x y = c * x ^ (a 0) * y ^ (a 1) := by
  have hmon : (monomial a c : Bivariate ℂ) = C c * monomial a 1 := by
    rw [C_mul_monomial, mul_one]
  rw [planeValue, hmon, ← exponentPair_eta a, monomial_exponentPair]
  simp [mul_assoc]

lemma planeValue_sum (p : Bivariate ℂ) (x y : ℂ) :
    planeValue p x y = ∑ a ∈ p.support, p.coeff a * x ^ (a 0) * y ^ (a 1) := by
  conv_lhs => rw [p.as_sum]
  simp only [planeValue, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact planeValue_monomial a (p.coeff a) x y

/-- Ordinary Y-derivatives at Y=0, retaining the X-variable. -/
lemma innerDerivative_zero (p : Bivariate ℂ) (b : ℕ) (x : ℂ) :
    iteratedDeriv b (fun y => planeValue p x y) 0 =
      ∑ a ∈ p.support, p.coeff a * x ^ (a 0) *
        (if b = a 1 then ((a 1).factorial : ℂ) else 0) := by
  classical
  simp_rw [planeValue_sum]
  rw [iteratedDeriv_fun_sum (fun a _ => contDiffAt_const.mul (contDiffAt_id.pow (a 1)))]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : b = a 1 <;> simp [h]

/-- At the origin the actual mixed analytic derivative is factorial times coefficient. -/
theorem mixedDerivative_zero (ell b : ℕ) (p : Bivariate ℂ) :
    mixedDerivative ell b p 0 0 =
      (ell.factorial : ℂ) * (b.factorial : ℂ) * p.coeff (exponentPair ell b) := by
  classical
  unfold mixedDerivative
  simp_rw [innerDerivative_zero]
  rw [iteratedDeriv_fun_sum (fun a _ =>
    (contDiffAt_const.mul (contDiffAt_id.pow (a 0))).mul contDiffAt_const)]
  simp only [iteratedDeriv_mul_const_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero]
  rw [Finset.sum_eq_single (exponentPair ell b)]
  · simp [mul_comm, mul_left_comm, mul_assoc]
  · intro a ha hne
    by_cases h0 : ell = a 0
    · by_cases h1 : b = a 1
      · exfalso
        apply hne
        simpa [← h0, ← h1] using (exponentPair_eta a).symm
      · simp [h1]
    · simp [h0]
  · intro hnot
    have hc : p.coeff (exponentPair ell b) = 0 := by
      simpa only [mem_support_iff, not_not] using hnot
    simp [hc]

lemma planePoint_add (x y u v : ℂ) :
    planePoint x y + planePoint u v = planePoint (x+u) (y+v) := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

lemma planeValue_translate (p : Bivariate ℂ) (x y u v : ℂ) :
    planeValue (Nagata.AffineMultiplicity.translateHom (planePoint x y) p) u v =
      planeValue p (u+x) (v+y) := by
  unfold planeValue
  rw [Nagata.AffineMultiplicity.eval_translate, planePoint_add]

end Nagata.Workers.W30

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CoefficientIdeals
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Local coefficient ideals and ideal-power order
-/

section

open Polynomial
open scoped BigOperators
namespace Nagata.W18

/-- Coefficients of a member of `(g,W)^m` have the expected divisibility. -/
theorem coefficient_dvd_of_coordinate_ideal_power {R : Type*} [CommRing R]
    (g : R) (m : ℕ) (H : Polynomial R)
    (hH : H ∈ (Ideal.span ({C g, X} : Set (Polynomial R))) ^ m) :
    ∀ J : ℕ, g ^ (m - J) ∣ H.coeff J := by
  classical
  rw [Nagata.Workers.W30.pair_ideal_pow] at hH
  induction hH using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, hk, rfl⟩ := hz
    intro J
    rw [← C_pow, coeff_C_mul_X_pow]
    by_cases hJ : J = k
    · subst J
      simp
    · simp [hJ]
  | zero => intro J; simp
  | add p q hp hq ihp ihq =>
    intro J
    rw [coeff_add]
    exact dvd_add (ihp J) (ihq J)
  | smul p q hq ih =>
    intro J
    change g ^ (m - J) ∣ (p * q).coeff J
    rw [coeff_mul]
    apply Finset.dvd_sum
    intro ij hij
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hle : m - J ≤ m - ij.2 := by omega
    exact dvd_mul_of_dvd_right ((pow_dvd_pow g hle).trans (ih ij.2)) _

end Nagata.W18

end

section

/-!
# Local top-coefficient and fiber multiplicity

The local algebra in `prop:squares` is performed on actual nested polynomials
`K[U][W]`. Order at `(a,c)` means membership in the power of the genuine
point ideal generated by `U-a` and `W-c`. All subtraction of orders is natural
truncated subtraction.
-/

noncomputable section
open Polynomial
open scoped BigOperators

namespace Nagata.W18

/-- Translating the outer variable sends `(U-a,W-c)` to `(U-a,W)`. -/
theorem map_nestedPointIdeal_taylor {K : Type*} [CommRing K] (a c : K) :
    (nestedPointIdeal a c).map (taylorAlgHom (C c)).toRingHom =
      Ideal.span ({C (X - C a), X} : Set (Polynomial (Polynomial K))) := by
  rw [nestedPointIdeal, Ideal.map_span]
  simp only [Set.image_insert_eq, Set.image_singleton]
  change Ideal.span {taylor (C c) (C (X - C a)), taylor (C c) (X - C (C c))} = _
  simp only [taylor_C, map_sub, taylor_X, add_sub_cancel_right]

/-- Translation preserves the coefficient at any index at least the degree. -/
theorem top_coefficient_taylor {R : Type*} [CommRing R]
    (H : Polynomial R) (r : R) (J : ℕ) (hJ : H.natDegree ≤ J) :
    (taylor r H).coeff J = H.coeff J := by
  by_cases heq : H.natDegree = J
  · rw [← heq, coeff_taylor_natDegree]
    rfl
  · have hlt : H.natDegree < J := lt_of_le_of_ne hJ heq
    rw [coeff_eq_zero_of_natDegree_lt hlt,
      coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_taylor] using hlt)]

/-- Surface order at an arbitrary displacement forces base order `m-J` of
the highest possible fiber coefficient. -/
theorem top_coefficient_base_divisibility {K : Type*} [CommRing K]
    (H : Polynomial (Polynomial K)) (a c : K) (m J : ℕ)
    (hJ : H.natDegree ≤ J) (hH : H ∈ (nestedPointIdeal a c) ^ m) :
    (X - C a) ^ (m - J) ∣ H.coeff J := by
  have h := Ideal.mem_map_of_mem (taylorAlgHom (C c)).toRingHom hH
  rw [Ideal.map_pow, map_nestedPointIdeal_taylor] at h
  have hd := coefficient_dvd_of_coordinate_ideal_power (X - C a) m
    (taylor (C c) H) h J
  rwa [top_coefficient_taylor H (C c) J hJ] at hd

/-- Restriction evaluates each base coefficient at the marked point. -/
theorem fiberRestriction_coeff {K : Type*} [CommRing K]
    (H : Polynomial (Polynomial K)) (a : K) (j : ℕ) :
    (fiberRestriction a H).coeff j = (H.coeff j).eval a :=
  Polynomial.coeff_map (evalRingHom a) j

/-- Restriction cannot increase the degree in the fiber variable. -/
theorem fiberRestriction_natDegree_le {K : Type*} [CommRing K]
    (H : Polynomial (Polynomial K)) (a : K) :
    (fiberRestriction a H).natDegree ≤ H.natDegree :=
  Polynomial.natDegree_map_le

/-- A surviving top coefficient is the leading coefficient on the fiber. -/
theorem fiberRestriction_leadingCoeff {K : Type*} [CommRing K]
    (H : Polynomial (Polynomial K)) (a : K) (J : ℕ)
    (hJ : H.natDegree ≤ J) (hne : (H.coeff J).eval a ≠ 0) :
    (fiberRestriction a H).leadingCoeff = (H.coeff J).eval a := by
  have hdeg : (fiberRestriction a H).natDegree = J :=
    natDegree_eq_of_le_of_coeff_ne_zero ((fiberRestriction_natDegree_le H a).trans hJ)
      (by rwa [fiberRestriction_coeff])
  rw [leadingCoeff, hdeg, fiberRestriction_coeff]

/-- The point ideal maps to the principal fiber point ideal `(W-c)`. -/
theorem map_nestedPointIdeal_fiber {K : Type*} [CommRing K] (a c : K) :
    (nestedPointIdeal a c).map (fiberRestriction a) =
      Ideal.span ({X - C c} : Set (Polynomial K)) := by
  rw [nestedPointIdeal, Ideal.map_span]
  simp [fiberRestriction, Set.image_insert_eq, Set.image_singleton,
    Polynomial.map_C, Polynomial.map_X, Polynomial.map_sub, eval_X, eval_C]

/-- Surface ideal-power order restricts to fiber root divisibility, including
when the entire fiber restriction is zero. -/
theorem fiber_power_divides_of_surface_order {K : Type*} [CommRing K]
    (H : Polynomial (Polynomial K)) (a c : K) (m : ℕ)
    (hH : H ∈ (nestedPointIdeal a c) ^ m) :
    (X - C c) ^ m ∣ fiberRestriction a H := by
  have h := Ideal.mem_map_of_mem (fiberRestriction a) hH
  rw [Ideal.map_pow, map_nestedPointIdeal_fiber, Ideal.span_singleton_pow] at h
  exact Ideal.mem_span_singleton.mp h

end Nagata.W18

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_RationalKernels
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Rational polynomial kernels and normalization without cancellation
-/

section

/-!
# Noncancellation in the lowest normal weight
-/

namespace Nagata.W18

open scoped BigOperators

/-- On a fixed diagonal `α + j α = u`, the normal exponent determines `α`. -/
theorem exponent_injective_on_diagonal (s : Finset ℕ) (j : ℕ → ℕ) (u : ℕ)
    (hweight : ∀ a ∈ s, a + j a = u) :
    Set.InjOn j (↑s : Set ℕ) := by
  intro a ha b hb hab
  apply @Nat.add_right_cancel a (j a) b
  calc
    a + j a = u := hweight a ha
    _ = b + j b := (hweight b hb).symm
    _ = b + j a := congrArg (fun n => b + n) hab.symm

/-- A sum of monomials with distinct exponents retains each selected coefficient. -/
theorem coefficient_of_injective_monomial_sum {R : Type*} [Semiring R]
    (s : Finset ℕ) (j : ℕ → ℕ) (c : ℕ → R)
    (hinj : Set.InjOn j (↑s : Set ℕ)) (a : ℕ) (ha : a ∈ s) :
    (∑ b ∈ s, Polynomial.monomial (j b) (c b)).coeff (j a) = c a := by
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single a]
  · exact Polynomial.coeff_monomial_same _ _
  · intro b hb hba
    apply Polynomial.coeff_monomial_of_ne
    intro hab
    exact hba (hinj hb ha hab.symm)
  · intro h
    exact (h ha).elim

/-- One nonzero coefficient suffices for noncancellation when exponents are distinct. -/
theorem injective_monomial_sum_ne_zero {R : Type*} [Semiring R]
    (s : Finset ℕ) (j : ℕ → ℕ) (c : ℕ → R)
    (hinj : Set.InjOn j (↑s : Set ℕ))
    (hcoeff : ∃ a ∈ s, c a ≠ 0) :
    (∑ b ∈ s, Polynomial.monomial (j b) (c b)) ≠ 0 := by
  obtain ⟨a, ha, hca⟩ := hcoeff
  intro hz
  apply hca
  calc
    c a = (∑ b ∈ s, Polynomial.monomial (j b) (c b)).coeff (j a) :=
      (coefficient_of_injective_monomial_sum s j c hinj a ha).symm
    _ = 0 := by rw [hz, Polynomial.coeff_zero]

/-- The exact finite noncancellation step used after choosing the minimum weight. -/
theorem diagonal_monomial_sum_ne_zero {R : Type*} [Semiring R]
    (s : Finset ℕ) (j : ℕ → ℕ) (c : ℕ → R) (u : ℕ)
    (hweight : ∀ a ∈ s, a + j a = u)
    (hne : s.Nonempty) (hcoeff : ∀ a ∈ s, c a ≠ 0) :
    (∑ b ∈ s, Polynomial.monomial (j b) (c b)) ≠ 0 := by
  obtain ⟨a, ha⟩ := hne
  exact injective_monomial_sum_ne_zero s j c
    (exponent_injective_on_diagonal s j u hweight) ⟨a, ha, hcoeff a ha⟩

/-- A finite nonzero family has a nonzero lowest-weight polynomial.

The construction also records the inequality needed to make every exponent of
` s ` in the divided family nonnegative. This is finite algebra only.
-/
theorem exists_lowest_weight_polynomial {R : Type*} [Semiring R]
    (s : Finset ℕ) (j : ℕ → ℕ) (c : ℕ → R)
    (hne : s.Nonempty) (hcoeff : ∀ a ∈ s, c a ≠ 0) :
    ∃ u : ℕ,
      (∀ a ∈ s, u ≤ a + j a) ∧
      (s.filter (fun a => a + j a = u)).Nonempty ∧
      (∑ b ∈ s.filter (fun a => a + j a = u),
        Polynomial.monomial (j b) (c b)) ≠ 0 := by
  obtain ⟨a, ha, hmin⟩ := s.exists_min_image (fun b => b + j b) hne
  let u := a + j a
  have hselected : (s.filter (fun b => b + j b = u)).Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  refine ⟨u, hmin, hselected, ?_⟩
  apply diagonal_monomial_sum_ne_zero _ j c u
  · intro b hb
    exact (Finset.mem_filter.mp hb).2
  · exact hselected
  · intro b hb
    exact hcoeff b (Finset.mem_filter.mp hb).1

end Nagata.W18

end

section

/-!
# Removing the maximal common parameter power

For an actual polynomial coefficient vector, extract a common power of `X`
until its specialization at zero is nonzero. Kernel equations are preserved
by cancellation in the polynomial domain. This is the normalization step
before the manuscript writes `S(s)=Σ s^α S_α` with `S₀≠0`.
-/

noncomputable section

namespace Nagata.W18

/-- A nonzero polynomial vector has a least parameter degree occurring in any
coordinate, even when the index type is not assumed finite. -/
theorem normalize_parameter_vector {K ι : Type*} [Field K]
    (p : ι → Polynomial K) (hp : p ≠ 0) :
    ∃ n : ℕ, ∃ q : ι → Polynomial K,
      (∀ i, p i = Polynomial.X ^ n * q i) ∧
      ∃ i, (q i).coeff 0 ≠ 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ i, (p i).coeff n ≠ 0 := by
    by_contra h
    apply hp
    funext i
    apply Polynomial.ext
    intro n
    have hn : (p i).coeff n = 0 := by
      by_contra hn
      exact h ⟨n, i, hn⟩
    simpa only [Pi.zero_apply, Polynomial.coeff_zero] using hn
  let n := Nat.find hex
  have hsmall : ∀ k < n, ∀ i, (p i).coeff k = 0 := by
    intro k hk i
    by_contra hki
    exact (Nat.find_min hex hk) ⟨i, hki⟩
  have hdiv : ∀ i, Polynomial.X ^ n ∣ p i := by
    intro i
    exact Polynomial.X_pow_dvd_iff.mpr (fun k hk => hsmall k hk i)
  choose q hq using hdiv
  refine ⟨n, q, hq, ?_⟩
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  refine ⟨i, ?_⟩
  intro hzero
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_iff.mpr hzero
  have hdivsucc : Polynomial.X ^ (n + 1) ∣ p i := by
    refine ⟨r, ?_⟩
    rw [hq i, hr, pow_succ, mul_assoc]
  exact hi (Polynomial.X_pow_dvd_iff.mp hdivsucc n (Nat.lt_succ_self n))

/-- Removing a common parameter power preserves every polynomial matrix kernel
equation and leaves a vector whose value at zero is nonzero. -/
theorem normalize_parameter_kernel {K ι κ : Type*} [Field K] [Fintype ι]
    (A : Matrix κ ι (Polynomial K)) (p : ι → Polynomial K)
    (hp : p ≠ 0) (hAp : A.mulVec p = 0) :
    ∃ n : ℕ, ∃ q : ι → Polynomial K,
      (∀ i, p i = Polynomial.X ^ n * q i) ∧
      (∃ i, (q i).coeff 0 ≠ 0) ∧ A.mulVec q = 0 := by
  obtain ⟨n, q, hq, hqzero⟩ := normalize_parameter_vector p hp
  refine ⟨n, q, hq, hqzero, ?_⟩
  have hpeq : p = (Polynomial.X : Polynomial K) ^ n • q := by
    funext i
    exact hq i
  rw [hpeq, Matrix.mulVec_smul] at hAp
  funext k
  exact (mul_eq_zero.mp (congrFun hAp k)).resolve_left
    (pow_ne_zero n Polynomial.X_ne_zero)

end Nagata.W18

end
end

section

/-!
# A polynomial kernel from kernels at general parameter values
-/

noncomputable section
open scoped BigOperators

namespace Nagata.W18

/-- A finite family in a fraction field has a common nonzero denominator. -/
theorem clear_finite_denominators {R : Type*} [CommRing R] [IsDomain R]
    {ι : Type*} [Finite ι] (v : ι → FractionRing R) :
    ∃ d : R, d ≠ 0 ∧ ∃ p : ι → R,
      ∀ i, algebraMap R (FractionRing R) (p i) =
        algebraMap R (FractionRing R) d * v i := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors R) v
  choose p hp using hd
  refine ⟨d, nonZeroDivisors.coe_ne_zero d, p, ?_⟩
  intro i
  simpa only [Algebra.smul_def] using hp i

/-- Mapping a scalar identity matrix maps only its scalar. -/
theorem map_scalar_identity {R K : Type*} [CommRing R] [CommRing K]
    {ι : Type*} [DecidableEq ι] (f : R →+* K) (d : R) :
    (d • (1 : Matrix ι ι R)).map f = f d • (1 : Matrix ι ι K) := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.map_apply, h, smul_eq_mul]

/-- An injective fraction-field matrix has a polynomial left inverse up to a
single nonzero scalar. This is an actual denominator-cleared identity. -/
theorem polynomial_scaled_left_inverse {R : Type*} [CommRing R] [IsDomain R]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι R)
    (hinj : Function.Injective (A.map (algebraMap R (FractionRing R))).mulVec) :
    ∃ d : R, d ≠ 0 ∧ ∃ D : Matrix ι κ R, D * A = d • (1 : Matrix ι ι R) := by
  classical
  let f := algebraMap R (FractionRing R)
  obtain ⟨g, hg⟩ := (Matrix.toLin' (A.map f)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let C := LinearMap.toMatrix' g
  have hC : C * A.map f = 1 := by
    simpa only [C, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' hg
  obtain ⟨d, hd, p, hp⟩ := clear_finite_denominators (fun z : ι × κ => C z.1 z.2)
  let D : Matrix ι κ R := fun i k => p (i, k)
  have hD : D.map f = f d • C := by
    ext i k
    exact hp (i, k)
  refine ⟨d, hd, D, ?_⟩
  apply Matrix.map_injective (IsFractionRing.injective R (FractionRing R))
  change (D * A).map f = (d • (1 : Matrix ι ι R)).map f
  rw [Matrix.map_mul, hD, Matrix.smul_mul, hC, map_scalar_identity]

/-- Clearing a nonzero fraction-field kernel preserves nonzeroness and
produces an actual kernel vector over the original domain. -/
theorem clear_fraction_kernel {R : Type*} [CommRing R] [IsDomain R]
    {ι κ : Type*} [Fintype ι] (A : Matrix κ ι R)
    (v : ι → FractionRing R) (hv : v ≠ 0)
    (hAv : (A.map (algebraMap R (FractionRing R))).mulVec v = 0) :
    ∃ p : ι → R, p ≠ 0 ∧ A.mulVec p = 0 := by
  classical
  let f := algebraMap R (FractionRing R)
  obtain ⟨d, hd, p, hp⟩ := clear_finite_denominators v
  have hfd : f d ≠ 0 := by
    intro hz
    exact hd (IsFractionRing.injective R (FractionRing R) (by simpa [f] using hz))
  have hmap : f ∘ p = f d • v := by
    funext i
    exact hp i
  refine ⟨p, ?_, ?_⟩
  · intro hpzero
    apply hv
    funext i
    have hi : f d * v i = 0 := by
      rw [← hp i, hpzero]
      exact map_zero f
    exact (mul_eq_zero.mp hi).resolve_left hfd
  · funext k
    apply IsFractionRing.injective R (FractionRing R)
    change f ((A.mulVec p) k) = f 0
    rw [RingHom.map_mulVec, hmap, Matrix.mulVec_smul, hAv]
    simp

/-- Polynomial kernel identities specialize at every parameter value. -/
theorem specialize_polynomial_kernel {K ι κ : Type*} [Field K] [Fintype ι]
    (A : Matrix κ ι (Polynomial K)) (p : ι → Polynomial K)
    (hp : A.mulVec p = 0) (s : K) :
    (A.map (Polynomial.evalRingHom s)).mulVec (fun i => (p i).eval s) = 0 := by
  funext k
  have h := RingHom.map_mulVec (Polynomial.evalRingHom s) A p k
  rw [hp] at h
  simpa only [Pi.zero_apply, map_zero, Polynomial.coe_evalRingHom,
    Function.comp_def] using h.symm

/-- A polynomial nonzero scalar cannot vanish at every parameter outside a
finite exceptional set. -/
theorem exists_parameter_avoiding_roots {K : Type*} [Field K] [Infinite K]
    (E : Finset K) (d : Polynomial K) (hd : d ≠ 0) :
    ∃ s : K, s ∉ E ∧ d.eval s ≠ 0 := by
  obtain ⟨s, hs⟩ := (E.finite_toSet.union (Polynomial.finite_setOfPred_isRoot hd)).exists_notMem
  exact ⟨s, fun h => hs (Or.inl h), fun h => hs (Or.inr h)⟩

/-- General specialized kernels force a kernel over the rational function field. -/
theorem rational_kernel_of_general_specialized_kernel
    {K : Type*} [Field K] [Infinite K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι (Polynomial K)) (E : Finset K)
    (hkernel : ∀ s ∉ E, ∃ v : ι → K, v ≠ 0 ∧
      (A.map (Polynomial.evalRingHom s)).mulVec v = 0) :
    ∃ v : ι → FractionRing (Polynomial K), v ≠ 0 ∧
      (A.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).mulVec v = 0 := by
  classical
  by_contra hnone
  have hinj : Function.Injective
      (A.map (algebraMap (Polynomial K) (FractionRing (Polynomial K)))).mulVec := by
    have hker : LinearMap.ker
        (Matrix.mulVecLin (A.map (algebraMap (Polynomial K)
          (FractionRing (Polynomial K))))) = ⊥ := by
      apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
      intro v hv
      by_contra hne
      exact hnone ⟨v, hne, hv⟩
    exact LinearMap.ker_eq_bot.mp hker
  obtain ⟨d, hd, D, hDA⟩ := polynomial_scaled_left_inverse A hinj
  obtain ⟨s, hsE, hds⟩ := exists_parameter_avoiding_roots E d hd
  obtain ⟨v, hv, hAv⟩ := hkernel s hsE
  let ev := Polynomial.evalRingHom s
  have hDAeval : D.map ev * A.map ev = d.eval s • (1 : Matrix ι ι K) := by
    have h := congrArg (fun M : Matrix ι ι (Polynomial K) => M.map ev) hDA
    change (D * A).map ev = (d • (1 : Matrix ι ι (Polynomial K))).map ev at h
    rw [Matrix.map_mul (f := ev), map_scalar_identity] at h
    exact h
  have hscalar : d.eval s • v = 0 := by
    calc
      d.eval s • v = (d.eval s • (1 : Matrix ι ι K)).mulVec v := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (D.map ev * A.map ev).mulVec v := by rw [hDAeval]
      _ = (D.map ev).mulVec ((A.map ev).mulVec v) :=
        (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hAv, Matrix.mulVec_zero]
  apply hv
  funext i
  exact (mul_eq_zero.mp (congrFun hscalar i)).resolve_left hds

/-- The complete algebraic family step: kernels at all general parameters
supply a nonzero polynomial family of coefficient vectors in the kernel. -/
theorem polynomial_kernel_of_general_specialized_kernel
    {K : Type*} [Field K] [Infinite K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι (Polynomial K)) (E : Finset K)
    (hkernel : ∀ s ∉ E, ∃ v : ι → K, v ≠ 0 ∧
      (A.map (Polynomial.evalRingHom s)).mulVec v = 0) :
    ∃ p : ι → Polynomial K, p ≠ 0 ∧ A.mulVec p = 0 := by
  obtain ⟨v, hv, hAv⟩ := rational_kernel_of_general_specialized_kernel A E hkernel
  exact clear_fraction_kernel A v hv hAv

end Nagata.W18

end
end

section

namespace Nagata.W18

/-- The manuscript's algebraic family conclusion, including nonzero constant
coefficient, follows from nonzero kernels at all general parameters. -/
theorem normalized_kernel_of_general_specialized_kernel
    {K : Type*} [Field K] [Infinite K]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι (Polynomial K)) (E : Finset K)
    (hkernel : ∀ s ∉ E, ∃ v : ι → K, v ≠ 0 ∧
      (A.map (Polynomial.evalRingHom s)).mulVec v = 0) :
    ∃ q : ι → Polynomial K, (∃ i, (q i).coeff 0 ≠ 0) ∧ A.mulVec q = 0 := by
  obtain ⟨p, hp, hAp⟩ := polynomial_kernel_of_general_specialized_kernel A E hkernel
  obtain ⟨n, q, _, hqzero, hAq⟩ := normalize_parameter_kernel A p hp hAp
  exact ⟨q, hqzero, hAq⟩

end Nagata.W18

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Configuration
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.embeddedConfiguration_apply _root_.OAI.Nagata.W06.TorusConfiguration.reindexConfiguration_apply _root_.OAI.Nagata.W16.AssociatedBundle.base_mk _root_.OAI.Nagata.W16.AssociatedBundle.base_vectorOfBase _root_.OAI.Nagata.W16.AssociatedBundle.fiberCoordinate_vectorOfBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Ordered distinct plane configurations and product Zariski geometry
-/

section

/-!
# Concrete projective configuration geometry

Source: manuscript §1, definition of `U_r` and the incidence loci.

Projective points are actual one-dimensional complex subspaces, represented by
the library's quotient of nonzero vectors. The product Zariski closed subsets
are defined by simultaneous multihomogeneous equations in all point coordinates.
This is not the topological product of the individual Zariski topologies.
-/

noncomputable section

namespace Nagata.ProjectiveGeometry

open scoped BigOperators

theorem affinePlanePoint_injective : Function.Injective affinePlanePoint := by
  intro z w h
  obtain ⟨a, ha⟩ :=
    (Projectivization.mk_eq_mk_iff' ℂ (affinePlaneVector z) (affinePlaneVector w)
      (affinePlaneVector_ne_zero z) (affinePlaneVector_ne_zero w)).mp h
  have ha1 : a = 1 := by
    have h0 := congrFun ha 0
    simpa [affinePlaneVector] using h0
  have hzero : w 0 = z 0 := by
    have h1 := congrFun ha 1
    simpa [affinePlaneVector, ha1] using h1
  have hone : w 1 = z 1 := by
    have h2 := congrFun ha 2
    simpa [affinePlaneVector, ha1] using h2
  funext i
  refine Fin.cases hzero.symm ?_ i
  intro j
  have hj : j = 0 := Subsingleton.elim j 0
  subst j
  exact hone.symm

/-- Vanishing implies vanishing at the library's chosen representatives. -/
theorem equationVanishes_rep {r : ℕ} (F : MultihomogeneousEquation r)
    (p : Fin r → PlanePoint) (h : equationVanishes F p) :
    MvPolynomial.eval (fun ij => (p ij.1).rep ij.2) F.polynomial = 0 := by
  exact h (fun i => (p i).rep) (fun i => (p i).rep_nonzero)
    (fun i => Projectivization.mk_rep (p i))

theorem not_equationVanishes_one (r : ℕ) (p : Fin r → PlanePoint) :
    ¬ equationVanishes (oneEquation r) p := by
  intro h
  have hrep := equationVanishes_rep (oneEquation r) p h
  simp [oneEquation] at hrep

theorem isProductZariskiClosed_empty (r : ℕ) :
    IsProductZariskiClosed (∅ : Set (Fin r → PlanePoint)) := by
  refine ⟨{oneEquation r}, ?_⟩
  intro p
  constructor
  · intro hp
    exact hp.elim
  · intro hp
    exact (not_equationVanishes_one r p (hp (oneEquation r) (Set.mem_singleton _))).elim

theorem isConfigurationZariskiClosed_empty (r : ℕ) :
    IsConfigurationZariskiClosed (∅ : Set (OrderedDistinctPoints r)) := by
  exact ⟨∅, isProductZariskiClosed_empty r, fun _ => Iff.rfl⟩

theorem configuration_empty_ne_univ (r : ℕ) :
    (∅ : Set (OrderedDistinctPoints r)) ≠ Set.univ := by
  intro h
  have hm : standardConfiguration r ∈ (∅ : Set (OrderedDistinctPoints r)) := by
    rw [h]
    trivial
  exact hm

/-- Normalized affine coordinates do not depend on the representative chosen
by `Projectivization.rep`. -/
theorem chartCoordinates_mk (c : Fin 3) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    chartCoordinates c (Projectivization.mk ℂ v hv) =
      fun j : ChartVariables c => v j.val / v c := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  funext j
  simp only [chartCoordinates, ← ha, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  exact mul_div_mul_left _ _ a.ne_zero

theorem dehomogenize_mul (c : Fin 3) (F G : MvPolynomial (Fin 3) ℂ) :
    dehomogenize c (F * G) = dehomogenize c F * dehomogenize c G := by
  exact MvPolynomial.eval₂_mul _ _

theorem multiplicityAtLeast_zero (F : MvPolynomial (Fin 3) ℂ)
    (p : PlanePoint) : multiplicityAtLeast F p 0 := by
  intro c hc
  exact AffineMultiplicity.orderAtLeast_zero _ _

/-- Multiplication adds lower bounds in the actual affine coordinate rings. -/
theorem multiplicityAtLeast_mul {F G : MvPolynomial (Fin 3) ℂ}
    {p : PlanePoint} {m n : ℕ} (hF : multiplicityAtLeast F p m)
    (hG : multiplicityAtLeast G p n) : multiplicityAtLeast (F * G) p (m + n) := by
  intro c hc
  rw [dehomogenize_mul]
  exact AffineMultiplicity.orderAtLeast_mul (hF c hc) (hG c hc)

end Nagata.ProjectiveGeometry

end
end

section

/-! # Explicit two-coordinate charts on products of projective planes -/

noncomputable section

namespace Nagata.ProjectiveGeometry

/-- Identification with the direct two-variable chart substitution used by
the global homogeneous coefficient matrix. -/
theorem chartDehomogenize₂_eq_eval₂_insertNth (c : Fin 3)
    (F : MvPolynomial (Fin 3) ℂ) :
    chartDehomogenize₂ c F =
      MvPolynomial.eval₂ MvPolynomial.C (c.insertNth 1 MvPolynomial.X) F := by
  let e : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
    (MvPolynomial.rename (chartIndexEquiv c).symm).toRingHom.comp
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j => if h : j = c then 1 else MvPolynomial.X ⟨j, h⟩))
  have he : e = MvPolynomial.eval₂Hom MvPolynomial.C (c.insertNth 1 MvPolynomial.X) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [e]
    · intro j
      by_cases hj : j = c
      · subst j
        simp [e]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [e]
  exact RingHom.congr_fun he F

theorem orderAtLeast_chartDehomogenize₂_iff (c : Fin 3) (p : PlanePoint)
    (F : MvPolynomial (Fin 3) ℂ) (m : ℕ) :
    AffineMultiplicity.orderAtLeast (chartCoordinates₂ c p) m (chartDehomogenize₂ c F) ↔
      AffineMultiplicity.orderAtLeast (chartCoordinates c p) m (dehomogenize c F) := by
  let e := (MvPolynomial.renameEquiv ℂ (chartIndexEquiv c).symm).toRingEquiv
  have he : ∀ f, MvPolynomial.eval (chartCoordinates₂ c p) (e f) =
      MvPolynomial.eval (chartCoordinates c p) f := by
    intro f
    change MvPolynomial.eval (chartCoordinates₂ c p)
      (MvPolynomial.rename (chartIndexEquiv c).symm f) = _
    rw [MvPolynomial.eval_rename]
    have hcoords : chartCoordinates₂ c p ∘ (chartIndexEquiv c).symm =
        chartCoordinates c p := by
      funext j
      simp [chartCoordinates₂]
    rw [hcoords]
  exact AffineMultiplicity.orderAtLeast_equiv_iff
    (chartCoordinates c p) (chartCoordinates₂ c p) e he m (dehomogenize c F)

theorem chartPoint₂_coordinate_ne_zero (c : Fin 3) (z : Fin 2 → ℂ) :
    (chartPoint₂ c z).rep c ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (chartVector₂ c z) (chartVector₂_ne_zero c z)
  have hcoord : (chartPoint₂ c z).rep c = (a : ℂ) := by
    change (Projectivization.mk ℂ (chartVector₂ c z) (chartVector₂_ne_zero c z)).rep c = _
    rw [← ha]
    simp [chartVector₂, Units.smul_def]
  rw [hcoord]
  exact a.ne_zero

theorem chartCoordinates₂_chartPoint₂ (c : Fin 3) (z : Fin 2 → ℂ) :
    chartCoordinates₂ c (chartPoint₂ c z) = z := by
  funext j
  change chartCoordinates c (Projectivization.mk ℂ (chartVector₂ c z)
    (chartVector₂_ne_zero c z)) (chartIndexEquiv c j) = z j
  rw [chartCoordinates_mk]
  simp [chartVector₂]

theorem chartPoint₂_injective (c : Fin 3) : Function.Injective (chartPoint₂ c) := by
  intro z w h
  have hcoords := congrArg (chartCoordinates₂ c) h
  simpa only [chartCoordinates₂_chartPoint₂] using hcoords

/-- The simultaneous charts cover every actual projective tuple. -/
theorem configurationChart_cover {r : ℕ} (p : Fin r → PlanePoint) :
    ∃ c : ConfigurationChart r, InConfigurationChart c p := by
  let c : Fin r → Fin 3 := fun i => Classical.choose (chart_exists (p i))
  exact ⟨c, fun i => Classical.choose_spec (chart_exists (p i))⟩

end Nagata.ProjectiveGeometry

end
end

section

/-!
# Multihomogeneous equations on the actual product of projective planes

Block scaling is proved directly from polynomial coefficients and the prescribed
multidegrees. Consequently the common-zero-locus definition can be checked on
any simultaneous homogeneous representatives.
-/

noncomputable section

namespace Nagata.ProjectiveGeometry

open scoped BigOperators

theorem multihomogeneous_eval_scale {r : ℕ} (F : MultihomogeneousEquation r)
    (a : Fin r → ℂ) (v : Fin r × Fin 3 → ℂ) :
    MvPolynomial.eval (fun ij => a ij.1 * v ij) F.polynomial =
      (∏ i : Fin r, a i ^ F.multidegree i) * MvPolynomial.eval v F.polynomial := by
  classical
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [mul_pow, Finset.prod_mul_distrib]
  have hprod : (∏ ij : Fin r × Fin 3, a ij.1 ^ u ij) =
      ∏ i : Fin r, a i ^ F.multidegree i := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i hi
    change (∏ j : Fin 3, a i ^ u (i, j)) = a i ^ F.multidegree i
    rw [Finset.prod_pow_eq_pow_sum, F.homogeneous u hu i]
  rw [hprod]
  ac_rfl

/-- Vanishing on one chosen representative is equivalent to the intrinsic
representative-independent definition used in the configuration Zariski sets. -/
theorem equationVanishes_iff_eval_rep {r : ℕ} (F : MultihomogeneousEquation r)
    (p : Fin r → PlanePoint) :
    equationVanishes F p ↔
      MvPolynomial.eval (fun ij => (p ij.1).rep ij.2) F.polynomial = 0 := by
  constructor
  · exact equationVanishes_rep F p
  · intro hrep v hv hp
    have hex : ∀ i : Fin r, ∃ a : ℂ, a • (p i).rep = v i := by
      intro i
      apply (Projectivization.mk_eq_mk_iff' ℂ (v i) (p i).rep
        (hv i) (p i).rep_nonzero).mp
      exact (hp i).trans (Projectivization.mk_rep (p i)).symm
    let a : Fin r → ℂ := fun i => Classical.choose (hex i)
    have ha : ∀ i, a i • (p i).rep = v i := fun i => Classical.choose_spec (hex i)
    have hv_eq : (fun ij : Fin r × Fin 3 => v ij.1 ij.2) =
        fun ij => a ij.1 * (p ij.1).rep ij.2 := by
      funext ij
      simpa only [Pi.smul_apply, smul_eq_mul] using (congrFun (ha ij.1) ij.2).symm
    rw [hv_eq, multihomogeneous_eval_scale, hrep, mul_zero]

end Nagata.ProjectiveGeometry

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_PolynomialAvoidance
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace _root_.OAI.Nagata.Workers.W25.incidenceIndex_countable
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite-root and countable polynomial avoidance over the complex numbers
-/

section

/-! Direct countable polynomial avoidance by induction on the number of variables.
At each step, one nonzero coefficient is retained from each polynomial, followed
by avoidance of the countable union of finite univariate root sets. -/
namespace Nagata.Workers.W25
open MvPolynomial

/-- A countable family of nonzero polynomials in finitely many variables has a
simultaneous nonvanishing point over every uncountable integral domain. -/
theorem exists_countable_nonzero_eval_fin (K : Type*) [CommRing K] [IsDomain K]
    [Uncountable K] (n : ℕ) {ι : Type*} [Countable ι] :
    ∀ p : ι → MvPolynomial (Fin n) K, (∀ i, p i ≠ 0) →
      ∃ x : Fin n → K, ∀ i, eval x (p i) ≠ 0 := by
  classical
  induction n with
  | zero =>
      intro p hp
      refine ⟨Fin.elim0, fun i hi => hp i ?_⟩
      apply (isEmptyRingEquiv K (Fin 0)).injective
      rw [map_zero, isEmptyRingEquiv_eq_coeff_zero]
      rw [(p i).eq_C_of_isEmpty, eval_C] at hi
      exact hi
  | succ n ih =>
      intro p hp
      let Q : ι → Polynomial (MvPolynomial (Fin n) K) :=
        fun i => finSuccEquiv K n (p i)
      have hQ : ∀ i, Q i ≠ 0 := by
        intro i hi
        apply hp i
        apply (finSuccEquiv K n).injective
        simpa only [map_zero] using hi
      have hcoeff : ∀ i, ∃ d, (Q i).coeff d ≠ 0 := by
        intro i
        by_contra h
        apply hQ i
        apply Polynomial.ext
        intro d
        simp only [Polynomial.coeff_zero]
        exact Classical.not_not.mp (fun hd => h ⟨d, hd⟩)
      let k : ι → ℕ := fun i => Classical.choose (hcoeff i)
      have hk : ∀ i, (Q i).coeff (k i) ≠ 0 :=
        fun i => Classical.choose_spec (hcoeff i)
      obtain ⟨x, hx⟩ := ih (fun i => (Q i).coeff (k i)) hk
      let q : ι → Polynomial K := fun i => Polynomial.map (eval x) (Q i)
      have hq : ∀ i, q i ≠ 0 := by
        intro i hi
        apply hx i
        have h := congrArg (fun P : Polynomial K => P.coeff (k i)) hi
        simpa only [q, Polynomial.coeff_map, Polynomial.coeff_zero] using h
      let B : Set K := ⋃ i, {y | (q i).IsRoot y}
      have hB : B.Countable := Set.countable_iUnion fun i =>
        (Polynomial.finite_setOfPred_isRoot (hq i)).countable
      have hex : ∃ y : K, y ∉ B := by
        by_contra h
        have hBu : B = Set.univ := Set.eq_univ_of_forall fun y =>
          Classical.not_not.mp (fun hy => h ⟨y, hy⟩)
        exact Set.not_countable_univ (hBu ▸ hB)
      obtain ⟨y, hy⟩ := hex
      refine ⟨Fin.cons y x, fun i hi => hy ?_⟩
      apply Set.mem_iUnion.mpr
      refine ⟨i, ?_⟩
      change Polynomial.eval y (q i) = 0
      simpa only [eval_eq_eval_mv_eval', q, Q] using hi

/-- Coordinate-type-independent form of direct countable polynomial avoidance. -/
theorem exists_countable_nonzero_eval (K : Type*) [CommRing K] [IsDomain K]
    [Uncountable K] {σ ι : Type*} [Fintype σ] [Countable ι]
    (p : ι → MvPolynomial σ K) (hp : ∀ i, p i ≠ 0) :
    ∃ x : σ → K, ∀ i, eval x (p i) ≠ 0 := by
  classical
  let e := Fintype.equivFin σ
  have hq : ∀ i, rename e (p i) ≠ 0 := by
    intro i hi
    apply hp i
    apply rename_injective e e.injective
    simpa only [map_zero] using hi
  obtain ⟨x, hx⟩ := exists_countable_nonzero_eval_fin K (Fintype.card σ)
    (fun i => rename e (p i)) hq
  refine ⟨x ∘ e, fun i => ?_⟩
  simpa only [eval_rename] using hx i

end Nagata.Workers.W25

end

section

/-! Direct avoidance for actual complex affine coordinates. -/
namespace Nagata.Workers.W25

/-- A countable family of nonzero complex polynomials in finitely many variables
has a simultaneous nonvanishing complex point. This proof uses finite root sets. -/
theorem exists_complex_polynomial_avoidance_direct {σ ι : Type*} [Fintype σ] [Countable ι]
    (p : ι → MvPolynomial σ ℂ) (hp : ∀ i, p i ≠ 0) :
    ∃ x : σ → ℂ, ∀ i, MvPolynomial.eval x (p i) ≠ 0 := by
  let : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [Cardinal.mk_complex]
    exact Cardinal.cantor Cardinal.aleph0)
  exact exists_countable_nonzero_eval ℂ p hp

end Nagata.Workers.W25

end

section

/-! Simultaneous polynomial avoidance by genuine distinct projective points in
the standard affine chart. Pairwise difference equations are included explicitly. -/
noncomputable section
namespace Nagata.Workers.W25
open Nagata.ProjectiveGeometry

/-- A countable family of nonzero affine equations admits a simultaneous avoiding
tuple whose first coordinates are pairwise distinct. -/
theorem exists_distinct_affine_avoidance {r : ℕ} {ι : Type*} [Countable ι]
    (p : ι → MvPolynomial (Fin r × Fin 2) ℂ) (hp : ∀ i, p i ≠ 0) :
    ∃ x : Fin r × Fin 2 → ℂ,
      (∀ i, MvPolynomial.eval x (p i) ≠ 0) ∧
      Function.Injective (fun i : Fin r => x (i, 0)) := by
  classical
  let J := {ij : Fin r × Fin r // ij.1 ≠ ij.2}
  let q : Sum ι J → MvPolynomial (Fin r × Fin 2) ℂ :=
    Sum.elim p (fun ij => MvPolynomial.X (ij.val.1, 0) - MvPolynomial.X (ij.val.2, 0))
  have hq : ∀ j, q j ≠ 0 := by
    intro j
    cases j with
    | inl i => exact hp i
    | inr ij =>
      apply sub_ne_zero.mpr
      intro h
      exact ij.property (congrArg Prod.fst (MvPolynomial.X_injective h))
  obtain ⟨x, hx⟩ := exists_complex_polynomial_avoidance_direct q hq
  refine ⟨x, fun i => hx (.inl i), ?_⟩
  intro i j hij
  by_contra hne
  have h := hx (.inr ⟨(i, j), hne⟩)
  apply h
  simp [q, hij]

/-- The affine avoiding tuple defines actual pairwise distinct projective points. -/
theorem exists_projective_affine_avoidance {r : ℕ} {ι : Type*} [Countable ι]
    (p : ι → MvPolynomial (Fin r × Fin 2) ℂ) (hp : ∀ i, p i ≠ 0) :
    ∃ (x : Fin r × Fin 2 → ℂ) (P : OrderedDistinctPoints r),
      (∀ i, P.val i = affinePlanePoint (fun j => x (i, j))) ∧
      (∀ i, MvPolynomial.eval x (p i) ≠ 0) := by
  obtain ⟨x, hx, hinj⟩ := exists_distinct_affine_avoidance p hp
  have hpoints : Function.Injective
      (fun i : Fin r => affinePlanePoint (fun j => x (i, j))) := by
    intro i j h
    apply hinj
    exact congrFun (affinePlanePoint_injective h) 0
  exact ⟨x, ⟨_, hpoints⟩, fun _ => rfl, hx⟩

end Nagata.Workers.W25

end
end

section

/-! Finite-variable polynomial function extensionality over actual C, derived
from the already-checked nonvanishing theorem. -/
namespace Nagata.Workers.W25

/-- Complex polynomials in finitely many variables agree if all evaluations agree. -/
theorem complex_polynomial_funext {σ : Type*} [Fintype σ]
    {p q : MvPolynomial σ ℂ}
    (h : ∀ x : σ → ℂ, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  apply sub_eq_zero.mp
  by_contra hne
  obtain ⟨x, hx⟩ := exists_complex_polynomial_avoidance_direct
    (fun _ : Unit => p - q) (fun _ => hne)
  apply hx ()
  rw [map_sub, h x, sub_self]

end Nagata.Workers.W25

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Forms
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Homogeneous polynomial forms and dehomogenization
-/

section

/-!
# Nonzero homogeneous plane forms and products

The polynomial part of the permutation-product and common-multiple
constructions in manuscript §1, Lemma `lem:universal`.
-/

noncomputable section

namespace Nagata.W16

/-- Homogeneous scaling after an arbitrary coefficient-ring map. This version
also applies to evaluations in localizations of affine coordinate rings. -/
theorem homogeneous_eval₂_scale {σ K R : Type*} [CommSemiring K] [CommSemiring R]
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d)
    (k : K →+* R) (x : σ → R) (a : R) :
    MvPolynomial.eval₂ k (fun i => a * x i) F =
      a ^ d * MvPolynomial.eval₂ k x F := by
  classical
  simp only [MvPolynomial.eval₂_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hF.degree_eq_sum_deg_support hu]
  ac_rfl

open scoped BigOperators

/-- A finite product of nonzero forms has the sum of the prescribed degrees.
The finite set may be empty, in which case the product is the constant one. -/
theorem finite_product_forms {ι : Type*} (s : Finset ι)
    (F : ι → PlanePolynomial) (d : ι → ℕ)
    (hhom : ∀ i ∈ s, (F i).IsHomogeneous (d i))
    (hne : ∀ i ∈ s, F i ≠ 0) :
    (∏ i ∈ s, F i) ≠ 0 ∧
      (∏ i ∈ s, F i).IsHomogeneous (∑ i ∈ s, d i) ∧
      (∏ i ∈ s, F i).totalDegree = ∑ i ∈ s, d i := by
  classical
  have hp : (∏ i ∈ s, F i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hh := MvPolynomial.IsHomogeneous.prod s F d hhom
  exact ⟨hp, hh, hh.totalDegree hp⟩

end Nagata.W16

end
end

section

/-! Binary homogeneous equations on `[U:Z]`, restricted to `Z=1`. -/

noncomputable section

namespace Nagata.W16

open scoped BigOperators

theorem binaryAffine_eq_sum (F : MvPolynomial (Fin 2) ℂ) :
    binaryAffine F = ∑ u ∈ F.support, Polynomial.C (F.coeff u) * Polynomial.X ^ u 0 := by
  classical
  rw [binaryAffine, MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro u _
  simp

theorem binaryAffine_eval (F : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    (binaryAffine F).eval z = MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z else 1) F := by
  classical
  simp [binaryAffine_eq_sum, MvPolynomial.eval_eq', Polynomial.eval_finsetSum]

theorem binaryAffine_normalized {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (x : Fin 2 → ℂ) (hc : x 1 ≠ 0) :
    (binaryAffine F).eval (x 0 / x 1) = (x 1)⁻¹ ^ d * MvPolynomial.eval x F := by
  rw [binaryAffine_eval]
  have hcoords : (fun i : Fin 2 => if i = 0 then x 0 / x 1 else 1) =
      fun i => (x 1)⁻¹ * x i := by
    funext i
    fin_cases i <;> simp [hc, div_eq_mul_inv, mul_comm]
  rw [hcoords]
  exact homogeneous_eval_scale hF x (x 1)⁻¹

theorem binaryAffine_eq_zero_imp {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hf : binaryAffine F = 0) : F = 0 := by
  have hmul : MvPolynomial.X 1 * F = 0 := by
    apply ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).mul hF).eq_zero_of_forall_eval_eq_zero
    intro x
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    by_cases hc : x 1 = 0
    · simp [hc]
    · have hval := binaryAffine_normalized hF x hc
      rw [hf, Polynomial.eval_zero] at hval
      have hz : MvPolynomial.eval x F = 0 :=
        (mul_eq_zero.mp hval.symm).resolve_left (pow_ne_zero d (inv_ne_zero hc))
      rw [hz, mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (MvPolynomial.X_ne_zero 1)

theorem binaryAffine_ne_zero {F : MvPolynomial (Fin 2) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hf : F ≠ 0) : binaryAffine F ≠ 0 := by
  intro hz
  exact hf (binaryAffine_eq_zero_imp hF hz)

end Nagata.W16

end
end

section

/-!
# Faithfulness of the simultaneous affine chart in a product of planes

This is the multihomogeneous extension of single-plane dehomogenization.
The affine chart uses exactly `Fin r × Fin 2` coordinates. In particular,
no product-topology replacement for the product's Zariski geometry is used.
-/

noncomputable section

namespace Nagata.W16

open Nagata.ProjectiveGeometry
open scoped BigOperators

/-- Independent rescaling of the point blocks gives the multidegree factor. -/
theorem multihomogeneous_eval_scale {r : ℕ} (F : MultihomogeneousEquation r)
    (x : Fin r × Fin 3 → ℂ) (a : Fin r → ℂ) :
    MvPolynomial.eval (fun ij => a ij.1 * x ij) F.polynomial =
      (∏ i, a i ^ F.multidegree i) * MvPolynomial.eval x F.polynomial := by
  classical
  simp only [MvPolynomial.eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [mul_pow, Finset.prod_mul_distrib]
  have hdegrees : (∏ ij : Fin r × Fin 3, a ij.1 ^ u ij) =
      ∏ i, a i ^ F.multidegree i := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i _
    change (∏ y : Fin 3, a i ^ u (i, y)) = a i ^ F.multidegree i
    rw [Finset.prod_pow_eq_pow_sum, F.homogeneous u hu i]
  rw [hdegrees]
  ac_rfl

theorem eval_blockDehomogenize {r : ℕ} (F : MultihomogeneousEquation r)
    (x : Fin r × Fin 2 → ℂ) :
    MvPolynomial.eval x (blockDehomogenize F) =
      MvPolynomial.eval
        (fun ij => affinePlaneVector (fun j => x (ij.1, j)) ij.2) F.polynomial := by
  classical
  unfold blockDehomogenize
  rw [← MvPolynomial.eval_assoc]
  apply congrArg (fun z : Fin r × Fin 3 → ℂ => MvPolynomial.eval z F.polynomial)
  funext ij
  rcases ij with ⟨i, j⟩
  fin_cases j <;> simp [affinePlaneVector, Function.comp_apply]

theorem eval_blockDehomogenize_normalized {r : ℕ} (F : MultihomogeneousEquation r)
    (x : Fin r × Fin 3 → ℂ) (hc : ∀ i, x (i, 0) ≠ 0) :
    MvPolynomial.eval (fun ij : Fin r × Fin 2 => x (ij.1, ij.2.succ) / x (ij.1, 0))
        (blockDehomogenize F) =
      (∏ i, (x (i, 0))⁻¹ ^ F.multidegree i) * MvPolynomial.eval x F.polynomial := by
  classical
  rw [eval_blockDehomogenize]
  have hcoords :
      (fun ij : Fin r × Fin 3 =>
        affinePlaneVector (fun j => x (ij.1, j.succ) / x (ij.1, 0)) ij.2) =
      fun ij => (x (ij.1, 0))⁻¹ * x ij := by
    funext ij
    rcases ij with ⟨i, j⟩
    fin_cases j <;> simp [affinePlaneVector, hc i, div_eq_mul_inv] <;> ac_rfl
  rw [hcoords]
  exact multihomogeneous_eval_scale F x (fun i => (x (i, 0))⁻¹)

/-- A zero simultaneous affine restriction forces the multihomogeneous
polynomial itself to vanish. -/
theorem eq_zero_of_blockDehomogenize_eq_zero {r : ℕ}
    (F : MultihomogeneousEquation r) (hchart : blockDehomogenize F = 0) :
    F.polynomial = 0 := by
  classical
  let Q : MvPolynomial (Fin r × Fin 3) ℂ := ∏ i : Fin r, MvPolynomial.X (i, 0)
  have hQ : Q ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact MvPolynomial.X_ne_zero (i, 0)
  have hmul : Q * F.polynomial = 0 := by
    apply Nagata.Workers.W25.complex_polynomial_funext
    intro x
    rw [map_mul, map_zero]
    by_cases hc : ∀ i : Fin r, x (i, 0) ≠ 0
    · have hz := congrArg
        (MvPolynomial.eval (fun ij : Fin r × Fin 2 => x (ij.1, ij.2.succ) / x (ij.1, 0)))
        hchart
      rw [eval_blockDehomogenize_normalized F x hc, map_zero] at hz
      have hn : (∏ i, (x (i, 0))⁻¹ ^ F.multidegree i) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        exact pow_ne_zero _ (inv_ne_zero (hc i))
      rw [(mul_eq_zero.mp hz).resolve_left hn, mul_zero]
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp hc
      have hi0 : x (i, 0) = 0 := Classical.not_not.mp hi
      have heval : MvPolynomial.eval x Q = ∏ i : Fin r, x (i, 0) := by
        simp [Q]
      rw [heval, Finset.prod_eq_zero (Finset.mem_univ i) hi0, zero_mul]
  exact (mul_eq_zero.mp hmul).resolve_left hQ

/-- Every nonzero multihomogeneous equation stays nonzero on the standard
simultaneous affine chart. -/
theorem blockDehomogenize_ne_zero {r : ℕ} (F : MultihomogeneousEquation r)
    (hne : F.polynomial ≠ 0) : blockDehomogenize F ≠ 0 := by
  intro hz
  exact hne (eq_zero_of_blockDehomogenize_eq_zero F hz)

end Nagata.W16

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SquareLinear
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Linear algebra, dimensions, and arithmetic of square configurations
-/

section

/-! The square argument can use ambient homogeneous polynomial lifts supplied
by the normal construction. Their entire space already has dimension <k² for
k≥4, so H¹ vanishing and an all-sections restriction theorem are unnecessary. -/
namespace Nagata.Workers.W24

/-- The ambient ternary degree-k form dimension is less than k² for k≥4. -/
theorem ambientDegreeK_dimension_lt (k : ℕ) (hk : 4 ≤ k) :
    (k + 2).choose 2 < k * k := by
  have hmul : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk
  have hquad : 3 * k + 2 < k * k := by omega
  have hnum : (k + 2) * (k + 1) < 2 * (k * k) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
    omega
  rw [Nat.choose_two_right]
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub]
  omega

end Nagata.Workers.W24

end

section

/-! Scalar-image algebra of the square coefficient contradiction. -/
namespace Nagata.Workers.W24

/-- Nonzero scalar multiplication preserves being outside a linear image. -/
theorem nonzero_smul_outside_range {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (c : W) (hc : c ∉ f.range) (a : K) (ha : a ≠ 0) :
    a • c ∉ f.range := by
  intro h
  exact hc ((f.range.smul_mem_iff ha).mp h)

/-- This is the final evaluation-map contradiction once the coefficient identity
and a nonzero scalar have been supplied by the geometric construction. -/
theorem evaluation_coefficient_contradiction {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (c : W) (hc : c ∉ f.range) (a : K) (ha : a ≠ 0)
    (s : V) (heq : f s = a • c) : False := by
  apply nonzero_smul_outside_range f c hc a ha
  exact ⟨s, heq⟩

end Nagata.Workers.W24

end

section

/-! The actual highest normal coefficient modulo a possibly reducible equation.
No domain structure on the quotient is assumed. -/
noncomputable section
namespace Nagata.Workers.W24
open Polynomial

/-- Above the genuine quotient-polynomial degree, every lift coefficient is
G-divisible and therefore restricts to zero on every component. -/
theorem above_normalResidue_degree_dvd {A : Type*} [CommRing A]
    (G : A) (F : A[X]) (j : ℕ) (hj : (normalResiduePolynomial G F).natDegree < j) :
    G ∣ F.coeff j := by
  have hz := Polynomial.coeff_eq_zero_of_natDegree_lt hj
  rw [normalResiduePolynomial, Polynomial.coeff_map] at hz
  exact (Ideal.Quotient.eq_zero_iff_dvd G (F.coeff j)).mp hz

/-- The highest genuine residue coefficient is not G-divisible. -/
theorem top_normalResidue_coefficient_not_dvd {A : Type*} [CommRing A]
    (G : A) (F : A[X]) (hne : normalResiduePolynomial G F ≠ 0) :
    ¬ G ∣ F.coeff (normalResiduePolynomial G F).natDegree := by
  intro hdiv
  have hz := (Ideal.Quotient.eq_zero_iff_dvd G _).mpr hdiv
  have hcoeff : (normalResiduePolynomial G F).coeff
      (normalResiduePolynomial G F).natDegree = 0 := by
    simpa only [normalResiduePolynomial, Polynomial.coeff_map] using hz
  exact (Polynomial.leadingCoeff_ne_zero.mpr hne) hcoeff

/-- Any ring restriction killing G has degree bounded by the top residue index. -/
theorem restriction_natDegree_le_normalResidue_degree {A B : Type*}
    [CommRing A] [CommRing B] (G : A) (F : A[X]) (f : A →+* B) (hG : f G = 0) :
    (F.map f).natDegree ≤ (normalResiduePolynomial G F).natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  obtain ⟨q, hq⟩ := above_normalResidue_degree_dvd G F j hj
  rw [Polynomial.coeff_map, hq, map_mul, hG, zero_mul]

end Nagata.Workers.W24

end
end

section

namespace Nagata.Workers.W24

/-- The index bound used before splitting the square-case argument. -/
theorem leadingIndex_le_m (k d m j : Nat) (hk : 0 < k)
    (hdj : k * j ≤ d) (hd : d ≤ k * m) : j ≤ m := by
  apply Nat.le_of_not_gt
  intro hmj
  have hmul := Nat.mul_lt_mul_of_pos_left hmj hk
  omega

/-- The previous coefficient then has the normal bundle's exponent. -/
theorem penultimate_exponent (k m : Nat) (hm : 0 < m) :
    k * m - k * (m - 1) = k := by
  have hm' : m = (m - 1) + 1 := by omega
  calc
    k * m - k * (m - 1) = k * ((m - 1) + 1) - k * (m - 1) := by rw [← hm']
    _ = k := by simp [Nat.mul_add]

end Nagata.Workers.W24

end

section

/-! Actual one-variable polynomial statements for the last step of `prop:squares`.
Divisibility is the polynomial expression of the fiber multiplicity condition. -/
namespace Nagata.Workers.W24
open Polynomial

/-- A degree-at-most-m polynomial divisible by (X-c)^m has the required shape. -/
theorem polynomial_eq_leadingCoeff_mul_power {R : Type*} [CommRing R] [Nontrivial R]
    (p : R[X]) (c : R) (m : Nat) (hd : p.natDegree ≤ m)
    (hmult : (X - C c) ^ m ∣ p) :
    p = C p.leadingCoeff * (X - C c) ^ m := by
  apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C c).pow m) hmult
  simpa only [(monic_X_sub_C c).natDegree_pow, natDegree_X_sub_C, mul_one] using hd

/-- The coefficient of X^(m-1) in the translated monic power. -/
theorem power_penultimate_coefficient {R : Type*} [CommRing R] [Nontrivial R]
    (c : R) (m : Nat) (hm : 0 < m) :
    ((X - C c) ^ m).coeff (m - 1) = -((m : R) * c) := by
  have hdeg : ((X - C c) ^ m).natDegree = m := by
    rw [(monic_X_sub_C c).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hnext := (monic_X_sub_C c).nextCoeff_pow m
  rw [nextCoeff_of_natDegree_pos (by rw [hdeg]; exact hm), hdeg,
    nextCoeff_X_sub_C] at hnext
  simpa only [nsmul_eq_mul, mul_neg] using hnext

/-- Coefficient comparison for the actual polynomial, retaining its leading scalar. -/
theorem polynomial_penultimate_coefficient {R : Type*} [CommRing R] [Nontrivial R]
    (p : R[X]) (c : R) (m : Nat) (hm : 0 < m) (hd : p.natDegree ≤ m)
    (hmult : (X - C c) ^ m ∣ p) :
    p.coeff (m - 1) = p.leadingCoeff * (-((m : R) * c)) := by
  have heq := polynomial_eq_leadingCoeff_mul_power p c m hd hmult
  have hcoeff := congrArg (fun q : R[X] => q.coeff (m - 1)) heq
  simpa only [coeff_C_mul, power_penultimate_coefficient c m hm] using hcoeff

/-- The source manuscript's scalar-times-fiber-vector coefficient form. -/
theorem polynomial_penultimate_coefficient_scalar {R : Type*} [CommRing R] [Nontrivial R]
    (p : R[X]) (c : R) (m : Nat) (hm : 0 < m) (hd : p.natDegree ≤ m)
    (hmult : (X - C c) ^ m ∣ p) :
    p.coeff (m - 1) = (-(m : R) * p.leadingCoeff) * c := by
  rw [polynomial_penultimate_coefficient p c m hm hd hmult]
  simp only [mul_neg, neg_mul, mul_assoc]
  rw [mul_left_comm]

end Nagata.Workers.W24

end

section

/-!
Actual restricted homogeneous polynomial functions for the square argument.
These retain precisely the homogeneous lifts produced in §1's normal-polynomial
construction. We do not identify this space with every global section of a
line bundle; that stronger identification is unnecessary for these lifts.
Projective sheaf descent is a separate geometric interface.
-/
noncomputable section
namespace Nagata.Workers.W24
open MvPolynomial

/-- Degree-zero homogeneous plane forms are actual constants. -/
theorem degreeZeroForm_eq_constant (F : PlaneForms 0) :
    F.val = MvPolynomial.C (F.val.coeff 0) := by
  apply MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
  exact (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).mpr F.property

end Nagata.Workers.W24

end
end

section

namespace Nagata.Workers.W24

open Module

/-- A genuine linear map with smaller domain dimension misses a vector. -/
theorem exists_vector_outside_range {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W)
    (hdim : finrank K V < finrank K W) : ∃ c : W, c ∉ f.range := by
  classical
  have hsurj : ¬ Function.Surjective f := by
    intro hs
    have hle := f.finrank_range_le
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hle
    exact (not_lt_of_ge hle) hdim
  simpa only [Function.Surjective, LinearMap.mem_range, not_forall] using hsurj

end Nagata.Workers.W24

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_NormalCoefficients
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Principal restrictions and local normal coefficient families
-/

section

/-!
# Restriction to the principal hypersurface quotient
-/

namespace Nagata.W18

open scoped BigOperators

/-- The direct form needed when maximal factorization returns `¬G ∣ T`. -/
theorem residue_ne_zero_of_not_dvd {A : Type*} [CommRing A]
    (G T : A) (hT : ¬G ∣ T) :
    Ideal.Quotient.mk (Ideal.span ({G} : Set A)) T ≠ 0 := by
  intro hz
  exact hT ((Ideal.Quotient.eq_zero_iff_dvd G T).mp hz)

/-- Direct interface for maximal-factorization APIs returning indivisible remainders. -/
theorem principal_diagonal_polynomial_ne_zero {A : Type*} [CommRing A]
    (s : Finset ℕ) (G : A) (T : ℕ → A) (j : ℕ → ℕ) (u : ℕ)
    (hne : s.Nonempty) (hweight : ∀ a ∈ s, a + j a = u)
    (hT : ∀ a ∈ s, ¬G ∣ T a) :
    (∑ a ∈ s, Polynomial.monomial (j a)
      (Ideal.Quotient.mk (Ideal.span ({G} : Set A)) (T a))) ≠ 0 := by
  apply diagonal_monomial_sum_ne_zero s j _ u hweight hne
  intro a ha
  exact residue_ne_zero_of_not_dvd G (T a) (hT a ha)

end Nagata.W18

end

section

noncomputable section
namespace Nagata.W18

variable {K : Type*} [CommRing K]

/-- Explicit compatibility of both coordinate evaluations. -/
theorem eval_bivariateToNested (a c : K) (F : MvPolynomial (Fin 2) K) :
    ((bivariateToNested F).eval (Polynomial.C c)).eval a =
      MvPolynomial.eval ![a, c] F := by
  have h : (Polynomial.evalRingHom a).comp
      ((Polynomial.evalRingHom (Polynomial.C c)).comp bivariateToNested) =
      MvPolynomial.eval ![a, c] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [bivariateToNested]
    · intro i
      fin_cases i <;> simp [bivariateToNested]
  exact RingHom.congr_fun h F

/-- The generated point ideal is exactly the evaluation kernel, not a
substitute notion of multiplicity. -/
theorem nestedPointIdeal_mem_iff (a c : K) (H : Polynomial (Polynomial K)) :
    H ∈ nestedPointIdeal a c ↔ (H.eval (Polynomial.C c)).eval a = 0 :=
  Polynomial.mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero

theorem pointIdeal_map_bivariateNestedEquiv (a c : K) :
    (Nagata.AffineMultiplicity.pointIdeal ![a, c]).map bivariateNestedEquiv =
      nestedPointIdeal a c := by
  ext H
  rw [Ideal.mem_map_of_equiv]
  constructor
  · rintro ⟨F, hF, rfl⟩
    rw [nestedPointIdeal_mem_iff]
    exact (eval_bivariateToNested a c F).trans
      ((Nagata.AffineMultiplicity.pointIdeal_mem_iff _ _).mp hF)
  · intro hH
    refine ⟨bivariateNestedEquiv.symm H, ?_, bivariateNestedEquiv.apply_symm_apply H⟩
    rw [Nagata.AffineMultiplicity.pointIdeal_mem_iff,
      ← eval_bivariateToNested a c]
    change ((bivariateNestedEquiv (bivariateNestedEquiv.symm H)).eval
      (Polynomial.C c)).eval a = 0
    rw [bivariateNestedEquiv.apply_symm_apply]
    exact (nestedPointIdeal_mem_iff a c H).mp hH

/-- The source ordinary multiplicity hypothesis supplies the nested ideal power. -/
theorem nested_order_of_affine_order (a c : K) (m : ℕ)
    (F : MvPolynomial (Fin 2) K)
    (hF : Nagata.AffineMultiplicity.orderAtLeast ![a, c] m F) :
    bivariateToNested F ∈ (nestedPointIdeal a c) ^ m := by
  have h := Ideal.mem_map_of_mem bivariateNestedEquiv hF
  rw [Ideal.map_pow, pointIdeal_map_bivariateNestedEquiv] at h
  exact h

end Nagata.W18

end
end

section

/-! Finite coefficient-list wrappers and the square-case fiber comparison.
The arbitrary-displacement assertion concerns the top coefficient only.
All coefficient orders are asserted only at zero displacement. -/

noncomputable section
open Polynomial
open scoped BigOperators
namespace Nagata.W18

/-- At zero fiber displacement, every coefficient has the base-order bound.
No degree assumption is needed for this statement. -/
theorem all_coefficients_base_divisibility_at_zero {K : Type*} [CommRing K]
    (H : Polynomial (Polynomial K)) (a : K) (m : ℕ)
    (hH : H ∈ (nestedPointIdeal a 0) ^ m) (j : ℕ) :
    (X - C a) ^ (m - j) ∣ H.coeff j := by
  apply coefficient_dvd_of_coordinate_ideal_power (X - C a) m H _ j
  simpa only [nestedPointIdeal, map_zero, sub_zero] using hH

/-- The actual surface ideal condition supplies the square-case penultimate
fiber coefficient identity, retaining the nonzero leading coefficient. -/
theorem surface_order_penultimate_coefficient {K : Type*} [Field K]
    (H : Polynomial (Polynomial K)) (a c : K) (m : ℕ) (hm : 0 < m)
    (hdeg : H.natDegree ≤ m) (hH : H ∈ (nestedPointIdeal a c) ^ m)
    (htop : (H.coeff m).eval a ≠ 0) :
    (H.coeff (m - 1)).eval a = (-(m : K) * (H.coeff m).eval a) * c := by
  have h := Nagata.Workers.W24.polynomial_penultimate_coefficient_scalar
    (fiberRestriction a H) c m hm ((fiberRestriction_natDegree_le H a).trans hdeg)
    (fiber_power_divides_of_surface_order H a c m hH)
  rwa [fiberRestriction_coeff, fiberRestriction_leadingCoeff H a m hdeg htop] at h

end Nagata.W18

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_AnalyticOrder
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic coefficient order, nested order, and ideal-power multiplicity
-/

section

/-!
# Actual analytic Taylor order implies ordinary polynomial multiplicity
-/

noncomputable section
namespace Nagata.W18

open Nagata.Workers.W30
open Nagata.AffineMultiplicity
open Nagata.Workers.W28

/-- Centered convergent-series vanishing forces every low polynomial coefficient
zero. The nonzero factorials are cancelled in the actual field ℂ. -/
theorem polynomial_coeff_zero_of_centered_powerSeries
    (P : MvPolynomial (Fin 2) ℂ)
    (S : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ)
    (hS : HasFPowerSeriesAt (fun z : ℂ × ℂ => planeValue P z.1 z.2) S 0)
    (m : ℕ) (hzero : ∀ n < m, S n = 0) :
    ∀ ell b : ℕ, ell + b < m → P.coeff (exponentPair ell b) = 0 := by
  intro ell b hlt
  have hd := Nagata.W19.mixed_iteratedDeriv_zero_of_powerSeries 0 hS m hzero ell b hlt
  change mixedDerivative ell b P 0 0 = 0 at hd
  rw [mixedDerivative_zero] at hd
  have hfac : (ell.factorial : ℂ) * (b.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ell))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b))
  exact (mul_eq_zero.mp hd).resolve_left hfac

/-- A convergent series at any actual affine point with low terms zero forces
membership in the corresponding point-ideal power. -/
theorem polynomial_ideal_order_of_powerSeries
    (P : MvPolynomial (Fin 2) ℂ) (p : ℂ × ℂ)
    (S : FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ)
    (hS : HasFPowerSeriesAt (fun z : ℂ × ℂ => planeValue P z.1 z.2) S p)
    (m : ℕ) (hzero : ∀ n < m, S n = 0) :
    orderAtLeast (planePoint p.1 p.2) m P := by
  have hshift := hS.comp_sub (-p)
  simp only [add_neg_cancel] at hshift
  have htranslated : HasFPowerSeriesAt
      (fun z : ℂ × ℂ => planeValue (translateHom (planePoint p.1 p.2) P) z.1 z.2)
      S 0 := by
    apply hshift.congr
    exact Filter.Eventually.of_forall fun z => by
      dsimp only
      rw [planeValue_translate]
      simp only [sub_neg_eq_add, Prod.fst_add, Prod.snd_add]
  apply (orderAtLeast_finTwo_iff_taylor_coeff (planePoint p.1 p.2) m P).mpr
  exact polynomial_coeff_zero_of_centered_powerSeries _ S htranslated m hzero

theorem planePoint_eq_coordinate_function (p : ℂ × ℂ) :
    planePoint p.1 p.2 = (fun i : Fin 2 => if i = 0 then p.1 else p.2) := by
  funext i
  fin_cases i <;> rfl

theorem polynomial_analytic_order_implies_ideal_order
    (P : MvPolynomial (Fin 2) ℂ) (p : ℂ × ℂ) (m : ℕ)
    (hP : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun z : ℂ × ℂ => MvPolynomial.eval
        (fun i => if i = 0 then z.1 else z.2) P) p m) :
    orderAtLeast (fun i : Fin 2 => if i = 0 then p.1 else p.2) m P := by
  obtain ⟨S, hS, hzero⟩ := hP
  have hseries : HasFPowerSeriesAt (fun z : ℂ × ℂ => planeValue P z.1 z.2) S p := by
    simpa only [planeValue, planePoint_eq_coordinate_function] using hS
  have h := polynomial_ideal_order_of_powerSeries P p S hseries m hzero
  rwa [planePoint_eq_coordinate_function] at h

/-- The analytic normal-limit order can now be passed to the actual nested
polynomial point ideal used by the coefficient and fiber-order package. -/
theorem nested_ideal_order_of_analytic_order
    (P : MvPolynomial (Fin 2) ℂ) (a c : ℂ) (m : ℕ)
    (hP : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun z : ℂ × ℂ => MvPolynomial.eval
        (fun i => if i = 0 then z.1 else z.2) P) (a, c) m) :
    bivariateToNested P ∈ (nestedPointIdeal a c) ^ m := by
  apply nested_order_of_affine_order a c m P
  have h := polynomial_analytic_order_implies_ideal_order P (a, c) m hP
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  funext i
  fin_cases i <;> rfl

end Nagata.W18

end
end

section

/-! Direct analytic-to-ideal interface for the actual nested normal polynomial.
Evaluation below is ordinary polynomial evaluation in W followed by U. -/

noncomputable section
namespace Nagata.W18
open Nagata.Workers.W28

/-- Explicit inverse-coordinate evaluation identity. -/
theorem nestedEvaluation_eq_polynomialEvaluation
    (H : Polynomial (Polynomial ℂ)) (z : ℂ × ℂ) :
    (H.eval (Polynomial.C z.2)).eval z.1 =
      MvPolynomial.eval (fun i : Fin 2 => if i = 0 then z.1 else z.2)
        (nestedToBivariate H) := by
  have h := eval_bivariateToNested z.1 z.2 (nestedToBivariate H)
  have hinv : bivariateToNested (nestedToBivariate H) = H :=
    RingHom.congr_fun bivariateToNested_comp_nestedToBivariate H
  rw [hinv] at h
  have hcoords : ![z.1, z.2] = (fun i : Fin 2 => if i = 0 then z.1 else z.2) := by
    funext i
    fin_cases i <;> rfl
  simpa only [hcoords] using h

/-- A genuine convergent analytic-order statement for H(U,W) implies its
actual nested point-ideal-power membership. -/
theorem nested_polynomial_ideal_order_of_analytic_order
    (H : Polynomial (Polynomial ℂ)) (a c : ℂ) (m : ℕ)
    (hH : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun z : ℂ × ℂ => (H.eval (Polynomial.C z.2)).eval z.1) (a, c) m) :
    H ∈ (nestedPointIdeal a c) ^ m := by
  have hP : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun z : ℂ × ℂ => MvPolynomial.eval
        (fun i => if i = 0 then z.1 else z.2) (nestedToBivariate H)) (a, c) m := by
    simpa only [nestedEvaluation_eq_polynomialEvaluation] using hH
  have h := nested_ideal_order_of_analytic_order (nestedToBivariate H) a c m hP
  have hinv : bivariateToNested (nestedToBivariate H) = H :=
    RingHom.congr_fun bivariateToNested_comp_nestedToBivariate H
  rwa [hinv] at h

end Nagata.W18

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ArithmeticReduction
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Factorial dilation and square arithmetic reductions
-/

section

/-! Arithmetic in the permutation-product step of Lemma `lem:universal`.
The input `s` is the natural sum of arbitrary multiplicity entries. No
geometric existence or incidence statement is encoded in these lemmas. -/
namespace Nagata.Workers.W14

/-- A violating multiplicity sum is positive when the degree and point count are positive. -/
theorem multiplicity_sum_pos {r d s : ℕ} (hr : 0 < r) (hd : 0 < d)
    (h : (d : ℝ) * Real.sqrt r ≤ s) : 0 < s := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs' : (0 : ℝ) < s :=
    lt_of_lt_of_le (mul_pos hd' (Real.sqrt_pos.2 hr')) h
  exact_mod_cast hs'

/-- The scalar ratio estimate underlying symmetrization. -/
theorem symmetrized_ratio_le {r d s : ℕ} (hs : 0 < s)
    (h : (d : ℝ) * Real.sqrt r ≤ s) :
    (r : ℝ) * d / s ≤ Real.sqrt r := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  apply (div_le_iff₀ hs').2
  calc
    (r : ℝ) * d = Real.sqrt r * ((d : ℝ) * Real.sqrt r) := by
      calc
        (r : ℝ) * d = (d : ℝ) * (Real.sqrt r * Real.sqrt r) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg r)]
          exact mul_comm _ _
        _ = _ := by ac_rfl
    _ ≤ Real.sqrt r * s := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

/-- Cancel the factorial that occurs in every point's multiplicity. -/
theorem factorial_ratio_eq {r d s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    ((r.factorial * d : ℕ) : ℝ) / (((r - 1).factorial * s : ℕ) : ℝ) =
      (r : ℝ) * d / s := by
  have hf : ((r - 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero (r - 1))
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [← Nat.mul_factorial_pred hr.ne']
  push_cast
  apply (div_eq_div_iff (mul_ne_zero hf hs') hs').2
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- Exact positive degree and common multiplicity produced by the permutation product. -/
theorem factorial_symmetrization {r d s : ℕ} (hr : 0 < r) (hd : 0 < d)
    (h : (d : ℝ) * Real.sqrt r ≤ s) :
    0 < r.factorial * d ∧ 0 < (r - 1).factorial * s ∧
      ((r.factorial * d : ℕ) : ℝ) / (((r - 1).factorial * s : ℕ) : ℝ) ≤
        Real.sqrt r := by
  have hs := multiplicity_sum_pos hr hd h
  refine ⟨Nat.mul_pos (Nat.factorial_pos _) hd,
    Nat.mul_pos (Nat.factorial_pos _) hs, ?_⟩
  rw [factorial_ratio_eq hr hs]
  exact symmetrized_ratio_le hs h

end Nagata.Workers.W14

end

section

namespace Nagata.Workers.W14

/-- For nonsquare point counts a rational homogeneous slope cannot equal the boundary. -/
theorem ratio_ne_sqrt_of_nonsquare (r d m : ℕ) (hr : ¬ IsSquare r) :
    (d : ℝ) / m ≠ Real.sqrt r := by
  intro heq
  apply hr
  apply Rat.isSquare_natCast_iff.mp
  refine ⟨(d : ℚ) / m, ?_⟩
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [heq]
  exact (Real.mul_self_sqrt (Nat.cast_nonneg r)).symm

/-- Consequently a weak homogeneous bound is strict for nonsquare `r`. -/
theorem ratio_lt_sqrt_of_nonsquare {r d m : ℕ} (hr : ¬ IsSquare r)
    (h : (d : ℝ) / m ≤ Real.sqrt r) : (d : ℝ) / m < Real.sqrt r :=
  lt_of_le_of_ne h (ratio_ne_sqrt_of_nonsquare r d m hr)

/-- The two numerical exclusions put the homogeneous slope in the elliptic range. -/
theorem elliptic_ratio_range {r d m : ℕ} (hr : ¬ IsSquare r) (hm : 0 < m)
    (hlow : 3 * m < d) (hhigh : (d : ℝ) / m ≤ Real.sqrt r) :
    3 < (d : ℝ) / m ∧ (d : ℝ) / m < Real.sqrt r := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨(lt_div_iff₀ hm').2 ?_, ratio_lt_sqrt_of_nonsquare hr hhigh⟩
  exact_mod_cast hlow

end Nagata.Workers.W14

end

section

/-! Arithmetic of the square branch, with the equality case retained. -/
namespace Nagata.Workers.W14

/-- The positive square root of a natural square is its natural root. -/
theorem sqrt_nat_square (k : ℕ) : Real.sqrt ((k * k : ℕ) : ℝ) = k := by
  rw [Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg k)]

/-- An equality with a natural square root is equivalent to equality of squares. -/
theorem sqrt_nat_eq_iff (r k : ℕ) : Real.sqrt (r : ℝ) = k ↔ r = k * k := by
  constructor
  · intro h
    have hs := Real.mul_self_sqrt (Nat.cast_nonneg r)
    rw [h] at hs
    exact_mod_cast hs.symm
  · rintro rfl
    exact sqrt_nat_square k

/-- A square point count at least ten has root at least four. -/
theorem square_root_ge_four {r k : ℕ} (hr : 10 ≤ r) (hk : r = k * k) : 4 ≤ k := by
  by_contra h
  have hk3 : k ≤ 3 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h)
  have hs : k * k ≤ 9 := by nlinarith
  omega

/-- For a positive denominator the weak square bound is exactly the integral bound. -/
theorem square_ratio_le_iff {r k d m : ℕ} (hk : r = k * k) (hm : 0 < m) :
    (d : ℝ) / m ≤ Real.sqrt r ↔ d ≤ k * m := by
  rw [(sqrt_nat_eq_iff r k).2 hk]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hmR]
  norm_cast

end Nagata.Workers.W14

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Avoidance
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.embeddedConfiguration_apply _root_.OAI.Nagata.W06.TorusConfiguration.reindexConfiguration_apply _root_.OAI.Nagata.W16.AssociatedBundle.base_mk _root_.OAI.Nagata.W16.AssociatedBundle.base_vectorOfBase _root_.OAI.Nagata.W16.AssociatedBundle.fiberCoordinate_vectorOfBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Countable exceptional closed unions and simultaneous configuration avoidance
-/

section

/-!
The set-theoretic and countability portion of manuscript Lemma `lem:universal`.
The family `A` is arbitrary: the theorems do not assert incidence closedness,
properness, or the existence of a tuple avoiding the exceptional union.
-/
namespace Nagata.Workers.W25

/-- The family occurring in the union is countable when its index type is countable. -/
theorem properFamily_countable {ι X : Type*} [Countable ι] (A : ι → Set X) :
    {S : Set X | ∃ i, A i ≠ Set.univ ∧ S = A i}.Countable := by
  apply (Set.countable_range A).mono
  rintro S ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

/-- Avoiding this one union makes every supported incidence condition universal. -/
theorem member_eq_univ_of_avoids {ι X : Type*} (A : ι → Set X) {x : X}
    (hx : x ∉ exceptionalUnion A) {i : ι} (hi : x ∈ A i) : A i = Set.univ := by
  by_contra h
  exact hx ⟨i, h, hi⟩

/-- Enumerate the proper loci as a natural-number sequence, padding with the empty
set. This also covers the case where there are no proper members. -/
theorem exists_exceptional_sequence {ι X : Type*} [Countable ι] (A : ι → Set X) :
    ∃ E : ℕ → Set X,
      (∀ n, E n = ∅ ∨ ∃ i, A i ≠ Set.univ ∧ E n = A i) ∧
      (∀ x, (∃ n, x ∈ E n) ↔ x ∈ exceptionalUnion A) := by
  classical
  let B : Set (Set X) := insert ∅ {S | ∃ i, A i ≠ Set.univ ∧ S = A i}
  have hB : B.Countable := (properFamily_countable A).insert ∅
  obtain ⟨E, hE⟩ := hB.exists_eq_range ⟨∅, Set.mem_insert _ _⟩
  have hEmem : ∀ n, E n ∈ B := by
    intro n
    rw [hE]
    exact ⟨n, rfl⟩
  refine ⟨E, fun n => hEmem n, ?_⟩
  intro x
  constructor
  · rintro ⟨n, hxn⟩
    rcases hEmem n with hempty | ⟨i, hi, heq⟩
    · rw [hempty] at hxn
      exact False.elim hxn
    · exact ⟨i, hi, heq ▸ hxn⟩
  · rintro ⟨i, hi, hxi⟩
    have hAi : A i ∈ B := Or.inr ⟨i, hi, rfl⟩
    rw [hE] at hAi
    obtain ⟨n, hn⟩ := hAi
    exact ⟨n, hn.symm ▸ hxi⟩

end Nagata.Workers.W25

end

section

/-! Nonempty simultaneous avoidance of any countable family of proper relative
Zariski closed subsets of the actual ordered configuration space. -/
noncomputable section
namespace Nagata.Workers.W25
open Nagata.ProjectiveGeometry

/-- A proper relative closed locus has a nonzero multihomogeneous equation
vanishing at every point of that locus. -/
theorem exists_nonzero_equation_of_proper_closed {r : ℕ}
    (S : Set (OrderedDistinctPoints r)) (hclosed : IsConfigurationZariskiClosed S)
    (hproper : S ≠ Set.univ) :
    ∃ F : MultihomogeneousEquation r, F.polynomial ≠ 0 ∧
      ∀ P ∈ S, equationVanishes F P.val := by
  classical
  obtain ⟨T, ⟨E, hE⟩, hST⟩ := hclosed
  have hex : ∃ P : OrderedDistinctPoints r, P ∉ S := by
    by_contra h
    apply hproper
    ext P
    simp only [Set.mem_univ, iff_true]
    by_contra hp
    exact h ⟨P, hp⟩
  obtain ⟨P, hP⟩ := hex
  have hnot : ¬ ∀ F ∈ E, equationVanishes F P.val := by
    intro h
    exact hP ((hST P).mpr ((hE P.val).mpr h))
  push Not at hnot
  obtain ⟨F, hFE, hF⟩ := hnot
  refine ⟨F, ?_, fun Q hQ => (hE Q.val).mp ((hST Q).mp hQ) F hFE⟩
  intro hzero
  apply hF
  intro v hv hrep
  simp [hzero]

/-- Every countable family of proper relative Zariski closed subsets of the
space of ordered distinct complex projective plane points has a common avoiding point. -/
theorem exists_configuration_avoiding_closed_family {r : ℕ} {ι : Type*} [Countable ι]
    (S : ι → Set (OrderedDistinctPoints r))
    (hclosed : ∀ i, IsConfigurationZariskiClosed (S i))
    (hproper : ∀ i, S i ≠ Set.univ) :
    ∃ P : OrderedDistinctPoints r, ∀ i, P ∉ S i := by
  classical
  choose F hFne hFvan using
    fun i => exists_nonzero_equation_of_proper_closed (S i) (hclosed i) (hproper i)
  obtain ⟨x, P, hP, hx⟩ := exists_projective_affine_avoidance
    (fun i => Nagata.W16.blockDehomogenize (F i))
    (fun i => Nagata.W16.blockDehomogenize_ne_zero (F i) (hFne i))
  refine ⟨P, fun i hPS => ?_⟩
  apply hx i
  rw [Nagata.W16.eval_blockDehomogenize]
  exact hFvan i P hPS
    (fun k => affinePlaneVector (fun j => x (k, j)))
    (fun k => affinePlaneVector_ne_zero (fun j => x (k, j)))
    (fun k => (hP k).symm)

/-- The specific exceptional union of proper members of a closed incidence family
has nonempty complement; it is one union for all indices simultaneously. -/
theorem exists_outside_exceptionalUnion {r : ℕ} {ι : Type*} [Countable ι]
    (A : ι → Set (OrderedDistinctPoints r))
    (hclosed : ∀ i, IsConfigurationZariskiClosed (A i)) :
    ∃ P : OrderedDistinctPoints r, P ∉ exceptionalUnion A := by
  obtain ⟨P, hP⟩ := exists_configuration_avoiding_closed_family
    (fun i : {i // A i ≠ Set.univ} => A i.val)
    (fun i => hclosed i.val) (fun i => i.property)
  refine ⟨P, ?_⟩
  rintro ⟨i, hi, hPi⟩
  exact hP ⟨i, hi⟩ hPi

/-- Natural-number exceptional sequence matching the full target's quantifier shape.
Its complement is nonempty and exactly the complement of the proper-locus union. -/
theorem exists_closed_exceptional_sequence {r : ℕ} {ι : Type*} [Countable ι]
    (A : ι → Set (OrderedDistinctPoints r))
    (hclosed : ∀ i, IsConfigurationZariskiClosed (A i)) :
    ∃ E : ℕ → Set (OrderedDistinctPoints r),
      (∀ n, IsConfigurationZariskiClosed (E n) ∧ E n ≠ Set.univ) ∧
      (∃ P, ∀ n, P ∉ E n) ∧
      (∀ P, (∀ n, P ∉ E n) ↔ P ∉ exceptionalUnion A) := by
  obtain ⟨E, hEn, hcover⟩ := exists_exceptional_sequence A
  have havoid : ∀ P, (∀ n, P ∉ E n) ↔ P ∉ exceptionalUnion A := by
    intro P
    constructor
    · intro hP hPe
      obtain ⟨n, hn⟩ := (hcover P).mpr hPe
      exact hP n hn
    · intro hP n hn
      exact hP ((hcover P).mp ⟨n, hn⟩)
  obtain ⟨P, hP⟩ := exists_outside_exceptionalUnion A hclosed
  refine ⟨E, ?_, ⟨P, (havoid P).mpr hP⟩, havoid⟩
  intro n
  rcases hEn n with hempty | ⟨i, hi, hEi⟩
  · rw [hempty]
    exact ⟨isConfigurationZariskiClosed_empty r, configuration_empty_ne_univ r⟩
  · rw [hEi]
    exact ⟨hclosed i, hi⟩

end Nagata.Workers.W25

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Interpolation
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Constructive interpolation on finite horizontal rows
-/

section

noncomputable section
open scoped BigOperators
open Polynomial
namespace Nagata.W01.RowLagrange
variable {F : Type*} [Field F]

attribute [local instance] OAI.Nagata.W01.RowLagrange.instDecidableEq_solutions
/-- Degree bound for a finite product of ordinary linear factors. -/
theorem product_natDegree_le {ι : Type*} (s : Finset ι) (K : ι → F) :
    (∏ i ∈ s, (X - C (K i))).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    exact Polynomial.natDegree_mul_le.trans (by
      simpa only [Polynomial.natDegree_X_sub_C, Nat.add_comm] using Nat.add_le_add_right ih 1)

theorem basis_eval_self (s : Finset F) (x : F) : (basis s x).eval x = 1 := by
  classical
  have h : ∏ y ∈ s.erase x, (x-y) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro y hy
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hy).1.symm
  simp only [basis, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  exact inv_mul_cancel₀ h

theorem basis_eval_other (s : Finset F) {x y : F} (hxy : x ≠ y) (hy : y ∈ s) :
    (basis s x).eval y = 0 := by
  classical
  simp only [basis, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  have h : ∏ z ∈ s.erase x, (y-z) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩) (sub_self _)
  rw [h, mul_zero]

theorem basis_natDegree_le (s : Finset F) (x : F) :
    (basis s x).natDegree ≤ (s.erase x).card :=
  (Polynomial.natDegree_C_mul_le _ _).trans (product_natDegree_le _ id)

theorem interpolate_eval (s : Finset F) (v : F → F) {x : F} (hx : x ∈ s) :
    (interpolate s v).eval x = v x := by
  classical
  simp only [interpolate, eval_finsetSum, eval_mul, eval_C]
  rw [Finset.sum_eq_single x]
  · rw [basis_eval_self, mul_one]
  · intro y hy hyx
    rw [basis_eval_other s hyx hx, mul_zero]
  · intro h
    exact False.elim (h hx)

theorem interpolate_degree_lt (s : Finset F) (v : F → F) :
    (interpolate s v).degree < s.card := by
  classical
  apply lt_of_le_of_lt (Polynomial.degree_sum_le _ _)
  rw [Nat.cast_withBot]
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe s.card)).2
  intro x hx
  have hdeg : (C (v x) * basis s x).natDegree ≤ s.card - 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by
      simpa [Finset.card_erase_of_mem hx] using basis_natDegree_le s x)
  apply lt_of_le_of_lt (Polynomial.degree_le_natDegree)
  exact WithBot.coe_lt_coe.mpr
    (lt_of_le_of_lt hdeg (Nat.sub_lt (Finset.card_pos.mpr ⟨x,hx⟩) (by decide : 0<1)))

end Nagata.W01.RowLagrange

end
end

section

noncomputable section
open scoped BigOperators
open Polynomial

namespace Nagata.W01

theorem monomial_mem {q m b l : ℕ} (hb : b < m) (hl : l < q * (m-b)) :
    monomial b l ∈ monomialSpace q m :=
  Submodule.subset_span ⟨b, hb, l, hl, rfl⟩

/-- A product of two univariate polynomials has the advertised monomial support. -/
theorem separable_mem {q m : ℕ} (p Q : ℂ[X])
    (h : ∀ b ∈ p.support, ∀ l ∈ Q.support, b < m ∧ l < q * (m-b)) :
    (fun z : Plane => p.eval z.1 * Q.eval z.2) ∈ monomialSpace q m := by
  have heq : (fun z : Plane => p.eval z.1 * Q.eval z.2) =
      ∑ b ∈ p.support, ∑ l ∈ Q.support,
        (p.coeff b * Q.coeff l) • monomial b l := by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monomial,
      Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro l hl
    ring
  rw [heq]
  apply Submodule.sum_mem
  intro b hb
  apply Submodule.sum_mem
  intro l hl
  exact Submodule.smul_mem _ _ (monomial_mem (h b hb l hl).1 (h b hb l hl).2)

theorem rowPrefix_eval (K : ℕ → ℂ) (n : ℕ) (y : ℂ) :
    (rowPrefix K n).eval y = ∏ i ∈ Finset.range n, (y - K i) := by
  simp [rowPrefix, Polynomial.eval_prod]

theorem rowPrefix_eval_earlier (K : ℕ → ℂ) {i n : ℕ} (hi : i < n) :
    (rowPrefix K n).eval (K i) = 0 := by
  rw [rowPrefix_eval]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hi) (sub_self _)

theorem rowPrefix_eval_ne_zero (K : ℕ → ℂ) (n : ℕ)
    (hK : ∀ i < n, K n ≠ K i) : (rowPrefix K n).eval (K n) ≠ 0 := by
  rw [rowPrefix_eval]
  exact Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hK i (Finset.mem_range.mp hi))

theorem rowPrefix_natDegree_le (K : ℕ → ℂ) (n : ℕ) :
    (rowPrefix K n).natDegree ≤ n := by
  simpa [rowPrefix] using RowLagrange.product_natDegree_le (Finset.range n) K

/-- Ordinary interpolation, with the degree bound retained even for an empty row. -/
theorem exists_row_polynomial (xs : Finset ℂ) (v : ℂ → ℂ) :
    ∃ p : ℂ[X], p.degree < xs.card ∧ ∀ x ∈ xs, p.eval x = v x := by
  exact ⟨RowLagrange.interpolate xs v, RowLagrange.interpolate_degree_lt xs v,
    fun x hx => RowLagrange.interpolate_eval xs v hx⟩

/-- Each row correction belongs to the exact staircase of allowed monomials. -/
theorem correction_mem {q m n : ℕ} (K : ℕ → ℂ) (xs : Finset ℂ) (p : ℂ[X])
    (hp : p.degree < xs.card) (hcard : xs.card ≤ m)
    (horder : n + 1 ≤ q * (m - xs.card + 1)) :
    (fun z : Plane => p.eval z.1 * (rowPrefix K n).eval z.2) ∈ monomialSpace q m := by
  apply separable_mem
  intro b hb l hl
  have hbcard : b < xs.card := by
    exact WithBot.coe_lt_coe.mp
      (lt_of_le_of_lt (Polynomial.le_degree_of_mem_supp b hb) hp)
  have hlbound : l ≤ n :=
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hl)).trans
      (rowPrefix_natDegree_le K n)
  have hsub : m - xs.card + 1 ≤ m - b := by omega
  constructor
  · omega
  · exact lt_of_lt_of_le (by omega : l < q * (m - xs.card + 1))
      (Nat.mul_le_mul_left q hsub)

/-- Constructive interpolation on finitely many ordered rows.
The explicit ordered-row bound is derived from the manuscript row counts separately. -/
theorem interpolate_ordered_rows (q m s : ℕ) (K : ℕ → ℂ) (xs : ℕ → Finset ℂ)
    (hK : ∀ i < s, ∀ j < s, K i = K j → i = j)
    (hcard : ∀ i < s, (xs i).card ≤ m)
    (horder : ∀ i < s, i + 1 ≤ q * (m - (xs i).card + 1))
    (v : Plane → ℂ) :
    ∃ f ∈ monomialSpace q m, ∀ i < s, ∀ x ∈ xs i, f (x, K i) = v (x, K i) := by
  have step : ∀ n ≤ s, ∃ f ∈ monomialSpace q m,
      ∀ i < n, ∀ x ∈ xs i, f (x, K i) = v (x, K i) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      intro i hi
      omega
    | succ n ih =>
      intro hn
      obtain ⟨f, hf, hfv⟩ := ih (by omega)
      have hns : n < s := by omega
      have hQ : (rowPrefix K n).eval (K n) ≠ 0 := by
        apply rowPrefix_eval_ne_zero
        intro i hi heq
        have := hK n hns i (by omega) heq
        omega
      obtain ⟨p, hp, hpv⟩ := exists_row_polynomial (xs n)
        (fun x => (v (x, K n) - f (x, K n)) / (rowPrefix K n).eval (K n))
      let c : Plane → ℂ := fun z => p.eval z.1 * (rowPrefix K n).eval z.2
      refine ⟨f + c, Submodule.add_mem _ hf
        (correction_mem K (xs n) p hp (hcard n hns) (horder n hns)), ?_⟩
      intro i hi x hx
      by_cases hin : i = n
      · subst i
        change f (x, K n) + p.eval x * (rowPrefix K n).eval (K n) = v (x, K n)
        rw [hpv x hx, div_mul_cancel₀ _ hQ]
        ring
      · have hil : i < n := by omega
        change f (x, K i) + p.eval x * (rowPrefix K n).eval (K i) = v (x, K i)
        rw [rowPrefix_eval_earlier K hil, mul_zero, add_zero, hfv i hil x hx]
  exact step s le_rfl

/-- The same construction with rows indexed by `Fin s`. -/
theorem interpolate_fin_rows (q m s : ℕ) (K : Fin s → ℂ)
    (xs : Fin s → Finset ℂ) (hK : Function.Injective K)
    (hcard : ∀ i, (xs i).card ≤ m)
    (horder : ∀ i, i.val + 1 ≤ q * (m - (xs i).card + 1))
    (v : Plane → ℂ) :
    ∃ f ∈ monomialSpace q m, ∀ i, ∀ x ∈ xs i, f (x, K i) = v (x, K i) := by
  let K' : ℕ → ℂ := fun i => if h : i < s then K ⟨i, h⟩ else 0
  let xs' : ℕ → Finset ℂ := fun i => if h : i < s then xs ⟨i, h⟩ else ∅
  have hK' : ∀ i < s, ∀ j < s, K' i = K' j → i = j := by
    intro i hi j hj heq
    have h := hK (by simpa [K', hi, hj] using heq)
    exact congrArg Fin.val h
  have hcard' : ∀ i < s, (xs' i).card ≤ m := by
    intro i hi
    simpa [xs', hi] using hcard ⟨i, hi⟩
  have horder' : ∀ i < s, i + 1 ≤ q * (m - (xs' i).card + 1) := by
    intro i hi
    simpa [xs', hi] using horder ⟨i, hi⟩
  obtain ⟨f, hf, hv⟩ := interpolate_ordered_rows q m s K' xs' hK' hcard' horder' v
  refine ⟨f, hf, ?_⟩
  intro i x hx
  have hx' : x ∈ xs' i.val := by simpa [xs', i.isLt] using hx
  simpa [K', i.isLt] using hv i.val i.isLt x hx'

/-- Realization preserves the exact span of permitted bivariate monomials. -/
theorem exists_polynomialSpace_of_mem {q m : ℕ} {f : Plane → ℂ}
    (hf : f ∈ monomialSpace q m) :
    ∃ p ∈ polynomialSpace q m, planeEval p = f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨b, hb, l, hl, rfl⟩ := hf
    refine ⟨MvPolynomial.X 0 ^ b * MvPolynomial.X 1 ^ l,
      Submodule.subset_span ⟨b, hb, l, hl, rfl⟩, ?_⟩
    funext z
    simp [planeEval, monomial]
  | zero =>
    exact ⟨0, Submodule.zero_mem _, by funext z; simp [planeEval]⟩
  | add f g hf hg ihf ihg =>
    obtain ⟨p, hp, rfl⟩ := ihf
    obtain ⟨Q, hQ, rfl⟩ := ihg
    exact ⟨p + Q, Submodule.add_mem _ hp hQ, by funext z; simp [planeEval]⟩
  | smul a f hf ih =>
    obtain ⟨p, hp, rfl⟩ := ih
    exact ⟨a • p, Submodule.smul_mem _ a hp, by funext z; simp [planeEval]⟩

end Nagata.W01

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Enclosure
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Enclosing polygons and real slice profiles
-/

section

/-!
Real-coordinate enclosure in §04, Lemma `exponent-enclosure` of the manuscript
at fd47dd0a0011f54e9e1ca9c45cb9d022f25c2d30. These are finite geometry lemmas;
no assertion identifying a geometric section space with an exponent set is made.
-/
namespace Nagata.ExponentEnclosure

lemma positivePart_of_nonpos {x : ℝ} (h : x ≤ 0) : positivePart x = 0 :=
  max_eq_right h

lemma positivePart_of_nonneg {x : ℝ} (h : 0 ≤ x) : positivePart x = x :=
  max_eq_left h

/-- The source polygon is contained in D_lam, including its upper-index tip.
The hypotheses here are weaker than the manuscript's positive parameter bounds. -/
theorem polygon_containment {ρ a Δ lam X Y : ℝ}
    (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δ) (hlam : lam ≤ 1)
    (hslack : ρ + Δ * ρ / 9 < lam * a - 9 * (1 - lam))
    (h : exponentPolygon ρ a Δ X Y) : enclosingPolygon a lam X Y := by
  rcases h with ⟨hX, hXtop, hYlo, hYhi⟩
  refine ⟨hX, ?_, ?_⟩
  · have hp : 0 ≤ positivePart (X - 1) := le_max_right _ _
    have hprod := mul_nonneg hΔ hp
    linarith
  · by_cases hXone : X ≤ 1
    · rw [positivePart_of_nonpos (by linarith : X - 1 ≤ 0)] at hYhi
      have hmax : positivePart (X - lam) ≤ 1 - lam := by
        exact max_le (by linarith) (by linarith)
      have hprod := mul_nonneg hΔ hρ
      nlinarith
    · have hXone' : 1 ≤ X := le_of_lt (lt_of_not_ge hXone)
      rw [positivePart_of_nonneg (by linarith : 0 ≤ X - 1)] at hYhi
      rw [positivePart_of_nonneg (by linarith : 0 ≤ X - lam)]
      have hscaled : Δ * (X - 1) ≤ Δ * (ρ / 9) :=
        mul_le_mul_of_nonneg_left (by linarith) hΔ
      nlinarith

/-- The degree-zero block lies exactly on both boundary lines. -/
theorem degree_zero_tip {ρ a Δ : ℝ} (hρ : 0 ≤ ρ) :
    exponentPolygon ρ a Δ (1 + ρ / 9) (-a - ρ / 9 * (a - Δ)) := by
  unfold exponentPolygon
  rw [positivePart_of_nonneg (by linarith : 0 ≤ 1 + ρ / 9 - 1)]
  constructor
  · linarith
  constructor
  · exact le_rfl
  constructor <;> nlinarith

/-- Normalization of a first-branch exponent interval, j ≤ m. -/
theorem first_interval_normalized {ρ a Δ m j K U : ℝ}
    (hm : 0 < m) (hρ : 0 ≤ ρ) (hj : 0 ≤ j) (hjm : j ≤ m)
    (hlo : U - a * j < K) (hhi : K < U - a * j + m * ρ) :
    exponentPolygon ρ a Δ (j / m) ((K - U) / m) := by
  have hdiv : j / m ≤ 1 := (div_le_one hm).mpr hjm
  unfold exponentPolygon
  rw [positivePart_of_nonpos (by linarith : j / m - 1 ≤ 0)]
  refine ⟨div_nonneg hj hm.le, by linarith, ?_, ?_⟩
  · simp only [mul_zero, add_zero]
    apply (le_div_iff₀ hm).mpr
    have heq : -a * (j / m) * m = -a * j := by field_simp [ne_of_gt hm]
    rw [heq]
    linarith
  · simp only [mul_zero, add_zero]
    apply (div_le_iff₀ hm).mpr
    have heq : (-a * (j / m) + ρ) * m = -a * j + m * ρ := by
      field_simp [ne_of_gt hm]
    rw [heq]
    linarith

/-- Normalization of a second-branch interval expressed relative to U_0. -/
theorem second_interval_normalized {ρ a Δ m j K U : ℝ}
    (hm : 0 < m) (hjm : m ≤ j) (hjtop : j ≤ m * (1 + ρ / 9))
    (hlo : U - a * j + Δ * (j - m) ≤ K)
    (hhi : K ≤ U - a * j + m * ρ + (Δ - 9) * (j - m)) :
    exponentPolygon ρ a Δ (j / m) ((K - U) / m) := by
  have hdiv : 1 ≤ j / m := (one_le_div hm).mpr hjm
  unfold exponentPolygon
  rw [positivePart_of_nonneg (by linarith : 0 ≤ j / m - 1)]
  refine ⟨by linarith, (div_le_iff₀ hm).mpr (by nlinarith), ?_, ?_⟩
  · apply (le_div_iff₀ hm).mpr
    have heq : (-a * (j / m) + Δ * (j / m - 1)) * m =
        -a * j + Δ * (j - m) := by field_simp [ne_of_gt hm]
    rw [heq]
    linarith
  · apply (div_le_iff₀ hm).mpr
    have heq : (-a * (j / m) + ρ + (Δ - 9) * (j / m - 1)) * m =
        -a * j + m * ρ + (Δ - 9) * (j - m) := by field_simp [ne_of_gt hm]
    rw [heq]
    linarith

/-- Algebraic identity identifying the lower interval endpoint in the second branch. -/
theorem second_lower_endpoint (a Δ m j h : ℝ) :
    (h - 9 * (j - m)) / 9 * (a - Δ) - (h / 9 * (a - Δ) + m * a) =
      -a * j + Δ * (j - m) := by ring

/-- The corresponding upper endpoint after adding the interval length n. -/
theorem second_upper_endpoint (a Δ m j h : ℝ) :
    (h - 9 * (j - m)) / 9 * (a - Δ) + (h - 9 * (j - m)) -
        (h / 9 * (a - Δ) + m * a) =
      -a * j + h + (Δ - 9) * (j - m) := by ring

/-- Every raw exponent obeys the manuscript's polygon inequalities. -/
theorem rawExponent_normalized {d m h ρ a Δ j K : ℝ}
    (hm : 0 < m) (hρ : 0 ≤ ρ) (hdegree : h = 3 * (d - 3 * m))
    (hratio : h = m * ρ) (hmem : rawExponent d m h a Δ j K) :
    exponentPolygon ρ a Δ (j / m)
      ((K - (h / 9 * (a - Δ) + m * a)) / m) := by
  rcases hmem with hfirst | hsecond | htip
  · rcases hfirst with ⟨hj, hjm, hlo, hhi⟩
    apply first_interval_normalized hm hρ hj hjm
    · nlinarith [hlo]
    · nlinarith [hhi]
  · rcases hsecond with ⟨hjm, hjtop, _, hlo, hhi⟩
    apply second_interval_normalized hm hjm.le
    · nlinarith
    · have hid := second_lower_endpoint a Δ m j h
      linarith
    · have hid := second_upper_endpoint a Δ m j h
      nlinarith
  · rcases htip with ⟨_, _, hzero, hK⟩
    have hj : j / m = 1 + ρ / 9 := by
      apply (div_eq_iff (ne_of_gt hm)).mpr
      nlinarith
    have hY : (K - (h / 9 * (a - Δ) + m * a)) / m =
        -a - ρ / 9 * (a - Δ) := by
      apply (div_eq_iff (ne_of_gt hm)).mpr
      rw [hK, hratio]
      ring
    rw [hj, hY]
    exact degree_zero_tip hρ

/-- The integer exponent-set arithmetic maps into the enclosing polygon. This
uses actual integer indices, without assuming any analytic/geometric bridge. -/
theorem integer_exponent_enclosure {d m h ρ a Δ lam : ℝ} {j K : ℤ}
    (hm : 0 < m) (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δ) (hlam : lam ≤ 1)
    (hdegree : h = 3 * (d - 3 * m)) (hratio : h = m * ρ)
    (hslack : ρ + Δ * ρ / 9 < lam * a - 9 * (1 - lam))
    (hmem : rawExponent d m h a Δ (j : ℝ) (K : ℝ)) :
    enclosingPolygon a lam ((j : ℝ) / m)
      (((K : ℝ) - (h / 9 * (a - Δ) + m * a)) / m) :=
  polygon_containment hρ hΔ hlam hslack
    (rawExponent_normalized hm hρ hdegree hratio hmem)

end Nagata.ExponentEnclosure

end

section

noncomputable section

namespace Nagata.W04

/-- Dilation by any positive real factor preserves the actual inequalities. -/
theorem polygon_dilation (a lam scale x y : ℝ) (hscale : 0 < scale) :
    InPolygon a (scale * lam) (scale * x) (scale * y) ↔ InPolygon a lam x y := by
  have hmax : max (scale * x - scale * lam) 0 = scale * max (x - lam) 0 := by
    rw [mul_max_of_nonneg _ _ (le_of_lt hscale)]
    congr 1 <;> ring
  unfold InPolygon
  rw [hmax]
  have hlo : -a * (scale * x) = scale * (-a * x) := by ring
  have hup : -a * (scale * x) + (scale * lam) * a - 9 * (scale * max (x - lam) 0) =
      scale * (-a * x + lam * a - 9 * max (x - lam) 0) := by ring
  rw [hup, hlo]
  simp only [mul_nonneg_iff_of_pos_left hscale, mul_le_mul_iff_right₀ hscale]

/-- Positive coordinate dilation gives exactly D_lambda = lambda D_1. -/
theorem polygon_scaling (a lam x y : ℝ) (hlam : 0 < lam) :
    InPolygon a lam (lam * x) (lam * y) ↔ InPolygon a 1 x y := by
  simpa using polygon_dilation a 1 lam x y hlam

private theorem le_one_sub_div_iff (a x y : ℝ) (ha : 0 < a) :
    x ≤ 1 - y / a ↔ a * x ≤ a - y := by
  have h : x ≤ 1 - y / a ↔ y / a ≤ 1 - x := by constructor <;> intro h <;> linarith
  rw [h, div_le_iff₀ ha]
  constructor <;> intro h <;> nlinarith

/-- Exact horizontal slice above the horizontal axis; empty cases are included. -/
theorem positive_slice (a x y : ℝ) (ha : 0 < a) (hy : 0 ≤ y) :
    InPolygon a 1 x y ↔ 0 ≤ x ∧ x ≤ 1 - y / a := by
  rw [le_one_sub_div_iff a x y ha]
  constructor
  · rintro ⟨hx, hlo, hup⟩
    refine ⟨hx, ?_⟩
    have hm := le_max_right (x - 1) (0 : ℝ)
    nlinarith
  · rintro ⟨hx, hup⟩
    have hx1 : x ≤ 1 := by nlinarith
    unfold InPolygon
    rw [max_eq_right (by linarith : x - 1 ≤ 0)]
    refine ⟨hx, ?_, ?_⟩
    · have hax : 0 ≤ a * x := mul_nonneg (le_of_lt ha) hx
      nlinarith
    · nlinarith

/-- Exact horizontal slice below the horizontal axis; empty cases are included. -/
theorem negative_slice (a x y : ℝ) (ha : 0 < a) (hy : y ≤ 0) :
    InPolygon a 1 x y ↔ -y / a ≤ x ∧ x ≤ 1 - y / (a + 9) := by
  have ha9 : 0 < a + 9 := by linarith
  rw [div_le_iff₀ ha, le_one_sub_div_iff (a + 9) x y ha9]
  constructor
  · rintro ⟨hx, hlo, hup⟩
    refine ⟨by nlinarith, ?_⟩
    have hm := le_max_left (x - 1) (0 : ℝ)
    nlinarith
  · rintro ⟨hlo, hup⟩
    have hx : 0 ≤ x := by nlinarith
    refine ⟨hx, by nlinarith, ?_⟩
    by_cases hx1 : x ≤ 1
    · rw [max_eq_right (by linarith : x - 1 ≤ 0)]
      have hax : a * x ≤ a := by nlinarith
      nlinarith
    · rw [max_eq_left (by linarith : 0 ≤ x - 1)]
      nlinarith

/-- The negative-height interval width in the manuscript has the asserted slope. -/
theorem negative_width_identity (a y : ℝ) (ha : 0 < a) :
    (1 - y / (a + 9)) - (-y / a) = 1 + y / (a * (1 + a / 9)) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have ha90 : a + 9 ≠ 0 := ne_of_gt (by linarith)
  have ht : 1 + a / 9 ≠ 0 := ne_of_gt (by
    have h := div_pos ha (show (0 : ℝ) < 9 by norm_num)
    linarith)
  field_simp
  ring

/-- The width formula is the actual difference of interval endpoints. -/
theorem unit_slice_width (a y : ℝ) (ha : 0 < a) :
    SliceUpper a y - SliceLower a y = UnitSliceWidth a y := by
  by_cases hy : 0 ≤ y
  · simp [SliceUpper, SliceLower, UnitSliceWidth, hy]
  · simp only [SliceUpper, SliceLower, UnitSliceWidth, ite_eq_right hy]
    exact negative_width_identity a y ha

/-- The endpoint functions describe the polygon's actual slice exactly. -/
theorem unit_slice_interval (a x y : ℝ) (ha : 0 < a) :
    InPolygon a 1 x y ↔ SliceLower a y ≤ x ∧ x ≤ SliceUpper a y := by
  by_cases hy : 0 ≤ y
  · simp only [SliceLower, SliceUpper, ite_eq_left hy]
    exact positive_slice a x y ha hy
  · simp only [SliceLower, SliceUpper, ite_eq_right hy]
    exact negative_slice a x y ha (le_of_lt (lt_of_not_ge hy))

/-- No horizontal slice has width greater than one. -/
theorem unit_width_le_one (a y : ℝ) (ha : 0 < a) : UnitSliceWidth a y ≤ 1 := by
  unfold UnitSliceWidth
  split_ifs with hy
  · have h := div_nonneg hy (le_of_lt ha)
    linarith
  · have hA : 0 ≤ a * (1 + a / 9) := mul_nonneg (le_of_lt ha) (by
      have h := div_pos ha (show (0 : ℝ) < 9 by norm_num)
      linarith)
    have h := div_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hy)) hA
    linarith

/-- The width threshold yields a single closed interval of heights. -/
theorem unit_width_threshold (a y s : ℝ) (ha : 0 < a)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    s ≤ UnitSliceWidth a y ↔
      -a * (1 + a / 9) * (1 - s) ≤ y ∧ y ≤ a * (1 - s) := by
  have hA : 0 < a * (1 + a / 9) := mul_pos ha (by
    have h := div_pos ha (show (0 : ℝ) < 9 by norm_num)
    linarith)
  have htop : 0 ≤ a * (1 - s) := by
    have hsabs : |s| ≤ 1 := (abs_of_nonneg hs).symm ▸ hs1
    exact mul_nonneg ha.le (sub_nonneg.mpr (le_abs_self s |>.trans hsabs))
  have hbot : -a * (1 + a / 9) * (1 - s) ≤ 0 := by
    nlinarith [mul_nonneg (le_of_lt hA) (show 0 ≤ 1 - s by linarith)]
  unfold UnitSliceWidth
  split_ifs with hy
  · rw [le_one_sub_div_iff a s y ha]
    constructor <;> intro h
    · exact ⟨le_trans hbot hy, by nlinarith⟩
    · nlinarith [h.2]
  · have hy0 : y ≤ 0 := le_of_lt (lt_of_not_ge hy)
    have hid : 1 + y / (a * (1 + a / 9)) =
        1 - (-y) / (a * (1 + a / 9)) := by ring
    rw [hid, le_one_sub_div_iff (a * (1 + a / 9)) s (-y) hA]
    constructor <;> intro h
    · exact ⟨by nlinarith, le_trans hy0 htop⟩
    · nlinarith [h.1]

/-- Every scaled horizontal slice has width at most the dilation factor. -/
theorem scaled_width_le_scale (a scale U y : ℝ) (ha : 0 < a) (hscale : 0 ≤ scale) :
    ScaledSliceWidth a scale U y ≤ scale := by
  unfold ScaledSliceWidth
  simpa using mul_le_mul_of_nonneg_left (unit_width_le_one a ((y - U) / scale) ha) hscale

/-- Positive scaling and translation preserve the exact endpoint description. -/
theorem scaled_slice_interval (a scale U x y : ℝ) (ha : 0 < a) (hscale : 0 < scale) :
    InPolygon a scale x (y - U) ↔
      scale * SliceLower a ((y - U) / scale) ≤ x ∧
      x ≤ scale * SliceUpper a ((y - U) / scale) := by
  have hp := polygon_scaling a scale (x / scale) ((y - U) / scale) hscale
  rw [mul_div_cancel₀ _ (ne_of_gt hscale), mul_div_cancel₀ _ (ne_of_gt hscale)] at hp
  rw [hp, unit_slice_interval a (x / scale) ((y - U) / scale) ha]
  rw [le_div_iff₀ hscale, div_le_iff₀ hscale]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2]

/-- The scaled width also equals the difference of its actual endpoints. -/
theorem scaled_slice_width (a scale U y : ℝ) (ha : 0 < a) :
    scale * SliceUpper a ((y - U) / scale) -
      scale * SliceLower a ((y - U) / scale) = ScaledSliceWidth a scale U y := by
  rw [← mul_sub, unit_slice_width a ((y - U) / scale) ha]
  rfl

/-- The exact closed height interval, including both zero-width tips. -/
theorem scaled_width_threshold (a scale U y s : ℝ)
    (ha : 0 < a) (hscale : 0 < scale) (hs : 0 ≤ s) (hsupper : s ≤ scale) :
    s ≤ ScaledSliceWidth a scale U y ↔
      U - a * (1 + a / 9) * (scale - s) ≤ y ∧
      y ≤ U + a * (scale - s) := by
  have hsunit : s / scale ≤ 1 := by
    rw [div_le_iff₀ hscale]
    simpa using hsupper
  unfold ScaledSliceWidth
  have hw : s ≤ scale * UnitSliceWidth a ((y - U) / scale) ↔
      s / scale ≤ UnitSliceWidth a ((y - U) / scale) := by
    rw [div_le_iff₀ hscale]
    rw [mul_comm]
  rw [hw, unit_width_threshold a ((y - U) / scale) (s / scale) ha
    (div_nonneg hs (le_of_lt hscale)) hsunit]
  rw [le_div_iff₀ hscale, div_le_iff₀ hscale]
  have hid (c : ℝ) : c * (1 - s / scale) * scale = c * (scale - s) := by
    field_simp
  rw [hid, hid]
  constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2]

end Nagata.W04

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Intervals
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Counting integers in open intervals; Integral residue classes of theta exponents
-/

section

/-! Integer interval counting used in Lemma `integer-rows`, section 04.
The finite set contains distinct integers by construction; real endpoints and
singleton intervals are allowed. -/
namespace Nagata.W02

/-- A nonempty finite set of integers occupies at least `card - 1` units. -/
theorem card_le_max_sub_min_add_one (s : Finset ℤ) (hs : s.Nonempty) :
    (s.card : ℤ) ≤ s.max' hs - s.min' hs + 1 := by
  have hsub : s ⊆ Finset.Icc (s.min' hs) (s.max' hs) := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨s.min'_le x hx, s.le_max' x hx⟩
  have hc := Finset.card_le_card hsub
  have hm := s.min'_le_max' hs
  have hi := Int.card_Icc_of_le (s.min' hs) (s.max' hs) (show s.min' hs ≤ s.max' hs + 1 by omega)
  have hcast : (s.card : ℤ) ≤ (Finset.card (Finset.Icc (s.min' hs) (s.max' hs)) : ℤ) := by
    exact_mod_cast hc
  omega

/-- A finite set of integers in a nonempty real interval has cardinality at
most the interval length plus one. No alignment assumption is needed. -/
theorem card_le_interval_length_add_one (s : Finset ℤ) (a b : ℝ)
    (hab : a ≤ b) (h : ∀ k ∈ s, a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b) :
    (s.card : ℝ) ≤ b - a + 1 := by
  by_cases hs : s.Nonempty
  · have hc := card_le_max_sub_min_add_one s hs
    have hcR : (s.card : ℝ) ≤ (s.max' hs : ℝ) - (s.min' hs : ℝ) + 1 := by
      exact_mod_cast hc
    have hmin := (h _ (s.min'_mem hs)).1
    have hmax := (h _ (s.max'_mem hs)).2
    linarith
  · have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [hz, Finset.card_empty, Nat.cast_zero]
    linarith

/-- If the interval length is strictly less than an integer `m`, at most `m`
integer positions can occur. This includes empty and singleton rows. -/
theorem card_le_of_interval_length_lt (s : Finset ℤ) (a b : ℝ) (m : ℕ)
    (hab : a ≤ b) (h : ∀ k ∈ s, a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b)
    (hlen : b - a < (m : ℝ)) : s.card ≤ m := by
  have hc := card_le_interval_length_add_one s a b hab h
  have hh : (s.card : ℝ) < ((m + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hn : s.card < m + 1 := by exact_mod_cast hh
  omega

/-- At least `t` integer positions force interval length at least `t - 1`. -/
theorem sub_one_le_interval_length (s : Finset ℤ) (a b : ℝ) (t : ℕ)
    (hab : a ≤ b) (h : ∀ k ∈ s, a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b)
    (ht : t ≤ s.card) : (t : ℝ) - 1 ≤ b - a := by
  have hc := card_le_interval_length_add_one s a b hab h
  have htR : (t : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast ht
  linarith

end Nagata.W02

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ExponentSets
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.Workers.W12.B0_apply _root_.OAI.Nagata.Workers.W12.columnComplexEquiv_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite exponent sets for theta coefficient spaces
-/

section

/-!
# The manuscript's actual finite exponent set
-/
namespace Nagata.FiniteExponents

/-- The integer floor bound is exactly the real bound used by the enclosure. -/
theorem integer_degree_bound (d j : ℤ) :
    j ≤ d / 3 ↔ (j : ℝ) ≤ (d : ℝ) / 3 := by
  rw [Int.le_ediv_iff_mul_le (show (0 : ℤ) < 3 by decide)]
  constructor
  · intro h
    have hc : (j : ℝ) * 3 ≤ (d : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    have hc : (j : ℝ) * 3 ≤ (d : ℝ) := by linarith
    exact_mod_cast hc

theorem mem_exponentSet_iff_raw {d m j K : ℤ} {a Δ : ℝ} :
    (j, K) ∈ exponentSet d m a Δ ↔
      Nagata.ExponentEnclosure.rawExponent (d : ℝ) (m : ℝ)
        (3 * ((d : ℝ) - 3 * (m : ℝ))) a Δ (j : ℝ) (K : ℝ) := by
  rw [mem_exponentSet_iff]
  unfold Nagata.ExponentEnclosure.rawExponent firstLower secondLower commonDegree sourceDegree
  have hn : (3 : ℝ) * ((d : ℝ) - 3 * (j : ℝ)) =
      3 * ((d : ℝ) - 3 * (m : ℝ)) - 9 * ((j : ℝ) - (m : ℝ)) := by ring
  have h0 : (0 : ℤ) ≤ j ↔ (0 : ℝ) ≤ (j : ℝ) := by norm_cast
  have hjm : j ≤ m ↔ (j : ℝ) ≤ (m : ℝ) := by norm_cast
  have hmj : m < j ↔ (m : ℝ) < (j : ℝ) := by norm_cast
  have hz : d - 3 * j = 0 ↔ (d : ℝ) - 3 * (j : ℝ) = 0 := by norm_cast
  have hp : 0 < d - 3 * j ↔ (0 : ℝ) < (d : ℝ) - 3 * (j : ℝ) := by norm_cast
  have hK : K = 0 ↔ (K : ℝ) = 0 := by norm_cast
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, hn]
  simp only [h0, hjm, hmj, integer_degree_bound, hp, hz, hK]

/-- Positive common degree and the manuscript's nonintegrality condition make
S nonempty; the construction has not substituted an empty column domain. -/
theorem exponentSet_nonempty {d m : ℤ} {a Δ : ℝ}
    (hm : 0 ≤ m) (hd : 3 * m < d)
    (hU : firstLower d m 0 a Δ ∉ Set.range (Int.cast : ℤ → ℝ)) :
    (exponentSet d m a Δ).Nonempty := by
  have hh : 0 < commonDegree d m := by
    unfold commonDegree
    linarith
  let U := firstLower d m 0 a Δ
  let K : ℤ := ⌊U⌋ + 1
  have hfloor : (⌊U⌋ : ℝ) < U := Int.floor_lt_self_iff.mpr hU
  have hhreal : (1 : ℝ) ≤ (commonDegree d m : ℝ) := by exact_mod_cast hh
  have hlo : U < (K : ℝ) := by
    dsimp [K]
    simpa only [Int.cast_add, Int.cast_one] using Int.lt_floor_add_one U
  have hhi : (K : ℝ) < U + (commonDegree d m : ℝ) := by
    dsimp [K]
    push_cast
    linarith
  refine ⟨(0, K), mem_exponentSet_iff.mpr ?_⟩
  exact Or.inl ⟨le_rfl, hm, hlo, hhi⟩

end Nagata.FiniteExponents

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_RowData
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

/-!
# Sorted finite row data, column fibres, and cardinality bounds
-/

/-!
# Sorting tuples by their values

## Main declarations

* `Tuple.sort`: given `f : Fin n → α`, produces a permutation on `Fin n`
* `Tuple.monotone_sort`: `f ∘ Tuple.sort f` is `Monotone`
-/

namespace Nagata.Workers.W10.LocalTupleSort

variable {n : ℕ}
variable {α : Type*} [LinearOrder α]

theorem self_comp_sort (f : Fin n → α) : f ∘ sort f = graph.proj ∘ graphEquiv₂ f :=
  show graph.proj ∘ (graphEquiv₁ f ∘ (graphEquiv₁ f).symm) ∘ (graphEquiv₂ f).toEquiv = _ by simp

theorem monotone_proj (f : Fin n → α) : Monotone (graph.proj : graph f → α) := by
  rintro ⟨⟨x, i⟩, hx⟩ ⟨⟨y, j⟩, hy⟩ (_ | h)
  · exact le_of_lt ‹_›
  · simp [graph.proj]

theorem monotone_sort (f : Fin n → α) : Monotone (f ∘ sort f) := by
  rw [self_comp_sort]
  exact (monotone_proj f).comp (graphEquiv₂ f).monotone

end Nagata.Workers.W10.LocalTupleSort

/-!
# Ordered row bounds
-/

namespace Nagata.Workers.W10

section

/-! Finite-index cardinality bounds and permutation invariance for manuscript Section 4. -/

/-- Reordering the complete row set preserves every distribution count. -/
theorem distribution_card_permutation {s : ℕ} (N : Fin s → ℕ)
    (σ : Equiv.Perm (Fin s)) (t : ℕ) :
    (Finset.univ.filter fun i => t ≤ N (σ i)).card =
      (Finset.univ.filter fun i => t ≤ N i).card := by
  apply Finset.card_equiv σ
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The zero-based ordered row inequality on a finite index type. -/
theorem fin_ordered_row_bound {s : ℕ} (N : Fin s → ℕ) (q m : ℕ)
    (horder : Antitone N) (hpos : ∀ i, 1 ≤ N i) (hsize : ∀ i, N i ≤ m)
    (hdistribution : ∀ t, 1 ≤ t → t ≤ m →
      (Finset.univ.filter fun j => t ≤ N j).card ≤ q * (m - t + 1))
    (i : Fin s) : i.val + 1 ≤ q * (m - N i + 1) := by
  have hindex : i.val + 1 ≤ (Finset.univ.filter fun j => N i ≤ N j).card := by
    calc
      i.val + 1 = (Finset.Iic i).card := (Fin.card_Iic i).symm
      _ ≤ (Finset.univ.filter fun j => N i ≤ N j).card := by
        apply Finset.card_le_card
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, horder (Finset.mem_Iic.mp hj)⟩
  exact hindex.trans (hdistribution (N i) (hpos i) (hsize i))

/-! The literal three-branch exponent set is exactly the disjoint union of its
coefficient fibers, retaining the degree-zero column. -/
open Nagata.FiniteExponents

end

/-! Genuine finite Cartesian-product rows; specializes definitionally to plane rows. -/
section
variable {α β : Type*}

theorem mem_rowXs {S : Finset (α × β)} {x : α} {K : β} :
    x ∈ rowXs S K ↔ (x, K) ∈ S := by
  classical
  constructor
  · intro hx
    obtain ⟨p, hp, hpx⟩ := Finset.mem_image.mp hx
    obtain ⟨hp, hpk⟩ := Finset.mem_filter.mp hp
    have heq : p = (x, K) := Prod.ext hpx hpk
    simpa only [heq] using hp
  · intro hp
    exact Finset.mem_image.mpr
      ⟨(x, K), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩

theorem rowXs_nonempty {S : Finset (α × β)} {K : β} (hK : K ∈ rowHeights S) :
    (rowXs S K).Nonempty := by
  classical
  obtain ⟨p, hp, hpk⟩ := Finset.mem_image.mp hK
  refine ⟨p.1, mem_rowXs.mpr ?_⟩
  simpa only [← hpk, Prod.eta] using hp

theorem snd_mem_rowHeights {S : Finset (α × β)} {p : α × β} (hp : p ∈ S) :
    p.2 ∈ rowHeights S := by
  classical
  exact Finset.mem_image.mpr ⟨p, hp, rfl⟩

/-- A finite enumeration of actual represented heights preserves the row counts. -/
theorem row_distribution_card (S : Finset (α × β))
    (e : Fin (rowHeights S).card ≃ rowHeights S) (t : ℕ) :
    (Finset.univ.filter fun i => t ≤ (rowXs S (e i).val).card).card =
      ((rowHeights S).filter fun K => t ≤ (rowXs S K).card).card := by
  classical
  apply Finset.card_bij (fun i _ => (e i).val)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨(e i).property, (Finset.mem_filter.mp hi).2⟩
  · intro i hi j hj heq
    exact e.injective (Subtype.ext heq)
  · intro K hK
    let k : rowHeights S := ⟨K, (Finset.mem_filter.mp hK).1⟩
    refine ⟨e.symm k, ?_, ?_⟩
    · simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply] using (Finset.mem_filter.mp hK).2
    · exact congrArg Subtype.val (e.apply_symm_apply k)

end

/-!
# Sorting finite rows
-/

theorem descendingRowPermutation_antitone {s : ℕ} (N : Fin s → ℕ) :
    Antitone (N ∘ descendingRowPermutation N) :=
  LocalTupleSort.monotone_sort (α := OrderDual ℕ) (fun i => N i)

/-- Every finite row family satisfying the distribution hypotheses admits an
ordering satisfying the precise inequality needed by constructive interpolation. -/
theorem exists_ordered_rows {s : ℕ} (N : Fin s → ℕ) (q m : ℕ)
    (hpos : ∀ i, 1 ≤ N i) (hsize : ∀ i, N i ≤ m)
    (hdistribution : ∀ t, 1 ≤ t → t ≤ m →
      (Finset.univ.filter fun j => t ≤ N j).card ≤ q * (m - t + 1)) :
    ∃ σ : Equiv.Perm (Fin s), Antitone (N ∘ σ) ∧
      ∀ i : Fin s, i.val + 1 ≤ q * (m - N (σ i) + 1) := by
  let σ := descendingRowPermutation N
  refine ⟨σ, descendingRowPermutation_antitone N, ?_⟩
  intro i
  apply fin_ordered_row_bound (N ∘ σ) q m (descendingRowPermutation_antitone N)
    (fun j => hpos (σ j)) (fun j => hsize (σ j))
  intro t ht htm
  change (Finset.univ.filter fun j => t ≤ N (σ j)).card ≤ q * (m - t + 1)
  rw [distribution_card_permutation N σ t]
  exact hdistribution t ht htm

end Nagata.Workers.W10

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CollisionBounds
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Coefficient convergence, collision estimates, and compactness
-/

section

/-! Coefficient convergence for a fixed finite family of local scalar section
expressions. This supplies the uniform-convergence part of the fixed-τ
compactness argument independently of how those section expressions are built. -/

namespace Nagata.W20

open Filter Metric
open scoped Topology BigOperators

variable {R : Type*} [NormedRing R]

/-- Finite coefficient convergence is uniform wherever all basis functions
have fixed uniform bounds. -/
theorem uniform_linear_combination_of_bounds {ι X : Type*} [Fintype ι]
    (K : Set X) (b : ι → X → R) (B : ι → ℝ)
    (hB : ∀ i z, z ∈ K → ‖b i z‖ ≤ B i)
    (c : ℕ → ι → R) (c₀ : ι → R)
    (hc : ∀ i, Tendsto (fun n => c n i) atTop (𝓝 (c₀ i))) :
    TendstoUniformlyOn (fun n z => ∑ i, c n i * b i z)
      (fun z => ∑ i, c₀ i * b i z) atTop K := by
  classical
  have herr : Tendsto (fun n => ∑ i, ‖c n i - c₀ i‖ * B i) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ =>
      ((hc i).sub (tendsto_const_nhds (x := c₀ i))).norm.mul (tendsto_const_nhds (x := B i)))
    simpa only [sub_self, norm_zero, zero_mul, Finset.sum_const_zero] using h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [herr.eventually_lt_const hε] with n hn
  intro z hz
  calc
    dist (∑ i, c₀ i * b i z) (∑ i, c n i * b i z)
        = ‖∑ i, (c n i - c₀ i) * b i z‖ := by
            rw [dist_comm, dist_eq_norm, ← Finset.sum_sub_distrib]
            simp only [sub_mul]
    _ ≤ ∑ i, ‖(c n i - c₀ i) * b i z‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖c n i - c₀ i‖ * ‖b i z‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact norm_mul_le _ _
    _ ≤ ∑ i, ‖c n i - c₀ i‖ * B i := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hB i z hz) (norm_nonneg _)
    _ < ε := hn

/-- On a compact set, continuity of the finitely many fixed basis functions
supplies the required bounds. -/
theorem uniform_linear_combination_on_compact {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] (K : Set X) (hK : IsCompact K)
    (b : ι → X → R) (hb : ∀ i, ContinuousOn (b i) K)
    (c : ℕ → ι → R) (c₀ : ι → R)
    (hc : ∀ i, Tendsto (fun n => c n i) atTop (𝓝 (c₀ i))) :
    TendstoUniformlyOn (fun n z => ∑ i, c n i * b i z)
      (fun z => ∑ i, c₀ i * b i z) atTop K := by
  classical
  have hbounds := fun i => hK.exists_bound_of_continuousOn (hb i)
  let B : ι → ℝ := fun i => Classical.choose (hbounds i)
  apply uniform_linear_combination_of_bounds K b B
  · intro i z hz
    exact Classical.choose_spec (hbounds i) z hz
  · exact hc

/-- For a finite holomorphic (or merely continuous) local basis on an open
complex domain, coefficient convergence gives locally uniform convergence. -/
theorem locally_uniform_linear_combination {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] [LocallyCompactSpace X]
    {U : Set X} (hU : IsOpen U) (b : ι → X → R)
    (hb : ∀ i, ContinuousOn (b i) U)
    (c : ℕ → ι → R) (c₀ : ι → R)
    (hc : ∀ i, Tendsto (fun n => c n i) atTop (𝓝 (c₀ i))) :
    TendstoLocallyUniformlyOn (fun n z => ∑ i, c n i * b i z)
      (fun z => ∑ i, c₀ i * b i z) atTop U := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr
  intro K hKU hK
  exact uniform_linear_combination_on_compact K hK b (fun i => (hb i).mono hKU) c c₀ hc

end Nagata.W20

end

section

namespace Nagata.W20

open Filter
open scoped Topology

/-- Unit coefficient vectors have a subsequence with a nonzero unit limit.
The `ProperSpace` instance is supplied by finite dimensionality over ℝ or ℂ. -/
theorem unit_subsequence {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (v : ℕ → E) (hv : ∀ n, ‖v n‖ = 1) :
    ∃ a : E, ‖a‖ = 1 ∧ a ≠ 0 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 a) := by
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    (isCompact_sphere (0 : E) 1).tendsto_subseq (fun n => by
      simpa only [Metric.mem_sphere, dist_zero_right] using hv n)
  have hnorm : ‖a‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using ha
  refine ⟨a, hnorm, ?_, φ, hφ, hlim⟩
  intro ha0
  simp [ha0] at hnorm

end Nagata.W20

end

section

namespace Nagata.W20
open Filter Metric
open scoped Topology BigOperators
variable {𝕜 : Type*} [NormedField 𝕜]

/-- A point in the half disk stays at least half a radius from its boundary. -/
theorem boundary_distance_lower {z ξ : 𝕜} {r : ℝ}
    (hz : ‖z‖ = r) (hξ : ‖ξ‖ ≤ r / 2) : r / 2 ≤ ‖z - ξ‖ := by
  have h := norm_sub_norm_le z ξ
  linarith

/-- Uniform lower bound on the collision divisor along the boundary circle. -/
theorem collision_product_boundary_lower {ι : Type*} [Fintype ι]
    (ξ : ι → 𝕜) (k : ℕ) {r : ℝ} (hr : 0 < r)
    (hξ : ∀ i, ‖ξ i‖ ≤ r / 2) {z : 𝕜} (hz : ‖z‖ = r) :
    (r / 2) ^ (k * Fintype.card ι) ≤ ‖∏ i, (z - ξ i) ^ k‖ := by
  classical
  rw [norm_prod]
  have hp : (∏ _i : ι, (r / 2) ^ k) ≤ ∏ i : ι, ‖(z - ξ i) ^ k‖ := by
    apply Finset.prod_le_prod
    · intro i _
      exact pow_nonneg (by positivity) k
    · intro i _
      rw [norm_pow]
      exact pow_le_pow_left₀ (by positivity) (boundary_distance_lower hz (hξ i)) k
  simpa only [Finset.prod_const, Finset.card_univ, ← pow_mul] using hp

/-- The explicit collision factors converge to the expected power, with
exponent equal to the sum of the multiplicities of all factors. -/
theorem collision_product_tendsto {ι : Type*} [Fintype ι]
    (ξ : ℕ → ι → 𝕜) (k : ℕ) (hξ : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 0))
    (z : 𝕜) :
    Tendsto (fun n => ∏ i, (z - ξ n i) ^ k) atTop
      (𝓝 (z ^ (k * Fintype.card ι))) := by
  classical
  have hp := tendsto_finsetProd (Finset.univ : Finset ι)
    (fun i _ => ((tendsto_const_nhds (x := z)).sub (hξ i)).pow k)
  simpa only [sub_zero, Finset.prod_const, Finset.card_univ, ← pow_mul] using hp

/-- Version of the collision growth estimate allowing a finite initial
segment to be discarded, as required by locally uniform convergence. -/
theorem collision_limit_growth_eventually {ι : Type*} [Fintype ι]
    (ξ : ℕ → ι → 𝕜) (k : ℕ) (hξ : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 0))
    (H G : ℕ → 𝕜 → 𝕜) (f : 𝕜 → 𝕜) (z : 𝕜) (C : ℝ)
    (hlim : Tendsto (fun n => H n z) atTop (𝓝 (f z)))
    (hfactor : ∀ n, H n z = (∏ i, (z - ξ n i) ^ k) * G n z)
    (hbound : ∀ᶠ n in atTop, ‖G n z‖ ≤ C) :
    ‖f z‖ ≤ ‖z‖ ^ (k * Fintype.card ι) * C := by
  have hp := (collision_product_tendsto ξ k hξ z).norm.mul
    (tendsto_const_nhds (x := C))
  apply le_of_tendsto_of_tendsto hlim.norm (by simpa only [norm_pow] using hp)
  filter_upwards [hbound] with n hn
  rw [hfactor n, norm_mul]
  exact mul_le_mul_of_nonneg_left hn (norm_nonneg _)

end Nagata.W20

end

section

/-! Explicit distinct configurations approaching the origin inside any prescribed
open neighborhood. All choices are made at a fixed parameter value. -/

namespace Nagata.W20
open Filter Metric
open scoped Topology

theorem collisionCenters_injective (q : ℕ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Function.Injective (collisionCenters q r n) := by
  intro i j hij
  apply Fin.ext
  apply Nat.cast_injective (R := ℝ)
  have heq : r * (i.val : ℝ) / ((q + 1 : ℝ) * (n + 1 : ℝ)) =
      r * (j.val : ℝ) / ((q + 1 : ℝ) * (n + 1 : ℝ)) :=
    Complex.ofReal_injective hij
  have hd : ((q + 1 : ℝ) * (n + 1 : ℝ)) ≠ 0 := by positivity
  exact mul_left_cancel₀ (ne_of_gt hr) ((div_left_inj' hd).mp heq)

theorem collisionCenters_mem_ball (q : ℕ) {r : ℝ} (hr : 0 < r)
    (n : ℕ) (i : Fin q) : collisionCenters q r n i ∈ ball 0 r := by
  have hi : (i.val : ℝ) < q + 1 := by exact_mod_cast Nat.lt_succ_of_lt i.isLt
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hd : (0 : ℝ) < (q + 1) * (n + 1) := by positivity
  have hir : (i.val : ℝ) < (q + 1 : ℝ) * (n + 1 : ℝ) := by nlinarith
  have hnonneg : 0 ≤ r * (i.val : ℝ) / ((q + 1 : ℝ) * (n + 1 : ℝ)) := by positivity
  simp only [Metric.mem_ball, dist_zero_right, collisionCenters, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact (div_lt_iff₀ hd).mpr (mul_lt_mul_of_pos_left hir hr)

theorem collisionCenters_tendsto (q : ℕ) (r : ℝ) (i : Fin q) :
    Tendsto (fun n => collisionCenters q r n i) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (r * (i.val : ℝ) / (q + 1 : ℝ)) *
      (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := r * (i.val : ℝ) / (q + 1 : ℝ))).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  simpa [collisionCenters, div_mul_eq_div_mul_one_div, Function.comp_def] using hc

/-- Every open neighborhood of zero admits one sequence of injective q-tuples,
all lying in the neighborhood, with every point converging to zero. -/
theorem exists_collision_centers {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (q : ℕ) : ∃ ξ : ℕ → Fin q → ℂ,
      (∀ n, Function.Injective (ξ n)) ∧ (∀ n i, ξ n i ∈ U) ∧
      (∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 0)) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  exact ⟨collisionCenters q r, collisionCenters_injective q hr,
    fun n i => hsub (collisionCenters_mem_ball q hr n i), collisionCenters_tendsto q r⟩

end Nagata.W20

end

section

/-! A quantitative replacement for the zero-count portion of Rouché's theorem:
a power growth bound on a holomorphic function forces the corresponding order
of vanishing, by extending its bounded quotient across the origin. -/

namespace Nagata.W20

open Filter Metric Set
open scoped Topology

/-- A holomorphic function bounded by C |z|^N has vanishing order at least N.
The proof uses the actual removable-singularity theorem, not an order axiom. -/
theorem analyticOrderAt_lower_of_growth (f : ℂ → ℂ) (N : ℕ) {r C : ℝ}
    (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball 0 r))
    (hbound : ∀ z ∈ ball (0 : ℂ) r, ‖f z‖ ≤ ‖z‖ ^ N * C) :
    (N : ℕ∞) ≤ analyticOrderAt f 0 := by
  by_cases hN : N = 0
  · simp [hN]
  let Q : ℂ → ℂ := fun z => f z / z ^ N
  have hQdiff : DifferentiableOn ℂ Q (ball 0 r \ {0}) := by
    apply (hf.mono sdiff_subset).div (differentiableOn_id.pow N)
    intro z hz
    exact pow_ne_zero N hz.2
  have hQbound : BddAbove ((norm ∘ Q) '' (ball 0 r \ {0})) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change ‖f z / z ^ N‖ ≤ C
    rw [norm_div, norm_pow]
    apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hz.2) N)).mpr
    simpa only [mul_comm] using hbound z hz.1
  let G := Function.update Q 0 (limUnder (𝓝[≠] (0 : ℂ)) Q)
  have hG : DifferentiableOn ℂ G (ball 0 r) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ hr)
      hQdiff hQbound
  apply (natCast_le_analyticOrderAt (hf.analyticAt (ball_mem_nhds _ hr))).mpr
  refine ⟨G, hG.analyticAt (ball_mem_nhds _ hr), ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
  by_cases hz0 : z = 0
  · subst z
    have hf0 : f 0 = 0 := by
      have h := hbound 0 (mem_ball_self hr)
      simpa [zero_pow hN] using h
    simp [hf0, zero_pow hN]
  · change f z = (z - 0) ^ N • Function.update Q 0 (limUnder (𝓝[≠] (0 : ℂ)) Q) z
    rw [Function.update_of_ne hz0, sub_zero, smul_eq_mul]
    change f z = z ^ N * (f z / z ^ N)
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero N hz0)]

end Nagata.W20

end

section

namespace Nagata.W20

open Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- Uniform convergence on a compact set gives one bound for all sufficiently
late functions, by bounding the limit and taking uniform error at most one. -/
theorem eventual_uniform_bound_on_compact {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (H : ℕ → X → E) (f : X → E)
    (hf : ContinuousOn f K) (hlim : TendstoUniformlyOn H f atTop K) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖H n z‖ ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨M + 1, ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) 1 zero_lt_one] with n hn
  intro z hz
  apply (norm_le_norm_add_norm_sub (f z) (H n z)).trans
  apply add_le_add (hM z hz)
  exact le_of_lt (by simpa only [dist_eq_norm] using hn z hz)

/-- Finitely many centers converging to zero eventually all belong to the
same half disk. No uniformity in an infinite index set is presumed. -/
theorem centers_eventually_half_disk {ι : Type*} [Finite ι]
    (ξ : ℕ → ι → E) (hξ : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, ∀ i, ‖ξ n i‖ ≤ r / 2 := by
  apply Filter.eventually_all.mpr
  intro i
  filter_upwards [(hξ i).eventually (ball_mem_nhds (0 : E) (half_pos hr))] with n hn
  exact le_of_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hn)

end Nagata.W20

end

section

namespace Nagata.W20
open Filter Metric
open scoped Topology BigOperators

/-- Maximum-modulus quotient estimate. If f=P*g on the boundary, P is
bounded away from zero there, and the actual quotient g is holomorphic inside,
then g is uniformly bounded on the whole closed disk. -/
theorem quotient_bound_on_closedBall (f P g : ℂ → ℂ) {r a M : ℝ}
    (hr : 0 < r) (ha : 0 < a)
    (hg : DiffContOnCl ℂ g (ball 0 r))
    (hfactor : ∀ z ∈ sphere (0 : ℂ) r, f z = P z * g z)
    (hlower : ∀ z ∈ sphere (0 : ℂ) r, a ≤ ‖P z‖)
    (hupper : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) : ‖g z‖ ≤ M / a := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg
  · intro w hw
    have hws : w ∈ sphere (0 : ℂ) r := by
      simpa only [frontier_ball (0 : ℂ) hr.ne'] using hw
    apply (le_div_iff₀ ha).mpr
    calc
      ‖g w‖ * a ≤ ‖g w‖ * ‖P w‖ :=
        mul_le_mul_of_nonneg_left (hlower w hws) (norm_nonneg _)
      _ = ‖f w‖ := by rw [hfactor w hws, norm_mul, mul_comm]
      _ ≤ M := hupper w hws
  · simpa only [closure_ball (0 : ℂ) hr.ne'] using hz

end Nagata.W20

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Collision
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Fixed-curve holomorphic collision bounds
-/

section

namespace Nagata.W20

open Filter Metric
open scoped Topology BigOperators

/-- A quantitative holomorphic collision theorem. The total vanishing order
is k times the number of centers, with no convergence assumption on quotients. -/
theorem order_collision_of_holomorphic_factorization {ι : Type*} [Fintype ι]
    (ξ : ℕ → ι → ℂ) (k : ℕ) (H G : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    {r M : ℝ} (hr : 0 < r)
    (hξlim : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 0))
    (hξbound : ∀ᶠ n in atTop, ∀ i, ‖ξ n i‖ ≤ r / 2)
    (hf : DifferentiableOn ℂ f (ball 0 r))
    (hlim : ∀ z ∈ ball (0 : ℂ) r, Tendsto (fun n => H n z) atTop (𝓝 (f z)))
    (hG : ∀ n, DiffContOnCl ℂ (G n) (ball 0 r))
    (hfactor : ∀ n, ∀ z ∈ closedBall (0 : ℂ) r,
      H n z = (∏ i, (z - ξ n i) ^ k) * G n z)
    (hupper : ∀ᶠ n in atTop, ∀ z ∈ sphere (0 : ℂ) r, ‖H n z‖ ≤ M) :
    (↑(k * Fintype.card ι) : ℕ∞) ≤ analyticOrderAt f 0 := by
  classical
  let a := (r / 2) ^ (k * Fintype.card ι)
  have ha : 0 < a := pow_pos (by positivity) _
  apply analyticOrderAt_lower_of_growth f (k * Fintype.card ι) hr hf
  intro z hz
  apply collision_limit_growth_eventually ξ k hξlim H G f z (M / a) (hlim z hz)
  · intro n
    exact hfactor n z (ball_subset_closedBall hz)
  · filter_upwards [hξbound, hupper] with n hξn hn
    apply quotient_bound_on_closedBall (H n) (fun w => ∏ i, (w - ξ n i) ^ k)
      (G n) hr ha (hG n)
    · intro w hw
      exact hfactor n w (sphere_subset_closedBall hw)
    · intro w hw
      apply collision_product_boundary_lower (ξ n) k hr hξn
      simpa only [Metric.mem_sphere, dist_zero_right] using hw
    · exact hn
    · exact ball_subset_closedBall hz

/-- Collision on an actual open complex domain. Locally uniform convergence
supplies holomorphicity of the limit and the required uniform boundary bound;
only the genuine holomorphic factorizations remain as explicit inputs. -/
theorem collision_of_locally_uniform_limit_and_factorizations
    {ι : Type*} [Fintype ι] {U : Set ℂ} (hU : IsOpen U)
    (ξ : ℕ → ι → ℂ) (k : ℕ) (H G : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    {r : ℝ} (hr : 0 < r) (hsub : closedBall (0 : ℂ) r ⊆ U)
    (hξlim : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 0))
    (hH : ∀ n, DifferentiableOn ℂ (H n) U)
    (hlim : TendstoLocallyUniformlyOn H f atTop U)
    (hG : ∀ n, DifferentiableOn ℂ (G n) U)
    (hfactor : ∀ n, ∀ z ∈ U, H n z = (∏ i, (z - ξ n i) ^ k) * G n z) :
    (↑(k * Fintype.card ι) : ℕ∞) ≤ analyticOrderAt f 0 := by
  have hf : DifferentiableOn ℂ f U :=
    hlim.differentiableOn (Filter.Eventually.of_forall hH) hU
  have hsphere : sphere (0 : ℂ) r ⊆ U := sphere_subset_closedBall.trans hsub
  have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim
    (sphere (0 : ℂ) r) hsphere (isCompact_sphere _ _)
  obtain ⟨M, hM⟩ := eventual_uniform_bound_on_compact (sphere (0 : ℂ) r)
    (isCompact_sphere _ _) H f (hf.continuousOn.mono hsphere) hconv
  apply order_collision_of_holomorphic_factorization ξ k H G f hr hξlim
    (centers_eventually_half_disk ξ hξlim hr)
    (hf.mono (ball_subset_closedBall.trans hsub))
  · intro z hz
    exact hlim.tendsto_at (hsub (ball_subset_closedBall hz))
  · intro n
    exact (hG n).diffContOnCl_ball hsub
  · intro n z hz
    exact hfactor n z (hsub hz)
  · exact hM

end Nagata.W20

end

section

/-! The analytic moving-center collision theorem for genuine holomorphic
functions. Its proof constructs the quotients, bounds them by maximum modulus,
and uses removable singularities for the limiting vanishing order. -/

namespace Nagata.W20

open Filter Metric
open scoped Topology BigOperators

/-- Colliding q distinct zeros of order at least k produces a zero of order
at least q*k in the locally uniform holomorphic limit. -/
theorem holomorphic_collision_order {q : ℕ} {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (ξ : ℕ → Fin q → ℂ) (k : ℕ) (H : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (hξlim : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 0))
    (hξinj : ∀ n, Function.Injective (ξ n))
    (hξmem : ∀ n i, ξ n i ∈ U)
    (hH : ∀ n, DifferentiableOn ℂ (H n) U)
    (hlim : TendstoLocallyUniformlyOn H f atTop U)
    (horder : ∀ n i, (k : ℕ∞) ≤ analyticOrderAt (H n) (ξ n i)) :
    (↑(q * k) : ℕ∞) ≤ analyticOrderAt f 0 := by
  classical
  have hex := fun n => Nagata.W19.exists_holomorphic_factorization hU (H n)
    (hH n) (ξ n) (hξinj n) (hξmem n) k (horder n)
  let G : ℕ → ℂ → ℂ := fun n => Classical.choose (hex n)
  have hG : ∀ n, DifferentiableOn ℂ (G n) U :=
    fun n => (Classical.choose_spec (hex n)).1
  have hfactor : ∀ n, ∀ z ∈ U, H n z = (∏ i, (z - ξ n i) ^ k) * G n z :=
    fun n z _ => (Classical.choose_spec (hex n)).2 z
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds h0)
  have hresult := collision_of_locally_uniform_limit_and_factorizations hU ξ k H G f
    hr hsub hξlim hH hlim hG hfactor
  simpa only [Fintype.card_fin, Nat.mul_comm] using hresult

/-- Derivative form of the collision theorem, matching the row conditions
of the manuscript's fixed-surface jet map. -/
theorem holomorphic_collision_jets {q : ℕ} {U : Set ℂ}
    (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (ξ : ℕ → Fin q → ℂ) (k : ℕ) (H : ℕ → ℂ → ℂ) (f : ℂ → ℂ)
    (hξlim : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 0))
    (hξinj : ∀ n, Function.Injective (ξ n))
    (hξmem : ∀ n i, ξ n i ∈ U)
    (hH : ∀ n, DifferentiableOn ℂ (H n) U)
    (hlim : TendstoLocallyUniformlyOn H f atTop U)
    (horder : ∀ n i, (k : ℕ∞) ≤ analyticOrderAt (H n) (ξ n i)) :
    ∀ ℓ < q * k, iteratedDeriv ℓ f 0 = 0 := by
  have hf := hlim.differentiableOn (Filter.Eventually.of_forall hH) hU
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (hf.analyticAt (hU.mem_nhds h0))).mp
  exact holomorphic_collision_order hU h0 ξ k H f hξlim hξinj hξmem hH hlim horder

end Nagata.W20

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SectionKernels
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.Workers.W10.highCoefficientMap_apply _root_.OAI.Nagata.Workers.W10.polynomialSectionCoordinates_apply _root_.OAI.Nagata.Workers.W12.B0_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Necessary sections, actual expressions, jets, and kernels
-/

section

namespace Nagata.W20
open scoped Topology BigOperators
open Nagata.CoefficientSpaces
noncomputable section

/-- A bounded polynomial section has exactly the expected finite sum in the
covering frame, including all zero coefficients and the degree-zero block. -/
theorem scalarExpression_eq_sum_range {τ γL γP : ℂ} {d : ℤ} {m : ℕ}
    {P : ℂ → ℂ} (F : ActualSection τ γL γP d m P) (z v : ℂ) :
    scalarExpression F.val z v =
      ∑ j ∈ Finset.range ((d / 3).toNat + 1), F.val.coeff j z * v ^ j := by
  unfold scalarExpression
  apply Polynomial.sum_eq_of_subset (p := F.val) (fun (j : ℕ) (f : ℂ → ℂ) => f z * v ^ j)
  · intro j
    simp
  · intro j hj
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    by_contra hn
    exact (Polynomial.mem_support_iff.mp hj) (F.property.1 j (Nat.lt_of_not_ge hn))

/-- The logarithmic fiber coordinate yields exponential monomials exactly. -/
theorem localScalar_eq_sum_exp {τ γL γP : ℂ} {d : ℤ} {m : ℕ}
    {P : ℂ → ℂ} (F : ActualSection τ γL γP d m P) (z₀ x y : ℂ) :
    localScalar F z₀ x y =
      ∑ j ∈ Finset.range ((d / 3).toNat + 1),
        F.val.coeff j (z₀ * Complex.exp x) * Complex.exp ((j : ℂ) * y) := by
  rw [localScalar, scalarExpression_eq_sum_range]
  simp only [Complex.exp_nat_mul]

/-- This proves that the finite coefficient formula is the actual repeated
y derivative of the genuine local scalar expression. -/
theorem actualTransverse_eq_derivative {τ γL γP : ℂ} {d : ℤ} {m : ℕ}
    {P : ℂ → ℂ} (F : ActualSection τ γL γP d m P) (z₀ x : ℂ) (b : ℕ) :
    actualTransverse F z₀ b x = iteratedDeriv b (fun y => localScalar F z₀ x y) 0 := by
  have hfun : (fun y => localScalar F z₀ x y) =
      fun y => ∑ j ∈ Finset.range ((d / 3).toNat + 1),
        F.val.coeff j (z₀ * Complex.exp x) * Complex.exp ((j : ℂ) * y) :=
    funext (fun y => localScalar_eq_sum_exp F z₀ x y)
  rw [hfun]
  have hcd : ∀ j ∈ Finset.range ((d / 3).toNat + 1),
      ContDiffAt ℂ b (fun y => F.val.coeff j (z₀ * Complex.exp x) *
        Complex.exp ((j : ℂ) * y)) 0 := by
    intro j _
    fun_prop
  rw [iteratedDeriv_fun_sum hcd]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul,
    mul_zero, Complex.exp_zero, mul_one, actualTransverse]

end
end Nagata.W20

end

section

namespace Nagata.W20
open scoped Topology BigOperators
open Nagata.CoefficientSpaces
noncomputable section

/-- The constructed linear map is exactly the mixed partial derivative
operator in the fixed local frame, not merely a matrix given a matching name. -/
theorem actualJetMap_apply_eq_mixed_derivative {τ γL γP : ℂ} {d : ℤ} {m : ℕ}
    {P : ℂ → ℂ} (hP : ∀ z, z ≠ 0 → DifferentiableAt ℂ P z)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {q : ℕ}
    (F : ActualSection τ γL γP d m P) (row : Nagata.Workers.W30.JetIndex q m) :
    actualJetMap hP hz₀ q F row =
      iteratedDeriv row.2.val (fun x =>
        iteratedDeriv row.1.val (fun y => localScalar F z₀ x y) 0) 0 := by
  change iteratedDeriv row.2.val (actualTransverse F z₀ row.1.val) 0 = _
  apply congrArg (fun f : ℂ → ℂ => iteratedDeriv row.2.val f 0)
  exact funext (fun x => actualTransverse_eq_derivative F z₀ x row.1.val)

end
end Nagata.W20

end

section

/-! The collision jet map on a genuine finite coefficient space. Matrix
entries are actual complex derivatives of fixed local basis expressions.
No injectivity, existence of geometric sections, or collision conclusion is
included in the definitions. Instantiation with the Wτ basis is separate. -/

namespace Nagata.W20

open Filter Metric
open scoped Topology BigOperators

noncomputable section

/-- Finite linear combinations retain holomorphicity of the local basis. -/
theorem transverseExpression_differentiableOn {ι : Type*} [Fintype ι]
    {m : ℕ} {U : Set ℂ} (basis : ι → Fin m → ℂ → ℂ)
    (hbasis : ∀ i b, DifferentiableOn ℂ (basis i b) U)
    (c : ι → ℂ) (b : Fin m) :
    DifferentiableOn ℂ (transverseExpression basis c b) U := by
  apply DifferentiableOn.fun_sum
  intro i _
  exact (hbasis i b).const_mul (c i)

/-- The derivative-entry matrix agrees with differentiating the synthesized
local scalar expression. This is an actual bridge, not the definition of
geometric multiplicity. -/
theorem coefficientJetMap_apply_eq_derivative {ι : Type*} [Fintype ι]
    {q m : ℕ} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (basis : ι → Fin m → ℂ → ℂ)
    (hbasis : ∀ i b, DifferentiableOn ℂ (basis i b) U)
    (c : ι → ℂ) (row : Nagata.Workers.W30.JetIndex q m) :
    coefficientJetMap q m basis c row =
      iteratedDeriv row.2.val (transverseExpression basis c row.1) 0 := by
  classical
  change (∑ i, c i * iteratedDeriv row.2.val (basis i row.1) 0) = _
  symm
  unfold transverseExpression
  have hcd : ∀ i ∈ (Finset.univ : Finset ι),
      ContDiffAt ℂ row.2.val (fun z => c i * basis i row.1 z) 0 := by
    intro i _
    have ha : AnalyticAt ℂ (fun z => c i * basis i row.1 z) 0 :=
      analyticAt_const.mul ((hbasis i row.1).analyticAt (hU.mem_nhds h0))
    exact ha.contDiffAt
  rw [iteratedDeriv_fun_sum hcd]
  simp only [iteratedDeriv_const_mul_field]

/-- One normalized subsequence works for every transverse order b and every
jet row simultaneously. The conclusion is a genuine nonzero vector in the
kernel of the actual derivative matrix, with no factorization assumption. -/
theorem nonzero_collision_jet_kernel {ι : Type*} [Fintype ι]
    {q m : ℕ} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (basis : ι → Fin m → ℂ → ℂ)
    (hbasis : ∀ i b, DifferentiableOn ℂ (basis i b) U)
    (c : ℕ → ι → ℂ) (hcnorm : ∀ n, ‖c n‖ = 1)
    (ξ : ℕ → Fin q → ℂ)
    (hξlim : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 0))
    (hξinj : ∀ n, Function.Injective (ξ n))
    (hξmem : ∀ n i, ξ n i ∈ U)
    (horder : ∀ n (b : Fin m) i, (↑(m - b.val) : ℕ∞) ≤
      analyticOrderAt (transverseExpression basis (c n) b) (ξ n i)) :
    ∃ c₀ : ι → ℂ, ‖c₀‖ = 1 ∧ c₀ ≠ 0 ∧ coefficientJetMap q m basis c₀ = 0 := by
  classical
  obtain ⟨c₀, hc₀norm, hc₀ne, φ, hφ, hcφ⟩ := unit_subsequence c hcnorm
  have hcoord : ∀ i, Tendsto (fun n => c (φ n) i) atTop (𝓝 (c₀ i)) := by
    intro i
    exact ((continuous_apply i).tendsto c₀).comp hcφ
  have hroot : ∀ i, Tendsto (fun n => ξ (φ n) i) atTop (𝓝 0) :=
    fun i => (hξlim i).comp hφ.tendsto_atTop
  refine ⟨c₀, hc₀norm, hc₀ne, ?_⟩
  funext row
  rw [coefficientJetMap_apply_eq_derivative hU h0 basis hbasis]
  have hhol : ∀ n, DifferentiableOn ℂ
      (transverseExpression basis (c (φ n)) row.1) U := by
    intro n
    apply DifferentiableOn.fun_sum
    intro i _
    exact (hbasis i row.1).const_mul (c (φ n) i)
  have hconv := locally_uniform_linear_combination hU (fun i => basis i row.1)
    (fun i => (hbasis i row.1).continuousOn) (fun n => c (φ n)) c₀ hcoord
  exact holomorphic_collision_jets hU h0 (fun n => ξ (φ n)) (m - row.1.val)
    (fun n => transverseExpression basis (c (φ n)) row.1)
    (transverseExpression basis c₀ row.1) hroot (fun n => hξinj (φ n))
    (fun n => hξmem (φ n)) hhol hconv (fun n => horder (φ n) row.1)
    row.2.val row.2.isLt

/-- Nonzero input coefficient vectors can be normalized without weakening
any analytic-order lower bound. Thus the normalization hypothesis in the
compactness lemma is discharged for actual nonzero vectors. -/
theorem nonzero_collision_jet_kernel_of_nonzero {ι : Type*} [Fintype ι]
    {q m : ℕ} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (basis : ι → Fin m → ℂ → ℂ)
    (hbasis : ∀ i b, DifferentiableOn ℂ (basis i b) U)
    (c : ℕ → ι → ℂ) (hc : ∀ n, c n ≠ 0)
    (ξ : ℕ → Fin q → ℂ)
    (hξlim : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 0))
    (hξinj : ∀ n, Function.Injective (ξ n))
    (hξmem : ∀ n i, ξ n i ∈ U)
    (horder : ∀ n (b : Fin m) i, (↑(m - b.val) : ℕ∞) ≤
      analyticOrderAt (transverseExpression basis (c n) b) (ξ n i)) :
    ∃ c₀ : ι → ℂ, ‖c₀‖ = 1 ∧ c₀ ≠ 0 ∧ coefficientJetMap q m basis c₀ = 0 := by
  let normalized : ℕ → ι → ℂ := fun n => (‖c n‖⁻¹ : ℂ) • c n
  have hnorm : ∀ n, ‖normalized n‖ = 1 :=
    fun n => norm_smul_inv_norm (𝕜 := ℂ) (hc n)
  apply nonzero_collision_jet_kernel hU h0 basis hbasis normalized hnorm ξ
    hξlim hξinj hξmem
  intro n b i
  have ha := (transverseExpression_differentiableOn basis hbasis (c n) b).analyticAt
    (hU.mem_nhds (hξmem n i))
  have hfun : transverseExpression basis (normalized n) b =
      (fun _ => (‖c n‖⁻¹ : ℂ)) * transverseExpression basis (c n) b := by
    funext z
    exact transverseExpression_smul basis (c n) (‖c n‖⁻¹ : ℂ) b z
  rw [hfun, analyticOrderAt_mul analyticAt_const ha]
  exact (horder n b i).trans (le_add_of_nonneg_left zero_le)

end
end Nagata.W20

end

section

namespace Nagata.W20

open scoped Topology BigOperators
open Filter Module

noncomputable section

/-- Basis coordinates reconstruct the actual transverse expression. -/
theorem actualTransverse_basis_repr {ι : Type*} [Fintype ι]
    {τ γL γP : ℂ} {d : ℤ} {m : ℕ} {P : ℂ → ℂ}
    (B : Basis ι ℂ (ActualSection τ γL γP d m P))
    (F : ActualSection τ γL γP d m P) (z₀ : ℂ) (b : Fin m) (x : ℂ) :
    transverseExpression (fun i b => actualTransverse (B i) z₀ b.val)
      (fun i => B.repr F i) b x = actualTransverse F z₀ b.val x := by
  have h := congrArg (fun G => actualTransverseLinear z₀ b.val G x) (B.sum_repr F)
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    transverseExpression, actualTransverseLinear, LinearMap.coe_mk, AddHom.coe_mk] using h

theorem actual_nonzero_collision_kernel {ι : Type*} [Fintype ι]
    {τ γL γP : ℂ} {d : ℤ} {m q : ℕ} {P : ℂ → ℂ}
    (hP : ∀ z, z ≠ 0 → DifferentiableAt ℂ P z)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (B : Basis ι ℂ (ActualSection τ γL γP d m P))
    (F : ℕ → ActualSection τ γL γP d m P) (hF : ∀ n, F n ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (ξ : ℕ → Fin q → ℂ)
    (hξlim : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 0))
    (hξinj : ∀ n, Function.Injective (ξ n))
    (hξmem : ∀ n i, ξ n i ∈ U)
    (horder : ∀ n (b : Fin m) i, (↑(m - b.val) : ℕ∞) ≤
      analyticOrderAt (actualTransverse (F n) z₀ b.val) (ξ n i)) :
    ∃ F₀ : ActualSection τ γL γP d m P,
      F₀ ≠ 0 ∧ actualJetMap hP hz₀ q F₀ = 0 := by
  classical
  let c : ℕ → ι → ℂ := fun n i => B.repr (F n) i
  have hc : ∀ n, c n ≠ 0 := by
    intro n hn
    apply hF n
    apply B.repr.injective
    have hz : B.repr (F n) = 0 := Finsupp.ext (fun i => congrFun hn i)
    simpa only [map_zero] using hz
  let basis : ι → Fin m → ℂ → ℂ := fun i b => actualTransverse (B i) z₀ b.val
  have hbasis : ∀ i b, DifferentiableOn ℂ (basis i b) U :=
    fun i b => (actualTransverse_differentiable (B i) hP hz₀ b.val).differentiableOn
  have hord : ∀ n (b : Fin m) i, (↑(m - b.val) : ℕ∞) ≤
      analyticOrderAt (transverseExpression basis (c n) b) (ξ n i) := by
    intro n b i
    have heq : transverseExpression basis (c n) b = actualTransverse (F n) z₀ b.val :=
      funext (fun x => actualTransverse_basis_repr B (F n) z₀ b x)
    rw [heq]
    exact horder n b i
  obtain ⟨c₀, _, hc₀, hker⟩ := nonzero_collision_jet_kernel_of_nonzero hU h0 basis
    hbasis c hc ξ hξlim hξinj hξmem hord
  let F₀ : ActualSection τ γL γP d m P := ∑ i, c₀ i • B i
  have hF₀ : F₀ ≠ 0 := by
    intro hz
    apply hc₀
    funext i
    have hi := congrArg (fun G => B.repr G i) hz
    simpa [F₀, map_sum, map_smul, Finsupp.single_apply] using hi
  refine ⟨F₀, hF₀, ?_⟩
  have hjet : actualJetMap hP hz₀ q F₀ = coefficientJetMap q m basis c₀ := by
    ext row
    change actualJetMap hP hz₀ q (∑ i, c₀ i • B i) row = _
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  exact hjet.trans hker

/-- Concrete local power-series multiplicity implies a nonzero element of the
actual Wτ jet kernel. The input is vanishing of genuine convergent Taylor
coefficients, not vanishing of the desired output jets. -/
theorem actual_kernel_from_local_powerSeries {ι : Type*} [Fintype ι]
    {τ γL γP : ℂ} {d : ℤ} {m q : ℕ} {P : ℂ → ℂ}
    (hP : ∀ z, z ≠ 0 → DifferentiableAt ℂ P z)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (B : Basis ι ℂ (ActualSection τ γL γP d m P))
    (F : ℕ → ActualSection τ γL γP d m P) (hF : ∀ n, F n ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (ξ : ℕ → Fin q → ℂ)
    (hξlim : ∀ i, Tendsto (fun n => ξ n i) atTop (𝓝 0))
    (hξinj : ∀ n, Function.Injective (ξ n))
    (hξmem : ∀ n i, ξ n i ∈ U)
    (S : ℕ → Fin q → FormalMultilinearSeries ℂ (ℂ × ℂ) ℂ)
    (hS : ∀ n i, HasFPowerSeriesAt (fun p : ℂ × ℂ => localScalar (F n) z₀ p.1 p.2)
      (S n i) (ξ n i, 0))
    (hzero : ∀ n i j, j < m → S n i j = 0) :
    ∃ F₀ : ActualSection τ γL γP d m P,
      F₀ ≠ 0 ∧ actualJetMap hP hz₀ q F₀ = 0 := by
  apply actual_nonzero_collision_kernel hP hz₀ B F hF hU h0 ξ hξlim hξinj hξmem
  intro n b i
  have heq : actualTransverse (F n) z₀ b.val =
      fun x => iteratedDeriv b.val (fun y => localScalar (F n) z₀ x y) 0 :=
    funext (fun x => actualTransverse_eq_derivative (F n) z₀ x b.val)
  rw [heq]
  exact Nagata.W19.transverse_iteratedDeriv_order_of_powerSeries
    (ξ n i) (hS n i) m b.val (hzero n i)

end
end Nagata.W20

end

section

/-! Fixed-parameter necessary-section endpoint. Universal existence for distinct
configurations in one actual open neighborhood supplies the moving centers and
nonzero sections internally. No sequence of sections or simultaneous choice over
parameters is assumed. A finite basis is an explicit hypothesis. -/

namespace Nagata.W20
open scoped Topology
open Filter Module

/-- Universal necessary-W existence with genuine local Taylor multiplicity
forces a nonzero vector in the actual section jet kernel, at one fixed τ. -/
theorem actual_kernel_of_every_configuration {ι : Type*} [Fintype ι]
    {τ γL γP : ℂ} {d : ℤ} {m q : ℕ} {P : ℂ → ℂ}
    (hP : ∀ z, z ≠ 0 → DifferentiableAt ℂ P z)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0)
    (B : Basis ι ℂ (ActualSection τ γL γP d m P))
    {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hEvery : ∀ p : Fin q → ℂ, Function.Injective p → (∀ i, p i ∈ U) →
      ∃ F : ActualSection τ γL γP d m P, F ≠ 0 ∧
        ∀ i, Nagata.Workers.W28.HasAnalyticOrderAtLeast (𝕜 := ℂ)
          (fun x : ℂ × ℂ => localScalar F z₀ x.1 x.2) (p i, 0) m) :
    ∃ F₀ : ActualSection τ γL γP d m P,
      F₀ ≠ 0 ∧ actualJetMap hP hz₀ q F₀ = 0 := by
  obtain ⟨ξ, hξinj, hξmem, hξlim⟩ := exists_collision_centers hU h0 q
  have he : ∀ n, ∃ F : ActualSection τ γL γP d m P, F ≠ 0 ∧
      ∀ i, Nagata.Workers.W28.HasAnalyticOrderAtLeast (𝕜 := ℂ)
        (fun x : ℂ × ℂ => localScalar F z₀ x.1 x.2) (ξ n i, 0) m :=
    fun n => hEvery (ξ n) (hξinj n) (hξmem n)
  choose F hF hTaylor using he
  choose S hS hzero using hTaylor
  exact actual_kernel_from_local_powerSeries hP hz₀ B F hF hU h0 ξ
    hξlim hξinj hξmem S hS hzero

end Nagata.W20

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_PolynomialBlocks
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial coefficient blocks with positive and zero degrees
-/

section

/-! Actual polynomials with bounded degree and prescribed coefficient submodules.
The product decomposition and basis assembly are proved from coefficient extensionality. -/
noncomputable section
open scoped BigOperators
open Module
namespace Nagata.Workers.W10
variable {R A : Type*} [Semiring R] [Semiring A] [Module R A]

/-- The assembled basis has precisely one nonzero polynomial coefficient. -/
theorem boundedPolynomialBasis_coeff (u : ℕ) (S : ℕ → Submodule R A)
    (I : Fin (u + 1) → Type*) (b : ∀ j, Basis (I j) R (S j.val))
    (j : Fin (u + 1)) (i : I j) (k : Fin (u + 1)) :
    ((boundedPolynomialBasis u S I b ⟨j, i⟩).val).coeff k.val =
      ((Pi.single (M := fun k : Fin (u + 1) => S k.val) j (b j i)) k).val := by
  classical
  change ((boundedPolynomialEquiv u S)
    ((boundedPolynomialEquiv u S).symm ((Pi.basis b) ⟨j, i⟩)) k).val = _
  rw [LinearEquiv.apply_symm_apply, Pi.basis_apply]

/-- Each actual polynomial basis vector is the indicated coefficient times X^j. -/
theorem boundedPolynomialBasis_as_monomial (u : ℕ) (S : ℕ → Submodule R A)
    (I : Fin (u + 1) → Type*) (b : ∀ j, Basis (I j) R (S j.val))
    (j : Fin (u + 1)) (i : I j) :
    (boundedPolynomialBasis u S I b ⟨j, i⟩).val =
      Polynomial.monomial j.val (b j i).val := by
  classical
  apply Polynomial.ext
  intro k
  by_cases hk : k ≤ u
  · let kk : Fin (u + 1) := ⟨k, by omega⟩
    have h := boundedPolynomialBasis_coeff u S I b j i kk
    rw [h, Polynomial.coeff_monomial]
    by_cases he : j = kk
    · subst j
      simp [kk]
    · have hev : j.val ≠ k := fun h => he (Fin.ext h)
      simp [Pi.single_eq_of_ne (Ne.symm he), hev]
  · rw [(boundedPolynomialBasis u S I b ⟨j, i⟩).property.1 k (by omega)]
    symm
    apply Polynomial.coeff_monomial_of_ne
    omega

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaExponents
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Theta exponents, normalization, and individual terms
-/

section

/-!
# Actual normalized theta summands and their uniform majorant
-/

noncomputable section

namespace Nagata.W07

/-- Uniform majorant for every explicit derivative summand on the disk `‖x‖≤R`.

This statement includes `p=0`; the series tail uses its restriction to nonzero
indices. The hypotheses on `a` are needed to make `thetaMargin` positive when
taking a parameter limit, but are not needed for this norm inequality itself.
-/
theorem norm_normalizedThetaDerivativeTerm_le {n a K τ R : ℝ} {ε x : ℂ}
    (hn : 0 ≤ n) (hτ : 0 < τ) (hτone : τ ≤ 1) (hε : ‖ε‖ = 1)
    (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (c : ℕ) (p : ℤ) :
    ‖normalizedThetaDerivativeTerm n a K ε τ c p x‖ ≤
      Real.exp (|K| * R) * (|K| + n * (p.natAbs : ℝ)) ^ c *
        (Real.exp (n * R) * τ ^ thetaMargin n a) ^ p.natAbs := by
  let A : ℝ := |K| + n * (p.natAbs : ℝ)
  have hA : 0 ≤ A := add_nonneg (abs_nonneg K) (mul_nonneg hn (Nat.cast_nonneg _))
  have hfreq : |K + n * (p : ℝ)| ≤ A := theta_frequency_le hn K p
  have hfreqpow : |K + n * (p : ℝ)| ^ c ≤ A ^ c :=
    pow_le_pow_left₀ (abs_nonneg _) hfreq c
  have hpow := theta_power_le_geometric (a := a) hn hτ hτone p
  have hexp : ‖Complex.exp (((K + n * (p : ℝ) : ℝ) : ℂ) * x)‖ ≤
      Real.exp (A * R) := by
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply Real.exp_le_exp.mpr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hfreq hR)
  have hexp_split : Real.exp (A * R) =
      Real.exp (|K| * R) * Real.exp (n * R) ^ p.natAbs := by
    have he : A * R = |K| * R + (p.natAbs : ℝ) * (n * R) := by
      dsimp [A]
      ring
    rw [he, Real.exp_add, Real.exp_nat_mul]
  have hnorm : ‖normalizedThetaDerivativeTerm n a K ε τ c p x‖ =
      |K + n * (p : ℝ)| ^ c * τ ^ thetaExponent n a (p : ℝ) *
        ‖Complex.exp (((K + n * (p : ℝ) : ℝ) : ℂ) * x)‖ := by
    simp only [normalizedThetaDerivativeTerm, normalizedThetaTerm, norm_mul, norm_pow,
      Complex.norm_zpow, hε, one_zpow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hτ.le _), mul_assoc]
  rw [hnorm]
  calc
    _ ≤ (A ^ c * (τ ^ thetaMargin n a) ^ p.natAbs) * Real.exp (A * R) := by
      apply mul_le_mul
      · exact mul_le_mul hfreqpow hpow (Real.rpow_nonneg hτ.le _) (pow_nonneg hA _)
      · exact hexp
      · exact norm_nonneg _
      · exact mul_nonneg (pow_nonneg hA _) (pow_nonneg (Real.rpow_nonneg hτ.le _) _)
    _ = _ := by
      rw [hexp_split, mul_pow]
      dsimp [A]
      ring

/-- The order-zero bound used to establish convergence of the actual series. -/
theorem norm_normalizedThetaTerm_le {n a K τ R : ℝ} {ε x : ℂ}
    (hn : 0 ≤ n) (hτ : 0 < τ) (hτone : τ ≤ 1) (hε : ‖ε‖ = 1)
    (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (p : ℤ) :
    ‖normalizedThetaTerm n a K ε τ p x‖ ≤ Real.exp (|K| * R) *
      (Real.exp (n * R) * τ ^ thetaMargin n a) ^ p.natAbs := by
  simpa using norm_normalizedThetaDerivativeTerm_le
    (a := a) hn hτ hτone hε hR hx 0 p

end Nagata.W07

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaSeries
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section

namespace Nagata.W22

/-!
# Theta series, normal convergence, and derivatives
-/

section

/-! Analytic bridges used by normalized theta convergence: actual iterated
complex derivatives and their convergence on open sets. -/
open Filter Topology

/-- Iterating holomorphic differentiation stays holomorphic on the open domain. -/
theorem differentiableOn_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (c : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv c f) U := by
  induction c with
  | zero => simpa using hf
  | succ c ih => simpa only [iteratedDeriv_succ] using ih.deriv hU

/-- All fixed derivatives of holomorphic functions converge locally uniformly
whenever the original functions converge locally uniformly. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv
    {α : Type*} {l : Filter α} {F : α → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : TendstoLocallyUniformlyOn F f l U)
    (hF : ∀ᶠ a in l, DifferentiableOn ℂ (F a) U) (hU : IsOpen U) (c : ℕ) :
    TendstoLocallyUniformlyOn (fun a => iteratedDeriv c (F a)) (iteratedDeriv c f) l U := by
  induction c with
  | zero => simpa using h
  | succ c ih =>
    have hiF : ∀ᶠ a in l, DifferentiableOn ℂ (iteratedDeriv c (F a)) U :=
      hF.mono fun a ha => differentiableOn_iteratedDeriv ha hU c
    simpa only [iteratedDeriv_succ, Function.comp_def] using ih.deriv hiF hU

/-- The polynomially weighted geometric majorant in the theta estimate is summable. -/
theorem summable_weighted_half (c : ℕ) :
    Summable (fun t : ℕ => ((t + 1 : ℕ) : ℝ) ^ c * (1 / 2 : ℝ) ^ t) := by
  have hs := (summable_nat_add_iff 1).2
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) c (r := 1 / 2)
      (by norm_num))
  convert hs.mul_left 2 using 1
  all_goals try with_reducible_and_instances rfl
  funext t
  simp only [pow_succ]
  ring

/-- Uniform linear-in-`z` domination, for any nonnegative weight sequence. -/
theorem weighted_term_le {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    {z : ℝ} (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2) (t : ℕ) :
    w t * z ^ (t + 1) ≤ z * (w t * (1 / 2 : ℝ) ^ t) := by
  calc
    w t * z ^ (t + 1) = z * (w t * z ^ t) := by ring
    _ ≤ z * (w t * (1 / 2 : ℝ) ^ t) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzhalf t) (hw t)) hz

/-- A summable geometric majorant proves summability of every dominated tail. -/
theorem summable_weighted_tail {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hs : Summable (fun t => w t * (1 / 2 : ℝ) ^ t))
    {z : ℝ} (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2) :
    Summable (fun t => w t * z ^ (t + 1)) := by
  exact (hs.mul_left z).of_nonneg_of_le
    (fun t => mul_nonneg (hw t) (pow_nonneg hz _))
    (weighted_term_le hw hz hzhalf)

/-- The entire tail is bounded by a fixed finite constant times `z`. -/
theorem weighted_tail_le {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hs : Summable (fun t => w t * (1 / 2 : ℝ) ^ t))
    {z : ℝ} (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2) :
    (∑' t, w t * z ^ (t + 1)) ≤
      z * (∑' t, w t * (1 / 2 : ℝ) ^ t) := by
  calc
    _ ≤ ∑' t, z * (w t * (1 / 2 : ℝ) ^ t) :=
      (summable_weighted_tail hw hs hz hzhalf).tsum_le_tsum
        (weighted_term_le hw hz hzhalf) (hs.mul_left z)
    _ = _ := tsum_mul_left

/-- The theta-tail comparison tends to zero for any parameter approaching zero
within the interval `[0,1/2]`. No interchange of an unbounded series is assumed. -/
theorem tendsto_weighted_tail_zero {α : Type*} {l : Filter α} {z : α → ℝ}
    {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hs : Summable (fun t => w t * (1 / 2 : ℝ) ^ t))
    (hz : Tendsto z l (𝓝 0))
    (hzrange : ∀ᶠ a in l, 0 ≤ z a ∧ z a ≤ 1 / 2) :
    Tendsto (fun a => ∑' t, w t * z a ^ (t + 1)) l (𝓝 0) := by
  apply squeeze_zero'
    (hzrange.mono fun a ha => tsum_nonneg fun t => mul_nonneg (hw t) (pow_nonneg ha.1 _))
    (hzrange.mono fun a ha => weighted_tail_le hw hs ha.1 ha.2)
  simpa using hz.mul_const (∑' t, w t * (1 / 2 : ℝ) ^ t)

/-- The actual affine polynomial weight of the derivative estimate is dominated
by a constant times `(t+1)^c`. -/
theorem affine_weight_le {A n : ℝ} (hA : 0 ≤ A) (hn : 0 ≤ n)
    (c t : ℕ) :
    (A + n * ((t + 1 : ℕ) : ℝ)) ^ c ≤
      (A + n) ^ c * ((t + 1 : ℕ) : ℝ) ^ c := by
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have ht : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le t)
  nlinarith [mul_nonneg hA (sub_nonneg.mpr ht)]

/-- Summability of the exact derivative majorant displayed in the manuscript. -/
theorem summable_affine_weighted_half {A n : ℝ} (hA : 0 ≤ A) (hn : 0 ≤ n)
    (c : ℕ) :
    Summable (fun t : ℕ => (A + n * ((t + 1 : ℕ) : ℝ)) ^ c * (1 / 2 : ℝ) ^ t) := by
  apply ((summable_weighted_half c).mul_left ((A + n) ^ c)).of_nonneg_of_le
  · intro t
    positivity
  · intro t
    calc
      _ ≤ ((A + n) ^ c * ((t + 1 : ℕ) : ℝ) ^ c) * (1 / 2 : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right (affine_weight_le hA hn c t) (by positivity)
      _ = _ := by ring

/-- A norm bound by a summable weighted geometric sequence gives summability. -/
theorem summable_of_weighted_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hs : Summable (fun t => w t * (1 / 2 : ℝ) ^ t))
    {C z : ℝ} (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2)
    (hf : ∀ t, ‖f t‖ ≤ C * (w t * z ^ (t + 1))) : Summable f := by
  exact ((summable_weighted_tail hw hs hz hzhalf).mul_left C).of_norm_bounded hf

/-- Uniform scalar majorants also bound the norm of the whole series. -/
theorem norm_tsum_le_weighted_bound {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hs : Summable (fun t => w t * (1 / 2 : ℝ) ^ t))
    {C z : ℝ} (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2)
    (hf : ∀ t, ‖f t‖ ≤ C * (w t * z ^ (t + 1))) :
    ‖∑' t, f t‖ ≤ C * (∑' t, w t * z ^ (t + 1)) := by
  have hmajor := (summable_weighted_tail hw hs hz hzhalf).mul_left C
  have hnorm : Summable (fun t => ‖f t‖) :=
    hmajor.of_nonneg_of_le (fun t => norm_nonneg _) hf
  calc
    _ ≤ ∑' t, ‖f t‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' t, C * (w t * z ^ (t + 1)) := hnorm.tsum_le_tsum hf hmajor
    _ = _ := tsum_mul_left

/-- A bilateral summable sequence is its central term plus its two positive tails. -/
theorem tsum_int_eq_center_add_tails {E : Type*} [NormedAddCommGroup E]
    {f : ℤ → E}
    (hp : Summable (fun t : ℕ => f (t + 1)))
    (hm : Summable (fun t : ℕ => f (-(t + 1)))) :
    (∑' p : ℤ, f p) = f 0 +
      (∑' t : ℕ, f (t + 1)) + (∑' t : ℕ, f (-(t + 1))) := by
  have hp0 : Summable (fun t : ℕ => f t) := (summable_nat_add_iff 1).1 hp
  rw [tsum_of_nat_of_neg_add_one hp0 hm, ← hp0.sum_add_tsum_nat_add 1]
  simp

private theorem norm_tsum_int_sub_center_le_weighted_bound
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℤ → E} {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hs : Summable (fun t => w t * (1 / 2 : ℝ) ^ t))
    {C z : ℝ} (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2)
    (hp : ∀ t : ℕ, ‖f (t + 1)‖ ≤ C * (w t * z ^ (t + 1)))
    (hm : ∀ t : ℕ, ‖f (-(t + 1))‖ ≤ C * (w t * z ^ (t + 1))) :
    ‖(∑' p, f p) - f 0‖ ≤ 2 * C * (∑' t, w t * z ^ (t + 1)) := by
  have hps := summable_of_weighted_bound hw hs hz hzhalf hp
  have hms := summable_of_weighted_bound hw hs hz hzhalf hm
  rw [tsum_int_eq_center_add_tails hps hms]
  have hid : (f 0 + (∑' t : ℕ, f (t + 1)) + (∑' t : ℕ, f (-(t + 1)))) - f 0 =
      (∑' t : ℕ, f (t + 1)) + (∑' t : ℕ, f (-(t + 1))) := by abel
  rw [hid]
  calc
    _ ≤ ‖∑' t : ℕ, f (t + 1)‖ + ‖∑' t : ℕ, f (-(t + 1))‖ := norm_add_le _ _
    _ ≤ C * (∑' t, w t * z ^ (t + 1)) + C * (∑' t, w t * z ^ (t + 1)) :=
      add_le_add (norm_tsum_le_weighted_bound hw hs hz hzhalf hp)
        (norm_tsum_le_weighted_bound hw hs hz hzhalf hm)
    _ = _ := by ring

/-- A bilateral series with a fixed central term and uniformly vanishing positive
and negative tails converges uniformly to that central term. -/
theorem tendstoUniformlyOn_tsum_int_center_of_weighted_bound
    {α β E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {l : Filter α} {s : Set β} {f : α → ℤ → β → E} {g : β → E} {z : α → ℝ}
    {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hs : Summable (fun t => w t * (1 / 2 : ℝ) ^ t))
    (C : ℝ) (hz : Tendsto z l (𝓝 0))
    (hrange : ∀ᶠ a in l, 0 ≤ z a ∧ z a ≤ 1 / 2)
    (hcenter : ∀ a x, f a 0 x = g x)
    (hpos : ∀ᶠ a in l, ∀ t : ℕ, ∀ x ∈ s,
      ‖f a (t + 1) x‖ ≤ C * (w t * z a ^ (t + 1)))
    (hneg : ∀ᶠ a in l, ∀ t : ℕ, ∀ x ∈ s,
      ‖f a (-(t + 1)) x‖ ≤ C * (w t * z a ^ (t + 1))) :
    TendstoUniformlyOn (fun a x => ∑' p : ℤ, f a p x) g l s := by
  have hlim : Tendsto (fun a => 2 * C * (∑' t, w t * z a ^ (t + 1))) l (𝓝 0) := by
    simpa using (tendsto_weighted_tail_zero hw hs hz hrange).const_mul (2 * C)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hsmall : ∀ᶠ a in l, 2 * C * (∑' t, w t * z a ^ (t + 1)) < ε :=
    hlim.eventually (gt_mem_nhds hε)
  filter_upwards [hrange, hpos, hneg, hsmall] with a ha hp hm he x hx
  have hnorm := norm_tsum_int_sub_center_le_weighted_bound
    (f := fun p => f a p x) (C := C) hw hs ha.1 ha.2
    (fun t => hp t x hx) (fun t => hm t x hx)
  simpa only [dist_eq_norm, norm_sub_rev, hcenter] using hnorm.trans_lt he

end

section
open Nagata.W07

theorem summable_thetaDiskMajorant {n z : ℝ} (hn : 0 ≤ n)
    (hz : 0 ≤ z) (hzhalf : z ≤ 1 / 2) (K R : ℝ) (c : ℕ) :
    Summable (thetaDiskMajorant n K R z c) := by
  have hw : ∀ t : ℕ, 0 ≤ (|K| + n * ((t + 1 : ℕ) : ℝ)) ^ c := fun t => by positivity
  have hs := (summable_weighted_tail hw
    (summable_affine_weighted_half (abs_nonneg K) hn c) hz hzhalf).mul_left
      (Real.exp (|K| * R))
  have hnat (t : ℕ) : ((t : ℤ) + 1).natAbs = t + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using Int.natAbs_natCast (t + 1)
  have hp : Summable (fun t : ℕ => thetaDiskMajorant n K R z c (t + 1)) := by
    simpa only [thetaDiskMajorant, hnat, mul_assoc] using hs
  have hm : Summable (fun t : ℕ => thetaDiskMajorant n K R z c (-(t + 1))) := by
    simpa only [thetaDiskMajorant, Int.natAbs_neg, hnat, mul_assoc] using hs
  exact ((summable_nat_add_iff (f := fun t : ℕ => thetaDiskMajorant n K R z c t) 1).1 hp).of_nat_of_neg_add_one hm

end

section

open Filter Topology

open Nagata.W07

/-- The concrete geometric parameter used in the compact-disk estimate vanishes. -/
theorem theta_geometric_parameter_tendsto_zero
    {α : Type*} {l : Filter α} {τ : α → ℝ} {n a R : ℝ}
    (ha : 0 < a) (han : a < n) (hτ : Tendsto τ l (𝓝 0)) :
    Tendsto (fun j => Real.exp (n * R) * τ j ^ thetaMargin n a) l (𝓝 0) := by
  have hδ := thetaMargin_pos ha han
  have hc := (Real.continuousAt_rpow_const 0 (thetaMargin n a) (Or.inr hδ.le)).tendsto.comp hτ
  simpa only [Real.zero_rpow hδ.ne', mul_zero, Function.comp_def] using
    hc.const_mul (Real.exp (n * R))

/-- Every fixed formal derivative series converges uniformly on every disk to the
corresponding exponential derivative. Bounds and summability are discharged. -/
theorem tendstoUniformlyOn_normalizedThetaDerivativeSeries
    {α : Type*} {l : Filter α} {τ : α → ℝ} {n a K R : ℝ} {ε : ℂ}
    (ha : 0 < a) (han : a < n) (hε : ‖ε‖ = 1) (hR : 0 ≤ R)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) (c : ℕ) :
    TendstoUniformlyOn (fun j => normalizedThetaDerivativeSeries n a K ε (τ j) c)
      (fun x => (K : ℂ) ^ c * Complex.exp ((K : ℂ) * x)) l
      {x : ℂ | ‖x‖ ≤ R} := by
  have hn : 0 ≤ n := le_of_lt (lt_trans ha han)
  let z : α → ℝ := fun j => Real.exp (n * R) * τ j ^ thetaMargin n a
  have hz : Tendsto z l (𝓝 0) := theta_geometric_parameter_tendsto_zero ha han hτ
  have hzhalf : ∀ᶠ j in l, z j < 1 / 2 := hz.eventually (gt_mem_nhds (by norm_num))
  have hτone : ∀ᶠ j in l, τ j < 1 := hτ.eventually (gt_mem_nhds zero_lt_one)
  have hrange : ∀ᶠ j in l, 0 ≤ z j ∧ z j ≤ 1 / 2 := by
    filter_upwards [hτpos, hzhalf] with j hj hzj
    exact ⟨mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hj.le _), hzj.le⟩
  apply tendstoUniformlyOn_tsum_int_center_of_weighted_bound
    (w := fun t : ℕ => (|K| + n * ((t + 1 : ℕ) : ℝ)) ^ c)
    (fun t => by positivity) (summable_affine_weighted_half (abs_nonneg K) hn c)
    (Real.exp (|K| * R)) hz hrange
  · intro j x
    exact normalizedThetaDerivativeTerm_zero_index n a K ε (τ j) c x
  · filter_upwards [hτpos, hτone] with j ht ht1 t x hx
    have hb := norm_normalizedThetaDerivativeTerm_le (a := a) (K := K)
      hn ht ht1.le hε hR hx c (((t + 1 : ℕ) : ℤ))
    simp only [Int.natAbs_natCast] at hb
    simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, z] using hb
  · filter_upwards [hτpos, hτone] with j ht ht1 t x hx
    have hb := norm_normalizedThetaDerivativeTerm_le (a := a) (K := K)
      hn ht ht1.le hε hR hx c (-((t + 1 : ℕ) : ℤ))
    simp only [Int.natAbs_neg, Int.natAbs_natCast] at hb
    simpa only [Nat.cast_add, Nat.cast_one, mul_assoc, z] using hb

/-- The normalized theta series itself degenerates uniformly on compact disks. -/
theorem tendstoUniformlyOn_normalizedThetaSeries
    {α : Type*} {l : Filter α} {τ : α → ℝ} {n a K R : ℝ} {ε : ℂ}
    (ha : 0 < a) (han : a < n) (hε : ‖ε‖ = 1) (hR : 0 ≤ R)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) :
    TendstoUniformlyOn (fun j => normalizedThetaSeries n a K ε (τ j))
      (fun x => Complex.exp ((K : ℂ) * x)) l {x : ℂ | ‖x‖ ≤ R} := by
  have h := tendstoUniformlyOn_normalizedThetaDerivativeSeries (K := K) ha han hε hR hτ hτpos 0
  change TendstoUniformlyOn (fun j x => normalizedThetaDerivativeSeries n a K ε (τ j) 0 x)
    (fun x => (K : ℂ) ^ 0 * Complex.exp ((K : ℂ) * x)) l {x : ℂ | ‖x‖ ≤ R} at h
  simpa only [normalizedThetaDerivativeSeries_zero, pow_zero, one_mul] using h

/-- Compact-uniform degeneration on the entire complex logarithmic coordinate plane. -/
theorem tendstoLocallyUniformlyOn_normalizedThetaSeries
    {α : Type*} {l : Filter α} {τ : α → ℝ} {n a K : ℝ} {ε : ℂ}
    (ha : 0 < a) (han : a < n) (hε : ‖ε‖ = 1)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) :
    TendstoLocallyUniformlyOn (fun j => normalizedThetaSeries n a K ε (τ j))
      (fun x => Complex.exp ((K : ℂ) * x)) l Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro S hS hSc
  obtain ⟨R, hR⟩ := hSc.exists_bound_of_continuousOn (f := fun x : ℂ => x) continuous_id.continuousOn
  apply (tendstoUniformlyOn_normalizedThetaSeries ha han hε
    (le_max_right R 0) hτ hτpos).mono
  intro x hx
  exact (hR x hx).trans (le_max_left R 0)

end

section
open Nagata.W07

/-- The candidate frequency factor is exactly the actual complex derivative. -/
theorem hasDerivAt_normalizedThetaDerivativeTerm
    (n a K : ℝ) (ε : ℂ) (τ : ℝ) (c : ℕ) (p : ℤ) (x : ℂ) :
    HasDerivAt (normalizedThetaDerivativeTerm n a K ε τ c p)
      (normalizedThetaDerivativeTerm n a K ε τ (c + 1) p x) x := by
  let B : ℂ := ((K + n * (p : ℝ) : ℝ) : ℂ)
  let A : ℂ := ε ^ (-p) * ((τ ^ thetaExponent n a (p : ℝ) : ℝ) : ℂ)
  have h := ((((hasDerivAt_id x).const_mul B).cexp).const_mul A).const_mul (B ^ c)
  refine h.congr_deriv (Eq.symm ?_)
  · dsimp [normalizedThetaDerivativeTerm, normalizedThetaTerm, A, B]
    ring

end

section

/-! Termwise complex differentiation of the actual theta series on a fixed disk.
The geometric disk condition is eventually true in the degeneration, and is
discharged in the final convergence theorem. -/
open Filter Topology

open Nagata.W07

/-- Termwise differentiation is legitimate on a disk where the geometric bound
is at most one half. No differentiation rule is assumed for the series. -/
theorem deriv_normalizedThetaDerivativeSeries
    {n a K τ R : ℝ} {ε x : ℂ}
    (hn : 0 ≤ n) (hτ : 0 < τ) (hτone : τ ≤ 1) (hε : ‖ε‖ = 1)
    (hR : 0 ≤ R) (hzhalf : Real.exp (n * R) * τ ^ thetaMargin n a ≤ 1 / 2)
    (hx : ‖x‖ < R) (c : ℕ) :
    deriv (normalizedThetaDerivativeSeries n a K ε τ c) x =
      normalizedThetaDerivativeSeries n a K ε τ (c + 1) x := by
  let z := Real.exp (n * R) * τ ^ thetaMargin n a
  have hz : 0 ≤ z := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ.le _)
  have hs := summable_thetaDiskMajorant hn hz hzhalf K R c
  have hsum := Complex.hasSum_deriv_of_summable_norm hs
    (F := fun p => normalizedThetaDerivativeTerm n a K ε τ c p)
    (U := {y : ℂ | ‖y‖ < R})
    (fun p y hy => (hasDerivAt_normalizedThetaDerivativeTerm n a K ε τ c p y).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_norm continuous_const)
    (fun p y hy => norm_normalizedThetaDerivativeTerm_le hn hτ hτone hε hR hy.le c p) hx
  have heq : (fun p : ℤ => deriv (normalizedThetaDerivativeTerm n a K ε τ c p) x) =
      (fun p : ℤ => normalizedThetaDerivativeTerm n a K ε τ (c + 1) p x) := by
    funext p
    exact (hasDerivAt_normalizedThetaDerivativeTerm n a K ε τ c p x).deriv
  rw [heq] at hsum
  exact hsum.tsum_eq.symm

/-- The entire derivative series is the iterated derivative of the genuine theta
series throughout the interior of the same disk. -/
theorem iteratedDeriv_normalizedThetaSeries
    {n a K τ R : ℝ} {ε x : ℂ}
    (hn : 0 ≤ n) (hτ : 0 < τ) (hτone : τ ≤ 1) (hε : ‖ε‖ = 1)
    (hR : 0 ≤ R) (hzhalf : Real.exp (n * R) * τ ^ thetaMargin n a ≤ 1 / 2)
    (hx : ‖x‖ < R) (c : ℕ) :
    iteratedDeriv c (normalizedThetaSeries n a K ε τ) x =
      normalizedThetaDerivativeSeries n a K ε τ c x := by
  induction c generalizing x with
  | zero => simp
  | succ c ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv c (normalizedThetaSeries n a K ε τ) =ᶠ[𝓝 x]
        normalizedThetaDerivativeSeries n a K ε τ c := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
      exact ih hy
    rw [heq.deriv_eq]
    exact deriv_normalizedThetaDerivativeSeries hn hτ hτone hε hR hzhalf hx c

/-- All actual complex derivatives of the normalized theta series converge
uniformly on every fixed compact disk. The auxiliary disk bound is discharged
by choosing the larger radius `R+1` and taking `τ` sufficiently small. -/
theorem tendstoUniformlyOn_iteratedDeriv_normalizedThetaSeries
    {α : Type*} {l : Filter α} {τ : α → ℝ} {n a K R : ℝ} {ε : ℂ}
    (ha : 0 < a) (han : a < n) (hε : ‖ε‖ = 1) (hR : 0 ≤ R)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) (c : ℕ) :
    TendstoUniformlyOn (fun j => iteratedDeriv c (normalizedThetaSeries n a K ε (τ j)))
      (fun x => (K : ℂ) ^ c * Complex.exp ((K : ℂ) * x)) l
      {x : ℂ | ‖x‖ ≤ R} := by
  have hbase := tendstoUniformlyOn_normalizedThetaDerivativeSeries (K := K) ha han hε hR hτ hτpos c
  apply hbase.congr
  have hparam := theta_geometric_parameter_tendsto_zero (R := R + 1) ha han hτ
  have hhalf : ∀ᶠ j in l, Real.exp (n * (R + 1)) * τ j ^ thetaMargin n a < 1 / 2 :=
    hparam.eventually (gt_mem_nhds (by norm_num))
  have hone : ∀ᶠ j in l, τ j < 1 := hτ.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hτpos, hhalf, hone] with j hj hh ho x hx
  exact (iteratedDeriv_normalizedThetaSeries (le_of_lt (lt_trans ha han)) hj ho.le hε
    (by linarith) hh.le (by dsimp at hx <;> linarith) c).symm

/-- The precise limiting x-jet entry needed in the finite matrix. -/
theorem tendsto_iteratedDeriv_normalizedThetaSeries_zero
    {α : Type*} {l : Filter α} {τ : α → ℝ} {n a K : ℝ} {ε : ℂ}
    (ha : 0 < a) (han : a < n) (hε : ‖ε‖ = 1)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) (c : ℕ) :
    Tendsto (fun j => iteratedDeriv c (normalizedThetaSeries n a K ε (τ j)) 0)
      l (𝓝 ((K : ℂ) ^ c)) := by
  have h := (tendstoUniformlyOn_iteratedDeriv_normalizedThetaSeries
    (R := 0) (K := K) ha han hε le_rfl hτ hτpos c).tendsto_at (x := (0 : ℂ)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  simpa using h

end

/-! Actual normal convergence on a fixed disk, for the parameter range eventually
used in the theta degeneration. This supports integration on a compact contour. -/
open Filter Topology

section
open Nagata.W07

/-- Uniform finite-sum convergence of the literal two-sided series on a disk. -/
theorem tendstoUniformlyOn_normalizedThetaSeries_partialSums
    {n a K τ R : ℝ} {ε : ℂ}
    (hn : 0 ≤ n) (hτ : 0 < τ) (hτone : τ ≤ 1) (hε : ‖ε‖ = 1)
    (hR : 0 ≤ R) (hzhalf : Real.exp (n * R) * τ ^ thetaMargin n a ≤ 1 / 2) :
    TendstoUniformlyOn
      (fun S : Finset ℤ => fun x => ∑ p ∈ S, normalizedThetaTerm n a K ε τ p x)
      (normalizedThetaSeries n a K ε τ) atTop {x : ℂ | ‖x‖ ≤ R} := by
  have hz : 0 ≤ Real.exp (n * R) * τ ^ thetaMargin n a :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hτ.le _)
  apply tendstoUniformlyOn_tsum (summable_thetaDiskMajorant hn hz hzhalf K R 0)
  intro p x hx
  simpa [thetaDiskMajorant] using norm_normalizedThetaTerm_le hn hτ hτone hε hR hx p

/-- On any fixed disk the literal finite-sum convergence applies for all
sufficiently small positive values of the degeneration parameter. -/
theorem eventually_normalizedThetaSeries_partialSums
    {α : Type*} {l : Filter α} {τ : α → ℝ} {n a K R : ℝ} {ε : ℂ}
    (ha : 0 < a) (han : a < n) (hε : ‖ε‖ = 1) (hR : 0 ≤ R)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) :
    ∀ᶠ j in l, TendstoUniformlyOn
      (fun S : Finset ℤ => fun x => ∑ p ∈ S, normalizedThetaTerm n a K ε (τ j) p x)
      (normalizedThetaSeries n a K ε (τ j)) atTop {x : ℂ | ‖x‖ ≤ R} := by
  have hp := theta_geometric_parameter_tendsto_zero (R := R) ha han hτ
  have hhalf := hp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hone := hτ.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [hτpos, hhalf, hone] with j hj hh ho
  exact tendstoUniformlyOn_normalizedThetaSeries_partialSums
    (le_of_lt (lt_trans ha han)) hj ho.le hε hR hh.le

end

end Nagata.W22

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineObstructions
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.Workers.W24.planeNormalOnLine_coeff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Restriction and obstruction along projective lines
-/

section

/-!
An alternative square-case obstruction on three components of a reduced line
arrangement. This is an exact polynomial gluing obstruction; it does not assume
or prove a deformation-to-normal-cone specialization theorem.
Coordinates on each line use U=-x, so the nodes of components 0,1,2 are U=1,2,3.
-/
namespace Nagata.W04.ReducibleSquare
open Polynomial

/-- The two positive integral cycle products have different positive powers. -/
theorem cycle_products_ne {K : Type*} [Field K] [CharZero K]
    (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    (((k : K) + 2) * 3) ^ t ≠ (((k : K) + 3) * 2) ^ t := by
  have hlt : (2 * (k + 3)) ^ t < (3 * (k + 2)) ^ t :=
    Nat.pow_lt_pow_left (by omega) (Nat.ne_of_gt ht)
  intro heq
  have heq' : (3 * (k + 2)) ^ t = (2 * (k + 3)) ^ t := by
    exact_mod_cast (show ((3 : K) * ((k : K) + 2)) ^ t =
      ((2 : K) * ((k : K) + 3)) ^ t by simpa [mul_comm] using heq)
  omega

/-- Three node equations force every scalar on the triangle to vanish. -/
theorem cycle_coefficients_zero {K : Type*} [Field K] [CharZero K]
    (k t : ℕ) (hk : 0 < k) (ht : 0 < t) (c₀ c₁ c₂ : K)
    (h₀₁ : c₀ * ((k : K) + 2) ^ t = c₁ * 2 ^ t)
    (h₁₂ : c₁ = c₂)
    (h₂₀ : c₂ * 3 ^ t = c₀ * ((k : K) + 3) ^ t) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have hcycle : c₀ * (((k : K) + 2) * 3) ^ t =
      c₀ * (((k : K) + 3) * 2) ^ t := by
    calc
      _ = (c₀ * ((k : K) + 2) ^ t) * 3 ^ t := by rw [mul_pow]; ring
      _ = (c₁ * 2 ^ t) * 3 ^ t := by rw [h₀₁]
      _ = (c₂ * 3 ^ t) * 2 ^ t := by rw [h₁₂]; ring
      _ = (c₀ * ((k : K) + 3) ^ t) * 2 ^ t := by rw [h₂₀]
      _ = _ := by rw [mul_pow]; ring
  have hc₀ : c₀ = 0 := by
    by_contra hn
    exact cycle_products_ne k t hk ht (mul_left_cancel₀ hn hcycle)
  have hc₁ : c₁ = 0 := by
    have hn : (2 : K) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hc₀, zero_mul] at h₀₁
    exact (mul_eq_zero.mp h₀₁.symm).resolve_right hn
  exact ⟨hc₀, hc₁, h₁₂ ▸ hc₁⟩

/-- Node gluing for the explicit common-tail polynomials forces the triangle to vanish. -/
theorem polynomial_triangle_zero {K : Type*} [Field K] [CharZero K]
    (k t : ℕ) (hk : 0 < k) (ht : 0 < t) (T : K[X])
    (hT₁ : T.eval 1 ≠ 0) (hT₂ : T.eval 2 ≠ 0) (hT₃ : T.eval 3 ≠ 0)
    (c₀ c₁ c₂ : K)
    (h₀₁ : (C c₀ * ((X + C ((k : K) + 1)) * T) ^ t).eval 1 =
      (C c₁ * ((X + C 1) * T) ^ t).eval 1)
    (h₁₂ : (C c₁ * ((X + C 1) * T) ^ t).eval 3 =
      (C c₂ * ((X + C 1) * T) ^ t).eval 3)
    (h₂₀ : (C c₂ * ((X + C 1) * T) ^ t).eval 2 =
      (C c₀ * ((X + C ((k : K) + 1)) * T) ^ t).eval 2) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X] at h₀₁ h₁₂ h₂₀
  have h₀₁' : c₀ * ((k : K) + 2) ^ t = c₁ * 2 ^ t := by
    apply mul_right_cancel₀ (pow_ne_zero t hT₁)
    simpa only [show (1 : K) + ((k : K) + 1) = (k : K) + 2 by ring,
      show (1 : K) + 1 = 2 by norm_num, mul_pow, mul_assoc] using h₀₁
  have h₁₂' : c₁ = c₂ := by
    apply mul_right_cancel₀ (pow_ne_zero t (mul_ne_zero (by norm_num : (3 : K) + 1 ≠ 0) hT₃))
    exact h₁₂
  have h₂₀' : c₂ * 3 ^ t = c₀ * ((k : K) + 3) ^ t := by
    apply mul_right_cancel₀ (pow_ne_zero t hT₂)
    simpa only [show (2 : K) + ((k : K) + 1) = (k : K) + 3 by ring,
      show (2 : K) + 1 = 3 by norm_num, mul_pow, mul_assoc] using h₂₀
  exact cycle_coefficients_zero k t hk ht c₀ c₁ c₂ h₀₁' h₁₂' h₂₀'

/-- Equality in the degree bound gives scalar-times-full-mark-product. -/
theorem polynomial_shape_of_mark_divisibility {K : Type*} [Field K]
    (f P : K[X]) (k t : ℕ) (hP : P.Monic) (hdegree : P.natDegree = k)
    (hfdegree : f.natDegree ≤ k * t) (hdiv : P ^ t ∣ f) :
    f = C f.leadingCoeff * P ^ t := by
  apply eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (hP.pow t) hdiv
  simpa [hP.natDegree_pow, hdegree, mul_comm] using hfdegree

end Nagata.W04.ReducibleSquare

end

section

/-! Actual restrictions of plane forms to the tangent-parabola line arrangement. -/
noncomputable section
namespace Nagata.W04.ReducibleSquare

variable {K : Type*} [Field K]

/-- Actual ambient forms automatically glue at each pairwise node. -/
theorem lineRestriction_node_gluing (F : MvPolynomial (Fin 3) K) (i j : K) :
    (lineRestriction i F).eval (i + j) = (lineRestriction j F).eval (i + j) := by
  change Polynomial.evalRingHom (i + j) (MvPolynomial.eval₂Hom _ _ F) =
    Polynomial.evalRingHom (i + j) (MvPolynomial.eval₂Hom _ _ F)
  rw [MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom]
  have hcoords : (fun v => Polynomial.evalRingHom (i + j) (lineSubstitution i v)) =
      (fun v => Polynomial.evalRingHom (i + j) (lineSubstitution j v)) := by
    funext v
    fin_cases v <;> simp [lineSubstitution]
    ring
  rw [hcoords]

end Nagata.W04.ReducibleSquare

end
end

section

/-! Explicit rational marks for the reducible square-case construction. -/
noncomputable section
namespace Nagata.W04.ReducibleSquare
open Polynomial

variable {K : Type*} [Field K]

 theorem markTail_monic (k : ℕ) : (markTail k : K[X]).Monic := by
  exact monic_prod_of_monic _ _ (fun j _ => monic_X_add_C _)

 theorem markTail_natDegree (k : ℕ) : (markTail k : K[X]).natDegree = k - 1 := by
  unfold markTail
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_add_C _)]
  simp_rw [natDegree_X_add_C]
  simp

 theorem markPolynomial_monic (k i : ℕ) : (markPolynomial k i : K[X]).Monic :=
  (monic_X_add_C _).mul (markTail_monic k)

 theorem markPolynomial_natDegree (k i : ℕ) (hk : 0 < k) :
    (markPolynomial k i : K[X]).natDegree = k := by
  unfold markPolynomial
  rw [(monic_X_add_C _).natDegree_mul (markTail_monic k), natDegree_X_add_C,
    markTail_natDegree]
  omega

variable [CharZero K]

 theorem markTail_eval_nat_ne_zero (k n : ℕ) : (markTail k : K[X]).eval (n : K) ≠ 0 := by
  unfold markTail
  rw [eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  simp only [eval_add, eval_X, eval_C]
  exact_mod_cast (show n + (j + 2) ≠ 0 by omega)

 theorem firstMark_pos (k i : ℕ) : 0 < firstMark k i := by
  unfold firstMark
  split <;> omega

 theorem markPolynomial_eval_nat_ne_zero (k i n : ℕ) :
    (markPolynomial k i : K[X]).eval (n : K) ≠ 0 := by
  unfold markPolynomial
  rw [eval_mul, eval_add, eval_X, eval_C]
  apply mul_ne_zero _ (markTail_eval_nat_ne_zero k n)
  exact_mod_cast (show n + firstMark k i ≠ 0 by have := firstMark_pos k i; omega)

 theorem marked_linear_factors_coprime (u v : ℕ) (huv : u ≠ v) :
    IsCoprime (X + C (u : K)) (X + C (v : K)) := by
  have huv' : -(u : K) ≠ -(v : K) := by
    intro h
    have h' : (u : K) = (v : K) := neg_injective h
    exact huv (Nat.cast_injective h')
  simpa only [C_neg, sub_neg_eq_add] using
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr huv').isUnit)

 theorem firstMark_ne_tail (k i j : ℕ) (hj : j < k - 1) : firstMark k i ≠ j + 2 := by
  unfold firstMark
  split <;> omega

/-- Ordinary marked-point factor divisibility gives the full k-mark product power. -/
theorem markPolynomial_pow_dvd (k i t : ℕ) (f : K[X])
    (hfirst : (X + C ((firstMark k i : ℕ) : K)) ^ t ∣ f)
    (htail : ∀ j < k - 1, (X + C ((j + 2 : ℕ) : K)) ^ t ∣ f) :
    (markPolynomial k i : K[X]) ^ t ∣ f := by
  have htaildiv : (markTail k : K[X]) ^ t ∣ f := by
    unfold markTail
    rw [← Finset.prod_pow]
    apply Finset.prod_dvd_of_coprime
    · intro u hu v hv huv
      exact (marked_linear_factors_coprime (u + 2) (v + 2) (by omega)).pow
    · intro j hj
      exact htail j (Finset.mem_range.mp hj)
  have hcop : IsCoprime (X + C ((firstMark k i : ℕ) : K)) (markTail k : K[X]) := by
    apply IsCoprime.prod_right
    intro j hj
    exact marked_linear_factors_coprime _ _ (firstMark_ne_tail k i j (Finset.mem_range.mp hj))
  unfold markPolynomial
  rw [mul_pow]
  exact hcop.pow.mul_dvd hfirst htaildiv

end Nagata.W04.ReducibleSquare

end
end

section

/-! The complete polynomial restriction obstruction for the squarefree k-line arrangement. -/
namespace Nagata.W04.ReducibleSquare
open Polynomial

/-- No nonzero family of equality-degree marked restrictions can glue at all nodes. -/
theorem line_family_zero {K : Type*} [Field K] [CharZero K]
    (k t : ℕ) (hk : 3 ≤ k) (ht : 0 < t) (f : ℕ → K[X])
    (hdeg : ∀ i < k, (f i).natDegree ≤ k * t)
    (hdiv : ∀ i < k, (markPolynomial k i : K[X]) ^ t ∣ f i)
    (hglue : ∀ i < k, ∀ j < k, (f i).eval ((i + j : ℕ) : K) =
      (f j).eval ((i + j : ℕ) : K)) :
    ∀ i < k, f i = 0 := by
  have hk₀ : 0 < k := by omega
  have hk₁ : 1 < k := by omega
  have hk₂ : 2 < k := by omega
  have hshape (i : ℕ) (hi : i < k) :
      f i = C (f i).leadingCoeff * (markPolynomial k i : K[X]) ^ t :=
    polynomial_shape_of_mark_divisibility (f i) (markPolynomial k i) k t
      (markPolynomial_monic k i) (markPolynomial_natDegree k i hk₀) (hdeg i hi) (hdiv i hi)
  have h₀₁ := hglue 0 hk₀ 1 hk₁
  have h₁₂ := hglue 1 hk₁ 2 hk₂
  have h₂₀ := hglue 2 hk₂ 0 hk₀
  rw [hshape 0 hk₀, hshape 1 hk₁] at h₀₁
  rw [hshape 1 hk₁, hshape 2 hk₂] at h₁₂
  rw [hshape 2 hk₂, hshape 0 hk₀] at h₂₀
  have hz := polynomial_triangle_zero k t hk₀ ht (markTail k : K[X])
    (by simpa using markTail_eval_nat_ne_zero (K := K) k 1)
    (by simpa using markTail_eval_nat_ne_zero (K := K) k 2)
    (by simpa using markTail_eval_nat_ne_zero (K := K) k 3)
    (f 0).leadingCoeff (f 1).leadingCoeff (f 2).leadingCoeff
    (by simpa [markPolynomial, firstMark] using h₀₁)
    (by simpa [markPolynomial, firstMark] using h₁₂)
    (by simpa [markPolynomial, firstMark] using h₂₀)
  have hf₀ : f 0 = 0 := by rw [hshape 0 hk₀, hz.1]; simp
  intro i hi
  have hnode := hglue i hi 0 hk₀
  rw [hf₀, eval_zero, hshape i hi, eval_mul, eval_C, eval_pow] at hnode
  have hc : (f i).leadingCoeff = 0 :=
    (mul_eq_zero.mp hnode).resolve_right
      (pow_ne_zero t (markPolynomial_eval_nat_ne_zero k i (i + 0)))
  rw [hshape i hi, hc]
  simp

/-- The same obstruction directly from multiplicity-factor conditions at each mark. -/
theorem line_family_zero_of_marked_factors {K : Type*} [Field K] [CharZero K]
    (k t : ℕ) (hk : 3 ≤ k) (ht : 0 < t) (f : ℕ → K[X])
    (hdeg : ∀ i < k, (f i).natDegree ≤ k * t)
    (hfirst : ∀ i < k, (X + C ((firstMark k i : ℕ) : K)) ^ t ∣ f i)
    (htail : ∀ i < k, ∀ j < k - 1, (X + C ((j + 2 : ℕ) : K)) ^ t ∣ f i)
    (hglue : ∀ i < k, ∀ j < k, (f i).eval ((i + j : ℕ) : K) =
      (f j).eval ((i + j : ℕ) : K)) :
    ∀ i < k, f i = 0 := by
  apply line_family_zero k t hk ht f hdeg
  · intro i hi
    exact markPolynomial_pow_dvd k i t (f i) (hfirst i hi) (htail i hi)
  · exact hglue

end Nagata.W04.ReducibleSquare

end

section

/-! The cycle obstruction for restrictions of an actual homogeneous-coordinate polynomial.
Degree and marked factor divisibility remain explicit inputs; node compatibility
is proved for the actual restriction map rather than assumed. -/
namespace Nagata.W04.ReducibleSquare
open Polynomial

/-- Every component restriction vanishes, with gluing discharged for ambient forms. -/
theorem ambient_restrictions_zero {K : Type*} [Field K] [CharZero K]
    (k t : ℕ) (hk : 3 ≤ k) (ht : 0 < t) (F : MvPolynomial (Fin 3) K)
    (hdeg : ∀ i < k, (lineRestriction (i : K) F).natDegree ≤ k * t)
    (hfirst : ∀ i < k, (X + C ((firstMark k i : ℕ) : K)) ^ t ∣ lineRestriction (i : K) F)
    (htail : ∀ i < k, ∀ j < k - 1,
      (X + C ((j + 2 : ℕ) : K)) ^ t ∣ lineRestriction (i : K) F) :
    ∀ i < k, lineRestriction (i : K) F = 0 := by
  apply line_family_zero_of_marked_factors k t hk ht (fun i => lineRestriction (i : K) F)
    hdeg hfirst htail
  intro i hi j hj
  simpa only [Nat.cast_add] using lineRestriction_node_gluing F (i : K) (j : K)

end Nagata.W04.ReducibleSquare

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineConfigurations
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.LineArrangement.eval_affineLineGraph
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Transverse projective line arrangements; Extension of finite tuples by additional distinct points
-/

section

/-!
# Concrete reduced line arrangement for the alternative square-case argument
-/
noncomputable section
namespace Nagata.W06.LineArrangement
open scoped BigOperators

theorem markedCoordinate_pos (k i : ℕ) (s : Fin k) : 0 < markedCoordinate k i s := by
  unfold markedCoordinate
  split_ifs
  · exact Nagata.W04.ReducibleSquare.firstMark_pos k i
  · omega

theorem markedCoordinate_zero (k i : ℕ) (hk : 0 < k) :
    markedCoordinate k i ⟨0, hk⟩ = Nagata.W04.ReducibleSquare.firstMark k i := by
  simp [markedCoordinate]

theorem markedCoordinate_of_ne_zero (k i : ℕ) (s : Fin k) (hs : s.val ≠ 0) :
    markedCoordinate k i s = s.val + 1 := by
  simp [markedCoordinate, hs]

theorem markedCoordinate_injective (k i : ℕ) :
    Function.Injective (markedCoordinate k i) := by
  intro s t h
  apply Fin.ext
  dsimp [markedCoordinate, Nagata.W04.ReducibleSquare.firstMark] at h
  split_ifs at h <;> omega

variable {K : Type*} [Field K]

theorem graphValue_sub (i j : ℕ) (U : K) :
    graphValue i U - graphValue j U =
      ((i : K) - (j : K)) * ((i : K) + (j : K) - U) := by
  unfold graphValue
  ring

variable [CharZero K]

/-- Every negative-U mark on one component avoids every other component. -/
theorem negative_mark_avoids_other_line (i j v : ℕ) (hij : i ≠ j) (hv : 0 < v) :
    lineValue j (-(v : K)) (graphValue i (-(v : K))) ≠ 0 := by
  unfold lineValue
  rw [graphValue_sub, sub_neg_eq_add]
  apply mul_ne_zero
  · exact sub_ne_zero.mpr (by exact_mod_cast hij)
  · exact_mod_cast (show i + j + v ≠ 0 by omega)

omit [CharZero K] in
theorem markedPoint_on_line (k : ℕ) (i s : Fin k) :
    lineValue i.val (markedPoint K k i s).1 (markedPoint K k i s).2 = 0 := by
  simp [markedPoint, lineValue]

theorem markedPoint_avoids_other_line (k : ℕ) (i j s : Fin k) (hij : i ≠ j) :
    lineValue j.val (markedPoint K k i s).1 (markedPoint K k i s).2 ≠ 0 := by
  exact negative_mark_avoids_other_line i.val j.val (markedCoordinate k i.val s)
    (fun h => hij (Fin.ext h)) (markedCoordinate_pos k i.val s)

/-- All k² displayed marked affine points are pairwise distinct. -/
theorem markedPoint_injective (k : ℕ) :
    Function.Injective (fun p : Fin k × Fin k => markedPoint K k p.1 p.2) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  dsimp only at h
  have hij : i = j := by
    by_contra hij
    have hn := markedPoint_avoids_other_line (K := K) k i j s hij
    apply hn
    rw [h]
    exact markedPoint_on_line k j t
  apply Prod.ext hij
  have hU := congrArg Prod.fst h
  have hcoord : markedCoordinate k i.val s = markedCoordinate k j.val t := by
    exact Nat.cast_injective (neg_injective hU)
  rw [hij] at hcoord
  exact markedCoordinate_injective k j.val hcoord

end Nagata.W06.LineArrangement

end
end

section

/-! One additional affine point on component zero, outside all k² marks and nodes. -/
noncomputable section
namespace Nagata.W06.LineArrangement

/-- Every marked positive x-coordinate is at most k+1. -/
theorem markedCoordinate_le_succ (k i : ℕ) (s : Fin k) :
    markedCoordinate k i s ≤ k + 1 := by
  unfold markedCoordinate Nagata.W04.ReducibleSquare.firstMark
  split_ifs <;> omega

end Nagata.W06.LineArrangement

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_BinaryForms
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Binary homogeneous factorization and prime line equations
-/

section

/-! Degree control for genuine affine-linear substitution into a multivariate
polynomial. This closes the numerical degree premise in line restriction. -/
noncomputable section
namespace Nagata.W02

/-- Substituting polynomials of degree at most one cannot increase total degree. -/
theorem natDegree_eval₂_le_totalDegree {σ K : Type*} [CommSemiring K]
    (P : MvPolynomial σ K) (f : σ → Polynomial K)
    (hf : ∀ i, (f i).natDegree ≤ 1) :
    (P.eval₂ Polynomial.C f).natDegree ≤ P.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  calc
    (Polynomial.C (P.coeff d) * ∏ i ∈ d.support, f i ^ d i).natDegree ≤
        (Polynomial.C (P.coeff d)).natDegree +
          (∏ i ∈ d.support, f i ^ d i).natDegree := Polynomial.natDegree_mul_le
    _ = (∏ i ∈ d.support, f i ^ d i).natDegree := by simp
    _ ≤ ∑ i ∈ d.support, (f i ^ d i).natDegree := Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ i ∈ d.support, d i := by
      apply Finset.sum_le_sum
      intro i hi
      simpa using Polynomial.natDegree_pow_le_of_le (d i) (hf i)
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hd

end Nagata.W02

end
end

section

/-! The exact dimension of degree-k ternary homogeneous forms, for the square
case's evaluation-map dimension argument. All objects are the actual mathlib
MvPolynomial homogeneous submodules. -/
noncomputable section
namespace Nagata.W02

/-- Stars and bars for three variables, with the exact binomial convention
required by the manuscript. -/
theorem card_degreeExponent (k : ℕ) :
    Fintype.card (DegreeExponent k) = (k + 2).choose 2 := by
  rw [Fintype.card_congr (degreeExponentEquiv k), Fintype.card_coe,
    Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin]
  have he : 3 + k - 1 = k + 2 := by omega
  rw [he]
  exact Nat.choose_symm_add

/-- Exact dimension of genuine ternary homogeneous forms. -/
theorem finrank_homogeneousSubmodule (K : Type*) [Field K] (k : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin 3) K k) =
      (k + 2).choose 2 := by
  rw [(homogeneousCoefficientEquiv K k).finrank_eq,
    Module.finrank_finsupp_self, card_degreeExponent]

end Nagata.W02

end
end

section

noncomputable section
namespace Nagata.W02

open Nagata.W04.ReducibleSquare

/-- The source's explicit line parameterization uses only affine-linear coordinates. -/
theorem lineSubstitution_natDegree_le {K : Type*} [Field K] (i : K) (j : Fin 3) :
    (lineSubstitution i j).natDegree ≤ 1 := by
  fin_cases j
  · simp [lineSubstitution]
  · change (Polynomial.C (i ^ 2) - Polynomial.C i * Polynomial.X).natDegree ≤ 1
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
  · simp [lineSubstitution]

/-- Actual component restriction degree is bounded by ambient total degree. -/
theorem lineRestriction_natDegree_le_totalDegree {K : Type*} [Field K]
    (i : K) (P : MvPolynomial (Fin 3) K) :
    (lineRestriction i P).natDegree ≤ P.totalDegree :=
  natDegree_eval₂_le_totalDegree P (lineSubstitution i) (lineSubstitution_natDegree_le i)

end Nagata.W02

end
end

section

namespace Nagata.W02
open Nagata.W04.ReducibleSquare

theorem lineRestriction_natDegree_le {K : Type*} [Field K]
    (i : K) (P : MvPolynomial (Fin 3) K) (d : ℕ) (hP : P.IsHomogeneous d) :
    (lineRestriction i P).natDegree ≤ d :=
  (lineRestriction_natDegree_le_totalDegree i P).trans hP.totalDegree_le

end Nagata.W02

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MatrixLimits
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Basis coordinates, maximal minors, and limits of finite matrices
-/

section

/-! Genuine basis-coordinate identities for finite jet matrices. -/
noncomputable section
open Module
namespace Nagata.Workers.W11
variable {ι κ V K : Type*} [Field K] [Fintype ι] [AddCommGroup V] [Module K V]

/-- Evaluating the basis matrix on a coordinate vector recovers the original
linear map, by the finite basis expansion of the vector. -/
theorem basisJetMatrix_mulVec_repr (e : Basis ι K V) (J : V →ₗ[K] (κ → K)) (v : V) :
    (basisJetMatrix e J).mulVec (e.repr v) = J v := by
  funext row
  have h := congrFun (congrArg J (e.sum_repr v)) row
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    basisJetMatrix, Matrix.mulVec, dotProduct, mul_comm] using h

/-- A nonzero kernel vector of the original jet map becomes a nonzero kernel
coordinate vector. This proves the noncancellation bridge for a genuine basis. -/
theorem basisJetMatrix_nonzero_kernel (e : Basis ι K V) (J : V →ₗ[K] (κ → K))
    (v : V) (hv : v ≠ 0) (hJ : J v = 0) :
    ∃ c : ι → K, c ≠ 0 ∧ (basisJetMatrix e J).mulVec c = 0 := by
  refine ⟨e.repr v, ?_, by rw [basisJetMatrix_mulVec_repr, hJ]⟩
  intro hc
  apply hv
  apply e.repr.injective
  apply Finsupp.ext
  intro i
  simpa using congrFun hc i

end Nagata.Workers.W11

end
end

section

/-!
# Persistence of injectivity in the limiting jet matrix
-/

open Filter Topology

namespace Nagata.Workers.W11

variable {α ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise convergence of finite square complex matrices implies convergence
of their determinants. The parameter filter can in particular be `𝓝[>] 0`. -/
theorem tendsto_det_of_entrywise {l : Filter α}
    {B : α → Matrix ι ι ℂ} {B₀ : Matrix ι ι ℂ}
    (hB : ∀ i j, Tendsto (fun t => B t i j) l (𝓝 (B₀ i j))) :
    Tendsto (fun t => (B t).det) l (𝓝 B₀.det) := by
  have h : Tendsto B l (𝓝 B₀) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hB i))
  exact (continuous_id.matrix_det.continuousAt.tendsto).comp h

/-- A nonzero limiting determinant remains nonzero eventually. -/
theorem eventually_det_ne_zero_of_entrywise {l : Filter α}
    {B : α → Matrix ι ι ℂ} {B₀ : Matrix ι ι ℂ}
    (hB : ∀ i j, Tendsto (fun t => B t i j) l (𝓝 (B₀ i j)))
    (h₀ : B₀.det ≠ 0) : ∀ᶠ t in l, (B t).det ≠ 0 :=
  (tendsto_det_of_entrywise hB).eventually_ne h₀

/-- A square matrix family with nonzero limiting determinant is eventually
injective as a map on coefficient vectors. -/
theorem eventually_injective_of_entrywise {l : Filter α}
    {B : α → Matrix ι ι ℂ} {B₀ : Matrix ι ι ℂ}
    (hB : ∀ i j, Tendsto (fun t => B t i j) l (𝓝 (B₀ i j)))
    (h₀ : B₀.det ≠ 0) : ∀ᶠ t in l, Function.Injective (B t).mulVec := by
  exact (eventually_det_ne_zero_of_entrywise hB h₀).mono fun t ht =>
    Matrix.mulVec_injective_of_isUnit
      ((B t).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ht))

/-- Multiplication by a fixed left inverse reduces the rectangular problem to
the square determinant theorem. -/
theorem eventually_injective_of_left_inverse [Fintype κ]
    {l : Filter α} {B : α → Matrix κ ι ℂ} {B₀ : Matrix κ ι ℂ}
    (C : Matrix ι κ ℂ) (hC : C * B₀ = 1)
    (hB : ∀ i j, Tendsto (fun t => B t i j) l (𝓝 (B₀ i j))) :
    ∀ᶠ t in l, Function.Injective (B t).mulVec := by
  have h : Tendsto B l (𝓝 B₀) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (hB i))
  have hmul : Tendsto (fun t => C * B t) l (𝓝 (C * B₀)) :=
    ((continuous_const.matrix_mul continuous_id).continuousAt.tendsto).comp h
  have hentry : ∀ i j, Tendsto (fun t => (C * B t) i j) l (𝓝 ((C * B₀) i j)) :=
    fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmul i) j
  have hdet : (C * B₀).det ≠ 0 := by simp [hC]
  exact (eventually_injective_of_entrywise hentry hdet).mono fun t ht x y hxy =>
    ht (by simpa only [Matrix.mulVec_mulVec] using congrArg C.mulVec hxy)

/-- Full column rank of the limiting finite complex matrix implies eventual
full column rank under entrywise convergence. This closes the finite-matrix
implication in `prop:matrix-limit` without assuming a preselected minor. -/
theorem eventually_injective_of_injective_limit [Fintype κ] [DecidableEq κ]
    {l : Filter α} {B : α → Matrix κ ι ℂ} {B₀ : Matrix κ ι ℂ}
    (hB : ∀ i j, Tendsto (fun t => B t i j) l (𝓝 (B₀ i j)))
    (h₀ : Function.Injective B₀.mulVec) :
    ∀ᶠ t in l, Function.Injective (B t).mulVec := by
  obtain ⟨g, hg⟩ := (Matrix.toLin' B₀).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h₀)
  have hC : LinearMap.toMatrix' g * B₀ = 1 := by
    simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' hg
  exact eventually_injective_of_left_inverse (LinearMap.toMatrix' g) hC hB

end Nagata.Workers.W11

end

section

/-!
# Vanishing maximal minors and nonzero kernel vectors
-/

namespace Nagata.Workers.W11

variable {ρ κ K : Type*} [Fintype ρ] [Fintype κ] [DecidableEq κ]

/-- If every maximal row minor of a rectangular matrix vanishes, multiplying
on the left by any matrix to make it square still gives determinant zero. -/
theorem det_mul_eq_zero_of_all_maximal_minors_zero [CommRing K]
    (A : Matrix ρ κ K) (C : Matrix κ ρ K)
    (hA : ∀ s : κ → ρ, Matrix.det (fun i j => A (s i) j) = 0) :
    (C * A).det = 0 := by
  classical
  let D : MultilinearMap K (fun _ : κ => κ → K) K :=
    Matrix.detRowAlternating.toMultilinearMap
  have hmul : C * A = fun i => ∑ r, C i r • A r := by
    funext i j
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change D (C * A) = 0
  rw [hmul, D.map_sum]
  apply Finset.sum_eq_zero
  intro s _
  rw [D.map_smul_univ]
  change (∏ i, C i (s i)) • Matrix.det (fun i j => A (s i) j) = 0
  rw [hA s, smul_zero]

/-- A finite rectangular matrix over a field whose maximal row minors all
vanish has a nonzero vector in its kernel. No nonempty-column assumption is
necessary: in zero columns the hypothesis itself is false. -/
theorem exists_nonzero_kernel_of_all_maximal_minors_zero [Field K]
    (A : Matrix ρ κ K)
    (hA : ∀ s : κ → ρ, Matrix.det (fun i j => A (s i) j) = 0) :
    ∃ c : κ → K, c ≠ 0 ∧ A.mulVec c = 0 := by
  classical
  by_contra hkernel
  have hker : LinearMap.ker (Matrix.toLin' A) = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    by_contra hc0
    exact hkernel ⟨c, hc0, hc⟩
  obtain ⟨g, hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective hker
  have hC : LinearMap.toMatrix' g * A = 1 := by
    simpa only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] using congrArg LinearMap.toMatrix' hg
  have hdet := det_mul_eq_zero_of_all_maximal_minors_zero A (LinearMap.toMatrix' g) hA
  rw [hC, Matrix.det_one] at hdet
  exact one_ne_zero hdet

/-- Coordinate form matching the affine-jet incidence interface. -/
theorem exists_nonzero_kernel_coordinates_of_all_maximal_minors_zero [Field K]
    (A : Matrix ρ κ K)
    (hA : ∀ s : κ → ρ, Matrix.det (fun i j => A (s i) j) = 0) :
    ∃ c : κ → K, c ≠ 0 ∧ ∀ i, ∑ j, A i j * c j = 0 := by
  obtain ⟨c, hc, hAc⟩ := exists_nonzero_kernel_of_all_maximal_minors_zero A hA
  exact ⟨c, hc, fun i => congrFun hAc i⟩

end Nagata.Workers.W11

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ChartJets
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Affine chart maps, genuine jets, and universal incidence equations
-/

section

noncomputable section

namespace Nagata.W27

open MvPolynomial

attribute [local instance] Classical.decEq

variable {R : Type*} [CommRing R]

theorem homogeneousCoordinates_ne_zero_iff (d : ℕ)
    (F : homogeneousSubmodule (Fin 3) R d) :
    homogeneousCoordinates d F ≠ 0 ↔ F.val ≠ 0 := by
  constructor
  · intro h hz
    apply h
    have hF : F = 0 := Subtype.ext hz
    rw [hF, map_zero]
  · intro h hz
    apply h
    have hF : F = 0 := (homogeneousCoordinates d).injective
      (hz.trans (map_zero (homogeneousCoordinates d)).symm)
    exact congrArg Subtype.val hF

theorem homogeneousCoordinates_symm_ne_zero_iff (d : ℕ)
    (c : HomogeneousMonomial d → R) :
    ((homogeneousCoordinates d).symm c).val ≠ 0 ↔ c ≠ 0 := by
  rw [← homogeneousCoordinates_ne_zero_iff]
  rw [LinearEquiv.apply_symm_apply]

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open MvPolynomial

variable {ι R : Type*} [CommRing R]

theorem map_universalTranslate (p : ι × Fin 2 → R) (i : ι)
    (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.map (eval p) (universalTranslate i f) =
      eval₂Hom C (fun j => X j + C (p (i, j))) f := by
  have h : (MvPolynomial.map (eval p)).comp (universalTranslate i) =
      eval₂Hom C (fun j => X j + C (p (i, j))) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [universalTranslate]
    · intro j
      simp [universalTranslate]
  exact RingHom.congr_fun h f

/-- Specializing the polynomial point parameters gives the genuine finite
Taylor coefficient of the translated polynomial. -/
theorem eval_universalJetCoefficient (p : ι × Fin 2 → R) (i : ι)
    (s : Fin 2 →₀ ℕ) (f : MvPolynomial (Fin 2) R) :
    eval p (universalJetCoefficient i s f) =
      (eval₂Hom C (fun j => X j + C (p (i, j))) f).coeff s := by
  rw [universalJetCoefficient, ← coeff_map, map_universalTranslate]

end Nagata.W27

end
end

section

/-!
# Polynomial equations for affine plane jets
-/

namespace Nagata.W27

noncomputable section

open scoped BigOperators
open MvPolynomial

section Determinants

variable {R : Type*} [CommRing R]
variable {σ κ ρ : Type*} [Fintype κ] [DecidableEq κ]

theorem eval_minorPolynomial (A : Matrix ρ κ (MvPolynomial σ R))
    (s : κ → ρ) (p : σ → R) :
    eval p (minorPolynomial A s) = Matrix.det (fun i j => eval p (A (s i) j)) := by
  exact (eval p).map_det _

theorem minor_zeroSet_iff (A : Matrix ρ κ (MvPolynomial σ R)) (p : σ → R) :
    p ∈ polynomialZeroSet (minorPolynomial A) ↔
      ∀ s : κ → ρ, Matrix.det (fun i j => eval p (A (s i) j)) = 0 := by
  simp only [polynomialZeroSet, Set.mem_ofPred_eq, eval_minorPolynomial]

theorem minor_eq_zero_of_nonzero_kernel [IsDomain R]
    (A : Matrix ρ κ (MvPolynomial σ R)) (p : σ → R)
    (c : κ → R) (hc : coefficientLinearMap A p c = 0) (hcne : c ≠ 0)
    (s : κ → ρ) : eval p (minorPolynomial A s) = 0 := by
  rw [eval_minorPolynomial]
  apply Matrix.det_eq_zero_of_not_linearIndependent_cols
  intro hli
  have hz : (∑ col, c col • (fun i => eval p (A (s i) col))) = 0 := by
    funext i
    have hrow : coefficientEquation A p c (s i) = 0 := congrFun hc (s i)
    simpa only [coefficientEquation, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply, mul_comm] using hrow
  have hc0 : ∀ col, c col = 0 := Fintype.linearIndependent_iff.mp hli c hz
  exact hcne (funext hc0)

theorem mem_minor_zeroSet_of_nonzero_kernel [IsDomain R]
    (A : Matrix ρ κ (MvPolynomial σ R)) (p : σ → R)
    (c : κ → R) (hc : coefficientLinearMap A p c = 0) (hcne : c ≠ 0) :
    p ∈ polynomialZeroSet (minorPolynomial A) :=
  fun s => minor_eq_zero_of_nonzero_kernel A p c hc hcne s

end Determinants

end

end Nagata.W27

end

section

noncomputable section

namespace Nagata.W27

open scoped BigOperators
open MvPolynomial

variable {R : Type*} [CommRing R]

theorem linearMap_eq_sum_basis {κ M : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommMonoid M] [Module R M] (L : (κ → R) →ₗ[R] M) (x : κ → R) :
    L x = ∑ j, x j • L (Pi.single j 1) := by
  classical
  have hx : x = ∑ j, x j • (Pi.single j (1 : R) : κ → R) := by
    funext j
    simp [Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul]

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open MvPolynomial

variable {σ ρ κ K : Type*} [Field K]
variable [Fintype ρ] [Fintype κ] [DecidableEq κ]

/-- The full rectangular determinantal criterion. No cardinal restriction,
positive multiplicity, or nonempty-row hypothesis is imposed. -/
theorem nonzero_kernel_iff_minor_zeroSet
    (A : Matrix ρ κ (MvPolynomial σ K)) (p : σ → K) :
    (∃ c : κ → K, c ≠ 0 ∧ coefficientLinearMap A p c = 0) ↔
      p ∈ polynomialZeroSet (minorPolynomial A) := by
  constructor
  · rintro ⟨c, hc, hAc⟩
    exact mem_minor_zeroSet_of_nonzero_kernel A p c hAc hc
  · intro h
    obtain ⟨c, hc, hAc⟩ :=
      Nagata.Workers.W11.exists_nonzero_kernel_coordinates_of_all_maximal_minors_zero
        (fun i j => eval p (A i j)) ((minor_zeroSet_iff A p).mp h)
    exact ⟨c, hc, funext hAc⟩

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open MvPolynomial

variable {r : ℕ} {R : Type*} [CommRing R]

/-- Finite jet rows exactly express ordinary evaluation-ideal multiplicity
at every point. Different affine polynomials at different chart locations
are allowed here; the projective application uses charts of one global form. -/
theorem all_orders_iff_universal_jets (p : Fin r × Fin 2 → R)
    (m : Fin r → ℕ) (f : Fin r → MvPolynomial (Fin 2) R) :
    (∀ i, Nagata.AffineMultiplicity.orderAtLeast (fun j => p (i, j)) (m i) (f i)) ↔
      ∀ row : PlaneJet r m,
        eval p (universalJetCoefficient row.1 (planeJetExponent row) (f row.1)) = 0 := by
  constructor
  · intro h row
    rw [eval_universalJetCoefficient]
    exact (Nagata.AffineMultiplicity.orderAtLeast_finTwo_iff_taylor_coeff
      _ _ _).mp (h row.1) row.2.val.1.val row.2.val.2.val row.2.property
  · intro h i
    apply (Nagata.AffineMultiplicity.orderAtLeast_finTwo_iff_taylor_coeff _ _ _).mpr
    intro u v huv
    have hu : u < m i := by omega
    have hv : v < m i := by omega
    let row : PlaneJet r m := ⟨i, ⟨(⟨u, hu⟩, ⟨v, hv⟩), huv⟩⟩
    have hr := h row
    rw [eval_universalJetCoefficient] at hr
    exact hr

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open scoped BigOperators
open MvPolynomial

attribute [local instance] Classical.decEq

variable {R : Type*} [CommRing R]

variable {r : ℕ}

/-- Specialization of the actual global-basis matrix is exactly the ordinary
Taylor jet of the actual dehomogenized homogeneous polynomial. -/
theorem coefficientEquation_chartPlaneJetMatrix (c : Fin r → Fin 3)
    (d : ℕ) (m : Fin r → ℕ) (p : Fin r × Fin 2 → R)
    (F : homogeneousSubmodule (Fin 3) R d) (row : PlaneJet r m) :
    coefficientEquation (chartPlaneJetMatrix c d m) p (homogeneousCoordinates d F) row =
      eval p (universalJetCoefficient row.1 (planeJetExponent row)
        (directChartHom (c row.1) F.val)) := by
  classical
  have h := linearMap_eq_sum_basis
    ((chartJetPolynomialMap c d m row).comp (homogeneousCoordinates d).symm.toLinearMap)
    (homogeneousCoordinates d F)
  have he := congrArg (eval p) h
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, map_sum, smul_eval,
    chartPlaneJetMatrix, chartJetPolynomialMap, universalJetLinearMap,
    directChartLinearMap, Submodule.coe_subtype, LinearMap.coe_mk,
    AddHom.coe_mk, coefficientEquation, mul_comm] using he.symm

/-- Genuine geometric order conditions in any chosen point charts are exactly
the kernel equations of the actual polynomial matrix. -/
theorem chart_orders_iff_kernel (c : Fin r → Fin 3)
    (d : ℕ) (m : Fin r → ℕ) (p : Fin r × Fin 2 → R)
    (F : homogeneousSubmodule (Fin 3) R d) :
    (∀ i, Nagata.AffineMultiplicity.orderAtLeast (fun j => p (i, j)) (m i)
      (directChartHom (c i) F.val)) ↔
      coefficientLinearMap (chartPlaneJetMatrix c d m) p (homogeneousCoordinates d F) = 0 := by
  rw [all_orders_iff_universal_jets]
  change (∀ row, _) ↔ (fun row => coefficientEquation _ _ _ row) = (fun _ => 0)
  rw [funext_iff]
  exact forall_congr' fun row => by rw [coefficientEquation_chartPlaneJetMatrix]

/-- Both directions retain nonzero actual forms; no curve existence is hidden
in the coordinate-space construction. -/
theorem exists_nonzero_form_iff_chart_kernel (c : Fin r → Fin 3)
    (d : ℕ) (m : Fin r → ℕ) (p : Fin r × Fin 2 → R) :
    (∃ F : homogeneousSubmodule (Fin 3) R d, F.val ≠ 0 ∧
      ∀ i, Nagata.AffineMultiplicity.orderAtLeast (fun j => p (i, j)) (m i)
        (directChartHom (c i) F.val)) ↔
      ∃ v : HomogeneousMonomial d → R, v ≠ 0 ∧
        coefficientLinearMap (chartPlaneJetMatrix c d m) p v = 0 := by
  constructor
  · rintro ⟨F, hF, horder⟩
    exact ⟨homogeneousCoordinates d F,
      (homogeneousCoordinates_ne_zero_iff d F).mpr hF,
      (chart_orders_iff_kernel c d m p F).mp horder⟩
  · rintro ⟨v, hv, hker⟩
    refine ⟨(homogeneousCoordinates d).symm v,
      (homogeneousCoordinates_symm_ne_zero_iff d v).mpr hv, ?_⟩
    apply (chart_orders_iff_kernel c d m p _).mpr
    simpa only [LinearEquiv.apply_symm_apply] using hker

end Nagata.W27

end
end

section

noncomputable section

namespace Nagata.W27

open MvPolynomial

attribute [local instance] Classical.decEq

variable {r : ℕ} {K : Type*} [Field K]

/-- On each product chart, existence of an actual nonzero homogeneous form
with arbitrary assigned ordinary multiplicities is precisely a common
zero set of actual polynomial minors. -/
theorem exists_nonzero_form_iff_chart_minors (c : Fin r → Fin 3)
    (d : ℕ) (m : Fin r → ℕ) (p : Fin r × Fin 2 → K) :
    (∃ F : homogeneousSubmodule (Fin 3) K d, F.val ≠ 0 ∧
      ∀ i, Nagata.AffineMultiplicity.orderAtLeast (fun j => p (i, j)) (m i)
        (directChartHom (c i) F.val)) ↔
      p ∈ polynomialZeroSet (minorPolynomial (chartPlaneJetMatrix c d m)) := by
  classical
  exact (exists_nonzero_form_iff_chart_kernel c d m p).trans
    (nonzero_kernel_iff_minor_zeroSet (chartPlaneJetMatrix c d m) p)

end Nagata.W27

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ChartMultiplicityBridge
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.embeddedConfiguration_apply _root_.OAI.Nagata.W06.TorusConfiguration.reindexConfiguration_apply _root_.OAI.Nagata.W16.AssociatedBundle.base_mk _root_.OAI.Nagata.W16.AssociatedBundle.base_vectorOfBase _root_.OAI.Nagata.W16.AssociatedBundle.fiberCoordinate_vectorOfBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Equivalence of projective and affine ideal-power multiplicity
-/

section

/-!
# Concrete chart evaluation and local-ring bridges
-/

noncomputable section

namespace Nagata.ProjectiveGeometry

theorem localChartDenominatorUnit_val (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0) :
    (localChartDenominatorUnit b c p hb hc : ChartLocalRing b p) =
      localHomogeneousCoordinates b p c :=
  (localHomogeneousCoordinates_isUnit b c p hb hc).unit_spec

theorem eval₂_dehomogenize {R : Type*} [CommSemiring R]
    (k : ℂ →+* R) (x : Fin 3 → R) (c : Fin 3) (hc : x c = 1)
    (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval₂ k (fun j : ChartVariables c => x j.val) (dehomogenize c F) =
      MvPolynomial.eval₂ k x F := by
  rw [dehomogenize, ← MvPolynomial.eval₂_assoc]
  congr 1
  funext j
  by_cases hj : j = c
  · subst j
    simp [hc]
  · simp [hj]

theorem eval₂_localHomogeneousCoordinates (b : Fin 3) (p : PlanePoint)
    (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial.eval₂
      ((algebraMap (MvPolynomial (ChartVariables b) ℂ) (ChartLocalRing b p)).comp
        MvPolynomial.C)
      (localHomogeneousCoordinates b p) F =
    algebraMap (MvPolynomial (ChartVariables b) ℂ) (ChartLocalRing b p)
      (dehomogenize b F) := by
  rw [dehomogenize, MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  by_cases hj : j = b
  · simp [localHomogeneousCoordinates, hj]
  · simp [localHomogeneousCoordinates, hj]

/-- The source chart equation becomes the target chart equation multiplied
by the actual invertible denominator to degree `d`. -/
theorem chartTransition_dehomogenize {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0) :
    chartTransitionToLocalRing b c p hb hc (dehomogenize c F) =
      (↑((localChartDenominatorUnit b c p hb hc)⁻¹) : ChartLocalRing b p) ^ d *
        algebraMap (MvPolynomial (ChartVariables b) ℂ) (ChartLocalRing b p)
          (dehomogenize b F) := by
  let u := localChartDenominatorUnit b c p hb hc
  have hu : (↑(u⁻¹) : ChartLocalRing b p) * localHomogeneousCoordinates b p c = 1 := by
    rw [← localChartDenominatorUnit_val b c p hb hc]
    exact Units.inv_mul u
  change MvPolynomial.eval₂ _
    (fun j : ChartVariables c => (↑(u⁻¹) : ChartLocalRing b p) *
      localHomogeneousCoordinates b p j.val) (dehomogenize c F) = _
  rw [eval₂_dehomogenize _
    (fun j : Fin 3 => (↑(u⁻¹) : ChartLocalRing b p) * localHomogeneousCoordinates b p j) c hu]
  rw [W16.homogeneous_eval₂_scale hF]
  rw [eval₂_localHomogeneousCoordinates]

theorem residueEval_localHomogeneousCoordinates (b : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (j : Fin 3) :
    AffineMultiplicity.residueEval (chartCoordinates b p)
      (localHomogeneousCoordinates b p j) = p.rep j / p.rep b := by
  by_cases hj : j = b
  · subst j
    simp [localHomogeneousCoordinates, hb]
  · simp [localHomogeneousCoordinates, hj, chartCoordinates]

/-- The actual rational substitution sends the target residue point to the
source chart coordinates. This discharges evaluation compatibility. -/
theorem chartTransition_residueEval (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0)
    (f : MvPolynomial (ChartVariables c) ℂ) :
    AffineMultiplicity.residueEval (chartCoordinates b p)
      (chartTransitionToLocalRing b c p hb hc f) =
        MvPolynomial.eval (chartCoordinates c p) f := by
  let ρ := AffineMultiplicity.residueEval (chartCoordinates b p)
  let e := chartTransitionToLocalRing b c p hb hc
  let u := localChartDenominatorUnit b c p hb hc
  have hu : ρ (↑u : ChartLocalRing b p) = p.rep c / p.rep b := by
    rw [localChartDenominatorUnit_val]
    exact residueEval_localHomogeneousCoordinates b p hb c
  have he : ρ.comp e = MvPolynomial.eval (chartCoordinates c p) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ρ, e, chartTransitionToLocalRing]
    · intro j
      simp only [RingHom.comp_apply, e, chartTransitionToLocalRing,
        MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      change ρ ((↑(u⁻¹) : ChartLocalRing b p) *
        localHomogeneousCoordinates b p j.val) = p.rep j.val / p.rep c
      rw [map_mul, map_units_inv, hu,
        residueEval_localHomogeneousCoordinates b p hb j.val]
      rw [mul_comm, ← div_eq_mul_inv, div_div_div_cancel_right₀ hb]
  exact RingHom.congr_fun he f

/-- A coordinate substitution respecting evaluation transports all ideal-power
orders into the kernel of the target evaluation homomorphism. This applies to
rational chart substitutions after mapping into an actual local ring. -/
theorem orderAtLeast_map_into_kernel {σ K R : Type*} [CommRing K] [CommRing R]
    (p : σ → K) (e : MvPolynomial σ K →+* R) (ρ : R →+* K)
    (he : ∀ f, ρ (e f) = MvPolynomial.eval p f)
    (m : ℕ) (f : MvPolynomial σ K)
    (hf : AffineMultiplicity.orderAtLeast p m f) :
    e f ∈ (RingHom.ker ρ) ^ m := by
  have hle : AffineMultiplicity.pointIdeal p ≤ Ideal.comap e (RingHom.ker ρ) := by
    intro g hg
    change ρ (e g) = 0
    rw [he]
    exact (AffineMultiplicity.pointIdeal_mem_iff p g).mp hg
  have hp : f ∈ (Ideal.comap e (RingHom.ker ρ)) ^ m :=
    Ideal.pow_right_mono hle m hf
  exact Ideal.le_comap_pow e m hp

theorem chart_order_transport_via_residue {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0) (m : ℕ)
    (ρ : ChartLocalRing b p →+* ℂ)
    (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal (ChartLocalRing b p))
    (heval : ∀ f, ρ (chartTransitionToLocalRing b c p hb hc f) =
      MvPolynomial.eval (chartCoordinates c p) f)
    (hf : AffineMultiplicity.orderAtLeast (chartCoordinates c p) m (dehomogenize c F)) :
    AffineMultiplicity.orderAtLeast (chartCoordinates b p) m (dehomogenize b F) := by
  have hmap := orderAtLeast_map_into_kernel (chartCoordinates c p)
    (chartTransitionToLocalRing b c p hb hc) ρ heval m (dehomogenize c F) hf
  rw [hker, chartTransition_dehomogenize hF b c p hb hc] at hmap
  have hunit : IsUnit ((↑((localChartDenominatorUnit b c p hb hc)⁻¹) :
      ChartLocalRing b p) ^ d) :=
    ((localChartDenominatorUnit b c p hb hc)⁻¹).isUnit.pow d
  have hbare := (Ideal.unit_mul_mem_iff_mem
    (IsLocalRing.maximalIdeal (ChartLocalRing b p) ^ m) hunit).mp hmap
  exact (AffineMultiplicity.localOrderAtLeast_iff (chartCoordinates b p) m
    (dehomogenize b F)).mp hbare

/-- Ordinary affine ideal-power orders agree on every projective chart
overlap for a homogeneous form, at every nonnegative order. -/
theorem chart_order_transport {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (b c : Fin 3) (p : PlanePoint)
    (hb : p.rep b ≠ 0) (hc : p.rep c ≠ 0) (m : ℕ)
    (hf : AffineMultiplicity.orderAtLeast (chartCoordinates c p) m (dehomogenize c F)) :
    AffineMultiplicity.orderAtLeast (chartCoordinates b p) m (dehomogenize b F) :=
  chart_order_transport_via_residue hF b c p hb hc m
    (AffineMultiplicity.residueEval (chartCoordinates b p))
    (AffineMultiplicity.ker_residueEval (chartCoordinates b p))
    (chartTransition_residueEval b c p hb hc) hf

theorem multiplicityAtLeast_iff_chart {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (p : PlanePoint) (c : Fin 3) (hc : p.rep c ≠ 0) (m : ℕ) :
    multiplicityAtLeast F p m ↔
      AffineMultiplicity.orderAtLeast (chartCoordinates c p) m (dehomogenize c F) := by
  constructor
  · intro h
    exact h c hc
  · intro h b hb
    exact chart_order_transport hF b c p hb hc m h

end Nagata.ProjectiveGeometry

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CycleMultiplicity
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.Workers.W24.planeNormalOnLine_coeff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Products, cycles, and ordinary multiplicity invariants
-/

section

namespace Nagata.W04.ReducibleSquare

variable {K : Type*} [Field K]

theorem lineRestriction_eval (i a : K) (F : MvPolynomial (Fin 3) K) :
    (lineRestriction i F).eval a =
      MvPolynomial.eval ![a, i ^ 2 - i * a, 1] F := by
  have h : (Polynomial.evalRingHom a).comp (lineRestriction i) =
      MvPolynomial.eval ![a, i ^ 2 - i * a, 1] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lineRestriction]
    · intro j
      fin_cases j <;> simp [lineRestriction, lineSubstitution]
  exact RingHom.congr_fun h F

end Nagata.W04.ReducibleSquare

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_NormalCharts
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.Workers.W17.affineCoordinateMotion_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Analytic normal charts and their invertible Jacobians; Multiplicity in analytic normal charts; Equations for the inverse analytic normal chart
-/

section

/-!
# A genuine local analytic normal-coordinate chart
-/

noncomputable section
namespace Nagata.Workers.W28

theorem planePolynomialEval_analyticAt (G : MvPolynomial (Fin 2) ℂ)
    (p : ComplexPlane) : AnalyticAt ℂ (planePolynomialEval G) p := by
  obtain ⟨q, hq, hz⟩ := polynomial_order_implies_analytic_order G p 0
    (Nagata.AffineMultiplicity.orderAtLeast_zero _ _)
  exact hq.analyticAt

theorem polynomialNormalCoordinates_analyticAt (G : MvPolynomial (Fin 2) ℂ)
    (p : ComplexPlane) : AnalyticAt ℂ (polynomialNormalCoordinates G) p := by
  exact ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p).prod
    (planePolynomialEval_analyticAt G p)

/-- If the actual Jacobian of `(ζ,G)` is nonsingular, it provides an open
local chart whose inverse is analytic at the image of the marked point.
No abstract geometric object or prescribed chart-existence field is assumed. -/
theorem exists_analytic_normal_chart
    (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane)
    (hdet : (fderiv ℂ (polynomialNormalCoordinates G) p).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph ComplexPlane ComplexPlane,
      (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G ∧
      p ∈ e.source ∧
      AnalyticAt ℂ e.symm (polynomialNormalCoordinates G p) := by
  let D := fderiv ℂ (polynomialNormalCoordinates G) p
  let L : ComplexPlane ≃L[ℂ] ComplexPlane :=
    D.toContinuousLinearEquivOfDetNeZero hdet
  have hL : (L : ComplexPlane →L[ℂ] ComplexPlane) = D :=
    D.coe_toContinuousLinearEquivOfDetNeZero hdet
  have ha := polynomialNormalCoordinates_analyticAt G p
  have hd : HasStrictFDerivAt (polynomialNormalCoordinates G)
      (L : ComplexPlane →L[ℂ] ComplexPlane) p := by
    rw [hL]
    exact ha.hasStrictFDerivAt
  let e := hd.toOpenPartialHomeomorph (polynomialNormalCoordinates G)
  have he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G := rfl
  have hp : p ∈ e.source := hd.mem_toOpenPartialHomeomorph_source
  refine ⟨e, he, hp, ?_⟩
  have hi : AnalyticAt ℂ e.symm (e p) :=
    e.analyticAt_symm' hp (by simpa only [he] using ha) (by simpa only [he] using hL.symm)
  simpa only [he] using hi

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology

/-- At any actual point of the inverse chart, normal rescaling transports
polynomial ordinary multiplicity to the rescaled local analytic function.
The polynomial point in the hypothesis is the actual inverse image of `(u,s*w)`. -/
theorem polynomial_order_in_rescaled_inverse_chart
    (P : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (s : ℂ) (q : ComplexPlane) (m : ℕ)
    (he : AnalyticAt ℂ e.symm (analyticNormalScale s q))
    (hP : Nagata.AffineMultiplicity.orderAtLeast
      (fun i : Fin 2 => if i = 0 then (e.symm (analyticNormalScale s q)).1
        else (e.symm (analyticNormalScale s q)).2) m P) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      ((planePolynomialEval P ∘ e.symm) ∘ analyticNormalScale s) q m := by
  have h := polynomial_order_implies_analytic_order P (e.symm (analyticNormalScale s q)) m hP
  exact (h.comp he).comp (analyticNormalScale_analyticAt s q)

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28

/-- Algebraic partial derivatives agree with the complex Fréchet derivative. -/
theorem planePolynomialEval_hasFDerivAt (G : MvPolynomial (Fin 2) ℂ)
    (p : ComplexPlane) :
    HasFDerivAt (planePolynomialEval G) (polynomialGradient G p) p := by
  induction G using MvPolynomial.induction_on with
  | C a =>
      have hf : planePolynomialEval (MvPolynomial.C a) = fun _ : ComplexPlane => a := by
        funext z
        simp [planePolynomialEval]
      have hg : polynomialGradient (MvPolynomial.C a) p = 0 := by
        apply ContinuousLinearMap.ext
        intro z
        simp [polynomialGradient, planePolynomialEval]
      rw [hf, hg]
      exact hasFDerivAt_const (𝕜 := ℂ) a p
  | add P Q hP hQ =>
      have hf : planePolynomialEval (P + Q) = fun z => planePolynomialEval P z + planePolynomialEval Q z := by
        funext z
        simp [planePolynomialEval]
      have hg : polynomialGradient (P + Q) p = polynomialGradient P p + polynomialGradient Q p := by
        apply ContinuousLinearMap.ext
        intro z
        simp [polynomialGradient, planePolynomialEval]
        ring
      rw [hf, hg]
      exact hP.add hQ
  | mul_X P i hP =>
      fin_cases i
      · have hf : planePolynomialEval (P * MvPolynomial.X 0) = fun z => planePolynomialEval P z * z.1 := by
          funext z
          simp [planePolynomialEval]
        have hg : polynomialGradient (P * MvPolynomial.X 0) p =
            planePolynomialEval P p • ContinuousLinearMap.fst ℂ ℂ ℂ +
              p.1 • polynomialGradient P p := by
          apply ContinuousLinearMap.ext
          intro z
          simp [polynomialGradient, planePolynomialEval]
          ring
        change HasFDerivAt (planePolynomialEval (P * MvPolynomial.X (0 : Fin 2))) (polynomialGradient (P * MvPolynomial.X (0 : Fin 2)) p) p
        rw [hf, hg]
        exact hP.mul ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := p))
      · have hf : planePolynomialEval (P * MvPolynomial.X 1) = fun z => planePolynomialEval P z * z.2 := by
          funext z
          simp [planePolynomialEval]
        have hg : polynomialGradient (P * MvPolynomial.X 1) p =
            planePolynomialEval P p • ContinuousLinearMap.snd ℂ ℂ ℂ +
              p.2 • polynomialGradient P p := by
          apply ContinuousLinearMap.ext
          intro z
          simp [polynomialGradient, planePolynomialEval]
          ring
        change HasFDerivAt (planePolynomialEval (P * MvPolynomial.X (1 : Fin 2))) (polynomialGradient (P * MvPolynomial.X (1 : Fin 2)) p) p
        rw [hf, hg]
        exact hP.mul ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := p))

theorem polynomialNormalCoordinates_hasFDerivAt
    (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane) :
    HasFDerivAt (polynomialNormalCoordinates G)
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (polynomialGradient G p)) p :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt).prodMk
    (planePolynomialEval_hasFDerivAt G p)

/-- Exact Jacobian identity: det D(X,G) = ∂G/∂Y. -/
theorem polynomialNormalCoordinates_det
    (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane) :
    (fderiv ℂ (polynomialNormalCoordinates G) p).det =
      planePolynomialEval (MvPolynomial.pderiv 1 G) p := by
  rw [(polynomialNormalCoordinates_hasFDerivAt G p).fderiv]
  change LinearMap.det
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (polynomialGradient G p)).toLinearMap) = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ)]
  rw [Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, polynomialGradient,
    Module.Basis.coe_finTwoProd_repr]

/-- A nonzero actual normal partial derivative supplies the local analytic chart. -/
theorem exists_analytic_normal_chart_of_partial_ne_zero
    (G : MvPolynomial (Fin 2) ℂ) (p : ComplexPlane)
    (hpartial : planePolynomialEval (MvPolynomial.pderiv 1 G) p ≠ 0) :
    ∃ e : OpenPartialHomeomorph ComplexPlane ComplexPlane,
      (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G ∧
      p ∈ e.source ∧
      AnalyticAt ℂ e.symm (polynomialNormalCoordinates G p) := by
  apply exists_analytic_normal_chart G p
  rwa [polynomialNormalCoordinates_det]

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28

/-- The defining polynomial evaluated in genuine normal coordinates is exactly
that normal coordinate, as an identity throughout the chart target. -/
theorem inverse_normal_chart_equation
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (q : ComplexPlane) (hq : q ∈ e.target) : planePolynomialEval G (e.symm q) = q.2 := by
  have h := congrArg Prod.snd (e.right_inv hq)
  simpa only [he, polynomialNormalCoordinates] using h

/-- Exact defining-equation identity after the normal degeneration substitution. -/
theorem rescaled_inverse_normal_chart_equation
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (s : ℂ) (q : ComplexPlane) (hq : analyticNormalScale s q ∈ e.target) :
    planePolynomialEval G (e.symm (analyticNormalScale s q)) = s * q.2 :=
  inverse_normal_chart_equation G e he (analyticNormalScale s q) hq

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineRestriction
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.LineArrangement.eval_affineLineGraph _root_.OAI.Nagata.Workers.W24.planeNormalOnLine_coeff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Line restriction of homogeneous equations and arrangement products
-/

section

noncomputable section
namespace Nagata.Workers.W24
open Polynomial
open scoped BigOperators

/-- Distinct linear factors divide a polynomial which vanishes at all their
roots, over an arbitrary integral-domain coefficient ring. -/
theorem product_linear_factors_dvd_of_eval_zero {A ι : Type*} [CommRing A] [IsDomain A]
    (a : ι → A) (ha : Function.Injective a) (s : Finset ι) (R : A[X])
    (hzero : ∀ i ∈ s, R.eval (a i) = 0) :
    (∏ i ∈ s, (X - C (a i))) ∣ R := by
  classical
  induction s using Finset.induction_on generalizing R with
  | empty => simp
  | @insert i s hi ih =>
    have hroot : (X - C (a i)) ∣ R :=
      Polynomial.dvd_iff_isRoot.mpr (hzero i (Finset.mem_insert_self i s))
    obtain ⟨T, hRT⟩ := hroot
    have hTzero : ∀ j ∈ s, T.eval (a j) = 0 := by
      intro j hj
      have hz := hzero j (Finset.mem_insert_of_mem hj)
      rw [hRT, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hz
      have hne : a j - a i ≠ 0 := by
        apply sub_ne_zero.mpr
        intro heq
        exact hi (ha heq ▸ hj)
      exact (mul_eq_zero.mp hz).resolve_left hne
    obtain ⟨Q, hTQ⟩ := ih T hTzero
    refine ⟨Q, ?_⟩
    rw [Finset.prod_insert hi, hRT, hTQ, mul_assoc]

end Nagata.Workers.W24

end
end

section

/-! Domain-level product restriction bridge, applicable before projective
binary dehomogenization by taking A to be a polynomial ring in U and Z. -/
namespace Nagata.Workers.W24
open Polynomial
open scoped BigOperators

/-- A product of distinct monic graph equations divides precisely when every
component evaluation vanishes. -/
theorem linear_product_dvd_iff {A ι : Type*} [CommRing A] [IsDomain A] [Fintype ι]
    (a : ι → A) (ha : Function.Injective a) (R : A[X]) :
    (∏ i, (X - C (a i))) ∣ R ↔ ∀ i, R.eval (a i) = 0 := by
  classical
  constructor
  · intro h i
    exact Polynomial.dvd_iff_isRoot.mp
      ((Finset.dvd_prod_of_mem (fun i => X - C (a i)) (Finset.mem_univ i)).trans h)
  · intro h
    exact product_linear_factors_dvd_of_eval_zero a ha Finset.univ R (fun i _ => h i)

end Nagata.Workers.W24

end

section

/-!
Homogeneous restriction bridge for the reduced square arrangement, in genuine
ternary coordinates (U,Y,Z). This works before setting Z=1, so no saturation
or unproved projective-section assertion is hidden in noncancellation.
-/
noncomputable section
namespace Nagata.Workers.W24
open scoped BigOperators

private theorem finThreeCases_one {A : Type*} (a : A) (f : Fin 2 → A) :
    Fin.cases a f (1 : Fin 3) = f 0 := rfl

private theorem finThreeCases_two {A : Type*} (a : A) (f : Fin 2 → A) :
    Fin.cases a f (2 : Fin 3) = f 1 := rfl

theorem homogeneousLineGraph_homogeneous {K : Type*} [CommRing K] (i : ℕ) :
    (homogeneousLineGraph K i).IsHomogeneous 1 := by
  exact ((MvPolynomial.isHomogeneous_X K 1).C_mul ((i : K) ^ 2)).sub
    ((MvPolynomial.isHomogeneous_X K 0).C_mul (i : K))

/-- The polynomial-ring restriction agrees with the actual homogeneous coordinate map. -/
theorem homogeneousLineRestriction_eq_eval₂ {K : Type*} [CommRing K]
    (R : MvPolynomial (Fin 3) K) (i : ℕ) :
    homogeneousLineRestriction R i = MvPolynomial.eval₂ MvPolynomial.C
      (homogeneousLineSubstitution K i) R := by
  have h : (Polynomial.evalRingHom (homogeneousLineGraph K i)).comp
      (ternaryAsPolynomialInY K).toRingHom =
      MvPolynomial.eval₂Hom MvPolynomial.C (homogeneousLineSubstitution K i) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [ternaryAsPolynomialInY, MvPolynomial.renameEquiv_apply,
        MvPolynomial.finSuccEquiv_apply]
    · intro j
      fin_cases j <;>
        simp [ternaryAsPolynomialInY, homogeneousLineSubstitution,
          MvPolynomial.renameEquiv_apply, MvPolynomial.finSuccEquiv_apply,
          Equiv.swap_apply_def, finThreeCases_one, finThreeCases_two]
  exact congrArg (fun f : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 2) K => f R) h

/-- Restricting a homogeneous form to any component preserves its homogeneous degree. -/
theorem homogeneousLineRestriction_homogeneous {K : Type*} [CommRing K]
    (R : MvPolynomial (Fin 3) K) (i d : ℕ) (hR : R.IsHomogeneous d) :
    (homogeneousLineRestriction R i).IsHomogeneous d := by
  rw [homogeneousLineRestriction_eq_eval₂]
  have hcoords : ∀ j, (homogeneousLineSubstitution K i j).IsHomogeneous 1 := by
    intro j
    fin_cases j
    · exact MvPolynomial.isHomogeneous_X K 0
    · exact homogeneousLineGraph_homogeneous i
    · exact MvPolynomial.isHomogeneous_X K 1
  simpa only [one_mul] using hR.eval₂ MvPolynomial.C
    (homogeneousLineSubstitution K i) (fun r => MvPolynomial.isHomogeneous_C (Fin 2) r) hcoords

theorem homogeneousLineEquation_homogeneous {K : Type*} [CommRing K] (i : ℕ) :
    (homogeneousLineEquation K i).IsHomogeneous 1 := by
  exact (MvPolynomial.isHomogeneous_X K 1).sub
    (((MvPolynomial.isHomogeneous_X K 2).C_mul ((i : K) ^ 2)).sub
      ((MvPolynomial.isHomogeneous_X K 0).C_mul (i : K)))

theorem homogeneousLineUnion_homogeneous {K : Type*} [CommRing K] (k : ℕ) :
    (homogeneousLineUnion K k).IsHomogeneous k := by
  simpa only [homogeneousLineUnion, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
    using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin k => homogeneousLineEquation K i.val) (fun _ => 1)
      (fun i _ => homogeneousLineEquation_homogeneous i.val)

theorem homogeneousLineGraph_injective {K : Type*} [CommRing K] [CharZero K] :
    Function.Injective (homogeneousLineGraph K) := by
  intro i j h
  have he := congrArg (MvPolynomial.eval (fun v : Fin 2 => if v = 0 then (1 : K) else 0)) h
  simpa [homogeneousLineGraph] using he

/-- The actual line equation maps to the monic factor used by product restriction. -/
theorem ternaryAsPolynomialInY_line {K : Type*} [CommRing K] (i : ℕ) :
    ternaryAsPolynomialInY K (homogeneousLineEquation K i) =
      Polynomial.X - Polynomial.C (homogeneousLineGraph K i) := by
  simp [ternaryAsPolynomialInY, homogeneousLineEquation, homogeneousLineGraph,
    MvPolynomial.renameEquiv_apply, MvPolynomial.finSuccEquiv_apply,
    Equiv.swap_apply_def, finThreeCases_one, finThreeCases_two]

theorem ternaryAsPolynomialInY_union {K : Type*} [CommRing K] (k : ℕ) :
    ternaryAsPolynomialInY K (homogeneousLineUnion K k) =
      ∏ i : Fin k, (Polynomial.X - Polynomial.C (homogeneousLineGraph K i.val)) := by
  simp only [homogeneousLineUnion, map_prod, ternaryAsPolynomialInY_line]

/-- Genuine global component noncancellation, before affine dehomogenization. -/
theorem homogeneousUnion_dvd_iff_restrictions_zero {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (R : MvPolynomial (Fin 3) K) :
    homogeneousLineUnion K k ∣ R ↔ ∀ i : Fin k, homogeneousLineRestriction R i.val = 0 := by
  rw [← map_dvd_iff (ternaryAsPolynomialInY K), ternaryAsPolynomialInY_union]
  exact linear_product_dvd_iff (fun i : Fin k => homogeneousLineGraph K i.val)
    (homogeneousLineGraph_injective.comp Fin.val_injective) (ternaryAsPolynomialInY K R)

theorem exists_nonzero_homogeneousLineRestriction {K : Type*} [Field K] [CharZero K]
    (k : ℕ) (R : MvPolynomial (Fin 3) K) (hR : ¬ homogeneousLineUnion K k ∣ R) :
    ∃ i : Fin k, homogeneousLineRestriction R i.val ≠ 0 := by
  classical
  simpa only [not_forall] using mt (homogeneousUnion_dvd_iff_restrictions_zero k R).mpr hR

end Nagata.Workers.W24

end
end

section

/-! Connect global homogeneous restriction to the actual affine component map
used by the checked cycle obstruction. All coordinates are (U,Y,Z). -/
noncomputable section
namespace Nagata.Workers.W24

/-- Dehomogenizing the genuine binary component restriction is exactly the
literal substitution (U,Y,Z)=(U,i²-iU,1). -/
theorem binaryAffine_homogeneousLineRestriction
    (R : MvPolynomial (Fin 3) ℂ) (i : ℕ) :
    Nagata.W16.binaryAffine (homogeneousLineRestriction R i) =
      Nagata.W04.ReducibleSquare.lineRestriction (i : ℂ) R := by
  rw [homogeneousLineRestriction_eq_eval₂]
  let f : MvPolynomial (Fin 2) ℂ →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = 0 then Polynomial.X else 1)
  change f (MvPolynomial.eval₂Hom MvPolynomial.C (homogeneousLineSubstitution ℂ i) R) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hC : f.comp MvPolynomial.C = Polynomial.C := by
    ext c
    simp [f]
  have hcoords : (fun j => f (homogeneousLineSubstitution ℂ i j)) =
      Nagata.W04.ReducibleSquare.lineSubstitution (i : ℂ) := by
    funext j
    fin_cases j <;>
      simp [f, homogeneousLineSubstitution, homogeneousLineGraph,
        Nagata.W04.ReducibleSquare.lineSubstitution]
  rw [hC, hcoords]
  rfl

/-- Vanishing of one actual affine component restriction is equivalent to
vanishing of its binary homogeneous restriction for a fixed-degree form. -/
theorem affine_lineRestriction_eq_zero_iff
    (R : MvPolynomial (Fin 3) ℂ) (i d : ℕ) (hR : R.IsHomogeneous d) :
    Nagata.W04.ReducibleSquare.lineRestriction (i : ℂ) R = 0 ↔
      homogeneousLineRestriction R i = 0 := by
  rw [← binaryAffine_homogeneousLineRestriction]
  constructor
  · exact Nagata.W16.binaryAffine_eq_zero_imp
      (homogeneousLineRestriction_homogeneous R i d hR)
  · intro hz
    rw [hz]
    simp [Nagata.W16.binaryAffine]

/-- Nonzero residue modulo the homogeneous union supplies a nonzero actual
affine line restriction. Fixed-degree dehomogenization supplies the needed
bridge rather than an unproved saturation assertion. -/
theorem exists_nonzero_affine_lineRestriction
    (k d : ℕ) (R : MvPolynomial (Fin 3) ℂ) (hR : R.IsHomogeneous d)
    (hnotdvd : ¬ homogeneousLineUnion ℂ k ∣ R) :
    ∃ i : Fin k, Nagata.W04.ReducibleSquare.lineRestriction (i.val : ℂ) R ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_nonzero_homogeneousLineRestriction k R hnotdvd
  refine ⟨i, ?_⟩
  rw [← binaryAffine_homogeneousLineRestriction]
  exact Nagata.W16.binaryAffine_ne_zero
    (homogeneousLineRestriction_homogeneous R i.val d hR) hi

end Nagata.Workers.W24

end
end

section

/-! Actual equation compatibility between homogeneous, affine, and nested rings. -/
namespace Nagata.Workers.W24

theorem bivariateToNested_directChart_line (i : ℕ) :
    Nagata.W18.bivariateToNested (Nagata.W27.directChartHom 2 (homogeneousLineEquation ℂ i)) =
      Polynomial.X - Polynomial.C (affineLineGraph ℂ i) := by
  simp [Nagata.W27.directChartHom, homogeneousLineEquation,
    Fin.insertNth_apply_below (show (0 : Fin 3) < 2 from by decide),
    Fin.insertNth_apply_below (show (1 : Fin 3) < 2 from by decide),
    Nagata.W18.bivariateToNested, affineLineGraph]

theorem bivariateToNested_directChart_union (k : ℕ) :
    Nagata.W18.bivariateToNested (Nagata.W27.directChartHom 2 (homogeneousLineUnion ℂ k)) =
      lineUnionEquation ℂ k := by
  simp only [homogeneousLineUnion, map_prod, bivariateToNested_directChart_line,
    lineUnionEquation]

theorem directChart_union_eq_nestedToBivariate (k : ℕ) :
    Nagata.W27.directChartHom 2 (homogeneousLineUnion ℂ k) =
      Nagata.W18.nestedToBivariate (lineUnionEquation ℂ k) := by
  have h := congrArg (Nagata.W18.nestedToBivariate (K := ℂ))
    (bivariateToNested_directChart_union k)
  have hinv := RingHom.congr_fun
    (Nagata.W18.nestedToBivariate_comp_bivariateToNested (K := ℂ))
    (Nagata.W27.directChartHom 2 (homogeneousLineUnion ℂ k))
  simp only [RingHom.comp_apply, RingHom.id_apply] at hinv
  change Nagata.W18.nestedToBivariate
    (Nagata.W18.bivariateToNested (Nagata.W27.directChartHom 2 (homogeneousLineUnion ℂ k))) = _ at h
  rw [hinv] at h
  exact h

end Nagata.Workers.W24

end

section

/-! Exact coordinate compatibility needed by the local analytic normal chart. -/
namespace Nagata.Workers.W24
open MvPolynomial

/-- Evaluation of the actual Z=1 dehomogenization is normalized ternary evaluation. -/
theorem planePolynomialEval_directChart (R : MvPolynomial (Fin 3) ℂ) (u y : ℂ) :
    Nagata.Workers.W28.planePolynomialEval (Nagata.W27.directChartHom 2 R) (u, y) =
      MvPolynomial.eval ![u, y, 1] R := by
  have h : (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then u else y)).comp
      (Nagata.W27.directChartHom 2) = MvPolynomial.eval ![u, y, 1] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [Nagata.W27.directChartHom]
    · intro j
      fin_cases j <;>
        simp [Nagata.W27.directChartHom,
          Fin.insertNth_apply_below (show (0 : Fin 3) < 2 from by decide),
          Fin.insertNth_apply_below (show (1 : Fin 3) < 2 from by decide)]
  exact RingHom.congr_fun h R

/-- The analytic-chart plane polynomial on the selected graph is the exact
univariate line restriction used in the square obstruction. -/
theorem planePolynomialEval_directChart_on_line
    (R : MvPolynomial (Fin 3) ℂ) (i u : ℂ) :
    Nagata.Workers.W28.planePolynomialEval (Nagata.W27.directChartHom 2 R)
      (u, i ^ 2 - i * u) =
        (Nagata.W04.ReducibleSquare.lineRestriction i R).eval u := by
  rw [planePolynomialEval_directChart, Nagata.W04.ReducibleSquare.lineRestriction_eval]

end Nagata.Workers.W24

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineSmoothness
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Smooth points and gradients of line arrangements
-/

section

/-!
# Partial-derivative certificates at the explicit line-arrangement marks

The ambient ring is the genuine iterated polynomial ring K[U][Y].
The Y-partial derivative is the ordinary derivative in the outer variable.
We prove its evaluation is a product of nonzero other-component factors.
This gives an explicit hypersurface nonsingularity certificate, without an
assumed smoothness predicate or an asserted geometric bridge.
-/
noncomputable section
namespace Nagata.W06.LineArrangement
open Polynomial
open scoped BigOperators

/-- Product-rule identity at a chosen root, valid before any nonvanishing assumption. -/
theorem derivative_prod_eval₂_root {A B ι : Type*} [CommRing A] [CommRing B]
    [Fintype ι] [DecidableEq ι] (f : A →+* B) (a : ι → A) (i : ι) :
    (∏ j : ι, (X - C (a j))).derivative.eval₂ f (f (a i)) =
      ∏ j ∈ Finset.univ.erase i, (f (a i) - f (a j)) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (X - C (a j))) (Finset.mem_univ i)]
  simp only [derivative_mul, derivative_X_sub_C, eval₂_add, eval₂_mul,
    eval₂_sub, eval₂_X, eval₂_C, sub_self, zero_mul, one_mul,
    add_zero, eval₂_finsetProd]

variable {K : Type*} [Field K]

/-- The actual reduced curve equation evaluates to the product of its line equations. -/
theorem planeEval_lineUnion (k : ℕ) (U Y : K) :
    planeEval (Nagata.Workers.W24.lineUnionEquation K k) U Y =
      ∏ i : Fin k, lineValue i.val U Y := by
  unfold planeEval Nagata.Workers.W24.lineUnionEquation
  rw [eval₂_finsetProd]
  apply Finset.prod_congr rfl
  intro i hi
  rw [eval₂_sub, eval₂_X, eval₂_C]
  change Y - (Nagata.Workers.W24.affineLineGraph K i.val).eval U = lineValue i.val U Y
  rw [eval_affineLineGraph]
  rfl

/-- Each of the displayed marked points lies on the actual reduced curve equation. -/
theorem lineUnion_zero_at_mark (k : ℕ) (i s : Fin k) :
    planeEval (Nagata.Workers.W24.lineUnionEquation K k)
      (markedPoint K k i s).1 (markedPoint K k i s).2 = 0 := by
  rw [planeEval_lineUnion]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (markedPoint_on_line k i s)

variable [CharZero K]

/-- At any negative-U point on component i, the Y-partial derivative of the entire
line union is nonzero. All the other line factors are nonzero there. -/
theorem partialY_lineUnion_negative_mark (k : ℕ) (i : Fin k) (v : ℕ) (hv : 0 < v) :
    planeEval (Nagata.Workers.W24.lineUnionEquation K k).derivative
      (-(v : K)) (graphValue i.val (-(v : K))) ≠ 0 := by
  have hgraph : Polynomial.evalRingHom (-(v : K))
      (Nagata.Workers.W24.affineLineGraph K i.val) = graphValue i.val (-(v : K)) := by
    exact eval_affineLineGraph i.val _
  unfold planeEval Nagata.Workers.W24.lineUnionEquation
  rw [← hgraph]
  rw [derivative_prod_eval₂_root (Polynomial.evalRingHom (-(v : K)))
    (fun j : Fin k => Nagata.Workers.W24.affineLineGraph K j.val) i]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hij : i.val ≠ j.val := by
    intro h
    exact (Finset.mem_erase.mp hj).1 (Fin.ext h).symm
  change (Nagata.Workers.W24.affineLineGraph K i.val).eval (-(v : K)) -
    (Nagata.Workers.W24.affineLineGraph K j.val).eval (-(v : K)) ≠ 0
  rw [eval_affineLineGraph, eval_affineLineGraph]
  exact negative_mark_avoids_other_line (K := K) i.val j.val v hij hv

/-- The concrete nonzero Y-partial derivative at every one of the k² marks. -/
theorem partialY_lineUnion_at_mark (k : ℕ) (i s : Fin k) :
    planeEval (Nagata.Workers.W24.lineUnionEquation K k).derivative
      (markedPoint K k i s).1 (markedPoint K k i s).2 ≠ 0 := by
  exact partialY_lineUnion_negative_mark k i (markedCoordinate k i.val s)
    (markedCoordinate_pos k i.val s)

/-- A genuine equation/derivative nonsingularity certificate for all marked points. -/
theorem markedPoint_nonsingular_certificate (k : ℕ) (i s : Fin k) :
    planeEval (Nagata.Workers.W24.lineUnionEquation K k)
        (markedPoint K k i s).1 (markedPoint K k i s).2 = 0 ∧
      planeEval (Nagata.Workers.W24.lineUnionEquation K k).derivative
        (markedPoint K k i s).1 (markedPoint K k i s).2 ≠ 0 :=
  ⟨lineUnion_zero_at_mark k i s, partialY_lineUnion_at_mark k i s⟩

end Nagata.W06.LineArrangement

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MarkedPoints
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Choice of nine distinct marked parameters avoiding integral displacements
-/

section

/-!
# Delta selection with a finite forbidden set
-/
namespace Nagata.W06

/-- Every nonempty real interval contains a point outside any given finite set. -/
theorem exists_between_avoiding_finite {a b : ℝ} (hab : a < b)
    {F : Set ℝ} (hF : F.Finite) : ∃ x, a < x ∧ x < b ∧ x ∉ F := by
  induction F, hF using Set.Finite.induction_on generalizing a b with
  | empty =>
    obtain ⟨x, hax, hxb⟩ := exists_between hab
    exact ⟨x, hax, hxb, by simp⟩
  | @insert c F hc hF ih =>
    obtain ⟨x, hax, hxb, hxF⟩ := ih hab
    by_cases hxc : x = c
    · obtain ⟨y, hxy, hyb, hyF⟩ := ih hxb
      refine ⟨y, lt_trans hax hxy, hyb, ?_⟩
      intro hy
      rcases Set.mem_insert_iff.mp hy with hyc | hyF'
      · linarith
      · exact hyF hyF'
    · refine ⟨x, hax, hxb, ?_⟩
      intro hx
      rcases Set.mem_insert_iff.mp hx with hxc' | hxF'
      · exact hxc hxc'
      · exact hxF hxF' 

/-- The manuscript's strict delta slack survives deletion of a finite set. -/
theorem exists_delta_avoiding_finite {ρ B : ℝ} (hρ : 0 < ρ) (hB : ρ < B)
    {F : Set ℝ} (hF : F.Finite) :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ < 1 / 2 ∧ ρ + Δ * ρ / 9 < B ∧ Δ ∉ F := by
  have hbound : 0 < min (1 / 2 : ℝ) (9 * (B - ρ) / ρ) := by
    apply lt_min
    · norm_num
    · exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hB)) hρ
  obtain ⟨Δ, hΔ, hupper, havoid⟩ := exists_between_avoiding_finite hbound hF
  have hhalf : Δ < 1 / 2 := lt_of_lt_of_le hupper (min_le_left _ _)
  have hquot : Δ < 9 * (B - ρ) / ρ := lt_of_lt_of_le hupper (min_le_right _ _)
  have hprod : Δ * ρ < 9 * (B - ρ) := (lt_div_iff₀ hρ).mp hquot
  exact ⟨Δ, hΔ, hhalf, by linarith, havoid⟩

end Nagata.W06

end

section

/-!
# Explicit nine marked parameters
-/

namespace Nagata.W06

theorem nineDisplacement_pos {Δ : ℝ} (hΔ : 0 < Δ) (i : Fin 9) :
    0 < nineDisplacement Δ i := by
  have hi : 0 < (i.val : ℝ) + 1 := by exact_mod_cast Nat.zero_lt_succ i.val
  exact div_pos (mul_pos hΔ hi) (by norm_num)

theorem nineDisplacement_lt {Δ : ℝ} (hΔ : 0 < Δ) (i : Fin 9) :
    nineDisplacement Δ i < Δ := by
  have hi : (i.val : ℝ) + 1 ≤ 9 := by exact_mod_cast (Nat.succ_le_of_lt i.isLt)
  have hp := mul_nonneg (le_of_lt hΔ) (show 0 ≤ 9 - ((i.val : ℝ) + 1) by linarith)
  dsimp [nineDisplacement]
  nlinarith

theorem nineDisplacement_injective {Δ : ℝ} (hΔ : 0 < Δ) :
    Function.Injective (nineDisplacement Δ) := by
  intro i j hij
  dsimp [nineDisplacement] at hij
  have hmul : Δ * ((i.val : ℝ) + 1) = Δ * ((j.val : ℝ) + 1) := by linarith
  have hval := mul_left_cancel₀ (ne_of_gt hΔ) hmul
  apply Fin.ext
  exact_mod_cast (show (i.val : ℝ) = (j.val : ℝ) by linarith)

theorem sum_nineDisplacement (Δ : ℝ) :
    ∑ i : Fin 9, nineDisplacement Δ i = Δ := by
  norm_num [Fin.sum_univ_succ, nineDisplacement]
  ring

theorem markedExponent_pos {Δ : ℝ} (hΔ : 0 < Δ) (hhalf : Δ < 1 / 2)
    (i : Fin 9) : 0 < markedExponent Δ i := by
  have h := nineDisplacement_lt hΔ i
  dsimp [markedExponent]
  linarith

theorem markedExponent_lt_half {Δ : ℝ} (hΔ : 0 < Δ) (i : Fin 9) :
    markedExponent Δ i < 1 / 2 := by
  have h := nineDisplacement_pos hΔ i
  dsimp [markedExponent]
  linarith

theorem markedExponent_injective {Δ : ℝ} (hΔ : 0 < Δ) :
    Function.Injective (markedExponent Δ) := by
  intro i j hij
  apply nineDisplacement_injective hΔ
  dsimp [markedExponent] at hij
  linarith

theorem sum_markedExponent_displacement (Δ : ℝ) :
    ∑ i : Fin 9, (1 / 2 - markedExponent Δ i) = Δ := by
  simpa only [markedExponent, sub_sub_cancel] using sum_nineDisplacement Δ

/-- The complete real-parameter existence assertion of `marked-parameters`. -/
theorem exists_marked_parameters {Δ : ℝ} (hΔ : 0 < Δ) (hhalf : Δ < 1 / 2) :
    ∃ x : Fin 9 → ℝ, Function.Injective x ∧
      (∀ i, 0 < x i ∧ x i < 1 / 2) ∧
      ∑ i : Fin 9, (1 / 2 - x i) = Δ := by
  refine ⟨markedExponent Δ, markedExponent_injective hΔ, ?_,
    sum_markedExponent_displacement Δ⟩
  intro i
  exact ⟨markedExponent_pos hΔ hhalf i, markedExponent_lt_half hΔ i⟩

end Nagata.W06

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_TorusConfigurations
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Distinct embedded torus configurations and affine avoidance; Nonintegral differences of normalized marked parameters
-/

section

/-!
# Avoiding integral values of finitely many nonconstant affine functions
-/
namespace Nagata.W06

/-- Integer preimages of a nonconstant real affine map in a bounded interval are finite. -/
theorem finite_affine_integer_preimages (a b R : ℝ) (ha : a ≠ 0) :
    {x : ℝ | |x| ≤ R ∧ ∃ k : ℤ, a * x + b = k}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|a| * R + |b|)
  have hfin : ((fun k : ℤ => ((k : ℝ) - b) / a) ''
      Set.Icc (-(N : ℤ)) (N : ℤ)).Finite :=
    (Set.finite_Icc _ _).image _
  apply hfin.subset
  intro x hx
  obtain ⟨hRx, k, hk⟩ := hx
  have hbound : |(k : ℝ)| < (N : ℝ) := by
    calc
      |(k : ℝ)| = |a * x + b| := congrArg abs hk.symm
      _ ≤ |a * x| + |b| := abs_add_le _ _
      _ = |a| * |x| + |b| := by rw [abs_mul]
      _ ≤ |a| * R + |b| := add_le_add (mul_le_mul_of_nonneg_left hRx (abs_nonneg a)) le_rfl
      _ < N := hN
  have hb := abs_le.mp (le_of_lt hbound)
  have hklo : -(N : ℤ) ≤ k := by exact_mod_cast hb.1
  have hkhi : k ≤ (N : ℤ) := by exact_mod_cast hb.2
  refine ⟨k, ⟨hklo, hkhi⟩, ?_⟩
  apply (div_eq_iff ha).mpr
  linarith

/-- Simultaneous delta choice, with no additional finiteness hypothesis. -/
theorem exists_delta_avoiding_affine_integers {ι : Type*} [Finite ι]
    (a b : ι → ℝ) (ha : ∀ i, a i ≠ 0)
    {ρ B : ℝ} (hρ : 0 < ρ) (hB : ρ < B) :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ < 1 / 2 ∧ ρ + Δ * ρ / 9 < B ∧
      ∀ i (k : ℤ), a i * Δ + b i ≠ k := by
  let F : ι → Set ℝ := fun i => {x | |x| ≤ 1 ∧ ∃ k : ℤ, a i * x + b i = k}
  have hF : (⋃ i, F i).Finite := Set.finite_iUnion fun i =>
    finite_affine_integer_preimages (a i) (b i) 1 (ha i)
  obtain ⟨Δ, hΔ, hhalf, hslack, havoid⟩ := exists_delta_avoiding_finite hρ hB hF
  refine ⟨Δ, hΔ, hhalf, hslack, ?_⟩
  intro i k hk
  apply havoid
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_, k, hk⟩
  rw [abs_of_pos hΔ]
  linarith

end Nagata.W06

end

section

namespace Nagata.W06

/-- The simultaneous nonintegrality requirements in the source, together with delta slack.
The relation `h = 3*(d-3*m)` and positivity of `d-3*j` are retained explicitly. -/
theorem exists_source_nonintegral_delta {m u₀ : ℕ} {h d ρ ρstar B : ℝ}
    (hh : 0 < h) (hdegree : h = 3 * (d - 3 * (m : ℝ)))
    (hρ : 0 < ρ) (hB : ρ < B) :
    ∃ Δ : ℝ, 0 < Δ ∧ Δ < 1 / 2 ∧ ρ + Δ * ρ / 9 < B ∧
      (∀ (j : Fin (m + 1)) (k : ℤ),
        h / 9 * (ρstar - Δ) + ((m : ℝ) - (j.val : ℝ)) * ρstar ≠ k) ∧
      (∀ (j : Fin (u₀ + 1)), m < j.val → 0 < d - 3 * (j.val : ℝ) →
        ∀ k : ℤ, (h - 9 * ((j.val : ℝ) - (m : ℝ))) / 9 * (ρstar - Δ) ≠ k) := by
  classical
  let J := {j : Fin (u₀ + 1) // m < j.val ∧ 0 < d - 3 * (j.val : ℝ)}
  let : Fintype J := inferInstance
  let a : Fin (m + 1) ⊕ J → ℝ := Sum.elim
    (fun _ => -(h / 9))
    (fun j => -((h - 9 * ((j.val.val : ℝ) - (m : ℝ))) / 9))
  let b : Fin (m + 1) ⊕ J → ℝ := Sum.elim
    (fun j => h / 9 * ρstar + ((m : ℝ) - (j.val : ℝ)) * ρstar)
    (fun j => (h - 9 * ((j.val.val : ℝ) - (m : ℝ))) / 9 * ρstar)
  have ha : ∀ i, a i ≠ 0 := by
    intro i
    cases i with
    | inl j =>
      dsimp [a]
      exact neg_ne_zero.mpr (div_ne_zero (ne_of_gt hh) (by norm_num))
    | inr j =>
      have hj := j.property.2
      have hnum : 0 < h - 9 * ((j.val.val : ℝ) - (m : ℝ)) := by linarith
      dsimp [a]
      exact neg_ne_zero.mpr (div_ne_zero (ne_of_gt hnum) (by norm_num))
  obtain ⟨Δ, hΔ, hhalf, hslack, hall⟩ :=
    exists_delta_avoiding_affine_integers a b ha hρ hB
  refine ⟨Δ, hΔ, hhalf, hslack, ?_, ?_⟩
  · intro j k hk
    apply hall (Sum.inl j) k
    dsimp [a, b]
    calc
      -(h / 9) * Δ + (h / 9 * ρstar + ((m : ℝ) - (j.val : ℝ)) * ρstar) =
          h / 9 * (ρstar - Δ) + ((m : ℝ) - (j.val : ℝ)) * ρstar := by ring
      _ = k := hk
  · intro j hjm hjd k hk
    apply hall (Sum.inr ⟨j, hjm, hjd⟩) k
    dsimp [a, b]
    calc
      -((h - 9 * ((j.val : ℝ) - (m : ℝ))) / 9) * Δ +
          (h - 9 * ((j.val : ℝ) - (m : ℝ))) / 9 * ρstar =
          (h - 9 * ((j.val : ℝ) - (m : ℝ))) / 9 * (ρstar - Δ) := by ring
      _ = k := hk

end Nagata.W06

end

section

/-!
# Arbitrarily many additional smooth points on component zero

This closes the finite-configuration extension needed to apply the triangle
construction for every r≥10, not just r=10. The extra points have U=−(k+2+t).
-/
noncomputable section
namespace Nagata.W06.LineArrangement

variable {K : Type*} [Field K] [CharZero K]

theorem extraPoint_injective (k : ℕ) : Function.Injective (extraPoint K k) := by
  intro t u h
  have hn : k + 2 + t = k + 2 + u := Nat.cast_injective (neg_injective (congrArg Prod.fst h))
  exact Nat.add_left_cancel hn

theorem extraPoint_ne_mark (k t : ℕ) (i s : Fin k) :
    extraPoint K k t ≠ markedPoint K k i s := by
  intro h
  have hn : k + 2 + t = markedCoordinate k i.val s :=
    Nat.cast_injective (neg_injective (congrArg Prod.fst h))
  have hb := markedCoordinate_le_succ k i.val s
  omega

omit [CharZero K] in
theorem extraPoint_on_zero (k t : ℕ) :
    lineValue 0 (extraPoint K k t).1 (extraPoint K k t).2 = 0 := by
  simp [extraPoint, lineValue, graphValue]

/-- Every extra point has a concrete nonzero Y-partial derivative. -/
theorem extraPoint_nonsingular_certificate (k : ℕ) (hk : 0 < k) (t : ℕ) :
    planeEval (Nagata.Workers.W24.lineUnionEquation K k)
        (extraPoint K k t).1 (extraPoint K k t).2 = 0 ∧
      planeEval (Nagata.Workers.W24.lineUnionEquation K k).derivative
        (extraPoint K k t).1 (extraPoint K k t).2 ≠ 0 := by
  constructor
  · rw [planeEval_lineUnion]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) (extraPoint_on_zero k t)
  · simpa [extraPoint, graphValue] using
      partialY_lineUnion_negative_mark (K := K) k ⟨0, hk⟩ (k + 2 + t) (by omega)

theorem mixedPoint_injective (k n : ℕ) : Function.Injective (mixedPoint K k n) := by
  intro x y h
  cases x with
  | inl p =>
    cases y with
    | inl q => exact congrArg Sum.inl (markedPoint_injective k h)
    | inr t => exact False.elim (extraPoint_ne_mark k t.val p.1 p.2 h.symm)
  | inr t =>
    cases y with
    | inl p => exact False.elim (extraPoint_ne_mark k t.val p.1 p.2 h)
    | inr u => exact congrArg Sum.inr (Fin.ext (extraPoint_injective k h))

end Nagata.W06.LineArrangement

end
end

section

/-!
# The actual ordered projective configurations underlying the line marks
-/
noncomputable section
namespace Nagata.W06.LineArrangement
open Nagata.ProjectiveGeometry

theorem orderedAffinePoint_injective (k n : ℕ) : Function.Injective (orderedAffinePoint k n) :=
  (mixedPoint_injective k n).comp (configurationIndexEquiv k n).symm.injective

/-- Every ordered point retains the verified affine equation and derivative certificate. -/
theorem orderedAffinePoint_nonsingular (k : ℕ) (hk : 0 < k) (n : ℕ)
    (t : Fin (k * k + n)) :
    planeEval (Nagata.Workers.W24.lineUnionEquation ℂ k)
        (orderedAffinePoint k n t).1 (orderedAffinePoint k n t).2 = 0 ∧
      planeEval (Nagata.Workers.W24.lineUnionEquation ℂ k).derivative
        (orderedAffinePoint k n t).1 (orderedAffinePoint k n t).2 ≠ 0 := by
  unfold orderedAffinePoint
  cases h : (configurationIndexEquiv k n).symm t with
  | inl p => exact markedPoint_nonsingular_certificate k p.1 p.2
  | inr s => exact extraPoint_nonsingular_certificate k hk s.val

end Nagata.W06.LineArrangement

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Parameters
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Real and integral parameter choices and scaling
-/

section

namespace Nagata.Workers.W05

/-- Equation (rho): the boundary parameter satisfies the quadratic identity. -/
theorem rhoStar_identity (r : ℝ) (hr : 0 ≤ r) :
    2 * (3 * (Real.sqrt r - 3)) + (3 * (Real.sqrt r - 3)) ^ 2 / 9 = r - 9 := by
  have hs := Real.sq_sqrt hr
  nlinarith

/-- The inequalities preceding equation (rho), with positive multiplicity. -/
theorem rho_bounds (r d m : ℝ) (_hm : 0 < m)
    (hlow : 3 < d / m) (hupp : d / m < Real.sqrt r) :
    0 < 3 * (d / m - 3) ∧
      3 * (d / m - 3) < 3 * (Real.sqrt r - 3) ∧
      0 < 3 * (Real.sqrt r - 3) := by
  constructor
  · linarith
  constructor <;> linarith

/-- Equation (lambda), proved using an explicit open interval for lambda. -/
theorem exists_contraction (rho a : ℝ) (hrho : 0 ≤ rho) (hgap : rho < a) :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ rho < lam * a - 9 * (1 - lam) := by
  have hden : 0 < a + 9 := by linarith
  have hfracpos : 0 < (rho + 9) / (a + 9) := div_pos (by linarith) hden
  have hfrac : (rho + 9) / (a + 9) < 1 :=
    (div_lt_one hden).2 (by linarith)
  obtain ⟨lam, hlow, hupp⟩ := exists_between hfrac
  refine ⟨lam, lt_trans hfracpos hlow, hupp, ?_⟩
  have hprod := (div_lt_iff₀ hden).1 hlow
  nlinarith

/-- Equation (scaling): a common positive integral multiple supplies the slack. -/
theorem exists_positive_scaling (q lam m : ℝ)
    (hq : 0 < q) (hlam : lam < 1) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ 1 ≤ q * (1 - lam) * ((n : ℝ) * m) := by
  have hc : 0 < q * (1 - lam) * m := mul_pos (mul_pos hq (by linarith)) hm
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (q * (1 - lam) * m))
  have hnreal : 0 < (n : ℝ) := lt_trans (div_pos zero_lt_one hc) hn
  have hprod := (div_lt_iff₀ hc).1 hn
  refine ⟨n, by exact_mod_cast hnreal, ?_⟩
  nlinarith [hprod]

/-- Common scaling leaves d/m, hence rho, unchanged. -/
theorem ratio_scale (d m : ℝ) (n : ℕ) (hn : 0 < n) :
    ((n : ℝ) * d) / ((n : ℝ) * m) = d / m := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  exact mul_div_mul_left d m hn'

/-- The integer degree h agrees with m rho after viewing the data as reals. -/
theorem degree_eq_mul_rho (d m : ℝ) (hm : 0 < m) :
    3 * (d - 3 * m) = m * (3 * (d / m - 3)) := by
  field_simp [ne_of_gt hm]

/-- Positivity of the number of nonzero displacements. -/
theorem q_pos (r : ℝ) (hr : 10 ≤ r) : 0 < r - 9 := by linarith

end Nagata.Workers.W05

end

section

/-! Integer/floor and coefficient-index counts. These count formal coefficient
indices, not holomorphic sections; equality with section dimensions requires
the separate theta-basis theorem. -/
namespace Nagata.Workers.W05
open Nagata.FiniteExponents

theorem natural_integer_floor (D : ℕ) : ((D / 3 : ℕ) : ℤ) = (D : ℤ) / 3 := by
  exact Int.natCast_ediv D 3

/-- The finite natural coefficient index type enumerates the exact integer range. -/
theorem coefficient_index_iff (D : ℕ) (j : ℤ) :
    0 ≤ j ∧ j ≤ (D : ℤ) / 3 ↔
      ∃ i : Fin (D / 3 + 1), (i.val : ℤ) = j := by
  rw [← natural_integer_floor]
  constructor
  · rintro ⟨hj0, hjD⟩
    have hjnat : j.toNat ≤ D / 3 := by omega
    exact ⟨⟨j.toNat, by omega⟩, Int.toNat_of_nonneg hj0⟩
  · rintro ⟨i, rfl⟩
    have hi := i.isLt
    omega

end Nagata.Workers.W05

end

section

/-! Joint numerical existence in §2. All section-space and geometric bridges remain
separate. In particular the theorem makes no claim about universal systems. -/
namespace Nagata.Workers.W05

/-- Simultaneously choose the contraction, integral scaling, nonintegral delta,
and nine marked real exponents required before the elliptic construction. -/
theorem exists_numeric_choices (r d m : ℕ) (hr : 10 ≤ r) (hm : 0 < m)
    (hlow : 3 < (d : ℝ) / (m : ℝ))
    (hupp : (d : ℝ) / (m : ℝ) < Real.sqrt (r : ℝ)) :
    ∃ (n : ℕ) (lam Δ : ℝ) (x : Fin 9 → ℝ),
      0 < n ∧ 0 < lam ∧ lam < 1 ∧
      1 ≤ ((r : ℝ) - 9) * (1 - lam) * ((n * m : ℕ) : ℝ) ∧
      0 < Δ ∧ Δ < 1 / 2 ∧
      (3 * ((d : ℝ) / (m : ℝ) - 3)) +
          Δ * (3 * ((d : ℝ) / (m : ℝ) - 3)) / 9 <
        lam * (3 * (Real.sqrt (r : ℝ) - 3)) - 9 * (1 - lam) ∧
      Function.Injective x ∧ (∀ i, 0 < x i ∧ x i < 1 / 2) ∧
      (∑ i : Fin 9, (1 / 2 - x i)) = Δ ∧
      (∀ (j : Fin (n * m + 1)) (k : ℤ),
        (3 * (((n * d : ℕ) : ℝ) - 3 * ((n * m : ℕ) : ℝ))) / 9 *
          (3 * (Real.sqrt (r : ℝ) - 3) - Δ) +
          (((n * m : ℕ) : ℝ) - (j.val : ℝ)) *
            (3 * (Real.sqrt (r : ℝ) - 3)) ≠ k) ∧
      (∀ (j : Fin (n * d / 3 + 1)), n * m < j.val →
        0 < ((n * d : ℕ) : ℝ) - 3 * (j.val : ℝ) → ∀ k : ℤ,
        ((3 * (((n * d : ℕ) : ℝ) - 3 * ((n * m : ℕ) : ℝ))) -
          9 * ((j.val : ℝ) - ((n * m : ℕ) : ℝ))) / 9 *
            (3 * (Real.sqrt (r : ℝ) - 3) - Δ) ≠ k) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hrR : (10 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  obtain ⟨hρ, hρa, _⟩ := rho_bounds (r : ℝ) (d : ℝ) (m : ℝ) hmR hlow hupp
  obtain ⟨lam, hlam0, hlam1, hgap⟩ :=
    exists_contraction _ _ (le_of_lt hρ) hρa
  obtain ⟨n, hn, hscale⟩ :=
    exists_positive_scaling ((r : ℝ) - 9) lam (m : ℝ) (q_pos _ hrR) hlam1 hmR
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < (d : ℝ) - 3 * (m : ℝ) := by
    have hprod := (lt_div_iff₀ hmR).mp hlow
    linarith
  have hscaled : 0 < 3 * (((n * d : ℕ) : ℝ) - 3 * ((n * m : ℕ) : ℝ)) := by
    push_cast
    nlinarith [mul_pos hnR hd]
  obtain ⟨Δ, hΔ, hhalf, hslack, hnonint1, hnonint2⟩ :=
    Nagata.W06.exists_source_nonintegral_delta
      (m := n * m) (u₀ := n * d / 3)
      (d := ((n * d : ℕ) : ℝ))
      (ρstar := 3 * (Real.sqrt (r : ℝ) - 3))
      hscaled rfl hρ hgap
  obtain ⟨x, hxinj, hxbounds, hxsum⟩ := Nagata.W06.exists_marked_parameters hΔ hhalf
  refine ⟨n, lam, Δ, x, hn, hlam0, hlam1, ?_, hΔ, hhalf, hslack,
    hxinj, hxbounds, hxsum, hnonint1, hnonint2⟩
  simpa only [Nat.cast_mul] using hscale

end Nagata.Workers.W05

end

section

namespace Nagata.Workers.W05
open Nagata.FiniteExponents

theorem firstLower_nonintegral_of_fin (D M : ℕ) (a Δ : ℝ)
    (h : ∀ (i : Fin (M + 1)) (k : ℤ),
      (3 * ((D : ℝ) - 3 * M)) / 9 * (a - Δ) +
        ((M : ℝ) - (i.val : ℝ)) * a ≠ k)
    (j : ℤ) (hj0 : 0 ≤ j) (hjM : j ≤ M) :
    firstLower (D : ℤ) (M : ℤ) j a Δ ∉ Set.range (Int.cast : ℤ → ℝ) := by
  let i : Fin (M + 1) := ⟨j.toNat, by omega⟩
  have hi : (i.val : ℝ) = (j : ℝ) := by
    dsimp [i]
    exact_mod_cast Int.toNat_of_nonneg hj0
  rintro ⟨k, hk⟩
  apply h i k
  rw [hi]
  simpa [firstLower, commonDegree] using hk.symm

theorem secondLower_nonintegral_of_fin (D M : ℕ) (a Δ : ℝ)
    (h : ∀ (i : Fin (D / 3 + 1)), M < i.val →
      0 < (D : ℝ) - 3 * (i.val : ℝ) → ∀ k : ℤ,
      ((3 * ((D : ℝ) - 3 * M)) - 9 * ((i.val : ℝ) - (M : ℝ))) / 9 *
        (a - Δ) ≠ k)
    (j : ℤ) (hjM : (M : ℤ) < j) (hjD : j ≤ (D : ℤ) / 3)
    (hjpos : 0 < (D : ℤ) - 3 * j) :
    secondLower (D : ℤ) j a Δ ∉ Set.range (Int.cast : ℤ → ℝ) := by
  have hj0 : 0 ≤ j := by omega
  obtain ⟨i, hi⟩ := (coefficient_index_iff D j).mp ⟨hj0, hjD⟩
  have hiR : (i.val : ℝ) = (j : ℝ) := by exact_mod_cast hi
  have hiM : M < i.val := by omega
  have hipos : 0 < (D : ℝ) - 3 * (i.val : ℝ) := by
    rw [hiR]
    exact_mod_cast hjpos
  rintro ⟨k, hk⟩
  apply h i hiM hipos k
  rw [hiR]
  have hnum : 3 * ((D : ℝ) - 3 * M) - 9 * ((j : ℝ) - M) =
      3 * ((D : ℝ) - 3 * j) := by ring
  rw [hnum]
  simpa [secondLower, sourceDegree] using hk.symm

end Nagata.Workers.W05

end

section

namespace Nagata.Workers.W05
open scoped BigOperators

/-- All fixed scalar choices from equations rho/lambda/scaling/delta/nonintegral/
marked-parameters, with actual scaled natural degrees and multiplicities. -/
theorem exists_scaled_parameters (r d m : ℕ) (hr : 10 ≤ r) (hm : 0 < m)
    (hlow : 3 < (d : ℝ) / m) (hupp : (d : ℝ) / m < Real.sqrt r) :
    ∃ (n D M q : ℕ) (rho a h lam Δ eta : ℝ) (x : Fin 9 → ℝ),
      0 < n ∧ D = n * d ∧ M = n * m ∧ q = r - 9 ∧
      0 < D ∧ 0 < M ∧ 0 < q ∧ M ≤ D / 3 ∧
      (D : ℝ) / M = (d : ℝ) / m ∧
      rho = 3 * ((D : ℝ) / M - 3) ∧ a = 3 * (Real.sqrt r - 3) ∧
      h = 3 * ((D : ℝ) - 3 * M) ∧ h = (M : ℝ) * rho ∧
      0 < rho ∧ rho < a ∧ 0 < a ∧ 0 < h ∧
      2 * a + a ^ 2 / 9 = (q : ℝ) ∧
      0 < lam ∧ lam < 1 ∧ rho < lam * a - 9 * (1 - lam) ∧
      1 ≤ (q : ℝ) * (1 - lam) * M ∧
      0 < Δ ∧ Δ < 1 / 2 ∧ rho + Δ * rho / 9 < lam * a - 9 * (1 - lam) ∧
      (∀ (j : Fin (M + 1)) (k : ℤ),
        h / 9 * (a - Δ) + ((M : ℝ) - (j.val : ℝ)) * a ≠ k) ∧
      (∀ (j : Fin (D / 3 + 1)), M < j.val → 0 < (D : ℝ) - 3 * (j.val : ℝ) →
        ∀ k : ℤ, (h - 9 * ((j.val : ℝ) - (M : ℝ))) / 9 * (a - Δ) ≠ k) ∧
      Function.Injective x ∧ (∀ i, 0 < x i ∧ x i < 1 / 2) ∧
      (∑ i : Fin 9, (1 / 2 - x i)) = Δ ∧
      (∑ i : Fin 9, x i) = 9 / 2 - Δ ∧
      eta = ((∑ i : Fin 9, x i) + a) / 3 ∧
      3 * eta = (∑ i : Fin 9, x i) + a := by
  obtain ⟨n, lam, Δ, x, hn, hlam0, hlam1, hscale, hΔ, hhalf, hslack,
    hxinj, hxbounds, hxsum, hnonint1, hnonint2⟩ :=
    exists_numeric_choices r d m hr hm hlow hupp
  let D := n * d
  let M := n * m
  let rho : ℝ := 3 * ((d : ℝ) / m - 3)
  let a : ℝ := 3 * (Real.sqrt r - 3)
  let h : ℝ := 3 * ((D : ℝ) - 3 * M)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hM : 0 < M := Nat.mul_pos hn hm
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  have hdegree : 3 * m < d := by
    have ht := (lt_div_iff₀ hmR).mp hlow
    exact_mod_cast ht
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hdegree
  have hD : 0 < D := Nat.mul_pos hn hd
  have hscaleddegree : 3 * M < D := by
    dsimp [D, M]
    simpa only [Nat.mul_left_comm n 3 m] using Nat.mul_lt_mul_of_pos_left hdegree hn
  have hu0 : M ≤ D / 3 := (Nat.le_div_iff_mul_le (by decide)).2 (by
    simpa only [Nat.mul_comm M 3] using le_of_lt hscaleddegree)
  have hratio : (D : ℝ) / M = (d : ℝ) / m := by
    dsimp [D, M]
    simpa only [Nat.cast_mul] using ratio_scale (d : ℝ) (m : ℝ) n hn
  have hratioeq : rho = 3 * ((D : ℝ) / M - 3) := by rw [hratio]
  have hhrho : h = (M : ℝ) * rho := by
    rw [hratioeq]
    exact degree_eq_mul_rho (D : ℝ) (M : ℝ) hMR
  obtain ⟨hrho, hrhoa, ha⟩ := rho_bounds (r : ℝ) (d : ℝ) (m : ℝ) hmR hlow hupp
  have hh : 0 < h := by rw [hhrho]; exact mul_pos hMR hrho
  have hr9 : 9 ≤ r := le_trans (by decide : 9 ≤ 10) hr
  have hq : 0 < r - 9 := Nat.sub_pos_iff_lt.mpr (lt_of_lt_of_le (by decide : 9 < 10) hr)
  have hqcast : ((r - 9 : ℕ) : ℝ) = (r : ℝ) - 9 := by
    rw [Nat.cast_sub hr9]
    norm_num
  have hcoef : 2 * a + a ^ 2 / 9 = ((r - 9 : ℕ) : ℝ) := by
    rw [hqcast]
    exact rhoStar_identity (r : ℝ) (Nat.cast_nonneg r)
  have hgap : rho < lam * a - 9 * (1 - lam) := by
    have hp : 0 ≤ Δ * rho / 9 := div_nonneg (mul_nonneg (le_of_lt hΔ) (le_of_lt hrho)) (by norm_num)
    linarith
  have hsum : (∑ i : Fin 9, x i) = 9 / 2 - Δ := by
    have hs := hxsum
    rw [Finset.sum_sub_distrib] at hs
    norm_num at hs
    linarith
  refine ⟨n, D, M, r - 9, rho, a, h, lam, Δ,
    ((∑ i : Fin 9, x i) + a) / 3, x,
    hn, rfl, rfl, rfl, hD, hM, hq, hu0, hratio, hratioeq, rfl, rfl, hhrho,
    hrho, hrhoa, ha, hh, hcoef, hlam0, hlam1, hgap, ?_,
    hΔ, hhalf, hslack, hnonint1, hnonint2, hxinj, hxbounds, hxsum, hsum, rfl, ?_⟩
  · rw [hqcast]
    exact hscale
  · ring

end Nagata.Workers.W05

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaPolynomialBases
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Specialized theta and polynomial bases of section spaces
-/

section

/-! The actual polynomial-section space has the finite coefficient-product
presentation proved in PolynomialBlocks. No theta basis or dimension is assumed
in that equivalence. The subsequent basis constructor states all still-needed
coefficient-map inputs explicitly. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.CoefficientSpaces

/-- Every basis vector is the literal fiber monomial with its actual block section. -/
theorem polynomialSectionBasis_as_monomial (τ γL γP : ℂ) (d m : ℤ) (P : ℂ → ℂ)
    (I : Fin ((d / 3).toNat + 1) → Type*) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (c : ∀ j, coefficientSpace τ γL γP d m (j.val : ℤ) P →ₗ[ℂ] (I j → ℂ))
    (hc : ∀ j, Function.Injective (c j))
    (v : ∀ j, I j → coefficientSpace τ γL γP d m (j.val : ℤ) P)
    (hv : ∀ j i, c j (v j i) = Pi.single i 1)
    (j : Fin ((d / 3).toNat + 1)) (i : I j) :
    (polynomialSectionBasisFromCoefficients τ γL γP d m P I c hc v hv ⟨j, i⟩).val =
      Polynomial.monomial j.val (v j i).val := by
  change (boundedPolynomialBasis (d / 3).toNat
    (fun degree => coefficientSpace τ γL γP d m (degree : ℤ) P) I
    (fun index => basisFromCoefficients (c index) (hc index) (v index) (hv index))
    ⟨j, i⟩).val = _
  rw [boundedPolynomialBasis_as_monomial, basisFromCoefficients_apply]

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_PolynomialBases
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.Workers.W10.zeroSourceBlockBasis_apply _root_.OAI.Nagata.Workers.W12.B0_apply _root_.OAI.Nagata.Workers.W12.columnComplexEquiv_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial basis expressions and coefficient-branch bases
-/

section

/-! Exact monomials and covering-coordinate expressions for the basis indexed by
literal manuscript columns. Analytic coefficient completeness remains explicit. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.CoefficientSpaces Nagata.FiniteExponents

variable (τ γL γP : ℂ) (d : ℤ) (m : ℕ) (a Δ : ℝ) (P : ℂ → ℂ)
  (hd : 3 * (m : ℤ) < d)
  (hP : AnalyticOnNhd ℂ P {z | z ≠ 0})
  (hPfin : ∀ z ≠ 0, analyticOrderAt P z ≠ ⊤)
  (c : ∀ j : Fin ((d / 3).toNat + 1), sourceBlock τ γL γP d (m : ℤ) (j.val : ℤ) →ₗ[ℂ]
    (ColumnFiber d (m : ℤ) a Δ (j.val : ℤ) → ℂ))
  (hc : ∀ j, Function.Injective (c j))
  (theta : ∀ j : Fin ((d / 3).toNat + 1), ColumnFiber d (m : ℤ) a Δ (j.val : ℤ) →
    sourceBlock τ γL γP d (m : ℤ) (j.val : ℤ))
  (htheta : ∀ j K, c j (theta j K) = Pi.single K 1)

/-- Every literal column basis element is exactly its fiber monomial. -/
theorem literalPolynomialBasis_as_monomial
    (j : Fin ((d / 3).toNat + 1)) (K : ColumnFiber d (m : ℤ) a Δ (j.val : ℤ)) :
    (literalPolynomialBasis τ γL γP d (m : ℤ) a Δ P (Int.natCast_nonneg m) hd hP hPfin
      c hc theta htheta (columnFiberEquiv d (m : ℤ) a Δ (Int.natCast_nonneg m) hd ⟨j, K⟩)).val =
    Polynomial.monomial j.val
      (sourceCoefficientEquiv τ γL γP d (m : ℤ) (j.val : ℤ) P hP hPfin (theta j K)).val := by
  classical
  unfold literalPolynomialBasis
  rw [Basis.reindex_apply, Equiv.symm_apply_apply]
  exact polynomialSectionBasis_as_monomial _ _ _ _ _ _ _ _ _ _ _ _ _

/-- The actual scalar expression equals a coefficient function times the fiber
exponential. The equality is global, hence supplies every required local germ. -/
theorem literalPolynomialBasis_localScalar
    (j : Fin ((d / 3).toNat + 1)) (K : ColumnFiber d (m : ℤ) a Δ (j.val : ℤ))
    (z₀ x y : ℂ) :
    Nagata.W20.localScalar
      (literalPolynomialBasis τ γL γP d (m : ℤ) a Δ P (Int.natCast_nonneg m) hd hP hPfin
        c hc theta htheta (columnFiberEquiv d (m : ℤ) a Δ (Int.natCast_nonneg m) hd ⟨j, K⟩))
      z₀ x y =
    (sourceCoefficientEquiv τ γL γP d (m : ℤ) (j.val : ℤ) P hP hPfin (theta j K)).val
      (z₀ * Complex.exp x) * Complex.exp ((j.val : ℂ) * y) := by
  unfold Nagata.W20.localScalar
  rw [literalPolynomialBasis_as_monomial]
  simp [scalarExpression, Polynomial.sum_monomial_index, Complex.exp_nat_mul]

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SectionDimensions
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Dimensions and lower-endpoint theta bases of section spaces
-/

section

/-! The source-compatible form of the genuine centered theta basis, parameterized
by the literal lower endpoint U. Only actual Laurent injectivity remains explicit. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.W07 Nagata.W08 Nagata.W09

theorem thetaSectionBasisAtLower_local (n : ℤ) (hn : 0 < n) (U x₀ : ℝ)
    {ε : ℂ} (hε : ε ≠ 0) (hunit : ‖ε‖ = 1)
    {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (hC : Function.Injective (laurentCoefficientMap (τ : ℂ) n
      (ε * ((τ ^ (U + x₀ * (n : ℝ)) : ℝ) : ℂ))))
    (hU : U ∉ Set.range (Int.cast : ℤ → ℝ)) (K : thetaIndices U n) (x : ℂ) :
    (thetaSectionBasisAtLower n hn U x₀ hε hunit hτ hτone hC hU K).val
      (((τ ^ x₀ : ℝ) : ℂ) * Complex.exp x) =
      Nagata.W22.normalizedThetaSeries (n : ℝ) ((K.val : ℝ) - U) (K.val : ℝ) ε τ x := by
  rw [thetaSectionBasisAtLower_apply, normalizedSourceThetaSection_centered]
  have ha : (K.val : ℝ) - (U + x₀ * (n : ℝ)) + x₀ * (n : ℝ) = (K.val : ℝ) - U := by ring
  rw [ha]
  rfl

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CoefficientBlocks
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Parameterized coefficient blocks, their bases, evaluation, and interpolation
-/

section

/-! Exact multiplier identities in the manuscript's fixed covering-space frames.
These are equalities of the displayed complex scalars, without replacing bundles
by other isomorphic multiplier presentations. -/
noncomputable section
namespace Nagata.Workers.W10
open Nagata.CoefficientSpaces Nagata.FiniteExponents

theorem tauPower_ne_zero {τ : ℝ} (hτ : 0 < τ) (s : ℝ) : tauPower τ s ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos hτ s))

end Nagata.Workers.W10

end
end

section

/-! The distribution-hypothesis form of Section 4's horizontal-row interpolation lemma. -/
namespace Nagata.Workers.W10

/-- Interpolation after sorting the represented rows by decreasing size.
Each represented row is required to be nonempty, as in the manuscript. -/
theorem interpolate_distributed_rows (q m s : ℕ) (K : Fin s → ℂ)
    (xs : Fin s → Finset ℂ) (hK : Function.Injective K)
    (hpos : ∀ i, 1 ≤ (xs i).card) (hsize : ∀ i, (xs i).card ≤ m)
    (hdistribution : ∀ t, 1 ≤ t → t ≤ m →
      (Finset.univ.filter fun i => t ≤ (xs i).card).card ≤ q * (m - t + 1))
    (v : Nagata.W01.Plane → ℂ) :
    ∃ f ∈ Nagata.W01.monomialSpace q m,
      ∀ i, ∀ x ∈ xs i, f (x, K i) = v (x, K i) := by
  obtain ⟨σ, _, hσ⟩ := exists_ordered_rows (fun i => (xs i).card) q m
    hpos hsize hdistribution
  obtain ⟨f, hf, hv⟩ := Nagata.W01.interpolate_fin_rows q m s (K ∘ σ) (xs ∘ σ)
    (hK.comp σ.injective) (fun i => hsize (σ i)) hσ v
  refine ⟨f, hf, ?_⟩
  intro i x hx
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    hv (σ.symm i) x (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hx)

/-- The interpolating function has a genuine bivariate polynomial representative. -/
theorem interpolate_distributed_rows_polynomial (q m s : ℕ) (K : Fin s → ℂ)
    (xs : Fin s → Finset ℂ) (hK : Function.Injective K)
    (hpos : ∀ i, 1 ≤ (xs i).card) (hsize : ∀ i, (xs i).card ≤ m)
    (hdistribution : ∀ t, 1 ≤ t → t ≤ m →
      (Finset.univ.filter fun i => t ≤ (xs i).card).card ≤ q * (m - t + 1))
    (v : Nagata.W01.Plane → ℂ) :
    ∃ p ∈ Nagata.W01.polynomialSpace q m,
      ∀ i, ∀ x ∈ xs i, Nagata.W01.planeEval p (x, K i) = v (x, K i) := by
  obtain ⟨f, hf, hv⟩ := interpolate_distributed_rows q m s K xs hK hpos hsize hdistribution v
  obtain ⟨p, hp, hpf⟩ := Nagata.W01.exists_polynomialSpace_of_mem hf
  exact ⟨p, hp, by simpa [hpf] using hv⟩

end Nagata.Workers.W10

end

section

/-! The assembled source-to-coefficient equivalence preserves literal local
expressions, including the marked-product power on the high branch. -/
noncomputable section
namespace Nagata.Workers.W10
open Nagata.CoefficientSpaces

theorem sourceCoefficientEquiv_apply (τ γL γP : ℂ) (d m j : ℤ) (P : ℂ → ℂ)
    (hP : AnalyticOnNhd ℂ P {z | z ≠ 0})
    (hPfin : ∀ z ≠ 0, analyticOrderAt P z ≠ ⊤)
    (f : sourceBlock τ γL γP d m j) (z : ℂ) :
    (sourceCoefficientEquiv τ γL γP d m j P hP hPfin f).val z =
      if j ≤ m then f.val z else P z ^ (j - m).toNat * f.val z := by
  unfold sourceCoefficientEquiv
  split_ifs <;> rfl

end Nagata.Workers.W10

end
end

section

/-! The final algebraic assembly layer for actual independently constructed
source bases. Applications must supply the actual proved theta bases. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.CoefficientSpaces Nagata.FiniteExponents

variable (τ γL γP : ℂ) (d : ℤ) (m : ℕ) (a Δ : ℝ) (P : ℂ → ℂ)
  (hd : 3 * (m : ℤ) < d)
  (hP : AnalyticOnNhd ℂ P {z | z ≠ 0})
  (hPfin : ∀ z ≠ 0, analyticOrderAt P z ≠ ⊤)
  (b : ∀ j : Fin ((d / 3).toNat + 1),
    Basis (ColumnFiber d (m : ℤ) a Δ (j.val : ℤ)) ℂ
      (sourceBlock τ γL γP d (m : ℤ) (j.val : ℤ)))

/-- Explicit local expression after both the section-image equivalence and
literal-column reindexing. The only piecewise factor is the actual Pi power. -/
theorem polynomialBasisFromSourceBases_local
    (j : Fin ((d / 3).toNat + 1)) (K : ColumnFiber d (m : ℤ) a Δ (j.val : ℤ))
    (z₀ x y : ℂ) :
    Nagata.W20.localScalar
      (polynomialBasisFromSourceBases τ γL γP d m a Δ P hd hP hPfin b
        (columnFiberEquiv d (m : ℤ) a Δ (Int.natCast_nonneg m) hd ⟨j, K⟩)) z₀ x y =
      (if (j.val : ℤ) ≤ (m : ℤ) then (b j K).val (z₀ * Complex.exp x)
        else P (z₀ * Complex.exp x) ^ ((j.val : ℤ) - (m : ℤ)).toNat *
          (b j K).val (z₀ * Complex.exp x)) * Complex.exp ((j.val : ℂ) * y) := by
  unfold polynomialBasisFromSourceBases
  rw [literalPolynomialBasis_localScalar, sourceCoefficientEquiv_apply]

end Nagata.Workers.W10

end
end

section

/-! Actual positive source block bases in the manuscript's exact multiplier
frames. All scalar and interval identifications are proved. The sole analytic
completeness input is injectivity of the genuine circle coefficient map. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.FiniteExponents Nagata.W08 Nagata.W09

variable {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
  (hC : ∀ (n : ℤ) (γ : ℂ), Function.Injective (laurentCoefficientMap (τ : ℂ) n γ))
  (s ρ Δ x₀ : ℝ) (d m j : ℤ) (hs : s = 9 * x₀ - Δ)

/-- The low source basis is exactly the source normalized theta family. -/
theorem firstSourceBlockBasis_local (hd : 3 * m < d) (hj0 : 0 ≤ j) (hj : j ≤ m)
    (hU : firstLower d m j ρ Δ ∉ Set.range (Int.cast : ℤ → ℝ))
    (K : ColumnFiber d m ρ Δ j) (x : ℂ) :
    (firstSourceBlockBasis hτ hτone hC s ρ Δ x₀ d m j hs hd hj0 hj hU K).val
      (tauPower τ x₀ * Complex.exp x) =
      Nagata.W22.normalizedThetaSeries (commonDegree d m : ℝ)
        ((K.val : ℝ) - firstLower d m j ρ Δ) (K.val : ℝ) ((-1 : ℂ) ^ (m - j)) τ x := by
  rw [firstSourceBlockBasis, Basis.reindex_apply, Basis.map_apply]
  simp only [Equiv.symm_symm, firstSourceThetaEquiv, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply]
  exact thetaSectionBasisAtLower_local _ _ _ _ _ _ _ _ _ _ _ x

/-- The positive high source basis is its exact untwisted theta family. -/
theorem positiveSourceBlockBasis_local (hj : m < j) (hjd : j ≤ d / 3) (hn : 0 < d - 3 * j)
    (hU : secondLower d j ρ Δ ∉ Set.range (Int.cast : ℤ → ℝ))
    (K : ColumnFiber d m ρ Δ j) (x : ℂ) :
    (positiveSourceBlockBasis hτ hτone hC s ρ Δ x₀ d m j hs hj hjd hn hU K).val
      (tauPower τ x₀ * Complex.exp x) =
      Nagata.W22.normalizedThetaSeries (sourceDegree d j : ℝ)
        ((K.val : ℝ) - secondLower d j ρ Δ) (K.val : ℝ) 1 τ x := by
  rw [positiveSourceBlockBasis, Basis.reindex_apply, Basis.map_apply]
  simp only [Equiv.symm_symm, secondSourceThetaEquiv, LinearEquiv.ofEq_symm,
    LinearEquiv.coe_ofEq_apply]
  exact thetaSectionBasisAtLower_local _ _ _ _ _ _ _ _ _ _ _ x

end Nagata.Workers.W10

end
end

section

/-! Assembly of every actual source block, including the constant tip. The sole
external analytic input is the genuine Laurent coefficient injectivity theorem. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.FiniteExponents Nagata.W09

variable {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
  (hC : ∀ (n : ℤ) (γ : ℂ), Function.Injective (laurentCoefficientMap (τ : ℂ) n γ))
  (s ρ Δ x₀ : ℝ) (d : ℤ) (m : ℕ) (hs : s = 9 * x₀ - Δ)
  (hd : 3 * (m : ℤ) < d)
  (hUfirst : ∀ j : ℤ, 0 ≤ j → j ≤ (m : ℤ) →
    firstLower d (m : ℤ) j ρ Δ ∉ Set.range (Int.cast : ℤ → ℝ))
  (hUsecond : ∀ j : ℤ, (m : ℤ) < j → j ≤ d / 3 → 0 < d - 3 * j →
    secondLower d j ρ Δ ∉ Set.range (Int.cast : ℤ → ℝ))

theorem allSourceBlockBases_local (j : Fin ((d / 3).toNat + 1))
    (K : ColumnFiber d (m : ℤ) ρ Δ (j.val : ℤ)) (x : ℂ) :
    (allSourceBlockBases hτ hτone hC s ρ Δ x₀ d m hs hd hUfirst hUsecond j K).val
      (tauPower τ x₀ * Complex.exp x) =
      if (j.val : ℤ) ≤ (m : ℤ) then
        Nagata.W22.normalizedThetaSeries (commonDegree d (m : ℤ) : ℝ)
          ((K.val : ℝ) - firstLower d (m : ℤ) (j.val : ℤ) ρ Δ) (K.val : ℝ)
          ((-1 : ℂ) ^ ((m : ℤ) - (j.val : ℤ))) τ x
      else if 0 < d - 3 * (j.val : ℤ) then
        Nagata.W22.normalizedThetaSeries (sourceDegree d (j.val : ℤ) : ℝ)
          ((K.val : ℝ) - secondLower d (j.val : ℤ) ρ Δ) (K.val : ℝ) 1 τ x
      else 1 := by
  unfold allSourceBlockBases
  split_ifs with hj hn
  · exact firstSourceBlockBasis_local _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K x
  · exact positiveSourceBlockBasis_local _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K x
  · exact zeroSourceBlockBasis_apply _ _ _ _ _ _ _ _ _ _ K _
      (mul_ne_zero (tauPower_ne_zero hτ x₀) (Complex.exp_ne_zero x))

end Nagata.Workers.W10

end
end

section

/-! Unconditional genuine source-block bases, with the manuscript's exact finite
index set and local scalar expressions. No Laurent completeness input remains. -/
noncomputable section
open Module
namespace Nagata.Workers.W10
open Nagata.FiniteExponents

variable {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
  (s ρ Δ x₀ : ℝ) (d : ℤ) (m : ℕ) (hs : s = 9 * x₀ - Δ)
  (hd : 3 * (m : ℤ) < d)
  (hUfirst : ∀ j : ℤ, 0 ≤ j → j ≤ (m : ℤ) →
    firstLower d (m : ℤ) j ρ Δ ∉ Set.range (Int.cast : ℤ → ℝ))
  (hUsecond : ∀ j : ℤ, (m : ℤ) < j → j ≤ d / 3 → 0 < d - 3 * j →
    secondLower d j ρ Δ ∉ Set.range (Int.cast : ℤ → ℝ))

theorem actualSourceBlockBases_local (j : Fin ((d / 3).toNat + 1))
    (K : ColumnFiber d (m : ℤ) ρ Δ (j.val : ℤ)) (x : ℂ) :
    (actualSourceBlockBases hτ hτone s ρ Δ x₀ d m hs hd hUfirst hUsecond j K).val
      (tauPower τ x₀ * Complex.exp x) =
      if (j.val : ℤ) ≤ (m : ℤ) then
        Nagata.W22.normalizedThetaSeries (commonDegree d (m : ℤ) : ℝ)
          ((K.val : ℝ) - firstLower d (m : ℤ) (j.val : ℤ) ρ Δ) (K.val : ℝ)
          ((-1 : ℂ) ^ ((m : ℤ) - (j.val : ℤ))) τ x
      else if 0 < d - 3 * (j.val : ℤ) then
        Nagata.W22.normalizedThetaSeries (sourceDegree d (j.val : ℤ) : ℝ)
          ((K.val : ℝ) - secondLower d (j.val : ℤ) ρ Δ) (K.val : ℝ) 1 τ x
      else 1 :=
  allSourceBlockBases_local hτ hτone (Nagata.W01.laurentCoefficientMap_injective (τ : ℂ))
    s ρ Δ x₀ d m hs hd hUfirst hUsecond j K x

end Nagata.Workers.W10

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineGeometry
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Linear forms, projective minors, and coordinate line ideals
-/

section

/-! Coordinate algebra behind the projective separation minors. -/
noncomputable section
namespace Nagata.Workers.W14

/-- Vanishing of all two by two minors against a nonzero vector implies
proportionality, over the actual coefficient field. -/
theorem exists_smul_of_all_minors_zero {K ι : Type*} [Field K]
    (u v : ι → K) (hv : v ≠ 0)
    (hminor : ∀ a b, u a * v b - u b * v a = 0) :
    ∃ c : K, c • v = u := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, v b ≠ 0 := by
    by_contra hnone
    apply hv
    funext b
    exact Classical.not_not.mp (fun hb => hnone ⟨b, hb⟩)
  refine ⟨u b / v b, ?_⟩
  funext a
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div]
  exact (div_eq_iff hb).2 (sub_eq_zero.mp (hminor b a))

/-- Scalar-multiple vectors have every two by two minor equal to zero. -/
theorem minor_zero_of_smul {K ι : Type*} [Field K]
    (u v : ι → K) (c : K) (hc : c • v = u) (a b : ι) :
    u a * v b - u b * v a = 0 := by
  have ha : c * v a = u a := congrFun hc a
  have hb : c * v b = u b := congrFun hc b
  rw [← ha, ← hb]
  ring

end Nagata.Workers.W14

end
end

section

/-! Actual projective equality and the vanishing of two by two minors. -/
noncomputable section
namespace Nagata.Workers.W14

/-- Distinct actual projective points have a nonzero two by two minor in
any pair of nonzero homogeneous representatives. -/
theorem exists_minor_ne_zero_of_projective_ne {K ι : Type*} [Field K]
    (u v : ι → K) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : Projectivization.mk K u hu ≠ Projectivization.mk K v hv) :
    ∃ a b, u a * v b - u b * v a ≠ 0 := by
  classical
  by_contra hn
  have hminor : ∀ a b, u a * v b - u b * v a = 0 := by
    intro a b
    exact Classical.not_not.mp (fun hh => hn ⟨a, b, hh⟩)
  apply h
  exact (Projectivization.mk_eq_mk_iff' K u v hu hv).2
    (exists_smul_of_all_minors_zero u v hv hminor)

/-- A nonzero two by two minor separates the two genuine projective points. -/
theorem projective_ne_of_minor_ne_zero {K ι : Type*} [Field K]
    (u v : ι → K) (hu : u ≠ 0) (hv : v ≠ 0) (a b : ι)
    (hminor : u a * v b - u b * v a ≠ 0) :
    Projectivization.mk K u hu ≠ Projectivization.mk K v hv := by
  intro heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K u v hu hv).1 heq
  exact hminor (minor_zero_of_smul u v c hc a b)

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Rows
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Integer and complex rows, slices, and exponent interpolation; Ordered integer rows of finite sets
-/

section

namespace Nagata.W29

theorem rowPositions_eq_empty_of_not_mem (S : Finset (ℤ × ℤ)) (K : ℤ)
    (hK : K ∉ rowHeights S) : rowPositions S K = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  apply hK
  exact Finset.mem_image.mpr ⟨(j, K), (mem_rowPositions S j K).mp hj, rfl⟩

/-- A slice of width at most `m λ < m` contains at most `m` integer positions. -/
theorem row_card_le (S : Finset (ℤ × ℤ)) (m : ℕ) (lam : ℝ)
    (hm : 0 < m) (hlam : lam < 1) (lo hi : ℤ → ℝ)
    (hinterval : ∀ K ∈ rowHeights S, lo K ≤ hi K)
    (hcontain : ∀ K, ∀ j ∈ rowPositions S K,
      lo K ≤ (j : ℝ) ∧ (j : ℝ) ≤ hi K)
    (hwidth : ∀ K ∈ rowHeights S, hi K - lo K ≤ (m : ℝ) * lam)
    (K : ℤ) : (rowPositions S K).card ≤ m := by
  by_cases hK : K ∈ rowHeights S
  · apply Nagata.W02.card_le_of_interval_length_lt (rowPositions S K)
      (lo K) (hi K) m (hinterval K hK) (hcontain K)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    nlinarith [hwidth K hK, mul_lt_mul_of_pos_left hlam hmR]
  · rw [rowPositions_eq_empty_of_not_mem S K hK]
    simp

/-- The spare endpoint in the lattice count is absorbed by `q(1-λ)m ≥ 1`. -/
theorem largeRows_card_le (S : Finset (ℤ × ℤ)) (q m : ℕ)
    (lam U A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A + B = (q : ℝ))
    (hmargin : 1 ≤ (q : ℝ) * (1 - lam) * m)
    (lo hi : ℤ → ℝ)
    (hinterval : ∀ K ∈ rowHeights S, lo K ≤ hi K)
    (hcontain : ∀ K, ∀ j ∈ rowPositions S K,
      lo K ≤ (j : ℝ) ∧ (j : ℝ) ≤ hi K)
    (hwidth : ∀ K ∈ rowHeights S, hi K - lo K ≤ (m : ℝ) * lam)
    (hprofile : ∀ s : ℝ, 0 ≤ s → s ≤ (m : ℝ) * lam →
      ∀ K ∈ rowHeights S, s ≤ hi K - lo K →
        U - A * ((m : ℝ) * lam - s) ≤ (K : ℝ) ∧
        (K : ℝ) ≤ U + B * ((m : ℝ) * lam - s))
    (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    (largeRows S t).card ≤ q * (m - t + 1) := by
  have hforce : ∀ K ∈ largeRows S t, (t : ℝ) - 1 ≤ hi K - lo K := by
    intro K hK
    obtain ⟨hKr, hKt⟩ := Finset.mem_filter.mp hK
    exact Nagata.W02.sub_one_le_interval_length (rowPositions S K)
      (lo K) (hi K) t (hinterval K hKr) (hcontain K) hKt
  by_cases hfit : (t : ℝ) - 1 ≤ (m : ℝ) * lam
  · have hnonneg : 0 ≤ (m : ℝ) * lam - ((t : ℝ) - 1) := by linarith
    have hintervalH : U - A * ((m : ℝ) * lam - ((t : ℝ) - 1)) ≤
        U + B * ((m : ℝ) * lam - ((t : ℝ) - 1)) := by
      nlinarith [mul_nonneg hA hnonneg, mul_nonneg hB hnonneg]
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hcount := Nagata.W02.card_le_interval_length_add_one (largeRows S t)
      (U - A * ((m : ℝ) * lam - ((t : ℝ) - 1)))
      (U + B * ((m : ℝ) * lam - ((t : ℝ) - 1))) hintervalH
      (by
        intro K hK
        exact hprofile ((t : ℝ) - 1) (by linarith) hfit K
          (Finset.mem_filter.mp hK).1 (hforce K hK))
    have hlength :
        (U + B * ((m : ℝ) * lam - ((t : ℝ) - 1))) -
        (U - A * ((m : ℝ) * lam - ((t : ℝ) - 1))) =
        (q : ℝ) * ((m : ℝ) * lam - (t : ℝ) + 1) := by
      rw [← hAB]
      ring
    rw [hlength] at hcount
    have hcast : ((q * (m - t + 1) : ℕ) : ℝ) =
        (q : ℝ) * ((m : ℝ) - (t : ℝ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub htm, Nat.cast_one]
    have hfinal : ((largeRows S t).card : ℝ) ≤ ((q * (m - t + 1) : ℕ) : ℝ) := by
      rw [hcast]
      nlinarith
    exact_mod_cast hfinal
  · have hempty : largeRows S t = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro K hK
      have hw := hwidth K (Finset.mem_filter.mp hK).1
      have hf := hforce K hK
      exact hfit (hf.trans hw)
    rw [hempty]
    simp

end Nagata.W29

end

section

/-! Integer row inequalities for actual finite lattice subsets of the manuscript
polygon. This supplies the slice-to-count bridge in Lemma `integer-rows`. -/
namespace Nagata.W29

/-- Both integer-row estimates for a finite set enclosed in the translated
polygon. `a` is the manuscript's `ρ_*`; its defining numerical identity is the
explicit hypothesis `hcoef`. No row-count hypothesis occurs. -/
theorem integer_rows_of_polygon (S : Finset (ℤ × ℤ)) (q m : ℕ)
    (a lam U : ℝ) (ha : 0 < a) (hm : 0 < m)
    (hlam : 0 < lam) (hlam1 : lam < 1)
    (hcoef : 2 * a + a ^ 2 / 9 = (q : ℝ))
    (hmargin : 1 ≤ (q : ℝ) * (1 - lam) * m)
    (hpolygon : ∀ p ∈ S,
      Nagata.W04.InPolygon a ((m : ℝ) * lam) (p.1 : ℝ) ((p.2 : ℝ) - U)) :
    (∀ K : ℤ, (rowPositions S K).card ≤ m) ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ m → (largeRows S t).card ≤ q * (m - t + 1)) := by
  let scale : ℝ := (m : ℝ) * lam
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hscale : 0 < scale := mul_pos hmR hlam
  let lo : ℤ → ℝ := fun K =>
    scale * Nagata.W04.SliceLower a (((K : ℝ) - U) / scale)
  let hi : ℤ → ℝ := fun K =>
    scale * Nagata.W04.SliceUpper a (((K : ℝ) - U) / scale)
  have hcontain : ∀ K, ∀ j ∈ rowPositions S K,
      lo K ≤ (j : ℝ) ∧ (j : ℝ) ≤ hi K := by
    intro K j hj
    exact (Nagata.W04.scaled_slice_interval a scale U j K ha hscale).mp
      (hpolygon (j, K) ((mem_rowPositions S j K).mp hj))
  have hinterval : ∀ K ∈ rowHeights S, lo K ≤ hi K := by
    intro K hK
    obtain ⟨⟨j, k⟩, hp, hpK⟩ := Finset.mem_image.mp hK
    change k = K at hpK
    subst k
    have hr : j ∈ rowPositions S K := (mem_rowPositions S j K).mpr hp
    exact (hcontain K j hr).1.trans (hcontain K j hr).2
  have hwidth_id (K : ℤ) : hi K - lo K =
      Nagata.W04.ScaledSliceWidth a scale U K :=
    Nagata.W04.scaled_slice_width a scale U K ha
  have hwidth : ∀ K ∈ rowHeights S, hi K - lo K ≤ (m : ℝ) * lam := by
    intro K _
    rw [hwidth_id]
    exact Nagata.W04.scaled_width_le_scale a scale U K ha (le_of_lt hscale)
  constructor
  · exact row_card_le S m lam hm hlam1 lo hi hinterval hcontain hwidth
  · intro t ht htm
    apply largeRows_card_le S q m lam U (a * (1 + a / 9)) a
      (by positivity) (le_of_lt ha) (by nlinarith [hcoef]) hmargin
      lo hi hinterval hcontain hwidth ?_ t ht htm
    intro s hs hsu K _ hsw
    apply (Nagata.W04.scaled_width_threshold a scale U K s ha hscale hs hsu).mp
    rwa [hwidth_id] at hsw

end Nagata.W29

end

section

/-! The integer-to-complex bridge preserves the actual finite row cardinalities.
This makes the integer-row estimates applicable to complex polynomial interpolation. -/
noncomputable section
namespace Nagata.W29

theorem rowHeights_complexSet (S : Finset (ℤ × ℤ)) :
    Nagata.Workers.W10.rowHeights (complexSet S) =
      (rowHeights S).image (fun K : ℤ => (K : ℂ)) := by
  classical
  simp only [Nagata.Workers.W10.rowHeights, complexSet, rowHeights,
    Finset.image_image, Function.comp_def, complexPoint]

theorem rowXs_complexSet (S : Finset (ℤ × ℤ)) (K : ℤ) :
    Nagata.Workers.W10.rowXs (complexSet S) (K : ℂ) =
      (rowPositions S K).image (fun j : ℤ => (j : ℂ)) := by
  classical
  ext z
  constructor
  · intro hz
    have hp := Nagata.Workers.W10.mem_rowXs.mp hz
    obtain ⟨⟨j, k⟩, hjk, heq⟩ := Finset.mem_image.mp hp
    have hkC := congrArg Prod.snd heq
    change (k : ℂ) = (K : ℂ) at hkC
    have hk : k = K := by exact_mod_cast hkC
    subst k
    exact Finset.mem_image.mpr
      ⟨j, (mem_rowPositions S j K).mpr hjk, congrArg Prod.fst heq⟩
  · intro hz
    obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp hz
    apply Nagata.Workers.W10.mem_rowXs.mpr
    exact Finset.mem_image.mpr
      ⟨(j, K), (mem_rowPositions S j K).mp hj, Prod.ext hjz rfl⟩

theorem row_card_complexSet (S : Finset (ℤ × ℤ)) (K : ℤ) :
    (Nagata.Workers.W10.rowXs (complexSet S) (K : ℂ)).card =
      (rowPositions S K).card := by
  classical
  rw [rowXs_complexSet]
  exact Finset.card_image_of_injective _ Int.cast_injective

/-- The threshold distributions agree, including threshold zero when restricted
to represented heights as in both finite-set definitions. -/
theorem distribution_card_complexSet (S : Finset (ℤ × ℤ)) (t : ℕ) :
    ((Nagata.Workers.W10.rowHeights (complexSet S)).filter
      fun K => t ≤ (Nagata.Workers.W10.rowXs (complexSet S) K).card).card =
    (largeRows S t).card := by
  classical
  symm
  apply Finset.card_bij (fun (K : ℤ) _ => (K : ℂ))
  · intro K hK
    obtain ⟨hheight, hcard⟩ := Finset.mem_filter.mp hK
    apply Finset.mem_filter.mpr
    constructor
    · rw [rowHeights_complexSet]
      exact Finset.mem_image.mpr ⟨K, hheight, rfl⟩
    · simpa only [row_card_complexSet] using hcard
  · intro K _ L _ heq
    exact_mod_cast heq
  · intro z hz
    obtain ⟨hzheight, hzcard⟩ := Finset.mem_filter.mp hz
    rw [rowHeights_complexSet] at hzheight
    obtain ⟨K, hK, hKz⟩ := Finset.mem_image.mp hzheight
    subst z
    refine ⟨K, Finset.mem_filter.mpr ⟨hK, ?_⟩, rfl⟩
    simpa only [row_card_complexSet] using hzcard

end Nagata.W29

end
end

section

/-! Arithmetic exponent enclosure to the finite integer-row estimates. The
geometric origin of the finite exponent set is not assumed or asserted. -/
namespace Nagata.W29

/-- Positive dilation of the actual enclosing polygon, retaining arbitrary λ. -/
theorem polygon_dilation (a lam c x y : ℝ) (hc : 0 < c) :
    Nagata.W04.InPolygon a (c * lam) (c * x) (c * y) ↔
      Nagata.W04.InPolygon a lam x y :=
  Nagata.W04.polygon_dilation a lam c x y hc

/-- Any finite set satisfying the explicit exponent interval conditions obeys
both manuscript row estimates. This is independent of the analytic/geometric
claim that those intervals index a basis of the required section space. -/
theorem integer_rows_of_raw_exponents (S : Finset (ℤ × ℤ)) (q m : ℕ)
    (d h rho a delta lam : ℝ)
    (ha : 0 < a) (hm : 0 < m) (hrho : 0 ≤ rho) (hdelta : 0 ≤ delta)
    (hlam : 0 < lam) (hlam1 : lam < 1)
    (hdegree : h = 3 * (d - 3 * (m : ℝ))) (hratio : h = (m : ℝ) * rho)
    (hslack : rho + delta * rho / 9 < lam * a - 9 * (1 - lam))
    (hcoef : 2 * a + a ^ 2 / 9 = (q : ℝ))
    (hmargin : 1 ≤ (q : ℝ) * (1 - lam) * m)
    (hexponent : ∀ p ∈ S, Nagata.ExponentEnclosure.rawExponent
      d (m : ℝ) h a delta (p.1 : ℝ) (p.2 : ℝ)) :
    (∀ K : ℤ, (rowPositions S K).card ≤ m) ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ m → (largeRows S t).card ≤ q * (m - t + 1)) := by
  apply integer_rows_of_polygon S q m a lam
    (h / 9 * (a - delta) + (m : ℝ) * a) ha hm hlam hlam1 hcoef hmargin
  intro p hp
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnormalized := Nagata.ExponentEnclosure.integer_exponent_enclosure
    hmR hrho hdelta hlam1.le hdegree hratio hslack (hexponent p hp)
  change Nagata.W04.InPolygon a lam ((p.1 : ℝ) / m)
    (((p.2 : ℝ) - (h / 9 * (a - delta) + (m : ℝ) * a)) / m) at hnormalized
  have hd := (polygon_dilation a lam (m : ℝ) ((p.1 : ℝ) / m)
    (((p.2 : ℝ) - (h / 9 * (a - delta) + (m : ℝ) * a)) / m) hmR).mpr hnormalized
  simpa only [mul_div_cancel₀ _ (ne_of_gt hmR)] using hd

end Nagata.W29

end

section

/-!
# Genuine finite subsets of the affine plane

Finite-set formulation of manuscript Section 4, Lemma `lem:interpolation`.
Rows are extracted from the actual second coordinates; their first coordinates
are exactly those occurring in the finite set.
-/
noncomputable section
namespace Nagata.Workers.W10
open Nagata.W01

/-- Interpolation of plane-valued data on a genuine finite plane set. -/
theorem interpolate_finset_plane_data (q m : ℕ) (S : Finset Plane)
    (hsize : ∀ K ∈ rowHeights S, (rowXs S K).card ≤ m)
    (hdistribution : ∀ t, 1 ≤ t → t ≤ m →
      ((rowHeights S).filter fun K => t ≤ (rowXs S K).card).card ≤ q * (m - t + 1))
    (v : Plane → ℂ) :
    ∃ p ∈ polynomialSpace q m, ∀ z ∈ S, planeEval p z = v z := by
  classical
  let e : Fin (rowHeights S).card ≃ rowHeights S := (rowHeights S).equivFin.symm
  let K : Fin (rowHeights S).card → ℂ := fun i => (e i).val
  let xs : Fin (rowHeights S).card → Finset ℂ := fun i => rowXs S (K i)
  have hK : Function.Injective K := fun i j h => e.injective (Subtype.ext h)
  have hpos : ∀ i, 1 ≤ (xs i).card := fun i =>
    Finset.card_pos.mpr (rowXs_nonempty (e i).property)
  have hcard : ∀ i, (xs i).card ≤ m := fun i => hsize (K i) (e i).property
  have hdist : ∀ t, 1 ≤ t → t ≤ m →
      (Finset.univ.filter fun i => t ≤ (xs i).card).card ≤ q * (m - t + 1) := by
    intro t ht htm
    change (Finset.univ.filter fun i => t ≤ (rowXs S (e i).val).card).card ≤ _
    rw [row_distribution_card S e t]
    exact hdistribution t ht htm
  obtain ⟨p, hp, hv⟩ := interpolate_distributed_rows_polynomial q m (rowHeights S).card
    K xs hK hpos hcard hdist v
  refine ⟨p, hp, ?_⟩
  intro z hz
  let k : rowHeights S := ⟨z.2, snd_mem_rowHeights hz⟩
  have he : K (e.symm k) = z.2 := congrArg Subtype.val (e.apply_symm_apply k)
  have hx : z.1 ∈ xs (e.symm k) := by
    change z.1 ∈ rowXs S (K (e.symm k))
    rw [he]
    exact mem_rowXs.mpr (by simpa only [Prod.eta] using hz)
  simpa only [he, Prod.eta] using hv (e.symm k) z.1 hx

/-- Every function on the actual finite set has a permitted polynomial extension. -/
theorem interpolate_finset_polynomial (q m : ℕ) (S : Finset Plane)
    (hsize : ∀ K ∈ rowHeights S, (rowXs S K).card ≤ m)
    (hdistribution : ∀ t, 1 ≤ t → t ≤ m →
      ((rowHeights S).filter fun K => t ≤ (rowXs S K).card).card ≤ q * (m - t + 1))
    (v : S → ℂ) :
    ∃ p ∈ polynomialSpace q m, ∀ z : S, planeEval p z.val = v z := by
  classical
  let v' : Plane → ℂ := fun z => if hz : z ∈ S then v ⟨z, hz⟩ else 0
  obtain ⟨p, hp, hv⟩ := interpolate_finset_plane_data q m S hsize hdistribution v'
  refine ⟨p, hp, ?_⟩
  intro z
  simpa only [v', dite_eq_left z.property] using hv z.val z.property

end Nagata.Workers.W10

end
end

section

namespace Nagata.W29

theorem finite_exponent_rows (d : ℤ) (q m : ℕ) (rho a delta lam : ℝ)
    (ha : 0 < a) (hm : 0 < m) (hrho : 0 ≤ rho) (hdelta : 0 ≤ delta)
    (hlam : 0 < lam) (hlam1 : lam < 1)
    (hratio : 3 * ((d : ℝ) - 3 * (m : ℝ)) = (m : ℝ) * rho)
    (hslack : rho + delta * rho / 9 < lam * a - 9 * (1 - lam))
    (hcoef : 2 * a + a ^ 2 / 9 = (q : ℝ))
    (hmargin : 1 ≤ (q : ℝ) * (1 - lam) * m) :
    let S := Nagata.FiniteExponents.exponentSet d (m : ℤ) a delta
    (∀ K : ℤ, (rowPositions S K).card ≤ m) ∧
    (∀ t : ℕ, 1 ≤ t → t ≤ m → (largeRows S t).card ≤ q * (m - t + 1)) := by
  dsimp only
  apply integer_rows_of_raw_exponents
    (Nagata.FiniteExponents.exponentSet d (m : ℤ) a delta) q m
    (d : ℝ) (3 * ((d : ℝ) - 3 * (m : ℝ))) rho a delta lam
    ha hm hrho hdelta hlam hlam1 rfl hratio hslack hcoef hmargin
  intro p hp
  have hraw := Nagata.FiniteExponents.mem_exponentSet_iff_raw.mp hp
  simpa only [Int.cast_natCast] using hraw

end Nagata.W29

end

section

noncomputable section
namespace Nagata.W29

/-- Genuine integer-point row bounds imply interpolation after the standard
coordinatewise inclusion in the complex affine plane. -/
theorem interpolate_integer_finset (q m : ℕ) (S : Finset (ℤ × ℤ))
    (hsize : ∀ K, (rowPositions S K).card ≤ m)
    (hdistribution : ∀ t, 1 ≤ t → t ≤ m →
      (largeRows S t).card ≤ q * (m - t + 1))
    (v : complexSet S → ℂ) :
    ∃ p ∈ Nagata.W01.polynomialSpace q m,
      ∀ z : complexSet S, Nagata.W01.planeEval p z.val = v z := by
  classical
  apply Nagata.Workers.W10.interpolate_finset_polynomial q m (complexSet S) ?_ ?_ v
  · intro z hz
    rw [rowHeights_complexSet] at hz
    obtain ⟨K, _, hKz⟩ := Finset.mem_image.mp hz
    subst z
    simpa only [row_card_complexSet] using hsize K
  · intro t ht htm
    rw [distribution_card_complexSet]
    exact hdistribution t ht htm

end Nagata.W29

end
end

section

/-! Conversion from the source point exponents x_i to the actual scalar-product
arguments a_i=x₀−x_i, with x₀=1/2. -/
namespace Nagata.W29
open scoped BigOperators

theorem sourceOffsets_bounds (x : Fin 9 → ℝ)
    (hx : ∀ i, 0 < x i ∧ x i < 1 / 2) :
    ∀ i, 0 < sourceOffsets x i ∧ sourceOffsets x i < 1 / 2 := by
  intro i
  obtain ⟨hlo, hhi⟩ := hx i
  dsimp [sourceOffsets]
  constructor <;> linarith

theorem sourceOffsets_sum (x : Fin 9 → ℝ) (delta : ℝ)
    (hsum : (∑ i : Fin 9, (1 / 2 - x i)) = delta) :
    (∑ i : Fin 9, sourceOffsets x i) = delta := hsum

end Nagata.W29

end

section

/-! Integer-row estimates and actual complex polynomial interpolation for the
finite exponent set defined by the manuscript's three explicit integer unions.
This finite result does not assert the geometric section-space identification. -/
noncomputable section
namespace Nagata.W29

/-- Section 4's interpolation conclusion on the actual finite integer exponent
set, viewed through the usual embedding in ℂ². All parameter hypotheses remain
explicit, and no geometric jet-space hypothesis is hidden in the statement. -/
theorem finite_exponent_interpolation (d : ℤ) (q m : ℕ) (rho a delta lam : ℝ)
    (ha : 0 < a) (hm : 0 < m) (hrho : 0 ≤ rho) (hdelta : 0 ≤ delta)
    (hlam : 0 < lam) (hlam1 : lam < 1)
    (hratio : 3 * ((d : ℝ) - 3 * (m : ℝ)) = (m : ℝ) * rho)
    (hslack : rho + delta * rho / 9 < lam * a - 9 * (1 - lam))
    (hcoef : 2 * a + a ^ 2 / 9 = (q : ℝ))
    (hmargin : 1 ≤ (q : ℝ) * (1 - lam) * m)
    (v : complexSet (Nagata.FiniteExponents.exponentSet d (m : ℤ) a delta) → ℂ) :
    ∃ p ∈ Nagata.W01.polynomialSpace q m,
      ∀ z : complexSet (Nagata.FiniteExponents.exponentSet d (m : ℤ) a delta),
        Nagata.W01.planeEval p z.val = v z := by
  have hrows := finite_exponent_rows d q m rho a delta lam ha hm hrho hdelta
    hlam hlam1 hratio hslack hcoef hmargin
  exact interpolate_integer_finset q m
    (Nagata.FiniteExponents.exponentSet d (m : ℤ) a delta) hrows.1 hrows.2 v

end Nagata.W29

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ExponentMatrices
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Exponent evaluation matrices, row spans, and rank
-/

section

namespace Nagata.Workers.W12

variable {R I S : Type*} [CommSemiring R]

/-- Surjectivity of evaluation from a span gives spanning evaluation rows. -/
theorem span_restrictions_eq_top {X : Type*} (g : I → X → R) (point : S → X)
    (hinterp : ∀ target : S → R, ∃ f : X → R,
      f ∈ Submodule.span R (Set.range g) ∧ (fun s => f (point s)) = target) :
    Submodule.span R (Set.range (fun i s => g i (point s))) = ⊤ := by
  let ev : (X → R) →ₗ[R] (S → R) :=
    { toFun := fun f s => f (point s)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply top_unique
  intro target _
  obtain ⟨f, hf, htarget⟩ := hinterp target
  have he := Submodule.apply_mem_span_image_of_mem_span ev hf
  change ev f = target at htarget
  rw [htarget] at he
  simpa [← Set.range_comp, Function.comp_def, ev] using he

end Nagata.Workers.W12

end

section

/-!
# The linear algebra step in Proposition `prop:full-rank`

The hypotheses here assert interpolation, not any geometric conclusion.  The
rows of a rectangular matrix span all functions on its column set precisely in
the form needed to deduce injectivity of its multiplication map.
-/

namespace Nagata.Workers.W12

open Matrix

variable {R I S : Type*} [CommSemiring R] [Fintype S]

/-- A rectangular matrix whose row vectors span the column-coordinate space
has injective multiplication on column vectors.  The row set need not be finite. -/
theorem mulVec_injective_of_span_rows_top (A : Matrix I S R)
    (hspan : Submodule.span R (Set.range A) = ⊤) :
    Function.Injective A.mulVec := by
  classical
  intro v w hvw
  have hdot : ∀ x ∈ Submodule.span R (Set.range A), dotProduct x v = dotProduct x w := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        exact congrFun hvw i
    | zero => simp
    | add x y hx hy hx' hy' =>
        rw [add_dotProduct, add_dotProduct, hx', hy']
    | smul c x hx hx' =>
        rw [smul_dotProduct, smul_dotProduct, hx']
  funext s
  have hs : Pi.single s (1 : R) ∈ Submodule.span R (Set.range A) := by
    rw [hspan]
    exact Submodule.mem_top
  simpa using hdot (Pi.single s 1) hs

/-- Exact finite-matrix consequence of interpolation in the span of a family
of functions.  This applies to the monomial family of Section 04. -/
theorem evaluation_mulVec_injective {X : Type*} (g : I → X → R) (point : S → X)
    (hinterp : ∀ target : S → R, ∃ f : X → R,
      f ∈ Submodule.span R (Set.range g) ∧ (fun s => f (point s)) = target) :
    Function.Injective (Matrix.mulVec (fun i s => g i (point s))) :=
  mulVec_injective_of_span_rows_top _ (span_restrictions_eq_top g point hinterp)

end Nagata.Workers.W12

end

section

namespace Nagata.Workers.W12

open Nagata.W01

/-- A bivariate polynomial in the exact source span evaluates to a function in
that same monomial span. This is a genuine polynomial-to-function bridge. -/
theorem planeEval_mem_monomialSpace {q m : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    (hp : p ∈ polynomialSpace q m) : planeEval p ∈ monomialSpace q m := by
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨b, hb, l, hl, rfl⟩ := hp
    have heq : planeEval (MvPolynomial.X 0 ^ b * MvPolynomial.X 1 ^ l) =
        monomial b l := by
      funext z
      simp [planeEval, monomial]
    rw [heq]
    exact monomial_mem hb hl
  | zero =>
    have heq : planeEval (0 : MvPolynomial (Fin 2) ℂ) = 0 := by
      funext z
      simp [planeEval]
    rw [heq]
    exact Submodule.zero_mem _
  | add p p' hp hp' ih ih' =>
    have heq : planeEval (p + p') = planeEval p + planeEval p' := by
      funext z
      simp [planeEval]
    rw [heq]
    exact Submodule.add_mem _ ih ih'
  | smul c p hp ih =>
    have heq : planeEval (c • p) = c • planeEval p := by
      funext z
      simp [planeEval]
    rw [heq]
    exact Submodule.smul_mem _ c ih

end Nagata.Workers.W12

end

section

/-! The two ordered limiting arguments are combined at one common positive
parameter. No continuity or selection of the kernel vectors is assumed. -/

open Filter Topology
namespace Nagata.Workers.W12
open Nagata.Workers.W30 Nagata.FiniteExponents

/-- Two eventual properties near zero from the right hold simultaneously at
some positive parameter below any prescribed positive bound. -/
theorem exists_common_small_parameter (P Q : ℝ → Prop)
    (hP : ∀ᶠ τ in 𝓝[>] (0 : ℝ), P τ)
    (hQ : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Q τ)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ τ : ℝ, 0 < τ ∧ τ < epsilon ∧ P τ ∧ Q τ := by
  have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < epsilon :=
    mem_nhdsWithin_of_mem_nhds (eventually_lt_nhds hepsilon)
  obtain ⟨τ, ⟨hp, hq⟩, hpos, hsmall⟩ :=
    ((hP.and hQ).and (hpos.and hsmall)).exists
  exact ⟨τ, hpos, hsmall, hp, hq⟩

/-- A genuine coefficient vector cannot be both nonzero in the kernel and
subject to injectivity at the same sufficiently small positive parameter. -/
theorem coefficient_kernel_contradiction
    (d : ℤ) (q m : ℕ) (a delta : ℝ)
    (B : ℝ → Matrix (JetIndex q m) (Column d (m : ℤ) a delta) ℂ)
    (hinjective : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Function.Injective (B τ).mulVec)
    (hkernel : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∃ v : Column d (m : ℤ) a delta → ℂ,
        v ≠ 0 ∧ (B τ).mulVec v = 0) : False := by
  obtain ⟨τ, _, _, hinj, v, hv, hzero⟩ :=
    exists_common_small_parameter _ _ hinjective hkernel (show (0 : ℝ) < 1 from zero_lt_one)
  exact hv (hinj (by simpa only [Matrix.mulVec_zero] using hzero))

end Nagata.Workers.W12

end

section

/-! Exact row identification and interpolation-to-rank implication for the finite
exponent matrix. Polynomial interpolation on the column set implies injectivity
of the matrix action. -/

noncomputable section
namespace Nagata.Workers.W12
open Nagata.W01 Nagata.FiniteExponents Nagata.Workers.W30

/-- The finite jet row labels enumerate exactly the monomials of `P_{q,m}`. -/
theorem jet_monomial_range (q m : ℕ) :
    Set.range (fun row : JetIndex q m => monomial row.1.val row.2.val) =
      {f | ∃ b < m, ∃ l < q * (m - b), f = monomial b l} := by
  ext f
  constructor
  · rintro ⟨⟨⟨b, hb⟩, ⟨l, hl⟩⟩, rfl⟩
    exact ⟨b, hb, l, hl, rfl⟩
  · rintro ⟨b, hb, l, hl, rfl⟩
    exact ⟨⟨⟨b, hb⟩, ⟨l, hl⟩⟩, rfl⟩

/-- Entrywise identification with evaluation rows, including the source order
`K^ell*j^b` rather than the polynomial-function convention `j^b*K^ell`. -/
theorem B0_eq_evaluationMatrix (d : ℤ) (q m : ℕ) (a delta : ℝ) :
    B0 d q m a delta =
      (fun row col => monomial row.1.val row.2.val
        (Nagata.W29.complexPoint col.val)) := by
  funext row col
  simp only [B0, monomial, Nagata.W29.complexPoint, mul_comm]

/-- Interpolation on the exponent column set implies injectivity of the matrix action. -/
theorem B0_mulVec_injective_of_interpolation (d : ℤ) (q m : ℕ) (a delta : ℝ)
    (hinterp : ∀ v : Nagata.W29.complexSet (exponentSet d (m : ℤ) a delta) → ℂ,
      ∃ p ∈ polynomialSpace q m,
        ∀ z : Nagata.W29.complexSet (exponentSet d (m : ℤ) a delta),
          planeEval p z.val = v z) :
    Function.Injective (B0 d q m a delta).mulVec := by
  rw [B0_eq_evaluationMatrix]
  apply evaluation_mulVec_injective
    (fun row : JetIndex q m => monomial row.1.val row.2.val)
    (fun col : Column d (m : ℤ) a delta => Nagata.W29.complexPoint col.val)
  intro target
  let e := columnComplexEquiv d (m : ℤ) a delta
  obtain ⟨p, hp, hvalues⟩ := hinterp (fun z => target (e.symm z))
  refine ⟨planeEval p, ?_, ?_⟩
  · rw [jet_monomial_range]
    exact planeEval_mem_monomialSpace hp
  · funext col
    have h := hvalues (e col)
    simpa only [e, columnComplexEquiv_val, Equiv.symm_apply_apply] using h

end Nagata.Workers.W12

end
end

section

/-!
# Full column rank of the manuscript's finite exponent matrix
-/

noncomputable section

namespace Nagata.Workers.W12

open Nagata.W01 Nagata.FiniteExponents Nagata.Workers.W30

/-- Full column rank of the actual finite exponent matrix, assuming only the
numeric parameter hypotheses used in the manuscript's polygon and integer count.
There is no interpolation, rank, span, geometric, or arbitrary-set hypothesis. -/
theorem B0_mulVec_injective (d : ℤ) (q m : ℕ) (rho a delta lam : ℝ)
    (ha : 0 < a) (hm : 0 < m) (hrho : 0 ≤ rho) (hdelta : 0 ≤ delta)
    (hlam : 0 < lam) (hlam1 : lam < 1)
    (hratio : 3 * ((d : ℝ) - 3 * (m : ℝ)) = (m : ℝ) * rho)
    (hslack : rho + delta * rho / 9 < lam * a - 9 * (1 - lam))
    (hcoef : 2 * a + a ^ 2 / 9 = (q : ℝ))
    (hmargin : 1 ≤ (q : ℝ) * (1 - lam) * m) :
    Function.Injective (B0 d q m a delta).mulVec := by
  apply B0_mulVec_injective_of_interpolation
  exact Nagata.W29.finite_exponent_interpolation
    d q m rho a delta lam ha hm hrho hdelta hlam hlam1 hratio hslack hcoef hmargin

end Nagata.Workers.W12

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_JetGerms
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Local holomorphic jets and finite jet noncancellation
-/

section

/-! Holomorphy on the common local disk follows directly from the checked
normal convergence of the actual finite exponential sums. This avoids requiring
a global-entire theorem when only the source's fixed chart is used. -/

noncomputable section
open Filter Topology

namespace Nagata.Workers.W11

open Nagata.W07 Nagata.W22

/-- For sufficiently small positive parameters the literal normalized theta
series is holomorphic on the fixed unit disk. The proof takes the locally
uniform limit of its actual finite sums of entire exponential functions. -/
theorem eventually_differentiableOn_normalizedThetaSeries_disk
    {α : Type*} {l : Filter α} {τ : α → ℝ} {n a K : ℝ} {ε : ℂ}
    (ha : 0 < a) (han : a < n) (hε : ‖ε‖ = 1)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ t in l, 0 < τ t) :
    ∀ᶠ t in l, DifferentiableOn ℂ (normalizedThetaSeries n a K ε (τ t))
      {x : ℂ | ‖x‖ < 1} := by
  have hsum := eventually_normalizedThetaSeries_partialSums
    (K := K) (R := 1) ha han hε zero_le_one hτ hτpos
  apply hsum.mono
  intro t ht
  have hlocal := (ht.mono (show {x : ℂ | ‖x‖ < 1} ⊆ {x : ℂ | ‖x‖ ≤ 1}
    from fun x hx => (show ‖x‖ < 1 from hx).le)).tendstoLocallyUniformlyOn
  have hfinite : ∀ S : Finset ℤ, DifferentiableOn ℂ
      (fun x => ∑ p ∈ S, normalizedThetaTerm n a K ε (τ t) p x)
      {x : ℂ | ‖x‖ < 1} := by
    intro S
    apply DifferentiableOn.fun_sum
    intro p _
    have hd : Differentiable ℂ (normalizedThetaTerm n a K ε (τ t) p) := by
      unfold normalizedThetaTerm
      exact (differentiable_const _).mul ((differentiable_const _).mul differentiable_id).cexp
    exact hd.differentiableOn
  exact hlocal.differentiableOn (Eventually.of_forall hfinite)
    (isOpen_lt continuous_norm continuous_const)

end Nagata.Workers.W11

end
end

section

/-!
# Actual mixed derivatives of separated local scalar expressions
-/

noncomputable section
open Filter Topology

namespace Nagata.Workers.W11

open Nagata.Workers.W12 Nagata.Workers.W30 Nagata.FiniteExponents

/-- The separated-variable formula, including zero derivative orders and zero
frequencies, holds for actual derivatives. -/
theorem mixedJetAtZero_separated (f : ℂ → ℂ) (j : ℂ) (ell b : ℕ) :
    mixedJetAtZero (fun x y => f x * Complex.exp (j * y)) ell b =
      iteratedDeriv ell f 0 * j ^ b := by
  have hy : (fun x => iteratedDeriv b (fun y => f x * Complex.exp (j * y)) 0) =
      fun x => f x * j ^ b := by
    funext x
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
    simp
  unfold mixedJetAtZero
  rw [hy, iteratedDeriv_mul_const_field]

/-- Coefficient derivative convergence implies entrywise convergence of the
actual mixed-derivative matrix to `B0`. -/
theorem tendsto_separatedJetMatrix_entries
    {α : Type*} {l : Filter α} (d : ℤ) (q m : ℕ) (a delta : ℝ)
    (coeff : α → Column d (m : ℤ) a delta → ℂ → ℂ)
    (hcoeff : ∀ col ell, Tendsto (fun t => iteratedDeriv ell (coeff t col) 0) l
      (𝓝 ((col.val.2 : ℂ) ^ ell))) :
    ∀ row col, Tendsto (fun t => separatedJetMatrix d q m a delta (coeff t) row col)
      l (𝓝 (B0 d q m a delta row col)) := by
  intro row col
  simpa only [separatedJetMatrix, mixedJetAtZero_separated, B0] using
    (hcoeff col row.2.val).mul_const ((col.val.1 : ℂ) ^ row.1.val)

end Nagata.Workers.W11

end
end

section

/-! Mixed jets depend only on the genuine local germ on a neighborhood of the
origin. This connects a local chart identity with the finite jet conditions. -/

open Filter Topology

namespace Nagata.Workers.W11

/-- Equality on a genuine neighborhood in ℂ² implies equality of every mixed
iterated derivative at the origin. No global identity is required. -/
theorem mixedJetAtZero_congr_of_eventuallyEq
    {F G : ℂ → ℂ → ℂ} (ell b : ℕ)
    (h : ∀ᶠ z : ℂ × ℂ in 𝓝 (0, 0), F z.1 z.2 = G z.1 z.2) :
    mixedJetAtZero F ell b = mixedJetAtZero G ell b := by
  have hp : ∀ᶠ z : ℂ × ℂ in (𝓝 0) ×ˢ (𝓝 0), F z.1 z.2 = G z.1 z.2 := by
    simpa only [nhds_prod_eq] using h
  have hi : (fun x => iteratedDeriv b (F x) 0) =ᶠ[𝓝 0]
      (fun x => iteratedDeriv b (G x) 0) :=
    hp.curry.mono fun x hx => Filter.EventuallyEq.iteratedDeriv_eq b hx
  exact Filter.EventuallyEq.iteratedDeriv_eq ell hi

end Nagata.Workers.W11

end

section

/-!
# Contradiction for the actual finite exponent and jet index sets
-/

noncomputable section
open Filter Topology

namespace Nagata.Workers.W11

open Nagata.Workers.W12 Nagata.Workers.W30 Nagata.FiniteExponents

/-- On the manuscript's actual finite index types, its numerical parameter
hypotheses and entrywise convergence give eventual injectivity. -/
theorem eventually_injective_finite_jet_matrix
    {α : Type*} {l : Filter α}
    (d : ℤ) (q m : ℕ) (rho a delta lam : ℝ)
    (ha : 0 < a) (hm : 0 < m) (hrho : 0 ≤ rho) (hdelta : 0 ≤ delta)
    (hlam : 0 < lam) (hlam1 : lam < 1)
    (hratio : 3 * ((d : ℝ) - 3 * (m : ℝ)) = (m : ℝ) * rho)
    (hslack : rho + delta * rho / 9 < lam * a - 9 * (1 - lam))
    (hcoef : 2 * a + a ^ 2 / 9 = (q : ℝ))
    (hmargin : 1 ≤ (q : ℝ) * (1 - lam) * m)
    (B : α → Matrix (JetIndex q m) (Column d (m : ℤ) a delta) ℂ)
    (hB : ∀ row col, Tendsto (fun t => B t row col) l
      (𝓝 ((col.val.2 : ℂ) ^ row.2.val * (col.val.1 : ℂ) ^ row.1.val))) :
    ∀ᶠ t in l, Function.Injective (B t).mulVec := by
  classical
  exact eventually_injective_of_injective_limit (B₀ := B0 d q m a delta) hB
    (B0_mulVec_injective d q m rho a delta lam ha hm hrho hdelta hlam hlam1
      hratio hslack hcoef hmargin)

end Nagata.Workers.W11

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_KernelBridges
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Identification of actual jets and polynomial section kernels
-/

section

/-! A genuine chart-local expression for each genuine section basis element
identifies the actual jet map with the finite separated mixed-derivative matrix.
No assumed equality of matrices is needed in this bridge. -/

noncomputable section
open Filter Topology Module
namespace Nagata.Workers.W12
open Nagata.W20 Nagata.Workers.W11 Nagata.Workers.W30 Nagata.FiniteExponents

/-- Local scalar formulas of actual basis elements prove every matrix entry.
It suffices to identify germs on a genuine neighborhood of the chart origin. -/
theorem actual_basisJetMatrix_eq_of_local_expressions
    {τ gammaL gammaP : ℂ} {d : ℤ} {q m : ℕ} {a delta : ℝ} {P : ℂ → ℂ}
    (hP : ∀ z, z ≠ 0 → DifferentiableAt ℂ P z) {z0 : ℂ} (hz0 : z0 ≠ 0)
    (e : Basis (Column d (m : ℤ) a delta) ℂ (ActualSection τ gammaL gammaP d m P))
    (coeff : Column d (m : ℤ) a delta → ℂ → ℂ)
    (hlocal : ∀ col, ∀ᶠ z : ℂ × ℂ in 𝓝 (0, 0),
      localScalar (e col) z0 z.1 z.2 =
        coeff col z.1 * Complex.exp ((col.val.1 : ℂ) * z.2)) :
    basisJetMatrix (K := ℂ) (V := ActualSection τ gammaL gammaP d m P) e (actualJetMap (τ := τ) (γL := gammaL) (γP := gammaP) (d := d) (m := m) hP hz0 q) =
      separatedJetMatrix d q m a delta coeff := by
  funext row col
  change actualJetMap (τ := τ) (γL := gammaL) (γP := gammaP) (d := d) (m := m) hP hz0 q (e col) row = _
  rw [actualJetMap_apply_eq_mixed_derivative]
  exact mixedJetAtZero_congr_of_eventuallyEq row.2.val row.1.val (hlocal col)

end Nagata.Workers.W12

end
end

section

noncomputable section
open Filter Topology Module
namespace Nagata.Workers.W12
open Nagata.W20 Nagata.Workers.W11 Nagata.Workers.W30 Nagata.FiniteExponents

/-- A nonzero genuine section in the actual jet kernel gives a nonzero vector
in the specified matrix kernel, through its genuine basis coordinates. -/
theorem actual_kernel_to_coefficients
    {τ gammaL gammaP : ℂ} {d : ℤ} {q m : ℕ} {a delta : ℝ} {P : ℂ → ℂ}
    (hP : ∀ z, z ≠ 0 → DifferentiableAt ℂ P z) {z0 : ℂ} (hz0 : z0 ≠ 0)
    (e : Basis (Column d (m : ℤ) a delta) ℂ (ActualSection τ gammaL gammaP d m P))
    (M : Matrix (JetIndex q m) (Column d (m : ℤ) a delta) ℂ)
    (hmatrix : basisJetMatrix (K := ℂ) (V := ActualSection τ gammaL gammaP d m P) e (actualJetMap hP hz0 q) = M)
    (F : ActualSection τ gammaL gammaP d m P)
    (hF : F ≠ 0) (hjet : actualJetMap hP hz0 q F = 0) :
    ∃ c : Column d (m : ℤ) a delta → ℂ, c ≠ 0 ∧ M.mulVec c = 0 := by
  obtain ⟨c, hc, hkernel⟩ := basisJetMatrix_nonzero_kernel (K := ℂ) (V := ActualSection τ gammaL gammaP d m P) e
    (actualJetMap hP hz0 q) F hF hjet
  exact ⟨c, hc, hmatrix ▸ hkernel⟩

end Nagata.Workers.W12

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_InfiniteProducts
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Uniform estimates and limits for infinite products
-/

section

/-! Finite products and powers preserve locally uniform convergence to one.
These facts combine the individual normalized theta factors in §03. -/
noncomputable section
open Filter Topology

namespace Nagata.W03

variable {α β R : Type*} [TopologicalSpace β] [NormedCommRing R]
  {l : Filter α} {s : Set β}

/-- A constant family of functions with value one converges locally uniformly. -/
theorem tendstoLocallyUniformlyOn_const_one :
    TendstoLocallyUniformlyOn (fun _ : α => fun _ : β => (1 : R))
      (fun _ => 1) l s :=
  (tendsto_const_nhds.tendstoUniformlyOn_const s).tendstoLocallyUniformlyOn

/-- A fixed natural power of a family converging locally uniformly to one has
the same limit. No pointwise differentiability premise is needed. -/
theorem tendstoLocallyUniformlyOn_pow_one {F : α → β → R}
    (hF : TendstoLocallyUniformlyOn F (fun _ => 1) l s) (c : ℕ) :
    TendstoLocallyUniformlyOn (fun a x => F a x ^ c) (fun _ => 1) l s := by
  induction c with
  | zero => simpa using (tendstoLocallyUniformlyOn_const_one (R := R) (l := l) (s := s))
  | succ c ih =>
    simpa only [pow_succ, Pi.mul_def, one_mul] using
      ih.mul₀ hF continuousOn_const continuousOn_const

/-- Every finite product of families tending locally uniformly to one tends
locally uniformly to one, including the empty product. -/
theorem tendstoLocallyUniformlyOn_finset_prod_one {ι : Type*}
    (T : Finset ι) {F : ι → α → β → R}
    (hF : ∀ i ∈ T, TendstoLocallyUniformlyOn (F i) (fun _ => 1) l s) :
    TendstoLocallyUniformlyOn (fun a x => ∏ i ∈ T, F i a x) (fun _ => 1) l s := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (tendstoLocallyUniformlyOn_const_one (R := R) (l := l) (s := s))
  | @insert i T hi ih =>
    have hFi := hF i (Finset.mem_insert_self i T)
    have hFT : ∀ j ∈ T, TendstoLocallyUniformlyOn (F j) (fun _ => 1) l s :=
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.prod_insert hi, Pi.mul_def, one_mul] using
      hFi.mul₀ (ih hFT) continuousOn_const continuousOn_const

end Nagata.W03

end
end

section

/-!
# Quantitative convergence of products close to one
-/
noncomputable section
open Filter Topology

namespace Nagata.W03

/-- Infinite-product version of the finite product estimate. -/
theorem norm_tprod_one_add_sub_one_le {ι R : Type*}
    [NormedCommRing R] [NormOneClass R] [CompleteSpace R]
    {u : ι → R} (hu : Summable (fun i => ‖u i‖)) :
    ‖(∏' i, (1 + u i)) - 1‖ ≤ Real.exp (∑' i, ‖u i‖) - 1 := by
  have hp : Tendsto (fun t : Finset ι => ∏ i ∈ t, (1 + u i)) atTop
      (𝓝 (∏' i, (1 + u i))) := (multipliable_one_add_of_summable hu).hasProd
  have hs : Tendsto (fun t : Finset ι => ∑ i ∈ t, ‖u i‖) atTop
      (𝓝 (∑' i, ‖u i‖)) := hu.hasSum
  have hl := (hp.sub (tendsto_const_nhds (x := (1 : R)))).norm
  have hr := ((Real.continuous_exp.tendsto _).comp hs).sub (tendsto_const_nhds (x := (1 : ℝ)))
  exact le_of_tendsto_of_tendsto' hl hr (fun t => t.norm_prod_one_add_sub_one_le u)

/-- A scalar upper bound on the norm sum bounds the infinite product's error. -/
theorem norm_tprod_one_add_sub_one_le_of_tsum_norm_le {ι R : Type*}
    [NormedCommRing R] [NormOneClass R] [CompleteSpace R]
    {u : ι → R} {B : ℝ} (hu : Summable (fun i => ‖u i‖))
    (hB : (∑' i, ‖u i‖) ≤ B) :
    ‖(∏' i, (1 + u i)) - 1‖ ≤ Real.exp B - 1 :=
  (norm_tprod_one_add_sub_one_le hu).trans
    (sub_le_sub_right (Real.exp_le_exp.mpr hB) 1)

/-- Uniform vanishing of a scalar bound on total norms makes the actual products
converge uniformly to one. Summability and bounds need hold only eventually. -/
theorem tendstoUniformlyOn_tprod_one_add_of_tsum_norm_le
    {α β ι R : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R]
    {l : Filter α} {s : Set β} {u : α → ι → β → R} {B : α → ℝ}
    (hB : Tendsto B l (𝓝 0))
    (hsum : ∀ᶠ a in l, ∀ x ∈ s, Summable (fun i => ‖u a i x‖))
    (hbound : ∀ᶠ a in l, ∀ x ∈ s, (∑' i, ‖u a i x‖) ≤ B a) :
    TendstoUniformlyOn (fun a x => ∏' i, (1 + u a i x)) (fun _ => 1) l s := by
  have hlim : Tendsto (fun a => Real.exp (B a) - 1) l (𝓝 0) := by
    simpa using ((Real.continuous_exp.tendsto 0).comp hB).sub
      (tendsto_const_nhds (x := (1 : ℝ)))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hsmall : ∀ᶠ a in l, Real.exp (B a) - 1 < ε :=
    hlim.eventually (gt_mem_nhds hε)
  filter_upwards [hsum, hbound, hsmall] with a hs hb he x hx
  have hnorm := (norm_tprod_one_add_sub_one_le_of_tsum_norm_le
    (hs x hx) (hb x hx)).trans_lt he
  simpa only [dist_eq_norm, norm_sub_rev] using hnorm

end Nagata.W03

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaLimits
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Marked theta products and scalar-basis degeneration
-/

section

/-! Degeneration of the actual theta product in the common logarithmic chart. -/
noncomputable section
open Filter Topology

namespace Nagata.W22
open Nagata.W21

/-- The nonconstant product factors have one summable geometric majorant on a disk. -/
theorem scaledThetaPositive_factor_norm_le {a τ R : ℝ} {δ x : ℂ}
    (hτ : 0 ≤ τ) (hτhalf : τ ≤ 1 / 2) (hδ : ‖δ‖ ≤ 1)
    (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (t : ℕ) :
    ‖-((τ : ℂ) ^ t * (((τ ^ a : ℝ) : ℂ) * Complex.exp (δ * x)))‖ ≤
      (1 / 2 : ℝ) ^ t * (τ ^ a * Real.exp R) := by
  have he : ‖Complex.exp (δ * x)‖ ≤ Real.exp R := by
    apply (Complex.norm_exp_le_exp_norm _).trans
    apply Real.exp_le_exp.mpr
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hδ hR).trans_eq (one_mul R))
  simp only [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hτ, abs_of_nonneg (Real.rpow_nonneg hτ _)]
  exact mul_le_mul (pow_le_pow_left₀ hτ hτhalf t)
    (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hτ _))
    (mul_nonneg (Real.rpow_nonneg hτ _) (norm_nonneg _)) (by positivity)

/-- Each half-product tends uniformly to one on a fixed disk when `a>0`. -/
theorem tendstoUniformlyOn_scaledThetaPositive
    {α : Type*} {l : Filter α} {τ : α → ℝ} {a R : ℝ} {δ : ℂ}
    (ha : 0 < a) (hδ : ‖δ‖ ≤ 1) (hR : 0 ≤ R)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) :
    TendstoUniformlyOn (fun j => scaledThetaPositive a δ (τ j)) (fun _ => 1)
      l {x : ℂ | ‖x‖ ≤ R} := by
  let u : α → ℕ → ℂ → ℂ := fun j t x =>
    -((τ j : ℂ) ^ t * (((τ j ^ a : ℝ) : ℂ) * Complex.exp (δ * x)))
  let B : α → ℝ := fun j => 2 * (τ j ^ a * Real.exp R)
  have hp := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.comp hτ
  have hB : Tendsto B l (𝓝 0) := by
    simpa only [B, Function.comp_def, Real.zero_rpow ha.ne', zero_mul, mul_zero] using
      (hp.mul_const (Real.exp R)).const_mul 2
  have hhalf : ∀ᶠ j in l, τ j < 1 / 2 := hτ.eventually (gt_mem_nhds (by norm_num))
  have hg : Summable (fun t : ℕ => (1 / 2 : ℝ) ^ t) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : ∀ᶠ j in l, ∀ x ∈ {x : ℂ | ‖x‖ ≤ R}, Summable (fun t => ‖u j t x‖) := by
    filter_upwards [hτpos, hhalf] with j hj hh x hx
    exact (hg.mul_right (τ j ^ a * Real.exp R)).of_nonneg_of_le (fun t => norm_nonneg _)
      (fun t => scaledThetaPositive_factor_norm_le hj.le hh.le hδ hR hx t)
  have hbound : ∀ᶠ j in l, ∀ x ∈ {x : ℂ | ‖x‖ ≤ R}, (∑' t, ‖u j t x‖) ≤ B j := by
    filter_upwards [hτpos, hhalf, hsum] with j hj hh hs x hx
    calc
      _ ≤ ∑' t : ℕ, (1 / 2 : ℝ) ^ t * (τ j ^ a * Real.exp R) :=
        (hs x hx).tsum_le_tsum
          (fun t => scaledThetaPositive_factor_norm_le hj.le hh.le hδ hR hx t)
          (hg.mul_right _)
      _ = B j := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num [B]
  have h := Nagata.W03.tendstoUniformlyOn_tprod_one_add_of_tsum_norm_le hB hsum hbound
  unfold scaledThetaPositive thetaPositive
  simpa only [u, sub_eq_add_neg] using h

/-- Local-uniform version of the same actual half-product degeneration. -/
theorem tendstoLocallyUniformlyOn_scaledThetaPositive
    {α : Type*} {l : Filter α} {τ : α → ℝ} {a : ℝ} {δ : ℂ}
    (ha : 0 < a) (hδ : ‖δ‖ ≤ 1)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) :
    TendstoLocallyUniformlyOn (fun j => scaledThetaPositive a δ (τ j))
      (fun _ => 1) l Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro S hS hSc
  obtain ⟨R, hR⟩ := hSc.exists_bound_of_continuousOn (f := fun x : ℂ => x) continuous_id.continuousOn
  apply (tendstoUniformlyOn_scaledThetaPositive ha hδ (le_max_right R 0) hτ hτpos).mono
  intro x hx
  exact (hR x hx).trans (le_max_left R 0)

/-- The two source halves after the common-chart substitution. -/
theorem shiftedThetaProduct_eq_halves {τ : ℝ} (hτ : 0 < τ) (a : ℝ) (x : ℂ) :
    shiftedThetaProduct a τ x = scaledThetaPositive a 1 τ x *
      scaledThetaPositive (1 - a) (-1) τ x := by
  unfold shiftedThetaProduct thetaProduct scaledThetaPositive
  simp only [one_mul, neg_one_mul, mul_inv_rev, ← Complex.exp_neg]
  congr 2
  rw [Real.rpow_sub hτ, Real.rpow_one, Complex.ofReal_div]
  ring

/-- The complete theta factor tends locally uniformly to one if `0<a<1`. -/
theorem tendstoLocallyUniformlyOn_shiftedThetaProduct
    {α : Type*} {l : Filter α} {τ : α → ℝ} {a : ℝ}
    (ha : 0 < a) (haone : a < 1)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) :
    TendstoLocallyUniformlyOn (fun j => shiftedThetaProduct a (τ j))
      (fun _ => 1) l Set.univ := by
  have hp := tendstoLocallyUniformlyOn_scaledThetaPositive (δ := (1 : ℂ)) ha (by simp) hτ hτpos
  have hm := tendstoLocallyUniformlyOn_scaledThetaPositive (δ := (-1 : ℂ))
    (sub_pos.mpr haone) (by simp) hτ hτpos
  have h := hp.mul₀ hm continuousOn_const continuousOn_const
  apply (show TendstoLocallyUniformlyOn
    (fun j x => scaledThetaPositive a 1 (τ j) x * scaledThetaPositive (1 - a) (-1) (τ j) x)
    (fun _ => (1 : ℂ)) l Set.univ by simpa only [Pi.mul_def, mul_one] using h).congr_inseparable
  filter_upwards [hτpos] with j hj x hx
  exact .of_eq (shiftedThetaProduct_eq_halves hj a x).symm

end Nagata.W22

end
end

section

/-! The actual nine-mark product, its powers, and the positive-degree second
basis block. All convergence assumptions are proved for these explicit functions. -/
noncomputable section
open Filter Topology

namespace Nagata.W22

/-- Every shifted theta factor is entire in the logarithmic coordinate. -/
theorem shiftedThetaProduct_differentiable {τ : ℝ}
    (hτ : 0 < τ) (hτone : τ < 1) (a : ℝ) :
    Differentiable ℂ (shiftedThetaProduct a τ) := by
  have ht : ‖(τ : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hτ] using hτone
  intro x
  have hz : ((τ ^ a : ℝ) : ℂ) * Complex.exp x ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hτ a).ne') (Complex.exp_ne_zero x)
  exact (Nagata.W21.thetaProduct_differentiableAt ht hz).comp x
    ((Complex.hasDerivAt_exp x).const_mul ((τ ^ a : ℝ) : ℂ)).differentiableAt

/-- The nine-factor product is entire in the logarithmic coordinate. -/
theorem markedPi_differentiable {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (a : Fin 9 → ℝ) : Differentiable ℂ (markedPi a τ) := by
  exact Differentiable.fun_finsetProd fun i hi => shiftedThetaProduct_differentiable hτ hτone (a i)

/-- The full product tends locally uniformly to one, with all nine marks present. -/
theorem tendstoLocallyUniformlyOn_markedPi
    {α : Type*} {l : Filter α} {τ : α → ℝ} {a : Fin 9 → ℝ}
    (ha : ∀ i, 0 < a i) (haone : ∀ i, a i < 1)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) :
    TendstoLocallyUniformlyOn (fun j => markedPi a (τ j)) (fun _ => 1) l Set.univ := by
  exact Nagata.W03.tendstoLocallyUniformlyOn_finset_prod_one Finset.univ
    (fun i hi => tendstoLocallyUniformlyOn_shiftedThetaProduct (ha i) (haone i) hτ hτpos)

/-- Every fixed nonnegative power of `Π` tends locally uniformly to one. -/
theorem tendstoLocallyUniformlyOn_markedPi_pow
    {α : Type*} {l : Filter α} {τ : α → ℝ} {a : Fin 9 → ℝ}
    (ha : ∀ i, 0 < a i) (haone : ∀ i, a i < 1)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) (e : ℕ) :
    TendstoLocallyUniformlyOn (fun j x => markedPi a (τ j) x ^ e) (fun _ => 1) l Set.univ := by
  exact Nagata.W03.tendstoLocallyUniformlyOn_pow_one
    (tendstoLocallyUniformlyOn_markedPi ha haone hτ hτpos) e

/-- The degree-zero tip is retained: the coefficient `Π^e` has jets tending to
those of the constant function one, including its zeroth jet. -/
theorem tendsto_iteratedDeriv_markedPi_pow_zero
    {α : Type*} {l : Filter α} {τ : α → ℝ} {marks : Fin 9 → ℝ}
    (hmarks : ∀ i, 0 < marks i) (hmarksone : ∀ i, marks i < 1)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) (e c : ℕ) :
    Tendsto (fun j => iteratedDeriv c (fun x => markedPi marks (τ j) x ^ e) 0)
      l (𝓝 ((0 : ℂ) ^ c)) := by
  have hf := tendstoLocallyUniformlyOn_markedPi_pow hmarks hmarksone hτ hτpos e
  have hone : ∀ᶠ j in l, τ j < 1 := hτ.eventually (gt_mem_nhds zero_lt_one)
  have hd : ∀ᶠ j in l, DifferentiableOn ℂ (fun x => markedPi marks (τ j) x ^ e) Set.univ := by
    filter_upwards [hτpos, hone] with j hj ho
    exact ((markedPi_differentiable hj ho marks).pow e).differentiableOn
  have h := (tendstoLocallyUniformlyOn_iteratedDeriv hf hd isOpen_univ c).tendsto_at
    (a := (0 : ℂ)) (Set.mem_univ _)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  cases c <;> simp [iteratedDeriv_const]

end Nagata.W22

end
end

section

/-! Exact moving-center evaluation of the genuine nine-mark section. -/
noncomputable section
namespace Nagata.W22

/-- Evaluating the genuine section on the moving exponential chart gives exactly
the scalar nine-factor product used in the jet limit. -/
theorem rayMarkedSection_centered {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
    (ξ : Fin 9 → ℝ) (x₀ : ℝ) (x : ℂ) :
    (rayMarkedSection hτ hτone ξ).val (((τ ^ x₀ : ℝ) : ℂ) * Complex.exp x) =
      markedPi (fun i => x₀ - ξ i) τ x := by
  have hz : ((τ ^ x₀ : ℝ) : ℂ) * Complex.exp x ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hτ x₀).ne')
      (Complex.exp_ne_zero x)
  unfold rayMarkedSection
  rw [Nagata.W08.markedThetaSection_apply _ _ _ _ hz]
  unfold Nagata.W21.markedThetaProduct markedPi shiftedThetaProduct
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  rw [Real.rpow_sub hτ, Complex.ofReal_div]
  ring

end Nagata.W22

end
end

section

noncomputable section
open Filter Topology
namespace Nagata.W22

/-- The complete positive-degree coefficient block has the required local limit. -/
theorem tendstoLocallyUniformlyOn_multipliedThetaCoefficient
    {α : Type*} {l : Filter α} {τ : α → ℝ} {marks : Fin 9 → ℝ}
    {n a K : ℝ} {ε : ℂ}
    (hmarks : ∀ i, 0 < marks i) (hmarksone : ∀ i, marks i < 1)
    (ha : 0 < a) (han : a < n) (hε : ‖ε‖ = 1)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) (e : ℕ) :
    TendstoLocallyUniformlyOn (fun j => multipliedThetaCoefficient marks n a K ε e (τ j))
      (fun x => Complex.exp ((K : ℂ) * x)) l Set.univ := by
  have hp := tendstoLocallyUniformlyOn_markedPi_pow hmarks hmarksone hτ hτpos e
  have ht := tendstoLocallyUniformlyOn_normalizedThetaSeries (K := K) ha han hε hτ hτpos
  unfold multipliedThetaCoefficient
  simpa only [Pi.mul_def, one_mul] using hp.mul₀ ht continuousOn_const
    ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)

/-- Derivative limits for the complete positive-degree second block at the jet origin. -/
theorem tendsto_iteratedDeriv_multipliedThetaCoefficient_zero
    {α : Type*} {l : Filter α} {τ : α → ℝ} {marks : Fin 9 → ℝ}
    {n a K : ℝ} {ε : ℂ}
    (hmarks : ∀ i, 0 < marks i) (hmarksone : ∀ i, marks i < 1)
    (ha : 0 < a) (han : a < n) (hε : ‖ε‖ = 1)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j) (e c : ℕ) :
    Tendsto (fun j => iteratedDeriv c (multipliedThetaCoefficient marks n a K ε e (τ j)) 0)
      l (𝓝 ((K : ℂ) ^ c)) := by
  have hf := tendstoLocallyUniformlyOn_multipliedThetaCoefficient (K := K)
    hmarks hmarksone ha han hε hτ hτpos e
  have hone : ∀ᶠ j in l, τ j < 1 := hτ.eventually (gt_mem_nhds zero_lt_one)
  have htheta := Nagata.Workers.W11.eventually_differentiableOn_normalizedThetaSeries_disk
    (K := K) ha han hε hτ hτpos
  have hd : ∀ᶠ j in l, DifferentiableOn ℂ
      (multipliedThetaCoefficient marks n a K ε e (τ j)) {x : ℂ | ‖x‖ < 1} := by
    filter_upwards [hτpos, hone, htheta] with j hj ho ht
    exact (((markedPi_differentiable hj ho marks).pow e).differentiableOn).mul ht
  have h := (tendstoLocallyUniformlyOn_iteratedDeriv
    (hf.mono (Set.subset_univ _)) hd (isOpen_lt continuous_norm continuous_const) c).tendsto_at
    (a := (0 : ℂ)) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
  simpa only [iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero, mul_one] using h

end Nagata.W22

end
end

section

noncomputable section
open Filter Topology

namespace Nagata.W22
open Nagata.FiniteExponents

/-- Every genuine scalar coefficient has the expected limiting x-jets. -/
theorem tendsto_iteratedDeriv_basisCoefficient_zero
    {α : Type*} {l : Filter α} {τ : α → ℝ} {d m : ℤ} {ρ Δ : ℝ}
    {marks : Fin 9 → ℝ}
    (hmarks : ∀ i, 0 < marks i) (hmarksone : ∀ i, marks i < 1)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ j in l, 0 < τ j)
    (col : Column d m ρ Δ) (c : ℕ) :
    Tendsto (fun t => iteratedDeriv c (basisCoefficient d m ρ Δ marks (τ t) col) 0)
      l (𝓝 ((col.val.2 : ℂ) ^ c)) := by
  rcases col with ⟨⟨j, K⟩, hcol⟩
  change (j, K) ∈ exponentSet d m ρ Δ at hcol
  rcases mem_exponentSet_iff.mp hcol with hfirst | hsecond | hzero
  · rcases hfirst with ⟨hj0, hjm, hlo, hhi⟩
    simp only [basisCoefficient, ite_eq_left hjm]
    have hε : ‖(-1 : ℂ) ^ (m - j)‖ = 1 := by simp
    simpa using tendsto_iteratedDeriv_normalizedThetaSeries_zero
      (a := (K : ℝ) - firstLower d m j ρ Δ)
      (n := (commonDegree d m : ℝ)) (K := (K : ℝ))
      (by linarith) (by linarith) hε hτ hτpos c
  · rcases hsecond with ⟨hmj, hjd, hdpos, hlo, hhi⟩
    simp only [basisCoefficient, ite_eq_right (not_le.mpr hmj), ite_eq_left hdpos]
    simpa using tendsto_iteratedDeriv_multipliedThetaCoefficient_zero hmarks hmarksone
      (a := (K : ℝ) - secondLower d j ρ Δ)
      (n := (sourceDegree d j : ℝ)) (K := (K : ℝ))
      (by linarith) (by linarith) (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top : ‖(1 : ℂ)‖ = 1) hτ hτpos
      (Int.toNat (j - m)) c
  · rcases hzero with ⟨hmj, hjd, hd0, rfl⟩
    simp only [basisCoefficient, ite_eq_right (not_le.mpr hmj), hd0, lt_self_iff_false, ite_false, if_false]
    simpa only [Int.cast_zero] using tendsto_iteratedDeriv_markedPi_pow_zero hmarks hmarksone hτ hτpos
      (Int.toNat (j - m)) c

end Nagata.W22

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ThetaMatrices
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Theta jet matrices and their basis data
-/

section

noncomputable section
open Filter Topology
namespace Nagata.Workers.W11
open Nagata.Workers.W12 Nagata.Workers.W30 Nagata.FiniteExponents

/-- Entrywise convergence of the literal theta jet matrix, with no assumed
derivative convergence: that input is discharged by the scalar analytic theorem. -/
theorem tendsto_thetaJetMatrix_entries
    {α : Type*} {l : Filter α} {τ : α → ℝ}
    (d : ℤ) (q m : ℕ) (a delta : ℝ) (marks : Fin 9 → ℝ)
    (hmarks : ∀ i, 0 < marks i) (hmarksone : ∀ i, marks i < 1)
    (hτ : Tendsto τ l (𝓝 0)) (hτpos : ∀ᶠ t in l, 0 < τ t) :
    ∀ row col, Tendsto (fun t => thetaJetMatrix d q m a delta marks (τ t) row col)
      l (𝓝 (B0 d q m a delta row col)) := by
  exact tendsto_separatedJetMatrix_entries d q m a delta
    (fun t => Nagata.W22.basisCoefficient d (m : ℤ) a delta marks (τ t))
    (Nagata.W22.tendsto_iteratedDeriv_basisCoefficient_zero hmarks hmarksone hτ hτpos)

end Nagata.Workers.W11

end
end

section

/-!
# Literal theta-coefficient jet matrix
-/

noncomputable section
open Filter Topology

namespace Nagata.Workers.W11

open Nagata.Workers.W12 Nagata.Workers.W30 Nagata.FiniteExponents

theorem eventually_injective_thetaJetMatrix
    (d : ℤ) (q m : ℕ) (rho a delta lam : ℝ)
    (ha : 0 < a) (hm : 0 < m) (hrho : 0 ≤ rho) (hdelta : 0 ≤ delta)
    (hlam : 0 < lam) (hlam1 : lam < 1)
    (hratio : 3 * ((d : ℝ) - 3 * (m : ℝ)) = (m : ℝ) * rho)
    (hslack : rho + delta * rho / 9 < lam * a - 9 * (1 - lam))
    (hcoef : 2 * a + a ^ 2 / 9 = (q : ℝ))
    (hmargin : 1 ≤ (q : ℝ) * (1 - lam) * m)
    (marks : Fin 9 → ℝ)
    (hmarks : ∀ i, 0 < marks i) (hmarksone : ∀ i, marks i < 1) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), Function.Injective (thetaJetMatrix d q m a delta marks τ).mulVec := by
  classical
  apply eventually_injective_finite_jet_matrix d q m rho a delta lam
    ha hm hrho hdelta hlam hlam1 hratio hslack hcoef hmargin
    (thetaJetMatrix d q m a delta marks)
  exact tendsto_thetaJetMatrix_entries d q m a delta marks hmarks hmarksone
    (tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin

end Nagata.Workers.W11

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_ScaledMatrices
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Scaled theta jet matrices and noncancellation
-/

section

/-! Parameter choices for the three-branch scalar jet matrix. The nine point
exponents x_i are converted to offsets 1/2−x_i in the theta products. -/
noncomputable section
open Filter Topology
open scoped BigOperators
namespace Nagata.W29

theorem exists_scaled_thetaJetMatrix_source_data
    (r d m : ℕ) (hr : 10 ≤ r) (hm : 0 < m)
    (hlow : 3 < (d : ℝ) / m) (hupp : (d : ℝ) / m < Real.sqrt r) :
    ∃ (n : ℕ) (delta : ℝ) (x : Fin 9 → ℝ),
      0 < n ∧ 0 < delta ∧ delta < 1 / 2 ∧
      Function.Injective x ∧ (∀ i, 0 < x i ∧ x i < 1 / 2) ∧
      (∑ i : Fin 9, sourceOffsets x i) = delta ∧
      (∀ j : ℤ, 0 ≤ j → j ≤ ((n * m : ℕ) : ℤ) →
        Nagata.FiniteExponents.firstLower ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
          j (3 * (Real.sqrt r - 3)) delta ∉ Set.range (Int.cast : ℤ → ℝ)) ∧
      (∀ j : ℤ, ((n * m : ℕ) : ℤ) < j → j ≤ ((n * d : ℕ) : ℤ) / 3 →
        0 < ((n * d : ℕ) : ℤ) - 3 * j →
        Nagata.FiniteExponents.secondLower ((n * d : ℕ) : ℤ) j
          (3 * (Real.sqrt r - 3)) delta ∉ Set.range (Int.cast : ℤ → ℝ)) ∧
      (Nagata.FiniteExponents.exponentSet ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
        (3 * (Real.sqrt r - 3)) delta).Nonempty ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), Function.Injective
        (Nagata.Workers.W11.thetaJetMatrix ((n * d : ℕ) : ℤ) (r - 9) (n * m)
          (3 * (Real.sqrt r - 3)) delta (sourceOffsets x) τ).mulVec := by
  obtain ⟨n, D, M, q, rho, a, h, lam, delta, eta, x,
    hn, hD, hM, hq, hDpos, hMpos, hqpos, hindex, hratio, hrhodef, hadef,
    hhdef, hhrho, hrhopos, hrhogap, hapos, hhpos, hcoef, hlam0, hlam1,
    hgap, hmargin, hdelta0, hdeltaHalf, hslack, hnonint1, hnonint2,
    hxinj, hxbounds, hxsum, hxsum2, heta, heta2⟩ :=
    Nagata.Workers.W05.exists_scaled_parameters r d m hr hm hlow hupp
  subst D
  subst M
  subst q
  subst a
  have hfirst := Nagata.Workers.W05.firstLower_nonintegral_of_fin
    (n * d) (n * m) (3 * (Real.sqrt r - 3)) delta
    (by simpa only [hhdef] using hnonint1)
  have hsecond := Nagata.Workers.W05.secondLower_nonintegral_of_fin
    (n * d) (n * m) (3 * (Real.sqrt r - 3)) delta
    (by simpa only [hhdef] using hnonint2)
  have hdegreeR : 3 * ((n * m : ℕ) : ℝ) < ((n * d : ℕ) : ℝ) := by
    linarith [hhdef, hhpos]
  have hdegreeZ : 3 * ((n * m : ℕ) : ℤ) < ((n * d : ℕ) : ℤ) := by
    exact_mod_cast hdegreeR
  have hnonempty := Nagata.FiniteExponents.exponentSet_nonempty
    (by positivity : (0 : ℤ) ≤ ((n * m : ℕ) : ℤ)) hdegreeZ
    (hfirst 0 le_rfl (by positivity))
  refine ⟨n, delta, x, hn, hdelta0, hdeltaHalf, hxinj, hxbounds,
    sourceOffsets_sum x delta hxsum, hfirst, hsecond, hnonempty, ?_⟩
  exact Nagata.Workers.W11.eventually_injective_thetaJetMatrix
    ((n * d : ℕ) : ℤ) (r - 9) (n * m) rho (3 * (Real.sqrt r - 3)) delta lam
    hapos hMpos hrhopos.le hdelta0.le hlam0 hlam1
    (by simpa only [Int.cast_natCast] using hhdef.symm.trans hhrho)
    hslack hcoef hmargin (sourceOffsets x)
    (fun i => (sourceOffsets_bounds x hxbounds i).1)
    (fun i => lt_trans (sourceOffsets_bounds x hxbounds i).2 (by norm_num))

end Nagata.W29

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_DividedFamilies
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.Workers.W17.affineCoordinateMotion_eval
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Divided analytic families, moving centres, and specialization jets; Local graph representation of inverse normal charts
-/

section

noncomputable section
namespace Nagata.Workers.W28
open scoped BigOperators

theorem normalFamilyArgument_analyticAt (z : ℂ × ComplexPlane) :
    AnalyticAt ℂ normalFamilyArgument z := by
  have hs := (ContinuousLinearMap.fst ℂ ℂ ComplexPlane).analyticAt z
  have hq := (ContinuousLinearMap.snd ℂ ℂ ComplexPlane).analyticAt z
  have hu := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt z.2).comp hq
  have hw := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z.2).comp hq
  exact hu.prod (hs.mul hw)

/-- Joint holomorphy of the actual divided normal family follows from actual
holomorphy of the inverse chart at its argument. -/
theorem dividedAnalyticFamily_analyticAt
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (u : ℕ) (κ : ComplexPlane → ComplexPlane) (z : ℂ × ComplexPlane)
    (hκ : AnalyticAt ℂ κ (normalFamilyArgument z)) :
    AnalyticAt ℂ (dividedAnalyticFamily I j R u κ) z := by
  have hs := (ContinuousLinearMap.fst ℂ ℂ ComplexPlane).analyticAt z
  have hq := (ContinuousLinearMap.snd ℂ ℂ ComplexPlane).analyticAt z
  have hw := ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt z.2).comp hq
  have hc := hκ.comp (normalFamilyArgument_analyticAt z)
  apply I.analyticAt_fun_sum
  intro α hα
  exact ((hs.pow (α + j α - u)).mul (hw.pow (j α))).mul
    ((planePolynomialEval_analyticAt (R α) (κ (normalFamilyArgument z))).comp (f := κ ∘ normalFamilyArgument) hc)

/-- Exact scalar factorization of the original G-adic family in normal coordinates. -/
theorem originalFamily_eq_power_mul_divided
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (G : MvPolynomial (Fin 2) ℂ) (κ : ComplexPlane → ComplexPlane)
    (z : ℂ × ComplexPlane)
    (hG : planePolynomialEval G (κ (normalFamilyArgument z)) = z.1 * z.2.2) :
    (∑ α ∈ I, z.1 ^ α * planePolynomialEval G (κ (normalFamilyArgument z)) ^ j α *
      planePolynomialEval (R α) (κ (normalFamilyArgument z))) =
      z.1 ^ u * dividedAnalyticFamily I j R u κ z := by
  classical
  unfold dividedAnalyticFamily
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  have hw : u + (α + j α - u) = α + j α := Nat.add_sub_of_le (hmin α hα)
  rw [hG, mul_pow]
  simp only [← mul_assoc, ← pow_add, hw]

/-- The actual central value is the initial normal polynomial with the
remainder polynomials restricted through the chart at normal coordinate zero. -/
theorem dividedAnalyticFamily_zero
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (κ : ComplexPlane → ComplexPlane) (q : ComplexPlane) :
    dividedAnalyticFamily I j R u κ (0, q) =
      ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * planePolynomialEval (R α) (κ (q.1, 0)) := by
  classical
  unfold dividedAnalyticFamily
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro α hα
  by_cases heq : α + j α = u
  · simp [heq, normalFamilyArgument]
  · have hpos : 0 < α + j α - u := Nat.sub_pos_of_lt
      (lt_of_le_of_ne (hmin α hα) (Ne.symm heq))
    simp [heq, zero_pow (Nat.ne_of_gt hpos)]

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology

theorem dividedNormalCenter_zero (G : ComplexPlane → ℂ)
    (L : ComplexPlane →L[ℂ] ℂ) (p V : ComplexPlane) :
    dividedNormalCenter G L p V 0 = (p.1, L V) := by
  simp [dividedNormalCenter, dividedNormalCoordinate]

theorem dividedNormalCenter_continuousAt
    (G : ComplexPlane → ℂ) (L : ComplexPlane →L[ℂ] ℂ) (p V : ComplexPlane)
    (hG : HasFDerivAt G L p) (hp : G p = 0) :
    ContinuousAt (dividedNormalCenter G L p V) 0 := by
  have hn : ContinuousAt (dividedNormalCoordinate G L p V) 0 :=
    continuousAt_update_same.mpr (normal_equation_affine_velocity_limit G L p V hG hp)
  exact ((continuous_const.add (continuous_id.smul continuous_const)).fst.continuousAt).prodMk hn

/-- Away from zero the rescaled divided center is exactly the actual normal
chart image of the moving affine point. -/
theorem scale_dividedNormalCenter
    (G : MvPolynomial (Fin 2) ℂ) (L : ComplexPlane →L[ℂ] ℂ)
    (p V : ComplexPlane) (s : ℂ) (hs : s ≠ 0) :
    analyticNormalScale s (dividedNormalCenter (planePolynomialEval G) L p V s) =
      polynomialNormalCoordinates G (p + s • V) := by
  ext <;> simp [analyticNormalScale, dividedNormalCenter, dividedNormalCoordinate,
    polynomialNormalCoordinates, hs]

/-- The actual moving point is recovered by the inverse chart at the divided
normal center, wherever that moving point lies in the chart source. -/
theorem inverse_at_dividedNormalCenter
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (L : ComplexPlane →L[ℂ] ℂ) (p V : ComplexPlane) (s : ℂ) (hs : s ≠ 0)
    (hsource : p + s • V ∈ e.source) :
    e.symm (analyticNormalScale s (dividedNormalCenter (planePolynomialEval G) L p V s)) =
      p + s • V := by
  rw [scale_dividedNormalCenter G L p V s hs, ← he]
  exact e.left_inv hsource

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology

/-- Actual affine motions remain inside the chosen normal chart near zero,
and their rescaled center lies in the inverse chart's analytic neighborhood. -/
theorem eventually_divided_center_chart_conditions
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (L : ComplexPlane →L[ℂ] ℂ) (p V : ComplexPlane)
    (hp : p ∈ e.source) (hi : AnalyticAt ℂ e.symm (e p)) :
    ∀ᶠ s : ℂ in 𝓝 0, s ≠ 0 →
      p + s • V ∈ e.source ∧
      analyticNormalScale s (dividedNormalCenter (planePolynomialEval G) L p V s) ∈ e.target ∧
      AnalyticAt ℂ e.symm
        (analyticNormalScale s (dividedNormalCenter (planePolynomialEval G) L p V s)) := by
  have hm : ContinuousAt (fun s : ℂ => p + s • V) 0 :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
  have hs : ∀ᶠ s : ℂ in 𝓝 0, p + s • V ∈ e.source := by
    apply hm.preimage_mem_nhds
    simpa only [zero_smul, add_zero] using e.open_source.mem_nhds hp
  have hec : ContinuousAt e p := e.continuousAt hp
  have hm' : ContinuousAt (fun s : ℂ => e (p + s • V)) 0 := by
    have hh : ContinuousAt e (p + (0 : ℂ) • V) := by simpa using hec
    exact hh.comp (f := fun s : ℂ => p + s • V) hm
  have hinv : ∀ᶠ s : ℂ in 𝓝 0, AnalyticAt ℂ e.symm (e (p + s • V)) := by
    have hlocal : ∀ᶠ y in 𝓝 (e (p + (0 : ℂ) • V)), AnalyticAt ℂ e.symm y := by
      simpa only [zero_smul, add_zero] using hi.eventually_analyticAt
    exact hm'.tendsto.eventually hlocal
  filter_upwards [hs, hinv] with s hs hi hs0
  refine ⟨hs, ?_, ?_⟩
  · rw [scale_dividedNormalCenter G L p V s hs0, ← he]
    exact e.map_source hs
  · rwa [scale_dividedNormalCenter G L p V s hs0, ← he]

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

theorem eval_factoredPlaneFamily (I : Finset ℕ) (j : ℕ → ℕ)
    (R : ℕ → MvPolynomial (Fin 2) ℂ) (G : MvPolynomial (Fin 2) ℂ)
    (s : ℂ) (p : ComplexPlane) :
    planePolynomialEval (factoredPlaneFamily I j R G s) p =
      ∑ α ∈ I, s ^ α * planePolynomialEval G p ^ j α * planePolynomialEval (R α) p := by
  simp [factoredPlaneFamily, planePolynomialEval, mul_assoc]

/-- Actual polynomial multiplicity of the moving plane curve transfers to the
divided holomorphic family for every nonzero parameter. All chart conditions
are local statements about the actual inverse map at the actual point. -/
theorem factored_family_order_implies_divided_order
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (s : ℂ) (hs : s ≠ 0) (q : ComplexPlane) (m : ℕ)
    (htarget : analyticNormalScale s q ∈ e.target)
    (hei : AnalyticAt ℂ e.symm (analyticNormalScale s q))
    (hP : Nagata.AffineMultiplicity.orderAtLeast
      (fun i : Fin 2 => if i = 0 then (e.symm (analyticNormalScale s q)).1
        else (e.symm (analyticNormalScale s q)).2)
      m (factoredPlaneFamily I j R G s)) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun x => dividedAnalyticFamily I j R u e.symm (s, x)) q m := by
  have h := polynomial_order_in_rescaled_inverse_chart
    (factoredPlaneFamily I j R G s) e s q m hei hP
  apply (Nagata.Workers.W17.analytic_order_const_mul_iff
    (fun x => dividedAnalyticFamily I j R u e.symm (s, x)) q m
    (s ^ u) (pow_ne_zero _ hs)).mp
  apply h.congr
  have ht : ∀ᶠ x in 𝓝 q, analyticNormalScale s x ∈ e.target :=
    (analyticNormalScale_analyticAt s q).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds htarget)
  exact ht.mono fun x hx => by
    change planePolynomialEval (factoredPlaneFamily I j R G s)
      (e.symm (analyticNormalScale s x)) = _
    rw [eval_factoredPlaneFamily]
    apply originalFamily_eq_power_mul_divided I j R u hmin G e.symm (s, x)
    exact rescaled_inverse_normal_chart_equation G e he s x hx

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- Local normal specialization for an actual finite polynomial family.
The hypotheses assert its original ordinary ideal-power multiplicities along
an affine motion. The conclusion asserts genuine central derivative jets;
no analytic jet hypothesis or derivative-continuity assumption is supplied. -/
theorem normal_specialization_central_jets
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (L : ComplexPlane →L[ℂ] ℂ) (p V : ComplexPlane)
    (hsource : p ∈ e.source) (hi : AnalyticAt ℂ e.symm (e p))
    (hG : HasFDerivAt (planePolynomialEval G) L p)
    (hp : planePolynomialEval G p = 0)
    (exceptional : Finset ℂ) (m : ℕ)
    (horders : ∀ᶠ s : ℂ in 𝓝 0, s ∉ exceptional →
      Nagata.AffineMultiplicity.orderAtLeast
        (fun i : Fin 2 => if i = 0 then (p + s • V).1 else (p + s • V).2)
        m (factoredPlaneFamily I j R G s)) :
    ∀ n < m, iteratedFDeriv ℂ n
      (fun q : ComplexPlane =>
        ∑ α ∈ I.filter (fun α => α + j α = u),
          q.2 ^ j α * planePolynomialEval (R α) (e.symm (q.1, 0)))
      (p.1, L V) = 0 := by
  classical
  let center := dividedNormalCenter (planePolynomialEval G) L p V
  let family : ℂ → ComplexPlane → ℂ := fun s q => dividedAnalyticFamily I j R u e.symm (s, q)
  have hc : ContinuousAt center 0 := dividedNormalCenter_continuousAt _ L p V hG hp
  have hc0 : center 0 = (p.1, L V) := dividedNormalCenter_zero _ L p V
  have harg : normalFamilyArgument (0, center 0) = e p := by
    rw [hc0, he]
    simp [normalFamilyArgument, polynomialNormalCoordinates, hp]
  have hf : AnalyticAt ℂ (Function.uncurry family) (0, center 0) := by
    apply dividedAnalyticFamily_analyticAt
    rwa [harg]
  have hchart := eventually_divided_center_chart_conditions G e he L p V hsource hi
  have hjets : ∀ᶠ s : ℂ in 𝓝 0, s ∉ insert 0 exceptional → ∀ n < m,
      iteratedFDeriv ℂ n (family s) (center s) = 0 := by
    filter_upwards [hchart, horders] with s hs ho hex
    have hs0 : s ≠ 0 := fun hz => hex (hz ▸ Finset.mem_insert_self _ _)
    have hexc : s ∉ exceptional := fun h => hex (Finset.mem_insert_of_mem h)
    obtain ⟨hsour, htar, hainv⟩ := hs hs0
    have hpoint := inverse_at_dividedNormalCenter G e he L p V s hs0 hsour
    have hord : Nagata.AffineMultiplicity.orderAtLeast
        (fun i : Fin 2 => if i = 0 then (e.symm (analyticNormalScale s (center s))).1
          else (e.symm (analyticNormalScale s (center s))).2)
        m (factoredPlaneFamily I j R G s) := by
      simpa only [center, hpoint] using ho hexc
    obtain ⟨P, hP, hz⟩ := factored_family_order_implies_divided_order
      I j R u hmin G e he s hs0 (center s) m htar hainv hord
    exact Nagata.W19.total_taylor_vanishing_of_powerSeries hP m hz
  have hlim := Nagata.Workers.W17.analytic_local_cofinite_moving_derivative_jets
    family center 0 (insert 0 exceptional) m hf hc hjets
  intro n hn
  have hh := hlim n hn
  simp only [family, hc0] at hh
  simpa only [dividedAnalyticFamily_zero I j R u hmin] using hh

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- A genuine local graph on G=0 is the zero-normal slice of the constructed
normal chart, by its actual local inverse identity. -/
theorem inverse_normal_chart_eq_graph_locally
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (b : ℂ → ℂ) (ξ : ℂ) (hb : ContinuousAt b ξ)
    (hsource : (ξ, b ξ) ∈ e.source)
    (hG : ∀ᶠ z in 𝓝 ξ, planePolynomialEval G (z, b z) = 0) :
    ∀ᶠ z in 𝓝 ξ, e.symm (z, 0) = (z, b z) := by
  have hc : ContinuousAt (fun z => (z, b z)) ξ := continuousAt_id.prodMk hb
  have hs : ∀ᶠ z in 𝓝 ξ, (z, b z) ∈ e.source :=
    hc.preimage_mem_nhds (e.open_source.mem_nhds hsource)
  filter_upwards [hs, hG] with z hz hg
  have hh := e.left_inv hz
  simpa only [he, polynomialNormalCoordinates, hg] using hh

/-- The actual central expression in inverse normal coordinates agrees as a
local function germ with the expression restricted to an actual graph on G=0. -/
theorem central_expression_eq_graph_locally
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ) (u : ℕ)
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (b : ℂ → ℂ) (ξ c : ℂ) (hb : ContinuousAt b ξ)
    (hsource : (ξ, b ξ) ∈ e.source)
    (hG : ∀ᶠ z in 𝓝 ξ, planePolynomialEval G (z, b z) = 0) :
    (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
      q.2 ^ j α * planePolynomialEval (R α) (e.symm (q.1, 0))) =ᶠ[𝓝 (ξ, c)]
    (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
      q.2 ^ j α * planePolynomialEval (R α) (q.1, b q.1)) := by
  have hgraph := inverse_normal_chart_eq_graph_locally G e he b ξ hb hsource hG
  have hc : ContinuousAt (Prod.fst : ComplexPlane → ℂ) (ξ, c) := continuousAt_fst
  have hh := hc.tendsto.eventually hgraph
  exact hh.mono fun q hq => by simp only [hq]

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_BasisNoncancellation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Same-basis coefficient and polynomial noncancellation
-/

section

/-! Literal source block bases assemble into the actual theta jet matrix.
The block basis evaluations and the Pi evaluation are explicit construction
inputs. Reindexing, the three branches, and the jet identity are proved here. -/
noncomputable section
open Module Filter Topology
namespace Nagata.Workers.W12
open Nagata.Workers.W10 Nagata.W20 Nagata.Workers.W11 Nagata.FiniteExponents Nagata.W22

variable (τ : ℝ) (γL γP : ℂ) (d : ℤ) (m : ℕ) (a delta : ℝ)
  (marks : Fin 9 → ℝ) (P : ℂ → ℂ) (z0 : ℂ)
  (hd : 3 * (m : ℤ) < d)
  (hP : AnalyticOnNhd ℂ P {z | z ≠ 0})
  (hPfin : ∀ z ≠ 0, analyticOrderAt P z ≠ ⊤)
  (b : ∀ j : Fin ((d / 3).toNat + 1),
    Basis (ColumnFiber d (m : ℤ) a delta (j.val : ℤ)) ℂ
      (sourceBlock (τ : ℂ) γL γP d (m : ℤ) (j.val : ℤ)))
  (hblock : ∀ (j : Fin ((d / 3).toNat + 1))
      (K : ColumnFiber d (m : ℤ) a delta (j.val : ℤ)) (x : ℂ),
    (b j K).val (z0 * Complex.exp x) =
      if (j.val : ℤ) ≤ (m : ℤ) then
        normalizedThetaSeries (commonDegree d (m : ℤ) : ℝ)
          ((K.val : ℝ) - firstLower d (m : ℤ) (j.val : ℤ) a delta)
          (K.val : ℝ) ((-1 : ℂ) ^ ((m : ℤ) - (j.val : ℤ))) τ x
      else if 0 < d - 3 * (j.val : ℤ) then
        normalizedThetaSeries (sourceDegree d (j.val : ℤ) : ℝ)
          ((K.val : ℝ) - secondLower d (j.val : ℤ) a delta) (K.val : ℝ) 1 τ x
      else 1)
  (hPi : ∀ x : ℂ, P (z0 * Complex.exp x) = markedPi marks τ x)

include hblock hPi

/-- All literal column expressions, including the degree-zero tip, agree with
exactly the scalar basis used in the proved limiting matrix. -/
theorem sourceBasis_localScalar_eq_theta
    (col : Column d (m : ℤ) a delta) (x y : ℂ) :
    localScalar (polynomialBasisFromSourceBases (τ : ℂ) γL γP d m a delta P
      hd hP hPfin b col) z0 x y =
      basisCoefficient d (m : ℤ) a delta marks τ col x *
        Complex.exp ((col.val.1 : ℂ) * y) := by
  obtain ⟨⟨j, K⟩, rfl⟩ := (columnFiberEquiv d (m : ℤ) a delta
    (Int.natCast_nonneg m) hd).surjective col
  rw [polynomialBasisFromSourceBases_local, hblock, hPi]
  change _ = basisCoefficient d (m : ℤ) a delta marks τ
    ⟨((j.val : ℤ), K.val), K.property⟩ x * Complex.exp ((j.val : ℂ) * y)
  simp only [basisCoefficient]
  split_ifs <;> simp_all [multipliedThetaCoefficient]

end Nagata.Workers.W12

end
end

section

noncomputable section
open Filter Topology
open scoped BigOperators
namespace Nagata.Workers.W12
open Nagata.Workers.W11 Nagata.Workers.W30 Nagata.FiniteExponents Nagata.W29

/-- The analytic and finite-matrix estimates rule out the stated coefficient-kernel
condition under the strict degree-ratio bounds. -/
theorem source_coefficient_bridge_contradiction
    (r d m : ℕ) (hr : 10 ≤ r) (hm : 0 < m)
    (hlow : 3 < (d : ℝ) / m) (hupp : (d : ℝ) / m < Real.sqrt r)
    (hbridge : ∀ (n : ℕ) (delta : ℝ) (x : Fin 9 → ℝ),
      0 < n → 0 < delta → delta < 1 / 2 → Function.Injective x →
      (∀ i, 0 < x i ∧ x i < 1 / 2) →
      (∑ i : Fin 9, sourceOffsets x i) = delta →
      (∀ j : ℤ, 0 ≤ j → j ≤ ((n * m : ℕ) : ℤ) →
        firstLower ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ) j
          (3 * (Real.sqrt r - 3)) delta ∉ Set.range (Int.cast : ℤ → ℝ)) →
      (∀ j : ℤ, ((n * m : ℕ) : ℤ) < j → j ≤ ((n * d : ℕ) : ℤ) / 3 →
        0 < ((n * d : ℕ) : ℤ) - 3 * j →
        secondLower ((n * d : ℕ) : ℤ) j
          (3 * (Real.sqrt r - 3)) delta ∉ Set.range (Int.cast : ℤ → ℝ)) →
      (exponentSet ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
        (3 * (Real.sqrt r - 3)) delta).Nonempty →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ),
        ∃ c : Column ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
          (3 * (Real.sqrt r - 3)) delta → ℂ,
          c ≠ 0 ∧ (thetaJetMatrix ((n * d : ℕ) : ℤ) (r - 9) (n * m)
            (3 * (Real.sqrt r - 3)) delta (sourceOffsets x) τ).mulVec c = 0) :
    False := by
  obtain ⟨n, delta, x, hn, hd0, hdhalf, hxinj, hxbounds, hxsum,
    hfirst, hsecond, hnonempty, hinj⟩ :=
    exists_scaled_thetaJetMatrix_source_data r d m hr hm hlow hupp
  exact coefficient_kernel_contradiction ((n * d : ℕ) : ℤ) (r - 9) (n * m)
    (3 * (Real.sqrt r - 3)) delta
    (thetaJetMatrix ((n * d : ℕ) : ℤ) (r - 9) (n * m)
      (3 * (Real.sqrt r - 3)) delta (sourceOffsets x)) hinj
    (hbridge n delta x hn hd0 hdhalf hxinj hxbounds hxsum hfirst hsecond hnonempty)

end Nagata.Workers.W12

end
end

section

/-!
# Conditional final contradiction on one simultaneous source witness
-/

noncomputable section
open Filter Topology Module
open scoped BigOperators
namespace Nagata.Workers.W12
open Nagata.W20 Nagata.Workers.W11 Nagata.Workers.W30 Nagata.FiniteExponents
open Nagata.W29

theorem source_actual_section_bridge_contradiction
    (r d m : ℕ) (hr : 10 ≤ r) (hm : 0 < m)
    (hlow : 3 < (d : ℝ) / m) (hupp : (d : ℝ) / m < Real.sqrt r)
    (hbridge : ∀ (n : ℕ) (delta : ℝ) (x : Fin 9 → ℝ),
      0 < n → 0 < delta → delta < 1 / 2 → Function.Injective x →
      (∀ i, 0 < x i ∧ x i < 1 / 2) →
      (∑ i : Fin 9, sourceOffsets x i) = delta →
      (∀ j : ℤ, 0 ≤ j → j ≤ ((n * m : ℕ) : ℤ) →
        firstLower ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ) j
          (3 * (Real.sqrt r - 3)) delta ∉ Set.range (Int.cast : ℤ → ℝ)) →
      (∀ j : ℤ, ((n * m : ℕ) : ℤ) < j → j ≤ ((n * d : ℕ) : ℤ) / 3 →
        0 < ((n * d : ℕ) : ℤ) - 3 * j →
        secondLower ((n * d : ℕ) : ℤ) j
          (3 * (Real.sqrt r - 3)) delta ∉ Set.range (Int.cast : ℤ → ℝ)) →
      (exponentSet ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
        (3 * (Real.sqrt r - 3)) delta).Nonempty →
      ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
        ∃ (gammaL gammaP z0 : ℂ) (P : ℂ → ℂ)
          (hP : ∀ z, z ≠ 0 → DifferentiableAt ℂ P z) (hz0 : z0 ≠ 0)
          (e : Basis (Column ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
            (3 * (Real.sqrt r - 3)) delta) ℂ
            (ActualSection (τ : ℂ) gammaL gammaP ((n * d : ℕ) : ℤ) (n * m) P))
          (F : ActualSection (τ : ℂ) gammaL gammaP ((n * d : ℕ) : ℤ) (n * m) P),
          (∀ col, ∀ᶠ z : ℂ × ℂ in 𝓝 (0, 0),
            localScalar (e col) z0 z.1 z.2 =
              Nagata.W22.basisCoefficient ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
                (3 * (Real.sqrt r - 3)) delta (sourceOffsets x) τ col z.1 *
                Complex.exp ((col.val.1 : ℂ) * z.2)) ∧
          F ≠ 0 ∧ actualJetMap hP hz0 (r - 9) F = 0) : False := by
  apply source_coefficient_bridge_contradiction r d m hr hm hlow hupp
  intro n delta x hn hd0 hdhalf hxinj hxbounds hxsum hfirst hsecond hnonempty
  apply (hbridge n delta x hn hd0 hdhalf hxinj hxbounds hxsum
    hfirst hsecond hnonempty).mono
  intro τ hτ
  obtain ⟨gammaL, gammaP, z0, P, hP, hz0, e, F, hlocal, hF, hjet⟩ := hτ
  have hmatrix := actual_basisJetMatrix_eq_of_local_expressions (q := r - 9) hP hz0 e
    (Nagata.W22.basisCoefficient ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
      (3 * (Real.sqrt r - 3)) delta (sourceOffsets x) τ) hlocal
  exact actual_kernel_to_coefficients hP hz0 e
    (thetaJetMatrix ((n * d : ℕ) : ℤ) (r - 9) (n * m)
      (3 * (Real.sqrt r - 3)) delta (sourceOffsets x) τ) hmatrix F hF hjet

/-- Source-facing interface with universal configurations in one open chart.
Collision centers and section sequences are constructed internally. This remains
conditional on the genuine geometric existence and theta-basis identification. -/
theorem source_every_configuration_bridge_contradiction
    (r d m : ℕ) (hr : 10 ≤ r) (hm : 0 < m)
    (hlow : 3 < (d : ℝ) / m) (hupp : (d : ℝ) / m < Real.sqrt r)
    (hgeometry : ∀ (n : ℕ) (delta : ℝ) (x : Fin 9 → ℝ),
      0 < n → 0 < delta → delta < 1 / 2 → Function.Injective x →
      (∀ i, 0 < x i ∧ x i < 1 / 2) →
      (∑ i : Fin 9, sourceOffsets x i) = delta →
      (∀ j : ℤ, 0 ≤ j → j ≤ ((n * m : ℕ) : ℤ) →
        firstLower ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ) j
          (3 * (Real.sqrt r - 3)) delta ∉ Set.range (Int.cast : ℤ → ℝ)) →
      (∀ j : ℤ, ((n * m : ℕ) : ℤ) < j → j ≤ ((n * d : ℕ) : ℤ) / 3 →
        0 < ((n * d : ℕ) : ℤ) - 3 * j →
        secondLower ((n * d : ℕ) : ℤ) j
          (3 * (Real.sqrt r - 3)) delta ∉ Set.range (Int.cast : ℤ → ℝ)) →
      (exponentSet ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
        (3 * (Real.sqrt r - 3)) delta).Nonempty →
      ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
        ∃ (gammaL gammaP z0 : ℂ) (P : ℂ → ℂ)
          (_ : ∀ z, z ≠ 0 → DifferentiableAt ℂ P z) (_ : z0 ≠ 0)
          (e : Basis (Column ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
            (3 * (Real.sqrt r - 3)) delta) ℂ
            (ActualSection (τ : ℂ) gammaL gammaP ((n * d : ℕ) : ℤ) (n * m) P))
          (U : Set ℂ),
          (∀ col, ∀ᶠ z : ℂ × ℂ in 𝓝 (0, 0),
            localScalar (e col) z0 z.1 z.2 =
              Nagata.W22.basisCoefficient ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
                (3 * (Real.sqrt r - 3)) delta (sourceOffsets x) τ col z.1 *
                Complex.exp ((col.val.1 : ℂ) * z.2)) ∧
          IsOpen U ∧ (0 : ℂ) ∈ U ∧
          (∀ p : Fin (r - 9) → ℂ, Function.Injective p → (∀ i, p i ∈ U) →
            ∃ F : ActualSection (τ : ℂ) gammaL gammaP ((n * d : ℕ) : ℤ) (n * m) P,
              F ≠ 0 ∧ ∀ i, Nagata.Workers.W28.HasAnalyticOrderAtLeast (𝕜 := ℂ)
                (fun z : ℂ × ℂ => localScalar F z0 z.1 z.2) (p i, 0) (n * m))) : False := by
  apply source_actual_section_bridge_contradiction r d m hr hm hlow hupp
  intro n delta x hn hd0 hdhalf hxinj hxbounds hxsum hfirst hsecond hnonempty
  apply (hgeometry n delta x hn hd0 hdhalf hxinj hxbounds hxsum
    hfirst hsecond hnonempty).mono
  intro τ hτ
  obtain ⟨gammaL, gammaP, z0, P, hP, hz0, e, U, hlocal, hU, h0, hEvery⟩ := hτ
  obtain ⟨F, hF, hker⟩ := actual_kernel_of_every_configuration hP hz0 e hU h0 hEvery
  exact ⟨gammaL, gammaP, z0, P, hP, hz0, e, F, hlocal, hF, hker⟩

end Nagata.Workers.W12

end
end

section

noncomputable section
open Module Filter Topology
open scoped BigOperators
namespace Nagata.Workers.W12
open Nagata.Workers.W10 Nagata.W20 Nagata.Workers.W11 Nagata.FiniteExponents
open Nagata.W22 Nagata.CoefficientSpaces

variable {τ : ℝ} (hτ : 0 < τ) (hτone : τ < 1)
  (ξ : Fin 9 → ℝ) (a delta x0 : ℝ) (d : ℤ) (m : ℕ)
  (hs : (∑ i, ξ i) = 9 * x0 - delta)
  (hd : 3 * (m : ℤ) < d)
  (hfirst : ∀ j : ℤ, 0 ≤ j → j ≤ (m : ℤ) →
    firstLower d (m : ℤ) j a delta ∉ Set.range (Int.cast : ℤ → ℝ))
  (hsecond : ∀ j : ℤ, (m : ℤ) < j → j ≤ d / 3 → 0 < d - 3 * j →
    secondLower d j a delta ∉ Set.range (Int.cast : ℤ → ℝ))

/-- Every basis column has the exact local scalar formula used in the matrix
limit. No local-formula assumption remains. -/
theorem genuineSourceBasis_localScalar (col : Column d (m : ℤ) a delta) (x y : ℂ) :
    localScalar (genuineSourceBasis hτ hτone ξ a delta x0 d m hs hd hfirst hsecond col)
      (tauPower τ x0) x y =
      basisCoefficient d (m : ℤ) a delta (fun i => x0 - ξ i) τ col x *
        Complex.exp ((col.val.1 : ℂ) * y) := by
  apply sourceBasis_localScalar_eq_theta
  · exact actualSourceBlockBases_local hτ hτone (∑ i, ξ i) a delta x0 d m
      hs hd hfirst hsecond
  · exact rayMarkedSection_centered hτ hτone ξ x0

end Nagata.Workers.W12

end
end

section

noncomputable section
open Module Filter Topology
open scoped BigOperators
namespace Nagata.Workers.W12
open Nagata.Workers.W10 Nagata.W20 Nagata.Workers.W11 Nagata.FiniteExponents
open Nagata.W22 Nagata.CoefficientSpaces Nagata.W29

theorem genuine_source_geometric_contradiction
    (r d m : ℕ) (hr : 10 ≤ r) (hm : 0 < m)
    (hlow : 3 < (d : ℝ) / m) (hupp : (d : ℝ) / m < Real.sqrt r)
    (hgeometry : ∀ (n : ℕ) (delta : ℝ) (x : Fin 9 → ℝ),
      0 < n → 0 < delta → delta < 1 / 2 → Function.Injective x →
      (∀ i, 0 < x i ∧ x i < 1 / 2) →
      (∑ i : Fin 9, sourceOffsets x i) = delta →
      (∀ j : ℤ, 0 ≤ j → j ≤ ((n * m : ℕ) : ℤ) →
        firstLower ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ) j
          (3 * (Real.sqrt r - 3)) delta ∉ Set.range (Int.cast : ℤ → ℝ)) →
      (∀ j : ℤ, ((n * m : ℕ) : ℤ) < j → j ≤ ((n * d : ℕ) : ℤ) / 3 →
        0 < ((n * d : ℕ) : ℤ) - 3 * j →
        secondLower ((n * d : ℕ) : ℤ) j
          (3 * (Real.sqrt r - 3)) delta ∉ Set.range (Int.cast : ℤ → ℝ)) →
      (exponentSet ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
        (3 * (Real.sqrt r - 3)) delta).Nonempty →
      ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
        ∃ (hτ : 0 < τ) (hτone : τ < 1) (U : Set ℂ),
          IsOpen U ∧ (0 : ℂ) ∈ U ∧
          (∀ p : Fin (r - 9) → ℂ, Function.Injective p → (∀ i, p i ∈ U) →
            ∃ F : genuineSourceSections hτ hτone x (3 * (Real.sqrt r - 3))
                ((n * d : ℕ) : ℤ) (n * m),
              F ≠ 0 ∧ ∀ i, Nagata.Workers.W28.HasAnalyticOrderAtLeast (𝕜 := ℂ)
                (fun z : ℂ × ℂ => localScalar F (tauPower τ (1 / 2)) z.1 z.2)
                (p i, 0) (n * m))) : False := by
  apply source_every_configuration_bridge_contradiction r d m hr hm hlow hupp
  intro n delta x hn hd0 hdhalf hxinj hxbounds hxsum hfirst hsecond hnonempty
  have hs : (∑ i, x i) = 9 * (1 / 2 : ℝ) - delta := by
    have hh := hxsum
    simp only [sourceOffsets, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    linarith
  have hdmreal : 3 * (m : ℝ) < d :=
    (lt_div_iff₀ (Nat.cast_pos.mpr hm)).mp hlow
  have hdm : 3 * m < d := by exact_mod_cast hdmreal
  have hscale : 3 * (n * m) < n * d := by
    calc
      3 * (n * m) = n * (3 * m) := by ring
      _ < n * d := Nat.mul_lt_mul_of_pos_left hdm hn
  have hd : 3 * (((n * m : ℕ) : ℤ)) < ((n * d : ℕ) : ℤ) := by
    exact_mod_cast hscale
  apply (hgeometry n delta x hn hd0 hdhalf hxinj hxbounds hxsum
    hfirst hsecond hnonempty).mono
  intro τ hdata
  obtain ⟨hτ, hτone, U, hU, h0, hEvery⟩ := hdata
  refine ⟨tauPower τ (((∑ i, x i) + 3 * (Real.sqrt r - 3)) / 3),
    -tauPower τ (∑ i, x i), tauPower τ (1 / 2),
    (rayMarkedSection hτ hτone x).val,
    (fun z hz => (rayMarkedSection_analyticOnNhd hτ hτone x z hz).differentiableAt),
    tauPower_ne_zero hτ (1 / 2),
    genuineSourceBasis hτ hτone x (3 * (Real.sqrt r - 3)) delta (1 / 2)
      ((n * d : ℕ) : ℤ) (n * m) hs hd hfirst hsecond,
    U, ?_, hU, h0, hEvery⟩
  intro col
  exact Filter.Eventually.of_forall (fun z =>
    genuineSourceBasis_localScalar hτ hτone x (3 * (Real.sqrt r - 3)) delta (1 / 2)
      ((n * d : ℕ) : ℤ) (n * m) hs hd hfirst hsecond col z.1 z.2)

end Nagata.Workers.W12

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_HomogeneousFamilies
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial families, homogeneous lifts, and parameter transposition; Factored homogeneous families in affine charts
-/

section

/-!
# Homogeneous lifts in normal specialization

A degree-d family is a genuine polynomial in the parameter whose coefficients
are homogeneous plane polynomials of degree d. Quotients by powers of a
homogeneous equation retain exactly the required homogeneous degree.
No global section or multiplicity conclusion is stored in these definitions.
-/

namespace Nagata.Workers.W17

variable {K σ : Type*} [CommRing K] [IsDomain K]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Dividing a nonzero homogeneous polynomial by a homogeneous factor
produces a homogeneous quotient of the degree difference. -/
theorem homogeneous_factor_degree {P Q : MvPolynomial σ K} {k d : Nat}
    (hP : P.IsHomogeneous k) (hPQ : (P * Q).IsHomogeneous d)
    (hne : P * Q ≠ 0) :
    k ≤ d ∧ Q.IsHomogeneous (d - k) := by
  let H := MvPolynomial.homogeneousSubmodule σ K
  have hsame : (DirectSum.decompose H (P * Q) d : MvPolynomial σ K) = P * Q :=
    DirectSum.decompose_of_mem_same H hPQ
  have hkd : k ≤ d := by
    by_contra hk
    have hzero : (DirectSum.decompose H (P * Q) d : MvPolynomial σ K) = 0 :=
      DirectSum.coe_decompose_mul_of_left_mem_of_not_le H hP hk
    exact hne (hsame.symm.trans hzero)
  have hpart : (DirectSum.decompose H (P * Q) d : MvPolynomial σ K) =
      P * (DirectSum.decompose H Q (d - k) : MvPolynomial σ K) :=
    DirectSum.coe_decompose_mul_of_left_mem_of_le H hP hkd
  have hQ : Q = (DirectSum.decompose H Q (d - k) : MvPolynomial σ K) :=
    mul_left_cancel₀ (left_ne_zero_of_mul hne) (hsame.symm.trans hpart)
  refine ⟨hkd, ?_⟩
  change Q ∈ H (d - k)
  rw [hQ]
  exact (DirectSum.decompose H Q (d - k)).property

/-- The remainder lift in S=G^j*T has degree d-kj and kj≤d. -/
theorem homogeneous_power_remainder {S G T : MvPolynomial σ K} {d k j : Nat}
    (hS : S.IsHomogeneous d) (hG : G.IsHomogeneous k)
    (hne : S ≠ 0) (hfactor : S = G ^ j * T) :
    k * j ≤ d ∧ T.IsHomogeneous (d - k * j) := by
  apply homogeneous_factor_degree (hG.pow j)
  · rwa [← hfactor]
  · rwa [← hfactor]

/-- The normal exponent is bounded by floor(d/k), with k positive. -/
theorem homogeneous_power_exponent_bound {S G T : MvPolynomial σ K} {d k j : Nat}
    (hS : S.IsHomogeneous d) (hG : G.IsHomogeneous k)
    (hne : S ≠ 0) (hfactor : S = G ^ j * T) (hk : 0 < k) :
    j ≤ d / k := by
  apply (Nat.le_div_iff_mul_le hk).mpr
  simpa [Nat.mul_comm] using (homogeneous_power_remainder hS hG hne hfactor).1

end Nagata.Workers.W17

end

section

namespace Nagata.Workers.W17

/-- Positive-degree homogeneous equations are nonunits in the genuine
polynomial ring, including the zero equation. -/
theorem positive_homogeneous_not_isUnit {K σ : Type*} [CommRing K] [Nontrivial K]
    {G : MvPolynomial σ K} {k : ℕ} (hG : G.IsHomogeneous k) (hk : 0 < k) :
    ¬IsUnit G := by
  have hzero : MvPolynomial.eval (0 : σ → K) G = 0 := by
    rw [MvPolynomial.eval_zero]
    exact hG.coeff_eq_zero (by simpa using Nat.ne_of_lt hk)
  intro hu
  have hi := hu.map (MvPolynomial.eval (0 : σ → K))
  rw [hzero] at hi
  exact not_isUnit_zero hi

end Nagata.Workers.W17

end

section

/-!
# Lowest normal polynomial of a genuine finite polynomial family

The family is an element of A[s], not an abstract object carrying its own
conclusion. Maximal powers of G are extracted using well-founded divisibility.
The resulting polynomial lies in (A/(G))[w].
-/

namespace Nagata.Workers.W17

open scoped BigOperators

variable {A : Type*} [CommRing A] [WfDvdMonoid A]

/-- Extract maximal G-powers from all nonzero coefficients of an actual
polynomial. Values at zero coefficients are normalized to exponent zero. -/
theorem exists_factored_coefficients (S : Polynomial A) (G : A)
    (hG : ¬IsUnit G) :
    ∃ (j : Nat → Nat) (T : Nat → A),
      (∀ α, S.coeff α = G ^ j α * T α) ∧
      (∀ α, S.coeff α ≠ 0 → ¬G ∣ T α) := by
  classical
  have hfactor : ∀ α : Nat, ∃ n : Nat, ∃ t : A,
      S.coeff α = G ^ n * t ∧ (S.coeff α ≠ 0 → ¬G ∣ t) := by
    intro α
    by_cases hα : S.coeff α = 0
    · exact ⟨0, 0, by simp [hα], fun hn => (hn hα).elim⟩
    · obtain ⟨n, t, hnot, heq⟩ := WfDvdMonoid.max_power_factor' hα hG
      exact ⟨n, t, heq, fun _ => hnot⟩
  choose j T hfac hnot using hfactor
  exact ⟨j, T, hfac, hnot⟩

/-- A nonzero family has a nonzero lowest normal polynomial after reduction
modulo G. All factorization and minimum-weight data are constructed here. -/
theorem exists_nonzero_normal_initial
    (S : Polynomial A) (G : A) (hS : S ≠ 0) (hG : ¬IsUnit G) :
    ∃ (j : Nat → Nat) (T : Nat → A) (u : Nat),
      (∀ α, S.coeff α = G ^ j α * T α) ∧
      (∀ α ∈ S.support, ¬G ∣ T α) ∧
      (∀ α ∈ S.support, u ≤ α + j α) ∧
      (S.support.filter (fun α => α + j α = u)).Nonempty ∧
      (∑ α ∈ S.support.filter (fun α => α + j α = u),
        Polynomial.monomial (j α)
          (Ideal.Quotient.mk (Ideal.span ({G} : Set A)) (T α))) ≠ 0 := by
  classical
  obtain ⟨j, T, hfactor, hnot⟩ := exists_factored_coefficients S G hG
  have hnonzero : ∀ α ∈ S.support,
      Ideal.Quotient.mk (Ideal.span ({G} : Set A)) (T α) ≠ 0 := by
    intro α hα hz
    exact hnot α (Polynomial.mem_support_iff.mp hα)
      ((Ideal.Quotient.eq_zero_iff_dvd G (T α)).mp hz)
  obtain ⟨u, hmin, hselected, hinitial⟩ :=
    Nagata.W18.exists_lowest_weight_polynomial S.support j
      (fun α => Ideal.Quotient.mk (Ideal.span ({G} : Set A)) (T α))
      (Polynomial.support_nonempty.mpr hS) hnonzero
  exact ⟨j, T, u, hfactor, fun α hα => hnot α (Polynomial.mem_support_iff.mp hα),
    hmin, hselected, hinitial⟩

omit [WfDvdMonoid A] in
/-- Normalization S(0)≠0 bounds the selected weight by the extracted
G-exponent of the zeroth coefficient. -/
theorem initial_weight_bound_from_constant (S : Polynomial A)
    (j : Nat → Nat) (u : Nat) (hzero : S.coeff 0 ≠ 0)
    (hmin : ∀ α ∈ S.support, u ≤ α + j α) : u ≤ j 0 := by
  simpa using hmin 0 (Polynomial.mem_support_iff.mpr hzero)

end Nagata.Workers.W17

end

section

/-!
# Actual polynomial lifts indexed by normal degree

The source initially labels selected coefficients by the parameter exponent α.
Here we retain all actual lifts in one polynomial F(w) over the ambient ring;
its coefficient at normal degree n is the finite sum of the selected lifts
having jα=n. Mapping coefficients to A/(G) recovers the checked nonzero normal
polynomial. This is suitable for literal line restriction and evaluation maps.
-/

namespace Nagata.Workers.W17

open scoped BigOperators
variable {A : Type*} [CommRing A]

/-- Grouping by normal exponent retains actual coefficient-ring elements. -/
theorem coeff_liftedNormalPolynomial
    (indices : Finset Nat) (j : Nat → Nat) (T : Nat → A) (n : Nat) :
    (liftedNormalPolynomial indices j T).coeff n =
      ∑ α ∈ indices.filter (fun α => j α = n), T α := by
  classical
  simp only [liftedNormalPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, Finset.sum_filter]

/-- Mapping the actual lifted polynomial gives the literal quotient sum. -/
theorem map_liftedNormalPolynomial {B : Type*} [CommRing B]
    (indices : Finset Nat) (j : Nat → Nat) (T : Nat → A) (f : A →+* B) :
    (liftedNormalPolynomial indices j T).map f =
      ∑ α ∈ indices, Polynomial.monomial (j α) (f (T α)) := by
  simp only [liftedNormalPolynomial, Polynomial.map_sum, Polynomial.map_monomial]

/-- The quotient of the lifted polynomial is nonzero; no global section
or reduction-to-lines property is assumed. -/
theorem quotient_liftedNormalPolynomial_ne_zero
    (indices : Finset Nat) (j : Nat → Nat) (T : Nat → A) (G : A) (u : Nat)
    (hne : indices.Nonempty) (hweight : ∀ α ∈ indices, α + j α = u)
    (hnot : ∀ α ∈ indices, ¬G ∣ T α) :
    (liftedNormalPolynomial indices j T).map
      (Ideal.Quotient.mk (Ideal.span ({G} : Set A))) ≠ 0 := by
  rw [map_liftedNormalPolynomial]
  exact Nagata.W18.principal_diagonal_polynomial_ne_zero
    indices G T j u hne hweight hnot

/-- A bound for selected exponents is a bound for every nonzero coefficient. -/
theorem coeff_liftedNormalPolynomial_eq_zero_above
    (indices : Finset Nat) (j : Nat → Nat) (T : Nat → A) (bound n : Nat)
    (hbound : ∀ α ∈ indices, j α ≤ bound) (hn : bound < n) :
    (liftedNormalPolynomial indices j T).coeff n = 0 := by
  classical
  have hempty : indices.filter (fun α => j α = n) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro α hα heq
    have hle : n ≤ bound := heq ▸ hbound α hα
    exact (Nat.not_lt_of_ge hle) hn
  rw [coeff_liftedNormalPolynomial, hempty, Finset.sum_empty]

end Nagata.Workers.W17

end

section

/-!
# The actual homogeneous-monomial jet-matrix family
-/

namespace Nagata.Workers.W17

open scoped BigOperators
open Nagata.W27

variable {K : Type*} [CommRing K]

theorem coeff_indexedPlaneFamily (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K) (α : Nat) :
    (indexedPlaneFamily d q).coeff α =
      ∑ ν : HomogeneousMonomial d, MvPolynomial.monomial ν.val ((q ν).coeff α) := by
  classical
  unfold indexedPlaneFamily
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro ν hν
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, MvPolynomial.C_mul_monomial, mul_one]

theorem monomial_coeff_indexedPlaneFamily (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K) (α : Nat) (ν : HomogeneousMonomial d) :
    ((indexedPlaneFamily d q).coeff α).coeff ν.val = (q ν).coeff α := by
  classical
  rw [coeff_indexedPlaneFamily, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single ν]
  · simp
  · intro b hb hne
    simp only [ite_eq_right_iff]
    intro he
    exact (hne (Subtype.ext he)).elim
  · simp

theorem indexedPlaneFamily_homogeneous (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K) (α : Nat) :
    ((indexedPlaneFamily d q).coeff α).IsHomogeneous d := by
  rw [coeff_indexedPlaneFamily]
  apply MvPolynomial.IsHomogeneous.sum
  intro ν hν
  exact MvPolynomial.isHomogeneous_monomial _ ν.property

theorem indexedPlaneFamily_constant_ne_zero (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K)
    (hq : ∃ ν, (q ν).coeff 0 ≠ 0) :
    (indexedPlaneFamily d q).coeff 0 ≠ 0 := by
  obtain ⟨ν, hν⟩ := hq
  intro hz
  have h := monomial_coeff_indexedPlaneFamily d q 0 ν
  rw [hz, MvPolynomial.coeff_zero] at h
  exact hν h.symm

theorem eval_indexedPlaneFamily (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K) (s : K) :
    (indexedPlaneFamily d q).eval (MvPolynomial.C s) =
      ∑ ν : HomogeneousMonomial d, MvPolynomial.monomial ν.val ((q ν).eval s) := by
  classical
  unfold indexedPlaneFamily
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro ν hν
  rw [Polynomial.eval_mul, Polynomial.eval_map_apply, Polynomial.eval_C,
    MvPolynomial.C_mul_monomial, mul_one]

/-- The specialization is the exact form used by the finite jet matrix. -/
theorem eval_indexedPlaneFamily_eq_coordinates_symm (d : Nat)
    (q : HomogeneousMonomial d → Polynomial K) (s : K) :
    (indexedPlaneFamily d q).eval (MvPolynomial.C s) =
      ((homogeneousCoordinates d).symm (fun ν => (q ν).eval s)).val := by
  classical
  rw [eval_indexedPlaneFamily]
  let F : MvPolynomial.homogeneousSubmodule (Fin 3) K d :=
    ⟨∑ ν : HomogeneousMonomial d, MvPolynomial.monomial ν.val ((q ν).eval s),
      MvPolynomial.IsHomogeneous.sum _ _ _
        (fun ν _ => MvPolynomial.isHomogeneous_monomial _ ν.property)⟩
  have hcoord : homogeneousCoordinates d F = fun ν => (q ν).eval s := by
    funext ν
    change F.val.coeff ν.val = (q ν).eval s
    dsimp only [F]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single ν]
    · simp
    · intro b hb hne
      simp only [ite_eq_right_iff]
      intro he
      exact (hne (Subtype.ext he)).elim
    · simp
  have hF : F = (homogeneousCoordinates d).symm (fun ν => (q ν).eval s) := by
    apply (homogeneousCoordinates d).injective
    rw [LinearEquiv.apply_symm_apply]
    exact hcoord
  exact congrArg Subtype.val hF

end Nagata.Workers.W17

end

section

/-!
# Degree-bounded initial polynomial of an actual plane-form family

This assembles maximal equation-divisibility, homogeneous quotient degrees,
and noncancellation. The output retains actual plane-polynomial lifts Tα,
not merely abstract sections. The geometric normal-bundle and order limits
are not asserted by this algebraic theorem.
-/

namespace Nagata.Workers.W17

open scoped BigOperators

variable {K : Type*} [Field K]

/-- All algebraic initial-form data, including actual homogeneous lifts and
floor(d/k) bounds, are constructed from a genuine polynomial family. -/
theorem exists_degree_bounded_plane_initial
    (S : Polynomial (MvPolynomial (Fin 3) K))
    (G : MvPolynomial (Fin 3) K) (d k : Nat)
    (hcoeff : ∀ α, (S.coeff α).IsHomogeneous d)
    (hG : G.IsHomogeneous k) (hunit : ¬IsUnit G) (hk : 0 < k)
    (hzero : S.coeff 0 ≠ 0) :
    ∃ (j : Nat → Nat) (T : Nat → MvPolynomial (Fin 3) K) (u : Nat),
      (∀ α, S.coeff α = G ^ j α * T α) ∧
      (∀ α ∈ S.support, ¬G ∣ T α) ∧
      (∀ α ∈ S.support, j α ≤ d / k ∧ (T α).IsHomogeneous (d - k * j α)) ∧
      (∀ α ∈ S.support, u ≤ α + j α) ∧
      u ≤ d / k ∧
      (S.support.filter (fun α => α + j α = u)).Nonempty ∧
      (∑ α ∈ S.support.filter (fun α => α + j α = u),
        Polynomial.monomial (j α)
          (Ideal.Quotient.mk
            (Ideal.span ({G} : Set (MvPolynomial (Fin 3) K))) (T α))) ≠ 0 := by
  classical
  have hS : S ≠ 0 := by
    intro hS
    apply hzero
    rw [hS, Polynomial.coeff_zero]
  obtain ⟨j, T, u, hfactor, hnot, hmin, hselected, hinitial⟩ :=
    exists_nonzero_normal_initial S G hS hunit
  have hdegree : ∀ α ∈ S.support,
      j α ≤ d / k ∧ (T α).IsHomogeneous (d - k * j α) := by
    intro α hα
    have hn : S.coeff α ≠ 0 := Polynomial.mem_support_iff.mp hα
    exact ⟨homogeneous_power_exponent_bound (hcoeff α) hG hn (hfactor α) hk,
      (homogeneous_power_remainder (hcoeff α) hG hn (hfactor α)).2⟩
  have hu : u ≤ d / k :=
    (initial_weight_bound_from_constant S j u hzero hmin).trans
      (hdegree 0 (Polynomial.mem_support_iff.mpr hzero)).1
  exact ⟨j, T, u, hfactor, hnot, hdegree, hmin, hu, hselected, hinitial⟩

end Nagata.Workers.W17

end

section

/-! Grouping the selected actual homogeneous lifts by normal degree preserves
exact coefficient degrees, including zero coefficients and unequal labels. -/

namespace Nagata.Workers.W17

variable {K σ : Type*} [CommRing K]

/-- Actual grouped plane coefficients have exactly the manuscript's degree. -/
theorem homogeneous_coeff_liftedNormalPolynomial
    (indices : Finset Nat) (j : Nat → Nat) (T : Nat → MvPolynomial σ K)
    (d k : Nat) (hT : ∀ α ∈ indices, (T α).IsHomogeneous (d - k * j α))
    (n : Nat) :
    ((liftedNormalPolynomial indices j T).coeff n).IsHomogeneous (d - k * n) := by
  rw [coeff_liftedNormalPolynomial]
  apply MvPolynomial.IsHomogeneous.sum
  intro α hα
  have hmem := (Finset.mem_filter.mp hα).1
  have heq := (Finset.mem_filter.mp hα).2
  simpa only [heq] using hT α hmem

/-- Every nonzero coefficient has an exponent within the selected degree bound. -/
theorem nonzero_coeff_liftedNormalPolynomial_bound
    (indices : Finset Nat) (j : Nat → Nat) (T : Nat → MvPolynomial σ K)
    (bound n : Nat) (hbound : ∀ α ∈ indices, j α ≤ bound)
    (hne : (liftedNormalPolynomial indices j T).coeff n ≠ 0) : n ≤ bound := by
  apply Nat.le_of_not_gt
  intro hn
  exact hne (coeff_liftedNormalPolynomial_eq_zero_above indices j T bound n hbound hn)

end Nagata.Workers.W17

end

section

/-! Exact polynomial reconstruction in each genuine affine projective chart. -/
namespace Nagata.Workers.W17
open scoped BigOperators

/-- Dehomogenizing a factored homogeneous family yields exactly the finite
G-adic polynomial family consumed by analytic normal specialization. -/
theorem directChart_factored_family
    (S : Polynomial (MvPolynomial (Fin 3) ℂ))
    (G : MvPolynomial (Fin 3) ℂ) (j : ℕ → ℕ)
    (T : ℕ → MvPolynomial (Fin 3) ℂ)
    (hfactor : ∀ α, S.coeff α = G ^ j α * T α)
    (c : Fin 3) (s : ℂ) :
    Nagata.W27.directChartHom c (S.eval (MvPolynomial.C s)) =
      Nagata.Workers.W28.factoredPlaneFamily S.support j
        (fun α => Nagata.W27.directChartHom c (T α))
        (Nagata.W27.directChartHom c G) s := by
  classical
  rw [Polynomial.eval_eq_sum]
  unfold Polynomial.sum Nagata.Workers.W28.factoredPlaneFamily
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro α hα
  rw [hfactor, map_mul, map_mul, map_pow, map_pow]
  simp only [Nagata.W27.directChartHom, MvPolynomial.eval₂Hom_C, map_pow]
  ring

end Nagata.Workers.W17

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_GraphOrder
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.Workers.W17.affineCoordinateMotion_eval _root_.OAI.Nagata.Workers.W24.planeNormalOnLine_coeff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nested, parametric, and line order along normal graphs
-/

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- The selected central expression is an actual analytic function near any
zero-normal point where the inverse chart is analytic. -/
theorem central_expression_analyticAt
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ) (u : ℕ)
    (κ : ComplexPlane → ComplexPlane) (ξ c : ℂ)
    (hκ : AnalyticAt ℂ κ (ξ, 0)) :
    AnalyticAt ℂ
      (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * planePolynomialEval (R α) (κ (q.1, 0))) (ξ, c) := by
  have hf := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (ξ, c)
  have hw := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (ξ, c)
  have harg : AnalyticAt ℂ (fun q : ComplexPlane => (q.1, (0 : ℂ))) (ξ, c) :=
    hf.prod analyticAt_const
  have hc := hκ.comp (f := fun q : ComplexPlane => (q.1, (0 : ℂ))) harg
  apply Finset.analyticAt_fun_sum
  intro α hα
  have hr : AnalyticAt ℂ (fun q : ComplexPlane => planePolynomialEval (R α) (κ (q.1, 0))) (ξ, c) :=
    AnalyticAt.comp (g := planePolynomialEval (R α))
      (f := fun q : ComplexPlane => κ (q.1, 0))
      (planePolynomialEval_analyticAt (R α) (κ (ξ, 0))) hc
  exact (hw.pow (j α)).mul hr

/-- The actual central derivative conclusion implies actual analytic order
for the graph-restricted polynomial expression, with the local graph equality
proved from the normal chart rather than assumed as a representation field. -/
theorem graph_expression_order_of_central_jets
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ) (u : ℕ)
    (G : MvPolynomial (Fin 2) ℂ)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G)
    (b : ℂ → ℂ) (ξ c : ℂ) (hb : ContinuousAt b ξ)
    (hsource : (ξ, b ξ) ∈ e.source)
    (hG : ∀ᶠ z in 𝓝 ξ, planePolynomialEval G (z, b z) = 0)
    (hi : AnalyticAt ℂ e.symm (ξ, 0)) (m : ℕ)
    (hjets : ∀ n < m, iteratedFDeriv ℂ n
      (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * planePolynomialEval (R α) (e.symm (q.1, 0))) (ξ, c) = 0) :
    HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * planePolynomialEval (R α) (q.1, b q.1)) (ξ, c) m := by
  have h := Nagata.Workers.W17.analytic_order_of_iteratedFDeriv_zero
    (central_expression_analyticAt I j R u e.symm ξ c hi) m hjets
  exact h.congr (central_expression_eq_graph_locally I j R u G e he b ξ c hb hsource hG)

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

theorem eval_selectedGraphPolynomial
    (I : Finset ℕ) (j : ℕ → ℕ) (B : ℕ → Polynomial ℂ) (u : ℕ) (q : ComplexPlane) :
    ((selectedGraphPolynomial I j B u).eval (Polynomial.C q.2)).eval q.1 =
      ∑ α ∈ I.filter (fun α => α + j α = u), q.2 ^ j α * (B α).eval q.1 := by
  simp [selectedGraphPolynomial, Polynomial.eval_finsetSum, mul_comm]

/-- The genuine local graph analytic order gives ordinary ideal-power
multiplicity for its actual finite normal polynomial, via exact coefficient evaluation. -/
theorem selectedGraphPolynomial_order_of_graph_order
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (B : ℕ → Polynomial ℂ) (u : ℕ) (b : ℂ → ℂ) (ξ c : ℂ) (m : ℕ)
    (hR : ∀ α ∈ I.filter (fun α => α + j α = u), ∀ z : ℂ,
      planePolynomialEval (R α) (z, b z) = (B α).eval z)
    (horder : HasAnalyticOrderAtLeast (𝕜 := ℂ)
      (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * planePolynomialEval (R α) (q.1, b q.1)) (ξ, c) m) :
    selectedGraphPolynomial I j B u ∈ (Nagata.W18.nestedPointIdeal ξ c) ^ m := by
  apply Nagata.W18.nested_polynomial_ideal_order_of_analytic_order _ ξ c m
  apply horder.congr
  exact Filter.Eventually.of_forall fun q => by
    dsimp only
    rw [eval_selectedGraphPolynomial]
    apply Finset.sum_congr rfl
    intro α hα
    rw [hR α hα q.1]

/-- Coefficientwise restriction of the actual selected plane normal polynomial
is literally the graph normal polynomial used above. -/
theorem map_selected_monomial_sum
    {A : Type*} [CommRing A] (φ : A →+* Polynomial ℂ)
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → A) (u : ℕ) :
    Polynomial.map φ
      (∑ α ∈ I.filter (fun α => α + j α = u), Polynomial.monomial (j α) (T α)) =
        selectedGraphPolynomial I j (fun α => φ (T α)) u := by
  simp [selectedGraphPolynomial, Polynomial.map_sum]

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- The actual selected homogeneous normal polynomial, restricted to a line,
has ordinary surface multiplicity forced by the local normal specialization.
All coefficient/frame identifications use the actual Z=1 chart homomorphism
and actual homogeneous line-restriction homomorphism. -/
theorem line_restricted_initial_order
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ) (u : ℕ)
    (G : MvPolynomial (Fin 3) ℂ) (i ξ c : ℂ)
    (hline : Nagata.W04.ReducibleSquare.lineRestriction i G = 0)
    (e : OpenPartialHomeomorph ComplexPlane ComplexPlane)
    (he : (e : ComplexPlane → ComplexPlane) =
      polynomialNormalCoordinates (Nagata.W27.directChartHom (2 : Fin 3) G))
    (hsource : (ξ, i ^ 2 - i * ξ) ∈ e.source)
    (hi : AnalyticAt ℂ e.symm (ξ, 0)) (m : ℕ)
    (hjets : ∀ n < m, iteratedFDeriv ℂ n
      (fun q : ComplexPlane => ∑ α ∈ I.filter (fun α => α + j α = u),
        q.2 ^ j α * planePolynomialEval (Nagata.W27.directChartHom (2 : Fin 3) (T α))
          (e.symm (q.1, 0))) (ξ, c) = 0) :
    Polynomial.map (Nagata.W04.ReducibleSquare.lineRestriction i)
      (∑ α ∈ I.filter (fun α => α + j α = u), Polynomial.monomial (j α) (T α)) ∈
      (Nagata.W18.nestedPointIdeal ξ c) ^ m := by
  let R : ℕ → MvPolynomial (Fin 2) ℂ := fun α => Nagata.W27.directChartHom (2 : Fin 3) (T α)
  let b : ℂ → ℂ := fun z => i ^ 2 - i * z
  have hb : ContinuousAt b ξ :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
  have hg : ∀ᶠ z in 𝓝 ξ,
      planePolynomialEval (Nagata.W27.directChartHom (2 : Fin 3) G) (z, b z) = 0 := by
    exact Filter.Eventually.of_forall fun z => by
      change planePolynomialEval (Nagata.W27.directChartHom (2 : Fin 3) G) (z, i ^ 2 - i * z) = 0
      rw [Nagata.Workers.W24.planePolynomialEval_directChart_on_line, hline]
      simp
  have horder := graph_expression_order_of_central_jets I j R u
    (Nagata.W27.directChartHom (2 : Fin 3) G) e he b ξ c hb hsource hg hi m hjets
  rw [map_selected_monomial_sum]
  apply selectedGraphPolynomial_order_of_graph_order I j R
    (fun α => Nagata.W04.ReducibleSquare.lineRestriction i (T α)) u b ξ c m _ horder
  intro α hα z
  exact Nagata.Workers.W24.planePolynomialEval_directChart_on_line (T α) i z

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_NormalSpecialization
attribute [-simp] _root_.OAI.Nagata.Workers.W17.affineCoordinateMotion_eval _root_.OAI.Nagata.Workers.W24.planeNormalOnLine_coeff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Homogeneous normal specialization for lines and smooth curves
-/

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- Local normal specialization with its analytic chart and actual derivative
constructed from the polynomial and a nonzero actual normal partial. -/
theorem exists_normal_specialization_from_partial
    (I : Finset ℕ) (j : ℕ → ℕ) (R : ℕ → MvPolynomial (Fin 2) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (G : MvPolynomial (Fin 2) ℂ) (p V : ComplexPlane)
    (hp : planePolynomialEval G p = 0)
    (hpartial : planePolynomialEval (MvPolynomial.pderiv 1 G) p ≠ 0)
    (exceptional : Finset ℂ) (m : ℕ)
    (horders : ∀ᶠ s : ℂ in 𝓝 0, s ∉ exceptional →
      Nagata.AffineMultiplicity.orderAtLeast
        (fun i : Fin 2 => if i = 0 then (p + s • V).1 else (p + s • V).2)
        m (factoredPlaneFamily I j R G s)) :
    ∃ e : OpenPartialHomeomorph ComplexPlane ComplexPlane,
      (e : ComplexPlane → ComplexPlane) = polynomialNormalCoordinates G ∧
      p ∈ e.source ∧ AnalyticAt ℂ e.symm (e p) ∧
      ∀ n < m, iteratedFDeriv ℂ n
        (fun q : ComplexPlane =>
          ∑ α ∈ I.filter (fun α => α + j α = u),
            q.2 ^ j α * planePolynomialEval (R α) (e.symm (q.1, 0)))
        (p.1, polynomialGradient G p V) = 0 := by
  obtain ⟨e, he, hsource, hi⟩ := exists_analytic_normal_chart_of_partial_ne_zero G p hpartial
  have hi' : AnalyticAt ℂ e.symm (e p) := by simpa only [he] using hi
  refine ⟨e, he, hsource, hi', ?_⟩
  exact normal_specialization_central_jets I j R u hmin G e he
    (polynomialGradient G p) p V hsource hi' (planePolynomialEval_hasFDerivAt G p)
    hp exceptional m horders

end Nagata.Workers.W28

end
end

section

noncomputable section
namespace Nagata.Workers.W28
open scoped Topology BigOperators

/-- Actual ordinary multiplicities of a finite plane polynomial family along
an affine motion specialize to actual ideal-power multiplicity of the literal
line-restricted initial normal polynomial. The chart and analytic limit are
constructed in the proof from the nonzero actual normal partial. -/
theorem line_normal_specialization
    (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ)
    (u : ℕ) (hmin : ∀ α ∈ I, u ≤ α + j α)
    (G : MvPolynomial (Fin 3) ℂ) (i ξ : ℂ) (V : ComplexPlane)
    (hline : Nagata.W04.ReducibleSquare.lineRestriction i G = 0)
    (hpartial : planePolynomialEval
      (MvPolynomial.pderiv 1 (Nagata.W27.directChartHom (2 : Fin 3) G))
      (ξ, i ^ 2 - i * ξ) ≠ 0)
    (exceptional : Finset ℂ) (m : ℕ)
    (horders : ∀ᶠ s : ℂ in 𝓝 0, s ∉ exceptional →
      Nagata.AffineMultiplicity.orderAtLeast
        (fun a : Fin 2 => if a = 0 then ((ξ, i ^ 2 - i * ξ) + s • V).1
          else ((ξ, i ^ 2 - i * ξ) + s • V).2)
        m (factoredPlaneFamily I j (fun α => Nagata.W27.directChartHom (2 : Fin 3) (T α))
          (Nagata.W27.directChartHom (2 : Fin 3) G) s)) :
    Polynomial.map (Nagata.W04.ReducibleSquare.lineRestriction i)
      (∑ α ∈ I.filter (fun α => α + j α = u), Polynomial.monomial (j α) (T α)) ∈
      (Nagata.W18.nestedPointIdeal ξ
        (polynomialGradient (Nagata.W27.directChartHom (2 : Fin 3) G)
          (ξ, i ^ 2 - i * ξ) V)) ^ m := by
  let p : ComplexPlane := (ξ, i ^ 2 - i * ξ)
  let A := Nagata.W27.directChartHom (2 : Fin 3) G
  let R : ℕ → MvPolynomial (Fin 2) ℂ := fun α => Nagata.W27.directChartHom (2 : Fin 3) (T α)
  have hp : planePolynomialEval A p = 0 := by
    dsimp [A, p]
    rw [Nagata.Workers.W24.planePolynomialEval_directChart_on_line, hline]
    simp
  obtain ⟨e, he, hs, hi, hjets⟩ := exists_normal_specialization_from_partial
    I j R u hmin A p V hp hpartial exceptional m horders
  have hi' : AnalyticAt ℂ e.symm (ξ, 0) := by
    have hep : e p = (ξ, (0 : ℂ)) := by
      rw [he]
      change (p.1, planePolynomialEval A p) = (ξ, 0)
      rw [hp]
    rwa [hep] at hi
  exact line_restricted_initial_order I j T u G i ξ
    (polynomialGradient A p V) hline e he hs hi' m hjets

end Nagata.Workers.W28

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MovingConfigurations
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial motion of tuples, exceptional parameters, and gradients
-/

section

/-! One finite exceptional parameter set for a finite family of polynomial
nonvanishing conditions. The exceptional set explicitly excludes parameter zero
when every condition is nonzero there. -/
noncomputable section
namespace Nagata.Workers.W14

/-- Finitely many polynomial conditions, valid at zero, remain valid outside
one finite union of their actual root sets. -/
theorem finite_polynomial_exceptions {K ι : Type*} [Field K] [Fintype ι]
    (P : ι → Polynomial K) (hP : ∀ i, (P i).eval 0 ≠ 0) :
    ∃ E : Finset K, 0 ∉ E ∧ ∀ s ∉ E, ∀ i, (P i).eval s ≠ 0 := by
  classical
  have hne : ∀ i, P i ≠ 0 := by
    intro i hi
    exact hP i (by simp [hi])
  let E : Finset K := Finset.univ.biUnion (fun i => (P i).roots.toFinset)
  have hmem : ∀ s, s ∈ E ↔ ∃ i, (P i).eval s = 0 := by
    intro s
    constructor
    · intro hs
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
      exact ⟨i, (Polynomial.mem_roots (hne i)).mp (Multiset.mem_toFinset.mp hi)⟩
    · rintro ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hne i)).mpr hi)⟩
  refine ⟨E, ?_, ?_⟩
  · intro hz
    obtain ⟨i, hi⟩ := (hmem 0).1 hz
    exact hP i hi
  · intro s hs i hi
    exact hs ((hmem s).2 ⟨i, hi⟩)

end Nagata.Workers.W14

end
end

section

/-! Polynomial-coordinate nonvanishing and minor separation outside one finite
parameter set. The projective interpretation is proved separately. -/
noncomputable section
namespace Nagata.Workers.W14

/-- A tuple of polynomial vectors with nonzero coordinates and pair-separating
minors at zero preserves both properties off one finite root set. -/
theorem polynomial_motion_separated_cofinite {K : Type*} [Field K] {r n : ℕ}
    (P : Fin r → Fin n → Polynomial K)
    (hzero : ∀ i, evaluateMotion P 0 i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∃ a b,
      evaluateMotion P 0 i a * evaluateMotion P 0 j b -
        evaluateMotion P 0 i b * evaluateMotion P 0 j a ≠ 0) :
    ∃ E : Finset K, 0 ∉ E ∧
      (∀ s ∉ E, ∀ i, evaluateMotion P s i ≠ 0) ∧
      ∀ s ∉ E, ∀ i j, i ≠ j → ∃ a b,
        evaluateMotion P s i a * evaluateMotion P s j b -
          evaluateMotion P s i b * evaluateMotion P s j a ≠ 0 := by
  classical
  have hcoord : ∀ i, ∃ c, evaluateMotion P 0 i c ≠ 0 := by
    intro i
    by_contra hn
    apply hzero i
    funext c
    exact Classical.not_not.mp (fun hc => hn ⟨c, hc⟩)
  choose c hc using hcoord
  let Pairs := {z : Fin r × Fin r // z.1 ≠ z.2}
  have hpairs : ∀ z : Pairs, ∃ a b,
      evaluateMotion P 0 z.val.1 a * evaluateMotion P 0 z.val.2 b -
        evaluateMotion P 0 z.val.1 b * evaluateMotion P 0 z.val.2 a ≠ 0 :=
    fun z => hsep z.val.1 z.val.2 z.property
  choose a b hab using hpairs
  let tests : Fin r ⊕ Pairs → Polynomial K := Sum.elim
    (fun i => P i (c i))
    (fun z => P z.val.1 (a z) * P z.val.2 (b z) -
      P z.val.1 (b z) * P z.val.2 (a z))
  have htests : ∀ z, (tests z).eval 0 ≠ 0 := by
    intro z
    cases z with
    | inl i => exact hc i
    | inr z => simpa [tests, evaluateMotion] using hab z
  obtain ⟨E, hE0, hE⟩ := finite_polynomial_exceptions tests htests
  refine ⟨E, hE0, ?_, ?_⟩
  · intro s hs i hz
    apply hE s hs (Sum.inl i)
    exact congrFun hz (c i)
  · intro s hs i j hne
    let z : Pairs := ⟨(i, j), hne⟩
    refine ⟨a z, b z, ?_⟩
    simpa [tests, evaluateMotion, z] using hE s hs (Sum.inr z)

end Nagata.Workers.W14

end
end

section

/-!
# Cofinite validity of actual moving projective configurations

For the affine-linear motions in manuscript §1, Proposition
`prop:normal-polynomial`, distinctness at parameter zero supplies nonzero
coordinate and minor polynomials. Their roots form one finite exception set.
All projective points below are Mathlib's actual projectivization quotient.
-/
noncomputable section
namespace Nagata.Workers.W14

/-- Polynomial representative motions whose classes are distinct at zero
remain nonzero and pairwise projectively distinct outside one finite set.
The same finite set controls every representative and every pair simultaneously. -/
theorem polynomial_projective_motion_cofinite {K : Type*} [Field K] {r n : ℕ}
    (P : Fin r → Fin n → Polynomial K)
    (hzero : ∀ i, evaluateMotion P 0 i ≠ 0)
    (hinj : Function.Injective
      (fun i => Projectivization.mk K (evaluateMotion P 0 i) (hzero i))) :
    ∃ E : Finset K, 0 ∉ E ∧
      ∃ hvalid : ∀ s ∉ E, ∀ i, evaluateMotion P s i ≠ 0,
        ∀ s (hs : s ∉ E), Function.Injective
          (fun i => Projectivization.mk K (evaluateMotion P s i) (hvalid s hs i)) := by
  have hsep : ∀ i j, i ≠ j → ∃ a b,
      evaluateMotion P 0 i a * evaluateMotion P 0 j b -
        evaluateMotion P 0 i b * evaluateMotion P 0 j a ≠ 0 := by
    intro i j hne
    exact exists_minor_ne_zero_of_projective_ne _ _ (hzero i) (hzero j)
      (fun he => hne (hinj he))
  obtain ⟨E, hE0, hvalid, hseparated⟩ :=
    polynomial_motion_separated_cofinite P hzero hsep
  refine ⟨E, hE0, hvalid, ?_⟩
  intro s hs i j hij
  by_contra hne
  obtain ⟨a, b, hm⟩ := hseparated s hs i j hne
  exact projective_ne_of_minor_ne_zero (evaluateMotion P s i)
    (evaluateMotion P s j) (hvalid s hs i) (hvalid s hs j) a b hm hij

end Nagata.Workers.W14

end
end

section

/-! Polynomial motions in genuine projective charts and compatibility of
ordinary projective-chart multiplicity with the finite matrix's chart equations. -/
noncomputable section
namespace Nagata.Workers.W14
open Nagata.ProjectiveGeometry

/-- Parameter evaluation commutes with the genuine chart embedding. -/
theorem evaluate_chartPolynomialRepresentatives {r : ℕ} (c : Fin r → Fin 3)
    (p : Fin r × Fin 2 → Polynomial ℂ) (s : ℂ) (i : Fin r) :
    evaluateMotion (chartPolynomialRepresentatives c p) s i =
      chartVector₂ (c i) (fun j => (p (i, j)).eval s) := by
  funext j
  by_cases hj : j = c i
  · subst j
    simp [evaluateMotion, chartPolynomialRepresentatives, chartVector₂]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [evaluateMotion, chartPolynomialRepresentatives, chartVector₂]

/-- Validity of distinct polynomial affine-chart configurations outside one
finite exceptional parameter set, with no restriction on the polynomial degrees. -/
theorem chart_polynomial_motion_cofinite {r : ℕ} (c : Fin r → Fin 3)
    (p : Fin r × Fin 2 → Polynomial ℂ)
    (hbase : Function.Injective
      (configurationChartEmbedding c (fun ij => (p ij).eval 0))) :
    ∃ E : Finset ℂ, 0 ∉ E ∧ ∀ s ∉ E, Function.Injective
      (configurationChartEmbedding c (fun ij => (p ij).eval s)) := by
  let P := chartPolynomialRepresentatives c p
  have hzero : ∀ i, evaluateMotion P 0 i ≠ 0 := by
    intro i
    rw [evaluate_chartPolynomialRepresentatives]
    exact chartVector₂_ne_zero _ _
  have hinj : Function.Injective
      (fun i => Projectivization.mk ℂ (evaluateMotion P 0 i) (hzero i)) := by
    unfold configurationChartEmbedding chartPoint₂ at hbase
    simpa only [P, evaluate_chartPolynomialRepresentatives] using hbase
  obtain ⟨E, hE0, hvalid, hdistinct⟩ := polynomial_projective_motion_cofinite P hzero hinj
  refine ⟨E, hE0, ?_⟩
  intro s hs
  unfold configurationChartEmbedding chartPoint₂
  simpa only [P, evaluate_chartPolynomialRepresentatives] using hdistinct s hs

/-- A projective multiplicity lower bound gives exactly the direct chart order
used by the global homogeneous coefficient matrix, at a normalized chart point. -/
theorem order_directChart_of_multiplicity {F : MvPolynomial (Fin 3) ℂ}
    (c : Fin 3) (z : Fin 2 → ℂ) (m : ℕ)
    (h : multiplicityAtLeast F (chartPoint₂ c z) m) :
    Nagata.AffineMultiplicity.orderAtLeast z m (Nagata.W27.directChartHom c F) := by
  have hchart := h c (chartPoint₂_coordinate_ne_zero c z)
  have htwo := (orderAtLeast_chartDehomogenize₂_iff c (chartPoint₂ c z) F m).2 hchart
  rw [chartCoordinates₂_chartPoint₂, chartDehomogenize₂_eq_eval₂_insertNth] at htwo
  exact htwo

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_UniversalReduction
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.W06.TorusConfiguration.embeddedConfiguration_apply _root_.OAI.Nagata.W06.TorusConfiguration.reindexConfiguration_apply _root_.OAI.Nagata.W16.AssociatedBundle.base_mk _root_.OAI.Nagata.W16.AssociatedBundle.base_vectorOfBase _root_.OAI.Nagata.W16.AssociatedBundle.fiberCoordinate_vectorOfBase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Permutation, universal support, and simultaneous multiplicity reduction
-/

section

/-! Finite algebra in the permutation-product reduction of manuscript Lemma
`lem:universal`, section 01. These lemmas do not assert incidence closedness,
existence of forms, or the geometric additivity of multiplicity. -/
namespace Nagata.W13
open scoped BigOperators

/-- Permutation symmetrization gives the same multiplicity at every position. -/
theorem permutation_sum_independent {α : Type*} [Fintype α] [DecidableEq α]
    (m : α → ℕ) (i j : α) :
    (∑ σ : Equiv.Perm α, m (σ i)) = ∑ σ : Equiv.Perm α, m (σ j) := by
  apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
  intro σ
  simp [Equiv.Perm.mul_apply]

/-- The double sum counts each permutation's total multiplicity once. -/
theorem card_mul_permutation_sum {α : Type*} [Fintype α] [DecidableEq α]
    (m : α → ℕ) (i : α) :
    Fintype.card α * (∑ σ : Equiv.Perm α, m (σ i)) =
      (Fintype.card α).factorial * ∑ j, m j := by
  calc
    Fintype.card α * (∑ σ : Equiv.Perm α, m (σ i)) =
        ∑ j : α, ∑ σ : Equiv.Perm α, m (σ j) := by
      simp_rw [← permutation_sum_independent m i]
      simp
    _ = ∑ σ : Equiv.Perm α, ∑ j : α, m (σ j) := Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm α, ∑ j : α, m j := by
      apply Finset.sum_congr rfl
      intro σ _
      exact Equiv.sum_comp σ m
    _ = (Fintype.card α).factorial * ∑ j, m j := by
      simp [Fintype.card_perm]

/-- Each original multiplicity occurs `(r-1)!` times at each position. -/
theorem permutation_sum_multiplicity {r : ℕ} (hr : 0 < r)
    (m : Fin r → ℕ) (i : Fin r) :
    (∑ σ : Equiv.Perm (Fin r), m (σ i)) =
      (r - 1).factorial * ∑ j, m j := by
  apply Nat.eq_of_mul_eq_mul_left hr
  have h := card_mul_permutation_sum m i
  simp only [Fintype.card_fin] at h
  have hfac := Nat.factorial_succ (r - 1)
  rw [Nat.sub_add_cancel hr] at hfac
  rw [h, ← Nat.mul_assoc, ← hfac]

end Nagata.W13

end

section

/-!
# The permutation-product reduction for actual homogeneous equations
-/

noncomputable section
namespace Nagata.W13
open ProjectiveGeometry
open scoped BigOperators

/-- Finite products add the chart ideal-power multiplicity lower bounds. -/
theorem multiplicityAtLeast_prod {ι : Type*} (s : Finset ι)
    (p : PlanePoint) (m : ι → ℕ) (F : ι → MvPolynomial (Fin 3) ℂ)
    (h : ∀ i ∈ s, multiplicityAtLeast (F i) p (m i)) :
    multiplicityAtLeast (∏ i ∈ s, F i) p (∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using multiplicityAtLeast_zero (1 : MvPolynomial (Fin 3) ℂ) p
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha, Finset.prod_insert ha]
      exact multiplicityAtLeast_mul (h a (Finset.mem_insert_self a s))
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Reordering a configuration reorders the prescribed multiplicities. -/
theorem universalSupport_permute {r d : ℕ} {m : Fin r → ℕ}
    (h : UniversalSupport r d m) (σ : Equiv.Perm (Fin r)) :
    UniversalSupport r d (fun i => m (σ i)) := by
  intro p
  obtain ⟨F, hne, hhom, hm⟩ := h
    ⟨fun j => p.val (σ.symm j), p.property.comp σ.symm.injective⟩
  refine ⟨F, hne, hhom, ?_⟩
  intro i
  simpa using hm (σ i)

/-- Universal support of an arbitrary multiplicity vector gives universal
support of the constant vector `(r-1)! * sum m`, at degree `r! * d`.
This includes unequal and zero entries in `m` and all nonzero homogeneous forms,
including reducible and nonreduced equations. -/
theorem universalSupport_symmetrize {r d : ℕ} (hr : 0 < r)
    {m : Fin r → ℕ} (h : UniversalSupport r d m) :
    UniversalSupport r (r.factorial * d)
      (fun _ => (r - 1).factorial * ∑ i, m i) := by
  classical
  intro p
  have hs : ∀ σ : Equiv.Perm (Fin r),
      ∃ F : MvPolynomial (Fin 3) ℂ,
        F ≠ 0 ∧ F.IsHomogeneous d ∧
          ∀ i, multiplicityAtLeast F (p.val i) (m (σ i)) :=
    fun σ => universalSupport_permute h σ p
  let F := fun σ => Classical.choose (hs σ)
  have hne : ∀ σ, F σ ≠ 0 := fun σ => (Classical.choose_spec (hs σ)).1
  have hhom : ∀ σ, (F σ).IsHomogeneous d :=
    fun σ => (Classical.choose_spec (hs σ)).2.1
  have hm : ∀ σ i, multiplicityAtLeast (F σ) (p.val i) (m (σ i)) :=
    fun σ => (Classical.choose_spec (hs σ)).2.2
  have hp := W16.finite_product_forms Finset.univ F (fun _ => d)
    (fun σ _ => hhom σ) (fun σ _ => hne σ)
  refine ⟨∏ σ, F σ, hp.1, ?_, ?_⟩
  · simpa [Fintype.card_perm] using hp.2.1
  · intro i
    have hi := multiplicityAtLeast_prod Finset.univ (p.val i)
      (fun σ => m (σ i)) F (fun σ _ => hm σ i)
    rw [permutation_sum_multiplicity hr m i] at hi
    exact hi

end Nagata.W13

end
end

section

noncomputable section
namespace Nagata.W13
open ProjectiveGeometry
open scoped BigOperators

/-- Outside the one exceptional union, every supported multiplicity system
is universal on the whole genuine configuration space. -/
theorem universalSupport_of_avoids {r d : ℕ} (hd : 0 < d)
    {m : Fin r → ℕ} {p : OrderedDistinctPoints r}
    (hp : p ∉ supportExceptionalUnion r)
    (hF : ∃ F : MvPolynomial (Fin 3) ℂ,
      F ≠ 0 ∧ F.IsHomogeneous d ∧
        ∀ i, multiplicityAtLeast F (p.val i) (m i)) :
    UniversalSupport r d m := by
  have hA : supportLocus r (⟨d, hd⟩, m) = Set.univ :=
    Workers.W25.member_eq_univ_of_avoids (supportLocus r) hp hF
  intro q
  have hq : q ∈ supportLocus r (⟨d, hd⟩, m) := by
    rw [hA]
    exact Set.mem_univ q
  exact hq

/-- A violating equation outside the single exceptional union produces
positive integers `D,M` with `D/M ≤ sqrt r` and universal equal-multiplicity
support. Topological closedness and nonemptiness of avoidance remain separate;
there is no assumption about normal bundles or interpolation in this reduction. -/
theorem universalEqualSupport_of_violation {r d : ℕ} (hr : 0 < r) (hd : 0 < d)
    {m : Fin r → ℕ} {p : OrderedDistinctPoints r}
    (hp : p ∉ supportExceptionalUnion r)
    (hF : ∃ F : MvPolynomial (Fin 3) ℂ,
      F ≠ 0 ∧ F.IsHomogeneous d ∧
        ∀ i, multiplicityAtLeast F (p.val i) (m i))
    (hbad : (d : ℝ) * Real.sqrt r ≤ ∑ i, (m i : ℝ)) :
    ∃ D M : ℕ, 0 < D ∧ 0 < M ∧ (D : ℝ) / M ≤ Real.sqrt r ∧
      UniversalSupport r D (fun _ => M) := by
  have hbad' : (d : ℝ) * Real.sqrt r ≤ (∑ i, m i : ℕ) := by
    simpa using hbad
  have harith := Workers.W14.factorial_symmetrization hr hd hbad'
  exact ⟨r.factorial * d, (r - 1).factorial * ∑ i, m i,
    harith.1, harith.2.1, harith.2.2,
    universalSupport_symmetrize hr (universalSupport_of_avoids hd hp hF)⟩

end Nagata.W13

end
end

section

/-!
# Universal reduction with one closed exceptional sequence
-/
noncomputable section
namespace Nagata.W13
open ProjectiveGeometry
open scoped BigOperators

/-- The source reduction, conditional only on projective closedness of actual
support loci. The same exceptional sequence handles every positive degree and
all nonnegative unequal multiplicity vectors simultaneously. -/
theorem source_universal_reduction_of_incidence_closed
    (r : ℕ) (hr : 10 ≤ r)
    (hclosed : ∀ i : Workers.W25.IncidenceIndex r,
      IsConfigurationZariskiClosed (supportLocus r i)) :
    ∃ E : ℕ → Set (OrderedDistinctPoints r),
      (∀ n, IsConfigurationZariskiClosed (E n) ∧ E n ≠ Set.univ) ∧
      (∃ p : OrderedDistinctPoints r, ∀ n, p ∉ E n) ∧
      ∀ p : OrderedDistinctPoints r, (∀ n, p ∉ E n) →
        ∀ (d : ℕ), 1 ≤ d →
        ∀ F : MvPolynomial (Fin 3) ℂ, F ≠ 0 → F.IsHomogeneous d →
        ∀ m : Fin r → ℕ,
          (∀ i, multiplicityAtLeast F (p.val i) (m i)) →
          (d : ℝ) * Real.sqrt r ≤ ∑ i, (m i : ℝ) →
          ∃ D M : ℕ, 0 < D ∧ 0 < M ∧ (D : ℝ) / M ≤ Real.sqrt r ∧
            UniversalSupport r D (fun _ => M) := by
  obtain ⟨E, hEclosed, hEnonempty, hEavoid⟩ :=
    Workers.W25.exists_closed_exceptional_sequence (supportLocus r) hclosed
  refine ⟨E, hEclosed, hEnonempty, ?_⟩
  intro p hp d hd F hFne hFhom m hmult hbad
  have hrpos : 0 < r := lt_of_lt_of_le (by decide : 0 < 10) hr
  exact universalEqualSupport_of_violation hrpos hd
    ((hEavoid p).mp hp) ⟨F, hFne, hFhom, hmult⟩ hbad

theorem strict_bound_of_incidence_closed_and_no_universal
    (r : ℕ) (hr : 10 ≤ r)
    (hclosed : ∀ i : Workers.W25.IncidenceIndex r,
      IsConfigurationZariskiClosed (supportLocus r i))
    (hno : ∀ D M : ℕ, 0 < D → 0 < M →
      (D : ℝ) / M ≤ Real.sqrt r → ¬ UniversalSupport r D (fun _ => M)) :
    ∃ E : ℕ → Set (OrderedDistinctPoints r),
      (∀ n, IsConfigurationZariskiClosed (E n) ∧ E n ≠ Set.univ) ∧
      (∃ p : OrderedDistinctPoints r, ∀ n, p ∉ E n) ∧
      ∀ p : OrderedDistinctPoints r, (∀ n, p ∉ E n) →
        ∀ (d : ℕ), 1 ≤ d →
        ∀ F : MvPolynomial (Fin 3) ℂ, F ≠ 0 → F.IsHomogeneous d →
        ∀ m : Fin r → ℕ,
          (∀ i, multiplicityAtLeast F (p.val i) (m i)) →
          (∑ i, (m i : ℝ)) < (d : ℝ) * Real.sqrt r := by
  obtain ⟨E, hEclosed, hEnonempty, hreduce⟩ :=
    source_universal_reduction_of_incidence_closed r hr hclosed
  refine ⟨E, hEclosed, hEnonempty, ?_⟩
  intro p hp d hd F hFne hFhom m hmult
  by_contra hlt
  obtain ⟨D, M, hD, hM, hslope, hU⟩ :=
    hreduce p hp d hd F hFne hFhom m hmult (le_of_not_gt hlt)
  exact hno D M hD hM hslope hU

end Nagata.W13

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_UniversalFamilies
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Universal polynomial families and moving matrix kernels
-/

section

/-!
# Polynomial-coordinate substitution in the actual jet coefficient matrix
-/
noncomputable section
namespace Nagata.Workers.W14

/-- Evaluating after polynomial-coordinate substitution equals evaluating each
coordinate first; the identity is of actual matrices. -/
theorem specialize_parameterMatrix {K σ ρ κ : Type*} [CommRing K]
    (A : Matrix ρ κ (MvPolynomial σ K)) (p : σ → Polynomial K) (s : K) :
    (parameterMatrix A p).map (Polynomial.evalRingHom s) =
      A.map (MvPolynomial.eval (fun j => (p j).eval s)) := by
  have hc : (Polynomial.evalRingHom s).comp (Polynomial.C : K →+* Polynomial K) =
      RingHom.id K := by
    ext x
    simp
  funext row col
  change (Polynomial.evalRingHom s)
      (MvPolynomial.eval₂Hom Polynomial.C p (A row col)) = _
  rw [MvPolynomial.map_eval₂Hom, hc]
  rfl

theorem parameterMatrix_mulVec {K σ ρ κ : Type*} [CommRing K] [Fintype κ]
    (A : Matrix ρ κ (MvPolynomial σ K)) (p : σ → Polynomial K)
    (s : K) (v : κ → K) :
    ((parameterMatrix A p).map (Polynomial.evalRingHom s)).mulVec v =
      Nagata.W27.coefficientLinearMap A (fun j => (p j).eval s) v := by
  rw [specialize_parameterMatrix]
  rfl

/-- Nonzero solutions of the specialized actual jet equations supply a
normalized polynomial coefficient family in their parameter-substituted matrix. -/
theorem normalized_kernel_of_parameter_equations
    {K σ ρ κ : Type*} [Field K] [Infinite K]
    [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ]
    (A : Matrix ρ κ (MvPolynomial σ K)) (p : σ → Polynomial K) (E : Finset K)
    (hkernel : ∀ s ∉ E, ∃ v : κ → K, v ≠ 0 ∧
      Nagata.W27.coefficientLinearMap A (fun j => (p j).eval s) v = 0) :
    ∃ q : κ → Polynomial K, (∃ i, (q i).coeff 0 ≠ 0) ∧
      (parameterMatrix A p).mulVec q = 0 := by
  apply Nagata.W18.normalized_kernel_of_general_specialized_kernel (parameterMatrix A p) E
  intro s hs
  obtain ⟨v, hv, heq⟩ := hkernel s hs
  exact ⟨v, hv, by rw [parameterMatrix_mulVec]; exact heq⟩

end Nagata.Workers.W14

end
end

section

/-!
# Genuine universal equations along polynomial affine-chart motions
-/
noncomputable section
namespace Nagata.Workers.W14
open Nagata.ProjectiveGeometry

/-- Actual universal homogeneous equations give actual nonzero specialized
kernels along every good polynomial affine-chart motion. -/
theorem universalSupport_general_chart_kernels {r d : ℕ} {m : Fin r → ℕ}
    (hU : Nagata.W13.UniversalSupport r d m)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → Polynomial ℂ)
    (hbase : Function.Injective
      (configurationChartEmbedding c (fun ij => (p ij).eval 0))) :
    ∃ E : Finset ℂ, 0 ∉ E ∧ ∀ s ∉ E,
      ∃ v : Nagata.W27.HomogeneousMonomial d → ℂ, v ≠ 0 ∧
        Nagata.W27.coefficientLinearMap (Nagata.W27.chartPlaneJetMatrix c d m)
          (fun ij => (p ij).eval s) v = 0 := by
  obtain ⟨E, hE0, hE⟩ := chart_polynomial_motion_cofinite c p hbase
  refine ⟨E, hE0, ?_⟩
  intro s hs
  obtain ⟨F, hF, hhom, hmult⟩ := hU
    ⟨configurationChartEmbedding c (fun ij => (p ij).eval s), hE s hs⟩
  apply (Nagata.W27.exists_nonzero_form_iff_chart_kernel c d m
    (fun ij => (p ij).eval s)).1
  refine ⟨⟨F, hhom⟩, hF, ?_⟩
  intro i
  exact order_directChart_of_multiplicity (c i) (fun j => (p (i, j)).eval s) (m i) (hmult i)

/-- Complete algebraic family bridge along genuine moving projective tuples:
from an actual universal system to a polynomial coefficient family with a
nonzero constant coefficient, in the genuine global homogeneous jet matrix. -/
theorem universalSupport_normalized_parameter_family {r d : ℕ} {m : Fin r → ℕ}
    (hU : Nagata.W13.UniversalSupport r d m)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → Polynomial ℂ)
    (hbase : Function.Injective
      (configurationChartEmbedding c (fun ij => (p ij).eval 0))) :
    ∃ q : Nagata.W27.HomogeneousMonomial d → Polynomial ℂ,
      (∃ i, (q i).coeff 0 ≠ 0) ∧
      (parameterMatrix (Nagata.W27.chartPlaneJetMatrix c d m) p).mulVec q = 0 := by
  classical
  obtain ⟨E, _, hE⟩ := universalSupport_general_chart_kernels hU c p hbase
  exact normalized_kernel_of_parameter_equations
    (Nagata.W27.chartPlaneJetMatrix c d m) p E hE

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CoverNormal
attribute [-simp] _root_.OAI.Nagata.Workers.W24.planeNormalOnLine_coeff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Universal normal polynomials on line and smooth curve coverings
-/

section

/-! Genuine universal support produces one normalized homogeneous polynomial
family whose actual chart multiplicities hold at every parameter. -/

namespace Nagata.Workers.W17
open Nagata.W27 Nagata.Workers.W14 Nagata.ProjectiveGeometry

/-- A polynomial kernel family specializes to actual chart ideal powers. -/
theorem indexedPlaneFamily_chart_orders {r d : ℕ} (m : Fin r → ℕ)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → Polynomial ℂ)
    (q : HomogeneousMonomial d → Polynomial ℂ)
    (hq : (parameterMatrix (chartPlaneJetMatrix c d m) p).mulVec q = 0)
    (s : ℂ) :
    ∀ i, Nagata.AffineMultiplicity.orderAtLeast (fun j => (p (i,j)).eval s) (m i)
      (directChartHom (c i) ((indexedPlaneFamily d q).eval (MvPolynomial.C s))) := by
  have hspec := Nagata.W18.specialize_polynomial_kernel
    (parameterMatrix (chartPlaneJetMatrix c d m) p) q hq s
  rw [parameterMatrix_mulVec] at hspec
  let F := (homogeneousCoordinates (R := ℂ) d).symm (fun ν => (q ν).eval s)
  have hcoord : homogeneousCoordinates d F = fun ν => (q ν).eval s :=
    (homogeneousCoordinates d).apply_symm_apply _
  have horders := (chart_orders_iff_kernel c d m (fun ij => (p ij).eval s) F).mpr
    (by rw [hcoord]; exact hspec)
  simpa only [eval_indexedPlaneFamily_eq_coordinates_symm, F] using horders

/-- The actual family is nonzero at parameter zero and homogeneous of degree d;
all moving-configuration ordinary orders hold without a genericity assumption
on the parameter after the polynomial kernel identity is established. -/
theorem universalSupport_polynomial_family {r d : ℕ} {m : Fin r → ℕ}
    (hU : Nagata.W13.UniversalSupport r d m)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → Polynomial ℂ)
    (hbase : Function.Injective
      (configurationChartEmbedding c (fun ij => (p ij).eval 0))) :
    ∃ S : Polynomial (MvPolynomial (Fin 3) ℂ),
      S.coeff 0 ≠ 0 ∧ (∀ α, (S.coeff α).IsHomogeneous d) ∧
      ∀ s i, Nagata.AffineMultiplicity.orderAtLeast (fun j => (p (i,j)).eval s) (m i)
        (directChartHom (c i) (S.eval (MvPolynomial.C s))) := by
  obtain ⟨q, hzero, hq⟩ := universalSupport_normalized_parameter_family hU c p hbase
  exact ⟨indexedPlaneFamily d q, indexedPlaneFamily_constant_ne_zero d q hzero,
    indexedPlaneFamily_homogeneous d q, indexedPlaneFamily_chart_orders m c p q hq⟩

end Nagata.Workers.W17

end

section

namespace Nagata.Workers.W17
open scoped BigOperators
open Nagata.ProjectiveGeometry

/-- The complete algebraic input to normal specialization comes from actual
universal homogeneous equations along any distinct-based polynomial motion. -/
theorem universalSupport_degree_bounded_normal_data {r d : ℕ} {m : Fin r → ℕ}
    (hU : Nagata.W13.UniversalSupport r d m)
    (c : Fin r → Fin 3) (p : Fin r × Fin 2 → Polynomial ℂ)
    (hbase : Function.Injective
      (configurationChartEmbedding c (fun ij => (p ij).eval 0)))
    (G : MvPolynomial (Fin 3) ℂ) (k : ℕ)
    (hG : G.IsHomogeneous k) (hunit : ¬IsUnit G) (hk : 0 < k) :
    ∃ (I : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ) (u : ℕ),
      (∀ α ∈ I, ¬G ∣ T α) ∧
      (∀ α ∈ I, j α ≤ d / k ∧ (T α).IsHomogeneous (d - k * j α)) ∧
      (∀ α ∈ I, u ≤ α + j α) ∧ u ≤ d / k ∧
      (I.filter (fun α => α + j α = u)).Nonempty ∧
      ((liftedNormalPolynomial (I.filter (fun α => α + j α = u)) j T).map
        (Ideal.Quotient.mk (Ideal.span ({G} : Set (MvPolynomial (Fin 3) ℂ))))) ≠ 0 ∧
      ∀ s i, Nagata.AffineMultiplicity.orderAtLeast (fun z => (p (i,z)).eval s) (m i)
        (Nagata.Workers.W28.factoredPlaneFamily I j
          (fun α => Nagata.W27.directChartHom (c i) (T α))
          (Nagata.W27.directChartHom (c i) G) s) := by
  classical
  obtain ⟨S, hzero, hcoeff, horders⟩ := universalSupport_polynomial_family hU c p hbase
  obtain ⟨j, T, u, hfactor, hnot, hdeg, hmin, hu, hsel, hinit⟩ :=
    exists_degree_bounded_plane_initial S G d k hcoeff hG hunit hk hzero
  refine ⟨S.support, j, T, u, hnot, hdeg, hmin, hu, hsel, ?_, ?_⟩
  · simpa only [map_liftedNormalPolynomial] using hinit
  · intro s i
    rw [← directChart_factored_family S G j T hfactor (c i) s]
    exact horders s i

end Nagata.Workers.W17

end

section

/-! Simultaneous normal specialization on actual smooth marked line components.
The prescribed normal displacements are arbitrary; vertical velocities are
constructed by division by the actual nonzero normal partial derivative. -/
noncomputable section
namespace Nagata.Workers.W17
open scoped Topology BigOperators
open Nagata.ProjectiveGeometry Nagata.Workers.W28

/-- Actual universal plane equations give selected homogeneous lifts with
ordinary surface orders at every prescribed normal displacement. -/
theorem universalSupport_selected_line_data {r d : ℕ} {m : Fin r → ℕ}
    (hU : Nagata.W13.UniversalSupport r d m)
    (G : MvPolynomial (Fin 3) ℂ) (k : ℕ)
    (hG : G.IsHomogeneous k) (hk : 0 < k)
    (line ξ displacement : Fin r → ℂ)
    (hbase : Function.Injective (fun b : Fin r => (ξ b, (line b)^2 - line b * ξ b)))
    (hline : ∀ b, Nagata.W04.ReducibleSquare.lineRestriction (line b) G = 0)
    (hpartial : ∀ b, planePolynomialEval
      (MvPolynomial.pderiv 1 (Nagata.W27.directChartHom (2 : Fin 3) G))
      (ξ b, (line b)^2 - line b * ξ b) ≠ 0) :
    ∃ (indices : Finset ℕ) (j : ℕ → ℕ) (T : ℕ → MvPolynomial (Fin 3) ℂ) (u : ℕ),
      indices.Nonempty ∧ (∀ α ∈ indices, α + j α = u) ∧
      (∀ α ∈ indices, ¬G ∣ T α) ∧
      (∀ α ∈ indices, j α ≤ d / k) ∧
      (∀ α ∈ indices, (T α).IsHomogeneous (d - k * j α)) ∧
      ∀ b, (liftedNormalPolynomial indices j T).map
          (Nagata.W04.ReducibleSquare.lineRestriction (line b)) ∈
        (Nagata.W18.nestedPointIdeal (ξ b) (displacement b)) ^ (m b) := by
  classical
  let A := Nagata.W27.directChartHom (2 : Fin 3) G
  let point : Fin r → ComplexPlane := fun b => (ξ b, (line b)^2 - line b * ξ b)
  let normal : Fin r → ℂ := fun b => planePolynomialEval (MvPolynomial.pderiv 1 A) (point b)
  let V : Fin r → ComplexPlane := fun b => (0, displacement b / normal b)
  let coord : ComplexPlane → Fin 2 → ℂ := fun z a => if a = 0 then z.1 else z.2
  let motion : Fin r × Fin 2 → Polynomial ℂ := fun ba =>
    Polynomial.C (coord (point ba.1) ba.2) +
      Polynomial.X * Polynomial.C (coord (V ba.1) ba.2)
  have hmotion : ∀ b a s, (motion (b,a)).eval s = coord (point b + s • V b) a := by
    intro b a s
    simp only [motion, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X]
    dsimp only [coord]
    split_ifs <;> simp
  have hbase' : Function.Injective
      (configurationChartEmbedding (fun _ : Fin r => (2 : Fin 3))
        (fun ba => (motion ba).eval 0)) := by
    intro b b' heq
    have heq' : coord (point b) = coord (point b') := by
      apply chartPoint₂_injective (2 : Fin 3)
      simpa only [configurationChartEmbedding, hmotion, zero_smul, add_zero] using heq
    apply hbase
    apply Prod.ext
    · have hh := congrFun heq' (0 : Fin 2)
      simpa only [coord, ite_eq_left rfl] using hh
    · have hh := congrFun heq' (1 : Fin 2)
      simpa only [coord, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] using hh
  obtain ⟨I, j, T, u, hnot, hdeg, hmin, hu, hsel, hnonzero, horders⟩ :=
    universalSupport_degree_bounded_normal_data hU (fun _ => 2) motion hbase'
      G k hG (positive_homogeneous_not_isUnit hG hk) hk
  let selected := I.filter (fun α => α + j α = u)
  refine ⟨selected, j, T, u, hsel, ?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    exact (Finset.mem_filter.mp hα).2
  · intro α hα
    exact hnot α (Finset.mem_filter.mp hα).1
  · intro α hα
    exact (hdeg α (Finset.mem_filter.mp hα).1).1
  · intro α hα
    exact (hdeg α (Finset.mem_filter.mp hα).1).2
  · intro b
    have hv : polynomialGradient A (point b) (V b) = displacement b := by
      have hn : normal b ≠ 0 := hpartial b
      change planePolynomialEval (MvPolynomial.pderiv 0 A) (point b) * 0 +
        normal b * (displacement b / normal b) = displacement b
      rw [mul_zero, zero_add]
      exact mul_div_cancel₀ (displacement b) hn
    have ho : ∀ᶠ s : ℂ in 𝓝 0, s ∉ (∅ : Finset ℂ) →
        Nagata.AffineMultiplicity.orderAtLeast (coord (point b + s • V b)) (m b)
          (factoredPlaneFamily I j (fun α => Nagata.W27.directChartHom 2 (T α)) A s) := by
      exact Filter.Eventually.of_forall fun s _ => by
        simpa only [hmotion] using horders s b
    have h := line_normal_specialization I j T u hmin G (line b) (ξ b) (V b)
      (hline b) (hpartial b) ∅ (m b) ho
    change (liftedNormalPolynomial selected j T).map _ ∈
      (Nagata.W18.nestedPointIdeal (ξ b) (polynomialGradient A (point b) (V b))) ^ (m b) at h
    rwa [hv] at h

end Nagata.Workers.W17

end
end

section

/-! The simultaneous normal polynomial in the original ambient homogeneous
coefficient ring, with coefficient degree, nonzero restriction and ordinary
surface multiplicity. -/
namespace Nagata.Workers.W17
open Nagata.Workers.W28

/-- Full literal normal-polynomial conclusion on finitely many smooth line
components, with all multiplicity and prescribed-displacement quantifiers. -/
theorem universalSupport_line_normal_polynomial {r d : ℕ} {m : Fin r → ℕ}
    (hU : Nagata.W13.UniversalSupport r d m)
    (G : MvPolynomial (Fin 3) ℂ) (k : ℕ)
    (hG : G.IsHomogeneous k) (hk : 0 < k)
    (line ξ displacement : Fin r → ℂ)
    (hbase : Function.Injective (fun b : Fin r => (ξ b, (line b)^2 - line b * ξ b)))
    (hline : ∀ b, Nagata.W04.ReducibleSquare.lineRestriction (line b) G = 0)
    (hpartial : ∀ b, planePolynomialEval
      (MvPolynomial.pderiv 1 (Nagata.W27.directChartHom (2 : Fin 3) G))
      (ξ b, (line b)^2 - line b * ξ b) ≠ 0) :
    ∃ F : Polynomial (MvPolynomial (Fin 3) ℂ),
      (∀ n, (F.coeff n).IsHomogeneous (d - k*n)) ∧
      (∀ n, F.coeff n ≠ 0 → k*n ≤ d) ∧
      F.map (Ideal.Quotient.mk (Ideal.span ({G} : Set (MvPolynomial (Fin 3) ℂ)))) ≠ 0 ∧
      ∀ b, F.map (Nagata.W04.ReducibleSquare.lineRestriction (line b)) ∈
        (Nagata.W18.nestedPointIdeal (ξ b) (displacement b)) ^ (m b) := by
  obtain ⟨I, j, T, u, hne, hweight, hnot, hbound, hhom, horder⟩ :=
    universalSupport_selected_line_data hU G k hG hk line ξ displacement hbase hline hpartial
  refine ⟨liftedNormalPolynomial I j T,
    homogeneous_coeff_liftedNormalPolynomial I j T d k hhom, ?_,
    quotient_liftedNormalPolynomial_ne_zero I j T G u hne hweight hnot, horder⟩
  intro n hn
  have hb := nonzero_coeff_liftedNormalPolynomial_bound I j T (d/k) n hbound hn
  have hh := (Nat.le_div_iff_mul_le hk).mp hb
  simpa only [Nat.mul_comm] using hh

end Nagata.Workers.W17

end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_MovingLines
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Polynomial motion of smooth line configurations
-/

section

/-! Concrete chart-2 motions for the checked k²+n line-arrangement marks.
The same construction covers square k² (n=0) and every triangle r≥10 (k=3,
n=r-9). Normal displacements are arbitrary complex numbers. -/
noncomputable section
namespace Nagata.Workers.W14
open Nagata.W06.LineArrangement Nagata.ProjectiveGeometry

theorem lineMarkYDerivative_ne_zero (k n : ℕ) (hk : 0 < k)
    (i : Fin (k * k + n)) : lineMarkYDerivative k n i ≠ 0 :=
  (orderedAffinePoint_nonsingular k hk n i).2

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SquareNormal
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Normal evaluation and obstructions for square line arrangements
-/

section

/-! Choosing displacement outside the actual ambient homogeneous evaluation image. -/
noncomputable section
namespace Nagata.Workers.W24

/-- At any k² chosen coordinate representatives, degree-k plane forms have an
evaluation image of dimension strictly below k² for k≥4. -/
theorem exists_displacement_outside_homogeneousEvaluation {ι : Type*} [Fintype ι]
    (k : ℕ) (hk : 4 ≤ k) (hcard : Fintype.card ι = k * k)
    (a : ι → Fin 3 → ℂ) :
    ∃ c : ι → ℂ, c ∉ (homogeneousEvaluation k a).range := by
  apply exists_vector_outside_range
  change Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k) <
    Module.finrank ℂ (ι → ℂ)
  rw [Nagata.W02.finrank_homogeneousSubmodule,
    Module.finrank_fintype_fun_eq_card, hcard]
  exact ambientDegreeK_dimension_lt k hk

/-- The precise ordered grid of k marks on each of k lines. -/
theorem exists_grid_displacement (k : ℕ) (hk : 4 ≤ k)
    (a : Fin k × Fin k → Fin 3 → ℂ) :
    ∃ c : Fin k × Fin k → ℂ, c ∉ (homogeneousEvaluation k a).range := by
  apply exists_displacement_outside_homogeneousEvaluation k hk
  simp

end Nagata.Workers.W24

end
end

section

noncomputable section
namespace Nagata.Workers.W24
open Polynomial
open Nagata.W04.ReducibleSquare Nagata.W18

/-- Local surface orders at arbitrary normal displacements force the highest
coefficient to vanish on every component when its index is below m. -/
theorem normal_top_coefficients_zero {K : Type*} [Field K] [CharZero K]
    (k m J : ℕ) (hk : 3 ≤ k) (hJm : J < m)
    (H : ℕ → Polynomial (Polynomial K))
    (cFirst : ℕ → K) (cTail : ℕ → ℕ → K)
    (hdegree : ∀ i < k, (H i).natDegree ≤ J)
    (hbase : ∀ i < k, ((H i).coeff J).natDegree ≤ k * (m - J))
    (hfirst : ∀ i < k, H i ∈
      (nestedPointIdeal (-((firstMark k i : ℕ) : K)) (cFirst i)) ^ m)
    (htail : ∀ i < k, ∀ s < k - 1, H i ∈
      (nestedPointIdeal (-((s + 2 : ℕ) : K)) (cTail i s)) ^ m)
    (hglue : ∀ i < k, ∀ j < k,
      ((H i).coeff J).eval ((i + j : ℕ) : K) =
      ((H j).coeff J).eval ((i + j : ℕ) : K)) :
    ∀ i < k, (H i).coeff J = 0 := by
  apply line_family_zero_of_marked_factors k (m - J) hk (by omega)
    (fun i => (H i).coeff J) hbase
  · intro i hi
    simpa only [map_neg, sub_neg_eq_add] using
      top_coefficient_base_divisibility (H i) (-((firstMark k i : ℕ) : K))
        (cFirst i) m J (hdegree i hi) (hfirst i hi)
  · intro i hi s hs
    simpa only [map_neg, sub_neg_eq_add] using
      top_coefficient_base_divisibility (H i) (-((s + 2 : ℕ) : K))
        (cTail i s) m J (hdegree i hi) (htail i hi s hs)
  · exact hglue

/-- A nonzero highest component, together with the degree-weight bound, forces
the last possible index and the square equality d=k*m. -/
theorem normal_top_index_eq_and_degree_eq {K : Type*} [Field K] [CharZero K]
    (k d m J : ℕ) (hk : 3 ≤ k) (hd : d ≤ k * m) (hweight : k * J ≤ d)
    (H : ℕ → Polynomial (Polynomial K))
    (cFirst : ℕ → K) (cTail : ℕ → ℕ → K)
    (hdegree : ∀ i < k, (H i).natDegree ≤ J)
    (hbase : ∀ i < k, ((H i).coeff J).natDegree ≤ d - k * J)
    (hfirst : ∀ i < k, H i ∈
      (nestedPointIdeal (-((firstMark k i : ℕ) : K)) (cFirst i)) ^ m)
    (htail : ∀ i < k, ∀ s < k - 1, H i ∈
      (nestedPointIdeal (-((s + 2 : ℕ) : K)) (cTail i s)) ^ m)
    (hglue : ∀ i < k, ∀ j < k,
      ((H i).coeff J).eval ((i + j : ℕ) : K) =
      ((H j).coeff J).eval ((i + j : ℕ) : K))
    (hne : ∃ i < k, (H i).coeff J ≠ 0) : J = m ∧ d = k * m := by
  have hle : J ≤ m := leadingIndex_le_m k d m J (by omega) hweight hd
  have hnot : ¬ J < m := by
    intro hlt
    have hz := normal_top_coefficients_zero k m J hk hlt H cFirst cTail hdegree
      (fun i hi => (hbase i hi).trans (by
        simpa only [Nat.mul_sub_left_distrib] using Nat.sub_le_sub_right hd (k * J)))
      hfirst htail hglue
    obtain ⟨i, hi, hni⟩ := hne
    exact hni (hz i hi)
  have heq : J = m := by omega
  exact ⟨heq, Nat.le_antisymm hd (by simpa only [heq] using hweight)⟩

end Nagata.Workers.W24

end
end

section

/-! Equality-case obstruction from actual local normal polynomials. -/
namespace Nagata.Workers.W24
open Polynomial Nagata.W18

/-- A constant nonzero highest coefficient turns the local order equations into
an impossible evaluation vector when the displacement is outside the image. -/
theorem normal_evaluation_contradiction {K V ι : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V]
    (E : V →ₗ[K] (ι → K)) (c : ι → K) (hc : c ∉ E.range)
    (m : ℕ) (hm : 0 < m) (a : K) (ha : a ≠ 0)
    (H : ι → Polynomial (Polynomial K)) (base : ι → K)
    (hdegree : ∀ i, (H i).natDegree ≤ m)
    (horder : ∀ i, H i ∈ (nestedPointIdeal (base i) (c i)) ^ m)
    (htop : ∀ i, ((H i).coeff m).eval (base i) = a)
    (s : V) (hprevious : ∀ i, E s i = ((H i).coeff (m - 1)).eval (base i)) :
    False := by
  apply evaluation_coefficient_contradiction E c hc (-(m : K) * a)
    (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))) ha) s
  funext i
  change E s i = (-(m : K) * a) * c i
  rw [hprevious i]
  have h := surface_order_penultimate_coefficient (H i) (base i) (c i) m hm
    (hdegree i) (horder i) (by rw [htop i]; exact ha)
  simpa only [htop i] using h

end Nagata.Workers.W24

end

section

/-! Actual homogeneous-plane lifts in the lower-index square argument. -/
noncomputable section
namespace Nagata.Workers.W24
open Polynomial Nagata.W18
open Nagata.W04.ReducibleSquare

theorem lineRestriction_union_zero (k : ℕ) (i : Fin k) :
    Nagata.W04.ReducibleSquare.lineRestriction (i.val : ℂ) (homogeneousLineUnion ℂ k) = 0 := by
  apply (affine_lineRestriction_eq_zero_iff _ i.val k (homogeneousLineUnion_homogeneous k)).mpr
  exact (homogeneousUnion_dvd_iff_restrictions_zero k _).mp dvd_rfl i

/-- A nonzero quotient normal polynomial with actual homogeneous plane lifts
and local marked orders has last index m and exact equality degree k*m. -/
theorem plane_normal_top_index_eq_and_degree_eq
    (k d m : ℕ) (hk : 3 ≤ k) (hd : d ≤ k * m)
    (F : Polynomial (MvPolynomial (Fin 3) ℂ))
    (hhom : ∀ j, (F.coeff j).IsHomogeneous (d - k * j))
    (hweight : ∀ j, F.coeff j ≠ 0 → k * j ≤ d)
    (hne : normalResiduePolynomial (homogeneousLineUnion ℂ k) F ≠ 0)
    (cFirst : ℕ → ℂ) (cTail : ℕ → ℕ → ℂ)
    (hfirst : ∀ i < k, planeNormalOnLine F i ∈
      (nestedPointIdeal (-((firstMark k i : ℕ) : ℂ)) (cFirst i)) ^ m)
    (htail : ∀ i < k, ∀ s < k - 1, planeNormalOnLine F i ∈
      (nestedPointIdeal (-((s + 2 : ℕ) : ℂ)) (cTail i s)) ^ m) :
    (normalResiduePolynomial (homogeneousLineUnion ℂ k) F).natDegree = m ∧ d = k * m := by
  let J := (normalResiduePolynomial (homogeneousLineUnion ℂ k) F).natDegree
  have hnot : ¬ homogeneousLineUnion ℂ k ∣ F.coeff J :=
    top_normalResidue_coefficient_not_dvd _ _ hne
  have hcoeff : F.coeff J ≠ 0 := by
    intro hz
    exact hnot (hz ▸ dvd_zero _)
  apply normal_top_index_eq_and_degree_eq k d m J hk hd (hweight J hcoeff)
    (planeNormalOnLine F) cFirst cTail
  · intro i hi
    exact restriction_natDegree_le_normalResidue_degree _ F _
      (lineRestriction_union_zero k ⟨i, hi⟩)
  · intro i hi
    rw [planeNormalOnLine_coeff]
    exact Nagata.W02.lineRestriction_natDegree_le (i : ℂ) (F.coeff J) (d - k * J) (hhom J)
  · exact hfirst
  · exact htail
  · intro i hi j hj
    simp only [planeNormalOnLine_coeff]
    simpa only [Nat.cast_add] using lineRestriction_node_gluing (F.coeff J) (i : ℂ) (j : ℂ)
  · obtain ⟨i, hi⟩ := exists_nonzero_affine_lineRestriction k (d - k * J)
      (F.coeff J) (hhom J) hnot
    exact ⟨i.val, i.isLt, by simpa only [planeNormalOnLine_coeff] using hi⟩

end Nagata.Workers.W24

end
end

section

/-! Equality exclusion using actual degree-zero and degree-k homogeneous lifts. -/
noncomputable section
namespace Nagata.Workers.W24
open Polynomial Nagata.W18

/-- The square equality case is impossible for an outside-image displacement.
The central object is an actual polynomial with homogeneous plane coefficients;
only its local normal-point orders are an input from specialization. -/
theorem plane_normal_equality_contradiction {ι : Type*}
    (k m : ℕ) (hm : 0 < m)
    (component : ι → Fin k) (base c : ι → ℂ)
    (hc : c ∉ (homogeneousEvaluation k
      (fun i => componentCoordinates (component i).val (base i))).range)
    (F : Polynomial (MvPolynomial (Fin 3) ℂ))
    (hhom : ∀ j, (F.coeff j).IsHomogeneous (k * m - k * j))
    (hne : normalResiduePolynomial (homogeneousLineUnion ℂ k) F ≠ 0)
    (hindex : (normalResiduePolynomial (homogeneousLineUnion ℂ k) F).natDegree = m)
    (horder : ∀ i, planeNormalOnLine F (component i).val ∈
      (nestedPointIdeal (base i) (c i)) ^ m) : False := by
  have hnot : ¬ homogeneousLineUnion ℂ k ∣ F.coeff m := by
    simpa only [hindex] using top_normalResidue_coefficient_not_dvd _ _ hne
  have hcoeff : F.coeff m ≠ 0 := by
    intro hz
    exact hnot (hz ▸ dvd_zero _)
  let T : PlaneForms 0 := ⟨F.coeff m, by
    change (F.coeff m).IsHomogeneous 0
    simpa only [Nat.sub_self] using hhom m⟩
  let a := (F.coeff m).coeff 0
  have hconstant : F.coeff m = MvPolynomial.C a := degreeZeroForm_eq_constant T
  have ha : a ≠ 0 := by
    intro hz
    exact hcoeff (by rw [hconstant, hz, MvPolynomial.C_0])
  let s : PlaneForms k := ⟨F.coeff (m - 1), by
    change (F.coeff (m - 1)).IsHomogeneous k
    simpa only [penultimate_exponent k m hm] using hhom (m - 1)⟩
  refine normal_evaluation_contradiction
    (homogeneousEvaluation k (fun i => componentCoordinates (component i).val (base i)))
    c hc m hm a ha (fun i => planeNormalOnLine F (component i).val) base
    ?_ horder ?_ s ?_
  · intro i
    have h := restriction_natDegree_le_normalResidue_degree (homogeneousLineUnion ℂ k)
      F (Nagata.W04.ReducibleSquare.lineRestriction ((component i).val : ℂ))
      (lineRestriction_union_zero k (component i))
    simpa only [planeNormalOnLine, hindex] using h
  · intro i
    rw [planeNormalOnLine_coeff, hconstant]
    simp [Nagata.W04.ReducibleSquare.lineRestriction]
  · intro i
    rw [homogeneousEvaluation_apply, planeNormalOnLine_coeff,
      Nagata.W04.ReducibleSquare.lineRestriction_eval]
    rfl

end Nagata.Workers.W24

end
end

section

/-! Algebraic square obstruction on the k-line marked arrangement. -/
noncomputable section
namespace Nagata.Workers.W24
open Polynomial Nagata.W18
open Nagata.W06.LineArrangement

/-- All source-constructed homogeneous lifts are excluded by a single
outside-image displacement. The local multiplicity condition is an actual
ideal-power condition on literal coefficientwise line restrictions. -/
theorem square_normal_obstruction (k d m : ℕ) (hk : 4 ≤ k) (hm : 0 < m)
    (hd : d ≤ k * m) (c : Fin k × Fin k → ℂ)
    (hc : c ∉ (homogeneousEvaluation k (squareMarkedCoordinates k)).range)
    (F : Polynomial (MvPolynomial (Fin 3) ℂ))
    (hhom : ∀ j, (F.coeff j).IsHomogeneous (d - k * j))
    (hweight : ∀ j, F.coeff j ≠ 0 → k * j ≤ d)
    (hne : normalResiduePolynomial (homogeneousLineUnion ℂ k) F ≠ 0)
    (horder : ∀ p : Fin k × Fin k, planeNormalOnLine F p.1.val ∈
      (nestedPointIdeal (squareMarkedBase k p) (c p)) ^ m) : False := by
  have hkpos : 0 < k := by omega
  let cFirst : ℕ → ℂ := fun i => if hi : i < k then c (⟨i, hi⟩, ⟨0, hkpos⟩) else 0
  let cTail : ℕ → ℕ → ℂ := fun i s =>
    if hi : i < k then if hs : s + 1 < k then c (⟨i, hi⟩, ⟨s + 1, hs⟩) else 0 else 0
  have hfirst : ∀ i < k, planeNormalOnLine F i ∈
      (nestedPointIdeal (-((Nagata.W04.ReducibleSquare.firstMark k i : ℕ) : ℂ))
        (cFirst i)) ^ m := by
    intro i hi
    simpa only [squareMarkedBase, markedCoordinate_zero, cFirst, dite_eq_left hi] using
      horder (⟨i, hi⟩, ⟨0, hkpos⟩)
  have htail : ∀ i < k, ∀ s < k - 1, planeNormalOnLine F i ∈
      (nestedPointIdeal (-((s + 2 : ℕ) : ℂ)) (cTail i s)) ^ m := by
    intro i hi s hs
    have hs' : s + 1 < k := by omega
    simpa only [squareMarkedBase, markedCoordinate_of_ne_zero k i ⟨s + 1, hs'⟩
      (by change s + 1 ≠ 0; omega), cTail, dite_eq_left hi, dite_eq_left hs', Nat.add_assoc] using
      horder (⟨i, hi⟩, ⟨s + 1, hs'⟩)
  obtain ⟨hindex, hdm⟩ := plane_normal_top_index_eq_and_degree_eq k d m (by omega)
    hd F hhom hweight hne cFirst cTail hfirst htail
  apply plane_normal_equality_contradiction k m hm Prod.fst (squareMarkedBase k) c hc
    F (by simpa only [hdm] using hhom) hne hindex horder

/-- One displacement excludes all degrees and positive multiplicities in the
square slope range at once, for genuine normal polynomials with plane lifts. -/
theorem exists_square_normal_obstruction (k : ℕ) (hk : 4 ≤ k) :
    ∃ c : Fin k × Fin k → ℂ, ∀ d m : ℕ, 0 < m → d ≤ k * m →
      ∀ F : Polynomial (MvPolynomial (Fin 3) ℂ),
      (∀ j, (F.coeff j).IsHomogeneous (d - k * j)) →
      (∀ j, F.coeff j ≠ 0 → k * j ≤ d) →
      normalResiduePolynomial (homogeneousLineUnion ℂ k) F ≠ 0 →
      ¬ (∀ p : Fin k × Fin k, planeNormalOnLine F p.1.val ∈
        (nestedPointIdeal (squareMarkedBase k p) (c p)) ^ m) := by
  obtain ⟨c, hc⟩ := exists_grid_displacement k hk (squareMarkedCoordinates k)
  exact ⟨c, fun d m hm hd F hhom hweight hne horder =>
    square_normal_obstruction k d m hk hm hd c hc F hhom hweight hne horder⟩

end Nagata.Workers.W24

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LineNormalData
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nested derivatives and normal data for moving lines
-/

section

/-! The actual outer polynomial derivative is the Y partial derivative under
our proved two-variable coordinate-ring isomorphism. -/
noncomputable section
namespace Nagata.Workers.W14
open Nagata.W18

 theorem pderiv_one_innerPolynomial {K : Type*} [CommRing K] (P : Polynomial K) :
    MvPolynomial.pderiv (1 : Fin 2)
      (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2)) P) = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n a =>
    simp [Polynomial.eval₂_monomial]

 theorem pderiv_one_nestedToBivariate {K : Type*} [CommRing K]
    (H : Polynomial (Polynomial K)) :
    MvPolynomial.pderiv (1 : Fin 2) (nestedToBivariate H) =
      nestedToBivariate H.derivative := by
  induction H using Polynomial.induction_on' with
  | add P Q hP hQ => simp [hP, hQ]
  | monomial n a =>
    simp [nestedToBivariate, Polynomial.eval₂_monomial, Polynomial.derivative_monomial,
      pderiv_one_innerPolynomial]
    ring

 theorem planePolynomialEval_nestedToBivariate
    (H : Polynomial (Polynomial ℂ)) (p : ℂ × ℂ) :
    Nagata.Workers.W28.planePolynomialEval (nestedToBivariate H) p =
      Nagata.W06.LineArrangement.planeEval H p.1 p.2 := by
  unfold Nagata.Workers.W28.planePolynomialEval
  rw [← Nagata.W18.nestedEvaluation_eq_polynomialEvaluation]
  change (Polynomial.evalRingHom p.1) (H.eval (Polynomial.C p.2)) =
    H.eval₂ (Polynomial.evalRingHom p.1) p.2
  simpa using
    (Polynomial.eval₂_at_apply (p := H) (Polynomial.evalRingHom p.1) (Polynomial.C p.2)).symm

 theorem planePolynomialEval_pderiv_one_nestedToBivariate
    (H : Polynomial (Polynomial ℂ)) (p : ℂ × ℂ) :
    Nagata.Workers.W28.planePolynomialEval
      (MvPolynomial.pderiv 1 (nestedToBivariate H)) p =
      Nagata.W06.LineArrangement.planeEval H.derivative p.1 p.2 := by
  rw [pderiv_one_nestedToBivariate, planePolynomialEval_nestedToBivariate]

end Nagata.Workers.W14

end
end

section

/-! All geometric inputs to selected-line specialization, certified at the
actual k²+n marked points. -/
noncomputable section
namespace Nagata.Workers.W14
open Nagata.W06.LineArrangement Nagata.Workers.W28

theorem orderedAffinePoint_graph (k n : ℕ) (hk : 0 < k) (i : Fin (k*k+n)) :
    orderedAffinePoint k n i = ((orderedAffinePoint k n i).1,
      (orderedLineScalar k n hk i)^2 - orderedLineScalar k n hk i *
        (orderedAffinePoint k n i).1) := by
  unfold orderedAffinePoint orderedLineScalar orderedLineIndex
  cases (configurationIndexEquiv k n).symm i with
  | inl p => rfl
  | inr t => simp [mixedPoint, extraPoint]

theorem orderedLine_graph_injective (k n : ℕ) (hk : 0 < k) :
    Function.Injective (fun i : Fin (k*k+n) => ((orderedAffinePoint k n i).1,
      (orderedLineScalar k n hk i)^2 - orderedLineScalar k n hk i *
        (orderedAffinePoint k n i).1)) := by
  simpa only [← orderedAffinePoint_graph] using orderedAffinePoint_injective k n

theorem orderedLine_restriction_zero (k n : ℕ) (hk : 0 < k) (i : Fin (k*k+n)) :
    Nagata.W04.ReducibleSquare.lineRestriction (orderedLineScalar k n hk i)
      (Nagata.Workers.W24.homogeneousLineUnion ℂ k) = 0 :=
  Nagata.Workers.W24.lineRestriction_union_zero k (orderedLineIndex k n hk i)

theorem lineMark_actual_partial (k n : ℕ) (i : Fin (k*k+n)) :
    planePolynomialEval (MvPolynomial.pderiv 1 (Nagata.W27.directChartHom 2
      (Nagata.Workers.W24.homogeneousLineUnion ℂ k))) (orderedAffinePoint k n i) =
      lineMarkYDerivative k n i := by
  rw [Nagata.Workers.W24.directChart_union_eq_nestedToBivariate,
    planePolynomialEval_pderiv_one_nestedToBivariate]
  rfl

theorem orderedLine_partial_ne_zero (k n : ℕ) (hk : 0 < k) (i : Fin (k*k+n)) :
    planePolynomialEval (MvPolynomial.pderiv 1 (Nagata.W27.directChartHom 2
      (Nagata.Workers.W24.homogeneousLineUnion ℂ k)))
      ((orderedAffinePoint k n i).1, (orderedLineScalar k n hk i)^2 -
        orderedLineScalar k n hk i * (orderedAffinePoint k n i).1) ≠ 0 := by
  rw [← orderedAffinePoint_graph, lineMark_actual_partial]
  exact lineMarkYDerivative_ne_zero k n hk i

end Nagata.Workers.W14

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_LowDegree
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
attribute [-simp] _root_.OAI.Nagata.Workers.W24.planeNormalOnLine_coeff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Nonzero low-degree homogeneous equations and configurations
-/

section

/-!
# Reduced-triangle algebraic low-degree obstruction
-/
noncomputable section
namespace Nagata.W03.LowDegree
open Polynomial
open Nagata.W04.ReducibleSquare

variable {K : Type*} [Field K]

/-- Nine marked multiplicity conditions annihilate every coefficient below m
when d≤3m, including the equality-degree case on the reduced triangle. -/
theorem lower_coefficient_restrictions_zero [CharZero K]
    (R : ℕ → MvPolynomial (Fin 3) K) (d m : ℕ) (hdm : d ≤ 3 * m)
    (hdegree : ∀ j ≤ d / 3, ∀ i : ℕ, i < 3 →
      (lineRestriction (i : K) (R j)).natDegree ≤ d - 3 * j)
    (hfirst : ∀ j ≤ d / 3, j < m → ∀ i : ℕ, i < 3 →
      (X + C ((firstMark 3 i : ℕ) : K)) ^ (m - j) ∣ lineRestriction (i : K) (R j))
    (htail : ∀ j ≤ d / 3, j < m → ∀ i : ℕ, i < 3 → ∀ s < 2,
      (X + C ((s + 2 : ℕ) : K)) ^ (m - j) ∣ lineRestriction (i : K) (R j)) :
    ∀ j ≤ d / 3, j < m → ∀ i : ℕ, i < 3 → lineRestriction (i : K) (R j) = 0 := by
  intro j hj hjm
  apply ambient_restrictions_zero 3 (m - j) (by decide) (by omega) (R j)
  · intro i hi
    exact (hdegree j hj i hi).trans (by omega)
  · exact hfirst j hj hjm
  · simpa using htail j hj hjm

/-- If d<3m all component normal polynomials vanish. This conclusion involves
actual polynomials, not a formal coefficient-vanishing predicate. -/
theorem strict_low_degree_lineNormal_zero
    (R : ℕ → MvPolynomial (Fin 3) K) (d m : ℕ) (hdm : d < 3 * m)
    (hlower : ∀ j ≤ d / 3, j < m → ∀ i : ℕ, i < 3 →
      lineRestriction (i : K) (R j) = 0) :
    ∀ i : ℕ, i < 3 → lineNormalPolynomial R d i = 0 := by
  intro i hi
  unfold lineNormalPolynomial
  apply Finset.sum_eq_zero
  intro j hj
  have hjd : j ≤ d / 3 := by simpa using hj
  have hjm : j < m := by omega
  rw [hlower j hjd hjm i hi, map_zero]

/-- At d=3m, vanishing of all lower coefficients leaves the actual top monomial. -/
theorem equality_lineNormal_shape
    (R : ℕ → MvPolynomial (Fin 3) K) (m : ℕ) (a : K)
    (hlower : ∀ j < m, ∀ i : ℕ, i < 3 → lineRestriction (i : K) (R j) = 0)
    (htop : R m = MvPolynomial.C a) :
    ∀ i : ℕ, i < 3 → lineNormalPolynomial R (3 * m) i = Polynomial.monomial m (C a) := by
  intro i hi
  unfold lineNormalPolynomial
  simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  rw [Finset.sum_range_succ]
  have hsum : (∑ j ∈ Finset.range m,
      Polynomial.monomial j (lineRestriction (i : K) (R j))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hlower j (Finset.mem_range.mp hj) i hi, map_zero]
  rw [hsum, zero_add, htop]
  congr 1
  simp [lineRestriction]

/-- Evaluation in the base coordinate preserves the top monomial and its scalar. -/
theorem equality_fiber_shape
    (R : ℕ → MvPolynomial (Fin 3) K) (m i : ℕ) (U a : K)
    (hshape : lineNormalPolynomial R (3 * m) i = Polynomial.monomial m (C a)) :
    fiberPolynomial R (3 * m) i U = Polynomial.monomial m a := by
  simp [fiberPolynomial, hshape]

/-- A pure nonzero top monomial cannot have positive root order at a nonzero
fiber displacement. The divisibility premise is ordinary polynomial multiplicity. -/
theorem pure_fiber_root_forces_scalar_zero (m : ℕ) (hm : 0 < m) (a c : K)
    (hc : c ≠ 0) (hroot : (X - C c) ^ m ∣ Polynomial.monomial m a) : a = 0 := by
  obtain ⟨q, hq⟩ := hroot
  have hval := congrArg (Polynomial.eval c) hq
  have haz : a * c ^ m = 0 := by simpa [Nat.ne_of_gt hm] using hval
  exact (mul_eq_zero.mp haz).resolve_right (pow_ne_zero m hc)

theorem equality_low_degree_contradiction
    (R : ℕ → MvPolynomial (Fin 3) K) (m : ℕ) (hm : 0 < m) (a U c : K)
    (hlower : ∀ j < m, ∀ i : ℕ, i < 3 → lineRestriction (i : K) (R j) = 0)
    (htop : R m = MvPolynomial.C a)
    (hnonzero : ∃ i < 3, lineNormalPolynomial R (3 * m) i ≠ 0)
    (hc : c ≠ 0)
    (hroot : (X - C c) ^ m ∣ fiberPolynomial R (3 * m) 0 U) : False := by
  have hshape := equality_lineNormal_shape R m a hlower htop
  have hfiber := equality_fiber_shape R m 0 U a (hshape 0 (by decide))
  rw [hfiber] at hroot
  have ha := pure_fiber_root_forces_scalar_zero m hm a c hc hroot
  obtain ⟨i, hi, hne⟩ := hnonzero
  apply hne
  rw [hshape i hi, ha, Polynomial.C_0, map_zero]

/-- Combined low-degree branch: these actual coefficient and fiber conditions
force d>3m. The top-constant condition follows from homogeneous degree zero. -/
theorem degree_gt_three_mul_of_normal_polynomial [CharZero K]
    (R : ℕ → MvPolynomial (Fin 3) K) (d m : ℕ) (hm : 0 < m) (U c : K)
    (hdegree : ∀ j ≤ d / 3, ∀ i : ℕ, i < 3 →
      (lineRestriction (i : K) (R j)).natDegree ≤ d - 3 * j)
    (hfirst : ∀ j ≤ d / 3, j < m → ∀ i : ℕ, i < 3 →
      (X + C ((firstMark 3 i : ℕ) : K)) ^ (m - j) ∣ lineRestriction (i : K) (R j))
    (htail : ∀ j ≤ d / 3, j < m → ∀ i : ℕ, i < 3 → ∀ s < 2,
      (X + C ((s + 2 : ℕ) : K)) ^ (m - j) ∣ lineRestriction (i : K) (R j))
    (htop : d = 3 * m → ∃ a : K, R m = MvPolynomial.C a)
    (hnonzero : ∃ i < 3, lineNormalPolynomial R d i ≠ 0)
    (hc : c ≠ 0)
    (hroot : (X - C c) ^ m ∣ fiberPolynomial R d 0 U) : 3 * m < d := by
  by_contra h
  have hdm : d ≤ 3 * m := by omega
  have hlower := lower_coefficient_restrictions_zero R d m hdm hdegree hfirst htail
  rcases lt_or_eq_of_le hdm with hlt | heq
  · obtain ⟨i, hi, hne⟩ := hnonzero
    exact hne (strict_low_degree_lineNormal_zero R d m hlt hlower i hi)
  · obtain ⟨a, ha⟩ := htop heq
    subst d
    apply equality_low_degree_contradiction R m hm a U c _ ha hnonzero hc hroot
    intro j hj i hi
    exact hlower j (by omega) hj i hi

/-- The ambient total-degree bounds discharge both the component-degree premise
and the common constant leading coefficient. Genuine homogeneous degree bounds
imply these total-degree bounds; no smooth-curve section theorem is used. -/
theorem degree_gt_three_mul_of_ambient_normal_polynomial [CharZero K]
    (R : ℕ → MvPolynomial (Fin 3) K) (d m : ℕ) (hm : 0 < m) (U c : K)
    (hdegree : ∀ j ≤ d / 3, (R j).totalDegree ≤ d - 3 * j)
    (hfirst : ∀ j ≤ d / 3, j < m → ∀ i : ℕ, i < 3 →
      (X + C ((firstMark 3 i : ℕ) : K)) ^ (m - j) ∣ lineRestriction (i : K) (R j))
    (htail : ∀ j ≤ d / 3, j < m → ∀ i : ℕ, i < 3 → ∀ s < 2,
      (X + C ((s + 2 : ℕ) : K)) ^ (m - j) ∣ lineRestriction (i : K) (R j))
    (hnonzero : ∃ i < 3, lineNormalPolynomial R d i ≠ 0)
    (hc : c ≠ 0)
    (hroot : (X - C c) ^ m ∣ fiberPolynomial R d 0 U) : 3 * m < d := by
  apply degree_gt_three_mul_of_normal_polynomial R d m hm U c _ hfirst htail _
    hnonzero hc hroot
  · intro j hj i hi
    exact (Nagata.W02.lineRestriction_natDegree_le_totalDegree (i : K) (R j)).trans
      (hdegree j hj)
  · intro hd
    have hmdegree : (R m).totalDegree = 0 := by
      have h := hdegree m (by omega)
      omega
    exact ⟨(R m).coeff 0, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hmdegree⟩

end Nagata.W03.LowDegree

end
end

section

noncomputable section
namespace Nagata.W03.LowDegree
open Polynomial
open Nagata.W04.ReducibleSquare
variable {K : Type*} [Field K]

/-- A nonzero quotient normal polynomial has an actual nonzero residue coefficient. -/
theorem exists_nondivisible_coefficient_of_quotientNormal_ne_zero
    (R : ℕ → MvPolynomial (Fin 3) K) (d : ℕ) (G : MvPolynomial (Fin 3) K)
    (hN : quotientNormalPolynomial R d G ≠ 0) :
    ∃ j ≤ d / 3, ¬ G ∣ R j := by
  by_contra h
  push Not at h
  apply hN
  unfold quotientNormalPolynomial
  apply Finset.sum_eq_zero
  intro j hj
  have hdiv := h j (by simpa using hj)
  have hzero : Ideal.Quotient.mk (Ideal.span ({G} : Set (MvPolynomial (Fin 3) K)))
      (R j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdiv)
  rw [hzero, map_zero]

/-- The j-th coefficient of the actual component polynomial is its line restriction. -/
theorem coeff_lineNormalPolynomial
    (R : ℕ → MvPolynomial (Fin 3) K) (d i j : ℕ) (hj : j ≤ d / 3) :
    (lineNormalPolynomial R d i).coeff j = lineRestriction (i : K) (R j) := by
  classical
  simp [lineNormalPolynomial, Polynomial.coeff_monomial,
    Finset.mem_range.mpr (show j < d / 3 + 1 by omega)]

/-- A proved component-noncancellation bridge transports the genuine quotient
nonzero condition to a nonzero component normal polynomial. -/
theorem exists_nonzero_lineNormal_of_quotientNormal_ne_zero
    (R : ℕ → MvPolynomial (Fin 3) K) (d : ℕ) (G : MvPolynomial (Fin 3) K)
    (hN : quotientNormalPolynomial R d G ≠ 0)
    (hcomponents : ∀ j ≤ d / 3, ¬ G ∣ R j →
      ∃ i : ℕ, i < 3 ∧ lineRestriction (i : K) (R j) ≠ 0) :
    ∃ i < 3, lineNormalPolynomial R d i ≠ 0 := by
  obtain ⟨j, hj, hdiv⟩ := exists_nondivisible_coefficient_of_quotientNormal_ne_zero R d G hN
  obtain ⟨i, hi, hres⟩ := hcomponents j hj hdiv
  refine ⟨i, hi, ?_⟩
  intro hzero
  apply hres
  rw [← coeff_lineNormalPolynomial R d i j hj, hzero, Polynomial.coeff_zero]

/-- The finite quotient sum agrees with mapping the actual normal polynomial
when its coefficient support obeys the source exponent bound. -/
theorem quotientNormalPolynomial_coeff_eq_map
    (F : Polynomial (MvPolynomial (Fin 3) K)) (d : ℕ) (G : MvPolynomial (Fin 3) K)
    (hbound : ∀ j, d / 3 < j → F.coeff j = 0) :
    quotientNormalPolynomial F.coeff d G =
      F.map (Ideal.Quotient.mk (Ideal.span ({G} : Set (MvPolynomial (Fin 3) K)))) := by
  classical
  ext j
  by_cases hj : j ≤ d / 3
  · simp [quotientNormalPolynomial, Polynomial.coeff_monomial,
      Finset.mem_range.mpr (show j < d / 3 + 1 by omega)]
  · have hjgt : d / 3 < j := by omega
    simp [quotientNormalPolynomial, Polynomial.coeff_monomial,
      (show ¬ j < d / 3 + 1 by omega), hbound j hjgt]

theorem quotientNormalPolynomial_ne_zero_of_map_ne_zero
    (F : Polynomial (MvPolynomial (Fin 3) K)) (d : ℕ) (G : MvPolynomial (Fin 3) K)
    (hbound : ∀ j, d / 3 < j → F.coeff j = 0)
    (hN : F.map (Ideal.Quotient.mk
      (Ideal.span ({G} : Set (MvPolynomial (Fin 3) K)))) ≠ 0) :
    quotientNormalPolynomial F.coeff d G ≠ 0 := by
  rwa [quotientNormalPolynomial_coeff_eq_map F d G hbound]

end Nagata.W03.LowDegree

end
end

section

/-! Convert actual point-ideal-power multiplicity conditions into the low-degree
coefficient and fiber obstruction. This discharges the coefficient-order step
at zero normal displacement with no highest-coefficient restriction. -/
noncomputable section
namespace Nagata.W03.LowDegree
open Polynomial
open Nagata.W04.ReducibleSquare Nagata.W18
variable {K : Type*} [Field K]

/-- The marked surface orders at zero displacement give the exact first and
tail root-factor conditions needed by the triangle coefficient obstruction. -/
theorem marked_factors_of_zero_surface_orders
    (R : ℕ → MvPolynomial (Fin 3) K) (d m : ℕ)
    (hfirst : ∀ i < 3, lineNormalPolynomial R d i ∈
      (nestedPointIdeal (-((firstMark 3 i : ℕ) : K)) 0) ^ m)
    (htail : ∀ i < 3, ∀ s < 2, lineNormalPolynomial R d i ∈
      (nestedPointIdeal (-((s + 2 : ℕ) : K)) 0) ^ m) :
    (∀ j ≤ d / 3, ∀ i : ℕ, i < 3 →
      (X + C ((firstMark 3 i : ℕ) : K)) ^ (m - j) ∣ lineRestriction (i : K) (R j)) ∧
    (∀ j ≤ d / 3, ∀ i : ℕ, i < 3 → ∀ s < 2,
      (X + C ((s + 2 : ℕ) : K)) ^ (m - j) ∣ lineRestriction (i : K) (R j)) := by
  constructor
  · intro j hj i hi
    have h := all_coefficients_base_divisibility_at_zero (lineNormalPolynomial R d i)
      (-((firstMark 3 i : ℕ) : K)) m (hfirst i hi) j
    simpa only [coeff_lineNormalPolynomial R d i j hj, map_neg, sub_neg_eq_add] using h
  · intro j hj i hi s hs
    have h := all_coefficients_base_divisibility_at_zero (lineNormalPolynomial R d i)
      (-((s + 2 : ℕ) : K)) m (htail i hi s hs) j
    simpa only [coeff_lineNormalPolynomial R d i j hj, map_neg, sub_neg_eq_add] using h

theorem degree_gt_three_mul_of_surface_orders [CharZero K]
    (R : ℕ → MvPolynomial (Fin 3) K) (d m : ℕ) (hm : 0 < m) (U c : K)
    (hdegree : ∀ j ≤ d / 3, (R j).totalDegree ≤ d - 3 * j)
    (hfirst : ∀ i < 3, lineNormalPolynomial R d i ∈
      (nestedPointIdeal (-((firstMark 3 i : ℕ) : K)) 0) ^ m)
    (htail : ∀ i < 3, ∀ s < 2, lineNormalPolynomial R d i ∈
      (nestedPointIdeal (-((s + 2 : ℕ) : K)) 0) ^ m)
    (hnonzero : ∃ i < 3, lineNormalPolynomial R d i ≠ 0) (hc : c ≠ 0)
    (htenth : lineNormalPolynomial R d 0 ∈ (nestedPointIdeal U c) ^ m) : 3 * m < d := by
  have hfactors := marked_factors_of_zero_surface_orders R d m hfirst htail
  apply degree_gt_three_mul_of_ambient_normal_polynomial R d m hm U c hdegree
    (fun j hj _ => hfactors.1 j hj) (fun j hj _ => hfactors.2 j hj) hnonzero hc
  exact fiber_power_divides_of_surface_order (lineNormalPolynomial R d 0) U c m htenth

end Nagata.W03.LowDegree

end
end

section

noncomputable section
namespace Nagata.W03.LowDegree
open Polynomial
open Nagata.W04.ReducibleSquare

/-- Homogeneous noncancellation turns the genuine quotient normal polynomial
into a nonzero polynomial on at least one actual affine line component. -/
theorem exists_nonzero_lineNormal_of_homogeneous_quotient
    (R : ℕ → MvPolynomial (Fin 3) ℂ) (d : ℕ)
    (hhom : ∀ j ≤ d / 3, (R j).IsHomogeneous (d - 3 * j))
    (hN : quotientNormalPolynomial R d (Nagata.Workers.W24.homogeneousLineUnion ℂ 3) ≠ 0) :
    ∃ i < 3, lineNormalPolynomial R d i ≠ 0 := by
  apply exists_nonzero_lineNormal_of_quotientNormal_ne_zero R d
    (Nagata.Workers.W24.homogeneousLineUnion ℂ 3) hN
  intro j hj hdiv
  obtain ⟨i, hi⟩ := Nagata.Workers.W24.exists_nonzero_affine_lineRestriction
    3 (d - 3 * j) (R j) (hhom j hj) hdiv
  exact ⟨i.val, i.isLt, hi⟩

/-- Final reduced-triangle algebraic low-degree statement: actual homogeneous
coefficient lifts, actual quotient nonzero polynomial, and ordinary point-ideal
powers at the nine zero and one nonzero normal displacements imply d>3m. -/
theorem degree_gt_three_mul_of_homogeneous_surface_orders
    (R : ℕ → MvPolynomial (Fin 3) ℂ) (d m : ℕ) (hm : 0 < m) (U c : ℂ)
    (hhom : ∀ j ≤ d / 3, (R j).IsHomogeneous (d - 3 * j))
    (hfirst : ∀ i < 3, lineNormalPolynomial R d i ∈
      (Nagata.W18.nestedPointIdeal (-((firstMark 3 i : ℕ) : ℂ)) 0) ^ m)
    (htail : ∀ i < 3, ∀ s < 2, lineNormalPolynomial R d i ∈
      (Nagata.W18.nestedPointIdeal (-((s + 2 : ℕ) : ℂ)) 0) ^ m)
    (hN : quotientNormalPolynomial R d (Nagata.Workers.W24.homogeneousLineUnion ℂ 3) ≠ 0)
    (hc : c ≠ 0)
    (htenth : lineNormalPolynomial R d 0 ∈ (Nagata.W18.nestedPointIdeal U c) ^ m) :
    3 * m < d :=
  degree_gt_three_mul_of_surface_orders R d m hm U c
    (fun j hj => (hhom j hj).totalDegree_le) hfirst htail
    (exists_nonzero_lineNormal_of_homogeneous_quotient R d hhom hN) hc htenth

end Nagata.W03.LowDegree

end
end

section

/-!
# Low-degree contradiction on the actual every-r triangle configuration
-/
noncomputable section
namespace Nagata.W03.LowDegree
open Polynomial
open Nagata.W04.ReducibleSquare Nagata.W06.LineArrangement Nagata.Workers.W17

/-- On the actual r-point configuration, surface orders of the normal
polynomial force d>3m; the case r=10 and all larger r are treated uniformly. -/
theorem degree_gt_three_mul_on_triangle_configuration
    (r d m : ℕ) (hr : 10 ≤ r) (hm : 0 < m)
    (R : ℕ → MvPolynomial (Fin 3) ℂ)
    (hhom : ∀ j ≤ d / 3, (R j).IsHomogeneous (d - 3 * j))
    (hN : quotientNormalPolynomial R d (Nagata.Workers.W24.homogeneousLineUnion ℂ 3) ≠ 0)
    (horder : ∀ p : TriangleIndex r,
      lineNormalPolynomial R d (triangleComponent p) ∈
        (Nagata.W18.nestedPointIdeal (triangleBasePoint r p).1 (triangleDisplacement p)) ^ m) :
    3 * m < d := by
  refine degree_gt_three_mul_of_homogeneous_surface_orders R d m hm (-5) 1 hhom ?_ ?_ hN
    (by norm_num) ?_
  · intro i hi
    have h := horder (Sum.inl ((⟨i, hi⟩ : Fin 3), (⟨0, by decide⟩ : Fin 3)))
    simpa [triangleComponent, triangleBasePoint, triangleDisplacement, mixedPoint,
      markedPoint, markedCoordinate] using h
  · intro i hi s hs
    have h := horder (Sum.inl ((⟨i, hi⟩ : Fin 3), (⟨s + 1, by omega⟩ : Fin 3)))
    have hneg : (-1 : ℂ) + -1 = -2 := by norm_num
    simpa [triangleComponent, triangleBasePoint, triangleDisplacement, mixedPoint,
      markedPoint, markedCoordinate, Nat.add_assoc, ← add_assoc, hneg] using h
  · have h := horder (Sum.inr (⟨0, by omega⟩ : Fin (r - 9)))
    simpa [triangleComponent, triangleBasePoint, triangleDisplacement, mixedPoint,
      extraPoint] using h

end Nagata.W03.LowDegree

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_CubicEquations
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Degree, prime divisors, and universality of cubic equations; Regularity of the image of the cubic embedding
-/

section

/-!
# Unconditional universal-system exclusion in degree at most 3m
-/
noncomputable section
namespace Nagata.W03.LowDegree
open Polynomial
open Nagata.W04.ReducibleSquare Nagata.W06.LineArrangement

/-- Coefficientwise component restriction agrees with the finite normal sum
when the actual polynomial has no terms above floor(d/3). -/
theorem lineNormalPolynomial_coeff_eq_map
    (F : Polynomial (MvPolynomial (Fin 3) ℂ)) (d i : ℕ)
    (hbound : ∀ j, d / 3 < j → F.coeff j = 0) :
    lineNormalPolynomial F.coeff d i = F.map (lineRestriction (i : ℂ)) := by
  classical
  ext j
  by_cases hj : j ≤ d / 3
  · rw [coeff_lineNormalPolynomial F.coeff d i j hj, Polynomial.coeff_map]
  · have hjgt : d / 3 < j := by omega
    simp [lineNormalPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      (show ¬ j < d / 3 + 1 by omega), hbound j hjgt]

/-- For every r≥10, genuine universal equal-multiplicity plane systems have
degree strictly greater than 3m. Both d<3m and d=3m are excluded. No positivity
assumption on d is needed for this stronger statement. -/
theorem cubic_universalSupport_degree_gt (r d m : ℕ) (hr : 10 ≤ r) (hm : 0 < m)
    (hU : Nagata.W13.UniversalSupport r d (fun _ => m)) : 3 * m < d := by
  have hcount : 3 * 3 + (r - 9) = r := by omega
  have hU' : Nagata.W13.UniversalSupport (3 * 3 + (r - 9)) d (fun _ => m) := by
    exact Eq.mpr (congrArg (fun n => Nagata.W13.UniversalSupport n d (fun _ => m)) hcount) hU
  let displacement : Fin (3 * 3 + (r - 9)) → ℂ := fun b =>
    triangleDisplacement ((configurationIndexEquiv 3 (r - 9)).symm b)
  obtain ⟨F, hhom, hweight, hnonzero, horder⟩ :=
    Nagata.Workers.W17.universalSupport_line_normal_polynomial hU'
      (Nagata.Workers.W24.homogeneousLineUnion ℂ 3) 3
      (Nagata.Workers.W24.homogeneousLineUnion_homogeneous 3) (by decide)
      (Nagata.Workers.W14.orderedLineScalar 3 (r - 9) (by decide))
      (fun b => (orderedAffinePoint 3 (r - 9) b).1) displacement
      (Nagata.Workers.W14.orderedLine_graph_injective 3 (r - 9) (by decide))
      (Nagata.Workers.W14.orderedLine_restriction_zero 3 (r - 9) (by decide))
      (Nagata.Workers.W14.orderedLine_partial_ne_zero 3 (r - 9) (by decide))
  have hbound : ∀ j, d / 3 < j → F.coeff j = 0 := by
    intro j hj
    by_contra hne
    have hw := hweight j hne
    omega
  apply degree_gt_three_mul_on_triangle_configuration r d m hr hm F.coeff
    (fun j _ => hhom j)
    (quotientNormalPolynomial_ne_zero_of_map_ne_zero F d
      (Nagata.Workers.W24.homogeneousLineUnion ℂ 3) hbound hnonzero)
  intro p
  rw [lineNormalPolynomial_coeff_eq_map F d (triangleComponent p) hbound]
  have h := horder ((configurationIndexEquiv 3 (r - 9)) p)
  cases p <;>
    simpa [displacement, triangleComponent, triangleBasePoint, triangleDisplacement,
      Nagata.Workers.W14.orderedLineScalar, Nagata.Workers.W14.orderedLineIndex,
      orderedAffinePoint, mixedPoint] using h

/-- The exact positive-degree manuscript formulation. -/
theorem cubic_low_degree (r d m : ℕ) (hr : 10 ≤ r) (_hd : 0 < d) (hm : 0 < m)
    (hU : Nagata.W13.UniversalSupport r d (fun _ => m)) : 3 * m < d :=
  cubic_universalSupport_degree_gt r d m hr hm hU

end Nagata.W03.LowDegree

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Homogenization
attribute [-instance] _root_.OAI.Nagata.W02.homogeneousFiniteDimensional _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Guarded homogenization of affine incidence equations
-/

section

noncomputable section

namespace Nagata.W27

open scoped BigOperators
open MvPolynomial

variable {r : ℕ} {R : Type*} [CommRing R]

/-- A zero distinguished coordinate kills every guarded term. -/
theorem eval_guardedHomogenize_zero (c : Fin r → Fin 3)
    (f : MvPolynomial (Fin r × Fin 2) R) (v : Fin r × Fin 3 → R)
    (i : Fin r) (hi : v (i, c i) = 0) :
    eval v (guardedHomogenize c f) = 0 := by
  classical
  simp only [guardedHomogenize, map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ (i, c i))
  rw [guardedExponent_same, hi]
  exact zero_pow (by omega)

/-- On normalized homogeneous representatives the homogenized polynomial
evaluates to the original affine polynomial. -/
theorem eval_guardedHomogenize_normalized (c : Fin r → Fin 3)
    (f : MvPolynomial (Fin r × Fin 2) R) (v : Fin r × Fin 3 → R)
    (hv : ∀ i, v (i, c i) = 1) :
    eval v (guardedHomogenize c f) =
      eval (fun ij => v (ij.1, (c ij.1).succAbove ij.2)) f := by
  classical
  rw [eval_eq' _ f]
  simp only [guardedHomogenize, map_sum, eval_monomial]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Fin.prod_univ_succAbove _ (c i)]
  simp only [guardedExponent_same, guardedExponent_other, hv, one_pow, one_mul]

/-- Scaling each homogeneous coordinate block scales the polynomial by its
actual block degree. -/
theorem eval_guardedHomogenize_scale (c : Fin r → Fin 3)
    (f : MvPolynomial (Fin r × Fin 2) R)
    (a : Fin r → R) (v : Fin r × Fin 3 → R) :
    eval (fun ij => a ij.1 * v ij) (guardedHomogenize c f) =
      (∏ i, a i ^ (blockDegreeBound f i + 1)) * eval v (guardedHomogenize c f) := by
  classical
  simp only [eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [mul_pow, Finset.prod_mul_distrib]
  have hprod : (∏ ij : Fin r × Fin 3, a ij.1 ^ b ij) =
      ∏ i, a i ^ (blockDegreeBound f i + 1) := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i hi
    change (∏ j : Fin 3, a i ^ b (i, j)) = a i ^ (blockDegreeBound f i + 1)
    rw [Finset.prod_pow_eq_pow_sum, guardedHomogenize_homogeneous c f b hb i]
  rw [hprod]
  ac_rfl

/-- For arbitrary nonzero chart coordinates the denominator-clearing factor
is explicit and nonzero. -/
theorem eval_guardedHomogenize_chart {K : Type*} [Field K]
    (c : Fin r → Fin 3) (f : MvPolynomial (Fin r × Fin 2) K)
    (v : Fin r × Fin 3 → K) (hv : ∀ i, v (i, c i) ≠ 0) :
    eval v (guardedHomogenize c f) =
      (∏ i, v (i, c i) ^ (blockDegreeBound f i + 1)) *
        eval (fun ij => v (ij.1, (c ij.1).succAbove ij.2) / v (ij.1, c ij.1)) f := by
  have h := eval_guardedHomogenize_scale c f
    (fun i => v (i, c i)) (fun ij => v ij / v (ij.1, c ij.1))
  have heq : (fun ij : Fin r × Fin 3 =>
      v (ij.1, c ij.1) * (v ij / v (ij.1, c ij.1))) = v := by
    funext ij
    exact mul_div_cancel₀ _ (hv ij.1)
  rw [heq] at h
  rw [eval_guardedHomogenize_normalized c f
    (fun ij => v ij / v (ij.1, c ij.1)) (fun i => div_self (hv i))] at h
  exact h

theorem eval_guardedHomogenize_eq_zero_iff {K : Type*} [Field K]
    (c : Fin r → Fin 3) (f : MvPolynomial (Fin r × Fin 2) K)
    (v : Fin r × Fin 3 → K) (hv : ∀ i, v (i, c i) ≠ 0) :
    eval v (guardedHomogenize c f) = 0 ↔
      eval (fun ij => v (ij.1, (c ij.1).succAbove ij.2) / v (ij.1, c ij.1)) f = 0 := by
  rw [eval_guardedHomogenize_chart c f v hv]
  have hfactor : (∏ i, v (i, c i) ^ (blockDegreeBound f i + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hv i)
  exact mul_eq_zero.trans (or_iff_right hfactor)

end Nagata.W27

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_Incidence
attribute [-instance] _root_.OAI.Nagata.W21.projectivizationTopologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Projective incidence and closed multiplicity support loci; Geometric realization of universal multiplicity reduction
-/

section

/-! Logical gluing for guarded chart equations. The geometric construction of
the equations and verification of these explicit hypotheses are separate. -/
namespace Nagata.Workers.W25

/-- Equations attached to an open-chart cover glue when each equation vanishes
outside its own chart. No finiteness is needed for this logical step. -/
theorem guarded_chart_gluing {C X : Type*} {I : C → Type*}
    (U : C → X → Prop) (Z : (c : C) → I c → X → Prop) (S : X → Prop)
    (hcover : ∀ x, ∃ c, U c x)
    (houtside : ∀ c e x, ¬ U c x → Z c e x)
    (hlocal : ∀ c x, U c x → (S x ↔ ∀ e, Z c e x)) :
    ∀ x, S x ↔ ∀ c e, Z c e x := by
  intro x
  constructor
  · intro hS c e
    by_cases hU : U c x
    · exact (hlocal c x hU).mp hS e
    · exact houtside c e x hU
  · intro hZ
    obtain ⟨c, hc⟩ := hcover x
    exact (hlocal c x hc).mpr (hZ c)

end Nagata.Workers.W25

end

section

/-!
# Gluing polynomial equations on genuine configuration charts
-/

noncomputable section

namespace Nagata.ProjectiveGeometry

open scoped BigOperators

theorem guardedEquation_vanishes_outside {r : ℕ} (c : ConfigurationChart r)
    (f : MvPolynomial (Fin r × Fin 2) ℂ) (p : Fin r → PlanePoint)
    (hp : ¬ InConfigurationChart c p) : equationVanishes (guardedEquation c f) p := by
  rw [equationVanishes_iff_eval_rep]
  obtain ⟨i, hi⟩ := Classical.not_forall.mp hp
  exact W27.eval_guardedHomogenize_zero c f (fun ij => (p ij.1).rep ij.2) i
    (Classical.not_not.mp hi)

/-- Inside its own chart, the guarded homogeneous equation has exactly the
same zeros as the original affine polynomial. -/
theorem guardedEquation_vanishes_iff {r : ℕ} (c : ConfigurationChart r)
    (f : MvPolynomial (Fin r × Fin 2) ℂ) (p : Fin r → PlanePoint)
    (hp : InConfigurationChart c p) :
    equationVanishes (guardedEquation c f) p ↔
      MvPolynomial.eval (configurationChartCoordinates₂ c p) f = 0 := by
  rw [equationVanishes_iff_eval_rep]
  exact W27.eval_guardedHomogenize_eq_zero_iff c f
    (fun ij => (p ij.1).rep ij.2) hp

theorem isProductZariskiClosed_commonZeroLocus {r : ℕ} {ι : Type*}
    (F : ι → MultihomogeneousEquation r) :
    IsProductZariskiClosed (productCommonZeroLocus F) := by
  refine ⟨Set.range F, ?_⟩
  intro p
  constructor
  · intro hp G hG
    obtain ⟨i, rfl⟩ := hG
    exact hp i
  · intro hp i
    exact hp (F i) ⟨i, rfl⟩

/-- Guarded polynomial equations on all charts produce a relatively closed
subset of the actual ordered configuration space. Each hypothesis is a
concrete vanishing identity or chart membership statement. -/
theorem configurationClosed_of_guarded_equations {r : ℕ}
    {I : ConfigurationChart r → Type*}
    (G : (c : ConfigurationChart r) → I c → MultihomogeneousEquation r)
    (S : Set (OrderedDistinctPoints r))
    (houtside : ∀ c e (p : OrderedDistinctPoints r),
      ¬ InConfigurationChart c p.val → equationVanishes (G c e) p.val)
    (hlocal : ∀ c p, InConfigurationChart c p.val →
      (p ∈ S ↔ ∀ e, equationVanishes (G c e) p.val)) :
    IsConfigurationZariskiClosed S := by
  let F : (Σ c, I c) → MultihomogeneousEquation r := fun ce => G ce.1 ce.2
  refine ⟨productCommonZeroLocus F, isProductZariskiClosed_commonZeroLocus F, ?_⟩
  intro p
  have hglue := Workers.W25.guarded_chart_gluing
    (fun c (q : OrderedDistinctPoints r) => InConfigurationChart c q.val)
    (fun c e (q : OrderedDistinctPoints r) => equationVanishes (G c e) q.val)
    (fun q => q ∈ S)
    (fun q => configurationChart_cover q.val) houtside hlocal p
  constructor
  · intro hp ce
    exact hglue.mp hp ce.1 ce.2
  · intro hp
    exact hglue.mpr (fun c e => hp ⟨c, e⟩)

/-- Polynomial equations in every simultaneous affine chart glue to the
genuine multihomogeneous Zariski closedness definition. The guarding polynomials,
boundary vanishing, and normalization factors are all constructed above. -/
theorem configurationClosed_of_chart_polynomial_equations {r : ℕ}
    {I : ConfigurationChart r → Type*}
    (f : (c : ConfigurationChart r) → I c → MvPolynomial (Fin r × Fin 2) ℂ)
    (S : Set (OrderedDistinctPoints r))
    (hlocal : ∀ c p, InConfigurationChart c p.val →
      (p ∈ S ↔ ∀ e, MvPolynomial.eval (configurationChartCoordinates₂ c p.val) (f c e) = 0)) :
    IsConfigurationZariskiClosed S := by
  apply configurationClosed_of_guarded_equations (fun c e => guardedEquation c (f c e)) S
  · intro c e p hp
    exact guardedEquation_vanishes_outside c (f c e) p.val hp
  · intro c p hp
    exact (hlocal c p hp).trans
      (forall_congr' fun e => (guardedEquation_vanishes_iff c (f c e) p.val hp).symm)

end Nagata.ProjectiveGeometry

end
end

section

/-!
# Closedness of the actual projective support locus

The coefficient columns are a basis of the same global homogeneous form space
in every point chart. Ordinary ideal-power multiplicity is identified with the
actual Taylor jets, maximal minors detect a nonzero coefficient kernel, and the
resulting chart equations are guarded and homogenized before gluing.
-/

noncomputable section

open Classical

namespace Nagata.ProjectiveGeometry

theorem multiplicityAtLeast_iff_directChart {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (p : PlanePoint) (c : Fin 3) (hc : p.rep c ≠ 0) (m : ℕ) :
    multiplicityAtLeast F p m ↔
      AffineMultiplicity.orderAtLeast (chartCoordinates₂ c p) m (W27.directChartHom c F) := by
  apply (multiplicityAtLeast_iff_chart hF p c hc m).trans
  simpa only [chartDehomogenize₂_eq_eval₂_insertNth, W27.directChartHom,
    MvPolynomial.coe_eval₂Hom] using
    (orderAtLeast_chartDehomogenize₂_iff c p F m).symm

/-- On any containing simultaneous chart the genuine projective support locus
is exactly the zero set of the actual global-form matrix minors. -/
theorem supportLocus_iff_chart_minors (r : ℕ) (index : Workers.W25.IncidenceIndex r)
    (c : ConfigurationChart r) (p : OrderedDistinctPoints r)
    (hp : InConfigurationChart c p.val) :
    p ∈ W13.supportLocus r index ↔
      ∀ s : W27.HomogeneousMonomial index.1.val → W27.PlaneJet r index.2,
        MvPolynomial.eval (configurationChartCoordinates₂ c p.val)
          (W27.minorPolynomial (W27.chartPlaneJetMatrix (R := ℂ) c index.1.val index.2) s) = 0 := by
  classical
  have hforms : p ∈ W13.supportLocus r index ↔
      ∃ F : MvPolynomial.homogeneousSubmodule (Fin 3) ℂ index.1.val,
        F.val ≠ 0 ∧ ∀ i,
          AffineMultiplicity.orderAtLeast
            (fun j => configurationChartCoordinates₂ c p.val (i, j)) (index.2 i)
            (W27.directChartHom (c i) F.val) := by
    constructor
    · rintro ⟨F, hFne, hFhom, hForder⟩
      refine ⟨⟨F, hFhom⟩, hFne, ?_⟩
      intro i
      exact (multiplicityAtLeast_iff_directChart hFhom (p.val i) (c i) (hp i)
        (index.2 i)).mp (hForder i)
    · rintro ⟨F, hFne, hForder⟩
      refine ⟨F.val, hFne, F.property, ?_⟩
      intro i
      exact (multiplicityAtLeast_iff_directChart F.property (p.val i) (c i) (hp i)
        (index.2 i)).mpr (hForder i)
  exact hforms.trans (W27.exists_nonzero_form_iff_chart_minors c index.1.val index.2
    (configurationChartCoordinates₂ c p.val))

/-- Closedness required by manuscript §1, Lemma `lem:universal`, for every
positive degree and every unequal nonnegative multiplicity vector. -/
theorem supportLocus_isConfigurationZariskiClosed (r : ℕ)
    (index : Workers.W25.IncidenceIndex r) :
    IsConfigurationZariskiClosed (W13.supportLocus r index) := by
  classical
  apply configurationClosed_of_chart_polynomial_equations
    (fun c s => W27.minorPolynomial
      (W27.chartPlaneJetMatrix (R := ℂ) c index.1.val index.2) s)
    (W13.supportLocus r index)
  intro c p hp
  exact supportLocus_iff_chart_minors r index c p hp

end Nagata.ProjectiveGeometry

end
end

section

/-!
# Actual projective universal reduction

This composes the projective support-locus closedness theorem with the complete
countable-avoidance and permutation-product construction. There is no incidence
closedness hypothesis in `universal_reduction`. All imported proofs must still
pass kernel validation before this draft can be advertised as proved.

The subsequent `strict_bound_of_no_universal` explicitly retains the main
mathematical exclusion of universal systems. It is not a Nagata proof.
-/
noncomputable section
namespace Nagata.W13
open ProjectiveGeometry
open scoped BigOperators

/-- Conditional consequence: actual projective closedness is supplied, but
excluding all positive equal-multiplicity universal systems remains an explicit
input, including the square-case equality boundary. -/
theorem strict_bound_of_no_universal (r : ℕ) (hr : 10 ≤ r)
    (hno : ∀ D M : ℕ, 0 < D → 0 < M →
      (D : ℝ) / M ≤ Real.sqrt r → ¬ UniversalSupport r D (fun _ => M)) :
    ∃ E : ℕ → Set (OrderedDistinctPoints r),
      (∀ n, IsConfigurationZariskiClosed (E n) ∧ E n ≠ Set.univ) ∧
      (∃ p : OrderedDistinctPoints r, ∀ n, p ∉ E n) ∧
      ∀ p : OrderedDistinctPoints r, (∀ n, p ∉ E n) →
        ∀ (d : ℕ), 1 ≤ d →
        ∀ F : MvPolynomial (Fin 3) ℂ, F ≠ 0 → F.IsHomogeneous d →
        ∀ m : Fin r → ℕ,
          (∀ i, multiplicityAtLeast F (p.val i) (m i)) →
          (∑ i, (m i : ℝ)) < (d : ℝ) * Real.sqrt r :=
  strict_bound_of_incidence_closed_and_no_universal r hr
    (supportLocus_isConfigurationZariskiClosed r) hno

end Nagata.W13

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_SquareReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Universal and very general square-configuration reduction
-/

section

/-! The strict square-case universal-system theorem for genuine plane forms
and ordinary projective chart multiplicities. -/
noncomputable section
namespace Nagata.Workers.W24
open Nagata.W06.LineArrangement

theorem marked_directChart_partial_ne_zero (k : ℕ) (i s : Fin k) :
    Nagata.Workers.W28.planePolynomialEval
      (MvPolynomial.pderiv 1 (Nagata.W27.directChartHom 2 (homogeneousLineUnion ℂ k)))
      (markedPoint ℂ k i s) ≠ 0 := by
  rw [directChart_union_eq_nestedToBivariate,
    Nagata.Workers.W14.planePolynomialEval_pderiv_one_nestedToBivariate]
  exact partialY_lineUnion_at_mark k i s

/-- Strict square-case degree bound, including all nonzero reducible and
nonreduced homogeneous equations in the genuine universal-system definition. -/
theorem square_universalSupport_degree_gt (k d m : ℕ) (hk : 4 ≤ k) (hm : 0 < m)
    (hU : Nagata.W13.UniversalSupport (k * k) d (fun _ => m)) : k * m < d := by
  by_contra hgt
  have hd : d ≤ k * m := by omega
  obtain ⟨c, hc⟩ := exists_square_normal_obstruction k hk
  let e : Fin (k * k) ≃ Fin k × Fin k := finProdFinEquiv.symm
  let line : Fin (k * k) → ℂ := fun b => ((e b).1.val : ℂ)
  let ξ : Fin (k * k) → ℂ := fun b => squareMarkedBase k (e b)
  let displacement : Fin (k * k) → ℂ := fun b => c (e b)
  have hbase : Function.Injective (fun b : Fin (k * k) =>
      (ξ b, (line b)^2 - line b * ξ b)) := by
    change Function.Injective (fun b => markedPoint ℂ k (e b).1 (e b).2)
    exact (markedPoint_injective k).comp e.injective
  have hline : ∀ b, Nagata.W04.ReducibleSquare.lineRestriction (line b)
      (homogeneousLineUnion ℂ k) = 0 := by
    intro b
    exact lineRestriction_union_zero k (e b).1
  have hpartial : ∀ b, Nagata.Workers.W28.planePolynomialEval
      (MvPolynomial.pderiv 1 (Nagata.W27.directChartHom 2 (homogeneousLineUnion ℂ k)))
      (ξ b, (line b)^2 - line b * ξ b) ≠ 0 := by
    intro b
    exact marked_directChart_partial_ne_zero k (e b).1 (e b).2
  obtain ⟨F, hhom, hweight, hne, horder⟩ :=
    Nagata.Workers.W17.universalSupport_line_normal_polynomial hU
      (homogeneousLineUnion ℂ k) k (homogeneousLineUnion_homogeneous k) (by omega)
      line ξ displacement hbase hline hpartial
  apply hc d m hm hd F hhom hweight hne
  intro p
  simpa only [line, ξ, displacement, Equiv.apply_symm_apply, planeNormalOnLine] using
    horder (e.symm p)

end Nagata.Workers.W24

end
end

section

noncomputable section
namespace Nagata.Workers.W24
open ProjectiveGeometry
open scoped BigOperators

/-- All unequal multiplicity vectors simultaneously satisfy the strict square
bound outside the one actual support exceptional union. -/
theorem square_strict_inequality_outside_supportExceptionalUnion
    (k : ℕ) (hk : 4 ≤ k) (p : OrderedDistinctPoints (k * k))
    (hp : p ∉ Nagata.W13.supportExceptionalUnion (k * k))
    (d : ℕ) (hd : 0 < d) (m : Fin (k * k) → ℕ)
    (F : MvPolynomial (Fin 3) ℂ) (hne : F ≠ 0) (hhom : F.IsHomogeneous d)
    (hmult : ∀ i, multiplicityAtLeast F (p.val i) (m i)) :
    (d : ℝ) * Real.sqrt ((k * k : ℕ) : ℝ) > ∑ i, (m i : ℝ) := by
  by_contra hbad
  have hle : (d : ℝ) * Real.sqrt ((k * k : ℕ) : ℝ) ≤ ∑ i, (m i : ℝ) := by
    exact le_of_not_gt hbad
  have hr : 0 < k * k := Nat.mul_pos (by omega) (by omega)
  obtain ⟨D, M, hD, hM, hslope, hU⟩ :=
    Nagata.W13.universalEqualSupport_of_violation hr hd hp ⟨F, hne, hhom, hmult⟩ hle
  have hDM : D ≤ k * M :=
    (Nagata.Workers.W14.square_ratio_le_iff (r := k * k) rfl hM).mp hslope
  exact (Nat.not_lt_of_ge hDM) (square_universalSupport_degree_gt k D M hk hM hU)

end Nagata.Workers.W24

end
end

end OAI
end

section
-- module Solutions.OAIQ540NAG.PlaneCurves_FullTarget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Coordinate and ordinary-multiplicity assemblies of the full target
-/

section

/-!
# Strict very-general square case

This is the square-point-count restriction of the original full target. The
single exceptional sequence handles every positive degree and every nonnegative
unequal multiplicity vector. The actual projective closedness, countable
avoidance, and strict universal-system exclusion are all supplied by checked
proofs; no `hno` or other geometric assumption remains in these statements.
-/
noncomputable section
namespace Nagata.W13
open ProjectiveGeometry
open scoped BigOperators

/-- For `k≥4`, one proper closed exceptional sequence with nonempty complement
handles all curves and unequal multiplicity vectors at `k²` projective points.
This assembles the already-proved outside-union inequality without reproving it. -/
theorem square_veryGeneral (k : ℕ) (hk : 4 ≤ k) :
    ∃ E : ℕ → Set (OrderedDistinctPoints (k * k)),
      (∀ n, IsConfigurationZariskiClosed (E n) ∧ E n ≠ Set.univ) ∧
      (∃ p : OrderedDistinctPoints (k * k), ∀ n, p ∉ E n) ∧
      ∀ p : OrderedDistinctPoints (k * k), (∀ n, p ∉ E n) →
        ∀ (d : ℕ), 1 ≤ d →
        ∀ F : MvPolynomial (Fin 3) ℂ, F ≠ 0 → F.IsHomogeneous d →
        ∀ m : Fin (k * k) → ℕ,
          (∀ i, multiplicityAtLeast F (p.val i) (m i)) →
          (∑ i, (m i : ℝ)) < (d : ℝ) * Real.sqrt ((k * k : ℕ) : ℝ) := by
  obtain ⟨E, hEclosed, hEnonempty, hEavoid⟩ :=
    Workers.W25.exists_closed_exceptional_sequence (supportLocus (k * k))
      (supportLocus_isConfigurationZariskiClosed (k * k))
  refine ⟨E, hEclosed, hEnonempty, ?_⟩
  intro p hp d hd F hFne hFhom m hm
  exact Workers.W24.square_strict_inequality_outside_supportExceptionalUnion
    k hk p ((hEavoid p).mp hp) d hd m F hFne hFhom hm

/-- Exactly the original target's quantifiers, restricted explicitly to square
`r≥10`; no restriction to uniform multiplicities or reduced equations appears. -/
theorem square_veryGeneral_of_isSquare (r : ℕ) (hr : 10 ≤ r) (hsquare : IsSquare r) :
    ∃ E : ℕ → Set (OrderedDistinctPoints r),
      (∀ n, IsConfigurationZariskiClosed (E n) ∧ E n ≠ Set.univ) ∧
      (∃ p : OrderedDistinctPoints r, ∀ n, p ∉ E n) ∧
      ∀ p : OrderedDistinctPoints r, (∀ n, p ∉ E n) →
        ∀ (d : ℕ), 1 ≤ d →
        ∀ F : MvPolynomial (Fin 3) ℂ, F ≠ 0 → F.IsHomogeneous d →
        ∀ m : Fin r → ℕ,
          (∀ i, multiplicityAtLeast F (p.val i) (m i)) →
          (∑ i, (m i : ℝ)) < (d : ℝ) * Real.sqrt (r : ℝ) := by
  obtain ⟨k, hk⟩ := hsquare
  have hk4 := Workers.W14.square_root_ge_four hr hk
  subst r
  exact square_veryGeneral k hk4

end Nagata.W13

end
end

section

/-!
Projective closedness, countable avoidance, the strict square case and the cubic
lower endpoint reduce the full inequality to exclusion of positive universal
systems in the nonsquare open interval.
-/
noncomputable section
namespace Nagata.W13

/-- Once genuine universal systems in the nonsquare interior are excluded,
the unchanged original full coordinate target follows. Every other branch and
the single simultaneous exceptional sequence are supplied by checked proofs. -/
theorem fullNagata_of_nonsquare_interior_exclusion
    (hinterior : ∀ r : ℕ, 10 ≤ r → ¬ IsSquare r → ∀ d m : ℕ,
      0 < d → 0 < m → 3 < (d : ℝ) / m → (d : ℝ) / m < Real.sqrt r →
      ¬ UniversalSupport r d (fun _ => m)) : Nagata.FullNagata := by
  intro r hr
  by_cases hsquare : IsSquare r
  · exact square_veryGeneral_of_isSquare r hr hsquare
  · apply strict_bound_of_no_universal r hr
    intro d m hd hm hbound hU
    have hlow := Nagata.W03.LowDegree.cubic_low_degree r d m hr hd hm hU
    have hrange := Workers.W14.elliptic_ratio_range hsquare hm hlow hbound
    exact hinterior r hr hsquare d m hd hm hrange.1 hrange.2 hU

end Nagata.W13

end
end

section

noncomputable section
open Filter Topology
open scoped BigOperators
namespace Nagata.W13
open Nagata.Workers.W10 Nagata.Workers.W12 Nagata.W20 Nagata.FiniteExponents Nagata.W22 Nagata.CoefficientSpaces Nagata.W29

theorem fullNagata_of_genuine_source_construction_oai
    (hconstruction : ∀ r : ℕ, 10 ≤ r → ¬ IsSquare r → ∀ d m : ℕ,
      0 < d → 0 < m → 3 < (d : ℝ) / m → (d : ℝ) / m < Real.sqrt r →
      UniversalSupport r d (fun _ => m) →
      ∀ (n : ℕ) (delta : ℝ) (x : Fin 9 → ℝ),
      0 < n → 0 < delta → delta < 1 / 2 → Function.Injective x →
      (∀ i, 0 < x i ∧ x i < 1 / 2) →
      (∑ i : Fin 9, sourceOffsets x i) = delta →
      (∀ j : ℤ, 0 ≤ j → j ≤ ((n * m : ℕ) : ℤ) →
        firstLower ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ) j
          (3 * (Real.sqrt r - 3)) delta ∉ Set.range (Int.cast : ℤ → ℝ)) →
      (∀ j : ℤ, ((n * m : ℕ) : ℤ) < j → j ≤ ((n * d : ℕ) : ℤ) / 3 →
        0 < ((n * d : ℕ) : ℤ) - 3 * j →
        secondLower ((n * d : ℕ) : ℤ) j
          (3 * (Real.sqrt r - 3)) delta ∉ Set.range (Int.cast : ℤ → ℝ)) →
      (exponentSet ((n * d : ℕ) : ℤ) ((n * m : ℕ) : ℤ)
        (3 * (Real.sqrt r - 3)) delta).Nonempty →
      ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
        ∃ (hτ : 0 < τ) (hτone : τ < 1) (U : Set ℂ),
          IsOpen U ∧ (0 : ℂ) ∈ U ∧
          (∀ p : Fin (r - 9) → ℂ, Function.Injective p → (∀ i, p i ∈ U) →
            ∃ F : genuineSourceSections hτ hτone x (3 * (Real.sqrt r - 3))
                ((n * d : ℕ) : ℤ) (n * m),
              F ≠ 0 ∧ ∀ i, Nagata.Workers.W28.HasAnalyticOrderAtLeast (𝕜 := ℂ)
                (fun z : ℂ × ℂ => localScalar F (tauPower τ (1 / 2)) z.1 z.2)
                (p i, 0) (n * m))) : Nagata.FullNagata := by
  apply fullNagata_of_nonsquare_interior_exclusion
  intro r hr hns d m hd hm hlow hupp hU
  exact Workers.W12.genuine_source_geometric_contradiction r d m hr hm hlow hupp
    (hconstruction r hr hns d m hd hm hlow hupp hU)

end Nagata.W13

end
end

end OAI
end

theorem solution : type_of% @OAI.Nagata.W13.fullNagata_of_genuine_source_construction_oai := @OAI.Nagata.W13.fullNagata_of_genuine_source_construction_oai
