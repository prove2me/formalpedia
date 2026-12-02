-- Prove2me | solution 1 for OAI.LinearAlgebra.FiniteFourier.integralCircuitInputs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:30:45.290078+00:00
-- url     : https://prove2.me/submissions/74ffd940-6b66-4bd5-9abb-4cd771e99738

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Dynamics.Newton
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Lattice.Nat
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Basic
import Definitions.hex_5e.hex_70.Def_FiniteFourierExponent
import Definitions.hex_71.hex_53.Def_OAIQ556U000
import Theorems.hex_e2.hex_07.Thm_OAI_Erdos970_Erdos970Dependency_SiegelWalfisz_siegel_walfisz
import Theorems.hex_26.hex_aa.Thm_OAI_LinearAlgebra_FiniteFourier_integralShearBound
import Theorems.hex_a8.hex_66.Thm_OAI_TotientAsymptotic_uniform_prime_pair_bound

section
-- module Solutions.OAIQ556U.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : ¬c) :
    dite c a b = b h := dif_neg h
/-- Mathlib d13f23b's `Finset.sum_le_sum_of_injOn`; ours has no such lemma (LipschitzHilbert, oaiq-090). -/
theorem sum_le_sum_of_injOn {ι κ M : Type*} [DecidableEq κ] [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {s : Finset ι} {t : Finset κ} {f : ι → M} {g : κ → M} (e : ι → κ)
    (he : Set.InjOn e s) (hest : s.image e ⊆ t) (hf : ∀ i ∈ s, f i ≤ g (e i))
    (hg : ∀ j ∈ t, j ∉ s.image e → 0 ≤ g j) : ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  calc ∑ i ∈ s, f i ≤ ∑ i ∈ s, g (e i) := Finset.sum_le_sum hf
    _ = ∑ j ∈ s.image e, g j := (Finset.sum_image he).symm
    _ ≤ ∑ j ∈ t, g j := Finset.sum_le_sum_of_subset_of_nonneg hest hg
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Circuit
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unrestricted binary linear circuits

Inputs and earlier registers may be reused. Each gate computes one linear combination
of two available scalars. Output wires have free scaling, and zero outputs are free.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Circuit

variable {K I O : Type*} [Semiring K] {s : ℕ}

theorem matrix_apply [DecidableEq I] (p : Circuit K I O s) (o : O) (i : I) :
    p.matrix o i = p.eval (Pi.single i 1) o := by
  simp only [matrix]
  exact congrArg (fun x => p.eval x o) (by ext j; by_cases h : j = i <;> simp [h])

end Circuit

section Existence

variable {K I O : Type*} [Semiring K]

private theorem hasRow_step {r : ℕ} {p : Program K I r} {f : (I → K) → K}
    (hf : HasRow p f) (g : BinaryGate K (I ⊕ Fin r)) : HasRow (p.step g) f := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero => exact ⟨.zero, hz⟩
  | scaled c w =>
    cases w with
    | inl i => exact ⟨.scaled c (.inl i), hz⟩
    | inr j => exact ⟨.scaled c (.inr j.succ), hz⟩

/-- Add one weighted input to an available output in a single gate. -/
private theorem addInput {r : ℕ} {p : Program K I r} {f : (I → K) → K}
    (hf : HasRow p f) (i : I) (a : K) :
    ∃ g : BinaryGate K (I ⊕ Fin r), HasRow (p.step g) (fun x => a * x i + f x) := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero =>
    refine ⟨⟨.inl i, .inl i, a, 0⟩, .scaled 1 (.inr 0), fun x => ?_⟩
    change _ = a * x i + f x
    rw [← hz x]
    simp [Readout.eval, Program.value, BinaryGate.eval]
  | scaled c w =>
    refine ⟨⟨.inl i, w, a, c⟩, .scaled 1 (.inr 0), fun x => ?_⟩
    change _ = a * x i + f x
    rw [← hz x]
    simp [Readout.eval, Program.value, BinaryGate.eval]

private theorem addRow [DecidableEq I] {r : ℕ} (p : Program K I r) (s : Finset I)
    (f : I → K) : ∃ n ≤ r + s.card, ∃ q : Program K I n,
      (∀ u, HasRow p u → HasRow q u) ∧ HasRow q (fun x => ∑ i ∈ s, f i * x i) := by
  induction s using Finset.induction with
  | empty => exact ⟨r, by simp, p, fun _ h => h, .zero, by simp [Readout.eval]⟩
  | @insert i s hi ih =>
    obtain ⟨n, hn, q, hpq, hrow⟩ := ih
    obtain ⟨g, hg⟩ := addInput hrow i (f i)
    refine ⟨n + 1, ?_, q.step g, fun u h => hasRow_step (hpq u h) _, ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      omega
    · simpa only [Finset.sum_insert hi] using hg

private theorem addRows [Fintype I] (t : Finset O) (M : Matrix O I K) :
    ∃ n ≤ t.card * Fintype.card I, ∃ q : Program K I n,
      ∀ o ∈ t, HasRow q (fun x => ∑ i, M o i * x i) := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨0, by simp, .nil, by simp⟩
  | @insert o t ho ih =>
    obtain ⟨r, hr, p, hrows⟩ := ih
    obtain ⟨n, hn, q, hpq, hrow⟩ := addRow p Finset.univ (M o)
    refine ⟨n, ?_, q, fun j hj => ?_⟩
    · rw [Finset.card_insert_of_notMem ho, Nat.succ_mul]
      exact hn.trans (Nat.add_le_add_right hr _)
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hrow
      · exact hpq _ (hrows j hj)

/-- The row-by-row construction realizes every finite matrix, including empty formats. -/
theorem realizableAtMost_card_mul_card [Fintype I] [Fintype O] (M : Matrix O I K) :
    RealizableAtMost M (Fintype.card O * Fintype.card I) := by
  classical
  obtain ⟨n, hn, q, hrows⟩ := addRows Finset.univ M
  choose z hz using fun o => hrows o (Finset.mem_univ o)
  refine ⟨n, hn, ⟨q, z⟩, ?_⟩
  ext o i
  change (z o).eval (Sum.elim _ _) = _
  rw [hz]
  simp [Pi.single_apply, mul_ite]

theorem realizableAtMost_complexity [Fintype I] [Fintype O] (M : Matrix O I K) :
    RealizableAtMost M (complexity M) := by
  classical
  exact Nat.sInf_mem (s := {n | RealizableAtMost M n}) ⟨_, realizableAtMost_card_mul_card M⟩

theorem complexity_le_iff [Fintype I] [Fintype O] (M : Matrix O I K) (s : ℕ) :
    complexity M ≤ s ↔ RealizableAtMost M s := by
  constructor
  · intro h
    obtain ⟨r, hr, p, hp⟩ := realizableAtMost_complexity M
    exact ⟨r, hr.trans h, p, hp⟩
  · intro h
    classical
    exact Nat.sInf_le h

end Existence

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitLinearity
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Matrix action of a binary linear circuit -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I O : Type*} [Semiring K] [Fintype I]

private theorem wire_eq_sum [DecidableEq I] {s : ℕ} (p : Program K I s) (x : I → K) (w : I ⊕ Fin s) :
    Sum.elim x (p.value x) w =
      ∑ i, Sum.elim (Pi.single i 1) (p.value (Pi.single i 1)) w * x i := by
  classical
  induction p with
  | nil =>
    cases w with
    | inl j => simp [Pi.single_apply, ite_mul]
    | inr j => exact j.elim0
  | step p g ih =>
    cases w with
    | inl j => simp [Pi.single_apply, ite_mul]
    | inr j =>
      refine Fin.cases ?_ (fun k => ih (.inr k)) j
      change g.eval _ = ∑ i, g.eval _ * x i
      simp only [BinaryGate.eval, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      rw [← ih g.left, ← ih g.right]

/-- Evaluating a circuit on any input gives the matrix-vector product of its basis
evaluations with that input. -/
theorem Circuit.eval_eq_mulVec {s : ℕ} (p : Circuit K I O s) (x : I → K) :
    p.eval x = p.matrix.mulVec x := by
  classical
  funext o
  change (p.output o).eval _ = ∑ i, (p.output o).eval _ * x i
  cases p.output o with
  | zero => simp [Readout.eval]
  | scaled a w =>
    simp only [Readout.eval, mul_assoc, ← Finset.mul_sum]
    rw [← wire_eq_sum p.program x w]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitComposition
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition and shared inputs for binary linear circuits

Readouts, including zero readouts, can be substituted into later gates.
The old registers remain available throughout the simulation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I J O P : Type*}

section Semiring

variable [Semiring K]

private theorem available_step {r : ℕ} {p : Program K I r} (g : BinaryGate K (I ⊕ Fin r))
    {f : (I → K) → K} (hf : Available p f) : Available (p.step g) f := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero => exact ⟨.zero, hz⟩
  | scaled c w =>
    cases w with
    | inl i => exact ⟨.scaled c (.inl i), hz⟩
    | inr j => exact ⟨.scaled c (.inr j.succ), hz⟩

private theorem available_scale {r : ℕ} {p : Program K I r} {f : (I → K) → K}
    (c : K) (hf : Available p f) : Available p (fun x => c * f x) := by
  obtain ⟨z, hz⟩ := hf
  cases z with
  | zero => exact ⟨.zero, fun x => by simp [← hz x, Readout.eval]⟩
  | scaled d w => exact ⟨.scaled (c * d) w, fun x => by simp [← hz x, Readout.eval, mul_assoc]⟩

theorem available_combine {r : ℕ} (p : Program K I r)
    {f g : (I → K) → K} (a b : K) (hf : Available p f) (hg : Available p g) :
    ∃ n ≤ r + 1, ∃ q : Program K I n, (∀ u, Available p u → Available q u) ∧
      Available q (fun x => a * f x + b * g x) := by
  obtain ⟨z, hz⟩ := hf
  obtain ⟨w, hw⟩ := hg
  cases z with
  | zero =>
    refine ⟨r, Nat.le_succ _, p, fun _ h => h, ?_⟩
    simpa only [← hz, Readout.eval, mul_zero, zero_add] using available_scale b ⟨w, hw⟩
  | scaled c i =>
    cases w with
    | zero =>
      refine ⟨r, Nat.le_succ _, p, fun _ h => h, ?_⟩
      simpa only [← hw, Readout.eval, mul_zero, add_zero] using available_scale a ⟨.scaled c i, hz⟩
    | scaled d j =>
      let gate : BinaryGate K (I ⊕ Fin r) := ⟨i, j, a * c, b * d⟩
      exact ⟨r + 1, le_rfl, p.step gate, fun _ h => available_step gate h,
        .scaled 1 (.inr 0), fun x => by simp [← hz x, ← hw x, Readout.eval,
          Program.value, BinaryGate.eval, gate, mul_assoc]⟩

/-- Append the second program, given a free readout for each of its input values. -/
private theorem simulate {s t : ℕ} (p : Program K I s) (q : Program K J t)
    (y : (I → K) → J → K) (hin : ∀ j, Available p (fun x => y x j)) :
    ∃ n ≤ s + t, ∃ r : Program K I n, (∀ u, Available p u → Available r u) ∧
      (∀ w : J ⊕ Fin t, Available r (fun x => Sum.elim (y x) (q.value (y x)) w)) := by
  induction q with
  | nil =>
    refine ⟨s, le_rfl, p, fun _ h => h, ?_⟩
    rintro (j | j)
    · exact hin j
    · exact j.elim0
  | @step t q g ih =>
    obtain ⟨m, hm, r, hkeep, hav⟩ := ih
    obtain ⟨n, hn, r', hkeep', hnew⟩ := available_combine r g.leftCoeff g.rightCoeff
      (hav g.left) (hav g.right)
    refine ⟨n, by omega, r', fun u h => hkeep' u (hkeep u h), ?_⟩
    rintro (j | j)
    · exact hkeep' _ (hkeep _ (hin j))
    · refine Fin.cases ?_ (fun k => ?_) j
      · exact hnew
      · exact hkeep' _ (hav (.inr k))

private theorem available_output {t n : ℕ} {r : Program K I n} {q : Program K J t}
    {y : (I → K) → J → K}
    (h : ∀ w : J ⊕ Fin t, Available r (fun x => Sum.elim (y x) (q.value (y x)) w))
    (z : Readout K (J ⊕ Fin t)) :
    Available r (fun x => z.eval (Sum.elim (y x) (q.value (y x)))) := by
  cases z with
  | zero => exact ⟨.zero, fun _ => rfl⟩
  | scaled c w => exact available_scale c (h w)

/-- Serial execution of two arbitrary circuits costs at most their combined sizes. -/
theorem circuit_comp {s t : ℕ} (p : Circuit K I J s) (q : Circuit K J O t) :
    ∃ n ≤ s + t, ∃ r : Circuit K I O n, ∀ x, r.eval x = q.eval (p.eval x) := by
  obtain ⟨n, hn, r, _, hv⟩ := simulate p.program q.program p.eval
    (fun j => ⟨p.output j, fun _ => rfl⟩)
  choose z hz using fun o => available_output hv (q.output o)
  exact ⟨n, hn, ⟨r, z⟩, fun x => funext fun o => hz o x⟩

/-- Execute two circuits on shared inputs while retaining all outputs. -/
theorem circuit_fanout {s t : ℕ} (p : Circuit K I O s) (q : Circuit K I P t) :
    ∃ n ≤ s + t, ∃ r : Circuit K I (O ⊕ P) n, ∀ x, r.eval x = Sum.elim (p.eval x) (q.eval x) := by
  obtain ⟨n, hn, r, hk, hv⟩ := simulate p.program q.program id
    (fun j => ⟨.scaled 1 (.inl j), fun x => by simp [Readout.eval]⟩)
  choose z₁ hz₁ using fun o => hk (fun x => p.eval x o) ⟨p.output o, fun _ => rfl⟩
  choose z₂ hz₂ using fun o => available_output hv (q.output o)
  refine ⟨n, hn, ⟨r, Sum.elim z₁ z₂⟩, fun x => funext fun o => ?_⟩
  cases o with
  | inl j => exact hz₁ j x
  | inr j => exact hz₂ j x

end Semiring

variable [Semiring K]

/-- Matrix multiplication is realized by serial circuit composition. -/
theorem RealizableAtMost.mul [Fintype J] {M : Matrix O J K} {N : Matrix J I K}
    {s t : ℕ} (hM : RealizableAtMost M s) (hN : RealizableAtMost N t) :
    RealizableAtMost (M * N) (s + t) := by
  classical
  obtain ⟨t', ht, p, rfl⟩ := hN
  obtain ⟨s', hs, q, rfl⟩ := hM
  obtain ⟨n, hn, r, he⟩ := circuit_comp p q
  refine ⟨n, by omega, r, ?_⟩
  ext o i
  change r.eval (Pi.single i 1) o = _
  rw [he, q.eval_eq_mulVec]
  rfl

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitReindex
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Free reindexing and diagonal scalings

A scaled input can be absorbed into the coefficient of each incident wire. A scaled
output uses the circuit's free readout. In particular a change of order on either
index and multiplication of any input or output by a unit preserve complexity.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I I' O O' W W' : Type*}

section Semiring

variable [Semiring K]

theorem BinaryGate.eval_rewire (g : BinaryGate K W) (f : W → K × W') (v : W' → K) :
    (g.rewire f).eval v = g.eval (fun w => (f w).1 * v (f w).2) := by
  simp [rewire, eval, mul_assoc]

theorem Readout.eval_rewire (r : Readout K W) (z : K) (f : W → K × W') (v : W' → K) :
    (r.rewire z f).eval v = z * r.eval (fun w => (f w).1 * v (f w).2) := by
  cases r <;> simp [rewire, eval, mul_assoc]

theorem Program.value_rewire {r : ℕ} (p : Program K I r) (f : I → K × I') (x : I' → K) :
    (p.rewire f).value x = p.value (fun i => (f i).1 * x (f i).2) := by
  induction p with
  | nil => rfl
  | step p g ih =>
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (g.rewire (wireMap f)).eval _ = g.eval _
      rw [BinaryGate.eval_rewire]
      congr 1
      funext w
      cases w <;> simp [wireMap, ih]
    · exact congrFun ih k

theorem Circuit.eval_rewire {s : ℕ} (p : Circuit K I O s) (f : I → K × I') (g : O' → K × O)
    (x : I' → K) (o : O') :
    (p.rewire f g).eval x o = (g o).1 * p.eval (fun i => (f i).1 * x (f i).2) (g o).2 := by
  simp only [eval, rewire, Readout.eval_rewire, Program.value_rewire]
  congr 2
  funext w
  cases w <;> simp [Program.wireMap]

end Semiring

section

variable [CommSemiring K]

private theorem programValue_scale {s : ℕ} (p : Program K I s) (v : I → K) (a : K) :
    p.value (fun j => a * v j) = fun j => a * p.value v j := by
  induction p with
  | nil => funext j; exact j.elim0
  | step p g ih =>
    have hw (w : I ⊕ _) : Sum.elim (fun j => a * v j) (p.value (fun j => a * v j)) w =
        a * Sum.elim v (p.value v) w := by cases w <;> simp [ih]
    funext j
    refine Fin.cases ?_ (fun i => congrFun ih i) j
    change g.eval _ = a * g.eval _
    simp only [BinaryGate.eval, hw]
    ring

private theorem circuitEval_scale {s : ℕ} (p : Circuit K I O s) (v : I → K) (a : K) (o : O) :
    p.eval (fun j => a * v j) o = a * p.eval v o := by
  simp only [Circuit.eval, programValue_scale]
  cases p.output o with
  | zero => simp [Readout.eval]
  | scaled c w => cases w <;> simp [Readout.eval] <;> ring

/-- Matrix entries after independent index bijections and diagonal scalings. -/
theorem Circuit.matrix_rewire_equiv {s : ℕ} (p : Circuit K I O s) (eo : O ≃ O') (ei : I ≃ I')
    (a : I → K) (b : O' → K) (o : O') (i : I') :
    (p.rewire (fun j => (a j, ei j)) (fun k => (b k, eo.symm k))).matrix o i =
      b o * (a (ei.symm i) * p.matrix (eo.symm o) (ei.symm i)) := by
  classical
  unfold Circuit.matrix
  rw [eval_rewire]
  have he : (fun j : I => a j * (Pi.single i (1 : K) : I' → K) (ei j)) =
      fun j => a (ei.symm i) * (Pi.single (ei.symm i) (1 : K) : I → K) j := by
    funext j
    by_cases h : j = ei.symm i
    · simp [h]
    · simp [h, (ei.eq_symm_apply.not).mp h]
  change b o * p.eval (fun j => a j * (Pi.single i (1 : K) : I' → K) (ei j)) (eo.symm o) = _
  rw [he, circuitEval_scale]

/-- Input and output permutations cost no binary gates. -/
theorem RealizableAtMost.reindex {M : Matrix O I K} {s : ℕ} (h : RealizableAtMost M s)
    (eo : O ≃ O') (ei : I ≃ I') : RealizableAtMost (Matrix.reindex eo ei M) s := by
  obtain ⟨r, hr, p, rfl⟩ := h
  refine ⟨r, hr, p.rewire (fun i => (1, ei i)) (fun o => (1, eo.symm o)), ?_⟩
  ext o i
  simpa [Matrix.reindex] using p.matrix_rewire_equiv eo ei (fun _ => 1) (fun _ => 1) o i

theorem complexity_reindex [Fintype I] [Fintype O] [Fintype I'] [Fintype O']
    (M : Matrix O I K) (eo : O ≃ O') (ei : I ≃ I') :
    complexity (Matrix.reindex eo ei M) = complexity M := by
  apply le_antisymm
  · exact (complexity_le_iff ..).2 ((realizableAtMost_complexity M).reindex eo ei)
  · apply (complexity_le_iff ..).2
    simpa using (realizableAtMost_complexity (Matrix.reindex eo ei M)).reindex eo.symm ei.symm

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ArithmeticSpecialization
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pinned arithmetic circuits

After specializing at a fixed input, the differential of every scalar gate takes
at most one binary linear gate. All output differentials share the same
straight-line program. The formal polynomials can have integral coefficients
and the evaluation field can have arbitrary characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MvPolynomial OAI.LinearAlgebra.SpectralBooks
open scoped BigOperators

variable {R K I O : Type*} [CommRing R] [Fintype I]

section CommRing

variable [CommRing K]

private theorem differential_mul (φ : R →+* K) (u : I → K) (p q : MvPolynomial I R) (x : I → K) :
    differential φ u (p*q) x = eval₂Hom φ u q * differential φ u p x +
      eval₂Hom φ u p * differential φ u q x := by
  simp only [differential, derivativeRow, pderiv_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private theorem simulateDifferential (φ : R →+* K) (u : I → K) {r : ℕ}
    (P : MatrixMultiplication.Arithmetic.Program R I r) :
    ∃ n ≤ P.cost, ∃ q : Program K I n,
      ∀ j, Available q (differential φ u (registerPolynomial P j)) := by
  classical
  induction P with
  | nil => exact ⟨0, le_rfl, .nil, fun i => i.elim0⟩
  | @step r p g ih =>
    obtain ⟨n, hn, q, hq⟩ := ih
    cases g with
    | constant c =>
      refine ⟨n, hn, q, Fin.cases ?_ hq⟩
      exact ⟨.zero, fun x => by simp [gatePolynomial, differential, derivativeRow, Readout.eval]⟩
    | input i =>
      refine ⟨n, hn, q, Fin.cases ?_ hq⟩
      refine ⟨.scaled 1 (.inl i), fun x => ?_⟩
      simp [gatePolynomial, differential, derivativeRow, Readout.eval, pderiv_X, Pi.single_apply,
        apply_ite, ite_mul]
    | add i j =>
      obtain ⟨m, hm, v, keep, out⟩ := available_combine q 1 1 (hq i) (hq j)
      refine ⟨m, hm.trans (Nat.add_le_add_right hn 1), v, Fin.cases ?_ (fun k => keep _ (hq k))⟩
      convert out using 1
      all_goals try with_reducible_and_instances rfl
      funext x
      simp [gatePolynomial, differential, derivativeRow, add_mul, Finset.sum_add_distrib]
    | sub i j =>
      obtain ⟨m, hm, v, keep, out⟩ := available_combine q 1 (-1) (hq i) (hq j)
      refine ⟨m, hm.trans (Nat.add_le_add_right hn 1), v, Fin.cases ?_ (fun k => keep _ (hq k))⟩
      convert out using 1
      all_goals try with_reducible_and_instances rfl
      funext x
      simp [gatePolynomial, differential, derivativeRow, add_mul, Finset.sum_add_distrib,
        sub_eq_add_neg]
    | mul i j =>
      obtain ⟨m, hm, v, keep, out⟩ := available_combine q
        (eval₂Hom φ u (registerPolynomial p j)) (eval₂Hom φ u (registerPolynomial p i))
        (hq i) (hq j)
      refine ⟨m, hm.trans (Nat.add_le_add_right hn 1), v, Fin.cases ?_ (fun k => keep _ (hq k))⟩
      convert out using 1
      all_goals try with_reducible_and_instances rfl
      funext x
      simp [gatePolynomial, differential_mul]

/-- A forward differential circuit works over any commutative coefficient
ring. Its linear coefficients are evaluated in that ring. -/
theorem exists_circuit_jacobian (φ : R →+* K) (u : I → K) {r : ℕ}
    (P : MatrixMultiplication.Arithmetic.Program R I r) (out : O → Fin r) :
    ∃ n ≤ P.cost, ∃ q : Circuit K I O n, ∀ x o,
      q.eval x o = ∑ i, derivativeRow φ u (registerPolynomial P (out o)) i * x i := by
  classical
  obtain ⟨n, hn, q, hv⟩ := simulateDifferential φ u P
  choose z hz using fun o => hv (out o)
  exact ⟨n, hn, ⟨q, z⟩, fun x o => hz o x⟩

end CommRing

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ToeplitzCirculant
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adding a Toeplitz matrix with occupied temporary registers

Padding and truncation identify a Toeplitz matrix with a corner of a circulant.
The geometric Fourier transform diagonalizes this circulant. The four-update
identity composes additive maps while preserving arbitrary temporary values.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [CommRing K]

omit [CommRing K] in
/-- Embed the signed offsets as distinct residues of a cyclic convolution. -/
theorem rectangularToeplitz_eq_circulant_corner {a e b : ℕ} (hab : a+e ≤ b) (c : ℤ → K) :
    ∃ v : Fin b → K, rectangularToeplitz a e c =
      (circulant v).submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega)) := by
  refine ⟨fun k ↦ if k.val < a then c k.val else c ((k.val : ℤ) - b), ?_⟩
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  change c ((i.val : ℤ) - j.val) =
    (if _ < a then c _ else c _)
  by_cases h : j.val ≤ i.val
  · rw [Fin.sub_val_of_le (show Fin.castLE (by omega : e ≤ b) j ≤ Fin.castLE (by omega) i from h)]
    simp only [Fin.val_castLE, ite_eq_left (show i.val - j.val < a by omega)]
    congr 1
    omega
  · rw [Fin.val_sub]
    simp only [Fin.val_castLE, Nat.mod_eq_of_lt (show b - j.val + i.val < b by omega),
      ite_eq_right (show ¬ b - j.val + i.val < a by omega)]
    congr 1
    omega

/-- A Toeplitz matrix factors as truncation times cyclic convolution times zero padding. -/
theorem rectangularToeplitz_eq_compressed_circulant {a e b : ℕ} (hab : a+e ≤ b) (c : ℤ → K) :
    let target := Fin.castLE (by omega : a ≤ b)
    let source := Fin.castLE (by omega : e ≤ b)
    ∃ v : Fin b → K, rectangularToeplitz a e c =
      (1 : Matrix (Fin b) (Fin b) K).submatrix target (Equiv.refl _) * circulant v *
      (1 : Matrix (Fin b) (Fin b) K).submatrix (Equiv.refl _) source := by
  dsimp only
  obtain ⟨v, hv⟩ := rectangularToeplitz_eq_circulant_corner hab c
  refine ⟨v, ?_⟩
  rw [one_submatrix_mul, mul_submatrix_one]
  exact hv

/-- A circulant becomes diagonal after changing to Fourier coordinates. -/
theorem fourier_mul_circulant_of_pow_eq_one {b : ℕ} [NeZero b] {u : K} (hu : u ^ b = 1)
    (v : Fin b → K) :
    geometricMatrix b u * circulant v =
      diagonal ((geometricMatrix b u).mulVec v) * geometricMatrix b u := by
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_apply,
    ← Equiv.sum_comp (Equiv.addRight j) (fun t : Fin b ↦ geometricMatrix b u i t * circulant v t j)]
  simp only [Equiv.coe_addRight, circulant_apply, add_sub_cancel_right, geometricMatrix_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  have hβ : u ^ ((k.val + j.val) % b) = u ^ (k.val + j.val) := by
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hu
  rw [Fin.val_add, Nat.mul_comm i.val, pow_mul, hβ, pow_add, mul_pow,
    Nat.mul_comm i.val k.val, pow_mul, Nat.mul_comm i.val j.val, pow_mul]
  ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FourierCircuit_Triangular
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
/-! Exact coefficient-basis truncation, as used in the time cascade and feedback
proof on the path to the absent finite-win main theorem. Time comes first. -/

namespace ExactFourier.CoefficientTime
open scoped BigOperators Kronecker

theorem truncMatrix_mul {R : Type*} [Semiring R] (t : ℕ)
    (F G : PowerSeries R) : truncMatrix t (F*G) = truncMatrix t F * truncMatrix t G := by
  classical
  ext a b
  simp only [truncMatrix, Matrix.mul_apply]
  by_cases hab : b.val ≤ a.val
  · rw [ite_eq_left hab, PowerSeries.coeff_mul]
    let S : Finset (Fin t) := Finset.univ.filter (fun k => b.val ≤ k.val ∧ k.val ≤ a.val)
    have hs : (∑ k : Fin t,
        (if k.val ≤ a.val then PowerSeries.coeff (a.val-k.val) F else 0) *
        (if b.val ≤ k.val then PowerSeries.coeff (k.val-b.val) G else 0)) =
        ∑ k ∈ S, PowerSeries.coeff (a.val-k.val) F * PowerSeries.coeff (k.val-b.val) G := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h₁ : k.val ≤ a.val <;> by_cases h₂ : b.val ≤ k.val <;> simp [h₁, h₂]
    rw [hs]
    symm
    apply Finset.sum_bij (fun k _ => (a.val-k.val, k.val-b.val))
    · intro k hk
      have hk' : b.val ≤ k.val ∧ k.val ≤ a.val := (Finset.mem_filter.mp hk).2
      simp only [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · intro k hk l hl hkl
      have hk' := (Finset.mem_filter.mp hk).2
      have hl' := (Finset.mem_filter.mp hl).2
      have he := congrArg Prod.snd hkl
      apply Fin.ext
      dsimp at he
      omega
    · intro p hp
      have hp' : p.1+p.2 = a.val-b.val := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hkt : b.val+p.2 < t := by have := a.isLt; omega
      refine ⟨⟨b.val+p.2, hkt⟩, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> omega
      · apply Prod.ext
        · change a.val - (b.val + p.2) = p.1; omega
        · change b.val + p.2 - b.val = p.2; omega
    · intro k hk
      rfl
  · rw [ite_eq_right hab]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    by_cases h : k.val ≤ a.val
    · have h' : ¬b.val ≤ k.val := by omega
      simp [h, h']
    · simp [h]

end ExactFourier.CoefficientTime

end

end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FixedConvolution
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specialization of polynomial multiplication to fixed Toeplitz maps

A length-`n` program for the formal product has one output for each of the
`2*n-1` possible coefficients. Pinning its second operand gives all rows of a
fixed convolution at the same binary-gate budget. Reading the low coefficients
gives the triangular Toeplitz map, and reading the middle coefficients of a
padded product gives arbitrary signed offsets.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MvPolynomial OAI.LinearAlgebra.SpectralBooks
open scoped BigOperators

variable {R K : Type*} [CommRing R]
/-- At a fixed right operand the left-input block of the Jacobian is the
ordinary convolution matrix. -/
theorem derivativeRow_convolution_left [CommRing K] (φ : R →+* K) {n : ℕ} (y : Fin n → K) (d : ℕ)
    (i : Fin n) :
    derivativeRow φ (Sum.elim (fun _ => 0) y) (convolutionCoefficient R n d) (.inl i) =
      ∑ j : Fin n, if i.val + j.val = d then y j else 0 := by
  classical
  simp only [derivativeRow, convolutionCoefficient, map_sum, pderiv_mul, map_add, map_mul,
    eval₂Hom_X', Sum.elim_inl, zero_mul, add_zero, pderiv_X, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp [apply_ite]
  · intro j _ hj
    simp [hj]
  · simp

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_LayerSynchronization
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Synchronized monomial and shear layers

Each step of a word reserves one monomial slot followed by one shear slot.
The unused slot is the identity. Disjoint parallel calls and tensor products
can therefore share a common depth, independently of the number of calls.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix
open scoped BigOperators Kronecker

theorem gridTensor_one {K ι : Type*} [CommSemiring K] [Fintype ι] {I : ι → Type*}
    [∀ i, DecidableEq (I i)] [DecidableEq (∀ i, I i)] :
    gridTensor (fun i => (1 : Matrix (I i) (I i) K)) = 1 := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [gridTensor]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      contrapose! h
      exact funext h
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem gridTensor_mul {K ι : Type*} [CommSemiring K] [Fintype ι] {I : ι → Type*}
    [∀ i, Fintype (I i)] [DecidableEq ι] (A B : ∀ i, Matrix (I i) (I i) K) :
    gridTensor (fun i => A i * B i) = gridTensor A * gridTensor B := by
  ext x y
  simp only [gridTensor, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

variable {K : Type*} [CommSemiring K] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- A diagonal with unit entries is a monomial layer over a ring. -/
theorem layerMatrix_diagonal_units {d : I → K} (hd : ∀ i, IsUnit (d i)) :
    LayerMatrix .monomial (diagonal d) := by
  have h : diagonal d = (fun i j => if (Equiv.refl I) i = j then ((hd i).unit : K) else 0) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h]
  exact LayerMatrix.monomial (Equiv.refl I) fun i => (hd i).unit

theorem layerWord_one (d : ℕ) : LayerWord d (1 : Matrix I I K) := by
  induction d with
  | zero => rfl
  | succ d ih => exact ⟨1, 1, 1, .id _, .id _, ih, by simp⟩

theorem layerWord_of_layer {k : LayerKind} {A : Matrix I I K} (h : LayerMatrix k A) :
    LayerWord 1 A := by
  cases k with
  | monomial => exact ⟨A, 1, 1, h, .id _, rfl, by simp⟩
  | shear => exact ⟨1, A, 1, .id _, h, rfl, by simp⟩

theorem layerWord_mul {d e : ℕ} {A B : Matrix I I K} (hA : LayerWord d A)
    (hB : LayerWord e B) : LayerWord (d + e) (A * B) := by
  induction d generalizing A with
  | zero =>
    obtain rfl : A = 1 := hA
    simpa using hB
  | succ d ih =>
    obtain ⟨M, S, P, hM, hS, hP, rfl⟩ := hA
    rw [Nat.succ_add]
    exact ⟨M, S, P * B, hM, hS, ih hP, Matrix.mul_assoc _ _ _⟩

theorem LayerWord.pad {d e : ℕ} (hde : d ≤ e) {A : Matrix I I K} (hA : LayerWord d A) :
    LayerWord e A := by
  simpa [Nat.add_sub_of_le hde] using layerWord_mul hA (layerWord_one (I := I) (K := K) (e - d))

theorem layerWord_tensor {d : ℕ} {A : Matrix I I K} {B : Matrix J J K}
    (hA : LayerWord d A) (hB : LayerWord d B) : LayerWord d (A ⊗ₖ B) := by
  induction d generalizing A B with
  | zero => exact (congrArg₂ Matrix.kronecker hA hB).trans Matrix.one_kronecker_one
  | succ d ih =>
    obtain ⟨M, S, P, hM, hS, hP, rfl⟩ := hA
    obtain ⟨N, T, Q, hN, hT, hQ, rfl⟩ := hB
    exact ⟨M ⊗ₖ N, S ⊗ₖ T, P ⊗ₖ Q, .tensor hM hN, .tensor hS hT, ih hP hQ, by
      rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]⟩

theorem layerWord_parallel {d : ℕ} {A : Matrix I I K} {B : Matrix J J K}
    (hA : LayerWord d A) (hB : LayerWord d B) : LayerWord d (Matrix.fromBlocks A 0 0 B) := by
  induction d generalizing A B with
  | zero =>
    obtain rfl : A = 1 := hA
    obtain rfl : B = 1 := hB
    exact Matrix.fromBlocks_one
  | succ d ih =>
    obtain ⟨M, S, P, hM, hS, hP, rfl⟩ := hA
    obtain ⟨N, T, Q, hN, hT, hQ, rfl⟩ := hB
    exact ⟨_, _, _, .parallel hM hN, .parallel hS hT, ih hP hQ, by simp [Matrix.fromBlocks_multiply]⟩

theorem LayerWord.relabel {d : ℕ} {A : Matrix I I K} (hA : LayerWord d A) (e : I ≃ J) :
    LayerWord d (A.submatrix e.symm e.symm) := by
  induction d generalizing A with
  | zero =>
    obtain rfl : A = 1 := hA
    exact Matrix.submatrix_one_equiv e.symm
  | succ d ih =>
    obtain ⟨M, S, P, hM, hS, hP, rfl⟩ := hA
    exact ⟨_, _, _, .relabel e hM, .relabel e hS, ih hP, by
      simp only [Matrix.submatrix_mul_equiv]⟩

section Family

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Type}
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

/-- Tensoring any number of words uses the same number of slot pairs. -/
theorem layerWord_grid {d : ℕ} {A : ∀ i, Matrix (P i) (P i) K} (h : ∀ i, LayerWord d (A i)) :
    LayerWord d (gridTensor A) := by
  induction d generalizing A with
  | zero =>
    exact (congrArg gridTensor (funext fun i => (h i : A i = 1))).trans gridTensor_one
  | succ d ih =>
    choose M S R hM hS hR ha using h
    rw [show A = fun i => S i * M i * R i from funext ha]
    exact ⟨_, _, _, .grid hM, .grid hS, ih hR, by rw [gridTensor_mul, gridTensor_mul]⟩

/-- Disjoint calls on independently sized blocks can run in parallel at the same depth. -/
theorem layerWord_blocks {d : ℕ} {A : ∀ i, Matrix (P i) (P i) K} (h : ∀ i, LayerWord d (A i)) :
    LayerWord d (Matrix.blockDiagonal' A) := by
  induction d generalizing A with
  | zero =>
    exact (congrArg Matrix.blockDiagonal' (funext fun i => (h i : A i = 1))).trans
      Matrix.blockDiagonal'_one
  | succ d ih =>
    choose M S R hM hS hR ha using h
    rw [show A = fun i => S i * M i * R i from funext ha]
    exact ⟨_, _, _, .blocks hM, .blocks hS, ih hR, by
      rw [Matrix.blockDiagonal'_mul, Matrix.blockDiagonal'_mul]⟩

end Family

/-- A word using occupied workspace can be run with a larger workspace.
The auxiliary registers retain their arbitrary initial contents. -/
theorem LayerWord.enlargeWorkspace {W V : Type} [Fintype W] [Fintype V]
    [DecidableEq W] [DecidableEq V] {d : ℕ} {A : Matrix I I K}
    (h : LayerWord d (Matrix.fromBlocks A 0 0 (1 : Matrix W W K)))
    (hle : Fintype.card W ≤ Fintype.card V) :
    LayerWord d (Matrix.fromBlocks A 0 0 (1 : Matrix V V K)) := by
  let R := Fin (Fintype.card V - Fintype.card W)
  let e : W ⊕ R ≃ V := Fintype.equivOfCardEq (by simpa [R] using Nat.add_sub_of_le hle)
  let Q := Matrix.fromBlocks (Matrix.fromBlocks A 0 0 (1 : Matrix W W K)) 0 0 (1 : Matrix R R K)
  have hQ : LayerWord d Q := layerWord_parallel h (layerWord_one _)
  have hS := hQ.relabel (Equiv.sumAssoc I W R)
  have heq : Q.submatrix (Equiv.sumAssoc I W R).symm (Equiv.sumAssoc I W R).symm =
      Matrix.fromBlocks A 0 0 (1 : Matrix (W ⊕ R) (W ⊕ R) K) := by
    ext i j
    rcases i with i | (w | r) <;> rcases j with j | (v | t) <;>
      simp [Q, Matrix.submatrix, Matrix.fromBlocks, Matrix.one_apply]
  rw [heq] at hS
  have hT := hS.relabel ((Equiv.refl I).sumCongr e)
  convert hT using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  rcases i with i | w <;> rcases j with j | v <;>
    simp [Matrix.submatrix, Matrix.fromBlocks, Matrix.one_apply]

/-- Apply an axis matrix to one fiber while borrowing and restoring registers
from the other fibers. No external coordinates are needed. -/
theorem LayerWord.applyOccupiedFiber {W : Type} [Fintype W] [DecidableEq W]
    {d : ℕ} {A : Matrix I I K} (h : LayerWord d (Matrix.fromBlocks A 0 0 (1 : Matrix W W K)))
    (j : J) (hc : Fintype.card W ≤ Fintype.card I * (Fintype.card J - 1)) :
    LayerWord d (Matrix.blockDiagonal (fun k : J => if k = j then A else 1)) := by
  have hcap : Fintype.card W ≤ Fintype.card (I × {k : J // k ≠ j}) := by
    simpa [Fintype.card_subtype_compl] using hc
  have hQ := (h.enlargeWorkspace hcap).relabel (splitFiber I j).symm
  convert hQ using 1
  all_goals try with_reducible_and_instances rfl
  ext ⟨x, k⟩ ⟨y, l⟩
  by_cases hk : k = j <;> by_cases hl : l = j <;> by_cases hkl : k = l <;>
    simp_all [Matrix.blockDiagonal_apply, Matrix.submatrix, splitFiber,
      Matrix.fromBlocks, Matrix.one_apply, Prod.ext_iff]

/-- Process a finite group of fibers in turn, using the same occupied registers
at each call. After all the calls the whole group has the axis matrix on every fiber. -/
theorem LayerWord.traverseOccupiedFibers {W : Type} [Fintype W] [DecidableEq W]
    {d : ℕ} {A : Matrix I I K} (h : LayerWord d (Matrix.fromBlocks A 0 0 (1 : Matrix W W K)))
    (hc : Fintype.card W ≤ Fintype.card I * (Fintype.card J - 1)) :
    LayerWord (Fintype.card J * d) (Matrix.blockDiagonal (fun _ : J => A)) := by
  have hS (s : Finset J) :
      LayerWord (s.card * d) (Matrix.blockDiagonal fun k : J => if k ∈ s then A else 1) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.card_empty, Nat.zero_mul, Finset.notMem_empty, ite_false, if_false]
      exact Matrix.blockDiagonal_one
    | insert j s hj ih =>
      have hprod := layerWord_mul (h.applyOccupiedFiber j hc) ih
      rw [← Matrix.blockDiagonal_mul] at hprod
      rw [Finset.card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      convert hprod using 2
      all_goals try with_reducible_and_instances rfl
      funext k
      by_cases hk : k = j
      · subst k
        simp [hj]
      · simp [hk]
  simpa using hS Finset.univ

/-- Partition a finite index set into groups whose sizes lie between `c` and
`2*c-1`. The remainder is added to the first group. -/
theorem exists_fiber_partition (J : Type) [Fintype J] {c : ℕ} (hc : 0 < c)
    (hcJ : c ≤ Fintype.card J) :
    ∃ (b : ℕ) (size : Fin b → ℕ), (∀ j, c ≤ size j ∧ size j < 2 * c) ∧
      Nonempty (J ≃ Σ j, Fin (size j)) := by
  let n := Fintype.card J
  let b := n / c
  have hb : 0 < b := Nat.div_pos hcJ hc
  let first : Fin b := ⟨0, hb⟩
  let size (j : Fin b) := c + if j = first then n % c else 0
  refine ⟨b, size, ?_, ⟨Fintype.equivOfCardEq ?_⟩⟩
  · intro j
    have hrem := Nat.mod_lt n hc
    dsimp [size]
    split <;> omega
  · rw [Fintype.card_sigma]
    simp [size, Finset.sum_add_distrib, b, Nat.mul_comm _ c, Nat.div_add_mod, n]

/-- The axis step in the occupied-fibers lemma. Partition a large family into
groups, borrow from the other fibers of each group, and run the groups in
parallel. The bound depends on the capacity ratio and the input word depth,
independently of the total number of fibers. -/
theorem LayerWord.synchronizeOccupiedFibers {W : Type} [Fintype W] [DecidableEq W]
    {d c : ℕ} {A : Matrix I I K} (h : LayerWord d (Matrix.fromBlocks A 0 0 (1 : Matrix W W K)))
    (hc : 0 < c) (hcJ : c ≤ Fintype.card J)
    (hcW : Fintype.card W ≤ Fintype.card I * (c - 1)) :
    LayerWord ((2 * c - 1) * d) (Matrix.blockDiagonal (fun _ : J => A)) := by
  obtain ⟨b, size, hs, ⟨e⟩⟩ := exists_fiber_partition J hc hcJ
  have hF (j : Fin b) : LayerWord ((2 * c - 1) * d)
      (Matrix.blockDiagonal fun _ : Fin (size j) => A) := by
    apply LayerWord.pad (hA := h.traverseOccupiedFibers (J := Fin (size j)) ?_)
    · simp
      exact Nat.mul_le_mul_right d (by have := hs j; omega)
    · rw [Fintype.card_fin]
      exact hcW.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (hs j).1 1))
  have hG := (layerWord_blocks hF).relabel (regroupFibers (fun j => Fin (size j)) I).symm
  have hM : (Matrix.blockDiagonal' (fun j => Matrix.blockDiagonal fun _ : Fin (size j) => A)).submatrix
      (regroupFibers (fun j => Fin (size j)) I) (regroupFibers (fun j => Fin (size j)) I) =
      Matrix.blockDiagonal (fun _ : Σ j, Fin (size j) => A) := by
    ext ⟨x, j, u⟩ ⟨y, k, v⟩
    by_cases h : j = k
    · subst k
      simp [Matrix.submatrix, regroupFibers, Matrix.blockDiagonal_apply]
    · simp [Matrix.submatrix, regroupFibers, Matrix.blockDiagonal'_apply', Matrix.blockDiagonal_apply,
        h, Sigma.ext_iff]
  simp only [Equiv.symm_symm] at hG
  rw [hM] at hG
  have hT := hG.relabel ((Equiv.refl I).prodCongr e.symm)
  convert hT using 1
  all_goals try with_reducible_and_instances rfl
  ext ⟨x, j⟩ ⟨y, k⟩
  simp [Matrix.submatrix, Matrix.blockDiagonal_apply]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralGridInputs
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Specializing the two integral companion constructions

The fixed-convolution hypothesis comes from the formal integer polynomial
multiplication circuit. The tensor-power shear hypothesis comes from integer
binary linear gates. In both cases exactly the same cost bound works in every
characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section MapCoefficients

variable {R K I O W : Type*} [Semiring R] [Semiring K]

private theorem Program.value_mapCoeff (φ : R →+* K) {s : ℕ} (p : Program R I s) (x : I → R) :
    (p.mapCoeff φ).value (fun i => φ (x i)) = fun j => φ (p.value x j) := by
  induction p with
  | nil => funext j; exact j.elim0
  | step p g ih =>
    have hw (w : I ⊕ _) : Sum.elim (fun i => φ (x i)) ((p.mapCoeff φ).value (fun i => φ (x i))) w =
        φ (Sum.elim x (p.value x) w) := by cases w <;> simp [ih]
    funext j
    refine Fin.cases ?_ (fun k => congrFun ih k) j
    change (g.mapCoeff φ).eval _ = φ (g.eval _)
    simp only [BinaryGate.mapCoeff, BinaryGate.eval, map_add, map_mul, hw]

theorem Circuit.eval_mapCoeff {s : ℕ} (p : Circuit R I O s) (φ : R →+* K)
    (x : I → R) (o : O) :
    (p.mapCoeff φ).eval (fun i => φ (x i)) o = φ (p.eval x o) := by
  simp only [eval, mapCoeff, Program.value_mapCoeff]
  cases p.output o with
  | zero => simp [Readout.mapCoeff, Readout.eval]
  | scaled c w => cases w <;> simp [Readout.mapCoeff, Readout.eval]

theorem Circuit.matrix_mapCoeff {s : ℕ} (p : Circuit R I O s) (φ : R →+* K) :
    (p.mapCoeff φ).matrix = p.matrix.map φ := by
  classical
  ext o i
  have he : (Pi.single i (1 : K) : I → K) = fun j => φ ((Pi.single i (1 : R) : I → R) j) := by
    funext j
    by_cases h : j = i <;> simp [h]
  change (p.mapCoeff φ).eval (Pi.single i 1) o = φ (p.eval (Pi.single i 1) o)
  rw [he, eval_mapCoeff]

end MapCoefficients

/-- The convolution and shear constructions may choose their constants
independently. Their maximum works simultaneously in every characteristic. -/
theorem IntegralCircuitInputs.of_separate_bounds
    (conv : ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ C > (0 : ℝ), IntegralConvolutionBound β C)
    (shear : ∀ β : ℝ, 1 / 2 < β → β < 1 → ∃ D > (0 : ℝ), IntegralShearBound β D) :
    IntegralCircuitInputs := by
  intro β hβ hβ'
  obtain ⟨C, hC, hconv⟩ := conv β hβ hβ'
  obtain ⟨D, _, hshear⟩ := shear β hβ hβ'
  refine ⟨max C D, hC.trans_le (le_max_left ..), ?_, ?_⟩
  · intro n hn
    obtain ⟨r, p, o, hp, hs⟩ := hconv n hn
    refine ⟨r, p, o, hp, hs.trans ?_⟩
    have hlog := Real.logb_nonneg (by norm_num : 1 < (2:ℝ))
      (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
      (Real.rpow_nonneg (by linarith) _)
  · intro j
    obtain ⟨s, p, hp, hs⟩ := hshear j
    refine ⟨s, p, hp, hs.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
      (Real.rpow_nonneg (by positivity) _)

theorem IntegralShearBound.shearTensorBound {β C : ℝ} (h : IntegralShearBound β C)
    (K : Type*) [CommRing K] : ShearTensorBound K β C := by
  intro j
  obtain ⟨s, p, hp, hs⟩ := h j
  apply le_trans _ hs
  apply Nat.cast_le (α := ℝ) |>.mpr
  apply (complexity_le_iff ..).2
  refine ⟨s, le_rfl, p.mapCoeff (Int.castRingHom K), ?_⟩
  rw [Circuit.matrix_mapCoeff, hp]
  ext x y
  simp only [gridTensor, Matrix.map_apply, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  generalize x i = x₀
  generalize y i = y₀
  fin_cases x₀ <;> fin_cases y₀ <;> simp [unitShear]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The minimum integral circuit size for formal polynomial multiplication

A finite circuit can compute all the coefficient polynomials simultaneously.
Consequently the least size is attained, including for the empty input.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open OAI.LinearAlgebra.SpectralBooks

/-- A single division-free program attains the minimum for all output coefficients. -/
theorem integralConvolutionCost_attained (n : ℕ) :
    ∃ (r : ℕ) (p : MatrixMultiplication.Arithmetic.Program ℤ (Fin n ⊕ Fin n) r)
      (out : Fin (2*n-1) → Fin r),
      ComputesConvolution p out ∧ p.cost = integralConvolutionCost n := by
  classical exact Nat.find_spec (exists_convolution_cost n)

theorem integralConvolutionCost_le {n r : ℕ}
    {p : MatrixMultiplication.Arithmetic.Program ℤ (Fin n ⊕ Fin n) r}
    {out : Fin (2*n-1) → Fin r} (hp : ComputesConvolution p out) :
    integralConvolutionCost n ≤ p.cost := by
  classical exact Nat.find_min' (exists_convolution_cost n) ⟨r, p, out, hp, rfl⟩

/-- A uniform estimate on minimum costs is equivalent to the existence of a
sufficiently small formal integral circuit at each positive input length. -/
theorem integralConvolutionBound_iff {β C : ℝ} :
    IntegralConvolutionBound β C ↔ ∀ n : ℕ, 0 < n →
      (integralConvolutionCost n : ℝ) ≤ C * n * (1 + Real.logb 2 n) ^ β := by
  constructor
  · intro h n hn
    obtain ⟨r, p, out, hp, hc⟩ := h n hn
    exact (Nat.cast_le (α := ℝ) |>.mpr (integralConvolutionCost_le hp)).trans hc
  · intro h n hn
    obtain ⟨r, p, out, hp, hc⟩ := integralConvolutionCost_attained n
    exact ⟨r, p, out, hp, hc ▸ h n hn⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionRecurrence
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The cost recurrence for integral convolution

In the integral descent the shorter lengths have logarithm at most a fixed
power less than one of the parent logarithm. The input and output maps add
a power of the logarithm of that logarithm. This file closes the recurrence
of Section 9 of *Near-square-root logarithmic overhead for integer
multiplication and exact transforms*.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Real
open scoped Topology

theorem convolutionGauge_one_le {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (t : ℝ) :
    1 ≤ convolutionGauge β t := by
  have ht : (3 : ℝ) ≤ max 3 t := le_max_left _ _
  have hlog : 1 ≤ Real.log (max 3 t) :=
    (Real.le_log_iff_exp_le (by linarith)).2 (Real.exp_one_lt_three.le.trans ht)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by linarith) hβ)
    (Real.one_le_rpow hlog (by linarith))

private lemma gauge_mono {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) : Monotone (convolutionGauge β) := by
  intro t u htu
  have ht : (0 : ℝ) < max 3 t := (by norm_num : (0 : ℝ) < 3).trans_le (le_max_left _ _)
  have hlog : 0 ≤ Real.log (max 3 t) := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 3).trans (le_max_left _ _))
  unfold convolutionGauge
  gcongr
  · linarith

private theorem eventually_gauge_child {β σ C : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    (hσ : 0 < σ) (hσ' : σ < 1) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, C * (Real.log t)^3 * convolutionGauge β (t^σ) ≤ convolutionGauge β t / 4 := by
  have he : 0 < β - σ*β := by nlinarith [mul_pos (sub_pos.mpr hσ') hβ]
  have ha := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) he).bound
    (show 0 < (4*C)⁻¹ by positivity)
  filter_upwards [ha, eventually_ge_atTop (3 : ℝ), (tendsto_rpow_atTop hσ).eventually_ge_atTop 3]
    with t h ht hpow
  have ht' : 0 < t := by linarith
  have hl : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hl' : 0 ≤ Real.log (t ^ σ) := Real.log_nonneg (by linarith)
  have hbound : (Real.log t)^3 ≤ (4*C)⁻¹ * t^(β-σ*β) := by
    have hcub : (Real.log t)^(3 : ℝ) = (Real.log t)^(3 : ℕ) := Real.rpow_natCast _ 3
    simpa only [hcub, Real.norm_of_nonneg (by positivity : 0 ≤ (Real.log t)^3),
      Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _)] using h
  have hchild : Real.log (t^σ) ≤ Real.log t := by rw [Real.log_rpow ht']; nlinarith
  have hb : (Real.log (t^σ))^(2-β) ≤ (Real.log t)^(2-β) :=
    Real.rpow_le_rpow hl' hchild (by linarith)
  simp only [convolutionGauge, max_eq_right ht, max_eq_right hpow, ← Real.rpow_mul ht'.le]
  calc
    _ ≤ C * ((4*C)⁻¹ * t^(β-σ*β)) * (t^(σ*β) * (Real.log t)^(2-β)) := by gcongr
    _ = (C * (4*C)⁻¹) * (t^(β-σ*β) * t^(σ*β)) * (Real.log t)^(2-β) := by ring
    _ = _ := by
      rw [← Real.rpow_add ht', sub_add_cancel]
      field_simp

/-- The argument applies to any normalized cost. A maximizing child of
`1 + max_{1≤j ≤ s} D(j)/j` gives the witness `j` in the recurrence. -/
theorem convolution_recurrence_bound {f : ℕ → ℝ} {β σ C : ℝ} (hβ : 0 < β)
    (hβ' : β ≤ 1) (hσ : 0 < σ) (hσ' : σ < 1) (hC : 0 < C)
    (hrec : ∀ᶠ n : ℕ in atTop, ∃ j : ℕ, 0 < j ∧ Real.log j ≤ (Real.log n)^σ ∧
      f n ≤ C * (convolutionGauge β (Real.log n) + (Real.log (Real.log n))^3 * (1 + f j))) :
    ∃ K > (0 : ℝ), ∀ n : ℕ, f n ≤ K * convolutionGauge β (Real.log n) := by
  have htop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hbig⟩ := eventually_atTop.mp
    ((hrec.and (htop.eventually (eventually_gauge_child hβ hβ' hσ hσ' hC))).and
      (htop.eventually_gt_atTop 3))
  let S := ∑ j ∈ Finset.range n₀, |f j|
  let K := max (1 + S) (2*C)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hK : 1 ≤ K := (le_add_of_nonneg_right hS).trans (le_max_left _ _)
  have hKC : 2*C ≤ K := le_max_right _ _
  refine ⟨K, zero_lt_one.trans_le hK, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < n₀
    · have hv : |f n| ≤ S := Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_range.mpr hn)
      have hv' : f n ≤ K := (le_abs_self _).trans (hv.trans ((by linarith : S ≤ 1+S).trans (le_max_left _ _)))
      exact hv'.trans (le_mul_of_one_le_right (by linarith) (convolutionGauge_one_le hβ.le hβ' _))
    · obtain ⟨⟨⟨j, hj, hshort, hstep⟩, hcheap⟩, ht⟩ := hbig n (by omega)
      change 3 < Real.log (n : ℝ) at ht
      have ht' : 1 < Real.log n := by linarith
      have hshort' : Real.log j < Real.log n := hshort.trans_lt
        ((Real.rpow_lt_rpow_of_exponent_lt ht' hσ').trans_eq (Real.rpow_one _))
      have hjn : j < n := by
        by_contra! hle
        have hnpos : (0 : ℝ) < n := by
          by_contra! hz
          have h0 : (n : ℝ) = 0 := le_antisymm hz (Nat.cast_nonneg n)
          rw [h0, Real.log_zero] at ht
          linarith
        exact hshort'.not_ge (Real.log_le_log hnpos (by exact_mod_cast hle))
      have hg := gauge_mono hβ.le hβ' hshort
      have hsub := (ih j hjn).trans (mul_le_mul_of_nonneg_left hg (by linarith))
      have hone := (convolutionGauge_one_le hβ.le hβ' ((Real.log n)^σ)).trans
        (le_mul_of_one_le_left ((convolutionGauge_one_le hβ.le hβ' ((Real.log n)^σ)).trans' zero_le_one) hK)
      have hcoef : 0 ≤ C * (Real.log (Real.log n))^3 := by
        have := Real.log_pos ht'
        positivity
      have hm := mul_le_mul_of_nonneg_left (add_le_add hone hsub) hcoef
      change C * (Real.log (Real.log n))^3 * convolutionGauge β ((Real.log n)^σ) ≤
        convolutionGauge β (Real.log n) / 4 at hcheap
      have hhalf := mul_le_mul_of_nonneg_left hcheap (show 0 ≤ 2*K by linarith)
      have hweight := mul_le_mul_of_nonneg_right hKC
        (show 0 ≤ convolutionGauge β (Real.log n) by linarith [convolutionGauge_one_le hβ.le hβ' (Real.log n)])
      linarith only [hstep, hm, hhalf, hweight]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionEnvelope
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The shorter-length envelope in the integral convolution bound -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter

theorem convolutionRate_nonneg (n : ℕ) : 0 ≤ convolutionRate n := by unfold convolutionRate; positivity

theorem exists_convolutionEnvelope_eq {s : ℕ} (hs : 0 < s) :
    ∃ j ∈ Finset.Icc 1 s, convolutionEnvelope s = 1 + convolutionRate j := by
  let S := Finset.Icc 1 s
  have hS : S.Nonempty := ⟨s, Finset.mem_Icc.mpr ⟨hs, le_rfl⟩⟩
  obtain ⟨j, hj, hm⟩ := S.exists_max_image convolutionRate hS
  refine ⟨j, hj, ?_⟩
  simp only [convolutionEnvelope, dite_eq_left hs]
  congr 1
  exact le_antisymm (Finset.sup'_le _ _ hm) (Finset.le_sup' convolutionRate hj)

theorem convolutionEnvelope_one_le {s : ℕ} (hs : 0 < s) : 1 ≤ convolutionEnvelope s := by
  obtain ⟨j, -, hj⟩ := exists_convolutionEnvelope_eq hs
  rw [hj]
  exact le_add_of_nonneg_right (convolutionRate_nonneg _)

theorem convolutionRate_le_envelope {s j : ℕ} (hj : 0 < j) (hjs : j ≤ s) :
    convolutionRate j ≤ convolutionEnvelope s := by
  simp only [convolutionEnvelope, dite_eq_left (hj.trans_le hjs)]
  exact (Finset.le_sup' convolutionRate (Finset.mem_Icc.mpr ⟨hj, hjs⟩)).trans (by linarith)

private theorem eventually_gauge_le_logb {β α : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∀ᶠ n : ℕ in atTop, convolutionGauge β (Real.log n) ≤ (1 + Real.logb 2 n)^α := by
  have htop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := htop.eventually ((isLittleO_log_rpow_rpow_atTop (2-β) (sub_pos.mpr hβα)).bound
    (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hpow, htop.eventually_ge_atTop 3] with n hp hn
  change 3 ≤ Real.log (n : ℝ) at hn
  let T := Real.log (n : ℝ)
  have hT : 0 < T := by dsimp only [T] <;> linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by dsimp [T] <;> linarith)
  have hle : (Real.log T)^(2-β) ≤ T^(α-β) := by
    change ‖(Real.log T)^(2-β)‖ ≤ 1 * ‖T^(α-β)‖ at hp
    simpa only [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
      Real.norm_of_nonneg (Real.rpow_nonneg hT.le _)] using hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hbase : T ≤ Real.logb 2 n := (le_div_iff₀ hlog2).2 (mul_le_of_le_one_right hT.le hlog2')
  change convolutionGauge β T ≤ _
  rw [convolutionGauge, max_eq_right hn]
  calc
    _ ≤ T^β * T^(α-β) := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hT.le _)
    _ = T^α := by rw [← Real.rpow_add hT]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow hT.le (by linarith) (hβ.trans hβα).le

/-- The closed recurrence for least actual program sizes implies the stated
integral circuit bound for every target exponent strictly above `β`. -/
theorem integralConvolutionBound_of_recurrence {β α σ C : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    (hβα : β < α) (hσ : 0 < σ) (hσ' : σ < 1) (hC : 0 < C)
    (hrec : ∀ᶠ n : ℕ in atTop, ∃ s : ℕ, 0 < s ∧ Real.log s ≤ (Real.log n)^σ ∧
      convolutionRate n ≤ C * (convolutionGauge β (Real.log n) +
          (Real.log (Real.log n))^3 * convolutionEnvelope s)) :
    ∃ K > (0 : ℝ), IntegralConvolutionBound α K := by
  obtain ⟨A, hA, hall⟩ := convolution_recurrence_bound (f := convolutionRate) hβ hβ' hσ hσ' hC
    (by
      filter_upwards [hrec] with n hn
      obtain ⟨s, hs, hshort, hcost⟩ := hn
      obtain ⟨j, hj, he⟩ := exists_convolutionEnvelope_eq hs
      have hm := Finset.mem_Icc.mp hj
      rw [he] at hcost
      exact ⟨j, hm.1, (Real.log_le_log (by exact_mod_cast hm.1 : 0 < (j : ℝ))
        (by exact_mod_cast hm.2)).trans hshort, hcost⟩)
  obtain ⟨n₀, hlarge⟩ := eventually_atTop.mp (eventually_gauge_le_logb hβ hβα)
  let B := A + ∑ j ∈ Finset.range n₀, convolutionRate j
  have htail : 0 ≤ ∑ j ∈ Finset.range n₀, convolutionRate j := Finset.sum_nonneg fun i _ => convolutionRate_nonneg i
  have hB : A ≤ B := le_add_of_nonneg_right htail
  refine ⟨B, hA.trans_le hB, integralConvolutionBound_iff.2 ?_⟩
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hone : 1 ≤ (1 + Real.logb 2 n)^α := Real.one_le_rpow (by
    linarith [Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by exact_mod_cast hn : 1 ≤ (n:ℝ))]) (hβ.trans hβα).le
  have hrate : convolutionRate n ≤ B*(1+Real.logb 2 n)^α := by
    by_cases h : n < n₀
    · have hsum := Finset.single_le_sum (fun j _ => convolutionRate_nonneg j) (Finset.mem_range.mpr h)
      have hs : convolutionRate n ≤ B := hsum.trans (by dsimp [B] <;> linarith)
      exact hs.trans (le_mul_of_one_le_right (hA.trans_le hB).le hone)
    · exact (hall n).trans (mul_le_mul hB (hlarge n (by omega))
        (by linarith [convolutionGauge_one_le hβ.le hβ' (Real.log n)]) (hA.trans_le hB).le)
  have hfinal := (div_le_iff₀ hn').1 hrate
  linarith only [hfinal]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitParallel
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parallel copies of binary linear circuits -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I J O P T : Type*}

section Semiring

variable [Semiring K]

private theorem eval_liftInputs {s : ℕ} (p : Circuit K I O s) (f : I → J) (x : J → K) (o : O) :
    (liftInputs p f).eval x o = p.eval (fun i => x (f i)) o := by
  simp [liftInputs, Circuit.eval_rewire]

/-- Each circuit reads and writes only its own fiber in a disjoint union of wires. -/
private theorem circuit_familyOn {I O : T → Type*} {s : T → ℕ}
    (p : ∀ k, Circuit K (I k) (O k) (s k)) (t : Finset T) :
    ∃ n ≤ ∑ k ∈ t, s k, ∃ r : Circuit K (Sigma I) (Sigma O) n,
      ∀ k ∈ t, ∀ (x : Sigma I → K) o, r.eval x ⟨k, o⟩ = (p k).eval (x ∘ Sigma.mk k) o := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨0, by simp, ⟨.nil, fun _ => .zero⟩, by simp⟩
  | @insert k t hk ih =>
    obtain ⟨m, hm, q, hq⟩ := ih
    obtain ⟨n, hn, r, hr⟩ := circuit_fanout (liftInputs (p k) (Sigma.mk k)) q
    let out (ot : Sigma O) : O k ⊕ Sigma O := if h : ot.1 = k then .inl (h ▸ ot.2) else .inr ot
    refine ⟨n, ?_, ⟨r.program, fun ot => r.output (out ot)⟩, fun j hj x o => ?_⟩
    · rw [Finset.sum_insert hk]
      omega
    · change r.eval x (out ⟨j, o⟩) = _
      rw [hr]
      by_cases h : j = k
      · subst j
        simp [out, eval_liftInputs, Function.comp_def]
      · simpa [out, h] using hq j ((Finset.mem_insert.mp hj).resolve_left h) x o

/-- Run a finite family of circuits on separate fibers, sharing their gate budget. -/
theorem circuit_family [Fintype T] {I O : T → Type*} {s : T → ℕ}
    (p : ∀ k, Circuit K (I k) (O k) (s k)) :
    ∃ n ≤ ∑ k, s k, ∃ r : Circuit K (Sigma I) (Sigma O) n,
      ∀ k (x : Sigma I → K) o, r.eval x ⟨k, o⟩ = (p k).eval (x ∘ Sigma.mk k) o := by
  obtain ⟨n, hn, r, hr⟩ := circuit_familyOn p Finset.univ
  exact ⟨n, hn, r, fun k => hr k (Finset.mem_univ k)⟩

end Semiring

variable [CommSemiring K]

private theorem eval_zero [Fintype I] {s : ℕ} (p : Circuit K I O s) (o : O) :
    p.eval (fun _ => 0) o = 0 := by
  rw [Circuit.eval_eq_mulVec]
  simp [Matrix.mulVec, dotProduct]

/-- Running circuits on disjoint blocks costs at most the sum of their gate counts. -/
theorem RealizableAtMost.blockDiagonal' [Fintype T] [DecidableEq T]
    {I O : T → Type*} [∀ k, Fintype (I k)] {M : ∀ k, Matrix (O k) (I k) K} {s : T → ℕ}
    (h : ∀ k, RealizableAtMost (M k) (s k)) :
    RealizableAtMost (Matrix.blockDiagonal' M) (∑ k, s k) := by
  classical
  choose m hm p hp using h
  obtain ⟨n, hn, r, hr⟩ := circuit_familyOn p Finset.univ
  refine ⟨n, hn.trans (Finset.sum_le_sum (fun k _ => hm k)), r, ?_⟩
  ext ⟨k, o⟩ ⟨j, i⟩
  by_cases hkj : k = j
  · subst j
    rw [Matrix.blockDiagonal'_apply_eq, ← hp k]
    unfold Circuit.matrix
    rw [hr k (Finset.mem_univ k)]
    congr 1
    ext u
    simp [Pi.single_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hkj]
    unfold Circuit.matrix
    rw [hr k (Finset.mem_univ k), ← eval_zero (p k) o]
    congr 1
    ext u
    simp [hkj]

/-- A block diagonal family of equal-shaped matrices costs at most the sum of the block costs. -/
theorem RealizableAtMost.blockDiagonal_family [Fintype T] [DecidableEq T] [Fintype I]
    {M : T → Matrix O I K} {s : T → ℕ} (h : ∀ k, RealizableAtMost (M k) (s k)) :
    RealizableAtMost (Matrix.blockDiagonal M) (∑ k, s k) := by
  exact (RealizableAtMost.blockDiagonal' h).reindex
    ((Equiv.sigmaEquivProd T O).trans (Equiv.prodComm T O))
    ((Equiv.sigmaEquivProd T I).trans (Equiv.prodComm T I))

/-- Running one copy of a circuit on each block costs at most the number of
blocks times the number of gates in one copy. -/
theorem RealizableAtMost.blockDiagonal (T : Type*) [Fintype T] [DecidableEq T] [Fintype I]
    {M : Matrix O I K} {s : ℕ} (hM : RealizableAtMost M s) :
    RealizableAtMost (Matrix.blockDiagonal (fun _ : T => M)) (Fintype.card T * s) := by
  simpa using RealizableAtMost.blockDiagonal_family (fun _ : T => hM)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OpenConvolution
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.openConvBilinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear reductions with open convolution gates

An integer open reduction uses the same linear map on each operand. Its
nonlinear gates are ordinary convolutions on disjoint pairs of blocks.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

/-- Ordinary convolution commutes with the coefficient map. -/
theorem openConv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (x y : Fin n → R) (k : Fin (2*n-1)) :
    φ (openConv R n x y k) = openConv S n (φ ∘ x) (φ ∘ y) k := by
  simp [openConv, apply_ite φ]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetQuadratic
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common quadratic projections for a packed jet product

For a coefficient written in the basis `1, η`, use the same three input rows
on both sides of each ordinary base-ring convolution. The decoder uses only
the two coefficients of the relation `η² = c + η d`.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped Classical

variable {R S : Type*} [CommRing R] [CommRing S]

theorem quadraticPolynomial_coeff (φ : R →+* S) (η : S) (u v : R[X]) (k : ℕ) :
    (quadraticPolynomial φ η u v).coeff k = φ (u.coeff k) + η * φ (v.coeff k) := by
  simp [quadraticPolynomial, coeff_map, coeff_C_mul]

/-- Three base-ring polynomial products reconstruct the packed product in the
quadratic algebra, including its reduction by the monic quadratic relation. -/
theorem quadraticPolynomial_mul (φ : R →+* S) (η : S) (c d : R)
    (hη : η ^ 2 = φ c + η * φ d) (u₀ u₁ v₀ v₁ : R[X]) :
    let p := fun j => quadraticRow u₀ u₁ j * quadraticRow v₀ v₁ j
    let q := quadraticDecode (C c) (C d) p
    quadraticPolynomial φ η q.1 q.2 =
      quadraticPolynomial φ η u₀ u₁ * quadraticPolynomial φ η v₀ v₁ := by
  have hc : (C η : S[X]) ^ 2 = C (φ c) + C η * C (φ d) := by
    rw [← map_pow, hη, map_add, map_mul]
  simp [quadraticPolynomial, quadraticDecode, quadraticRow, Polynomial.map_add,
    Polynomial.map_sub, Polynomial.map_mul]
  linear_combination -(u₁.map φ * v₁.map φ) * hc

/-- The ordinary open convolution gates of the circuit model give exactly the
coefficients of the three polynomial products. -/
theorem ofFn_mul_coeff_openConv {n : ℕ} (x y : Fin n → R) (k : Fin (2*n-1)) :
    (ofFn n x * ofFn n y).coeff k = openConv R n x y k := by
  classical
  simp only [ofFn_eq_sum_monomial, Finset.sum_mul, Finset.mul_sum, finsetSum_coeff,
    monomial_mul_monomial, coeff_monomial, openConv]
  exact Finset.sum_comm

/-- The two decoded scalar outputs at each index recover the actual product
coefficient using three untruncated base-ring convolutions of the same length. -/
theorem quadratic_openConv_coeff (φ : R →+* S) (η : S) (c d : R)
    (hη : η ^ 2 = φ c + η * φ d) {n : ℕ} (x₀ x₁ y₀ y₁ : Fin n → R)
    (k : Fin (2*n-1)) :
    let p := fun j => openConv R n (fun i => quadraticRow (x₀ i) (x₁ i) j)
      (fun i => quadraticRow (y₀ i) (y₁ i) j) k
    let q := quadraticDecode c d p
    φ q.1 + η * φ q.2 =
      (quadraticPolynomial φ η (ofFn n x₀) (ofFn n x₁) *
       quadraticPolynomial φ η (ofFn n y₀) (ofFn n y₁)).coeff k := by
  classical
  dsimp only
  rw [← quadraticPolynomial_mul φ η c d hη, quadraticPolynomial_coeff]
  have hrow (x y : Fin n → R) (j : Fin 3) :
      quadraticRow (ofFn n x) (ofFn n y) j = ofFn n (fun i => quadraticRow (x i) (y i) j) := by
    unfold quadraticRow
    split
    · rfl
    · split
      · rfl
      · exact (map_add (ofFn n) x y).symm
  simp only [quadraticDecode, coeff_add, coeff_sub, coeff_C_mul, hrow, ofFn_mul_coeff_openConv]

private theorem quadraticInputGate_eval (x : Fin 2 → R) (j : Fin 3) :
    (quadraticInputGate R).eval x j = quadraticRow (x 0) (x 1) j := by
  fin_cases j <;> simp [Circuit.eval, quadraticInputGate, quadraticRow, Readout.eval,
    Program.value, BinaryGate.eval]

private theorem quadraticOutputGates_eval (c d : R) (p : Fin 3 → R) (j : Fin 2) :
    (quadraticOutputGates c d).eval p j =
      if j = 0 then (quadraticDecode c d p).1 else (quadraticDecode c d p).2 := by
  fin_cases j
  · change 1 * (1 * p 0 + c * p 1) = p 0 + c * p 1
    simp
  · change 1 * (1 * (1 * p 2 + -1 * p 0) + (d-1) * p 1) = p 2 - p 0 - p 1 + d * p 1
    ring

/-- The common encoder and decoder over the base ring use at most one gate per
input position and three gates per output position, respectively. -/
theorem exists_quadratic_convolution_circuits (c d : R) (n : ℕ) :
    ∃ (u v : ℕ) (enc : Circuit R (Σ _ : Fin n, Fin 2) (Σ _ : Fin n, Fin 3) u)
      (dec : Circuit R (Σ _ : Fin (2*n-1), Fin 3) (Σ _ : Fin (2*n-1), Fin 2) v),
      u ≤ n ∧ v ≤ 3*(2*n-1) ∧
      (∀ x (i : Fin n) (j : Fin 3),
        enc.eval x ⟨i, j⟩ = quadraticRow (x ⟨i, 0⟩) (x ⟨i, 1⟩) j) ∧
      (∀ p (k : Fin (2*n-1)) (j : Fin 2), dec.eval p ⟨k, j⟩ =
        if j = 0 then (quadraticDecode c d (fun s => p ⟨k,s⟩)).1
        else (quadraticDecode c d (fun s => p ⟨k,s⟩)).2) := by
  obtain ⟨u, hu, enc, henc⟩ := circuit_family fun _ : Fin n => quadraticInputGate R
  obtain ⟨v, hv, dec, hdec⟩ := circuit_family fun _ : Fin (2*n-1) => quadraticOutputGates c d
  refine ⟨u, v, enc, dec, by simpa using hu, by simpa [Nat.mul_comm] using hv, ?_, ?_⟩
  · intro x i j
    rw [henc, quadraticInputGate_eval]
    rfl
  · intro p k j
    rw [hdec, quadraticOutputGates_eval]
    rfl

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetReduction_ConvolutionJetReduction
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Monic reduction by two fixed-operand convolutions

For a monic degree-`e` polynomial, a dividend of degree below `2e` can be
reduced using two length-`e` truncated products. Both fixed operands are
polynomials over the original coefficient ring, including over the integers.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace JetReduction

open Polynomial
open scoped PowerSeries

noncomputable section
variable {R : Type*} [CommRing R]

theorem natDegree_low_lt {e : ℕ} (he : 0 < e) (p : R[X]) : (low e p).natDegree < e := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  exact PowerSeries.natDegree_trunc_lt _ n

theorem natDegree_reciprocal_lt {e : ℕ} (he : 0 < e) (m : R[X]) :
    (reciprocal e m).natDegree < e := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  exact PowerSeries.natDegree_trunc_lt _ n

/-- Correctness of the reversed quotient over a commutative coefficient ring. -/
theorem quotient_eq_divByMonic {e : ℕ} (he : 0 < e) {m : R[X]}
    (hm : m.Monic) (hd : m.natDegree = e) (y : R[X]) (hy : y.natDegree < 2 * e) :
    quotient e m y = y /ₘ m := by
  nontriviality R
  let q := y /ₘ m
  let r := y %ₘ m
  have hq : q.natDegree ≤ e - 1 := by
    dsimp [q]; rw [natDegree_divByMonic y hm, hd]; omega
  have hr : r.natDegree < e := by
    have hm1 : m ≠ 1 := fun h ↦ by simp [h] at hd; omega
    exact (natDegree_modByMonic_lt y hm hm1).trans_eq hd
  let f : R⟦X⟧ := (m.reflect e : R[X])
  have hf : f.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    change PowerSeries.coeff 0 (m.reflect e : R⟦X⟧) = 1
    rw [Polynomial.coeff_coe, coeff_reflect, revAt_zero, ← hd, hm.coeff_natDegree]
  have hrem : highRev e r = 0 := by
    ext k
    simp only [highRev, low, PowerSeries.coeff_trunc, Polynomial.coeff_coe, coeff_reflect,
      Polynomial.coeff_zero]
    split_ifs with hk
    · rw [revAt_le (by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl
  have hhigh : highRev e y = PowerSeries.trunc e (f * (q.reflect (e - 1) : R⟦X⟧)) := by
    conv_lhs => rw [← modByMonic_add_div y m]
    change low e ((r + m * q).reflect (e + (e - 1))) = _
    rw [reflect_add, reflect_mul _ _ hd.le hq, low, Polynomial.coe_add, map_add,
      show PowerSeries.trunc e (r.reflect (e + (e - 1)) : R⟦X⟧) = 0 from hrem,
      zero_add, Polynomial.coe_mul]
  have hqr : (q.reflect (e - 1)).natDegree < e :=
    natDegree_reflect_le.trans_lt (max_lt (by omega) (by omega))
  unfold quotient
  rw [low, Polynomial.coe_mul, reciprocal, PowerSeries.trunc_trunc_mul, hhigh,
    PowerSeries.trunc_mul_trunc, ← mul_assoc, PowerSeries.invOfUnit_mul _ 1 hf,
    one_mul, PowerSeries.trunc_coe_eq_self hqr, reflect_reflect]

/-- The two length-`e` convolutions give the Euclidean remainder. -/
theorem reduce_eq_modByMonic {e : ℕ} (he : 0 < e) {m : R[X]} (hm : m.Monic)
    (hd : m.natDegree = e) (y : R[X]) (hy : y.natDegree < 2 * e) :
    reduce e m y = y %ₘ m := by
  nontriviality R
  have hm1 : m ≠ 1 := fun h ↦ by simp [h] at hd; omega
  have hr : (y %ₘ m).natDegree < e := (natDegree_modByMonic_lt y hm hm1).trans_eq hd
  rw [reduce, quotient_eq_divByMonic he hm hd y hy]
  simp only [low, Polynomial.coe_mul, PowerSeries.trunc_trunc_mul]
  rw [← Polynomial.coe_mul, ← map_sub, ← Polynomial.coe_sub, ← modByMonic_eq_sub_mul_div,
    PowerSeries.trunc_coe_eq_self hr]

/-- All four convolution inputs satisfy the common length bound. -/
theorem operand_degrees {e : ℕ} (he : 0 < e) (m y : R[X]) :
    (reciprocal e m).natDegree < e ∧ (highRev e y).natDegree < e ∧
      (low e m).natDegree < e ∧ (quotient e m y).natDegree < e := by
  refine ⟨natDegree_reciprocal_lt he _, natDegree_low_lt he _, natDegree_low_lt he _, ?_⟩
  exact natDegree_reflect_le.trans_lt (max_lt (by omega) (natDegree_low_lt he _))

end
end JetReduction

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJet
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.openConvBilinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed multiplication of truncated cyclotomic jets

A jet over a monogenic coefficient algebra has a rectangular array of
coefficients. Padded Kronecker substitution recovers each raw product row
from an ordinary polynomial product. This works over arbitrary commutative
coefficient rings, in particular the quadratic orders in integral descent.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped BigOperators Classical

noncomputable section
variable {S : Type*} [CommRing S] {e h : ℕ}

/-- Both operands of the product fit in length `2eh`. -/
theorem jetPack_natDegree_lt (he : 0 < e) (hh : 0 < h) (a : JetArray S e h) :
    (jetPack a).natDegree < 2*e*h := by
  have hn : 0 < 2*e*h := by positivity
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := 2*e*h-1) ?_) (by omega)
  intro i _
  apply (natDegree_monomial_le _).trans
  have hi := i.1.isLt
  have hj := i.2.isLt
  have hmul := Nat.mul_le_mul_right (2*e) (show i.1.val+1 ≤ h by omega)
  have hsmall := Nat.mul_le_mul_left i.1.val (Nat.sub_le (2*e) 1)
  rw [Nat.add_mul, one_mul, mul_comm h] at hmul
  omega

private theorem jetDigitSum_eq {i j : Fin h × Fin e} {t k : ℕ} (hk : k < 2*e-1) :
    (i.1.val*(2*e-1)+i.2.val + (j.1.val*(2*e-1)+j.2.val) = t*(2*e-1)+k) ↔
      i.1.val+j.1.val = t ∧ i.2.val+j.2.val = k := by
  let s := 2*e-1
  have hc : i.2.val + j.2.val < s := by dsimp [s]; have := i.2.isLt; have := j.2.isLt; omega
  change k < s at hk
  have hs : 0 < s := Nat.zero_lt_of_lt hc
  change (_*s+_+(_*s+_) = _*s+_) ↔ _
  rw [show i.1.val*s+i.2.val+(j.1.val*s+j.2.val) =
        (i.1.val+j.1.val)*s + (i.2.val+j.2.val) by ring]
  constructor
  · intro heq
    have hmod := congrArg (· % s) heq
    simp [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hk] at hmod
    rw [hmod] at heq
    exact ⟨Nat.eq_of_mul_eq_mul_right hs (Nat.add_right_cancel heq), hmod⟩
  · rintro ⟨hr, hd⟩
    rw [hr, hd]

private theorem jetBivariate_product_coeff (a b : JetArray S e h) (t k : ℕ) :
    (((jetBivariate a * jetBivariate b).coeff t).coeff k) =
      ∑ i : Fin h × Fin e, ∑ j : Fin h × Fin e,
        if i.1.val+j.1.val=t ∧ i.2.val+j.2.val=k then a i * b j else 0 := by
  simp only [jetBivariate, Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial,
    finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> simp_all [coeff_monomial]

/-- No carry can cross a row in the ordinary packed product. -/
theorem jetPack_product_coeff (a b : JetArray S e h) (t : ℕ) {k : ℕ} (hk : k < 2*e-1) :
    (jetPack a * jetPack b).coeff (t*(2*e-1)+k) =
      ((jetBivariate a * jetBivariate b).coeff t).coeff k := by
  rw [jetBivariate_product_coeff]
  simp only [jetPack, Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial,
    finsetSum_coeff, coeff_monomial, jetDigitSum_eq hk]
  rw [Finset.sum_comm]

theorem unpackJetRow_mul (a b : JetArray S e h) (t : ℕ) :
    unpackJetRow e (jetPack a * jetPack b) t = (jetBivariate a * jetBivariate b).coeff t := by
  ext k
  by_cases hk : k < 2*e-1
  · rw [unpackJetRow, ofFn_coeff_eq_val_of_lt _ hk, jetPack_product_coeff a b t hk]
  · rw [unpackJetRow, ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk), jetBivariate_product_coeff]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have := i.2.isLt
    have := j.2.isLt
    apply ite_eq_right
    omega

/-- Truncation and rowwise monic reduction of the packed product compute
multiplication in the actual jet ring. -/
theorem jetProductRows_correct (m : S[X]) (hm : m.Monic) (a b : JetArray S e h) :
    AdjoinRoot.mk (X ^ h)
      ((jetProductRows e h m (jetPack a * jetPack b)).map (AdjoinRoot.mk m)) =
      jetQuotientValue m a * jetQuotientValue m b := by
  unfold jetQuotientValue
  rw [← map_mul, ← Polynomial.map_mul, AdjoinRoot.mk_eq_mk, X_pow_dvd_iff]
  intro t ht
  rw [coeff_sub, coeff_map, coeff_map, jetProductRows, ofFn_coeff_eq_val_of_lt _ ht,
    unpackJetRow_mul]
  apply sub_eq_zero.mpr
  simpa only [AdjoinRoot.modByMonicHom_mk] using
    (AdjoinRoot.mk_leftInverse hm (AdjoinRoot.mk m ((jetBivariate a * jetBivariate b).coeff t)))

variable {R : Type*} [CommRing R]

theorem jetPack_quadraticJetArray (φ : R →+* S) (η : S) (u v : JetArray R e h) :
    jetPack (quadraticJetArray φ η u v) =
      quadraticPolynomial φ η (jetPack u) (jetPack v) := by
  simp only [jetPack, quadraticJetArray, quadraticPolynomial, Polynomial.map_sum,
    map_monomial, Finset.mul_sum, C_mul_monomial, ← Finset.sum_add_distrib, ← map_add]

theorem jetChildProduct_eq (φ : R →+* S) (η : S) (c d : R)
    (hη : η^2 = φ c + η * φ d) (he : 0 < e) (hh : 0 < h) (a₀ a₁ b₀ b₁ : JetArray R e h) :
    jetChildProduct φ η c d a₀ a₁ b₀ b₁ =
      jetPack (quadraticJetArray φ η a₀ a₁) * jetPack (quadraticJetArray φ η b₀ b₁) := by
  let n := 2*e*h
  have hn : ∀ a : JetArray R e h, ofFn n (fun i => (jetPack a).coeff i.val) = jetPack a :=
    fun a => ofFn_comp_toFn_eq_id_of_natDegree_lt (jetPack_natDegree_lt he hh a)
  ext k
  by_cases hk : k < 2*n-1
  · rw [jetChildProduct, ofFn_coeff_eq_val_of_lt _ hk, jetPack_quadraticJetArray,
      jetPack_quadraticJetArray]
    dsimp only [jetChildInput]
    have H := quadratic_openConv_coeff φ η c d hη
      (fun i : Fin n => (jetPack a₀).coeff i.val) (fun i => (jetPack a₁).coeff i.val)
      (fun i => (jetPack b₀).coeff i.val) (fun i => (jetPack b₁).coeff i.val) ⟨k, hk⟩
    dsimp only at H
    rw [hn, hn, hn, hn] at H
    exact H
  · rw [jetChildProduct, ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk)]
    symm
    apply coeff_eq_zero_of_natDegree_lt
    have ha := jetPack_natDegree_lt he hh (quadraticJetArray φ η a₀ a₁)
    have hb := jetPack_natDegree_lt he hh (quadraticJetArray φ η b₀ b₁)
    apply natDegree_mul_le.trans_lt
    dsimp [n] at hk
    omega

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetPackingCircuit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circuit for sparse packing and quadratic projections of a jet

Each packed coefficient reads at most one array cell. Fill all other positions
with zero, then form the three common projection rows for the variable-operand
convolutions.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped Classical

noncomputable section
variable {R : Type*} [CommRing R] {e h : ℕ}

private theorem jetIndex_injective : Function.Injective (jetIndex (e := e) (h := h)) := by
  intro i j hij
  let s := 2*e-1
  have hi : i.2.val < s := by have := i.2.isLt; dsimp [s]; omega
  have hj : j.2.val < s := by have := j.2.isLt; dsimp [s]; omega
  change i.1.val*s + i.2.val = j.1.val*s + j.2.val at hij
  have hmod := congrArg (· % s) hij
  simp [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
  rw [hmod] at hij
  have hmul := Nat.add_right_cancel hij
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hi) hmul)) (Fin.ext hmod)

theorem jetPackingCircuit_eval (x : (Fin h × Fin e) × Fin 2 → R)
    (k : Fin (2*e*h)) (j : Fin 2) :
    (jetPackingCircuit R e h).eval x ⟨k,j⟩ = (jetPack (fun i => x (i,j))).coeff k := by
  simp only [Circuit.eval, jetPackingCircuit, jetPack, finsetSum_coeff, coeff_monomial]
  change (if hk : ∃ i : Fin h × Fin e, jetIndex i = k.val then
      Readout.scaled 1 (Sum.inl (hk.choose, j)) else Readout.zero).eval _ =
    ∑ i : Fin h × Fin e, if jetIndex i = k.val then x (i,j) else 0
  split_ifs with hk
  · rw [Finset.sum_eq_single hk.choose]
    · simp [hk.choose_spec, Readout.eval]
    · intro b _ hb
      simp [show jetIndex b ≠ k.val from fun H => hb (jetIndex_injective (H.trans hk.choose_spec.symm))]
    · simp
  · symm
    apply Finset.sum_eq_zero
    intro b _
    simp [show jetIndex b ≠ k.val from fun H => hk ⟨b,H⟩]

/-- Starting from the two scalar entries of each jet cell, one copy of the
base-ring encoder supplies every child with exactly its required input vector. -/
theorem exists_jetChildInput_circuit (R : Type*) [CommRing R] (e h : ℕ) :
    ∃ u ≤ 2*e*h, ∃ enc : Circuit R ((Fin h × Fin e) × Fin 2) (Σ _ : Fin (2*e*h), Fin 3) u,
      ∀ x (k : Fin (2*e*h)) (j : Fin 3), enc.eval x ⟨k,j⟩ =
        jetChildInput (fun i => x (i,0)) (fun i => x (i,1)) j k := by
  obtain ⟨_, _, q, _, hq, _, heval, _⟩ :=
    exists_quadratic_convolution_circuits (0 : R) 0 (2*e*h)
  obtain ⟨u, hu, enc, henc⟩ := circuit_comp (jetPackingCircuit R e h) q
  refine ⟨u, by omega, enc, fun x k j => ?_⟩
  rw [henc, heval, jetPackingCircuit_eval, jetPackingCircuit_eval]
  rfl

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetParallel
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Independent linear circuits on the rows of a jet

The row index is a product when both coordinates in a quadratic power basis
are kept separately.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R I O : Type*} [Semiring R] {v : ℕ}

/-- Apply the same circuit on each row, with free input and output wiring. -/
theorem circuit_rows (T : Type*) [Fintype T] (p : Circuit R I O v) :
    ∃ s ≤ Fintype.card T * v, ∃ q : Circuit R (T × I) (T × O) s,
      ∀ (x : T × I → R) (t : T) (o : O),
        q.eval x (t, o) = p.eval (fun i => x (t, i)) o := by
  obtain ⟨s, hs, q, hq⟩ := circuit_family (fun _ : T => p)
  refine ⟨s, by simpa using hs,
    q.rewire (fun j => (1, (j.1, j.2))) (fun j => (1, ⟨j.1, j.2⟩)), ?_⟩
  intro x t o
  simp [Circuit.eval_rewire, hq, Function.comp_def]

/-- A row circuit on both base coordinates of a height-`h` jet takes at most
`2hv` gates. -/
theorem circuit_quadratic_rows (h : ℕ) (p : Circuit R I O v) :
    ∃ s ≤ 2*h*v, ∃ q : Circuit R ((Fin 2 × Fin h) × I) ((Fin 2 × Fin h) × O) s,
      ∀ (x : (Fin 2 × Fin h) × I → R) (b : Fin 2) (t : Fin h) (o : O),
        q.eval x ((b, t), o) = p.eval (fun i => x ((b, t), i)) o := by
  obtain ⟨s, hs, q, hq⟩ := circuit_rows (Fin 2 × Fin h) p
  exact ⟨s, by simpa using hs, q, fun x b t => hq x (b, t)⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CircuitRingCombine
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Combining two integral circuit outputs

The program first computes both circuits on their shared inputs. Each output then
uses at most one extra binary gate to combine the two available readouts. This
construction also works over arbitrary semirings.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R I O : Type*} [Semiring R]

private theorem combineReadouts {r : ℕ} (p : Program R I r) (t : Finset O)
    (f g : O → (I → R) → R) (hf : ∀ o, Available p (f o)) (hg : ∀ o, Available p (g o))
    (a b : R) :
    ∃ n ≤ r + t.card, ∃ q : Program R I n, (∀ h, Available p h → Available q h) ∧
      ∀ o ∈ t, Available q (fun x => a * f o x + b * g o x) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨r, by simp, p, fun _ h => h, by simp⟩
  | @insert o t ho ih =>
    obtain ⟨n, hn, q, hq, ht⟩ := ih
    obtain ⟨m, hm, q', hq', hnew⟩ := available_combine q a b (hq _ (hf o)) (hq _ (hg o))
    refine ⟨m, ?_, q', fun _ h => hq' _ (hq _ h), fun i hi => ?_⟩
    · rw [Finset.card_insert_of_notMem ho]
      omega
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hnew
      · exact hq' _ (ht i hi)

/-- Taking a pointwise linear combination requires at most one additional gate
per output. There are no constraints on the two scalars or on the inputs. -/
theorem circuit_sumPair (I O : Type*) [Fintype O] (a b : R) {s t : ℕ}
    (p : Circuit R I O s) (q : Circuit R I O t) :
    ∃ u ≤ s + t + Fintype.card O, ∃ z : Circuit R I O u, ∀ x o,
      z.eval x o = a * p.eval x o + b * q.eval x o := by
  obtain ⟨n, hn, r, hr⟩ := circuit_fanout p q
  have hp (o : O) : Available r.program (fun x => p.eval x o) :=
    ⟨r.output (.inl o), fun x => congrFun (hr x) (.inl o)⟩
  have hq (o : O) : Available r.program (fun x => q.eval x o) :=
    ⟨r.output (.inr o), fun x => congrFun (hr x) (.inr o)⟩
  obtain ⟨u, hu, z, _, hz⟩ := combineReadouts r.program Finset.univ _ _ hp hq a b
  choose out hout using fun o => hz o (Finset.mem_univ o)
  exact ⟨u, hu.trans (Nat.add_le_add_right hn _), ⟨z, out⟩, fun x o => hout o x⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_RingFixedConvolution
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.openConvBilinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-operand products over the coefficient rings of integral descent

Specialize the right operand of a formal circuit and differentiate in the
left-input direction. All coefficients of the resulting linear circuit
belong to the same ring as the fixed operand. In particular this construction
preserves the denominator restrictions on the prime lists.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- A formal product circuit of cost `c` provides a shared linear circuit of
cost at most `c` for convolution with a vector over any target ring. -/
theorem ComputesConvolution.circuit_fixed {R K : Type*} [CommRing R] [CommRing K] {n r : ℕ}
    {P : MatrixMultiplication.Arithmetic.Program R (Fin n ⊕ Fin n) r}
    {out : Fin (2*n-1) → Fin r} (hP : ComputesConvolution P out) (φ : R →+* K)
    (y : Fin n → K) :
    ∃ s ≤ P.cost, ∃ q : Circuit K (Fin n) (Fin (2*n-1)) s,
      ∀ x k, q.eval x k = openConv K n x y k := by
  classical
  let lift : Circuit K (Fin n) (Fin n ⊕ Fin n) 0 :=
    ⟨.nil, Sum.elim (fun i => .scaled 1 (.inl i)) (fun _ => .zero)⟩
  have hl (x : Fin n → K) : lift.eval x = Sum.elim x (fun _ => 0) := by
    funext i
    cases i <;> simp [lift, Circuit.eval, Readout.eval]
  obtain ⟨s, hs, q, hq⟩ := exists_circuit_jacobian φ (Sum.elim (fun _ => 0) y) P out
  obtain ⟨s', hs', q', hq'⟩ := circuit_comp lift q
  refine ⟨s', (by simpa using hs' : s' ≤ s).trans hs, q', ?_⟩
  intro x k
  rw [hq', hl, hq, hP, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero,
    derivativeRow_convolution_left, openConv]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Finset.mul_sum]
  simp [mul_ite]

/-- In particular, the length-`n` recursive cost over the integers also
pays for a product with fixed data from any commutative coefficient ring. -/
theorem exists_fixed_convolution_circuit {K : Type*} [CommRing K] (n : ℕ) (y : Fin n → K) :
    ∃ s ≤ integralConvolutionCost n, ∃ q : Circuit K (Fin n) (Fin (2*n-1)) s,
      ∀ x k, q.eval x k = openConv K n x y k := by
  obtain ⟨_, _, _, hp, hc⟩ := integralConvolutionCost_attained n
  rw [← hc]
  exact hp.circuit_fixed (Int.castRingHom K) y

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetReduction_ConvolutionJetReductionCircuit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circuit size for fixed monic reduction in the jet product

The two truncated convolutions specialize integral convolution circuits at
fixed operands. Taking a half and reversing its order use only free readouts.
Each output coefficient then needs one subtraction.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace JetReduction

open Polynomial
open scoped Classical PowerSeries

noncomputable section
variable {R : Type*} [CommRing R] {e : ℕ}

private theorem readWires_eval {I O : Type*} (idx : O → I) (x : I → R) (i : O) :
    (readWires idx).eval x i = x (idx i) := by
  simp [readWires, Circuit.eval, Readout.eval]

private theorem low_coeff (p : R[X]) (i : Fin e) : (low e p).coeff i.val = p.coeff i.val := by
  simp [low, PowerSeries.coeff_trunc, i.isLt]

/-- Truncate a fixed-operand convolution to its first `e` output coefficients. -/
theorem exists_low_product_circuit {b : R[X]} (hb : b.natDegree < e) :
    ∃ s ≤ integralConvolutionCost e, ∃ q : Circuit R (Fin e) (Fin e) s,
      ∀ (a : R[X]), a.natDegree < e →
        q.eval (toFn e a) = toFn e (low e (b * a)) := by
  obtain ⟨s, hs, c, hc⟩ := exists_fixed_convolution_circuit e (toFn e b)
  let idx (i : Fin e) : Fin (2*e-1) := ⟨i.val, by have := i.isLt; omega⟩
  refine ⟨s, hs, ⟨c.program, fun i => c.output (idx i)⟩, fun a ha => ?_⟩
  funext i
  change c.eval (toFn e a) (idx i) = (low e (b * a)).coeff i.val
  rw [hc, ← ofFn_mul_coeff_openConv, ofFn_comp_toFn_eq_id_of_natDegree_lt ha,
    ofFn_comp_toFn_eq_id_of_natDegree_lt hb, low_coeff, mul_comm]

/-- A monic degree-`e` modulus reduces a length-`2e` dividend with at most two
length-`e` fixed-convolution circuits and `e` binary subtraction gates. -/
theorem exists_modByMonic_circuit (he : 0 < e) {m : R[X]} (hm : m.Monic)
    (hd : m.natDegree = e) :
    ∃ s ≤ 2 * integralConvolutionCost e + e, ∃ c : Circuit R (Fin (2*e)) (Fin e) s,
      ∀ x, c.eval x = toFn e (ofFn (2*e) x %ₘ m) := by
  let hi (i : Fin e) : Fin (2*e) := ⟨e + (e-1) - i.val, by omega⟩
  let lo (i : Fin e) : Fin (2*e) := ⟨i.val, by have := i.isLt; omega⟩
  obtain ⟨s, hs, f, hf⟩ := exists_low_product_circuit (natDegree_reciprocal_lt he m)
  let fRev : Circuit R (Fin e) (Fin e) s := ⟨f.program, fun i => f.output i.rev⟩
  obtain ⟨t, ht, q, hq⟩ := circuit_comp (readWires hi) fRev
  have hq' (p : R[X]) : q.eval (toFn (2*e) p) = toFn e (quotient e m p) := by
    have hhi : (readWires hi).eval (toFn (2*e) p) = toFn e (highRev e p) := by
      funext i
      rw [readWires_eval]
      change p.coeff (e + (e-1) - i.val) = (low e (p.reflect (e + (e-1)))).coeff i.val
      rw [low_coeff, coeff_reflect, revAt_le (by have := i.isLt; omega)]
    rw [hq, hhi]
    funext i
    change f.eval (toFn e (highRev e p)) i.rev = (quotient e m p).coeff i.val
    rw [hf (highRev e p) (natDegree_low_lt he _), quotient, coeff_reflect,
      revAt_le (by have := i.isLt; omega)]
    change Polynomial.coeff _ (e - (i.val + 1)) = Polynomial.coeff _ (e - 1 - i.val)
    congr 1
    omega
  obtain ⟨u, hu, g, hg⟩ := exists_low_product_circuit (natDegree_low_lt he m)
  obtain ⟨v, hv, correction, hc⟩ := circuit_comp q g
  obtain ⟨r, hr, c, H⟩ := circuit_sumPair _ (Fin e) (1 : R) (-1) (readWires lo) correction
  refine ⟨r, ?_, c, fun x => ?_⟩
  · simp only [Fintype.card_fin] at hr
    omega
  · let p := ofFn (2*e) x
    have hp : p.natDegree < 2*e := ofFn_natDegree_lt (by omega) x
    have hx : toFn (2*e) p = x := toFn_comp_ofFn_eq_id _ _
    rw [← reduce_eq_modByMonic he hm hd p hp]
    funext i
    rw [H, ← hx, hc, hq', hg _ (operand_degrees he m p).2.2.2, readWires_eval]
    change 1 * p.coeff i.val + (-1) * _ = (reduce e m p).coeff i.val
    rw [reduce, coeff_sub, low_coeff]
    simp [toFn, sub_eq_add_neg]

/-- For a modulus defined over the base ring, reduce the two polynomial
coordinates before combining them in the quadratic algebra. -/
theorem quadraticPolynomial_modByMonic {S : Type*} [CommRing S] (φ : R →+* S) (η : S)
    {m : R[X]} (hm : m.Monic) (u v : R[X]) :
    quadraticPolynomial φ η u v %ₘ m.map φ =
      quadraticPolynomial φ η (u %ₘ m) (v %ₘ m) := by
  simp only [quadraticPolynomial, ← smul_eq_C_mul, add_modByMonic, smul_modByMonic,
    map_modByMonic φ hm]

end
end JetReduction

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetReadout
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the reduced rows of a packed jet product

Each row has `2e-1` packed coefficients. Append a zero coefficient before
running the two length-`2e` monic-reduction inputs for its quadratic
coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped Classical
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {e h : ℕ}

theorem ofFn_jetScalarRow (p : Fin (2*(2*e*h)-1) → R) (t : Fin h) :
    ofFn (2*e) (jetScalarRow p t) = unpackJetRow e (ofFn _ p) t.val := by
  ext k
  by_cases hk : k < 2*e-1
  · have hk' : k < 2*e := by omega
    rw [ofFn_coeff_eq_val_of_lt _ hk', unpackJetRow, ofFn_coeff_eq_val_of_lt _ hk]
    simp only [jetScalarRow, jetRowSource, hk, dite_true]
    exact (ofFn_coeff_eq_val_of_lt p (jetRowIndex_lt t hk)).symm
  · rw [unpackJetRow, ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk)]
    by_cases hk' : k < 2*e
    · rw [ofFn_coeff_eq_val_of_lt _ hk']
      simp [jetScalarRow, jetRowSource, hk]
    · exact ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk')

private theorem unpackJetRow_quadratic (φ : R →+* S) (η : S) (u v : R[X]) (t : ℕ) :
    unpackJetRow e (quadraticPolynomial φ η u v) t =
      quadraticPolynomial φ η (unpackJetRow e u t) (unpackJetRow e v t) := by
  ext k
  rw [quadraticPolynomial_coeff]
  unfold unpackJetRow
  by_cases hk : k < 2*e-1
  · simp [hk, quadraticPolynomial_coeff]
  · simp [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk)]

/-- Reducing both base-ring coordinates and decoding them gives the row of
the quadratic product reduced by the scalar extension of the modulus. -/
theorem jetReducedRow_decode (φ : R →+* S) (η : S) {m : R[X]} (hm : m.Monic)
    (p₀ p₁ : Fin (2*(2*e*h)-1) → R) (t : Fin h) :
    quadraticPolynomial φ η (ofFn (2*e) (jetScalarRow p₀ t) %ₘ m)
      (ofFn (2*e) (jetScalarRow p₁ t) %ₘ m) =
    unpackJetRow e (quadraticPolynomial φ η (ofFn _ p₀) (ofFn _ p₁)) t.val %ₘ m.map φ := by
  rw [ofFn_jetScalarRow, ofFn_jetScalarRow, unpackJetRow_quadratic,
    JetReduction.quadraticPolynomial_modByMonic φ η hm]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Three open convolutions for multiplication in a cyclotomic jet ring

The common input circuit packs the two quadratic coordinates. The output
circuit decodes their base-ring product, reads the first jet rows, and reduces
each coordinate row by a fixed monic modulus. All linear gate coefficients
belong to the base ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped Classical

noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S] {e h : ℕ}

private theorem paddedRowCircuit_eval (x : (Σ _ : Fin (2*(2*e*h)-1), Fin 2) → R)
    (q : Fin 2) (t : Fin h) (i : Fin (2*e)) :
    (paddedRowCircuit R e h).eval x ((q,t),i) = jetScalarRow (fun k => x ⟨k,q⟩) t i := by
  cases hk : jetRowSource e h t i <;>
    simp [paddedRowCircuit, Circuit.eval, Readout.eval, jetScalarRow, hk]

/-- The output circuit uses three linear recombination gates at every packed
output and two fixed length-`e` convolutions per base coordinate per row. -/
theorem exists_jetOutput_circuit (c d : R) {m : R[X]} (he : 0 < e)
    (hm : m.Monic) (hd : m.natDegree = e) (h : ℕ) :
    ∃ v ≤ 3*(2*(2*e*h)-1) + 2*h*(2*integralConvolutionCost e+e),
      ∃ dec : Circuit R (Σ _ : Fin (2*(2*e*h)-1), Fin 3) ((Fin 2 × Fin h) × Fin e) v,
        ∀ p i, dec.eval p i = jetOutputCoordinate m c d p i := by
  obtain ⟨_, u, _, decode, _, hu, _, hu'⟩ := exists_quadratic_convolution_circuits c d (2*e*h)
  obtain ⟨v, hv, reduce, hv'⟩ := JetReduction.exists_modByMonic_circuit he hm hd
  obtain ⟨w, hw, rows, hw'⟩ := circuit_quadratic_rows h reduce
  obtain ⟨s, hs, raw, hs'⟩ := circuit_comp decode (paddedRowCircuit R e h)
  obtain ⟨z, hz, out, hout⟩ := circuit_comp raw rows
  refine ⟨z, ?_, out, ?_⟩
  · have := Nat.mul_le_mul_left (2*h) hv
    omega
  · intro p ⟨⟨q,t⟩,i⟩
    rw [hout, hw']
    have H : (fun j => raw.eval p ((q,t),j)) = jetScalarRow (jetDecodeCoordinate c d p q) t := by
      funext j
      rw [hs', paddedRowCircuit_eval]
      congr 1
      funext k
      exact hu' p k q
    rw [H, hv']
    rfl

private theorem quadraticPolynomial_ofFn (φ : R →+* S) (η : S) {n : ℕ} (u v : Fin n → R) :
    quadraticPolynomial φ η (ofFn n u) (ofFn n v) = ofFn n (fun i => φ (u i) + η * φ (v i)) := by
  ext k
  rw [quadraticPolynomial_coeff]
  by_cases hk : k < n
  · simp only [ofFn_coeff_eq_val_of_lt _ hk]
  · simp only [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk), map_zero, mul_zero, add_zero]

/-- Reading and reducing both decoded coordinates computes their reduction in
the quadratic coefficient order. -/
theorem jetOutputCoordinate_value (φ : R →+* S) (η : S) {m : R[X]} (c d : R) (he : 0 < e)
    (hm : m.Monic) (hd : m.natDegree = e) (p : (Σ _ : Fin (2*(2*e*h)-1), Fin 3) → R) :
    jetOutputValue φ η m (jetOutputCoordinate m c d p) = AdjoinRoot.mk (X ^ h)
      ((jetProductRows e h (m.map φ)
        (quadraticPolynomial φ η (ofFn _ (jetDecodeCoordinate c d p 0))
          (ofFn _ (jetDecodeCoordinate c d p 1)))).map (AdjoinRoot.mk (m.map φ))) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have hz : m = 0 := Subsingleton.elim _ _
    simp [hz] at hd
    omega
  have hm1 : m ≠ 1 := by rintro rfl; simp at hd; omega
  unfold jetOutputValue jetProductRows
  apply congrArg (fun f : Polynomial S[X] => AdjoinRoot.mk ((X : (AdjoinRoot (m.map φ))[X]) ^ h)
    (f.map (AdjoinRoot.mk (m.map φ))))
  apply congrArg (ofFn h)
  funext t
  let row (q : Fin 2) := ofFn (2*e) (jetScalarRow (jetDecodeCoordinate c d p q) t)
  have H (q : Fin 2) : ofFn e (fun i => jetOutputCoordinate m c d p ((q,t),i)) = row q %ₘ m :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (p := row q %ₘ m)
      ((natDegree_modByMonic_lt (row q) hm hm1).trans_eq hd)
  rw [H, H]
  exact jetReducedRow_decode φ η hm _ _ t

/-- One list of three convolution gates, with the same encoder applied to each
operand, suffices for multiplication over a monic base-defined coefficient
modulus. The bounds count binary gates in the two surrounding linear circuits. -/
theorem exists_jetProduct_circuits (φ : R →+* S) (η : S) (c d : R)
    (hη : η^2 = φ c + η*φ d) (he : 0 < e) (hh : 0 < h) {m : R[X]}
    (hm : m.Monic) (hd : m.natDegree = e) :
    ∃ (u v : ℕ) (enc : Circuit R ((Fin h × Fin e) × Fin 2) (Σ _ : Fin (2*e*h), Fin 3) u)
      (dec : Circuit R (Σ _ : Fin (2*(2*e*h)-1), Fin 3) ((Fin 2 × Fin h) × Fin e) v),
      u ≤ 2*e*h ∧ v ≤ 3*(2*(2*e*h)-1) + 2*h*(2*integralConvolutionCost e+e) ∧
      ∀ x y, let z := fun k : Σ _ : Fin (2*(2*e*h)-1), Fin 3 =>
        openConv R (2*e*h) (fun i => enc.eval x ⟨i,k.2⟩) (fun i => enc.eval y ⟨i,k.2⟩) k.1
      jetOutputValue φ η m (dec.eval z) =
        jetQuotientValue (m.map φ) (quadraticJetArray φ η (fun i => x (i,0)) (fun i => x (i,1))) *
        jetQuotientValue (m.map φ) (quadraticJetArray φ η (fun i => y (i,0)) (fun i => y (i,1))) := by
  obtain ⟨u, hu, enc, henc⟩ := exists_jetChildInput_circuit R e h
  obtain ⟨v, hv, dec, hdec⟩ := exists_jetOutput_circuit c d he hm hd h
  refine ⟨u, v, enc, dec, hu, hv, fun x y => ?_⟩
  dsimp only
  simp_rw [henc]
  let p := fun k : Σ _ : Fin (2*(2*e*h)-1), Fin 3 =>
    openConv R (2*e*h) (jetChildInput (fun i => x (i,0)) (fun i => x (i,1)) k.2)
      (jetChildInput (fun i => y (i,0)) (fun i => y (i,1)) k.2) k.1
  change jetOutputValue φ η m (dec.eval p) = _
  rw [show dec.eval p = jetOutputCoordinate m c d p from funext (hdec p),
    jetOutputCoordinate_value φ η c d he hm hd, quadraticPolynomial_ofFn]
  change AdjoinRoot.mk _ ((jetProductRows e h _ (jetChildProduct φ η c d _ _ _ _)).map _) = _
  rw [jetChildProduct_eq φ η c d hη he hh]
  exact jetProductRows_correct _ (hm.map φ) _ _

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetCircuitDescent
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restricting a linear circuit to two scalar coordinates

A multiplication by a fixed quadratic scalar uses two binary gates. Thus an
original binary gate uses at most six base-ring gates. A scaled output may
need two more gates even though scaling on an output is free in the original
circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace QuadraticDescent

variable {R S I J O : Type*} [CommRing R] [CommRing S]
variable (φ : R →+* S) (η : S)

private theorem Represented.keep {m n : ℕ} {p : Program R J m} {q : Program R J n}
    {f : (J → R) → S} (h : Represented φ η p f) (hk : Keeps p q) : Represented φ η q f := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  exact ⟨u,v,hk _ hu,hk _ hv,he⟩

private theorem scale {c d : R} (hη : η^2 = φ c + η*φ d)
    (coords : ∀ s, ∃ a b : R, φ a + η*φ b = s) {n : ℕ} (p : Program R J n)
    (s : S) {f : (J → R) → S} (hf : Represented φ η p f) :
    ∃ m ≤ n+2, ∃ q : Program R J m, Keeps p q ∧ Represented φ η q (fun x => s * f x) := by
  obtain ⟨a,b,rfl⟩ := coords s
  obtain ⟨u,v,hu,hv,he⟩ := hf
  obtain ⟨m,hm,q,hk,h₀⟩ := available_combine p a (c*b) hu hv
  obtain ⟨l,hl,r,hk',h₁⟩ := available_combine q b (a+d*b) (hk _ hu) (hk _ hv)
  refine ⟨l, by omega, r, fun _ h => hk' _ (hk _ h), _, _, hk' _ h₀, h₁, fun x => ?_⟩
  dsimp only
  rw [← he x]
  simp only [map_add, map_mul]
  linear_combination -(φ b * φ (v x)) * hη

private theorem add {n : ℕ} (p : Program R J n) {f g : (J → R) → S}
    (hf : Represented φ η p f) (hg : Represented φ η p g) :
    ∃ m ≤ n+2, ∃ q : Program R J m, Keeps p q ∧ Represented φ η q (fun x => f x + g x) := by
  obtain ⟨u,v,hu,hv,he⟩ := hf
  obtain ⟨w,z,hw,hz,he'⟩ := hg
  obtain ⟨m,hm,q,hk,h₀⟩ := available_combine p 1 1 hu hw
  obtain ⟨l,hl,r,hk',h₁⟩ := available_combine q 1 1 (hk _ hv) (hk _ hz)
  refine ⟨l, by omega, r, fun _ h => hk' _ (hk _ h), _, _, hk' _ h₀, h₁, fun x => ?_⟩
  dsimp only
  rw [← he x, ← he' x]
  simp only [one_mul, map_add]
  ring

private theorem simulate {c d : R} (hη : η^2 = φ c + η*φ d)
    (coords : ∀ s, ∃ a b : R, φ a + η*φ b = s) {t : ℕ} (p : Program S I t) :
    ∃ m ≤ 6*t, ∃ q : Program R (I × Fin 2) m, ∀ w : I ⊕ Fin t,
      Represented φ η q (fun x => Sum.elim (decode φ η x) (p.value (decode φ η x)) w) := by
  induction p with
  | nil =>
    refine ⟨0, by simp, .nil, ?_⟩
    rintro (i | j)
    · refine ⟨(fun x => x (i,0)), (fun x => x (i,1)), ?_, ?_, fun x => rfl⟩
      · exact ⟨.scaled 1 (.inl (i,0)), fun x => by simp [Readout.eval]⟩
      · exact ⟨.scaled 1 (.inl (i,1)), fun x => by simp [Readout.eval]⟩
    · exact j.elim0
  | step p g ih =>
    obtain ⟨m,hm,q,hq⟩ := ih
    obtain ⟨l,hl,r,hk,hr⟩ := scale φ η hη coords q g.leftCoeff (hq g.left)
    obtain ⟨s,hs,z,hk',hz⟩ := scale φ η hη coords r g.rightCoeff
      ((hq g.right).keep φ η hk)
    obtain ⟨n,hn,out,hk'',hav⟩ := add φ η z (hr.keep φ η hk') hz
    have keep {f} (H : Represented φ η q f) : Represented φ η out f :=
      H.keep φ η (fun _ hh => hk'' _ (hk' _ (hk _ hh)))
    refine ⟨n, by omega, out, ?_⟩
    rintro (i | j)
    · exact keep (hq (.inl i))
    · exact Fin.cases hav (fun j => keep (hq (.inr j))) j

private theorem simulateOutputs {c d : R} (hη : η^2 = φ c + η*φ d)
    (coords : ∀ s, ∃ a b : R, φ a + η*φ b = s) {m t : ℕ} (p : Circuit S I O t)
    (q : Program R (I × Fin 2) m) (hq : ∀ w : I ⊕ Fin t,
      Represented φ η q (fun x => Sum.elim (decode φ η x) (p.program.value (decode φ η x)) w))
    (rows : Finset O) :
    ∃ n ≤ m + 2*rows.card, ∃ r : Program R (I × Fin 2) n, Keeps q r ∧
      ∀ o ∈ rows, Represented φ η r (fun x => p.eval (decode φ η x) o) := by
  classical
  induction rows using Finset.induction_on with
  | empty => exact ⟨m, by simp, q, fun _ h => h, by simp⟩
  | @insert o rows ho ih =>
    obtain ⟨n,hn,r,hk,hr⟩ := ih
    have step : ∃ s ≤ n+2, ∃ z : Program R (I × Fin 2) s, Keeps r z ∧
        Represented φ η z (fun x => p.eval (decode φ η x) o) := by
      unfold Circuit.eval
      cases H : p.output o with
      | zero =>
        have hz : Available r (fun _ => 0) := ⟨.zero, fun _ => rfl⟩
        exact ⟨n, by omega, r, fun _ h => h, _, _, hz, hz, fun x => by simp [Readout.eval]⟩
      | scaled a w => exact scale φ η hη coords r a ((hq w).keep φ η hk)
    obtain ⟨s,hs,z,hk',hz⟩ := step
    refine ⟨s, ?_, z, fun _ h => hk' _ (hk _ h), fun i hi => ?_⟩
    · rw [Finset.card_insert_of_notMem ho]
      omega
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hz
      · exact (hr i hi).keep φ η hk'

/-- Restriction of scalars for a binary linear circuit over a quadratic algebra.
A spanning pair suffices. Both its input and its output are represented in the
coordinates `1, η`. -/
theorem circuit [Fintype O] {c d : R} (hη : η^2 = φ c + η*φ d)
    (coords : ∀ s, ∃ a b : R, φ a + η*φ b = s) {t : ℕ} (p : Circuit S I O t) :
    ∃ n ≤ 6*t + 2*Fintype.card O, ∃ q : Circuit R (I × Fin 2) (O × Fin 2) n,
      ∀ x o, decode φ η (q.eval x) o = p.eval (decode φ η x) o := by
  obtain ⟨m,hm,r,hr⟩ := simulate φ η hη coords p.program
  obtain ⟨n,hn,q,_,hq⟩ := simulateOutputs φ η hη coords p r hr Finset.univ
  choose u v hu hv he using fun o => hq o (Finset.mem_univ o)
  choose U hU using hu
  choose V hV using hv
  refine ⟨n, by simpa using hn.trans (Nat.add_le_add_right hm _),
    ⟨q, fun o => if o.2 = 0 then U o.1 else V o.1⟩, fun x o => ?_⟩
  simpa [decode, Circuit.eval, hU, hV] using he o x

end QuadraticDescent

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionJetCyclotomic
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.openConvBilinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cyclotomic jet multiplication over the Gaussian and Eisenstein orders

The fixed modulus for each row is the image of the integral cyclotomic
polynomial `Φ_M`. Its degree is `φ(M)` over every nontrivial base ring.
The first quadratic extension is obtained by adjoining a zero of `Φ₄`
or `Φ₃`, with power basis `1, η`.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

section

open Polynomial

variable (R : Type*) [CommRing R]

/-- The Eisenstein generator satisfies `η² = -1 - η`. -/
theorem eisenstein_root_relation :
    let S := AdjoinRoot (cyclotomic 3 R)
    let η := AdjoinRoot.root (cyclotomic 3 R)
    η^2 = algebraMap R S (-1) + η * algebraMap R S (-1) := by
  dsimp only
  simp only [map_neg, map_one, mul_neg, mul_one]
  have H := AdjoinRoot.eval₂_root (cyclotomic 3 R)
  rw [cyclotomic_three] at H ⊢
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at H
  linear_combination H

variable [Nontrivial R] {M h : ℕ}

/-- The fixed three-child reduction for cyclotomic jets over the Eisenstein order. -/
theorem eisenstein_cyclotomicJet_circuits (hM : 0 < M) (hh : 0 < h) :
    CyclotomicJetCircuits R 3 M h :=
  exists_jetProduct_circuits _ _ (-1 : R) (-1) (eisenstein_root_relation R)
    (Nat.totient_pos.mpr hM) hh (cyclotomic.monic M R) (natDegree_cyclotomic M R)

end

section

open Polynomial
open scoped Classical

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {e h : ℕ}

theorem exists_jetProduct_circuits_over (φ : R →+* S) (η : S) (c d : R)
    (hη : η^2 = φ c + η*φ d) (span : ∀ s, ∃ a b : R, φ a + η*φ b = s)
    (he : 0 < e) (hh : 0 < h) {m : S[X]} (hm : m.Monic) (hd : m.natDegree = e) :
    JetCircuitsOver φ η m e h := by
  classical
  obtain ⟨u, hu, enc, henc⟩ := exists_jetChildInput_circuit R e h
  obtain ⟨_, v, _, dec, _, hv, _, hdec⟩ := exists_quadratic_convolution_circuits c d (2*e*h)
  obtain ⟨v₁,hv₁,red,hred⟩ := JetReduction.exists_modByMonic_circuit he hm hd
  obtain ⟨v₂,hv₂,restrict,hrestrict⟩ := QuadraticDescent.circuit φ η hη span red
  obtain ⟨v₃,hv₃,rows,hrows⟩ := circuit_rows (Fin h) restrict
  let pack : Circuit R (Σ _ : Fin (2*(2*e*h)-1), Fin 2) (Fin h × (Fin (2*e) × Fin 2)) 0 :=
    ⟨.nil, fun i => match jetRowSource e h i.1 i.2.1 with
      | some k => .scaled 1 (.inl ⟨k,i.2.2⟩)
      | none => .zero⟩
  obtain ⟨v₄,hv₄,pre,hpre⟩ := circuit_comp dec pack
  obtain ⟨v₅,hv₅,out,hout⟩ := circuit_comp pre rows
  let result : Circuit R _ ((Fin 2 × Fin h) × Fin e) v₅ :=
    ⟨out.program, fun i => out.output (i.1.2,(i.2,i.1.1))⟩
  refine ⟨u,v₅,enc,result,hu,?_,?_⟩
  · simp only [Fintype.card_fin] at hv₂ hv₃
    have H := Nat.mul_le_mul_left h (show v₂ ≤ 6*(2*integralConvolutionCost e+e)+2*e by omega)
    omega
  · intro x y
    dsimp only
    let z := fun k : Σ _ : Fin (2*(2*e*h)-1), Fin 3 =>
      openConv R (2*e*h) (fun i => enc.eval x ⟨i,k.2⟩) (fun i => enc.eval y ⟨i,k.2⟩) k.1
    let zS := fun k : Fin (2*(2*e*h)-1) =>
      φ (jetDecodeCoordinate c d z 0 k) + η * φ (jetDecodeCoordinate c d z 1 k)
    have Hpre (t : Fin h) :
        QuadraticDescent.decode φ η (fun j => pre.eval z (t,j)) = jetScalarRow zS t := by
      funext j
      simp only [QuadraticDescent.decode, hpre]
      cases H : jetRowSource e h t j with
      | none => simp [pack, Circuit.eval, H, jetScalarRow, Readout.eval]
      | some k =>
        change φ ((pack.eval (dec.eval z)) (t,j,0)) + η * φ ((pack.eval (dec.eval z)) (t,j,1)) = _
        have hpack (i : Fin 2) : pack.eval (dec.eval z) (t,j,i) = dec.eval z ⟨k,i⟩ := by
          simp [pack, Circuit.eval, Readout.eval, H]
        simp only [hpack, hdec, jetScalarRow, H, zS, jetDecodeCoordinate]
    have Hrow (t : Fin h) (i : Fin e) :
        φ (result.eval z ((0,t),i)) + η * φ (result.eval z ((1,t),i)) =
          (ofFn (2*e) (jetScalarRow zS t) %ₘ m).coeff i := by
      change φ (out.eval z (t,i,0)) + η * φ (out.eval z (t,i,1)) = _
      simp only [hout, hrows]
      change QuadraticDescent.decode φ η (restrict.eval (fun j => pre.eval z (t,j))) i = _
      rw [hrestrict, Hpre, hred]
      rfl
    have Hz : ofFn _ zS = jetChildProduct φ η c d (fun i => x (i,0)) (fun i => x (i,1))
        (fun i => y (i,0)) (fun i => y (i,1)) := by
      unfold jetChildProduct
      apply congrArg
      funext k
      simp [zS, jetDecodeCoordinate, z, henc]
    change jetOutputValueOver φ η m (result.eval z) = _
    calc
      _ = AdjoinRoot.mk (X ^ h) ((jetProductRows e h m (ofFn _ zS)).map (AdjoinRoot.mk m)) := by
        rcases subsingleton_or_nontrivial S with hS | hS
        · have hm0 : m = 0 := Subsingleton.elim _ _
          simp [hm0] at hd
          omega
        have hm1 : m ≠ 1 := by rintro rfl; simp at hd; omega
        unfold jetOutputValueOver jetProductRows
        congr 2
        congr 1
        funext t
        simp only [Hrow, ← ofFn_jetScalarRow]
        exact ofFn_comp_toFn_eq_id_of_natDegree_lt ((natDegree_modByMonic_lt _ hm hm1).trans_eq hd)
      _ = _ := by rw [Hz, jetChildProduct_eq φ η c d hη he hh]; exact jetProductRows_correct m hm _ _

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Power-basis coordinates of a quadratic jet block

The decoder orders the quadratic, jet, and coefficient indices differently from the
encoder. Both orders represent the same power basis in the iterated monic quotient.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped Classical

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {e h : ℕ}

/-- Reindexing the coordinates of a decoded block gives its ordinary jet array. -/
theorem jetOutputValueOver_eq_jetQuotientValue (φ : R →+* S) (η : S) (m : S[X])
    (y : (Fin 2 × Fin h) × Fin e → R) :
    jetOutputValueOver φ η m y = jetQuotientValue m (quadraticJetArray φ η
      (fun i => y ((0,i.1),i.2)) (fun i => y ((1,i.1),i.2))) := by
  rw [jetQuotientValue, jetBivariate_eq_ofFn]
  rfl

/-- The scalar coordinates in a quadratic monic quotient are precisely the coefficients of
`1` and the root. This applies to both quadratic cyclotomic orders. -/
theorem quadratic_root_coordinates_bijective {m : R[X]} (hm : m.Monic) (hd : m.natDegree = 2) :
    Function.Bijective (fun u : Fin 2 → R =>
      algebraMap R (AdjoinRoot m) (u 0) + AdjoinRoot.root m * algebraMap R _ (u 1)) := by
  have H := mk_ofFn_bijective hm hd
  convert H using 1
  all_goals try with_reducible_and_instances rfl
  funext u
  rw [ofFn_eq_sum_monomial, Fin.sum_univ_two]
  change _ = AdjoinRoot.mk m (monomial 0 (u 0) + monomial 1 (u 1))
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, pow_zero, mul_one, pow_one,
    map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.mk_C, mul_comm]
  rfl

/-- Equality of block values determines every base-ring output coordinate, and every jet
element admits those coordinates. -/
theorem jetOutputValueOver_bijective (φ : R →+* S) (η : S)
    (basis : Function.Bijective (fun u : Fin 2 → R => φ (u 0) + η * φ (u 1)))
    {m : S[X]} (hm : m.Monic) (hd : m.natDegree = e) (he : 0 < e) :
    Function.Bijective (jetOutputValueOver (e := e) (h := h) φ η m) := by
  have jets := jetQuotientValue_bijective (h := h) hm hd he
  constructor
  · intro a b hab
    simp only [jetOutputValueOver_eq_jetQuotientValue] at hab
    have H := jets.injective hab
    funext ⟨⟨q,t⟩,i⟩
    exact congrFun (basis.injective (a₁ := fun j => a ((j,t),i))
      (a₂ := fun j => b ((j,t),i)) (congrFun H (t,i))) q
  · intro z
    obtain ⟨a,ha⟩ := jets.surjective z
    choose c hc using fun i => basis.surjective (a i)
    refine ⟨fun i => c (i.1.2,i.2) i.1.1, ?_⟩
    rw [jetOutputValueOver_eq_jetQuotientValue, ← ha]
    exact congrArg (jetQuotientValue m) (funext hc)

/-- The base-defined modulus decoder agrees with the decoder for a modulus over the
quadratic order after coefficient extension. -/
theorem jetOutputValue_eq_over (φ : R →+* S) (η : S) (m : R[X])
    (y : (Fin 2 × Fin h) × Fin e → R) :
    jetOutputValue φ η m y = jetOutputValueOver φ η (m.map φ) y := by
  unfold jetOutputValue jetOutputValueOver
  congr 2
  congr 1
  funext t
  ext k
  rw [quadraticPolynomial_coeff]
  by_cases hk : k < e
  · simp only [ofFn_coeff_eq_val_of_lt _ hk]
  · simp only [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk), map_zero, mul_zero, add_zero]

/-- Base-defined cyclotomic blocks satisfy the uniform block-circuit interface. -/
theorem CyclotomicJetCircuits.toOver {k M h : ℕ} (H : CyclotomicJetCircuits R k M h) :
    let φ := algebraMap R (AdjoinRoot (cyclotomic k R))
    JetCircuitsOver φ (AdjoinRoot.root (cyclotomic k R)) ((cyclotomic M R).map φ) M.totient h := by
  obtain ⟨u,v,enc,dec,hu,hv,Hprod⟩ := H
  refine ⟨u,v,enc,dec,hu,?_,?_⟩
  · apply hv.trans
    apply Nat.add_le_add_left
    rw [Nat.mul_assoc, Nat.mul_left_comm]
    exact Nat.mul_le_mul_left h (by omega)
  · intro x y
    simpa only [jetOutputValue_eq_over] using Hprod x y

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FixedJetCircuit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.openConvBilinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scaling a jet by an arbitrary prescribed jet

The three base-ring products become fixed-operand convolution circuits when one
jet is prescribed. The coordinate order is the same at both ends so successive
scalings and synchronized transform stages can use these circuits directly.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S} {η : S}
  {m : S[X]} {e h : ℕ}

/-- A fixed multiplier on a degree-`e`, height-`h` jet, including the monic
reductions in both coordinates of the quadratic coefficient order. -/
theorem JetCircuitsOver.fixedMultiplier (jets : JetCircuitsOver φ η m e h)
    (basis : Function.Bijective (fun u : Fin 2 → R => φ (u 0) + η * φ (u 1)))
    (hm : m.Monic) (hd : m.natDegree = e) (he : 0 < e) (z : JetQuotient m h) :
    ∃ s ≤ 2*e*h + 3*integralConvolutionCost (2*e*h) + 3*(2*(2*e*h)-1) +
        h*(6*(2*integralConvolutionCost e+e)+2*e),
      ∃ p : Circuit R ((Fin 2 × Fin h) × Fin e) ((Fin 2 × Fin h) × Fin e) s,
        ∀ x, jetOutputValueOver φ η m (p.eval x) = z * jetOutputValueOver φ η m x := by
  obtain ⟨u,v,enc,dec,hu,hv,hprod⟩ := jets
  obtain ⟨y, hy⟩ := (jetOutputValueOver_bijective (h := h) φ η basis hm hd he).surjective z
  let arr (x : (Fin 2 × Fin h) × Fin e → R) (i : (Fin h × Fin e) × Fin 2) :=
    x ((i.2,i.1.1),i.1.2)
  have hval (x : (Fin 2 × Fin h) × Fin e → R) :
      jetQuotientValue m (quadraticJetArray φ η (fun i => arr x (i,0)) (fun i => arr x (i,1))) =
        jetOutputValueOver φ η m x := (jetOutputValueOver_eq_jetQuotientValue φ η m x).symm
  choose t ht child hchild using fun j : Fin 3 =>
    exists_fixed_convolution_circuit (2*e*h) (fun i => enc.eval (arr y) ⟨i,j⟩)
  obtain ⟨s, hs, fam, hfam⟩ := circuit_family child
  let L := enc.rewire (fun i => (1, ((i.2,i.1.1),i.1.2))) (fun i => (1,i))
  let F := fam.rewire (fun i => (1, (⟨i.2,i.1⟩ : Σ _ : Fin (2*e*h), Fin 3)))
    (fun o : Σ _ : Fin (2*(2*e*h)-1), Fin 3 => (1, ⟨o.2,o.1⟩))
  obtain ⟨s₁, hs₁, q, hq⟩ := circuit_comp L F
  obtain ⟨s₂, hs₂, r, hr⟩ := circuit_comp q dec
  have hsum : (∑ j : Fin 3, t j) ≤ 3*integralConvolutionCost (2*e*h) :=
    (Finset.sum_le_sum fun j _ => ht j).trans_eq (by simp)
  refine ⟨s₂, by omega, r, ?_⟩
  intro x
  have hscl (k : Σ _ : Fin (2*(2*e*h)-1), Fin 3) : q.eval x k =
      openConv R (2*e*h) (fun i => enc.eval (arr x) ⟨i,k.2⟩)
        (fun i => enc.eval (arr y) ⟨i,k.2⟩) k.1 := by
    simp only [hq, F, L, Circuit.eval_rewire, one_mul, hfam, hchild, Function.comp_def, arr]
  rw [hr, show q.eval x = _ from funext hscl, hprod, hval, hval, hy, mul_comm]

/-- The charge for one prescribed jet scaling is at most forty units of
the shorter-length envelope per rectangular base coefficient. -/
theorem JetCircuitsOver.fixedMultiplier_envelope (jets : JetCircuitsOver φ η m e h)
    (basis : Function.Bijective (fun u : Fin 2 → R => φ (u 0) + η * φ (u 1)))
    (hm : m.Monic) (hd : m.natDegree = e) (he : 0 < e) (hh : 0 < h) {cutoff : ℕ}
    (hc : 2*e*h ≤ cutoff) (z : JetQuotient m h) :
    ∃ s : ℕ, (s : ℝ) ≤ 40*e*h*convolutionEnvelope cutoff ∧
      ∃ p : Circuit R ((Fin 2 × Fin h) × Fin e) ((Fin 2 × Fin h) × Fin e) s,
        ∀ x, jetOutputValueOver φ η m (p.eval x) = z * jetOutputValueOver φ η m x := by
  obtain ⟨s, hs, p, hp⟩ := jets.fixedMultiplier basis hm hd he z
  refine ⟨s, ?_, p, hp⟩
  let E := convolutionEnvelope cutoff
  have hcost (i : ℕ) (hi : 0 < i) (hci : i ≤ cutoff) : (integralConvolutionCost i : ℝ) ≤ i*E := by
    simpa only [E, mul_comm (convolutionEnvelope cutoff)] using (div_le_iff₀ (by exact_mod_cast hi : (0:ℝ) < i)).mp
      (convolutionRate_le_envelope hi hci)
  have hp : 0 < 2*e*h := by positivity
  have he' : e ≤ 2*e*h :=
    (by omega : e ≤ 2*e).trans (Nat.le_mul_of_pos_right _ hh)
  have hi := hcost _ he (he'.trans hc)
  have hj := hcost _ hp hc
  push_cast at hj
  have hone : 1 ≤ E := convolutionEnvelope_one_le (hp.trans_le hc)
  have hreal : (s:ℝ) ≤ 2*e*h + 3*integralConvolutionCost (2*e*h) + 3*(2*(2*e*h)) +
      h*(6*(2*(integralConvolutionCost e:ℝ)+e)+2*e) := by
    have hnat : s ≤ 2*e*h + 3*integralConvolutionCost (2*e*h) + 3*(2*(2*e*h)) +
        h*(6*(2*integralConvolutionCost e+e)+2*e) := by omega
    exact_mod_cast hnat
  have hmul := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α := ℝ) h)
  have hbase := mul_le_mul_of_nonneg_left hone (mul_nonneg (Nat.cast_nonneg (α := ℝ) e)
    (Nat.cast_nonneg (α := ℝ) h))
  change (s:ℝ) ≤ 40*e*h*E
  linarith only [hreal, hmul, hbase, hj]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyScale
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed jet multipliers in operand coordinate order

Both ends of each circuit use the jet degree, coefficient degree, and quadratic
coordinate order of the mixed-radix operand. The permutation costs no gates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {e h : ℕ}

private theorem jetOperandValue_eq_output (φ : R →+* S) (η : S) (m : S[X])
    (x : (Fin h × Fin e) × Fin 2 → R) :
    jetOperandValue φ η m x = jetOutputValueOver φ η m (fun i => x ((i.1.2,i.2),i.1.1)) := by
  rw [jetOutputValueOver_eq_jetQuotientValue]
  rfl

private theorem operandOrder_correct (φ : R →+* S) (η : S) (m : S[X]) (z : JetQuotient m h)
    {g : ℕ} {p : Circuit R ((Fin 2 × Fin h) × Fin e) ((Fin 2 × Fin h) × Fin e) g}
    (hp : ∀ x, jetOutputValueOver φ η m (p.eval x) = z * jetOutputValueOver φ η m x)
    (x : (Fin h × Fin e) × Fin 2 → R) :
    jetOperandValue φ η m ((operandOrder p).eval x) = z * jetOperandValue φ η m x := by
  simp only [jetOperandValue_eq_output, operandOrder, Circuit.eval_rewire, one_mul]
  exact hp _

variable {φ : R →+* S} {η : S} {m : S[X]}

/-- Under the common cutoff for the three child convolutions, each coefficient
of the rectangular array incurs at most forty times the shorter-length envelope. -/
theorem JetCircuitsOver.operandScale_envelope (jets : JetCircuitsOver φ η m e h)
    (basis : Function.Bijective (fun u : Fin 2 → R => φ (u 0) + η * φ (u 1)))
    (hm : m.Monic) (hd : m.natDegree = e) (he : 0 < e) (hh : 0 < h) {s : ℕ}
    (hc : 2*e*h ≤ s) (z : JetQuotient m h) :
    ∃ g : ℕ, (g : ℝ) ≤ 40*e*h*convolutionEnvelope s ∧
      ∃ q : Circuit R ((Fin h × Fin e) × Fin 2) ((Fin h × Fin e) × Fin 2) g,
        ∀ x, jetOperandValue φ η m (q.eval x) = z * jetOperandValue φ η m x := by
  obtain ⟨g,hg,p,hp⟩ := jets.fixedMultiplier_envelope basis hm hd he hh hc z
  exact ⟨g,hg,operandOrder p,operandOrder_correct φ η m z hp⟩

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoJetMatrixReindex
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reindexing jet circuits and discarding borrowed workspace -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Polynomial

variable {R S : Type*} [CommRing R] [CommRing S]
variable {φ : R →+* S} {η : S} {m : S[X]} {e h : ℕ} {C : ℝ}

/-- Relabel the input jet blocks and select output jet blocks at the same gate count. -/
theorem JetMatrixCircuit.reindex {I I' O O' : Type*} [Fintype I] [Fintype I']
    {A : Matrix O I (JetQuotient m h)} (hc : JetMatrixCircuit φ η m e h A C)
    (eo : O' → O) (ei : I' ≃ I) :
    JetMatrixCircuit φ η m e h (A.submatrix eo ei) C := by
  obtain ⟨g, hg, q, hq⟩ := hc
  let p := q.rewire (fun i => (1, (ei.symm i.1, i.2)))
    (fun o : O' × ((Fin h × Fin e) × Fin 2) => (1, (eo o.1, o.2)))
  refine ⟨g, hg, p, fun x => ?_⟩
  rw [submatrix_mulVec_equiv]
  have hx : jetOperandArray φ η m (fun i => x (ei.symm i.1, i.2)) =
      jetOperandArray φ η m x ∘ ei.symm := rfl
  funext o
  have heval := congrFun (hq (fun i => x (ei.symm i.1, i.2))) (eo o)
  rw [hx] at heval
  simpa only [jetOperandArray, p, Circuit.eval_rewire, one_mul, Function.comp_apply] using heval

/-- Discard an identity workspace attached to a rectangular jet action. -/
theorem JetMatrixCircuit.eliminateWorkspace {I O W : Type*} [Fintype I] [Fintype W] [DecidableEq W]
    {A : Matrix O I (JetQuotient m h)}
    (hc : JetMatrixCircuit φ η m e h (fromBlocks A 0 0 (1 : Matrix W W _)) C) :
    JetMatrixCircuit φ η m e h A C := by
  obtain ⟨g, hg, q, hq⟩ := hc
  cases isEmpty_or_nonempty I with
  | inl hI =>
    let p : Circuit R (I × ((Fin h × Fin e) × Fin 2)) (O × ((Fin h × Fin e) × Fin 2)) 0 :=
      ⟨.nil, fun _ => .zero⟩
    refine ⟨0, by simpa using (Nat.cast_nonneg g).trans hg, p, fun x => ?_⟩
    funext o
    simp [p, jetOperandArray, jetOperandValue, jetQuotientValue, jetBivariate,
      quadraticJetArray, Circuit.eval, Readout.eval, mulVec, dotProduct]
  | inr hI =>
    let pick : I ⊕ W → I := Sum.elim id (fun _ => hI.some)
    let p := q.rewire (fun i => (1, (pick i.1, i.2)))
      (fun o : O × ((Fin h × Fin e) × Fin 2) => (1, (Sum.inl o.1, o.2)))
    refine ⟨g, hg, p, fun x => ?_⟩
    have hw := hq (fun i => x (pick i.1, i.2))
    rw [fromBlocks_mulVec] at hw
    have hx : jetOperandArray φ η m (fun i => x (pick i.1, i.2)) ∘ Sum.inl =
        jetOperandArray φ η m x := rfl
    rw [hx] at hw
    funext o
    simpa only [jetOperandArray, p, Circuit.eval_rewire, one_mul, zero_mulVec,
      add_zero, Sum.elim_inl, Function.comp_apply, pick, id_eq] using congrFun hw (Sum.inl o)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionDeformation
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplication between the two jet specializations

The descent computes a product at the long jet at zero and reads it at the short jet at one.
The structure constants are products over the active axes. A binomial wrap contributes a
linear polynomial, and a simultaneous quadratic reduction contributes a second linear factor.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial
open scoped BigOperators

variable {R : Type*} [CommRing R]

theorem specialize_liftJet (a : R) (h : ℕ) (v : Jet R h) :
    specialize a h (liftJet a h v) = v := by
  change aeval _ (taylor a (taylor (-a) _)) = _
  rw [taylor_taylor, add_neg_cancel, taylor_zero, AdjoinRoot.aeval_eq]
  exact AdjoinRoot.mk_leftInverse (monic_X_pow h) v

theorem natDegree_liftJet_lt (a : R) {h : ℕ} (hh : 0 < h) (v : Jet R h) :
    (liftJet a h v).natDegree < h := by
  cases subsingleton_or_nontrivial R with
  | inl _ => simpa [Subsingleton.elim (liftJet a h v) 0] using hh
  | inr _ =>
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective v
    simp only [liftJet, LinearMap.comp_apply, natDegree_taylor, AdjoinRoot.modByMonicHom_mk]
    by_cases h0 : p %ₘ (X : R[X]) ^ h = 0
    · simpa [h0]
    · exact (natDegree_lt_iff_degree_lt h0).mpr (by
        simpa using degree_modByMonic_lt p (monic_X_pow h))

theorem liftJet_specialize (a : R) {h : ℕ} (p : R[X]) (hp : p.natDegree < h) :
    liftJet a h (specialize a h p) = p := by
  nontriviality R
  change taylor (-a) (AdjoinRoot.modByMonicHom _ (aeval _ (taylor a p))) = p
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.modByMonicHom_mk]
  rw [(modByMonic_eq_self_iff (monic_X_pow h)).mpr, taylor_taylor]
  · simp
  · rw [degree_taylor, degree_X_pow]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)

theorem readAtOne_specialize_zero {H : ℕ} (r : ℕ) (p : R[X]) (hp : p.natDegree < H) :
    readAtOne H r (specialize 0 H p) = specialize 1 r p := by
  simp [readAtOne, liftJet_specialize _ _ hp]

theorem map_multiply {ι A B : Type*} [Fintype ι] [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (c : ι → ι → ι → A) (x y : ι → A) (k : ι) :
    φ (multiply c x y k) = multiply (fun i j k => φ (c i j k)) (φ ∘ x) (φ ∘ y) k := by
  simp [multiply]

variable {ι : Type*} [Fintype ι]

/-- Each coefficient of the lifted product has degree at most the sum of the two operand
degree bounds and the degree bound on a reduced basis product. -/
theorem natDegree_multiply_le (c : ι → ι → ι → R[X]) (x y : ι → R[X]) (k : ι)
    {a b D : ℕ} (hx : ∀ i, (x i).natDegree ≤ a) (hy : ∀ j, (y j).natDegree ≤ b)
    (hc : ∀ i j, (c i j k).natDegree ≤ D) :
    (multiply c x y k).natDegree ≤ a + b + D := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_mul_le).trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (hx i) (hy j))) (hc i j))

/-- Applying the same lift to both inputs, multiplying in the long jet, and reading at one
gives the product at one.  The precision (2r+D) suffices when each structure constant has
degree at most (D). -/
theorem recover_multiply (r D : ℕ) (hr : 0 < r) (c : ι → ι → ι → R[X])
    (hc : ∀ i j k, (c i j k).natDegree ≤ D) (x y : ι → Jet R r) (k : ι) :
    let H := 2 * r + D
    let input := specialize (0 : R) H ∘ liftJet 1 r
    readAtOne H r (multiply (fun i j k => specialize 0 H (c i j k)) (input ∘ x) (input ∘ y) k)
      = multiply (fun i j k => specialize 1 r (c i j k)) x y k := by
  dsimp only
  let x' := liftJet (1 : R) r ∘ x
  let y' := liftJet (1 : R) r ∘ y
  have hdeg : (multiply c x' y' k).natDegree ≤ (r - 1) + (r - 1) + D :=
    natDegree_multiply_le c x' y' k
      (fun i => Nat.le_pred_of_lt (natDegree_liftJet_lt _ hr _))
      (fun j => Nat.le_pred_of_lt (natDegree_liftJet_lt _ hr _)) (fun i j => hc i j k)
  change readAtOne _ _ (multiply _ (specialize 0 _ ∘ x') (specialize 0 _ ∘ y') _) = _
  calc
    _ = readAtOne _ _ (specialize 0 (2 * r + D) (multiply c x' y' k)) :=
      congrArg (readAtOne _ _) (map_multiply (specialize 0 (2*r+D)).toRingHom c x' y' k).symm
    _ = specialize 1 r (multiply c x' y' k) := readAtOne_specialize_zero _ _ (by omega)
    _ = _ := by simp [multiply, x', y', specialize_liftJet]


private theorem natDegree_binomial (β : R) : (binomial β).natDegree ≤ 1 := by
  exact natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)

theorem natDegree_quadraticCoeff (ρ : R) (a b k : Fin 2) :
    (quadraticCoeff ρ a b k).natDegree ≤ 1 := by
  unfold quadraticCoeff
  split_ifs <;> simp
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem natDegree_binomialCoeff (β : R) {m : ℕ} (a b k : Fin m) :
    (binomialCoeff β a b k).natDegree ≤ 1 := by
  unfold binomialCoeff
  split_ifs <;> simp [natDegree_binomial]

variable {A : Type*} [CommRing A]

theorem quadratic_normal_form (φ : R[X] →+* A) (ρ : R) (u : A)
    (hu : u ^ 2 = -u - φ (C ρ * X)) (a b : Fin 2) :
    ∑ k : Fin 2, φ (quadraticCoeff ρ a b k) * u ^ k.val = u ^ a.val * u ^ b.val := by
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, quadraticCoeff, ← pow_two, hu]
  ring

theorem binomial_normal_form (φ : R[X] →+* A) (β : R) {m : ℕ} (y : A)
    (hy : y ^ m = φ (binomial β)) (a b : Fin m) :
    ∑ k : Fin m, φ (binomialCoeff β a b k) * y ^ k.val = y ^ a.val * y ^ b.val := by
  have ha := a.isLt
  have hb := b.isLt
  let k : Fin m := ⟨(a.val + b.val) % m, Nat.mod_lt _ (by omega)⟩
  have he (j : Fin m) : j.val = (a.val + b.val) % m ↔ j = k := (Fin.ext_iff (a := j) (b := k)).symm
  simp only [binomialCoeff, he, apply_ite φ, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, ← pow_add]
  by_cases hab : a.val + b.val < m
  · simp [hab, k, Nat.mod_eq_of_lt]
  · rw [ite_eq_right hab, ← hy, ← pow_add]
    congr 1
    change m + ((a.val + b.val) % m) = a.val + b.val
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem natDegree_integralCoeff {σ : Type*} [Fintype σ] (ρ β : σ → R) (m : σ → ℕ)
    (a b k : ∀ i, Fin 2 × Fin (m i)) :
    (integralCoeff ρ β m a b k).natDegree ≤ 2 * Fintype.card σ := by
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : σ, 2 := Finset.sum_le_sum fun i _ =>
      natDegree_mul_le.trans (Nat.add_le_add (natDegree_quadraticCoeff ..) (natDegree_binomialCoeff ..))
    _ = _ := by simp [Nat.mul_comm]

/-- Reduction of two integral basis monomials in any algebra satisfying the axis relations. -/
theorem integral_normal_form {σ : Type*} [Fintype σ] [DecidableEq σ] (φ : R[X] →+* A) (ρ β : σ → R)
    (m : σ → ℕ) (u y : σ → A) (hu : ∀ i, u i ^ 2 = -u i - φ (C (ρ i) * X))
    (hy : ∀ i, y i ^ m i = φ (binomial (β i))) (a b : ∀ i, Fin 2 × Fin (m i)) :
    ∑ k : ∀ i, Fin 2 × Fin (m i), φ (integralCoeff ρ β m a b k) *
      (∏ i, u i ^ (k i).1.val * y i ^ (k i).2.val) =
      (∏ i, u i ^ (a i).1.val * y i ^ (a i).2.val) *
        ∏ i, u i ^ (b i).1.val * y i ^ (b i).2.val := by
  let f (i : σ) (k : Fin 2 × Fin (m i)) :=
    φ (quadraticCoeff (ρ i) (a i).1 (b i).1 k.1 * binomialCoeff (β i) (a i).2 (b i).2 k.2) *
      (u i ^ k.1.val * y i ^ k.2.val)
  simp only [integralCoeff, map_prod, ← Finset.prod_mul_distrib]
  change (∑ k : (i : σ) → Fin 2 × Fin (m i), ∏ i, f i (k i)) = _
  rw [← Fintype.prod_sum f]
  apply Finset.prod_congr rfl
  intro i _
  simp only [f, Fintype.sum_prod_type, map_mul]
  conv_lhs =>
    arg 2; ext v; arg 2; ext w
    rw [mul_mul_mul_comm]
  simp_rw [← Finset.mul_sum, binomial_normal_form φ _ _ (hy i), ← Finset.sum_mul,
    quadratic_normal_form φ _ _ (hu i)]
  ring

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_AtTwoGridProduct
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensoring the prime-axis changes of basis

The columns for a prime cyclic axis are the images of its monomials in a
product algebra. Their local multiplication tables determine the table for a
product of axes, with independent choices of summands on the axes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Matrix
open scoped BigOperators Classical

variable {R σ : Type*} [CommSemiring R] [Fintype σ]
  {G K : σ → Type*} [∀ i, Fintype (G i)] [∀ i, Fintype (K i)]

/-- The product of the rectangular tensors of two compatible families is
the tensor of the products, including for different basis labels on both sides. -/
theorem columns_mul {I J K : σ → Type*} [∀ i, Fintype (J i)]
    (A : ∀ i, Matrix (I i) (J i) R) (B : ∀ i, Matrix (J i) (K i) R) :
    columns A * columns B = columns (fun i => A i * B i) := by
  ext s t
  simp only [columns, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem columns_identity {I : σ → Type*} [∀ i, DecidableEq (I i)] :
    columns (fun i => (1 : Matrix (I i) (I i) R)) = 1 := by
  ext s t
  by_cases he : s = t
  · subst t
    simp [columns]
  · obtain ⟨i,hi⟩ : ∃ i, s i ≠ t i := by
      contrapose! he
      exact funext he
    rw [Matrix.one_apply_ne he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

variable [∀ i, Add (G i)]

omit [Fintype σ] [∀ i, Fintype (G i)] [∀ i, Fintype (K i)] [∀ i, Add (G i)] in
/-- Extending multiplicative monomial columns linearly computes the product on all inputs. -/
theorem mulVec_cyclicProduct {I J : Type*} [Fintype I] [Fintype J] [Add I] [DecidableEq I]
    (A : Matrix J I R) (c : J → J → J → R)
    (h : ∀ g t k, A k (g+t) =
       Deformation.multiply c (fun a => A a g) (fun b => A b t) k)
    (x y : I → R) :
    A *ᵥ cyclicProduct x y = Deformation.multiply c (A *ᵥ x) (A *ᵥ y) := by
  funext k
  have lhs : (A *ᵥ cyclicProduct x y) k = ∑ g, ∑ t, A k (g+t) * (x g*y t) := by
    simp only [mulVec, dotProduct, cyclicProduct, Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_comm]
    simp
  rw [lhs]
  simp only [h, Deformation.multiply, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    enter [2,g]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_lhs =>
    enter [2,g]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun g _ => by ring

section Sectors

variable (S : Finset σ)

omit [∀ i, Fintype (G i)] [∀ i, Fintype (K i)] [∀ i, Add (G i)] in
/-- Extracting a direct-product summand of a tensor factors its matrix into
the nontrivial axes and the scalar factors on the complementary axes. -/
theorem columns_sectorIndex (A : ∀ i, Matrix (Option (K i)) (G i) R)
    (k : ∀ i : S, K i.val) (g : ∀ i, G i) :
    columns A (sectorIndex S k) g =
      (∏ i : S, A i (some (k i)) (g i)) * (∏ i : ↥Sᶜ, A i none (g i)) := by
  unfold columns
  rw [← Finset.prod_mul_prod_compl S, ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sᶜ]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp [sectorIndex,i.property]
  · apply Finset.prod_congr rfl
    intro i _
    simp [sectorIndex,Finset.mem_compl.mp i.property]

/-- Multiplication in each chosen summand. Non-scalar structure constants
occur only on the active axes, so the number of factors in its deformation
degree is the size of this subset. -/
theorem sector_cyclicProduct [∀ i, DecidableEq (G i)] (A : ∀ i, Matrix (Option (K i)) (G i) R)
    (c : ∀ i, K i → K i → K i → R)
    (h₀ : ∀ i g t, A i none (g+t) = A i none g * A i none t)
    (h₁ : ∀ i g t k, A i (some k) (g+t) =
       Deformation.multiply (c i) (fun a => A i (some a) g) (fun b => A i (some b) t) k)
    (x y : (∀ i, G i) → R) :
    (columns A *ᵥ cyclicProduct x y) ∘ sectorIndex S =
      Deformation.multiply (coeff (fun i : S => c i.val))
        ((columns A *ᵥ x) ∘ sectorIndex S) ((columns A *ᵥ y) ∘ sectorIndex S) := by
  apply mulVec_cyclicProduct (fun k g => columns A (sectorIndex S k) g)
  intro g t k
  simp only [columns_sectorIndex, Pi.add_apply, h₀, h₁, Deformation.multiply,
    Fintype.prod_sum, Finset.prod_mul_distrib, coeff, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Sectors
end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OccupiedAxes
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Traversing the axes of an occupied group

A single axis acts on each fiber with the other coordinates fixed. Traversing
the axes multiplies those commuting matrices to give their tensor product.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped BigOperators

variable {K : Type*} [CommSemiring K] {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Type}
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

omit [∀ i, Fintype (P i)] in
/-- Splitting off an axis displays its action as a block diagonal matrix. -/
theorem axisMatrix_eq_blockDiagonal (A : ∀ i, Matrix (P i) (P i) K) (i : ι) :
    axisMatrix A i =
      (Matrix.blockDiagonal (fun _ : (∀ j : {j // j ≠ i}, P j.val) => A i)).submatrix
        (Equiv.piSplitAt i P) (Equiv.piSplitAt i P) := by
  classical
  ext x y
  rw [Matrix.submatrix_apply, Matrix.blockDiagonal_apply]
  change (∏ j, (if j = i then A j else 1) (x j) (y j)) =
    if (fun j : {j // j ≠ i} => x j.val) = (fun j : {j // j ≠ i} => y j.val)
      then A i (x i) (y i) else 0
  split_ifs with h
  · rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      have hxy : x j = y j := congrFun h ⟨j, hj⟩
      rw [ite_eq_right hj, hxy]
      exact Matrix.one_apply_eq _
    · simp
  · have he : ∃ j : {j // j ≠ i}, x j.val ≠ y j.val := by
      by_contra! he
      exact h (funext he)
    obtain ⟨⟨j, hj⟩, hxy⟩ := he
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hxy])

/-- Composing one step per axis on a common occupied workspace. -/
theorem layerWord_grid_traverse_workspace {V : Type} [Fintype V] [DecidableEq V]
    {d : ℕ} {A : ∀ i, Matrix (P i) (P i) K}
    (h : ∀ i, LayerWord d (Matrix.fromBlocks (axisMatrix A i) 0 0 (1 : Matrix V V K))) :
    LayerWord (Fintype.card ι * d) (Matrix.fromBlocks (gridTensor A) 0 0 (1 : Matrix V V K)) := by
  have hs (S : Finset ι) : LayerWord (S.card * d) (Matrix.fromBlocks
      (gridTensor fun i => if i ∈ S then A i else 1) 0 0 (1 : Matrix V V K)) := by
    induction S using Finset.induction_on with
    | empty => simpa [gridTensor_one] using (layerWord_one (I := (∀ i, P i) ⊕ V) (K := K) 0)
    | insert j S hj ih =>
      have hprod := layerWord_mul (h j) ih
      rw [Matrix.fromBlocks_multiply] at hprod
      simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, Matrix.one_mul] at hprod
      rw [axisMatrix, ← gridTensor_mul] at hprod
      rw [Finset.card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      convert hprod using 3
      all_goals try with_reducible_and_instances rfl
      funext i
      by_cases hij : i = j
      · subst i
        simp [hj]
      · simp [hij]
  simpa using hs Finset.univ

/-- Composing the in-place axis calls gives the tensor product on the original registers. -/
theorem layerWord_grid_traverse {d : ℕ} {A : ∀ i, Matrix (P i) (P i) K}
    (h : ∀ i, LayerWord d (axisMatrix A i)) :
    LayerWord (Fintype.card ι * d) (gridTensor A) := by
  have hs (S : Finset ι) : LayerWord (S.card * d)
      (gridTensor fun i => if i ∈ S then A i else 1) := by
    induction S using Finset.induction_on with
    | empty => simpa [gridTensor_one] using (layerWord_one (I := ∀ i, P i) (K := K) 0)
    | insert j S hj ih =>
      have hprod := layerWord_mul (h j) ih
      rw [axisMatrix, ← gridTensor_mul] at hprod
      rw [Finset.card_insert_of_notMem hj, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      convert hprod using 2
      all_goals try with_reducible_and_instances rfl
      funext i
      by_cases hij : i = j
      · subst i
        simp [hj]
      · simp [hij]
  simpa using hs Finset.univ

/-- A group with at least `k` axes has `2^(k-1)` or more fibers along every axis,
so the synchronized occupied-fiber algorithm runs entirely on the group coordinates. -/
theorem layerWord_grid_block {W : ι → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {d c k : ℕ} {A : ∀ i, Matrix (P i) (P i) K}
    (hc : 0 < c) (hck : c ≤ 2 ^ (k - 1)) (hk : k ≤ Fintype.card ι)
    (hr : Fintype.card ι ≤ 2 * k - 1) (ha : ∀ i, 2 ≤ Fintype.card (P i))
    (hw : ∀ i, Fintype.card (W i) ≤ Fintype.card (P i) * (c - 1))
    (h : ∀ i, LayerWord d (Matrix.fromBlocks (A i) 0 0 (1 : Matrix (W i) (W i) K))) :
    LayerWord ((2 * k - 1) * ((2 * c - 1) * d)) (gridTensor A) := by
  apply LayerWord.pad (Nat.mul_le_mul_right _ hr)
  apply layerWord_grid_traverse
  intro i
  rw [axisMatrix_eq_blockDiagonal]
  apply LayerWord.relabel (e := (Equiv.piSplitAt i P).symm)
  apply (h i).synchronizeOccupiedFibers hc _ (hw i)
  rw [Fintype.card_pi]
  calc
    c ≤ 2 ^ (k - 1) := hck
    _ ≤ 2 ^ (Fintype.card ι - 1) := Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hk _)
    _ = ∏ _ : {j // j ≠ i}, 2 := by simp [Fintype.card_subtype_compl]
    _ ≤ ∏ j : {j // j ≠ i}, Fintype.card (P j.val) :=
      Finset.prod_le_prod' (fun j _ => ha j.val)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OccupiedWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Words that restore occupied workspace

The lower-right identity block requires the workspace to be returned with its
original value on every input. Products can reuse the same workspace.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
variable {K : Type*} [CommSemiring K] {I J W : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]

theorem LayerWord.occupied {d : ℕ} {A : Matrix I I K} (h : LayerWord d A) :
    OccupiedWord W d A := layerWord_parallel h (layerWord_one _)

theorem OccupiedWord.mul {d e : ℕ} {A B : Matrix I I K}
    (hA : OccupiedWord W d A) (hB : OccupiedWord W e B) : OccupiedWord W (d+e) (A*B) := by
  simpa only [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul,
    zero_add, add_zero] using layerWord_mul hA hB

theorem OccupiedWord.relabel {d : ℕ} {A : Matrix I I K} (h : OccupiedWord W d A) (e : I ≃ J) :
    OccupiedWord W d (A.submatrix e.symm e.symm) := by
  have h' := LayerWord.relabel h (e.sumCongr (Equiv.refl W))
  convert h' using 1
  all_goals try with_reducible_and_instances rfl
  ext (i | i) (j | j) <;> rfl

theorem OccupiedWord.assoc {d : ℕ} {A : Matrix I I K}
    (h : OccupiedWord W d (fromBlocks A 0 0 (1 : Matrix J J K))) :
    OccupiedWord (J ⊕ W) d A := by
  have h' := LayerWord.relabel h (Equiv.sumAssoc I J W)
  convert h' using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  rcases i with i | (j₁|w) <;> rcases j with k | (l|v) <;>
    simp [fromBlocks, Matrix.submatrix, Matrix.one_apply]

theorem occupiedWord_list_prod (l : List (Matrix I I K)) {d : ℕ}
    (h : ∀ A ∈ l, OccupiedWord W d A) : OccupiedWord W (l.length*d) l.prod := by
  induction l with
  | nil => simpa using (layerWord_one (K := K) (I := I) 0).occupied (W := W)
  | cons A l ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using (h A List.mem_cons_self).mul
      (ih (fun B hb ↦ h B (List.mem_cons_of_mem _ hb)))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FewFibers
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parallel axis calls on a common occupied workspace

Each fiber receives its own share of the workspace during an axis call.
The workspace is restored at the end of the call and reused on the next axis.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped Kronecker

variable {K : Type*} [CommSemiring K] {I W J V : Type}
  [Fintype I] [Fintype W] [Fintype J] [Fintype V]
  [DecidableEq I] [DecidableEq W] [DecidableEq J] [DecidableEq V]

/-- Apply one copy of the word on each fiber and enlarge the union of the
individual workspaces to any common workspace that can accommodate it. -/
theorem LayerWord.parallelOccupiedCopies {d : ℕ} {A : Matrix I I K}
    (h : LayerWord d (fromBlocks A 0 0 (1 : Matrix W W K)))
    (hV : Fintype.card (W × J) ≤ Fintype.card V) :
    LayerWord d (fromBlocks (blockDiagonal fun _ : J => A) 0 0 (1 : Matrix V V K)) := by
  apply LayerWord.enlargeWorkspace (W := W × J) _ hV
  have hc := (layerWord_tensor h (layerWord_one (I := J) d)).relabel
    (Equiv.sumProdDistrib I W J)
  convert hc using 1
  all_goals try with_reducible_and_instances rfl
  ext x y
  rcases x with ⟨i, j⟩ | ⟨w, j⟩ <;> rcases y with ⟨l, t⟩ | ⟨v, t⟩ <;>
    by_cases hj : j = t <;>
    simp [hj, Matrix.submatrix, Matrix.fromBlocks, Matrix.blockDiagonal_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P U : ι → Type}
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)] [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

/-- A single extra array of at most a constant multiple of the grid suffices
to process the axes in succession, at the cost of one word per axis. -/
theorem layerWord_grid_few {d c : ℕ} {A : ∀ i, Matrix (P i) (P i) K}
    (hw : ∀ i, Fintype.card (U i) ≤ Fintype.card (P i) * (c - 1))
    (hV : Fintype.card (∀ i, P i) * (c - 1) ≤ Fintype.card V)
    (h : ∀ i, LayerWord d (fromBlocks (A i) 0 0 (1 : Matrix (U i) (U i) K))) :
    LayerWord (Fintype.card ι * d) (fromBlocks (gridTensor A) 0 0 (1 : Matrix V V K)) := by
  apply layerWord_grid_traverse_workspace
  intro i
  rw [axisMatrix_eq_blockDiagonal]
  apply OccupiedWord.relabel (e := (Equiv.piSplitAt i P).symm)
  apply (h i).parallelOccupiedCopies
  refine le_trans ?_ hV
  rw [Fintype.card_congr (Equiv.piSplitAt i P), Fintype.card_prod, Fintype.card_prod]
  calc
    _ ≤ (Fintype.card (P i) * (c - 1)) * _ := Nat.mul_le_mul_right _ (hw i)
    _ = _ := by ac_rfl

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FiberGrouping
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Grouping the axes of a large tensor product

Partition the axes into groups of comparable size. A tensor product of the
group words has the same depth as any one group, after padding.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped BigOperators

variable {K : Type*} [CommSemiring K] {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Type}
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]

/-- Tensor words for the groups of any partition of the axes. -/
theorem layerWord_grid_regroup {B : Type} [Fintype B] [DecidableEq B]
    {F : B → Type} [∀ j, Fintype (F j)] [∀ j, DecidableEq (F j)]
    (e : (Σ j, F j) ≃ ι) {d : ℕ} {A : ∀ i, Matrix (P i) (P i) K}
    (h : ∀ j, LayerWord d (gridTensor fun u : F j => A (e ⟨j, u⟩))) :
    LayerWord d (gridTensor A) := by
  let rearrange := (Equiv.piCongrLeft P e).symm.trans
    (Equiv.piCurry fun j (u : F j) => P (e ⟨j, u⟩))
  have hword := (layerWord_grid h).relabel rearrange.symm
  convert hword using 1
  all_goals try with_reducible_and_instances rfl
  ext x y
  change (∏ i, A i (x i) (y i)) =
    ∏ j, ∏ u : F j, A (e ⟨j, u⟩) (x (e ⟨j, u⟩)) (y (e ⟨j, u⟩))
  rw [← e.prod_comp fun i => A i (x i) (y i)]
  exact Fintype.prod_sigma _

/-- When there are at least `k` axes, partitioning the axes keeps the tensor
depth independent of their total number and restores all borrowed registers. -/
theorem layerWord_grid_many {W : ι → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    {d c k : ℕ} {A : ∀ i, Matrix (P i) (P i) K}
    (hk : 0 < k) (hki : k ≤ Fintype.card ι) (hc : 0 < c) (hck : c ≤ 2 ^ (k - 1))
    (ha : ∀ i, 2 ≤ Fintype.card (P i))
    (hw : ∀ i, Fintype.card (W i) ≤ Fintype.card (P i) * (c - 1))
    (h : ∀ i, LayerWord d (Matrix.fromBlocks (A i) 0 0 (1 : Matrix (W i) (W i) K))) :
    LayerWord ((2 * k - 1) * ((2 * c - 1) * d)) (gridTensor A) := by
  obtain ⟨b, size, hs, ⟨e⟩⟩ := exists_fiber_partition ι hk hki
  apply layerWord_grid_regroup e.symm
  intro j
  let idx (u : Fin (size j)) := e.symm ⟨j, u⟩
  apply layerWord_grid_block (W := fun u => W (idx u)) hc hck
  · simpa using (hs j).1
  · rw [Fintype.card_fin]
    have := (hs j).2
    omega
  · exact fun u => ha (idx u)
  · exact fun u => hw (idx u)
  · exact fun u => h (idx u)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FiberSynchronization
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The occupied-fibers synchronization lemma

A constant-factor workspace overhead for each individual axis suffices for
the entire tensor product, with a depth multiplier depending only on that
overhead. Discarding spare registers is unnecessary because the algorithm
restores their arbitrarily prescribed values.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped BigOperators

variable {K : Type*} [CommSemiring K] {ι : Type} [Fintype ι] [DecidableEq ι] {P W : ι → Type}
  [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]

/-- Lemma `up:fibers` with an explicit constant: each input word restores its
workspace, and the tensor word restores a workspace of at most `(c-1)*B`
registers for data volume `B`. Its number of slot pairs is `fiberDepthFactor c * d`. -/
theorem occupiedWord_gridTensor {c d : ℕ} {A : ∀ i, Matrix (P i) (P i) K} (hc : 0 < c)
    (ha : ∀ i, 2 ≤ Fintype.card (P i))
    (hw : ∀ i, Fintype.card (W i) ≤ Fintype.card (P i) * (c - 1))
    (h : ∀ i, OccupiedWord (W i) d (A i)) :
    OccupiedWord (Fin (Fintype.card (∀ i, P i) * (c-1))) (fiberDepthFactor c * d) (gridTensor A) := by
  let k := Nat.clog 2 c + 1
  have hk : 0 < k := Nat.succ_pos _
  by_cases hr : k ≤ Fintype.card ι
  · have hck : c ≤ 2 ^ (k-1) := by simpa [k] using Nat.le_pow_clog (by decide : 1 < 2) c
    simpa only [fiberDepthFactor, k, Nat.mul_assoc] using
      (layerWord_grid_many hk hr hc hck ha hw h).occupied
        (W := Fin (Fintype.card (∀ i, P i) * (c-1)))
  · have hV' := layerWord_grid_few (V := Fin (Fintype.card (∀ i, P i) * (c-1)))
        hw (by simp) h
    apply LayerWord.pad (hA := hV')
    apply Nat.mul_le_mul_right
    change Fintype.card ι ≤ (2 * k - 1) * (2 * c - 1)
    calc
      Fintype.card ι ≤ 2*k-1 := by omega
      _ ≤ (2*k-1) * (2*c-1) := Nat.le_mul_of_pos_right _ (by omega)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ScalarDescent
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restriction of scalars and independent inputs

Expanding every coordinate of an extension-field matrix in a basis over the
ground field gives its base-field action on a block of inputs. If the final
matrix is defined over the ground field, these blocks separate into independent
copies of exactly the same transform.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

noncomputable section

variable {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
variable {D I J H : Type*} [Fintype D]

/-- Applying a word over the extension and unpacking the result computes the
base matrix obtained by replacing each entry with its scalar multiplication block. -/
theorem restrictMatrix_mulVec [Fintype I] (b : Module.Basis D K E) (M : Matrix J I E)
    (x : I × D → K) :
    (restrictMatrix b M).mulVec x = unpackOutputs b (M.mulVec (packInputs b x)) := by
  classical
  ext ⟨j, d⟩
  simp only [restrictMatrix, unpackOutputs, packInputs, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- Scalar restriction respects composition, so a product of layers may be
expanded one layer at a time. -/
theorem restrictMatrix_mul [Fintype J] (b : Module.Basis D K E)
    (A : Matrix H J E) (B : Matrix J I E) :
    restrictMatrix b (A * B) = restrictMatrix b A * restrictMatrix b B := by
  classical
  ext ⟨h, t⟩ ⟨i, s⟩
  simp only [restrictMatrix, Matrix.mul_apply, Finset.sum_mul, map_sum,
    Finsupp.finsetSum_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]
  calc
    _ = (b.repr (A h j * ∑ d, b.repr (B j i * b s) d • b d)) t := by rw [b.sum_repr]
    _ = _ := by
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro d _
      ring

omit [Fintype D] in
/-- A base-field matrix acts independently on each of the packed inputs, as in
the descent identity of the grid theorem. -/
theorem restrictMatrix_algebraMap [DecidableEq D] (b : Module.Basis D K E) (M : Matrix J I K) :
    restrictMatrix b (M.map (algebraMap K E)) =
      fun j i ↦ if j.2 = i.2 then M j.1 i.1 else 0 := by
  ext ⟨j, d⟩ ⟨i, u⟩
  simp [restrictMatrix, ← Algebra.smul_def, Finsupp.single_apply, eq_comm]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_MonomialLayer
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Monomial layers under restriction of scalars

Each monomial layer has one unit in each row and column. After a permutation
of the input coordinates, scalar restriction decomposes it into one
multiplication over the ground field for every row.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped BigOperators Kronecker

variable {E : Type*} [CommRing E] {I : Type} [Fintype I] [DecidableEq I]

/-- The permutation and nonzero row factors of a synchronized monomial layer. -/
theorem LayerMatrix.monomial_form {A : Matrix I I E} (hA : LayerMatrix .monomial A) :
    ∃ (p : Equiv.Perm I) (c : I → Eˣ), ∀ i j,
      A i j = if p i = j then (c i : E) else 0 := by
  generalize hk : LayerKind.monomial = k at hA
  induction hA with
  | id k =>
    refine ⟨Equiv.refl _, fun _ => 1, fun i j => ?_⟩
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | monomial e d => exact ⟨e, d, fun _ _ => rfl⟩
  | unitShear => contradiction
  | relabel e _ ih =>
    obtain ⟨p, c, h⟩ := ih hk
    refine ⟨(e.symm.trans p).trans e, fun i => c (e.symm i), fun i j => ?_⟩
    simp [Matrix.submatrix, h, ← e.eq_symm_apply]
  | tensor _ _ ihA ihB =>
    obtain ⟨p, c, ha⟩ := ihA hk
    obtain ⟨q, d, hb⟩ := ihB hk
    refine ⟨p.prodCongr q, fun i => c i.1 * d i.2, ?_⟩
    rintro ⟨i, k⟩ ⟨j, l⟩
    by_cases h : p i = j <;> by_cases g : q k = l <;>
      simp [Matrix.kroneckerMap_apply, ha, hb, h, g]
  | parallel _ _ ihA ihB =>
    obtain ⟨p, c, ha⟩ := ihA hk
    obtain ⟨q, d, hb⟩ := ihB hk
    refine ⟨p.sumCongr q, Sum.elim c d, ?_⟩
    rintro (i | i) (j | j) <;> simp [Matrix.fromBlocks, ha, hb]
  | grid _ ih =>
    choose p c h using fun i => ih i hk
    refine ⟨Equiv.piCongrRight p, fun x => ∏ i, c i (x i), fun x y => ?_⟩
    by_cases he : (Equiv.piCongrRight p) x = y
    · subst y
      simp [gridTensor, h]
    · obtain ⟨i, hi⟩ : ∃ i, p i (x i) ≠ y i := by
        contrapose! he
        exact funext he
      rw [ite_eq_right he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h, hi])
  | blocks _ ih =>
    choose p c h using fun i => ih i hk
    refine ⟨Equiv.sigmaCongrRight p, fun x => c x.1 x.2, ?_⟩
    rintro ⟨k, i⟩ ⟨l, j⟩
    by_cases he : k = l
    · subst l
      simp [h, Equiv.sigmaCongrRight]
    · simp [Matrix.blockDiagonal'_apply', Equiv.sigmaCongrRight, Sigma.ext_iff, he]

section Restriction

variable {K D : Type*} [CommRing K] [Algebra K E] [Fintype D]

omit [Fintype I] [Fintype D] in
/-- After permuting its inputs, restriction of a monomial matrix consists of
independent blocks of multiplication by the row units. -/
theorem restrictMatrix_monomial {A : Matrix I I E} (b : Module.Basis D K E)
    (p : Equiv.Perm I) (c : I → Eˣ)
    (h : ∀ i j, A i j = if p i = j then (c i : E) else 0) :
    restrictMatrix b A =
      Matrix.reindex (Equiv.prodComm D I)
        ((Equiv.prodComm D I).trans (p.prodCongr (Equiv.refl D)))
        (Matrix.blockDiagonal fun i : I => (fun d u : D => b.repr ((c i : E) * b u) d)) := by
  ext ⟨i, d⟩ ⟨j, u⟩
  change b.repr (A i j * b u) d = if i = p.symm j then b.repr ((c i : E) * b u) d else 0
  by_cases hij : p i = j <;> simp [h, p.eq_symm_apply, hij]

/-- A monomial layer descends at the sum of the individual row multiplication
costs. Both the row indexing permutation and the units are returned. -/
theorem LayerMatrix.restrictMatrix_monomial_cost {A : Matrix I I E}
    (hA : LayerMatrix .monomial A) (b : Module.Basis D K E) (cost : Eˣ → ℕ)
    (hc : ∀ a : Eˣ, RealizableAtMost (fun d u : D => b.repr ((a : E) * b u) d) (cost a)) :
    ∃ (p : Equiv.Perm I) (c : I → Eˣ),
      (∀ i j, A i j = if p i = j then (c i : E) else 0) ∧
        RealizableAtMost (restrictMatrix b A) (∑ i, cost (c i)) := by
  obtain ⟨p, c, h⟩ := hA.monomial_form
  refine ⟨p, c, h, ?_⟩
  rw [restrictMatrix_monomial b p c h]
  exact (RealizableAtMost.blockDiagonal_family (fun i => hc (c i))).reindex _ _

/-- A uniform scalar multiplication cost bounds a descended monomial layer. -/
theorem LayerMatrix.restrictMatrix_monomial_uniform {A : Matrix I I E}
    (hA : LayerMatrix .monomial A) (b : Module.Basis D K E) {s : ℕ}
    (hc : ∀ a : Eˣ, RealizableAtMost (fun d u : D => b.repr ((a : E) * b u) d) s) :
    RealizableAtMost (restrictMatrix b A) (Fintype.card I * s) := by
  obtain ⟨_, _, _, h⟩ := hA.restrictMatrix_monomial_cost b (fun _ => s) hc
  simpa using h

end Restriction

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ShearDescent
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Base change for the shear layers of a grid word -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped Kronecker

variable {K E : Type*} [CommRing K] [CommRing E]

private lemma shearLayer_baseChange_aux (f : K →+* E)
    {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I E} {k : LayerKind}
    (h : LayerMatrix k A) (hk : k = .shear) :
    ∃ B : Matrix I I K, LayerMatrix .shear B ∧ B.map f = A := by
  classical
  induction h with
  | id =>
    refine ⟨1, .id _, ?_⟩
    ext i j
    simp [one_apply]
  | monomial => contradiction
  | unitShear =>
    refine ⟨unitShear K, .unitShear, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unitShear]
  | relabel e _ ih =>
    obtain ⟨B, hB, rfl⟩ := ih hk
    exact ⟨_, .relabel e hB, rfl⟩
  | tensor _ _ ih₁ ih₂ =>
    obtain ⟨B₁, h₁, rfl⟩ := ih₁ hk
    obtain ⟨B₂, h₂, rfl⟩ := ih₂ hk
    refine ⟨B₁ ⊗ₖ B₂, .tensor h₁ h₂, ?_⟩
    ext x y
    exact map_mul f _ _
  | parallel _ _ ih₁ ih₂ =>
    obtain ⟨B₁, h₁, rfl⟩ := ih₁ hk
    obtain ⟨B₂, h₂, rfl⟩ := ih₂ hk
    refine ⟨_, .parallel h₁ h₂, ?_⟩
    simp [Matrix.fromBlocks_map]
  | grid _ ih =>
    choose B hB hM using fun i => ih i hk
    refine ⟨_, .grid hB, ?_⟩
    ext x y
    simp [gridTensor, ← hM]
  | blocks _ ih =>
    choose B hB hM using fun i => ih i hk
    refine ⟨_, .blocks hB, ?_⟩
    rw [Matrix.blockDiagonal'_map B f (map_zero f)]
    exact congrArg Matrix.blockDiagonal' (funext hM)

/-- The same shear layer acts on every base coordinate. This applies to all
tensor products and disjoint blocks represented by a shear layer. -/
theorem shearLayer_baseChange (f : K →+* E)
    {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I E}
    (hA : LayerMatrix .shear A) :
    ∃ B : Matrix I I K, LayerMatrix .shear B ∧ B.map f = A :=
  shearLayer_baseChange_aux f hA rfl

/-- Restriction of scalars charges at most one base-layer circuit per basis
coordinate in each shear slot. -/
theorem realizable_restrict_shear [Algebra K E] {D : Type*} [Fintype D] [DecidableEq D]
    {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I E} (b : Module.Basis D K E)
    (hA : LayerMatrix .shear A) {s : ℕ}
    (hcost : ∀ B : Matrix I I K, LayerMatrix .shear B → RealizableAtMost B s) :
    RealizableAtMost (restrictMatrix b A) (Fintype.card D * s) := by
  obtain ⟨B, hB, rfl⟩ := shearLayer_baseChange (algebraMap K E) hA
  rw [restrictMatrix_algebraMap]
  exact (hcost B hB).blockDiagonal D

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ShearLayer
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A shear layer is a disjoint sum of cube transforms

Each block carries an independent set of Boolean coordinates. Parallel composition
takes the disjoint union of block labels. Tensoring chooses one block from each
factor and concatenates the Boolean coordinates of those blocks. These operations
give a single simultaneous row and column permutation for the entire layer.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix
open scoped Kronecker

variable {K : Type*} [CommSemiring K] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem shearLayer_decomposition {k : LayerKind} {A : Matrix I I K} (h : LayerMatrix k A) :
    k = .shear → Nonempty (CubeDecomposition A) := by
  induction h with
  | id k => exact fun _ => ⟨CubeDecomposition.one⟩
  | monomial e d => intro h; cases h
  | unitShear => exact fun _ => ⟨CubeDecomposition.elementary⟩
  | relabel e h ih => exact fun hk => ⟨(ih hk).some.relabel e⟩
  | tensor h₁ h₂ ih₁ ih₂ => exact fun hk => ⟨(ih₁ hk).some.tensor (ih₂ hk).some⟩
  | parallel h₁ h₂ ih₁ ih₂ => exact fun hk => ⟨(ih₁ hk).some.parallel (ih₂ hk).some⟩
  | grid h ih => exact fun hk => ⟨CubeDecomposition.grid fun i => (ih i hk).some⟩
  | blocks h ih => exact fun hk => ⟨CubeDecomposition.blocks fun i => (ih i hk).some⟩

/-- A shear layer is simultaneously row- and column-equivalent to a disjoint sum
of powers of the two-coordinate shear. The exponent may vary between blocks. -/
theorem shearLayer_normalForm {A : Matrix I I K} (hA : LayerMatrix .shear A) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (j : B → ℕ)
      (e : (Σ b, Fin (j b) → Fin 2) ≃ I),
      A.submatrix e e = Matrix.blockDiagonal' (fun b => gridTensor (fun _ : Fin (j b) => unitShear K)) := by
  classical
  let D := (shearLayer_decomposition hA rfl).some
  let j (b : D.B) := Fintype.card (D.Z b)
  let f (b : D.B) : D.Z b ≃ Fin (j b) := Fintype.equivFin _
  let g (p : Σ b, Fin (j b) → Fin 2) := D.point p.1 (p.2 ∘ f p.1)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨b,x⟩ ⟨c,y⟩ h
      have he : b = c :=
        (D.tag_point b _).symm.trans ((congrArg D.tag h).trans (D.tag_point c _))
      subst c
      apply congrArg (Sigma.mk b)
      funext k
      obtain ⟨z, rfl⟩ := (f b).surjective k
      exact congrFun (D.injective b h) z
    · intro i
      obtain ⟨x, hx⟩ := D.covers i
      refine ⟨⟨D.tag i, x ∘ (f _).symm⟩, ?_⟩
      simpa [g, Function.comp_def] using hx
  refine ⟨D.B, D.fb, inferInstance, j, Equiv.ofBijective g hg, ?_⟩
  ext ⟨b,x⟩ ⟨c,y⟩
  change A (D.point b (x ∘ f b)) (D.point c (y ∘ f c)) = _
  by_cases h : b = c
  · subst c
    rw [D.inside, Matrix.blockDiagonal'_apply_eq]
    exact (f b).prod_comp (fun k => unitShear K (x k) (y k))
  · exact (D.outside h _ _).trans (Matrix.blockDiagonal'_apply_ne _ _ _ h).symm

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ShearLayerCost
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binary gate count of a shear layer

The cost of each Boolean cube is charged to its own coordinates. Every cube dimension
is at most the logarithm of the total coordinate count, so disjoint cubes obey the
same bound as one large cube.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset

variable {K : Type*} [CommSemiring K] {C β : ℝ}

/-- Sum the companion cube estimate over the disjoint blocks. The total count includes even the singleton blocks. -/
private theorem sum_cube_cost_le {B I : Type} [Fintype B] [Fintype I]
    (j : B → ℕ) (e : (Σ b, Fin (j b) → Fin 2) ≃ I)
    (hC : 0 ≤ C) (hβ : 0 ≤ β) (hcube : ShearTensorBound K β C) :
    (∑ b, (complexity (gridTensor (fun _ : Fin (j b) => unitShear K)) : ℝ)) ≤
      C * (Fintype.card I : ℝ) * (1 + Real.logb 2 (Fintype.card I)) ^ β := by
  classical
  have htotal : ∑ b, 2 ^ j b = Fintype.card I := by
    simpa using Fintype.card_congr e
  have hmass : ∑ b, (2 : ℝ) ^ j b = Fintype.card I := by exact_mod_cast htotal
  have hwidth (b : B) : (j b : ℝ) ≤ Real.logb 2 (Fintype.card I) := by
    have hsize : 2 ^ j b ≤ Fintype.card I :=
      (Finset.single_le_sum (f := fun k => 2 ^ j k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b)).trans_eq htotal
    have hs : (2 : ℝ) ^ j b ≤ Fintype.card I := by exact_mod_cast hsize
    have hpow : 0 < (2 : ℝ) ^ j b := by positivity
    have hh := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num) hpow hs
    simpa [Real.logb_pow] using hh
  calc
    _ ≤ ∑ b, C * (2 : ℝ) ^ j b * (1 + Real.logb 2 (Fintype.card I)) ^ β :=
      Finset.sum_le_sum fun b _ => (hcube (j b)).trans <|
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          (add_le_add_right (hwidth b) 1) hβ) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hmass]

/-- A shear layer obeys the companion cube estimate at its total number of registers. -/
theorem shearLayer_complexity_le {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I K}
    (hA : LayerMatrix .shear A) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hcube : ShearTensorBound K β C) :
    (complexity A : ℝ) ≤ C * (Fintype.card I : ℝ) * (1 + Real.logb 2 (Fintype.card I)) ^ β := by
  obtain ⟨B, _, _, j, e, he⟩ := shearLayer_normalForm hA
  let U (b : B) := gridTensor (fun _ : Fin (j b) => unitShear K)
  have hb := RealizableAtMost.blockDiagonal' (fun b : B => realizableAtMost_complexity (U b))
  have hreindex : complexity (A.submatrix e e) = complexity A := complexity_reindex A e.symm e.symm
  have hnat : complexity A ≤ ∑ b, complexity (U b) := by
    rw [← hreindex, he]
    exact (complexity_le_iff ..).mpr hb
  exact (show (complexity A : ℝ) ≤ ∑ b, (complexity (U b) : ℝ) by exact_mod_cast hnat).trans
    (sum_cube_cost_le j e hC hβ hcube)

/-- The integral budget usable for a shear slot in a grid word. -/
theorem ShearTensorBound.realizable_layer {I : Type} [Fintype I] [DecidableEq I]
    (hcube : ShearTensorBound K β C) (hC : 0 ≤ C) (hβ : 0 ≤ β)
    {A : Matrix I I K} (hA : LayerMatrix .shear A) :
    RealizableAtMost A ⌊C * (Fintype.card I : ℝ) * (1 + Real.logb 2 (Fintype.card I)) ^ β⌋₊ :=
  (complexity_le_iff ..).mp (Nat.le_floor (shearLayer_complexity_le hA hC hβ hcube))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Upper
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cost of descent for a geometric grid

An extension-field word is simulated on all coordinates of a basis. A
monomial slot requires multiplication by fixed extension scalars. A shear
slot acts independently on the base coordinates. When a word implements a
ground-field matrix, the resulting ground-field circuit realizes one copy
per basis coordinate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

noncomputable section

variable {K E : Type*} [CommRing K] [CommRing E] [Algebra K E]
variable {D : Type*} [Fintype D] [DecidableEq D] {I : Type} [Fintype I] [DecidableEq I]

private theorem identity_free {A : Type*} [DecidableEq A] (K : Type*) [CommRing K] :
    RealizableAtMost (1 : Matrix A A K) 0 := by
  refine ⟨0, le_rfl, ⟨.nil, fun i => .scaled 1 (.inl i)⟩, ?_⟩
  ext i j
  simp [Circuit.matrix, Circuit.eval, Readout.eval, Matrix.one_apply, Pi.single_apply]

omit [Fintype D] [Fintype I] in
private theorem restrictMatrix_one (b : Module.Basis D K E) :
    restrictMatrix b (1 : Matrix I I E) = 1 := by
  classical
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases h : i = j
  · subst j
    simp [restrictMatrix, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  · simp [restrictMatrix, h]

/-- Two slots per stage give additive gate bounds when simulating an
extension word in base-field coordinates. -/
theorem realizable_restrictMatrix_of_word (b : Module.Basis D K E)
    {A : Matrix I I E} {d monCost shearCost : ℕ} (hw : LayerWord d A)
    (hmon : ∀ M : Matrix I I E, LayerMatrix .monomial M → RealizableAtMost (restrictMatrix b M) monCost)
    (hshear : ∀ S : Matrix I I E, LayerMatrix .shear S → RealizableAtMost (restrictMatrix b S) shearCost) :
    RealizableAtMost (restrictMatrix b A) (d * (monCost + shearCost)) := by
  induction d generalizing A with
  | zero =>
    obtain rfl : A = 1 := hw
    simpa only [restrictMatrix_one, Nat.zero_mul] using identity_free (A := I × D) K
  | succ d ih =>
    obtain ⟨M, S, P, hM, hS, hP, rfl⟩ := hw
    rw [restrictMatrix_mul, restrictMatrix_mul]
    simpa only [Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      ((hshear S hS).mul (hmon M hM)).mul (ih hP)

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicLayerCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Word costs over protected coefficient rings

Each monomial stage uses one fixed ring multiplication per spatial address.
Each shear stage acts on every basis coordinate with the same integral matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R J : Type*} [CommRing R] [CommRing J] [Algebra R J]
    {I : Type} [Fintype I] [DecidableEq I] {D : Type*} [Fintype D] [DecidableEq D]

/-- Restrict all stages in one word to base-ring coordinates. This applies to
both truncated jet rings, including their nilpotent coefficients. -/
theorem LayerWord.realizable_restrict_of_shear_bound {A : Matrix I I J} {d s : ℕ}
    {β C : ℝ} (hw : LayerWord d A) (b : Module.Basis D R J)
    (hc : ∀ u : Jˣ, RealizableAtMost (fun i j : D => b.repr ((u : J)*b j) i) s)
    (ht : ShearTensorBound R β C) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    RealizableAtMost (restrictMatrix b A) (d*(Fintype.card I*s +
      Fintype.card D*⌊C*(Fintype.card I : ℝ)*(1+Real.logb 2 (Fintype.card I))^β⌋₊)) :=
  realizable_restrictMatrix_of_word b hw
    (fun _ h => h.restrictMatrix_monomial_uniform b hc)
    (fun _ h => realizable_restrict_shear b h (fun _ hb => ht.realizable_layer hC hβ hb))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyBasis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The operand basis of a quadratic jet algebra

The three power coordinates are ordered exactly as the operand encoder reads them.
In this basis the fixed-jet circuits realize the multiplication matrices used in
the restriction of each monomial layer.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial Module

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {m : S[X]} {e h : ℕ}

variable (η : S) (hb : Function.Bijective
    (fun t : Fin 2 → R => algebraMap R S (t 0) + η * algebraMap R S (t 1)))
    (hm : m.Monic) (hd : m.natDegree = e) (he : 0 < e)

/-- Coordinate synthesis in the operand basis is exactly the jet value read by the encoder. -/
theorem jetOperandBasis_decode (x : (Fin h × Fin e) × Fin 2 → R) :
    (jetOperandBasis η hb hm hd he h).equivFun.symm x = jetOperandValue (algebraMap R S) η m x := by
  rw [jetOperandBasis, Basis.equivFun_ofEquivFun, LinearEquiv.symm_symm]
  rfl

private theorem jetOperand_matrix {s : ℕ} (z : JetQuotient m h)
    (q : Circuit R ((Fin h × Fin e) × Fin 2) ((Fin h × Fin e) × Fin 2) s)
    (hq : ∀ x, jetOperandValue (algebraMap R S) η m (q.eval x) =
      z * jetOperandValue (algebraMap R S) η m x) :
    let b := jetOperandBasis η hb hm hd he h
    q.matrix = (fun d u => b.repr (z * b u) d) := by
  intro b
  ext i j
  rw [Circuit.matrix_apply]
  have H := hq (Pi.single j 1)
  rw [← jetOperandBasis_decode η hb hm hd he, ← jetOperandBasis_decode η hb hm hd he,
    Basis.equivFun_symm_single] at H
  exact congrFun (b.equivFun.symm_apply_eq.mp H) i

/-- The uniform envelope version for descending a layer of monomial rows. -/
theorem JetCircuitsOver.operandMatrix_envelope (jets : JetCircuitsOver (algebraMap R S) η m e h)
    (hh : 0 < h) {s : ℕ} (hc : 2*e*h ≤ s) (z : JetQuotient m h) :
    let b := jetOperandBasis η hb hm hd he h
    RealizableAtMost (fun d u => b.repr (z * b u) d)
      ⌊40*(e : ℝ)*h*convolutionEnvelope s⌋₊ := by
  obtain ⟨g,hg,q,hq⟩ := jets.operandScale_envelope hb hm hd he hh hc z
  exact ⟨g,Nat.le_floor hg,q,jetOperand_matrix η hb hm hd he z q hq⟩

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyMonomial
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronized layers on jet coordinates

A synchronized monomial layer uses one fixed jet multiplier at each address.
The operand basis identifies the resulting decoded matrix action with scalar
restriction on the full array.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {e h : ℕ}

variable {φ : R →+* S} {η : S} {m : S[X]}

section Restriction

variable [Algebra R S]

private theorem jetOperandArray_eq_packInputs {T : Type*}
    (hb : Function.Bijective (fun t : Fin 2 → R => algebraMap R S (t 0) + η*algebraMap R S (t 1)))
    (hm : m.Monic) (hd : m.natDegree = e) (he : 0 < e)
    (x : T × ((Fin h × Fin e) × Fin 2) → R) :
    jetOperandArray (algebraMap R S) η m x = packInputs (jetOperandBasis η hb hm hd he h) x := by
  funext i
  exact (jetOperandBasis_decode η hb hm hd he _).symm.trans (Module.Basis.equivFun_symm_apply ..)

/-- A circuit for the restriction to the operand basis acts by the original
matrix on decoded jets. -/
theorem JetMatrixCircuit.of_restrict {I O : Type*} [Fintype I]
    (hb : Function.Bijective (fun x : Fin 2 → R => algebraMap R S (x 0) + η*algebraMap R S (x 1)))
    (hm : m.Monic) (hd : m.natDegree = e) (he : 0 < e)
    {A : Matrix O I (JetQuotient m h)} {g : ℕ} {C : ℝ}
    (hq : RealizableAtMost (restrictMatrix (jetOperandBasis η hb hm hd he h) A) g)
    (hg : (g : ℝ) ≤ C) : JetMatrixCircuit (algebraMap R S) η m e h A C := by
  obtain ⟨s, hs, q, hq⟩ := hq
  refine ⟨s, (by exact_mod_cast hs : (s : ℝ) ≤ g) |>.trans hg, q, fun x => ?_⟩
  rw [jetOperandArray_eq_packInputs hb hm hd he, Circuit.eval_eq_mulVec, hq,
    restrictMatrix_mulVec, pack_unpack, jetOperandArray_eq_packInputs hb hm hd he]

/-- A synchronized word on a finite array of jets is realized over the base
ring with one fixed multiplier per address and a tensor shear on each basis coordinate. -/
theorem LayerWord.jetMatrixCircuit {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I (JetQuotient m h)} {d s : ℕ} {β C : ℝ} (w : LayerWord d A)
    (jets : JetCircuitsOver (algebraMap R S) η m e h)
    (hb : Function.Bijective (fun t : Fin 2 → R => algebraMap R S (t 0) + η*algebraMap R S (t 1)))
    (hm : m.Monic) (hd : m.natDegree = e) (he : 0 < e) (hh : 0 < h) (hc : 2*e*h ≤ s)
    (ht : ShearTensorBound R β C) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    JetMatrixCircuit (algebraMap R S) η m e h A
      (d * ((Fintype.card I : ℝ)*(40*e*h*convolutionEnvelope s) +
        (2*e*h)*(C*(Fintype.card I : ℝ)*(1+Real.logb 2 (Fintype.card I))^β))) := by
  let V : ℝ := Fintype.card I
  let M : ℝ := 40*e*h*convolutionEnvelope s
  let H : ℝ := C*V*(1+Real.logb 2 V)^β
  have hreal := w.realizable_restrict_of_shear_bound (jetOperandBasis η hb hm hd he h)
    (fun u => jets.operandMatrix_envelope η hb hm hd he hh hc (u : JetQuotient m h)) ht hβ hC
  apply JetMatrixCircuit.of_restrict hb hm hd he hreal
  have hM : 0 ≤ M := by
    have h1 := convolutionEnvelope_one_le ((by positivity : 0 < 2*e*h).trans_le hc)
    dsimp [M]
    positivity
  have hlog : 0 ≤ Real.logb 2 V := by
    cases hcI : Fintype.card I with
    | zero => simp [V, hcI]
    | succ k =>
      exact Real.logb_nonneg (by norm_num) (by dsimp [V]; exact_mod_cast (by omega : 1 ≤ Fintype.card I))
  have hH : 0 ≤ H := by dsimp [H,V] at * <;> positivity
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  change (d : ℝ) * (V * (⌊M⌋₊ : ℝ) + (h*e*2 : ℝ) * (⌊H⌋₊ : ℝ)) ≤ _
  rw [show (h*e*2 : ℝ) = 2*e*h by ring]
  gcongr
  · exact Nat.floor_le hM
  · exact Nat.floor_le hH

end Restriction

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_JetOccupiedGridCircuit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling a family of occupied axis words in jet coordinates

The axes may have different input and output labels. Their square occupied
words synchronize after relabeling, using one common workspace whose size
is proportional to the entire grid. Rewiring the compiled circuit recovers
exactly the input and output labels of the tensor of the rectangular matrices.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Polynomial Matrix

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {η : S} {m : S[X]}
  {σ : Type} [Fintype σ] [DecidableEq σ] {I O X W : σ → Type}
  [∀ i, Fintype (I i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {c d e h s : ℕ} {β C : ℝ}

/-- Compile the tensor of all axis words on base-ring coordinates. -/
theorem occupiedGridMatrixCircuit (A : ∀ i, Matrix (O i) (I i) (JetQuotient m h))
    (out : ∀ i, X i ≃ O i) (inp : ∀ i, X i ≃ I i) (hc : 0 < c)
    (ha : ∀ i, 2 ≤ Fintype.card (X i)) (hw : ∀ i, Fintype.card (W i) ≤ Fintype.card (X i)*(c-1))
    (words : ∀ i, OccupiedWord (W i) d ((A i).submatrix (out i) (inp i)))
    (jets : JetCircuitsOver (algebraMap R S) η m e h)
    (hb : Function.Bijective (fun t : Fin 2 → R => algebraMap R S (t 0) + η*algebraMap R S (t 1)))
    (hm : m.Monic) (hd : m.natDegree = e) (he : 0 < e) (hh : 0 < h) (hs : 2*e*h ≤ s)
    (ht : ShearTensorBound R β C) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    JetMatrixCircuit (algebraMap R S) η m e h (columns A)
      (occupiedGridJetCost β C c d (Fintype.card (∀ i, X i)) e h s) := by
  classical
  have H := occupiedWord_gridTensor hc ha hw words
  have q := (H.jetMatrixCircuit jets hb hm hd he hh hs ht hβ hC).eliminateWorkspace
  have hV (N : ℕ) : Fintype.card ((∀ i, X i) ⊕ Fin (N*(c-1))) =
      Fintype.card (∀ i, X i) + N*(c-1) := by simp
  have hcN (N : ℕ) : N+N*(c-1) = c*N := by
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
    rw [Nat.succ_sub_one, Nat.succ_mul]
    ring
  simp only [hV, hcN, Nat.cast_mul] at q
  have Q := q.reindex (Equiv.piCongrRight out).symm (Equiv.piCongrRight inp).symm
  convert Q using 2
  · ext a b
    simp [gridTensor, columns]
  · simp [occupiedGridJetCost]

end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedRationals
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rationals with protected denominators

For a finite family of primes, the protected ring consists of the rationals
whose reduced denominator is coprime to every member. It contains the dyadic
rationals when all protected primes are odd. A maximal ideal is determined by
the characteristic of its residue field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {L : Finset ℕ}

/-- The integer numerator determines membership in a maximal ideal. -/
theorem mem_maximalIdeal_protectedRationals (M : MaximalSpectrum (protectedRationals L))
    (x : protectedRationals L) :
    x ∈ M.asIdeal ↔ (ringChar ((protectedRationals L) ⧸ M.asIdeal) : ℤ) ∣ (x : ℚ).num := by
  let K := protectedRationals L ⧸ M.asIdeal
  let : Field K := Ideal.Quotient.field _
  let π := Ideal.Quotient.mk M.asIdeal
  have he : x * ((x : ℚ).den : protectedRationals L) = ((x : ℚ).num : protectedRationals L) :=
    Subtype.ext (Rat.mul_den_eq_num x.val)
  have hden : (π ((x : ℚ).den : protectedRationals L)) ≠ 0 :=
    ((isUnit_natCast_protectedRationals (Rat.den_ne_zero _) x.property).map π).ne_zero
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← CharP.intCast_eq_zero_iff K, ← map_intCast π,
    ← he, map_mul, mul_eq_zero, or_iff_left hden]

/-- The residue characteristic is zero or one of the protected primes. -/
theorem residueChar_mem_protectedRationals (hL : ∀ p ∈ L, Nat.Prime p)
    (M : MaximalSpectrum (protectedRationals L)) :
    ringChar (protectedRationals L ⧸ M.asIdeal) ∈ insert 0 L := by
  let K := protectedRationals L ⧸ M.asIdeal
  let : Field K := Ideal.Quotient.field _
  let p := ringChar K
  change p ∈ insert 0 L
  rcases CharP.char_is_prime_or_zero K p with hprime | hp
  · apply Finset.mem_insert_of_mem
    by_contra h
    have hu : IsUnit (p : protectedRationals L) :=
      isUnit_natCast_protectedRationals hprime.ne_zero fun q hq =>
        (Nat.coprime_primes (hL q hq) hprime).mpr (fun he => h (he ▸ hq))
    have hz := (hu.map (Ideal.Quotient.mk M.asIdeal)).ne_zero
    apply hz
    simp [p, K]
  · simp [hp]

/-- Distinct maximal ideals have distinct residue characteristics. -/
theorem residueChar_injective_protectedRationals :
    Function.Injective (fun M : MaximalSpectrum (protectedRationals L) =>
      ringChar (protectedRationals L ⧸ M.asIdeal)) := by
  intro M N hc
  apply MaximalSpectrum.ext
  ext x
  exact (mem_maximalIdeal_protectedRationals M x).trans
    ((congrArg (fun i : ℕ => (i : ℤ) ∣ (x : ℚ).num) hc).to_iff.trans
      (mem_maximalIdeal_protectedRationals N x).symm)

/-- The protected ring has finitely many maximal ideals, including for empty `L`. -/
theorem finite_maximalSpectrum_protectedRationals (hL : ∀ p ∈ L, Nat.Prime p) :
    Finite (MaximalSpectrum (protectedRationals L)) := by
  let f : MaximalSpectrum (protectedRationals L) → ↥(insert 0 L) :=
    fun M => ⟨_, residueChar_mem_protectedRationals hL M⟩
  exact Finite.of_injective f (fun _ _ h => residueChar_injective_protectedRationals
    (congrArg Subtype.val h))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedShears
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unit shears over protected coefficient rings

Simultaneous lifting of residues realizes an arbitrary shear as two shears with
unit coefficients, even when the original coefficient is a nonunit. The same
choice works across all maximal ideals of the protected ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R]

/-- A finite algebra over a semilocal ring is semilocal. -/
theorem finite_maximalSpectrum_of_finite_algebra (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Finite (MaximalSpectrum R)] [Module.Finite R S] :
    Finite (MaximalSpectrum S) := by
  let (m : MaximalSpectrum R) : Finite (m.asIdeal.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) m.asIdeal).to_subtype
  let f (m : MaximalSpectrum S) : Σ n : MaximalSpectrum R, n.asIdeal.primesOver S :=
    ⟨⟨m.asIdeal.under R, inferInstance⟩, m.asIdeal, inferInstance, inferInstance⟩
  apply Finite.of_injective f
  intro m n h
  exact MaximalSpectrum.ext (congrArg (fun p : Σ n : MaximalSpectrum R, n.asIdeal.primesOver S =>
    p.2.val) h)

/-- Adjoining a root of unity to the protected base ring leaves finitely
many maximal ideals in the cyclotomic coefficient ring. -/
theorem finite_maximalSpectrum_adjoin_root (R : Type*) [CommRing R]
    [Finite (MaximalSpectrum R)] {E : Type*} [CommRing E] [Algebra R E]
    {ξ : E} {M : ℕ} (hM : 0 < M) (hξ : ξ ^ M = 1) :
    Finite (MaximalSpectrum (Algebra.adjoin R {ξ})) := by
  have hi : IsIntegral R ξ := IsIntegral.of_pow hM (hξ ▸ isIntegral_one)
  let : Module.Finite R (Algebra.adjoin R {ξ}) := Algebra.finite_adjoin_simple_of_isIntegral hi
  exact finite_maximalSpectrum_of_finite_algebra R _

private theorem isUnit_of_residues_ne_zero (x : R)
    (hx : ∀ m : MaximalSpectrum R, Ideal.Quotient.mk m.asIdeal x ≠ 0) : IsUnit x := by
  by_contra hn
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr hn)
  exact hx ⟨m, hm⟩ (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)

/-- Over a semilocal ring with two invertible, every coefficient is a sum of two units. -/
theorem exists_unit_split [Finite (MaximalSpectrum R)] (h₂ : IsUnit (2 : R)) (μ : R) :
    ∃ t : R, IsUnit t ∧ IsUnit (μ - t) := by
  classical
  let T (m : MaximalSpectrum R) := Ideal.Quotient.mk m.asIdeal
  let x (m : MaximalSpectrum R) : R ⧸ m.asIdeal := if T m μ = 1 then -1 else 1
  have hx (m) : x m ≠ 0 ∧ T m μ - x m ≠ 0 := by
    have htwo : (2 : R ⧸ m.asIdeal) ≠ 0 := by
      simpa only [map_ofNat] using (h₂.map (T m)).ne_zero
    by_cases h : T m μ = 1
    · simpa [x, h, one_add_one_eq_two] using htwo
    · simp [x, h, sub_ne_zero]
  have hcop : Pairwise (fun m n : MaximalSpectrum R => IsCoprime m.asIdeal n.asIdeal) :=
    fun _ _ h => Ideal.isCoprime_of_isMaximal (fun he => h (MaximalSpectrum.ext he))
  obtain ⟨t, ht⟩ := Ideal.pi_quotient_surjective hcop x
  refine ⟨t, isUnit_of_residues_ne_zero _ (fun m => ?_),
    isUnit_of_residues_ne_zero _ (fun m => ?_)⟩
  · rw [ht m]
    exact (hx m).1
  · rw [map_sub, ht m]
    exact (hx m).2

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_SemilocalPivot
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unit pivots over a semilocal ring

Simultaneous lifting from the residue fields gives a unit pivot in any unimodular
column. If the residue fields have a common third element distinct from zero and
one, every shear coefficient splits as a sum of two units.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R]

private theorem lift_maximal_residues [Finite (MaximalSpectrum R)]
    (r : (m : MaximalSpectrum R) → R ⧸ m.asIdeal) :
    ∃ t : R, ∀ m, Ideal.Quotient.mk m.asIdeal t = r m :=
  Ideal.pi_quotient_surjective
    (fun _ _ h => Ideal.isCoprime_of_isMaximal (fun e => h (MaximalSpectrum.ext e))) r

private theorem unit_of_nonzero_maximal_residues (x : R)
    (hx : ∀ m : MaximalSpectrum R, Ideal.Quotient.mk m.asIdeal x ≠ 0) : IsUnit x := by
  by_contra h
  obtain ⟨I, hI, hxI⟩ := exists_max_ideal_of_mem_nonunits h
  exact hx ⟨I, hI⟩ (Ideal.Quotient.eq_zero_iff_mem.mpr hxI)

/-- Either `1` or `b` can be used for the first summand in each residue field. -/
theorem exists_unit_split_of_third_residue [Finite (MaximalSpectrum R)] {b : R}
    (hb : IsUnit b) (hb1 : IsUnit (b-1)) (μ : R) :
    ∃ t : R, IsUnit t ∧ IsUnit (μ-t) := by
  classical
  let π (m : MaximalSpectrum R) := Ideal.Quotient.mk m.asIdeal
  let r (m : MaximalSpectrum R) : R ⧸ m.asIdeal := if π m μ = 1 then π m b else 1
  obtain ⟨t, ht⟩ := lift_maximal_residues r
  refine ⟨t, unit_of_nonzero_maximal_residues t (fun m => ?_),
    unit_of_nonzero_maximal_residues _ (fun m => ?_)⟩
  · rw [ht m]
    by_cases h : π m μ = 1 <;> simp [r, h, (hb.map (π m)).ne_zero]
  · change π m (μ - t) ≠ 0
    rw [map_sub, show π m t = r m from ht m]
    by_cases h : π m μ = 1
    · have hne : π m b ≠ 1 := by simpa [sub_ne_zero] using (hb1.map (π m)).ne_zero
      simp [r, h, sub_ne_zero, Ne.symm hne]
    · simp [r, h, sub_ne_zero]

/-- A unimodular column can be pivoted by adding multiples of its lower entries
to its first entry. In residue fields where the first entry vanishes, use the
Bézout row to obtain one. In the other residue fields, use zero multiples. -/
theorem exists_semilocal_unit_pivot [Finite (MaximalSpectrum R)] {n : ℕ}
    (x a : Fin (n+1) → R) (ha : ∑ i, a i * x i = 1) :
    ∃ c : Fin n → R, IsUnit (x 0 + ∑ i, c i * x i.succ) := by
  classical
  let π (m : MaximalSpectrum R) := Ideal.Quotient.mk m.asIdeal
  obtain ⟨d, hd⟩ := lift_maximal_residues (R := R) fun m =>
    if π m (x 0) = 0 then 1 else 0
  refine ⟨fun i => d * a i.succ, unit_of_nonzero_maximal_residues _ (fun m => ?_)⟩
  change π m (x 0 + ∑ i : Fin n, d * a i.succ * x i.succ) ≠ 0
  have hm : π m d = if π m (x 0) = 0 then 1 else 0 := hd m
  simp_rw [mul_assoc, ← Finset.mul_sum, map_add, map_mul, hm]
  by_cases h : π m (x 0) = 0
  · rw [Fin.sum_univ_succ] at ha
    have he := congrArg (π m) ha
    simp only [map_add, map_mul, h, mul_zero, zero_add, map_one] at he
    simp [h, he]
  · simp [h]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionCyclotomicNodes
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.backward_mul_forward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.forward_mul_backward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.map_backward_mul_forward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.map_forward_mul_backward
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cyclotomic evaluation nodes over the two-local coefficient ring

The cyclotomic polynomial is imposed as a monic relation over a base which can already
contain roots of unity. Primitivity is checked in residue fields. Consequently distinct
nodes of each Fourier transform have unit differences, including after adjoining the jet
parameter.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial

variable {R : Type*} [CommRing R] {M m : ℕ}

noncomputable section

private theorem isUnit_odd_twoLocal {k : ℕ} (hk : Odd k) : IsUnit (k : TwoLocalBase) :=
  isUnit_natCast_protectedRationals hk.pos.ne' (by
    intro p hp
    simp only [Finset.mem_singleton] at hp
    simpa only [hp] using Nat.coprime_two_left.mpr hk)

/-- All odd integer scalars are units in the jet, in particular the binomial derivatives. -/
theorem isUnit_odd_inIntegralJet (M h : ℕ) {k : ℕ} (hk : Odd k) :
    IsUnit (k : IntegralJet M h) := by
  have hS := (isUnit_odd_twoLocal hk).map (algebraMap TwoLocalBase TwoLocalQuadratic)
  have hO := hS.map (algebraMap TwoLocalQuadratic (CyclotomicCoefficients TwoLocalQuadratic M))
  simpa using hO.map (algebraMap (CyclotomicCoefficients TwoLocalQuadratic M) (IntegralJet M h))

/-- Every divisor of the odd order supplies a unit-valued system of Fourier nodes
in precisely the jet algebra used by the integral descent. -/
theorem integralJet_axisRoot {M m : ℕ} (hM : Odd M) (hm : m ∣ M) (h : ℕ) :
    ∃ u : (IntegralJet M h)ˣ, (u : IntegralJet M h) = (jetCyclotomicCoordinate M h)^(M/m) ∧
      u^m = 1 ∧ ∀ i j : Fin m, i ≠ j → IsUnit ((u : IntegralJet M h)^i.val - (u : IntegralJet M h)^j.val) := by
  have hξ := cyclotomicCoordinate_isRoot TwoLocalQuadratic M
    (algebraMap (CyclotomicCoefficients TwoLocalQuadratic M) (IntegralJet M h))
  obtain ⟨hpow, hsep⟩ := cyclotomicNodePowers hξ hM.pos
    (isUnit_odd_inIntegralJet M h hM) hm
  obtain ⟨u, hu⟩ := IsUnit.of_pow_eq_one hpow (Nat.pos_of_dvd_of_pos hm hM.pos).ne'
  exact ⟨u, hu, Units.ext (by simpa only [Units.val_pow_eq_pow_val, Units.val_one, hu] using hpow),
    by simpa only [hu] using hsep⟩

/-- All coefficient and jet extensions are finite over the preceding semilocal ring. -/
theorem integralJet_semilocal (M h : ℕ) : Finite (MaximalSpectrum (IntegralJet M h)) := by
  let : Finite (MaximalSpectrum TwoLocalBase) :=
    finite_maximalSpectrum_protectedRationals (by simp [Nat.prime_two])
  let := (cyclotomic.monic 3 TwoLocalBase).finite_adjoinRoot
  let := finite_maximalSpectrum_of_finite_algebra TwoLocalBase TwoLocalQuadratic
  let := (cyclotomic.monic M TwoLocalQuadratic).finite_adjoinRoot
  let := finite_maximalSpectrum_of_finite_algebra TwoLocalQuadratic (CyclotomicCoefficients TwoLocalQuadratic M)
  let := (monic_X_pow (R := CyclotomicCoefficients TwoLocalQuadratic M) h).finite_adjoinRoot
  exact finite_maximalSpectrum_of_finite_algebra (CyclotomicCoefficients TwoLocalQuadratic M) (IntegralJet M h)

theorem jetCubeRoot_isRoot (M h : ℕ) :
    (cyclotomic 3 (IntegralJet M h)).IsRoot (jetCubeRoot M h) :=
  cyclotomicCoordinate_isRoot _ _ _

/-- Each shear coefficient in the two-local jet is a sum of two units. In each
residue field one and the nontrivial cube root give two choices for the first unit. -/
theorem integralJet_unit_split (M h : ℕ) (x : IntegralJet M h) :
    ∃ s : IntegralJet M h, IsUnit s ∧ IsUnit (x-s) := by
  let := integralJet_semilocal M h
  obtain ⟨hpow, hsep⟩ := cyclotomicNodePowers (jetCubeRoot_isRoot M h) (by decide)
    (isUnit_odd_inIntegralJet M h (by decide : Odd 3)) (dvd_refl 3)
  apply exists_unit_split_of_third_residue (b := jetCubeRoot M h) _ _ x
  · apply IsUnit.of_pow_eq_one (n := 3) _ (by decide)
    simpa using hpow
  · simpa using hsep (1 : Fin 3) 0 (by decide)

end

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoJetCoordinates
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two-coordinate encoding of the jets at two -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial

/-- The coordinates on the quadratic order are the coefficients of one and the cube root. -/
theorem atTwoCoefficientEncoding_bijective :
    Function.Bijective (fun u : Fin 2 → TwoLocalBase =>
      algebraMap TwoLocalBase TwoLocalQuadratic (u 0) + AdjoinRoot.root (cyclotomic 3 TwoLocalBase) *
        algebraMap TwoLocalBase TwoLocalQuadratic (u 1)) :=
  quadratic_root_coordinates_bijective (cyclotomic.monic 3 TwoLocalBase)
    (by rw [natDegree_cyclotomic]; decide)

/-- Fixed linear assembly around three ordinary products in the two-local jet. -/
theorem atTwoJetCircuitsOver {M h : ℕ} (hM : 0 < M) (hh : 0 < h) :
    JetCircuitsOver (algebraMap TwoLocalBase TwoLocalQuadratic) (AdjoinRoot.root (cyclotomic 3 TwoLocalBase))
      (cyclotomic M TwoLocalQuadratic) M.totient h := by
  simpa only [map_cyclotomic] using (eisenstein_cyclotomicJet_circuits TwoLocalBase hM hh).toOver

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoPrimeBlockBasis
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Frequency blocks in the two-orbit prime-axis change of basis

A basis of eigenvectors determines an internal sum of the frequency modules.
Their bases can therefore be changed independently. The off-frequency
coordinates vanish in both directions over rings with separated roots.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Module Submodule

variable {R M T C : Type*} [CommRing R] [AddCommGroup M] [Module R M] {m : ℕ}

/-- Coordinates of an eigenvector vanish in rows belonging to other frequencies.
Applying this to either basis proves that both basis changes are block diagonal. -/
theorem eigenBasis_repr_eq_zero {ι κ : Type*} (σ : Module.End R M) (val : κ → R)
    (hs : ∀ i j, i ≠ j → IsUnit (val i - val j)) (freq : ι → κ)
    (b : Basis ι R M) (hb : ∀ a, σ (b a) = val (freq a) • b a)
    {j : κ} (a : ι) (hja : j ≠ freq a) {x : M} (hx : σ x = val j • x) :
    b.repr x a = 0 := by
  classical
  let row := b.coord a
  have hr : row.comp σ = val (freq a) • row := by
    apply b.ext
    intro i
    by_cases he : i = a
    · subst i
      simp [row, hb]
    · simp [row, hb, Basis.coord_apply, Basis.repr_self, he]
  have h := LinearMap.congr_fun hr x
  change row (σ x) = val (freq a) * row x at h
  rw [hx, map_smul, smul_eq_mul] at h
  apply (hs j (freq a) hja).mul_right_eq_zero.mp
  exact (sub_mul _ _ _).trans (sub_eq_zero.mpr h)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionJetRoots
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Root lifting at the two deformation endpoints

The simple-root step works over any commutative ring with a nilpotent parameter.
The congruences below are modulo the parameter itself, even if the coefficient ring
has other nilpotents. We apply the step at the split endpoint and at the original
quadratic and binomial generators.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial

variable {R : Type*} [CommRing R]

private theorem nilpotent_of_parameter_dvd {z x : R} (hz : IsNilpotent z) (hx : z ∣ x) :
    IsNilpotent x := by
  obtain ⟨k, rfl⟩ := hx
  exact (Commute.all _ _).isNilpotent_mul_right hz

/-- The coordinate of a finite jet is nilpotent. This also covers its image in every
algebra over the jet ring by mapping the nilpotence identity. -/
theorem jetParameter_nilpotent (R : Type*) [CommRing R] (h : ℕ) :
    IsNilpotent (AdjoinRoot.root ((X : R[X]) ^ h)) := by
  exact ⟨h, by simpa using AdjoinRoot.eval₂_root ((X : R[X]) ^ h)⟩

/-- Lift a simple root uniquely through a nilpotent principal ideal. -/
theorem existsUnique_root_congr {z x : R} (hz : IsNilpotent z) (p : R[X])
    (hx : z ∣ p.eval x) (hd : IsUnit (p.derivative.eval x)) :
    ∃! y : R, z ∣ y - x ∧ p.eval y = 0 := by
  have hnil := nilpotent_of_parameter_dvd hz hx
  obtain ⟨y, ⟨hy, hroot⟩, unique⟩ :=
    p.existsUnique_nilpotent_sub_and_aeval_eq_zero (x := x)
      (by simpa only [coe_aeval_eq_eval] using hnil)
      (by simpa only [coe_aeval_eq_eval] using hd)
  change p.eval y = 0 at hroot
  have hy' : IsNilpotent (y - x) := by simpa using hy.neg
  obtain ⟨c, hc⟩ := exists_mul_sq_add_linear_part_eq_eval_add p x (y - x)
  rw [add_sub_cancel, hroot] at hc
  have hu : IsUnit (p.derivative.eval x + c * (y - x)) :=
    ((Commute.all _ _).isNilpotent_mul_left hy').isUnit_add_left_of_commute hd (.all _ _)
  have hfac : (p.derivative.eval x + c * (y - x)) * (y - x) = -p.eval x := by
    linear_combination hc
  refine ⟨y, ⟨hu.dvd_mul_left.mp (hfac ▸ dvd_neg.mpr hx), hroot⟩, ?_⟩
  rintro y' ⟨hmod, hzero⟩
  exact unique y' ⟨by simpa using (nilpotent_of_parameter_dvd hz hmod).neg, hzero⟩

/-- Lift the quadratic root when the constant term changes from `ρ*a` to `ρ*(a+z)`. -/
theorem quadraticRootLift {z a ρ u : R} (hz : IsNilpotent z)
    (hu : u^2 + u + ρ*a = 0) (hd : IsUnit (2*u+1)) :
    ∃! v : R, z ∣ v-u ∧ v^2 + v + ρ*(a+z) = 0 := by
  let p : R[X] := X^2 + X + C (ρ * (a+z))
  have he (x : R) : p.eval x = x^2 + x + ρ*(a+z) := by simp [p]
  have hd' : IsUnit (p.derivative.eval u) := by
    simpa [p, derivative_X_pow, one_add_one_eq_two] using hd
  have he' : p.eval u = z*ρ := by rw [he]; linear_combination hu
  simpa only [he] using existsUnique_root_congr hz p (he' ▸ dvd_mul_right z ρ) hd'

/-- At zero the two quadratic roots lift with unit difference. -/
theorem quadraticRootsAtZero (z ρ : R) (hz : IsNilpotent z) :
    ∃ a b : R, z ∣ a ∧ z ∣ b+1 ∧
      a^2+a+ρ*z = 0 ∧ b^2+b+ρ*z = 0 ∧ IsUnit (a-b) := by
  obtain ⟨a, ⟨ha, ea⟩, _⟩ := quadraticRootLift (a := 0) (ρ := ρ) (u := 0) hz (by simp) (by simp)
  obtain ⟨b, ⟨hb, eb⟩, _⟩ := quadraticRootLift (a := 0) (ρ := ρ) (u := -1) hz (by ring)
    (by simpa only [mul_neg, mul_one, show -(2:R)+1 = -1 by ring] using isUnit_one.neg)
  simp only [sub_zero, zero_add] at ha ea eb
  rw [sub_neg_eq_add] at hb
  refine ⟨a, b, ha, hb, ea, eb, ?_⟩
  have : IsNilpotent (a-(b+1)) := nilpotent_of_parameter_dvd hz (dvd_sub ha hb)
  convert! this.isUnit_one_add using 1
  all_goals try with_reducible_and_instances rfl
  ring

/-- The derivative at the original quadratic generator squares to the discriminant. -/
theorem quadraticDerivative_isUnit {ρ u : R} (hu : u^2+u+ρ=0) (hdisc : IsUnit (1-4*ρ)) :
    IsUnit (2*u+1) := by
  apply (isUnit_pow_iff (n := 2) (by decide)).mp
  rwa [show (2*u+1)^2 = 1-4*ρ by linear_combination 4 * hu]

/-- The original quadratic generator has a unique lift at the endpoint one. -/
theorem quadraticRootAtOne {z ρ u : R} (hz : IsNilpotent z) (hu : u^2+u+ρ=0)
    (hderiv : IsUnit (2*u+1)) : ∃! v : R, z ∣ v-u ∧ v^2+v+ρ*(1+z)=0 :=
  quadraticRootLift hz (by simpa using hu) hderiv

/-- The unique root near one of a perturbed binomial is a unit. -/
theorem binomialRootLift {z v : R} (hz : IsNilpotent z) (m : ℕ) (hm : IsUnit (m : R))
    (hv : z ∣ v-1) : ∃! w : R, z ∣ w-1 ∧ w^m=v ∧ IsUnit w := by
  let p : R[X] := X^m - C v
  have he (x : R) : p.eval x = x^m-v := by simp [p]
  have hd : IsUnit (p.derivative.eval 1) := by simpa [p, derivative_X_pow] using hm
  have he₁ : z ∣ p.eval 1 := by simpa only [he, one_pow, neg_sub] using (dvd_neg.mpr hv)
  obtain ⟨w, ⟨hw, hw'⟩, unique⟩ := existsUnique_root_congr hz p he₁ hd
  have hu := (nilpotent_of_parameter_dvd hz hw).isUnit_add_one
  refine ⟨w, ⟨hw, sub_eq_zero.mp ((he w) ▸ hw'), by simpa using hu⟩, ?_⟩
  rintro w' ⟨hw', he', _⟩
  exact unique w' ⟨hw', by rw [he, he', sub_self]⟩

/-- The binomial is split near zero by scaling its roots of unity by this unit. -/
theorem binomialScalingAtZero (z β : R) (hz : IsNilpotent z) (m : ℕ) (hm : IsUnit (m : R)) :
    ∃ w : Rˣ, z ∣ (w:R)-1 ∧ (w:R)^m = 1+(β-1)*z := by
  obtain ⟨w, ⟨hw, he, hu⟩, _⟩ := binomialRootLift (v := 1+(β-1)*z) hz m hm
    ⟨β-1, by ring⟩
  exact ⟨hu.unit, hw, he⟩

/-- Near one the same operation transports the binomial with constant term `β`. -/
theorem binomialScalingAtOne (z : R) (β : Rˣ) (hz : IsNilpotent z) (m : ℕ)
    (hm : IsUnit (m : R)) :
    ∃ w : Rˣ, z ∣ (w:R)-1 ∧ (β:R) * (w:R)^m = 1+((β:R)-1)*(1+z) := by
  obtain ⟨w, ⟨hw, he, hu⟩, _⟩ :=
    binomialRootLift (v := 1 + (↑β⁻¹ : R)*((β:R)-1)*z) hz m hm
      ⟨(↑β⁻¹ : R)*((β:R)-1), by ring⟩
  refine ⟨hu.unit, hw, ?_⟩
  rw [hu.unit_spec, he, mul_add, ← mul_assoc, ← mul_assoc, β.mul_inv]
  ring

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionBinomialIso
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Binomial factors at the endpoints of the integral convolution deformation

A unit scaling identifies two binomial algebras when the ratio of their
parameters is its m-th power. At the split endpoint, evaluation in the
power basis has Vandermonde matrix.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial

variable {R : Type*} [CommRing R]

/-- At the original endpoint the binomial component is identified with its
undeformed algebra by a scaling congruent to one modulo the jet parameter. -/
theorem binomialAxisAtOne (z : R) (β : Rˣ) (hz : IsNilpotent z) (m : ℕ)
    (hm : IsUnit (m : R)) :
    ∃ w : Rˣ, z ∣ (w : R) - 1 ∧
      ∃ e : BinomialAxis m (1 + ((β : R) - 1) * (1 + z)) ≃ₐ[R] BinomialAxis m (β : R),
        e (AdjoinRoot.root _) = algebraMap R _ (w : R) * AdjoinRoot.root _ := by
  obtain ⟨w, hw, he⟩ := binomialScalingAtOne z β hz m hm
  exact ⟨w, hw, binomialScaleEquiv m w he, binomialScaleEquiv_root m w he⟩

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionDeformationSplit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Split-grid evaluation for the integral deformation

The two quadratic nodes and the scaled roots of the binomial provide one square Vandermonde
matrix each. Their tensor grid diagonalizes the long-jet product. Its inverse and the
linear readback at one recover all short-jet output coefficients.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Matrix
open scoped Kronecker BigOperators

variable {R A σ : Type*} [CommRing R] [CommRing A] [Fintype σ] [DecidableEq σ]

private theorem unit_det_nodes {n : ℕ} (v : Fin n → A)
    (hv : Pairwise (fun i j => IsUnit (v i - v j))) : IsUnit (vandermonde v).det := by
  rw [det_vandermonde, IsUnit.prod_univ_iff]
  intro i
  exact IsUnit.prod_iff.mpr (fun _ hj => hv (Finset.mem_Ioi.mp hj).ne')

theorem interpolation_evaluation (m : σ → ℕ) (u : σ → Fin 2 → A) (y : ∀ i, Fin (m i) → A)
    (hu : ∀ i, Pairwise (fun j k => IsUnit (u i j - u i k)))
    (hy : ∀ i, Pairwise (fun j k => IsUnit (y i j - y i k))) :
    interpolationGrid m u y * evaluationGrid m u y = 1 := by
  unfold interpolationGrid evaluationGrid
  rw [← gridTensor_mul]
  simp only [← mul_kronecker_mul, nonsing_inv_mul _ (unit_det_nodes _ (hu _)),
    nonsing_inv_mul _ (unit_det_nodes _ (hy _)), one_kronecker_one, gridTensor_one]

theorem evaluationGrid_mul (φ : R[X] →+* A) (ρ β : σ → R) (m : σ → ℕ)
    (u : σ → Fin 2 → A) (y : ∀ i, Fin (m i) → A)
    (hu : ∀ i j, (u i j)^2 = -u i j - φ (C (ρ i)*X))
    (hy : ∀ i j, (y i j)^(m i) = φ (binomial (β i)))
    (x₁ x₂ : Address m → A) :
    (evaluationGrid m u y) *ᵥ multiply (fun a b c => φ (integralCoeff ρ β m a b c)) x₁ x₂ =
      ((evaluationGrid m u y) *ᵥ x₁) * ((evaluationGrid m u y) *ᵥ x₂) := by
  let E := evaluationGrid m u y
  have hE (s a b : Address m) :
      ∑ k, φ (integralCoeff ρ β m a b k) * E s k = E s a * E s b :=
    integral_normal_form φ ρ β m (fun i => u i (s i).1) (fun i => y i (s i).2)
      (fun i => hu _ _) (fun i => hy _ _) a b
  funext s
  change (∑ k, E s k * (∑ a, ∑ b, x₁ a * x₂ b * φ (integralCoeff ρ β m a b k))) =
    (∑ a, E s a * x₁ a) * ∑ b, E s b * x₂ b
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ k, (x₁ a * x₂ b) * (φ (integralCoeff ρ β m a b k) * E s k) := by
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by rw [← Finset.mul_sum, hE]; ring

/-- Multiply at the split points and apply the inverse tensor transform to recover the
product coefficients for any specialization admitting these nodes. -/
theorem interpolate_pointwise (φ : R[X] →+* A) (ρ β : σ → R) (m : σ → ℕ)
    (u : σ → Fin 2 → A) (y : ∀ i, Fin (m i) → A)
    (hu : ∀ i j, (u i j)^2 = -u i j - φ (C (ρ i)*X))
    (hy : ∀ i j, (y i j)^(m i) = φ (binomial (β i)))
    (hdu : ∀ i, Pairwise (fun j k => IsUnit (u i j - u i k)))
    (hdy : ∀ i, Pairwise (fun j k => IsUnit (y i j - y i k)))
    (x₁ x₂ : Address m → A) :
    interpolationGrid m u y *ᵥ ((evaluationGrid m u y *ᵥ x₁) * (evaluationGrid m u y *ᵥ x₂)) =
      multiply (fun a b k => φ (integralCoeff ρ β m a b k)) x₁ x₂ := by
  rw [← evaluationGrid_mul φ ρ β m u y hu hy, mulVec_mulVec,
    interpolation_evaluation m u y hdu hdy, one_mulVec]


end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionQuadraticIso
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.blockCongr_tprod_tmul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisInvMatrix_mul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisMatrix_mul_inv _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationEquiv_basis _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationHom_basis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The quadratic algebra on each deformation axis

The defining quotient has coordinates in the basis `1, U`. Evaluation at two roots
whose difference is invertible identifies it with a product. At the other endpoint,
a new generator congruent to the old one modulo the nilpotent parameter gives an
invertible basis change.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial
open scoped QuadraticAlgebra

variable {R : Type*} [CommRing R]

/-- At one, the unique lifted generator gives the quadratic part of the isomorphism
from the deformed algebra to the original algebra. -/
theorem exists_quadraticAxisChangeAtOne (z ρ : R) (hz : IsNilpotent z)
    (hdisc : IsUnit (1-4*ρ)) :
    ∃ e : QuadraticAxis (ρ*(1+z)) ≃ₐ[R] QuadraticAxis ρ,
      algebraMap R _ z ∣ e (AdjoinRoot.root (quadraticAxisPoly (ρ*(1+z)))) -
        AdjoinRoot.root (quadraticAxisPoly ρ) := by
  let ι := algebraMap R (QuadraticAxis ρ)
  have hdisc' : IsUnit (1 - 4 * ι ρ) := by
    simpa only [map_sub, map_one, map_mul, map_ofNat] using hdisc.map ι
  have hroot := quadraticAxis_root_relation ρ
  obtain ⟨v, ⟨hc, hv⟩, _⟩ := quadraticRootAtOne (hz.map ι) hroot
    (quadraticDerivative_isUnit hroot hdisc')
  have hv' : v^2 + v + ι (ρ*(1+z)) = 0 := by simpa [ι] using hv
  exact ⟨quadraticAxisChange hz v hv' hc, by rwa [quadraticAxisChange_root]⟩

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionDeformationBlock
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The tensor product of the integral summand's axis algebras

The monomials in the quadratic and binomial generators give a basis for the summand. In
this basis, every multiplication is given by the products of the axis structure constants.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial TensorProduct Module
open scoped BigOperators

variable {R A σ : Type*} [CommRing R] [CommRing A]

private theorem repr_of_sum_smul {B κ : Type*} [Fintype κ] [CommRing B] [Algebra A B]
    (basis : Basis κ A B) (x : B) (v : κ → A) (h : ∑ j, v j • basis j = x) (k : κ) :
    basis.repr x k = v k := by
  have hv : basis.equivFun.symm v = x := by rwa [Basis.equivFun_symm_apply]
  exact congrFun ((basis.equivFun.symm_apply_eq).mp hv).symm k

theorem quadraticBasis_repr_mul (φ : R[X] →+* A) (ρ : R) (a b k : Fin 2) :
    let B := quadraticBasis (φ (C ρ * X))
    B.repr (B a * B b) k = φ (quadraticCoeff ρ a b k) := by
  dsimp only
  let c := φ (C ρ * X)
  let g := algebraMap A (QuadraticAxis c)
  let u := AdjoinRoot.root (quadraticAxisPoly c)
  have h := quadraticAxis_root_relation c
  have hu : u^2 = -u - (g.comp φ) (C ρ * X) := by
    change u^2 + u + g c = 0 at h
    change u^2 = -u - g c
    linear_combination h
  apply repr_of_sum_smul
  simpa only [Algebra.smul_def, quadraticBasis_apply, RingHom.comp_apply] using
    quadratic_normal_form (g.comp φ) ρ u hu a b

theorem binomialBasis_repr_mul [Nontrivial A] (φ : R[X] →+* A) (β : R)
    {m : ℕ} (hm : 0 < m) (a b k : Fin m) :
    let B := binomialBasis hm (φ (binomial β))
    B.repr (B a * B b) k = φ (binomialCoeff β a b k) := by
  dsimp only
  let e := φ (binomial β)
  let g := algebraMap A (BinomialAxis m e)
  let y := AdjoinRoot.root ((X : A[X])^m - C e)
  apply repr_of_sum_smul
  simpa only [Algebra.smul_def, binomialBasis_apply, RingHom.comp_apply] using
    binomial_normal_form (g.comp φ) β y (binomialAxis_root_pow m e) a b

variable [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- The structure constants in the tensor product's actual power basis agree with
the polynomials reduced on each axis. -/
theorem blockBasis_repr_mul [Nontrivial A] (φ : R[X] →+* A) (ρ β : σ → R)
    (m : σ → ℕ) (hm : ∀ i, 0 < m i) (a b k : Address m) :
    let B := blockBasis m hm (fun i => φ (C (ρ i)*X)) (fun i => φ (binomial (β i)))
    B.repr (B a * B b) k = φ (integralCoeff ρ β m a b k) := by
  dsimp only
  simp only [blockBasis, Basis.piTensorProduct_apply, PiTensorProduct.tprod_mul_tprod,
    Basis.piTensorProduct_repr_tprod_apply, Pi.mul_apply, Basis.tensorProduct_apply',
    Algebra.TensorProduct.tmul_mul_tmul, integralCoeff, map_prod, map_mul]
  apply Finset.prod_congr rfl
  intro i _
  rw [Basis.tensorProduct_repr_tmul_apply _ _ _ _ (k i).1 (k i).2,
    quadraticBasis_repr_mul, binomialBasis_repr_mul, smul_eq_mul, mul_comm]

/-- Full block multiplication in coordinates at an arbitrary specialization. -/
theorem blockBasis_mul [Nontrivial A] (φ : R[X] →+* A) (ρ β : σ → R)
    (m : σ → ℕ) (hm : ∀ i, 0 < m i) :
    let B := blockBasis m hm (fun i => φ (C (ρ i)*X)) (fun i => φ (binomial (β i)))
    ∀ x y, B.equivFun (x*y) = multiply (fun a b k => φ (integralCoeff ρ β m a b k))
      (B.equivFun x) (B.equivFun y) := by
  intro B x y
  let T := Block m (fun i => φ (C (ρ i)*X)) (fun i => φ (binomial (β i)))
  let : IsScalarTower A T T := IsScalarTower.right (R := A) (A := T)
  let : SMulCommClass A T T := Algebra.to_smulCommClass (R := A) (A := T)
  funext k
  calc
    _ = B.equivFun ((∑ a, (B.repr x a) • B a) * (∑ b, (B.repr y b) • B b)) k := by
      rw [B.sum_repr, B.sum_repr]
    _ = _ := by
      change B.coord k _ = _
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, map_sum, multiply]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [smul_mul_smul_comm, map_smul, smul_eq_mul, Basis.coord_apply]
      rw [show B.repr (B a * B b) k = _ from blockBasis_repr_mul φ ρ β m hm a b k]
      rfl

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_ConvolutionPrimeQuadratic
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quadratic deformation on the prime axes at two

For a prime of residue three modulo four the quadratic period parameter is the integer
`(p + 1) / 4` and the discriminant is `-p`. This makes the endpoint constructions
available in every finite jet over the two-local coefficient ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial

variable {p : ℕ}

/-- The division by four is performed on integers before passing to the coefficient ring. -/
theorem primeAxis_discriminant (R : Type*) [CommRing R] (hp : p % 4 = 3) :
    1 - 4 * (((p+1)/4 : ℕ) : R) = -(p : R) := by
  have h : 4 * ((p+1)/4) = p+1 := by omega
  have h' : (4 : R) * (((p+1)/4 : ℕ) : R) = (p : R)+1 := by
    simpa using congrArg (Nat.cast : ℕ → R) h
  rw [h']
  abel

/-- The prime, the binomial derivative and the quadratic discriminant are units
in the jet coefficient ring. -/
theorem primeAxis_jet_units (M h : ℕ) (hp : p % 4 = 3) :
    IsUnit (p : IntegralJet M h) ∧ IsUnit (((p-1)/2 : ℕ) : IntegralJet M h) ∧
      IsUnit (1 - 4 * (((p+1)/4 : ℕ) : IntegralJet M h)) := by
  obtain ⟨hp', hm⟩ := primeAxis_odd_parameters hp
  have pu := isUnit_odd_inIntegralJet M h hp'
  exact ⟨pu, isUnit_odd_inIntegralJet M h hm, by rw [primeAxis_discriminant (IntegralJet M h) hp]; exact pu.neg⟩

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficients of the prime-axis presentation at two

The prime-axis factorization is formed over the cyclotomic order before
extending scalars to either jet. Every divisor of its odd conductor
supplies separated Fourier nodes in the order itself.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial

variable {M m : ℕ}

/-- A positive-length jet over the cyclotomic order remains nontrivial. -/
theorem atTwoJet_nontrivial {h : ℕ} (hM : 0 < M) (hh : 0 < h) :
    Nontrivial (IntegralJet M h) := by
  let : Nontrivial (CyclotomicCoefficients TwoLocalQuadratic M) :=
    atTwoCoefficients_nontrivial hM
  apply adjoinRoot_nontrivial_of_monic_Q556_p1 (monic_X_pow h)
  rw [degree_X_pow]
  exact_mod_cast hh

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeCRT
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawMonomialBasis_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.binomialPresentation_root _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.blockCongr_tprod_tmul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisInvMatrix_mul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisMatrix_mul_inv _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationEquiv_basis _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationHom_basis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Splitting the scalar factor on a prime cyclic axis

Evaluation at one and reduction modulo the prime cyclotomic polynomial split the cyclic algebra
when the prime is a unit. In the two nonzero orbits, only the two constant frequencies interact
with the coefficient at the zero address.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Module
open scoped BigOperators

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime]

theorem primeCyclicBasis_add [Nontrivial R] (a b : ZMod p) :
    primeCyclicBasis R p (a+b) = primeCyclicBasis R p a * primeCyclicBasis R p b := by
  have h : AdjoinRoot.root ((X : R[X])^p - C 1) ^ p = 1 := by
    simpa using binomialAxis_root_pow p (1:R)
  simpa only [primeCyclicBasis_apply, AddChar.zmodChar_apply] using (AddChar.zmodChar p h).map_add_eq_mul a b

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeMatrix
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.backward_mul_forward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.forward_mul_backward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.map_backward_mul_forward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.map_forward_mul_backward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawMonomialBasis_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.binomialPresentation_root _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.blockCongr_tprod_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cyclic columns of the prime-axis transform

The scalar coordinate and the quadratic-binomial monomials label the output
rows. Products of columns have the same structure constants as the original
endpoint of the deformation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial TensorProduct Module Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R] [Nontrivial R] {m p : ℕ} {ρ β : R}

theorem primeAxisActiveBasis_repr_mul (hm : 0 < m) (a b k : Fin 2 × Fin m) :
    let B := primeAxisActiveBasis hm ρ β
    B.repr (B a * B b) k = primeAxisActiveCoeff ρ β a b k := by
  dsimp only
  rcases k with ⟨i,j⟩
  let φ : R[X] →+* R := Polynomial.evalRingHom (1 : R)
  have hc : φ (C ρ * X) = ρ := by simp [φ]
  have hb : φ (binomial β) = β := by simp [φ, binomial]
  have hq := quadraticBasis_repr_mul φ ρ a.1 b.1 i
  have hy := binomialBasis_repr_mul φ β hm a.2 b.2 j
  dsimp only at hq hy
  rw [hc] at hq
  rw [hb] at hy
  simp only [primeAxisActiveBasis, Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul,
    Basis.tensorProduct_repr_tmul_apply, hq, hy, smul_eq_mul, primeAxisActiveCoeff, eval_mul]
  exact mul_comm ..

variable [Fact p.Prime]
variable (hm : 0 < m) (e : BinomialAxis p (1 : R) ≃ₐ[R] R × (QuadraticAxis ρ ⊗[R] BinomialAxis m β))

theorem primeAxisMatrix_none (a : ZMod p) : primeAxisMatrix hm e none a =
    (e (primeCyclicBasis R p a)).1 := by
  simp [primeAxisMatrix, LinearMap.toMatrix_apply]

theorem primeAxisMatrix_some (a : ZMod p) (k : Fin 2 × Fin m) :
    primeAxisMatrix hm e (some k) a = (primeAxisActiveBasis hm ρ β).repr (e (primeCyclicBasis R p a)).2 k := by
  simp [primeAxisMatrix, LinearMap.toMatrix_apply]

theorem primeAxisMatrix_add_some (a b : ZMod p) (k : Fin 2 × Fin m) :
    primeAxisMatrix hm e (some k) (a+b) = multiply (primeAxisActiveCoeff ρ β)
      (fun j => primeAxisMatrix hm e (some j) a) (fun j => primeAxisMatrix hm e (some j) b) k := by
  let B := primeAxisActiveBasis hm ρ β
  let x := (e (primeCyclicBasis R p a)).2
  let y := (e (primeCyclicBasis R p b)).2
  simp only [primeAxisMatrix_some, primeCyclicBasis_add, map_mul, Prod.snd_mul]
  change B.coord k (x*y) = _
  calc
    _ = B.coord k ((∑ i, B.repr x i • B i) * (∑ j, B.repr y j • B j)) := by
      rw [B.sum_repr, B.sum_repr]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
        smul_eq_mul, Basis.coord_apply, B, primeAxisActiveBasis_repr_mul, multiply, x, y]
      exact Finset.sum_comm

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeAxis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawMonomialBasis_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.binomialPresentation_root _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.blockCongr_tprod_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The prime-axis transform over the cyclotomic coefficient order at two

Select the separated roots and the two-orbit presentation over the coefficient
order. Applying a coefficient homomorphism then gives the very same transform
in either jet, including its inverse and the undeformed multiplication law.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Module TensorProduct Matrix

local notation:max "O₂ " M:arg => CyclotomicCoefficients TwoLocalQuadratic M

namespace AtTwoPrimeAxis

variable {M p : ℕ} [Fact p.Prime] {hM : Odd M} {hp : p % 4 = 3} {hp7 : 7 ≤ p}
  (a : AtTwoPrimeAxis M p hM hp hp7)

local notation "mₚ" => (p-1)/2
local notation "ρₚ" => (((p+1)/4 : ℕ) : O₂ M)

@[simp] theorem forward_none (g : ZMod p) : a.forward none g = 1 := by
  let := atTwoCoefficients_nontrivial hM.pos
  change primeAxisMatrix _ _ none g = 1
  rw [primeAxisMatrix_none, equiv, primeAxisProductEquiv, AlgEquiv.trans_apply, primeCyclicCRT_basis]
  rfl

theorem forward_add_some (g t : ZMod p) (k : Fin 2 × Fin mₚ) :
    a.forward (some k) (g+t) = multiply (primeAxisActiveCoeff ρₚ (a.beta : O₂ M))
      (fun j => a.forward (some j) g) (fun j => a.forward (some j) t) k := by
  let := atTwoCoefficients_nontrivial hM.pos
  exact primeAxisMatrix_add_some _ _ g t k

section Map

variable {S : Type*} [CommRing S] (φ : O₂ M →+* S)

@[simp] theorem map_forward_none (g : ZMod p) : a.forward.map φ none g = 1 := by
  simp [Matrix.map_apply]

private theorem map_activeCoeff {m : ℕ} (ρ β : O₂ M) (i j k : Fin 2 × Fin m) :
    φ (primeAxisActiveCoeff ρ β i j k) = primeAxisActiveCoeff (φ ρ) (φ β) i j k := by
  simp only [primeAxisActiveCoeff, quadraticCoeff, binomialCoeff, binomial, eval_mul]
  split_ifs <;> simp

/-- Scalar extension preserves the cyclic column law on the nonscalar rows, with
both deformation parameters transported along the same coefficient map. -/
theorem map_forward_add_some (g t : ZMod p) (k : Fin 2 × Fin mₚ) :
    a.forward.map φ (some k) (g+t) = multiply (primeAxisActiveCoeff (φ ρₚ) (φ (a.beta : O₂ M)))
      (fun j => a.forward.map φ (some j) g) (fun j => a.forward.map φ (some j) t) k := by
  simpa only [Matrix.map_apply, map_multiply, Function.comp_def, map_activeCoeff] using
    congrArg φ (a.forward_add_some g t k)

end Map

end AtTwoPrimeAxis

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeFrequency
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The residual prime-axis frequency blocks

After transforming the two signed orbits, the scalar row is grouped with
the two rows at frequency zero. Every other block consists of its two
active rows.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

variable {m : ℕ}

/-- At most three wires occur in each residual block in either direction. -/
theorem card_primeAxisFrequency (hm : 0 < m) (j : Fin m) :
    Fintype.card {a // primeAxisFrequency hm a = j} = if j.val = 0 then 3 else 2 := by
  by_cases hj : j.val = 0
  · have he : j = ⟨0,hm⟩ := Fin.ext hj
    subst j
    simpa using Fintype.card_congr (primeAxisZeroFiber hm)
  · simpa [hj] using Fintype.card_congr (primeAxisNonzeroFiber hm j hj)

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeRawFourier
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.binomialPresentation_root _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.blockCongr_tprod_tmul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisInvMatrix_mul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisMatrix_mul_inv _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationEquiv_basis _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationHom_basis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Signed-orbit Fourier coordinates on the full prime cyclic algebra

The monomial at the zero residue stays in place. On each of the two signed
orbits, synthesis uses the negative-sign Fourier matrix and analysis uses
the positive-sign Fourier matrix divided by the orbit length.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix Module Polynomial
open scoped BigOperators Kronecker

variable (R : Type*) [CommRing R] {p : ℕ} [Fact p.Prime] (C : PrimeAxisCosets p)

variable {R} {m : ℕ}

local notation "mₚ" => ((p-1)/2 : ℕ)
variable (R) [Nontrivial R]

variable (u : Rˣ) (hm : IsUnit (((p-1)/2 : ℕ) : R)) (hu : u^((p-1)/2) = 1)
variable (hs : ∀ i j : Fin ((p-1)/2), i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))

/-- Synthesis from Fourier coordinates, before the permutation to residue order. -/
theorem atTwoRawFourier_synthesis :
    (atTwoRawMonomialBasis R C).toMatrix (atTwoRawFourierBasis R C u hm hu hs) =
      atTwoRawTransform (dftMatrix mₚ (↑u⁻¹ : R)) := by
  let b := atTwoRawMonomialBasis R C
  let D := atTwoRawTransform (dftMatrix mₚ (↑u⁻¹ : R))
  ext i j
  rw [Basis.toMatrix_apply, atTwoRawFourierBasis, Basis.map_apply, Matrix.toLinearEquiv_apply]
  simpa only [LinearMap.toMatrix_apply] using congrArg (fun M => M i j) (LinearMap.toMatrix_toLin b b D)

/-- Analysis into Fourier coordinates, after the permutation from residue order. -/
theorem atTwoRawFourier_analysis :
    (atTwoRawFourierBasis R C u hm hu hs).toMatrix (atTwoRawMonomialBasis R C) =
      atTwoRawTransform ((↑hm.unit⁻¹ : R) • dftMatrix mₚ (u:R)) := by
  apply Matrix.left_inv_eq_left_inv _ (rawInverse R u hm hu hs)
  rw [← atTwoRawFourier_synthesis R C u hm hu hs, Basis.toMatrix_mul_toMatrix_flip]

private theorem rawFourier_expansion (i : AtTwoRawIndex mₚ) :
    atTwoRawFourierBasis R C u hm hu hs i =
      ∑ k, atTwoRawTransform (dftMatrix mₚ (↑u⁻¹ : R)) k i • atTwoRawMonomialBasis R C k :=
  by rw [atTwoRawFourierBasis, Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self]

@[simp] theorem atTwoRawFourierBasis_inl (v : PUnit) :
    atTwoRawFourierBasis R C u hm hu hs (.inl v) = 1 := by
  rw [rawFourier_expansion, Fintype.sum_sum_type]
  simp [atTwoRawTransform, primeCyclicBasis_apply]

theorem atTwoRawFourierBasis_inr (c : Bool) (j : Fin mₚ) :
    atTwoRawFourierBasis R C u hm hu hs (.inr (c,j)) =
      ∑ t : Fin mₚ, (↑((u^j.val)⁻¹) : R)^t.val • primeCyclicBasis R p (C.equiv (c,t)) := by
  rw [rawFourier_expansion, Fintype.sum_sum_type]
  cases c <;> simp [atTwoRawTransform, Fintype.sum_prod_type,
    Matrix.one_apply, dftMatrix, ← inv_pow, ← Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm]

/-- Only the zero frequencies have scalar CRT component. The second component
is exactly the corresponding orbit Fourier vector of the cyclotomic quotient. -/
theorem primeCyclicCRT_rawFourier_inr (hp : IsUnit (p:R)) (hmpos : 0 < mₚ)
    (c : Bool) (j : Fin mₚ) :
    primeCyclicCRT R p hp (atTwoRawFourierBasis R C u hm hu hs (.inr (c,j))) =
      (if j.val = 0 then (mₚ:R) else 0, atTwoPrimeFourier R C u c j) := by
  rw [atTwoRawFourierBasis_inr, map_sum]
  simp only [map_smul, primeCyclicCRT_basis]
  apply Prod.ext
  · simpa [Prod.fst_sum, Fin.ext_iff] using
      cyclicCharacter_orthogonal u hu hs j ⟨0,hmpos⟩
  · simp [Prod.snd_sum, atTwoPrimeFourier, orbitFourier, atTwoPrimeMonomialBasis_apply]

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeResidual
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.backward_mul_forward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.forward_mul_backward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.map_backward_mul_forward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.map_forward_mul_backward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.map_forward_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.binomialPresentation_root _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.blockCongr_tprod_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Residual frequency blocks in the prime-axis conversion

After the two orbit transforms the input Fourier vectors and output
monomials are eigenvectors for the same operator on the CRT product.
Their transition matrix and its inverse act separately on each frequency.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Module TensorProduct Matrix

variable {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} [Fact p.Prime]
  {C : PrimeAxisCosets p} {u : Rˣ} {hp7 : 7 ≤ p}

local notation "mₚ" => (p - 1) / 2

variable (F : AtTwoPrimeFactor R C u hp7) (hpu : IsUnit (p : R))
  (hm : IsUnit (((p-1)/2 : ℕ) : R)) (hu : u^((p-1)/2) = 1)
  (hs : ∀ i j : Fin ((p-1)/2), i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))

private theorem orbitRows_eigen (a : PrimeAxisRow mₚ) :
    freqOp (R := R) C (primeAxisOrbitRows (C := C) (u := u) hpu hm hu hs a) =
      (u:R)^(primeAxisFrequency (hpos hp7) a).val • primeAxisOrbitRows (C := C) (u := u) hpu hm hu hs a := by
  cases a with
  | none =>
    simp [primeAxisOrbitRows, primeAxisFrequency, freqOp]
  | some a =>
    rcases a with ⟨i,j⟩
    simp only [primeAxisOrbitRows, Basis.reindex_apply, Equiv.symm_symm, primeAxisSignedIndex_some,
      Basis.map_apply, AlgEquiv.toLinearEquiv_apply, primeCyclicCRT_rawFourier_inr R C u hm hu hs hpu (hpos hp7),
      primeAxisFrequency, freqOp, LinearMap.prodMap_apply, LinearMap.id_apply, AlgEquiv.toLinearMap_apply,
      atTwoPrimeFourier_eigen R C u hu, Prod.smul_mk]
    by_cases hj : j.val = 0 <;> simp [hj]

private theorem monomialRows_eigen (a : PrimeAxisRow mₚ) :
    freqOp (R := R) C (primeAxisMonomialRows F a) =
      (u:R)^(primeAxisFrequency (hpos hp7) a).val • primeAxisMonomialRows F a := by
  cases a with
  | none =>
    simp [primeAxisMonomialRows, primeAxisOutputBasis, primeAxisFrequency, freqOp]
  | some a =>
    rcases a with ⟨i,j⟩
    have hb := F.equiv_basis (i,j)
    simp only [Basis.tensorProduct_apply'] at hb
    simpa [primeAxisMonomialRows, primeAxisOutputBasis, primeAxisFrequency, freqOp,
      primeAxisActiveBasis, hb] using F.eigen_basis (i,j)

theorem primeAxisResidual_sparse (i j : PrimeAxisRow mₚ)
    (hne : primeAxisFrequency (hpos hp7) i ≠ primeAxisFrequency (hpos hp7) j) :
    primeAxisResidual F hpu hm hu hs i j = 0 :=
  eigenBasis_repr_eq_zero (freqOp (R := R) C) _ hs _ _ (monomialRows_eigen F) i hne.symm
    (orbitRows_eigen (C := C) (u := u) (hp7 := hp7) hpu hm hu hs j)

theorem primeAxisResidualInv_sparse (i j : PrimeAxisRow mₚ)
    (hne : primeAxisFrequency (hpos hp7) i ≠ primeAxisFrequency (hpos hp7) j) :
    primeAxisResidualInv F hpu hm hu hs i j = 0 :=
  eigenBasis_repr_eq_zero (freqOp (R := R) C) _ hs _ _ (orbitRows_eigen (C := C) (u := u) (hp7 := hp7) hpu hm hu hs) i hne.symm
    (monomialRows_eigen F j)

theorem primeAxisResidual_mul_inv :
    primeAxisResidual F hpu hm hu hs * primeAxisResidualInv F hpu hm hu hs = 1 := by
  simp [primeAxisResidual, primeAxisResidualInv, Basis.toMatrix_mul_toMatrix]

theorem primeAxisResidualInv_mul :
    primeAxisResidualInv F hpu hm hu hs * primeAxisResidual F hpu hm hu hs = 1 := by
  simp [primeAxisResidual, primeAxisResidualInv, Basis.toMatrix_mul_toMatrix]

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeDecomposition
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.backward_mul_forward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.forward_mul_backward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.map_backward_mul_forward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.map_forward_mul_backward _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.AtTwoPrimeAxis.map_forward_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.binomialPresentation_root _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.blockCongr_tprod_tmul
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring the full prime-axis coordinate changes

Index the cyclic powers by signed orbits. The forward conversion applies
two normalized orbit DFTs followed by changes of basis within frequencies.
The inverse conversion first inverts the frequency blocks and then
synthesizes the negative-sign Fourier vectors.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Module Matrix Polynomial

variable {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} [Fact p.Prime]
  {C : PrimeAxisCosets p} {u : Rˣ} {hp7 : 7 ≤ p}

local notation "mₚ" => ((p-1)/2 : ℕ)

variable (F : AtTwoPrimeFactor R C u hp7) (hpu : IsUnit (p:R))
  (hm : IsUnit (((p-1)/2 : ℕ) : R)) (hu : u^((p-1)/2) = 1)
  (hs : ∀ i j : Fin ((p-1)/2), i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))

private theorem orbital_analysis :
    (primeAxisOrbitRows (C := C) hpu hm hu hs).toMatrix (cyclicRows hpu C) =
      (atTwoRawTransform ((↑hm.unit⁻¹:R) • dftMatrix mₚ (u:R))).submatrix
        (primeAxisSignedIndex mₚ) (primeAxisSignedIndex mₚ) := by
  rw [← atTwoRawFourier_analysis R C u hm hu hs]
  ext i j
  simp [primeAxisOrbitRows, cyclicRows, Basis.toMatrix_apply, Basis.map_repr]

private theorem orbital_synthesis :
    (cyclicRows hpu C).toMatrix (primeAxisOrbitRows (C := C) hpu hm hu hs) =
      (atTwoRawTransform (dftMatrix mₚ (↑u⁻¹:R))).submatrix
        (primeAxisSignedIndex mₚ) (primeAxisSignedIndex mₚ) := by
  rw [← atTwoRawFourier_synthesis R C u hm hu hs]
  ext i j
  simp [primeAxisOrbitRows, cyclicRows, Basis.toMatrix_apply, Basis.map_repr]

/-- The forward prime-axis conversion is orbit analysis followed by the residual blocks. -/
theorem primeAxisMatrix_decomposition :
    (primeAxisMatrix (by omega : 0 < mₚ) (primeAxisProductEquiv (primeCyclicCRT R p hpu) F.equiv)).submatrix
        id (primeAxisAddress C) =
      primeAxisResidual F hpu hm hu hs *
        (atTwoRawTransform ((↑hm.unit⁻¹:R) • dftMatrix mₚ (u:R))).submatrix
          (primeAxisSignedIndex mₚ) (primeAxisSignedIndex mₚ) := by
  rw [← orbital_analysis (C := C) hpu hm hu hs, primeAxisResidual, Basis.toMatrix_mul_toMatrix]
  ext i j
  simp [primeAxisMatrix, primeAxisMonomialRows, cyclicRows, primeAxisProductEquiv,
    primeAxisAddress, LinearMap.toMatrix_apply, Basis.toMatrix_apply,
    Basis.map_repr, Matrix.submatrix]

/-- The inverse prime-axis conversion is inverse residual blocks followed by synthesis. -/
theorem primeAxisInvMatrix_decomposition :
    (primeAxisInvMatrix (by omega : 0 < mₚ) (primeAxisProductEquiv (primeCyclicCRT R p hpu) F.equiv)).submatrix
        (primeAxisAddress C) id =
      (atTwoRawTransform (dftMatrix mₚ (↑u⁻¹:R))).submatrix
          (primeAxisSignedIndex mₚ) (primeAxisSignedIndex mₚ) *
        primeAxisResidualInv F hpu hm hu hs := by
  rw [← orbital_synthesis (C := C) hpu hm hu hs, primeAxisResidualInv, Basis.toMatrix_mul_toMatrix]
  ext i j
  simp [primeAxisInvMatrix, primeAxisMonomialRows, cyclicRows, primeAxisProductEquiv,
    primeAxisAddress, LinearMap.toMatrix_apply, Basis.toMatrix_apply,
    Basis.map_repr, Matrix.submatrix, atTwoRawMonomialBasis]

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoEndpointSplit
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier factors of the split endpoint

In the long jet the binomial nodes are a common unit multiple of the powers of a
Fourier root. Thus one diagonal scaling per monomial converts the entire evaluation
grid to a tensor of binary Vandermondes and Fourier matrices. Interpolation uses the
reciprocal scales, the inverse binary Vandermondes, and normalized inverse-root DFTs.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix Polynomial
open scoped BigOperators Kronecker

variable {A R σ : Type*} [CommRing A] [CommRing R] {m : ℕ}

/-- Scaling the monomial of degree `j` by `w^j` precedes the unscaled Fourier transform. -/
theorem vandermonde_scaledNodes (w ζ : Aˣ) :
    vandermonde (scaledNodes m w ζ) =
      dftMatrix m (ζ : A) * diagonal (fun j : Fin m => (w : A)^j.val) := by
  ext i j
  simp [vandermonde_apply, scaledNodes, Matrix.mul_diagonal, dftMatrix, mul_pow, pow_mul, mul_comm]

/-- Orthogonality over a ring follows from the unit differences of Fourier nodes. -/
theorem normalized_dftMatrix_mul_of_unit_differences (ζ : Aˣ) (hζ : ζ^m = 1)
    (hm : IsUnit (m : A))
    (hd : Pairwise (fun i j : Fin m => IsUnit ((ζ:A)^i.val - (ζ:A)^j.val))) :
    (((hm.unit⁻¹ : Aˣ) : A) • dftMatrix m ((ζ⁻¹ : Aˣ) : A)) * dftMatrix m (ζ : A) = 1 := by
  rw [Matrix.smul_mul]
  ext i j
  let q : Aˣ := (ζ^i.val)⁻¹ * ζ^j.val
  have hentry : (dftMatrix m (↑ζ⁻¹ : A) * dftMatrix m (ζ : A)) i j =
      ∑ k : Fin m, (q : A)^k.val := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp [dftMatrix, q, mul_pow, ← inv_pow, ← pow_mul, Nat.mul_comm]
  rw [Matrix.smul_apply, hentry, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp [q]
  · simp only [hij, ↓reduceIte]
    have hdiff : IsUnit ((q : A) - 1) := by
      convert ((ζ^i.val)⁻¹).isUnit.mul (hd (Ne.symm hij)) using 1
      all_goals try with_reducible_and_instances rfl
      change (↑((ζ^i.val)⁻¹) : A) * (ζ:A)^j.val - 1 =
        ↑((ζ^i.val)⁻¹) * ((ζ:A)^j.val - (ζ:A)^i.val)
      rw [mul_sub]
      rw [← Units.val_pow_eq_pow_val ζ i.val, Units.inv_mul]
    have hqm : q^m = 1 := by
      simp only [q, mul_pow, inv_pow]
      rw [← pow_mul, Nat.mul_comm i.val, pow_mul, hζ, one_pow, inv_one, one_mul,
        ← pow_mul, Nat.mul_comm j.val, pow_mul, hζ, one_pow]
    have hz : ∑ k ∈ Finset.range m, (q : A)^k = 0 := by
      apply hdiff.mul_right_cancel
      rw [geom_sum_mul, ← Units.val_pow_eq_pow_val, hqm]
      simp
    rw [Fin.sum_univ_eq_sum_range, hz, smul_zero]

/-- The inverse exists with the expected normalization over the coefficient ring. -/
theorem inv_dftMatrix_of_unit_differences (ζ : Aˣ) (hζ : ζ^m = 1)
    (hm : IsUnit (m : A))
    (hd : Pairwise (fun i j : Fin m => IsUnit ((ζ:A)^i.val - (ζ:A)^j.val))) :
    (dftMatrix m (ζ : A))⁻¹ =
      ((hm.unit⁻¹ : Aˣ) : A) • dftMatrix m ((ζ⁻¹ : Aˣ) : A) := by
  exact Matrix.inv_eq_left_inv (normalized_dftMatrix_mul_of_unit_differences ζ hζ hm hd)

variable [Fintype σ] [DecidableEq σ]


omit [Fintype σ] [DecidableEq σ] in
/-- Actual split nodes with their common binomial scales retained. The roots of unity
can be supplied directly in the long jet, for instance by `integralJet_axisRoot`. -/
theorem exists_scaledNodes_atZero (h : ℕ) (ρ β : σ → R) (m : σ → ℕ)
    (hm : ∀ i, IsUnit (m i : Jet R h)) (ζ : σ → (Jet R h)ˣ)
    (hζ : ∀ i, (ζ i)^(m i) = 1)
    (hd : ∀ i, Pairwise (fun j k : Fin (m i) =>
      IsUnit ((ζ i : Jet R h)^j.val - (ζ i : Jet R h)^k.val))) :
    ∃ (u : σ → Fin 2 → Jet R h) (w : σ → (Jet R h)ˣ),
      (∀ i j, (u i j)^2 = -u i j - specialize 0 h (C (ρ i)*X)) ∧
      (∀ i j, (scaledNodes (m i) (w i) (ζ i) j)^(m i) = specialize 0 h (binomial (β i))) ∧
      (∀ i, Pairwise (fun j k => IsUnit (u i j - u i k))) ∧
      (∀ i, Pairwise (fun j k => IsUnit
        (scaledNodes (m i) (w i) (ζ i) j - scaledNodes (m i) (w i) (ζ i) k))) := by
  let z : Jet R h := AdjoinRoot.root (X ^ h)
  let g := algebraMap R (Jet R h)
  have hx : specialize (0 : R) h X = z := by
    change aeval _ (taylor 0 X) = _
    rw [taylor_zero, aeval_X]
  have hc (x : R) : specialize (0 : R) h (C x) = g x := (specialize (0 : R) h).commutes x
  choose a b _ _ ea eb hab using fun i => quadraticRootsAtZero z (g (ρ i)) (jetParameter_nilpotent R h)
  choose w _ ew using fun i => binomialScalingAtZero z (g (β i)) (jetParameter_nilpotent R h)
    (m i) (hm i)
  refine ⟨fun i => ![a i, b i], w, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [map_mul, hc, hx]
    fin_cases j
    · change (a i)^2 = -a i - g (ρ i)*z
      linear_combination ea i
    · change (b i)^2 = -b i - g (ρ i)*z
      linear_combination eb i
  · intro i j
    have H : (ζ i : Jet R h)^(m i) = 1 := congrArg Units.val (hζ i)
    rw [scaledNodes, mul_pow, ← pow_mul, Nat.mul_comm j.val, pow_mul, H, one_pow, mul_one]
    simpa [binomial, hc, hx, g] using ew i
  · intro i j k hjk
    fin_cases j <;> fin_cases k <;> simp_all
    simpa using (hab i).neg
  · intro i j k hjk
    simpa [scaledNodes, mul_sub] using (w i).isUnit.mul (hd i hjk)

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoFourierInverse
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Frequency reversal over a commutative ring

For a unit-separated root of invertible order, the inverse Fourier transform
uses the forward word and a single normalized frequency permutation.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R] {b : ℕ}

theorem geometricMatrix_eq_dftMatrix (b : ℕ) (q : R) : geometricMatrix b q = dftMatrix b q := by
  ext i j
  exact geometricMatrix_apply b q i j

/-- The inverse Fourier matrix is a left inverse over a ring with unit-separated nodes. -/
theorem inverse_geometricMatrix_mul_of_separated (u : Rˣ) (hu : u ^ b = 1) (hb : IsUnit (b : R))
    (hs : Pairwise fun i j : Fin b => IsUnit ((u : R)^i.val - (u : R)^j.val)) :
    (geometricMatrix b (u : R))⁻¹ * geometricMatrix b (u : R) = 1 := by
  rw [geometricMatrix_eq_dftMatrix, Deformation.inv_dftMatrix_of_unit_differences u hu hb hs]
  exact Deformation.normalized_dftMatrix_mul_of_unit_differences u hu hb hs

/-- The normalized frequency permutation turns the forward matrix into its inverse. -/
theorem exists_monomial_mul_geometricMatrix_inverse [NeZero b] (u : Rˣ) (hu : u ^ b = 1)
    (hb : IsUnit (b : R))
    (hs : Pairwise fun i j : Fin b => IsUnit ((u : R)^i.val - (u : R)^j.val)) :
    ∃ P, LayerMatrix .monomial P ∧ P * geometricMatrix b (u : R) =
      (geometricMatrix b (u : R))⁻¹ := by
  let P : Matrix (Fin b) (Fin b) R := fun i j => if -i = j then (↑hb.unit⁻¹ : R) else 0
  have hP : LayerMatrix .monomial P := LayerMatrix.monomial (Equiv.neg _) (fun _ => hb.unit⁻¹)
  have hneg (i : Fin b) : u ^ (-i).val = u⁻¹ ^ i.val := by
    by_cases hi : i = 0
    · simp [hi]
    · have hi' : 0 < i.val := Nat.pos_of_ne_zero fun h => hi (Fin.ext (by simpa using h))
      have hval : (-i).val + i.val = b := by
        rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
        omega
      rw [inv_pow]
      apply eq_inv_of_mul_eq_one_left
      rwa [← pow_add, hval]
  have hPF : P * geometricMatrix b (u : R) = (geometricMatrix b (u : R))⁻¹ := by
    rw [geometricMatrix_eq_dftMatrix, Deformation.inv_dftMatrix_of_unit_differences u hu hb hs]
    ext i j
    rw [Matrix.mul_apply]
    simp only [P, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, if_true, Matrix.smul_apply]
    change (↑hb.unit⁻¹ : R) * (u : R)^((-i).val * j.val) =
      (↑hb.unit⁻¹ : R) * (↑u⁻¹ : R)^(i.val * j.val)
    simp only [pow_mul, ← Units.val_pow_eq_pow_val, hneg]
  exact ⟨P, hP, hPF⟩

/-- Frequency reversal extends by the identity on all auxiliary registers. -/
theorem occupiedWord_inverse_geometricMatrix_of_separated [NeZero b] {W : Type}
    [Fintype W] [DecidableEq W] {D : ℕ} (u : Rˣ) (hu : u ^ b = 1) (hb : IsUnit (b : R))
    (hs : Pairwise fun i j : Fin b => IsUnit ((u : R)^i.val - (u : R)^j.val))
    (hF : OccupiedWord W D (geometricMatrix b (u : R))) :
    OccupiedWord W (1 + D) (geometricMatrix b (u : R))⁻¹ := by
  obtain ⟨P, hP, heq⟩ := exists_monomial_mul_geometricMatrix_inverse u hu hb hs
  rw [← heq]
  exact (layerWord_of_layer hP).occupied.mul hF

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeRawWord
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronized words on the two signed Fourier rows

The two orbit transforms run at the same depth, fixing the zero address.
For a transform with occupied workspace, give each orbit its own copy of
that workspace. Relabeling places all restored workspace after the active axis.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix
open scoped Kronecker

variable {R : Type*} [CommRing R] {m d : ℕ} {D : Matrix (Fin m) (Fin m) R}

/-- Lift a word with arbitrary occupied workspace to both orbit rows. Each
orbit restores its own workspace registers. -/
theorem layerWord_atTwoRawTransform_occupied {W : Type} [Fintype W] [DecidableEq W]
    (h : LayerWord d (fromBlocks D 0 0 (1 : Matrix W W R))) :
    LayerWord d (fromBlocks (atTwoRawTransform D) 0 0 (1 : Matrix (Bool × W) (Bool × W) R)) := by
  let e : PUnit.{1} ⊕ (Bool × (Fin m ⊕ W)) ≃ AtTwoRawIndex m ⊕ (Bool × W) :=
    ((Equiv.refl PUnit).sumCongr (Equiv.prodSumDistrib Bool (Fin m) W)).trans
      (Equiv.sumAssoc _ _ _).symm
  have hp := layerWord_parallel (layerWord_one (I := PUnit.{1}) d)
    (layerWord_tensor (layerWord_one (I := Bool) d) h)
  convert hp.relabel e using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  rcases i with (i | ⟨a,i⟩) | ⟨a,i⟩ <;> rcases j with (j | ⟨b,j⟩) | ⟨b,j⟩ <;>
    simp [atTwoRawTransform, fromBlocks, submatrix, e, Equiv.prodSumDistrib, Equiv.sumAssoc,
      one_apply, kroneckerMap_apply, Prod.ext_iff, ite_mul]
  split_ifs <;> simp_all


private theorem occupiedWord_unit_scale {I W : Type} [Fintype I] [Fintype W]
    [DecidableEq I] [DecidableEq W] {A : Matrix I I R} (v : Rˣ)
    (h : OccupiedWord W d A) : OccupiedWord W (1+d) ((v:R) • A) := by
  have hS : LayerWord 1 (diagonal fun _ : I => (v:R)) :=
    layerWord_of_layer (layerMatrix_diagonal_units fun _ => v.isUnit)
  have hSA := hS.occupied.mul h
  convert hSA using 2
  all_goals try with_reducible_and_instances rfl
  ext i j
  simp [diagonal_mul, smul_eq_mul]

/-- From one positive Fourier word obtain analysis (positive sign and division
by the row length) and synthesis (negative sign) on the raw prime coordinates.
The bound includes unit rescalings and frequency reversal. -/
theorem occupiedWord_atTwoRawFourier_pair {W : Type} [Fintype W] [DecidableEq W]
    [NeZero m] (u : Rˣ) (hu : u^m = 1) (hm : IsUnit (m : R))
    (hs : Pairwise fun i j : Fin m => IsUnit ((u:R)^i.val - (u:R)^j.val))
    (hF : OccupiedWord W d (geometricMatrix m (u:R))) :
    OccupiedWord (Bool × W) (1+d)
      (atTwoRawTransform ((↑hm.unit⁻¹ : R) • dftMatrix m (u:R))) ∧
    OccupiedWord (Bool × W) (1+(1+d)) (atTwoRawTransform (dftMatrix m (↑u⁻¹ : R))) := by
  have hA := occupiedWord_unit_scale hm.unit⁻¹ hF
  rw [geometricMatrix_eq_dftMatrix] at hA
  have hS := occupiedWord_inverse_geometricMatrix_of_separated u hu hm hs hF
  rw [geometricMatrix_eq_dftMatrix, inv_dftMatrix_of_unit_differences u hu hm hs] at hS
  have hN := occupiedWord_unit_scale hm.unit hS
  rw [smul_smul, Units.mul_inv, one_smul] at hN
  exact ⟨layerWord_atTwoRawTransform_occupied hA, layerWord_atTwoRawTransform_occupied hN⟩

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoEndpointPivot
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Semilocal pivot step for the endpoint basis changes

A unit pivot can be created by adding a linear combination of the other rows to the
last row. A Schur complement then leaves a smaller invertible matrix. In the
factorization, only two border rows, one border column and a unit scaling occur.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped Matrix

variable {R : Type*} [CommRing R] [Finite (MaximalSpectrum R)]

/-- Peel off one scalar pivot from an invertible matrix, using three border shears. -/
theorem semilocal_matrix_pivot {n : ℕ}
    (M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (hM : IsUnit M) :
    ∃ (v : Matrix Unit (Fin n) R) (b : Matrix (Fin n) Unit R)
      (c : Matrix Unit (Fin n) R) (S : Matrix (Fin n) (Fin n) R) (s : Rˣ),
      IsUnit S ∧
      M = fromBlocks 1 0 v 1 * (fromBlocks 1 b 0 1 *
        fromBlocks S 0 0 (diagonal fun _ : Unit => (s : R)) * fromBlocks 1 0 c 1) := by
  classical
  let k : Fin n ⊕ Unit := .inr ()
  let x : Fin (n+1) → R := Fin.cons (M k k) (fun j => M (.inl j) k)
  let a : Fin (n+1) → R := Fin.cons (M⁻¹ k k) (fun j => M⁻¹ k (.inl j))
  have hax : ∑ i, a i * x i = 1 := by
    have hh := congrArg (fun A : Matrix _ _ R => A k k)
      (nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM))
    simpa [x, a, Fin.sum_univ_succ, mul_apply, Fintype.sum_sum_type, k, add_comm] using hh
  obtain ⟨d, hd⟩ := exists_semilocal_unit_pivot x a hax
  let V : Matrix Unit (Fin n) R := fun _ i => d i
  let L : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R := fromBlocks 1 0 V 1
  let P := L * M
  have hP : IsUnit P := by
    apply IsUnit.mul _ hM
    exact (isUnit_fromBlocks_zero₁₂ ..).mpr ⟨isUnit_one, isUnit_one⟩
  have he : P k k = M k k + ∑ i, d i * M (.inl i) k := by
    simp [k, P, L, V, fromBlocks, mul_apply, Fintype.sum_sum_type, add_comm]
  have hp : IsUnit (P k k) := by simpa [he, x] using hd
  have hD : IsUnit P.toBlocks₂₂ := by
    rw [isUnit_iff_isUnit_det, det_unique]
    exact hp
  let := hD.invertible
  have hf := fromBlocks_eq_of_invertible₂₂ P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂
  rw [fromBlocks_toBlocks] at hf
  have hs := isUnit_fromBlocks_iff_of_invertible₂₂.mp
    (show IsUnit (fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₂₁ P.toBlocks₂₂) by
      rwa [fromBlocks_toBlocks])
  have hval : diagonal (fun _ : Unit => (hp.unit : R)) = P.toBlocks₂₂ := by
    ext i j
    cases i
    cases j
    simp [k, toBlocks₂₂]
  refine ⟨-V, P.toBlocks₁₂ * ⅟P.toBlocks₂₂, ⅟P.toBlocks₂₂ * P.toBlocks₂₁, _, hp.unit, hs, ?_⟩
  rw [hval, ← hf]
  dsimp only [P]
  rw [← Matrix.mul_assoc]
  simp [L, fromBlocks_multiply]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_SemilocalBorderShear
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factoring border shears

A block matrix with identity diagonal and one off-diagonal row or column is
a product of at most one elementary transvection per entry of that border.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem exists_border_word {B : Type*} [AddCommMonoid B]
    (block : B → Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) (hzero : block 0 = 1)
    (hadd : ∀ x y, block (x + y) = block x * block y)
    (v : Fin n → B) (t : Fin n → TransvectionStruct (Fin n ⊕ Unit) R)
    (ht : ∀ i, (t i).toMatrix = block (v i)) :
    ∃ l : List (TransvectionStruct (Fin n ⊕ Unit) R), l.length ≤ n ∧
      (l.map TransvectionStruct.toMatrix).prod = block (∑ i, v i) := by
  have partial_word (s : Finset (Fin n)) :
      ∃ l : List (TransvectionStruct (Fin n ⊕ Unit) R), l.length = s.card ∧
        (l.map TransvectionStruct.toMatrix).prod = block (∑ i ∈ s, v i) := by
    induction s using Finset.induction with
    | empty => exact ⟨[], by simp, by simp [hzero]⟩
    | insert i s his ih =>
      obtain ⟨l, hl, he⟩ := ih
      exact ⟨t i :: l, by simp [hl, his], by simp [he, ht, his, hadd]⟩
  obtain ⟨l, hl, he⟩ := partial_word Finset.univ
  exact ⟨l, by simpa using hl.le, he⟩

/-- Add a multiple of the last coordinate to each of the preceding coordinates. -/
theorem exists_border_upper_transvections (v : Matrix (Fin n) Unit R) :
    ∃ l : List (TransvectionStruct (Fin n ⊕ Unit) R), l.length ≤ n ∧
      (l.map TransvectionStruct.toMatrix).prod = fromBlocks 1 v 0 1 := by
  let t (i : Fin n) : TransvectionStruct (Fin n ⊕ Unit) R :=
    ⟨.inl i, .inr (), by simp, v i ()⟩
  let block (w : Matrix (Fin n) Unit R) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
    fromBlocks 1 w 0 1
  have hs : ∑ i, single i () (v i ()) = v := by simpa using (matrix_eq_sum_single v).symm
  have ht (i : Fin n) : (t i).toMatrix = block (single i () (v i ())) := by
    ext (a | a) (b | b) <;> simp [t, block, transvection, single_apply, one_apply]
  simpa [hs, block] using exists_border_word block (by simp [block])
    (by simp [block, fromBlocks_multiply, add_comm]) (fun i => single i () (v i ())) t ht

/-- A shear supported in the bottom border is a product of at most one transvection per column. -/
theorem exists_border_lower_transvections (v : Matrix Unit (Fin n) R) :
    ∃ l : List (Matrix.TransvectionStruct (Fin n ⊕ Unit) R), l.length ≤ n ∧
      (l.map Matrix.TransvectionStruct.toMatrix).prod = Matrix.fromBlocks 1 0 v 1 := by
  classical
  let block (x : Matrix Unit (Fin n) R) : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R :=
    Matrix.fromBlocks 1 0 x 1
  let t (i : Fin n) : Matrix.TransvectionStruct (Fin n ⊕ Unit) R :=
    ⟨Sum.inr (), Sum.inl i, by simp, v () i⟩
  have ht (i : Fin n) : (t i).toMatrix = block (Matrix.single () i (v () i)) := by
    ext a b
    cases a <;> cases b <;> simp [t, block, Matrix.transvection, Matrix.single_apply, Matrix.one_apply]
  have hv : (∑ i, Matrix.single () i (v () i)) = v := by
    ext a b
    cases a
    simp [Matrix.sum_apply, Matrix.single_apply]
  simpa [hv, block] using exists_border_word block (by simp [block])
    (by simp [block, Matrix.fromBlocks_multiply]) (fun i => Matrix.single () i (v () i)) t ht

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TransvectionLayer
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A transvection on two selected registers

A unit transvection is a single shear layer, with every unused register in an identity
block. Diagonal conjugation gives an arbitrary scalar transvection.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix

variable {K : Type*} {I : Type} [Fintype I] [DecidableEq I]

section Ring

variable [CommRing K]

private theorem shear_eq_transvection :
    unitShear K = transvection (0 : Fin 2) 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (first | (simp [unitShear, transvection, Matrix.one_apply, Matrix.single_apply]; all_goals first | (norm_num [unitShear, transvection, Matrix.one_apply, Matrix.single_apply]; done) | rfl | decide) | (norm_num [unitShear, transvection, Matrix.one_apply, Matrix.single_apply]; done) | norm_num [unitShear, transvection, Matrix.one_apply, Matrix.single_apply])

theorem LayerMatrix.unitTransvection {i j : I} (hij : i ≠ j) :
    LayerMatrix .shear (transvection i j (1 : K)) := by
  classical
  let f : Fin 2 → I := ![i, j]
  have hf : Function.Injective f := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [f, hij, hij.symm]
  let R := (Set.range f)ᶜ
  let e : Fin 2 ⊕ (R : Set I) ≃ I :=
    ((Equiv.ofInjective f hf).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  have h₀ : e (.inl 0) = i := rfl
  have h₁ : e (.inl 1) = j := rfl
  have hblock : LayerMatrix .shear
      (transvection (Sum.inl (0 : Fin 2) : Fin 2 ⊕ (R : Set I)) (.inl 1) (1 : K)) := by
    have hb := (LayerMatrix.unitShear (K := K)).parallel
      (LayerMatrix.id .shear (I := (R : Set I)) (K := K))
    rw [shear_eq_transvection] at hb
    convert hb using 2
    all_goals try with_reducible_and_instances rfl
    ext (a | a) (b | b) <;>
      simp [transvection, Matrix.single_apply, Matrix.one_apply, Matrix.fromBlocks]
  have he := hblock.relabel e
  simpa [transvection, Matrix.submatrix_add, Matrix.submatrix_one_equiv, h₀, h₁] using he

/-- Conjugate the unit shear using a unit diagonal on the target register. -/
theorem layerWord_transvection_unit {i j : I} (hij : i ≠ j) (c : Kˣ) :
    LayerWord 3 (transvection i j (c : K)) := by
  let d (a : I) : Kˣ := if a = i then c else 1
  have hd (u : I → Kˣ) : LayerWord 1 (diagonal fun a => (u a : K)) :=
    layerWord_of_layer (LayerMatrix.monomial (Equiv.refl I) u)
  have h := layerWord_mul (layerWord_mul (hd d)
    (layerWord_of_layer (LayerMatrix.unitTransvection (K := K) hij))) (hd fun a => (d a)⁻¹)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext a b
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, transvection, Matrix.add_apply,
    Matrix.single_apply, Matrix.one_apply]
  by_cases he : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := he
    simp [hij, hij.symm, d]
  · by_cases hab : a = b
    · subst b
      simp [he]
    · simp [he, hab]

/-- A uniform word for each scalar shear in a coefficient ring with the two-unit property. -/
theorem layerWord_transvection_of_unit_split
    (hs : ∀ s : K, ∃ t : K, IsUnit t ∧ IsUnit (s-t)) {i j : I} (hij : i ≠ j) (s : K) :
    LayerWord 6 (transvection i j s) := by
  obtain ⟨t, ht, hr⟩ := hs s
  have h := layerWord_mul (layerWord_transvection_unit hij ht.unit)
    (layerWord_transvection_unit hij hr.unit)
  rwa [ht.unit_spec, hr.unit_spec, transvection_mul_transvection_same i j hij,
    show t + (s - t) = s by abel] at h

end Ring

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoEndpointWords
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bounded words for the small semilocal blocks of the prime-axis transforms

Applying a unit pivot one row at a time gives a uniform quadratic bound for arbitrary
invertible matrices. Both endpoint maps use this bound only in dimensions at most three.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R] [Finite (MaximalSpectrum R)]

omit [Finite (MaximalSpectrum R)] in
private theorem border_word {n : ℕ} {M : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R}
    (hs : ∀ x : R, ∃ t, IsUnit t ∧ IsUnit (x - t))
    (hM : ∃ l : List (TransvectionStruct (Fin n ⊕ Unit) R),
      l.length ≤ n ∧ (l.map TransvectionStruct.toMatrix).prod = M) : LayerWord (6*n) M := by
  obtain ⟨l, hl, rfl⟩ := hM
  apply LayerWord.pad (Nat.mul_le_mul_left 6 hl)
  clear hl
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.length_cons, Nat.mul_succ, Nat.add_comm (6*l.length) 6,
      List.map_cons, List.prod_cons]
    exact layerWord_mul (layerWord_transvection_of_unit_split hs t.hij t.c) ih

/-- A dimension-uniform semilocal elimination bound in monomial/shear slots.
For the prime-axis conversion one uses dimensions two and three. -/
theorem layerWord_semilocal_isUnit
    (hs : ∀ x : R, ∃ t, IsUnit t ∧ IsUnit (x - t))
    {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I R) (hM : IsUnit M) :
    LayerWord (9 * Fintype.card I ^ 2 + 1) M := by
  classical
  suffices ∀ n, Fintype.card I = n → LayerWord (9*n^2+1) M from this _ rfl
  intro n hn
  induction n generalizing I with
  | zero =>
    have h : IsEmpty I := Fintype.card_eq_zero_iff.mp hn
    have he : M = 1 := Subsingleton.elim _ _
    subst M
    exact layerWord_one _
  | succ n ih =>
    let e : I ≃ Fin n ⊕ Unit := Fintype.equivOfCardEq (by simp [hn])
    let N := reindexAlgEquiv R R e M
    obtain ⟨v, b, c, S, s, hS, he⟩ := semilocal_matrix_pivot N
      (hM.map (reindexAlgEquiv R R e))
    have hwordS := ih S hS (Fintype.card_fin n)
    have hdiag : LayerWord 1 (diagonal fun _ : Unit => (s : R)) :=
      layerWord_of_layer (layerMatrix_diagonal_units fun _ => s.isUnit)
    have hmid := layerWord_parallel hwordS (hdiag.pad (by omega))
    have h₁ := border_word hs (exists_border_lower_transvections v)
    have h₂ := border_word hs (exists_border_upper_transvections b)
    have h₃ := border_word hs (exists_border_lower_transvections c)
    have h := layerWord_mul h₁ (layerWord_mul (layerWord_mul h₂ hmid) h₃)
    rw [← he] at h
    have h' := h.relabel e.symm
    have he' : N.submatrix e e = M := by ext i j; simp [N, coe_reindexAlgEquiv]
    simp only [Equiv.symm_symm, he'] at h'
    apply h'.pad
    nlinarith only [Nat.zero_le n]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoEndpointBlocks
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Parallel elimination on the fibers of an arbitrary finite partition -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

/-- Invertible blocks supported on fibers of size at most `b` have a common
word of depth `9*b²+1`, independently of the number of fibers. -/
theorem layerWord_semilocal_blocks {R : Type*} [CommRing R] [Finite (MaximalSpectrum R)]
    (hs : ∀ x : R, ∃ t, IsUnit t ∧ IsUnit (x - t))
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : I → J) {b : ℕ} (M : Matrix I I R) (hM : IsUnit M)
    (hzero : ∀ i i', f i ≠ f i' → M i i' = 0)
    (hcard : ∀ j, Fintype.card {i // f i = j} ≤ b) :
    LayerWord (9 * b ^ 2 + 1) M := by
  classical
  let B := M.toSquareBlock f
  have hu (j : J) : IsUnit (B j) := by
    apply (isUnit_iff_isUnit_det _).mpr
    have h := (isUnit_iff_isUnit_det M).mp hM
    rw [M.twoBlockTriangular_det (fun i => f i = j)
      (fun i hi k hk => hzero i k (fun he => hi (he.trans hk)))] at h
    exact isUnit_of_mul_isUnit_left h
  have hw (j : J) : LayerWord (9*b^2+1) (B j) := by
    apply (layerWord_semilocal_isUnit hs (B j) (hu j)).pad
    gcongr
    exact hcard j
  let e := Equiv.sigmaFiberEquiv f
  have hmat : M.submatrix e e = blockDiagonal' B := by
    ext ⟨j,i,hi⟩ ⟨j',i',hi'⟩
    by_cases h : j = j'
    · cases h
      rw [blockDiagonal'_apply_eq]
      rfl
    · rw [blockDiagonal'_apply_ne _ _ _ h]
      exact hzero i i' (hi ▸ hi' ▸ h)
  have h := (layerWord_blocks hw).relabel e
  rw [← hmat] at h
  simpa [Matrix.submatrix_submatrix] using h

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeResidualWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform depth of the residual prime-axis transforms

The zero-frequency block has three rows and the other blocks have two
rows. Elimination on all fibers simultaneously uses 82 layers, including
after extending scalars from the cyclotomic coefficient ring to a jet.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix

variable {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S]
  {p : ℕ} [Fact p.Prime] {C : PrimeAxisCosets p} {u : Rˣ} {hp7 : 7 ≤ p}
  (F : AtTwoPrimeFactor R C u hp7) (hpu : IsUnit (p : R))
  (hm : IsUnit (((p-1)/2 : ℕ) : R)) (hu : u^((p-1)/2) = 1)
  (hs : ∀ i j : Fin ((p-1)/2), i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))

/-- Both residual conversions, including mixed scalar/active rows at frequency
zero, have uniformly bounded words in every semilocal target with unit splitting. -/
theorem primeAxisResidual_layerWords (φ : R →+* S) [Finite (MaximalSpectrum S)]
    (hunit : ∀ x : S, ∃ t, IsUnit t ∧ IsUnit (x-t)) :
    LayerWord 82 ((primeAxisResidual F hpu hm hu hs).map φ) ∧
    LayerWord 82 ((primeAxisResidualInv F hpu hm hu hs).map φ) := by
  let M := primeAxisResidual F hpu hm hu hs
  let N := primeAxisResidualInv F hpu hm hu hs
  have hMN : M * N = 1 := primeAxisResidual_mul_inv F hpu hm hu hs
  have hNM : N * M = 1 := primeAxisResidualInv_mul F hpu hm hu hs
  have hM : IsUnit M := ⟨⟨M,N,hMN,hNM⟩,rfl⟩
  have hN : IsUnit N := ⟨⟨N,M,hNM,hMN⟩,rfl⟩
  have hmpos : 0 < (p-1)/2 := by omega
  have hcard (j : Fin ((p-1)/2)) : Fintype.card {i // primeAxisFrequency hmpos i = j} ≤ 3 := by
    rw [card_primeAxisFrequency]; split <;> decide
  constructor
  · apply layerWord_semilocal_blocks hunit (primeAxisFrequency hmpos) (b := 3) _
      (hM.map φ.mapMatrix) _ hcard
    intro i j h
    change φ (primeAxisResidual F hpu hm hu hs i j) = 0
    rw [primeAxisResidual_sparse _ _ _ _ _ i j h, map_zero]
  · apply layerWord_semilocal_blocks hunit (primeAxisFrequency hmpos) (b := 3) _
      (hN.map φ.mapMatrix) _ hcard
    intro i j h
    change φ (primeAxisResidualInv F hpu hm hu hs i j) = 0
    rw [primeAxisResidualInv_sparse _ _ _ _ _ i j h, map_zero]

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_RadixFourier
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mixed-radix Fourier factorization

A Cooley–Tukey stage applies the smaller transforms on the two digit axes, with a
diagonal twiddle between the stages. The input packs the first digit at the low end,
and the output packs the second digit at the low end.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped Kronecker

private theorem radixPhase {K : Type*} [Monoid K] {q : K} {a b : ℕ}
    (h : q ^ (a * b) = 1) (u v w z : ℕ) :
    q ^ ((v + b * u) * (w + a * z)) =
      (q ^ b) ^ (u * w) * q ^ (v * w) * (q ^ a) ^ (v * z) := by
  rw [show (v + b * u) * (w + a * z) =
    (b * (u * w) + v * w + a * (v * z)) + (a * b) * (u * z) by ring,
    pow_add, pow_mul q (a * b), h, one_pow, mul_one, pow_add, pow_add,
    pow_mul q b, pow_mul q a]

/-- One Cooley–Tukey stage, including both digit permutations and the twiddle diagonal. -/
theorem geometricMatrix_radix {K : Type*} [CommRing K] (a b : ℕ) (q : K)
    (h : q ^ (a * b) = 1) :
    (geometricMatrix (a * b) q).submatrix finProdFinEquiv (radixInputIndex a b) =
      (geometricMatrix a (q ^ b) ⊗ₖ (1 : Matrix (Fin b) (Fin b) K)) *
      Matrix.diagonal (fun i : Fin a × Fin b => q ^ (i.1.val * i.2.val)) *
      ((1 : Matrix (Fin a) (Fin a) K) ⊗ₖ geometricMatrix b (q ^ a)) := by
  ext ⟨u, v⟩ ⟨w, z⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_diagonal, Matrix.kronecker_apply, Matrix.one_apply,
    mul_ite, ite_mul, mul_zero, zero_mul, one_mul, mul_one]
  simp only [Matrix.submatrix_apply, geometricMatrix_apply]
  change q ^ ((v.val + b * u.val) * (w.val + a * z.val)) = _
  simpa [Nat.mul_comm w.val v.val] using radixPhase h u.val v.val w.val z.val

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_RadixWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Layer words for radix-power Fourier transforms

Each Cooley–Tukey stage adds the small transform, one diagonal twiddle and one
permutation for its independent input and output digit orderings.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped Kronecker

variable {K : Type*} [CommRing K] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- Independent row and column relabelings cost one extra permutation. -/
theorem LayerWord.submatrixEquivs {d : ℕ} {A : Matrix I I K} (hA : LayerWord d A)
    (e f : J ≃ I) : LayerWord (d + 1) (A.submatrix e f) := by
  let P : Matrix J J K := fun i j => if (e.trans f.symm) i = j then 1 else 0
  have hP : LayerMatrix .monomial P := LayerMatrix.monomial (e.trans f.symm) (fun _ => 1)
  have heq : A.submatrix e f = P * A.submatrix f f := by
    ext i j
    rw [Matrix.mul_apply]
    change A (e i) (f j) = ∑ t, (if f.symm (e i) = t then (1 : K) else 0) * A (f t) (f j)
    simp [ite_mul]
  rw [heq, Nat.add_comm d 1]
  exact layerWord_mul (layerWord_of_layer hP) (hA.relabel f.symm)

/-- Sampling every `b`th node preserves separation by units. -/
private theorem separated_pow {a b : ℕ} {q : K} (hb : 0 < b)
    (hsep : Pairwise fun i j : Fin (a*b) => IsUnit (q^i.val - q^j.val)) :
    Pairwise fun i j : Fin a => IsUnit ((q^b)^i.val - (q^b)^j.val) := by
  intro i j hij
  let f (t : Fin a) : Fin (a*b) := ⟨t.val*b, Nat.mul_lt_mul_of_pos_right t.isLt hb⟩
  have hne : f i ≠ f j := by
    intro he
    exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_right hb (congrArg Fin.val he)))
  simpa only [f, ← pow_mul, Nat.mul_comm b] using hsep hne

/-- Cooley–Tukey recursion with unit twiddles and distinct nodes modulo every
maximal ideal. Each stage contributes one twiddle and one digit permutation. -/
theorem layerWord_geometricMatrix_radixPow_of_separated {r C : ℕ} (hr : 0 < r)
    (hsmall : ∀ q : K, q^r = 1 →
      (Pairwise fun i j : Fin r => IsUnit (q^i.val - q^j.val)) →
      LayerWord C (geometricMatrix r q))
    (j : ℕ) {q : K} (hq : q^(r^j) = 1)
    (hs : Pairwise fun i k : Fin (r^j) => IsUnit (q^i.val - q^k.val)) :
    LayerWord ((C + 2) * j) (geometricMatrix (r ^ j) q) := by
  induction j generalizing q with
  | zero =>
    simp only [Nat.mul_zero]
    change geometricMatrix 1 q = 1
    ext i j
    fin_cases i
    fin_cases j
    simp
  | succ j ih =>
    rw [pow_succ] at hq hs ⊢
    have hpos := Nat.mul_pos (pow_pos hr j) hr
    have h₁ := ih (q := q^r) (by rwa [← pow_mul, Nat.mul_comm]) (separated_pow hr hs)
    have hs' : Pairwise fun i k : Fin (r*(r^j)) => IsUnit (q^i.val - q^k.val) := by
      rwa [Nat.mul_comm r]
    have h₂ := hsmall (q^(r^j)) (by rwa [← pow_mul]) (separated_pow (pow_pos hr j) hs')
    have hleft := layerWord_tensor h₁ (layerWord_one (K := K) (I := Fin r) _)
    have hright := layerWord_tensor (layerWord_one (K := K) (I := Fin (r ^ j)) _) h₂
    have htwiddle : LayerWord 1
        (diagonal (fun i : Fin (r ^ j) × Fin r => q ^ (i.1.val * i.2.val))) :=
      layerWord_of_layer (layerMatrix_diagonal_units fun _ => (IsUnit.of_pow_eq_one hq hpos.ne').pow _)
    have h := layerWord_mul (layerWord_mul hleft htwiddle) hright
    rw [← geometricMatrix_radix _ _ q hq] at h
    have hout := h.submatrixEquivs finProdFinEquiv.symm (radixInputIndex _ _).symm
    rw [show (C + 2) * (j + 1) = (C + 2) * j + 1 + C + 1 by ring]
    simpa using hout

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_RadixButterfly
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two radix butterflies

The Fourier transforms on two and three coordinates factor into, respectively, two
and six transvections around an explicit diagonal. The identities even hold for
geometric evaluation at an arbitrary element of a commutative ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*}

section Ring

variable [CommRing K]

theorem geometricMatrix_two_transvections (q : K) :
    geometricMatrix 2 q =
      transvection 1 0 1 * diagonal (radixTwoDiagonal q) * transvection 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [geometricMatrix_apply, radixTwoDiagonal, Matrix.diagonal_apply] <;>
    (first | (simp [transvection, Matrix.one_apply, Matrix.single_apply]; all_goals first | (norm_num [transvection, Matrix.one_apply, Matrix.single_apply]; done) | rfl | decide) | (norm_num [transvection, Matrix.one_apply, Matrix.single_apply]; done) | norm_num [transvection, Matrix.one_apply, Matrix.single_apply])

theorem geometricMatrix_three_transvections (q : K) :
    geometricMatrix 3 q =
      transvection 1 0 1 * (transvection 2 0 1 * (transvection 2 1 (1 + q) *
      diagonal (radixThreeDiagonal q))) *
      transvection 1 2 (1 + q) * transvection 0 2 1 * transvection 0 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [geometricMatrix_apply, radixThreeDiagonal, Matrix.diagonal_apply] <;>
    norm_num [transvection, Matrix.one_apply, Matrix.single_apply] <;> first | ring1 | (intro h; exact absurd h (by decide))

private theorem unitTransvectionWord {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    LayerWord 1 (transvection a b (1 : K)) :=
  layerWord_of_layer (LayerMatrix.unitTransvection h)

/-- A two-point evaluation butterfly needs one diagonal pivot, the difference of its nodes. -/
theorem layerWord_radixTwo_of_separated {q : K}
    (hsep : Pairwise fun i j : Fin 2 => IsUnit (q ^ i.val - q ^ j.val)) :
    LayerWord 3 (geometricMatrix 2 q) := by
  have h₁ : IsUnit (q - 1) := by
    simpa using hsep (show (1 : Fin 2) ≠ 0 by decide)
  have hD : ∀ i, IsUnit (radixTwoDiagonal q i) := by
    intro i
    fin_cases i <;> simp [radixTwoDiagonal, h₁]
  rw [geometricMatrix_two_transvections]
  exact layerWord_mul (layerWord_mul (unitTransvectionWord 1 0 (by decide))
    (layerWord_of_layer (layerMatrix_diagonal_units hD))) (unitTransvectionWord 0 1 (by decide))

/-- Unit separation makes both the three-point pivots and the multiplier `1 + q` units. -/
theorem layerWord_radixThree_of_separated {q : K}
    (hsep : Pairwise fun i j : Fin 3 => IsUnit (q ^ i.val - q ^ j.val)) :
    LayerWord 11 (geometricMatrix 3 q) := by
  have h₁ : IsUnit (q - 1) := by
    simpa using hsep (show (1 : Fin 3) ≠ 0 by decide)
  have h₂ : IsUnit (q ^ 2 - 1) := by
    simpa using hsep (show (2 : Fin 3) ≠ 0 by decide)
  have h₃ : IsUnit (q ^ 2 - q) := by
    simpa using hsep (show (2 : Fin 3) ≠ 1 by decide)
  have hsum : IsUnit (1 + q) := by
    apply isUnit_of_mul_isUnit_left (y := q - 1)
    rwa [show (1 + q) * (q - 1) = q ^ 2 - 1 by ring]
  have hD : ∀ i, IsUnit (radixThreeDiagonal q i) := by
    intro i
    fin_cases i <;> simp [radixThreeDiagonal, h₁, h₂, h₃]
  rw [geometricMatrix_three_transvections]
  have hL := layerWord_mul (unitTransvectionWord (1 : Fin 3) 0 (by decide))
    (layerWord_mul (unitTransvectionWord (2 : Fin 3) 0 (by decide))
      (layerWord_mul (layerWord_transvection_unit (i := (2 : Fin 3)) (j := 1) (by decide) hsum.unit)
        (layerWord_of_layer (layerMatrix_diagonal_units hD))))
  exact layerWord_mul (layerWord_mul (layerWord_mul hL
    (layerWord_transvection_unit (i := (1 : Fin 3)) (j := 2) (by decide) hsum.unit))
    (unitTransvectionWord 0 2 (by decide))) (unitTransvectionWord 0 1 (by decide))

/-- Each radix-power stage costs at most thirteen synchronized pairs over a
commutative ring containing a unit-separated root of unity. -/
theorem layerWord_smallRadixPow_of_separated {r : ℕ} (hr : r = 2 ∨ r = 3) (j : ℕ) {q : K}
    (hpow : q ^ (r ^ j) = 1)
    (hsep : Pairwise fun i k : Fin (r ^ j) => IsUnit (q ^ i.val - q ^ k.val)) :
    LayerWord (13 * j) (geometricMatrix (r ^ j) q) := by
  apply layerWord_geometricMatrix_radixPow_of_separated (C := 11)
    (by rcases hr with rfl | rfl <;> decide) _ j hpow hsep
  intro ζ _ hζ
  rcases hr with rfl | rfl
  · exact (layerWord_radixTwo_of_separated hζ).pad (by decide)
  · exact layerWord_radixThree_of_separated hζ

end Ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_BorrowedComposition
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Composition of additive operations on borrowed registers

A word adding a matrix may use arbitrary occupied workspace. Four signed updates
through an occupied intermediate array add the product of two matrices and restore
both the intermediate array and the workspace.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [CommRing K]
variable {X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq W]

private theorem addIntermediate {d : ℕ} {A : Matrix Z X K} (h : AdditiveWord W d A) :
    LayerWord d (fromBlocks (1 : Matrix (X ⊕ Y) (X ⊕ Y) K) 0
      (fromBlocks A 0 0 (0 : Matrix W Y K)) 1) := by
  have h' := (LayerWord.enlargeWorkspace h (V := Y ⊕ W) (by simp)).relabel
    (Equiv.sumSumSumComm X Z Y W)
  convert h' using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  rcases i with ((x | y) | (z | w)) <;> rcases j with ((x' | y') | (z' | w')) <;>
    simp [submatrix, fromBlocks, Matrix.one_apply]

private theorem addOutput {d : ℕ} {B : Matrix Y Z K} (h : AdditiveWord W d B) :
    LayerWord d (fromBlocks (1 : Matrix (X ⊕ Y) (X ⊕ Y) K)
      (fromBlocks (0 : Matrix X Z K) 0 B (0 : Matrix Y W K)) 0 1) := by
  let e := (((Equiv.sumComm Z Y).sumCongr (Equiv.refl (X ⊕ W))).trans
      (Equiv.sumSumSumComm Y Z X W)).trans
      ((Equiv.sumComm Y X).sumCongr (Equiv.refl (Z ⊕ W)))
  have h' := (LayerWord.enlargeWorkspace h (V := X ⊕ W) (by simp)).relabel e
  convert h' using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  rcases i with ((x | y) | (z | w)) <;> rcases j with ((x' | y') | (z' | w')) <;>
    simp [e, submatrix, fromBlocks, Matrix.one_apply]

/-- Four signed updates add `B * A` and restore the occupied intermediate array `Z`. -/
theorem AdditiveWord.mul {d e : ℕ} {A : Matrix Z X K} {B : Matrix Y Z K}
    (hA : AdditiveWord W d A) (hnA : AdditiveWord W d (-A))
    (hB : AdditiveWord W e B) (hnB : AdditiveWord W e (-B)) :
    AdditiveWord (Z ⊕ W) (2 * (d + e)) (B * A) := by
  let a := fromBlocks A 0 0 (0 : Matrix W Y K)
  let b := fromBlocks (0 : Matrix X Z K) 0 B (0 : Matrix Y W K)
  have hab : a * b = 0 := by simp [a, b, fromBlocks_multiply]
  have hna : LayerWord d (fromBlocks 1 0 (-a) 1) := by
    simpa only [a, fromBlocks_neg, neg_zero] using addIntermediate (Y := Y) hnA
  have hnb : LayerWord e (fromBlocks 1 (-b) 0 1) := by
    simpa only [b, fromBlocks_neg, neg_zero] using addOutput (X := X) hnB
  have h := layerWord_mul hnb (layerWord_mul hna
    (layerWord_mul (addOutput (X := X) hB) (addIntermediate (Y := Y) hA)))
  change LayerWord (e + (d + (e + d)))
    (fromBlocks 1 (-b) 0 1 * (fromBlocks 1 0 (-a) 1 * (fromBlocks 1 b 0 1 * fromBlocks 1 0 a 1))) at h
  rw [show e + (d + (e + d)) = 2 * (d + e) by omega] at h
  unfold AdditiveWord
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  simp [fromBlocks_multiply, Matrix.mul_add, ← Matrix.mul_assoc, hab, a, b]
  rw [← fromBlocks_one (l := X) (m := Y), fromBlocks_add]
  simp

/-- Applying the four updates twice realizes a three-factor product on arbitrary
occupied intermediate arrays. -/
theorem AdditiveWord.mul_three {V : Type} [Fintype V] [DecidableEq V] {d e f : ℕ}
    {A : Matrix Z X K} {B : Matrix V Z K} {C : Matrix Y V K}
    (hA : AdditiveWord W d A) (hnA : AdditiveWord W d (-A))
    (hB : AdditiveWord W e B) (hnB : AdditiveWord W e (-B))
    (hC : AdditiveWord W f C) (hnC : AdditiveWord W f (-C)) :
    AdditiveWord (V ⊕ (Z ⊕ W)) (2 * (2 * (d + e) + f)) (C * B * A) := by
  have hBA := AdditiveWord.mul hA hnA hB hnB
  have hnBA : AdditiveWord (Z ⊕ W) (2 * (d + e)) (-(B * A)) := by
    rw [← Matrix.neg_mul]
    exact AdditiveWord.mul hA hnA hnB (by simpa using hB)
  rw [Matrix.mul_assoc]
  exact AdditiveWord.mul hBA hnBA
    (LayerWord.enlargeWorkspace hC (by simp)) (LayerWord.enlargeWorkspace hnC (by simp))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DiagonalShear
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Disjoint scalar shears on two arrays

Each coordinate pair has its own scalar transvection. The block-diagonal word
performs all pairs simultaneously, including the identity on pairs with zero coefficient.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix

variable {K : Type*} [CommRing K] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype I] in
private theorem pairArrays_transvections (d : I → K) :
    (blockDiagonal' fun i => transvection (0 : Fin 2) 1 (d i)).submatrix
      (pairArrays I).symm (pairArrays I).symm =
    fromBlocks 1 (diagonal d) 0 1 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;>
    simp [submatrix, pairArrays, blockDiagonal'_apply, h, transvection, Matrix.single_apply,
      Matrix.one_apply, fromBlocks, diagonal]

/-- Applying a scalar shear word to each pair synchronously gives a diagonal addition. -/
theorem layerWord_diagShear_upper_of_pairs {d : ℕ} (c : I → K)
    (h : ∀ i, LayerWord d (transvection (0 : Fin 2) 1 (c i))) :
    LayerWord d (fromBlocks 1 (diagonal c) 0 1) := by
  rw [← pairArrays_transvections]
  exact (layerWord_blocks h).relabel _

/-- Diagonal additions over a ring where each scalar splits as a sum of units. -/
theorem layerWord_diagShear_lower_of_unit_split
    (hs : ∀ s : K, ∃ t : K, IsUnit t ∧ IsUnit (s-t)) (d : I → K) :
    LayerWord 6 (fromBlocks 1 0 (diagonal d) 1) := by
  have h := layerWord_diagShear_upper_of_pairs d fun i =>
    layerWord_transvection_of_unit_split hs (by decide) (d i)
  convert h.relabel (Equiv.sumComm I I) using 1
  all_goals try with_reducible_and_instances rfl
  ext (i | i) (j | j) <;> rfl

/-- The signed interchange sends the two arrays `(x, y)` to `(-y, x)`. -/
theorem layerMatrix_signedSwap :
    LayerMatrix .monomial (fromBlocks 0 (-1 : Matrix I I K) 1 0) := by
  let ε : I ⊕ I → Kˣ := Sum.elim (fun _ => -1) (fun _ => 1)
  have h : fromBlocks 0 (-1 : Matrix I I K) 1 0 =
      (fun i j => if (Equiv.sumComm I I) i = j then (ε i : K) else 0) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [fromBlocks, hij, ε]
  rw [h]
  exact LayerMatrix.monomial (Equiv.sumComm I I) ε

theorem layerWord_signedSwap :
    LayerWord 1 (fromBlocks 0 (-1 : Matrix I I K) 1 0) :=
  layerWord_of_layer layerMatrix_signedSwap

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CirculantWord
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circulant additions with occupied workspace

A normalized permutation of the Fourier frequencies implements the inverse
transform. Transforming both the source and target arrays permits an arbitrary
circulant addition using a single diagonal addition in frequency coordinates.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [Field K] {b : ℕ} [NeZero b] {u : K}
  {W : Type} [Fintype W] [DecidableEq W] {D : ℕ}

private theorem layerWord_duplicate {K : Type*} [CommRing K] {I : Type} [Fintype I] [DecidableEq I]
    {A : Matrix I I K} (hA : LayerWord D (fromBlocks A 0 0 (1 : Matrix W W K))) :
    LayerWord D (fromBlocks (fromBlocks A 0 0 A) 0 0 (1 : Matrix (W ⊕ W) (W ⊕ W) K)) := by
  have h := (layerWord_parallel hA hA).relabel (Equiv.sumSumSumComm I W I W)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext x y
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;>
    simp [submatrix, Equiv.sumSumSumComm, fromBlocks, one_apply]

/-- Conjugating diagonal additions by an occupied Fourier word adds a circulant
over the same coefficient ring. The inverse word may have a different depth. -/
theorem layerWord_circulantShear_of_inverse {K : Type*} [CommRing K] {u : K}
    {U : Matrix (Fin b) (Fin b) K} {E s : ℕ} (hu : u ^ b = 1)
    (hinv : U * geometricMatrix b u = 1) (v : Fin b → K)
    (hF : LayerWord D (fromBlocks (geometricMatrix b u) 0 0 (1 : Matrix W W K)))
    (hU : LayerWord E (fromBlocks U 0 0 (1 : Matrix W W K)))
    (hdiag : LayerWord s (fromBlocks 1 0 (diagonal ((geometricMatrix b u).mulVec v)) 1)) :
    LayerWord (E+s+D) (fromBlocks (fromBlocks 1 0 (circulant v) 1) 0 0
      (1 : Matrix (W ⊕ W) (W ⊕ W) K)) := by
  have hcir : U * diagonal ((geometricMatrix b u).mulVec v) * geometricMatrix b u = circulant v := by
    rw [Matrix.mul_assoc, ← fourier_mul_circulant_of_pow_eq_one hu v, ← Matrix.mul_assoc,
      hinv, Matrix.one_mul]
  have h := layerWord_mul
    (layerWord_mul (layerWord_duplicate hU) (layerWord_parallel hdiag (layerWord_one (I := W ⊕ W) s)))
    (layerWord_duplicate hF)
  simpa [fromBlocks_multiply, hinv, hcir] using h

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PaddingWords
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Words for additive padding and truncation

An embedding pairs each short-array register with its image in a longer array.
Constant scalar shears on the pairs implement signed padding and truncation.
All remaining registers keep their initial contents.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Matrix

variable {K : Type*} [CommRing K] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

private theorem layerWord_partialPairs (e : I ↪ J) (u v : K) {d : ℕ}
    (h : LayerWord d (fromBlocks (1 : Matrix I I K) (diagonal fun _ => u)
        (diagonal fun _ => v) 1)) :
    LayerWord d (fromBlocks (1 : Matrix I I K)
      (u • (1 : Matrix J J K).submatrix e (Equiv.refl J))
      (v • (1 : Matrix J J K).submatrix (Equiv.refl J) e) 1) := by
  classical
  let C := {j : J // j ∉ Set.range e}
  let split : I ⊕ C ≃ J :=
    ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  let q : (I ⊕ I) ⊕ C ≃ I ⊕ J :=
    (Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr split)
  have h₀ (i : I) : q (.inl (.inl i)) = .inl i := rfl
  have h₁ (i : I) : q (.inl (.inr i)) = .inr (e i) := rfl
  have h₂ (j : C) : q (.inr j) = .inr j.val := rfl
  have hv (i : I) (j : C) : e i ≠ j.val := fun eq => j.prop ⟨i, eq⟩
  convert (layerWord_parallel h (layerWord_one (K := K) (I := C) d)).relabel q using 1
  all_goals try with_reducible_and_instances rfl
  ext i j
  obtain ⟨i, rfl⟩ := q.surjective i
  obtain ⟨j, rfl⟩ := q.surjective j
  simp only [submatrix_apply, Equiv.symm_apply_apply]
  rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
    simp [h₀, h₁, h₂, Matrix.fromBlocks, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.submatrix, e.injective.eq_iff, hv, Ne.symm (hv _ _), Subtype.val_injective.eq_iff, smul_eq_mul,
      mul_ite]

/-- Signed padding needs only the word for a single scalar transvection. -/
theorem layerWord_add_padding_of_pair (e : I ↪ J) (c : K) {d : ℕ}
    (hc : LayerWord d (transvection (0 : Fin 2) 1 c)) :
    LayerWord d (fromBlocks (1 : Matrix I I K) 0
      (c • (1 : Matrix J J K).submatrix (Equiv.refl J) e) 1) := by
  have h := layerWord_diagShear_upper_of_pairs (fun _ : I => c) (fun _ => hc)
  have h' : LayerWord d (fromBlocks 1 0 (diagonal fun _ : I => c) 1) := by
    convert h.relabel (Equiv.sumComm I I) using 1
    all_goals try with_reducible_and_instances rfl
    ext (i | i) (j | j) <;> rfl
  simpa using layerWord_partialPairs e 0 c (by simpa using h')

/-- Signed truncation needs only the word for a single scalar transvection. -/
theorem layerWord_add_truncation_of_pair (e : I ↪ J) (c : K) {d : ℕ}
    (hc : LayerWord d (transvection (0 : Fin 2) 1 c)) :
    LayerWord d (fromBlocks (1 : Matrix J J K) 0
      (c • (1 : Matrix J J K).submatrix e (Equiv.refl J)) 1) := by
  have h := layerWord_diagShear_upper_of_pairs (fun _ : I => c) (fun _ => hc)
  have hp := layerWord_partialPairs e c 0 (by simpa using h)
  have hw := hp.relabel (Equiv.sumComm I J)
  simp only [zero_smul] at hw
  convert hw using 1
  all_goals try with_reducible_and_instances rfl
  ext (i | i) (j | j) <;> rfl

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ToeplitzAdditiveWord
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Adding a Toeplitz product with occupied workspace

Signed padding and truncation surround a circulant addition. Each of the two
compositions restores its length-`b` intermediate array, so all workspace starts
with arbitrary contents and can be reused after the word.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {K : Type*} [Field K] {a b D : ℕ} [NeZero b] {u : K}
  {W : Type} [Fintype W] [DecidableEq W]

/-- A rectangular Toeplitz addition over a protected ring. Both cyclic arrays
and the two Fourier workspaces are returned with their original contents. -/
theorem additiveWord_rectangularToeplitz_of_inverse {K : Type*} [CommRing K] {u : K} {e E : ℕ}
    {U : Matrix (Fin b) (Fin b) K} (hab : a + e ≤ b) (hu : u ^ b = 1)
    (hinv : U * geometricMatrix b u = 1)
    (hs : ∀ s : K, ∃ t : K, IsUnit t ∧ IsUnit (s-t)) (c : ℤ → K)
    (hF : OccupiedWord W D (geometricMatrix b u)) (hU : OccupiedWord W E U) :
    AdditiveWord (Fin b ⊕ (Fin b ⊕ (W ⊕ W))) (4*(E+D)+42) (rectangularToeplitz a e c) := by
  let src := Fin.castLEEmb (by omega : e ≤ b)
  let tgt := Fin.castLEEmb (by omega : a ≤ b)
  let J := (1 : Matrix (Fin b) (Fin b) K).submatrix (Equiv.refl _) src
  let R := (1 : Matrix (Fin b) (Fin b) K).submatrix tgt (Equiv.refl _)
  obtain ⟨v, hv⟩ := rectangularToeplitz_eq_compressed_circulant hab c
  change rectangularToeplitz a e c = R * circulant v * J at hv
  have hJ (s : Kˣ) : AdditiveWord (W ⊕ W) 3 ((s : K) • J) :=
    (layerWord_add_padding_of_pair src (s : K) (layerWord_transvection_unit (by decide) s)).occupied
  have hR (s : Kˣ) : AdditiveWord (W ⊕ W) 3 ((s : K) • R) :=
    (layerWord_add_truncation_of_pair tgt (s : K) (layerWord_transvection_unit (by decide) s)).occupied
  have hL (w : Fin b → K) : AdditiveWord (W ⊕ W) (E+6+D) (circulant w) :=
    layerWord_circulantShear_of_inverse hu hinv w hF hU (layerWord_diagShear_lower_of_unit_split hs _)
  rw [hv, show 4*(E+D)+42 = 2*(2*(3+(E+6+D))+3) by omega]
  exact AdditiveWord.mul_three (by simpa using hJ 1) (by simpa using hJ (-1))
    (hL v) (by rw [← circulant_neg]; exact hL (-v)) (by simpa using hR 1) (by simpa using hR (-1))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicFourierToeplitz
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rectangular Toeplitz additions over the protected rings

Both radix choices use two occupied cyclic arrays. All coefficients of the
word lie in the same ring as the supplied Fourier root and Toeplitz entries.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R] {r a e : ℕ}

/-- The dyadic and ternary short transforms each give an additive Toeplitz word
of depth linear in the radix exponent, restoring two length-`r^j` arrays. -/
theorem protected_rectangularToeplitz_word (hr : r = 2 ∨ r = 3) (j : ℕ)
    (hab : a + e ≤ r ^ j) (u : Rˣ) (hu : u ^ (r ^ j) = 1) (hb : IsUnit ((r ^ j : ℕ) : R))
    (hsep : Pairwise fun i k : Fin (r ^ j) ↦ IsUnit ((u : R)^i.val - (u : R)^k.val))
    (hs : ∀ s : R, ∃ t : R, IsUnit t ∧ IsUnit (s-t)) (c : ℤ → R) :
    AdditiveWord (Fin (r^j) ⊕ (Fin (r^j) ⊕ (Empty ⊕ Empty))) (104*j+46)
      (rectangularToeplitz a e c) := by
  have hr0 : r ≠ 0 := by rcases hr with rfl | rfl <;> decide
  let : NeZero (r^j) := ⟨pow_ne_zero j hr0⟩
  have hpow : (u : R)^(r^j) = 1 := by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
  have hF := (layerWord_smallRadixPow_of_separated hr j hpow hsep).occupied (W := Empty)
  have hU := occupiedWord_inverse_geometricMatrix_of_separated u hu hb hsep hF
  have h := additiveWord_rectangularToeplitz_of_inverse hab hpow
    (inverse_geometricMatrix_mul_of_separated u hu hb hsep) hs c hF hU
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  omega

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GeometricNewton
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Newton factorization of geometric evaluation matrices -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Matrix Polynomial
open scoped Matrix

variable {K : Type*}

section Ring

variable [CommRing K]

lemma geometricNewton_cross (q : K) (i j : ℕ) (hji : j ≤ i) :
    (∏ k ∈ range j, (q ^ i - q ^ k)) * geometricFactorial q (i - j) =
      newtonColumnFactor q j * geometricFactorial q i := by
  induction j with
  | zero => simp [newtonColumnFactor]
  | succ j ih =>
    have hj : j ≤ i := by omega
    have he : i - j = i - (j + 1) + 1 := by omega
    have hH : geometricFactorial q (i - j) =
        geometricFactorial q (i - (j + 1)) * (1 - q ^ (i - j)) := by
      conv_lhs => rw [he]
      unfold geometricFactorial
      rw [prod_range_succ, ← he]
    have hx : q ^ i - q ^ j = -(q ^ j) * (1 - q ^ (i - j)) := by
      conv_lhs => lhs; rw [← Nat.add_sub_of_le hj, pow_add]
      ring
    have hcol : newtonColumnFactor q (j + 1) = newtonColumnFactor q j * -(q ^ j) := by
      simp [newtonColumnFactor, Nat.choose_succ_succ, pow_succ, pow_add]
      ring
    rw [prod_range_succ, hx, hcol]
    calc
      _ = -(q ^ j) * ((∏ k ∈ range j, (q ^ i - q ^ k)) * geometricFactorial q (i - j)) := by
        rw [hH]; ring
      _ = _ := by rw [ih hj]; ring

/-- Newton evaluation is lower triangular. -/
theorem geometricNewtonMatrix_lower (a : ℕ) (q : K) :
    (geometricNewtonMatrix a q).IsLowerTriangular := by
  intro i j hij
  apply prod_eq_zero (mem_range.mpr (show i.val < j.val from hij))
  exact sub_self _

end Ring

section RingFactorization

variable [CommRing K] [Nontrivial K]

/-- The symmetric geometric Vandermonde factors through its Newton evaluations,
with the diagonal of these evaluations supplying the middle pivot matrix. -/
theorem geometric_newton_factorization_of_unit_pivots {a : ℕ} (q : K)
    (hu : ∀ i, IsUnit (geometricNewtonMatrix a q i i)) :
    let L := geometricNewtonMatrix a q
    geometricMatrix a q = L * (diagonal (fun i ↦ L i i))⁻¹ * Lᵀ := by
  classical
  let L := geometricNewtonMatrix a q
  let V := geometricMatrix a q
  let p := fun (j : Fin a) ↦ geometricNewtonPolynomial q j.val
  let P := Matrix.of (fun (i j : Fin a) ↦ (p j).coeff i.val)
  let D := diagonal (fun i ↦ L i i)
  have hdeg (i : Fin a) : (p i).natDegree = i.val := by
    exact (natDegree_finsetProd_X_sub_C_eq_card (range i.val) (fun k ↦ q ^ k)).trans (card_range _)
  have hmon (i : Fin a) : (p i).Monic := monic_prod_X_sub_C _ _
  have hVP : V * P = L := by
    rw [show V * P = Matrix.of (fun i j ↦ (p j).eval (q ^ i.val)) from
      (eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials _ p (fun i ↦ (hdeg i).le)).symm]
    ext i j
    simp [p, L, geometricNewtonPolynomial, geometricNewtonMatrix, Polynomial.eval_prod]
  have hP : P.IsUpperTriangular :=
    Matrix.matrixOfPolynomials_blockTriangular p (fun i ↦ (hdeg i).le)
  have hL : L.IsLowerTriangular := geometricNewtonMatrix_lower a q
  have hPl : Pᵀ.IsLowerTriangular := hP.transpose
  have hV : Vᵀ = V := by
    ext i j
    simp [V, geometricMatrix, vandermonde_apply, ← pow_mul, Nat.mul_comm]
  have hLt : Lᵀ = Pᵀ * V := by rw [← hVP, transpose_mul, hV]
  have hsym : (Pᵀ * L)ᵀ = Pᵀ * L := by rw [transpose_mul, transpose_transpose, hLt, Matrix.mul_assoc, hVP]
  have hdiag : Pᵀ * L = D := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [(hPl.mul hL) hij]
      simp [D, hij.ne]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [P, D, ← hdeg i, (hmon i).coeff_natDegree]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hk | hk
        · simp [hL (i := k) (j := i) hk]
        · simp [Matrix.transpose_apply, hP (i := k) (j := i) hk]
      · simp
    · rw [← congrFun (congrFun hsym i) j, transpose_apply, (hPl.mul hL) hji]
      simp [D, hji.ne']
  have hdu : IsUnit D.det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr hu
  have hleft : (D⁻¹ * Lᵀ) * P = 1 := by
    rw [Matrix.mul_assoc, hLt, Matrix.mul_assoc, hVP, hdiag, Matrix.nonsing_inv_mul _ hdu]
  have hright : P * (D⁻¹ * Lᵀ) = 1 := mul_eq_one_comm.mp hleft
  change V = L * D⁻¹ * Lᵀ
  calc
    V = V * (P * (D⁻¹ * Lᵀ)) := by rw [hright, Matrix.mul_one]
    _ = L * D⁻¹ * Lᵀ := by rw [← Matrix.mul_assoc, hVP, Matrix.mul_assoc]

end RingFactorization

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicFourierNewton
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Newton factors over a protected coefficient domain

All inverses in the geometric Newton factorization are inverses of units of
the original ring. In particular the Fourier and inverse Fourier transforms
at a primitive root of unit order admit factorizations over that same ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Matrix ExactFourier.CoefficientTime
open scoped Ring Matrix

variable {R : Type*} [CommRing R] {a : ℕ}

private theorem inverse_unitriangular_toeplitz (f : PowerSeries R) (hf : f.constantCoeff = 1) :
    (truncMatrix a f)⁻¹ = truncMatrix a (f.invOfUnit 1) := by
  apply Matrix.inv_eq_right_inv
  rw [← truncMatrix_mul, PowerSeries.mul_invOfUnit f 1 (by simpa using hf), truncMatrix_one]

theorem ProtectedNewtonFactor.inv {A : Matrix (Fin a) (Fin a) R}
    (h : ProtectedNewtonFactor A) : ProtectedNewtonFactor A⁻¹ := by
  cases h with
  | diagonal d hd =>
    rw [Matrix.inv_diagonal]
    exact .diagonal _ (Pi.isUnit_iff.mp (Pi.isUnit_iff.mpr hd).ringInverse)
  | lower f hf =>
    rw [inverse_unitriangular_toeplitz f hf]
    exact .lower _ (by simp [PowerSeries.constantCoeff_invOfUnit])
  | upper f hf =>
    rw [← Matrix.transpose_nonsing_inv, inverse_unitriangular_toeplitz f hf]
    exact .upper _ (by simp [PowerSeries.constantCoeff_invOfUnit])

/-- Newton evaluation splits into a pair of invertible scalings and one
unitriangular Toeplitz factor whenever the geometric factorials are units. -/
theorem protectedNewtonMatrix_toeplitz (q : R)
    (hfact : ∀ k < a, IsUnit (geometricFactorial q k)) :
    geometricNewtonMatrix a q =
      diagonal (fun i : Fin a ↦ geometricFactorial q i.val) *
      truncMatrix a (PowerSeries.mk fun k ↦ (geometricFactorial q k)⁻¹ʳ) *
      diagonal (fun i : Fin a ↦ newtonColumnFactor q i.val) := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hji : j.val ≤ i.val
  · simp only [truncMatrix, hji, ite_true, if_true, PowerSeries.coeff_mk]
    rw [mul_right_comm]
    apply (Ring.eq_mul_inverse_iff_mul_eq _ _ _ (hfact _ ((Nat.sub_le _ _).trans_lt i.isLt))).mpr
    rw [mul_comm (geometricFactorial _ _)]
    exact geometricNewton_cross q i.val j.val hji
  · rw [geometricNewtonMatrix_lower a q (i := i) (j := j) (lt_of_not_ge hji)]
    simp [truncMatrix, hji]

/-- The geometric evaluations at unit-separated powers of a unit split into
seven protected factors in either direction. The coefficient ring may have
zero divisors, as it does in the jet extension. -/
theorem protectedGeometric_and_inverse_factors [Nontrivial R] {q : R} (hq : IsUnit q)
    (hsep : Pairwise fun i j : Fin a ↦ IsUnit (q ^ i.val - q ^ j.val))
    (A : Matrix (Fin a) (Fin a) R)
    (hA : A = geometricMatrix a q ∨ A = (geometricMatrix a q)⁻¹) :
    ∃ factors : List (Matrix (Fin a) (Fin a) R), factors.length = 7 ∧
      (∀ B ∈ factors, ProtectedNewtonFactor B) ∧ factors.prod = A := by
  classical
  have hfact (k : ℕ) (hk : k < a) : IsUnit (geometricFactorial q k) := by
    apply IsUnit.prod_iff.mpr
    intro j hj
    have hj' := mem_range.mp hj
    let s : Fin a := ⟨0, by omega⟩
    let t : Fin a := ⟨j+1, by omega⟩
    have hst : s ≠ t := fun eq ↦ Nat.succ_ne_zero j (congrArg Fin.val eq).symm
    simpa [s, t] using hsep hst
  let b (i : Fin a) := geometricFactorial q i.val
  let c (i : Fin a) := newtonColumnFactor q i.val
  let f : PowerSeries R := PowerSeries.mk fun k ↦ (geometricFactorial q k)⁻¹ʳ
  let d (i : Fin a) := geometricNewtonMatrix a q i i
  have hc (i : Fin a) : IsUnit (c i) :=
    (isUnit_one.neg.pow _).mul (hq.pow _)
  have hd (i : Fin a) : IsUnit (d i) := by
    have he := geometricNewton_cross q i.val i.val le_rfl
    simp only [Nat.sub_self, geometricFactorial, prod_range_zero, mul_one] at he
    change IsUnit (∏ k ∈ range i.val, (q ^ i.val - q ^ k))
    rw [he]
    exact (hc i).mul (hfact i.val i.isLt)
  let l := [diagonal b, truncMatrix a f, diagonal c, (diagonal d)⁻¹,
            diagonal c, (truncMatrix a f)ᵀ, diagonal b]
  have hf : f.constantCoeff = 1 := by simp [f, geometricFactorial, PowerSeries.constantCoeff_mk]
  have hb' : ProtectedNewtonFactor (diagonal b) := .diagonal _ fun i ↦ hfact i.val i.isLt
  have hc' : ProtectedNewtonFactor (diagonal c) := .diagonal _ hc
  have hd' : ProtectedNewtonFactor (diagonal d) := .diagonal _ hd
  have hall : ∀ B ∈ l, ProtectedNewtonFactor B := by
    simp [l, hb', hc', hd'.inv, ProtectedNewtonFactor.lower f hf, ProtectedNewtonFactor.upper f hf]
  have hp : l.prod = geometricMatrix a q := by
    have h := geometric_newton_factorization_of_unit_pivots q hd
    change geometricMatrix a q = geometricNewtonMatrix a q * (diagonal d)⁻¹ *
      (geometricNewtonMatrix a q)ᵀ at h
    have hl : geometricNewtonMatrix a q = diagonal b * truncMatrix a f * diagonal c :=
      protectedNewtonMatrix_toeplitz q hfact
    rw [h, hl]
    simp [l, Matrix.transpose_mul, Matrix.mul_assoc]
  rcases hA with rfl | rfl
  · exact ⟨l, rfl, hall, hp⟩
  · refine ⟨l.reverse.map Inv.inv, by simp [l], ?_, ?_⟩
    · intro B hB
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hB
      exact (hall C (List.mem_reverse.mp hC)).inv
    · rw [← Matrix.list_prod_inv_reverse, hp]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_GeometricCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circuit cost of a geometric factor from fixed convolution -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open ExactFourier.CoefficientTime Matrix
open scoped Matrix

variable {K : Type*} [Field K]

/-- Turning a lower triangular Toeplitz matrix upside-down gives its transpose. -/
theorem truncMatrix_transpose_reindex {K : Type*} [CommSemiring K] (a : ℕ) (f : PowerSeries K) :
    (truncMatrix a f)ᵀ = Matrix.reindex Fin.revPerm Fin.revPerm (truncMatrix a f) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Fin.revPerm_symm, Fin.revPerm_apply, truncMatrix, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  have hle : a - (j.val + 1) ≤ a - (i.val + 1) ↔ i.val ≤ j.val := by omega
  have hsub : a - (i.val + 1) - (a - (j.val + 1)) = j.val - i.val := by omega
  simp only [hle, hsub]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ToeplitzWorkspace
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Borrowed registers for triangular Toeplitz multiplication

The coefficient recursion implements the diagonal commutator. A product of
three additive shears and one signed interchange implements a simultaneous
Toeplitz map and inverse on two occupied arrays.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section
open scoped Ring
variable {K : Type*} [CommRing K]

/-- The truncated equation f(uX)=h(X)f(X), solved coefficient by coefficient. -/
theorem exists_scaling_series_of_units {a : ℕ} {u : K}
    (hu : ∀ i, 0 < i → i < a → IsUnit (u ^ i - 1))
    (h : PowerSeries K) (hh : h.constantCoeff = 1) :
    ∃ f : PowerSeries K, f.constantCoeff = 1 ∧
      ∀ i < a, u^i * PowerSeries.coeff i f = PowerSeries.coeff i (h*f) := by
  let f := PowerSeries.mk (scalingCoeff u h)
  have hf0 : f.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [f, scalingCoeff]
  refine ⟨f,hf0,?_⟩
  intro i hi
  rcases eq_or_ne i 0 with rfl | hne
  · simp [hf0, hh]
  have hunit := hu i (Nat.pos_of_ne_zero hne) hi
  rw [mul_comm h f, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ]
  simp only [Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hh, mul_one,
    f, PowerSeries.coeff_mk]
  rw [← Fin.sum_univ_eq_sum_range]
  have hs : scalingCoeff u h i =
      (∑ j : Fin i, scalingCoeff u h j.val * PowerSeries.coeff (i-j.val) h) * (u^i-1)⁻¹ʳ := by
    rw [scalingCoeff, ite_eq_right hne]
  have hc := congrArg (· * (u^i-1)) hs
  rw [Ring.inverse_mul_cancel_right _ _ hunit] at hc
  linear_combination hc

open ExactFourier.CoefficientTime

/-- Unit differences of powers give a commutator expression without division
outside the coefficient ring. The two Toeplitz factors are mutual inverses. -/
theorem toeplitz_commutator_units {a : ℕ} (u : Kˣ)
    (hu : ∀ i, 0 < i → i < a → IsUnit ((u : K)^i - 1))
    (h : PowerSeries K) (hh : h.constantCoeff = 1) :
    ∃ f : (PowerSeries K)ˣ, truncMatrix a h =
      scalingDiagonal a (u : K) * truncMatrix a (f : PowerSeries K) *
        scalingDiagonal a (↑u⁻¹ : K) * truncMatrix a (↑f⁻¹ : PowerSeries K) := by
  obtain ⟨f, hf, he⟩ := exists_scaling_series_of_units hu h hh
  obtain ⟨F, hF⟩ : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (hf ▸ isUnit_one)
  subst f
  refine ⟨F, ?_⟩
  have hDS : scalingDiagonal a (u : K) * truncMatrix a (F : PowerSeries K) =
      truncMatrix a (h*(F : PowerSeries K)) * scalingDiagonal a (u : K) := by
    ext i j
    simp only [scalingDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, truncMatrix]
    split_ifs with hij
    · rw [← he (i.val-j.val) (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)]
      rw [show (u : K) ^ i.val = u ^ (i.val - j.val) * u ^ j.val by rw [← pow_add, Nat.sub_add_cancel hij]]
      ring
    · simp
  have hinv : scalingDiagonal a (u : K) * scalingDiagonal a (↑u⁻¹ : K) = 1 := by
    rw [scalingDiagonal, scalingDiagonal, Matrix.diagonal_mul_diagonal]
    simp [← mul_pow, ← Matrix.diagonal_one]
  rw [hDS, Matrix.mul_assoc (truncMatrix a _), hinv, Matrix.mul_one, ← truncMatrix_mul,
    mul_assoc, Units.mul_inv, mul_one]

/-- On two occupied arrays, three additive updates and a signed interchange
implement a simultaneous map and inverse. -/
theorem paired_toeplitz_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S T : Matrix ι ι K) (hST : S * T = 1) (hTS : T * S = 1) :
    Matrix.fromBlocks 1 S 0 1 * Matrix.fromBlocks 1 0 (-T) 1 *
        Matrix.fromBlocks 1 S 0 1 * Matrix.fromBlocks 0 (-1) 1 0 =
      Matrix.fromBlocks S 0 0 T := by
  simp [Matrix.fromBlocks_multiply, hST, hTS]

/-- Conjugating the paired maps acts on the first array and restores the second,
including when the second array starts with arbitrary contents. -/
theorem paired_commutator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D D' S T : Matrix ι ι K) (hTS : T * S = 1) :
    Matrix.fromBlocks D 0 0 (1 : Matrix ι ι K) * Matrix.fromBlocks S 0 0 T *
        Matrix.fromBlocks D' 0 0 1 * Matrix.fromBlocks T 0 0 S =
      Matrix.fromBlocks (D * S * D' * T) 0 0 1 := by
  simp [Matrix.fromBlocks_multiply, hTS]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TriangularToeplitzWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From additive Toeplitz operations to triangular Toeplitz factors

The commutator returns the partner array and every temporary register. The
bound on the number of slot pairs is uniform in the matrix size and field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

section

open Matrix ExactFourier.CoefficientTime

variable {K : Type*} [CommRing K] {W I : Type} [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I]

private theorem additiveWord_upper {d : ℕ} {S : Matrix I I K} (h : AdditiveWord W d S) :
    OccupiedWord W d (fromBlocks 1 S 0 1) := by
  have h' := OccupiedWord.relabel h (Equiv.sumComm I I)
  convert h' using 1
  all_goals try with_reducible_and_instances rfl
  ext (i|i) (j|j) <;> rfl

private theorem occupiedWord_pair {d : ℕ} {S T : Matrix I I K}
    (hST : S*T = 1) (hTS : T*S = 1) (hS : AdditiveWord W d S) (hT : AdditiveWord W d (-T)) :
    OccupiedWord W (3*d+1) (fromBlocks S 0 0 T) := by
  rw [← paired_toeplitz_factorization S T hST hTS, show 3*d+1 = d+d+d+1 by omega]
  exact (((additiveWord_upper hS).mul hT).mul (additiveWord_upper hS)).mul
    (LayerWord.occupied layerWord_signedSwap)

private theorem trunc_eq_toeplitz (a : ℕ) (f : PowerSeries K) :
    truncMatrix a f = toeplitzOfOffsets a (seriesOffsets f) := by
  ext i j
  by_cases hi : j.val ≤ i.val
  · have he : ((i.val : ℤ) - j.val).toNat = i.val - j.val := by omega
    simp [truncMatrix, toeplitzOfOffsets, seriesOffsets, hi, he]
  · simp [truncMatrix, toeplitzOfOffsets, seriesOffsets, hi]

/-- A unitriangular Toeplitz factor acts on one occupied array, restoring
its partner array and the workspace of the additive Toeplitz updates. -/
theorem lowerUnitToeplitz_word_of_units {a d : ℕ} (u : Kˣ)
    (hu : ∀ i, 0 < i → i < a → IsUnit ((u : K)^i - 1))
    (hadd : ∀ c : ℤ → K, AdditiveWord W d (toeplitzOfOffsets a c))
    {h : PowerSeries K} (hh : h.constantCoeff = 1) :
    OccupiedWord (Fin a ⊕ W) (6*d+4) (truncMatrix a h) := by
  obtain ⟨f, hc⟩ := toeplitz_commutator_units u hu h hh
  let S := truncMatrix a (f : PowerSeries K)
  let T := truncMatrix a (↑f⁻¹ : PowerSeries K)
  have hST : S*T=1 := by simp [S, T, ← truncMatrix_mul]
  have hTS : T*S=1 := by simp [S, T, ← truncMatrix_mul]
  have hpos (g : PowerSeries K) : AdditiveWord W d (truncMatrix a g) := by
    rw [trunc_eq_toeplitz]
    apply hadd
  have hneg (g : PowerSeries K) : AdditiveWord W d (-(truncMatrix a g)) := by
    rw [trunc_eq_toeplitz]
    exact hadd (fun k ↦ -seriesOffsets g k)
  have hB := occupiedWord_pair hST hTS (hpos _) (hneg _)
  have hB' := occupiedWord_pair hTS hST (hpos _) (hneg _)
  have hdi (v : Kˣ) : OccupiedWord W 1
      (fromBlocks (scalingDiagonal a (v : K)) 0 0 (1 : Matrix (Fin a) (Fin a) K)) :=
    (layerWord_parallel (layerWord_of_layer (layerMatrix_diagonal_units
      (fun i : Fin a ↦ v.isUnit.pow i.val))) (layerWord_one (I := Fin a) (K := K) 1)).occupied
  let D := scalingDiagonal a (u : K)
  let D' := scalingDiagonal a (↑u⁻¹ : K)
  have hword : OccupiedWord W (1+(3*d+1)+1+(3*d+1))
      (fromBlocks D 0 0 (1 : Matrix (Fin a) (Fin a) K) * fromBlocks S 0 0 T *
       fromBlocks D' 0 0 1 * fromBlocks T 0 0 S) :=
    (((hdi u).mul hB).mul (hdi u⁻¹)).mul hB'
  rw [paired_commutator D D' S T hTS, show 1+(3*d+1)+1+(3*d+1) = 6*d+4 by omega] at hword
  rw [hc]
  exact OccupiedWord.assoc hword

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicToeplitzWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Occupied-register words for protected Newton factors -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix ExactFourier.CoefficientTime

variable {R : Type*} [CommRing R] {W : Type} [Fintype W] [DecidableEq W] {a d : ℕ}

/-- Additive updates at the same width suffice for all three Newton factors.
The partner array is restored and the ring scalars used for the diagonal
commutator are fixed independently of the input. -/
theorem protectedNewtonFactor_word_of_additive (_ha : 0 < a) (u : Rˣ)
    (hu : ∀ i, 0 < i → i < a → IsUnit ((u : R)^i - 1))
    (hadd : ∀ c : ℤ → R, AdditiveWord W d (toeplitzOfOffsets a c))
    {A : Matrix (Fin a) (Fin a) R} (hA : ProtectedNewtonFactor A) :
    OccupiedWord (Fin a ⊕ W) (6*d+4) A := by
  cases hA with
  | diagonal v hv =>
    exact LayerWord.pad (by omega) ((layerWord_of_layer (layerMatrix_diagonal_units hv)).occupied)
  | lower f hf => exact lowerUnitToeplitz_word_of_units u hu hadd hf
  | upper f hf =>
    rw [truncMatrix_transpose_reindex]
    exact (lowerUnitToeplitz_word_of_units u hu hadd hf).relabel Fin.revPerm

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicFourierWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Protected Fourier words of arbitrary order

The auxiliary FFT uses the least power of two or three at least twice the
input width. Both transform directions use at most thirteen auxiliary
registers per input register.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R] {a B r : ℕ}

private theorem protected_padding (hr : r = 2 ∨ r = 3) (ha : 0 < a) (haB : a ≤ B) :
    let j := Nat.clog r (2*a)
    2*a ≤ r^j ∧ r^j ≤ 6*a ∧ j ≤ 1 + Nat.clog 2 (2+B) := by
  have hr₂ : 2 ≤ r := by omega
  have hr₃ : r ≤ 3 := by omega
  let j := Nat.clog r (2*a)
  have hj : 0 < j := Nat.clog_pos (by omega) (by omega)
  refine ⟨Nat.le_pow_clog (by omega) _, ?_, ?_⟩
  · have hlt := Nat.pow_pred_clog_lt_self (by omega : 1 < r) (show 1 < 2*a by omega)
    change r ^ j.pred < 2*a at hlt
    change r ^ j ≤ 6*a
    rw [← Nat.succ_pred_eq_of_pos hj, pow_succ]
    exact (Nat.mul_le_mul hlt.le hr₃).trans (by omega)
  · apply Nat.clog_le_of_le_pow
    rw [pow_add, pow_one]
    have h := (Nat.le_pow_clog (by decide : 1 < 2) (2+B)).trans
      (Nat.pow_le_pow_left hr₂ _)
    exact Nat.mul_le_mul hr₂ (by omega)

/-- A protected forward or inverse transform at unit-separated nodes, with a
depth bound uniform over the ring, the radix, and every width up to `B`. -/
theorem protectedFourier_word_up_to
    (hr : r = 2 ∨ r = 3) (ha : 0 < a) (haB : a ≤ B)
    (hroots : ∀ j, r^j ≤ 8*B → IsUnit ((r^j : ℕ) : R) ∧ ∃ u : Rˣ, u^(r^j) = 1 ∧
      Pairwise fun i k : Fin (r^j) ↦ IsUnit ((u : R)^i.val - (u : R)^k.val))
    (hs : ∀ s : R, ∃ t : R, IsUnit t ∧ IsUnit (s-t)) {q : R} (hq : IsUnit q)
    (hsep : Pairwise fun i j : Fin a ↦ IsUnit (q^i.val - q^j.val))
    {A : Matrix (Fin a) (Fin a) R} (hA : A = geometricMatrix a q ∨ A = (geometricMatrix a q)⁻¹) :
    OccupiedWord (Fin (13*a)) (6400*(1 + Nat.clog 2 (2+B))) A := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    unfold OccupiedWord
    rw [Subsingleton.elim (Matrix.fromBlocks A 0 0 (1 : Matrix (Fin (13*a)) (Fin (13*a)) R)) 1]
    exact layerWord_one _
  | inr h =>
    let j := Nat.clog r (2*a)
    obtain ⟨hb₁, hb₂, hj⟩ := protected_padding hr ha haB
    change 2*a ≤ r^j at hb₁
    change r^j ≤ 6*a at hb₂
    change j ≤ 1 + Nat.clog 2 (2+B) at hj
    obtain ⟨hb,u,hu,hp⟩ := hroots j (by omega)
    have hadd := protected_rectangularToeplitz_word (a := a) (e := a) hr j (by omega) u hu hb hp hs
    have hd (k : ℕ) (hk : 0 < k) (hka : k < a) : IsUnit ((u : R)^k - 1) := by
      let i : Fin (r^j) := ⟨k, by omega⟩
      let z : Fin (r^j) := ⟨0, by omega⟩
      have hiz : i ≠ z := fun e ↦ hk.ne' (congrArg Fin.val e)
      simpa [i, z] using hp hiz
    obtain ⟨l, hl, hf, rfl⟩ := protectedGeometric_and_inverse_factors hq hsep A hA
    have hw := occupiedWord_list_prod l fun M hM ↦ protectedNewtonFactor_word_of_additive ha u hd hadd (hf M hM)
    rw [hl] at hw
    apply LayerWord.pad _ (hw.enlargeWorkspace (V := Fin (13*a)) ?_)
    · omega
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_empty, add_zero]
      omega

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPrimeConversionWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Protected words for conversion on a whole prime cyclic axis

Both directions use the same number of layers and restore the workspace.
Two copies of the padded transform workspace suffice for the two signed rows.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix
open scoped Kronecker

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

private theorem map_rawTransform (φ : R →+* S) (D : Matrix (Fin m) (Fin m) R) :
    (atTwoRawTransform D).map φ = atTwoRawTransform (D.map φ) := by
  ext (i | i) (j | j) <;> simp [atTwoRawTransform, Matrix.map_apply, kroneckerMap_apply,
    Matrix.one_apply, apply_ite φ]

private theorem map_dft (φ : R →+* S) (q : R) :
    (dftMatrix m q).map φ = dftMatrix m (φ q) := by
  ext i j
  simp [dftMatrix]

private theorem rawFourier_pair_map (φ : R →+* S) {d : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    [NeZero m] (u : Rˣ) (hu : u^m = 1) (hm : IsUnit (m:R))
    (hs : ∀ i j : Fin m, i ≠ j → IsUnit ((u:R)^i.val - (u:R)^j.val))
    (hF : OccupiedWord W d (geometricMatrix m (φ (u:R)))) :
    OccupiedWord (Bool × W) (1+d)
      ((atTwoRawTransform ((↑hm.unit⁻¹:R) • dftMatrix m (u:R))).map φ) ∧
    OccupiedWord (Bool × W) (1+(1+d))
      ((atTwoRawTransform (dftMatrix m (↑u⁻¹:R))).map φ) := by
  let v := Units.map φ.toMonoidHom u
  have hv : v^m = 1 := by simp [v, ← map_pow, hu]
  have hm' : IsUnit (m:S) := by simpa using hm.map φ
  have hs' : Pairwise fun i j : Fin m => IsUnit ((v:S)^i.val - (v:S)^j.val) := by
    intro i j h
    simpa [v] using (hs i j h).map φ
  obtain ⟨hA,hB⟩ := occupiedWord_atTwoRawFourier_pair v hv hm' hs' hF
  have hunit : Units.map φ.toMonoidHom hm.unit = hm'.unit := Units.ext (by simp)
  have hnorm : φ (↑hm.unit⁻¹:R) = (↑hm'.unit⁻¹:S) := by
    change (↑((Units.map φ.toMonoidHom) hm.unit⁻¹) : S) = _
    rw [map_inv, hunit]
  rw [map_rawTransform, map_rawTransform, map_dft]
  have hAs : (((↑hm.unit⁻¹:R) • dftMatrix m (u:R)).map φ) =
      (↑hm'.unit⁻¹:S) • dftMatrix m (v:S) := by
    ext i j
    simp [Matrix.map_apply, smul_eq_mul, hnorm, dftMatrix, v]
  rw [hAs]
  exact ⟨hA,hB⟩

namespace AtTwoPrimeAxis

variable {M p : ℕ} [Fact p.Prime] {hM : Odd M} {hp : p % 4 = 3} {hp7 : 7 ≤ p}
  (a : AtTwoPrimeAxis M p hM hp hp7)

local notation "mₚ" => ((p-1)/2 : ℕ)
local notation "O₂" => CyclotomicCoefficients TwoLocalQuadratic M

/-- Extending to a semilocal target preserves both conversions. A single
forward DFT word on a half-length row supplies both prime-axis words. -/
theorem conversionWord_of_fourier (φ : O₂ →+* S) [Finite (MaximalSpectrum S)]
    (hunit : ∀ x : S, ∃ t, IsUnit t ∧ IsUnit (x-t))
    {d : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (hF : OccupiedWord W d (geometricMatrix mₚ (φ (a.root:O₂)))) :
    OccupiedWord (Bool × W) (84+d) ((a.forward.map φ).submatrix id (rowAddress p hp)) ∧
    OccupiedWord (Bool × W) (84+d) ((a.backward.map φ).submatrix (rowAddress p hp) id) := by
  let := atTwoCoefficients_nontrivial hM.pos
  let : NeZero mₚ := ⟨by omega⟩
  let e := primeAxisSignedIndex mₚ
  have hpu := atTwoCoefficients_isUnit_odd M (primeAxis_odd_parameters hp).1
  have hm := atTwoCoefficients_isUnit_odd M (primeAxis_odd_parameters hp).2
  obtain ⟨hA,hB⟩ := rawFourier_pair_map φ a.root a.root_pow hm a.separated hF
  obtain ⟨hP,hQ⟩ := primeAxisResidual_layerWords a.factor hpu hm a.root_pow a.separated φ hunit
  have hMtx := congrArg (fun A => Matrix.map A φ)
    (primeAxisMatrix_decomposition a.factor hpu hm a.root_pow a.separated)
  have hInv := congrArg (fun A => Matrix.map A φ)
    (primeAxisInvMatrix_decomposition a.factor hpu hm a.root_pow a.separated)
  simp only [Matrix.map_mul] at hMtx hInv
  constructor
  · change OccupiedWord _ _ ((a.forward.submatrix id (rowAddress p hp)).map φ)
    rw [show (a.forward.submatrix id (rowAddress p hp)).map φ = _ from hMtx]
    exact LayerWord.pad (by omega) (hP.occupied.mul (hA.relabel e.symm))
  · change OccupiedWord _ _ ((a.backward.submatrix (rowAddress p hp) id).map φ)
    rw [show (a.backward.submatrix (rowAddress p hp) id).map φ = _ from hInv]
    exact LayerWord.pad (by omega) ((hB.relabel e.symm).mul hQ.occupied)

/-- In each integral jet, the prime-axis conversion fits in the ternary
Fourier workspace and has logarithmic depth uniformly for all primes up to `B`. -/
theorem conversionWord (h B : ℕ) (hle : mₚ ≤ B) (h3 : ∀ j, 3^j ≤ 8*B → 3^j ∣ M) :
    let φ := algebraMap O₂ (IntegralJet M h)
    let d := 84 + 6400*(1 + Nat.clog 2 (2+B))
    OccupiedWord (Bool × Fin (13*mₚ)) d ((a.forward.map φ).submatrix id (rowAddress p hp)) ∧
    OccupiedWord (Bool × Fin (13*mₚ)) d ((a.backward.map φ).submatrix (rowAddress p hp) id) := by
  let φ := algebraMap O₂ (IntegralJet M h)
  let := integralJet_semilocal M h
  apply a.conversionWord_of_fourier φ (integralJet_unit_split M h)
  apply protectedFourier_word_up_to (r := 3) (Or.inr rfl) (by omega) hle _ (integralJet_unit_split M h)
    (a.root.isUnit.map φ) _ (Or.inl rfl)
  · intro j hj
    obtain ⟨u,_,hu,hs⟩ := integralJet_axisRoot hM (h3 j hj) h
    exact ⟨isUnit_odd_inIntegralJet _ _ (hM.of_dvd_nat (h3 j hj)), u, hu, hs⟩
  · intro i j hij
    simpa using (a.separated i j hij).map φ

end AtTwoPrimeAxis

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_AtTwoPrimeGridCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Circuits for conversion on the grid of prime cyclic axes

The two half-length rows on each prime axis use at most thirteen spare
registers per data register. The occupied-fibers theorem synchronizes all
axes in this same space ratio on the full grid. Restricting each layer to
jet coordinates produces circuits on the two-local base.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Deformation Matrix Polynomial
open scoped BigOperators

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M h s B : ℕ} {β C : ℝ}

local notation "φ₂" => algebraMap TwoLocalBase TwoLocalQuadratic
local notation "ω₂" => AdjoinRoot.root (cyclotomic 3 TwoLocalBase)
local notation "J₂" => IntegralJet M h

variable {p : σ → ℕ} [∀ i, Fact (p i).Prime] {hM : Odd M}
  {hp : ∀ i, p i % 4 = 3} {h7 : ∀ i, 7 ≤ p i}

local notation "row" => fun i : σ => PrimeAxisRow ((p i-1)/2)
local notation "toJet" => algebraMap (CyclotomicCoefficients TwoLocalQuadratic M) J₂

private theorem adjoinRoot_nontrivial_of_monic_Q556_p1 {R : Type*} [CommRing R] [Nontrivial R]
    {f : Polynomial R} (hf : f.Monic) (h : 0 < f.degree) : Nontrivial (AdjoinRoot f) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top, hf.isUnit_iff]
  rintro rfl
  simp at h

/-- The protected forward and backward circuits on the complete prime grid. Their
wire labels retain the CRT residues on one side and the scalar/active row on the other. -/
theorem atTwo_primeGrid_circuits (a : ∀ i, AtTwoPrimeAxis M (p i) hM (hp i) (h7 i))
    (hle : ∀ i, (p i-1)/2 ≤ B) (h3 : ∀ j, 3^j ≤ 8*B → 3^j ∣ M) (hh : 0 < h)
    (hc : 2*M.totient*h ≤ s) (ht : IntegralShearBound β C) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    let cost := atTwoPrimeGridCost β C B (∏ i, p i) M.totient h s
    JetMatrixCircuit φ₂ ω₂ (cyclotomic M TwoLocalQuadratic) M.totient h
        (columns fun i => (a i).forward.map toJet) cost ∧
      JetMatrixCircuit φ₂ ω₂ (cyclotomic M TwoLocalQuadratic) M.totient h
        (columns fun i => (a i).backward.map toJet) cost := by
  classical
  let W (i : σ) := Bool × Fin (13*((p i-1)/2))
  let e (i : σ) := AtTwoPrimeAxis.rowAddress (p i) (hp i)
  have hn (i) : Fintype.card (row i) = p i := (Fintype.card_congr (e i)).trans (ZMod.card _)
  have hN : Fintype.card (∀ i, row i) = ∏ i, p i := by simp [Fintype.card_pi, hn]
  have ha (i) : 2 ≤ Fintype.card (row i) := by rw [hn]; exact le_trans (by decide) (h7 i)
  have hw (i) : Fintype.card (W i) ≤ Fintype.card (row i) * (14-1) := by
    simp only [W, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hn]
    omega
  let := adjoinRoot_nontrivial_of_monic_Q556_p1 (cyclotomic.monic 3 TwoLocalBase)
    (degree_cyclotomic_pos 3 _ (by decide))
  have compile {I O : σ → Type} [∀ i, Fintype (I i)] (A : ∀ i, Matrix (O i) (I i) J₂)
      (o : ∀ i, row i ≃ O i) (j : ∀ i, row i ≃ I i)
      (words : ∀ i, OccupiedWord (W i) (84 + 6400*(1+Nat.clog 2 (2+B)))
        ((A i).submatrix (o i) (j i))) :
      JetMatrixCircuit φ₂ ω₂ (cyclotomic M TwoLocalQuadratic) M.totient h (columns A)
        (atTwoPrimeGridCost β C B (∏ i, p i) M.totient h s) := by
    have q := occupiedGridMatrixCircuit A o j (by decide : 0 < 14) ha hw words
      (atTwoJetCircuitsOver hM.pos hh) atTwoCoefficientEncoding_bijective
      (cyclotomic.monic _ _) (natDegree_cyclotomic _ _) (Nat.totient_pos.mpr hM.pos) hh hc
      (ht.shearTensorBound TwoLocalBase) hβ hC
    simpa only [hN, occupiedGridJetCost, atTwoPrimeGridCost, show fiberDepthFactor 14 = 243 by decide,
      Nat.cast_ofNat] using q
  exact ⟨compile _ (fun _ => Equiv.refl _) e (fun i => ((a i).conversionWord h B (hle i) h3).1),
    compile _ e (fun _ => Equiv.refl _) (fun i => ((a i).conversionWord h B (hle i) h3).2)⟩

end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionAxisCount
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Counting distinct axes from their product

Distinct positive axis lengths have product at least the factorial of their
number. Inverting this estimate bounds the number of axes in a box of volume
at most `n`.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

/-- The product of distinct positive integers is at least their count factorial. -/
theorem factorial_card_le_prod (s : Finset ℕ) (hpos : ∀ x ∈ s, 0 < x) :
    s.card.factorial ≤ ∏ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have hsub : insert a s ⊆ Finset.Icc 1 a := by
      intro x hx
      refine Finset.mem_Icc.mpr ⟨hpos x hx, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact le_rfl
      · exact (ha _ h).le
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem has, Nat.card_Icc] at hc
    rw [Finset.card_insert_of_notMem has, Nat.factorial_succ, Finset.prod_insert has]
    exact Nat.mul_le_mul (by omega) (ih fun x hx => hpos x (Finset.mem_insert_of_mem hx))

/-- An explicit uniform bound on the inverse factorial, using natural logarithms. -/
theorem axisCount_le_log_div_loglog {d n : ℕ} (hn : 3 ≤ n) (h : d.factorial ≤ n) :
    (d : ℝ) ≤ 9 * Real.log n / Real.log (Real.log n) := by
  have hlog : 1 < Real.log n := by
    apply (Real.lt_log_iff_exp_lt (by positivity : 0 < (n : ℝ))).mpr
    exact Real.exp_one_lt_three.trans_le (by exact_mod_cast hn)
  apply (le_div_iff₀ (Real.log_pos hlog)).mpr
  by_cases hd : d ≤ 9
  · have hd' : (d : ℝ) ≤ 9 := by exact_mod_cast hd
    exact mul_le_mul hd' (Real.log_le_self (by linarith)) (Real.log_pos hlog).le (by norm_num)
  have hd' : 9 ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hd)
  have hld : 2 ≤ Real.log d := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (d : ℝ))).mpr
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    exact (mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le
      (Real.exp_pos _).le (by norm_num)).trans (by linarith)
  have hfac : Real.log (d.factorial : ℝ) ≤ Real.log n := by
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos d) (by exact_mod_cast h)
  have hst := Stirling.le_log_factorial_stirling (n := d) (by omega)
  have hpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hmain : (d : ℝ) * Real.log d ≤ 2 * Real.log n := by
    nlinarith [mul_nonneg (show 0 ≤ (d : ℝ) by positivity) (sub_nonneg.mpr hld)]
  by_cases hx : Real.log n ≤ (d : ℝ) ^ 2
  · have hll := Real.log_le_log (by linarith : 0 < Real.log n) hx
    rw [Real.log_pow, Nat.cast_ofNat] at hll
    nlinarith [mul_le_mul_of_nonneg_left hll (show 0 ≤ (d : ℝ) by positivity)]
  · have hsq := Real.sq_sqrt (by linarith : 0 ≤ Real.log n)
    have hds : (d : ℝ) ≤ Real.sqrt (Real.log n) := by
      nlinarith [Real.sqrt_nonneg (Real.log n)]
    have hls : Real.log (Real.log n) ≤ 2 * Real.sqrt (Real.log n) := by
      have hh := Real.log_le_self (Real.sqrt_pos.mpr (by linarith : 0 < Real.log n)).le
      rw [Real.log_sqrt (by linarith)] at hh
      linarith
    nlinarith [mul_le_mul hds hls (Real.log_pos hlog).le (Real.sqrt_nonneg _)]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionPrimes
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing prime axes and jet coefficients

Given enough logarithmic mass of prime widths, choose distinct axes and a jet
length to place a length-`n` input in a box of volume between `8n` and `9n`.
This is the finite selection argument of Lemma `poly:lem:packing-parameters`.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Real
open scoped BigOperators

section

/-- A maximum-cardinality feasible subset satisfies the same stopping rule as
the longest feasible prefix. Rounding the quotient up fills the volume gap. -/
theorem exists_primeJetPacking (P : Finset ℕ) {n e : ℕ} {B : ℝ}
    (hn : 0 < n) (he : 1 ≤ e)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ (p : ℝ) ≤ B)
    (hmass : 2 * log n < ∑ p ∈ P, log p) (hbudget : (e : ℝ) * B ^ 2 ≤ n) :
    Nonempty (PrimeJetPacking P n e B) := by
  classical
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he₁ : (1 : ℝ) ≤ e := by exact_mod_cast he
  obtain ⟨p₀, hp₀⟩ : P.Nonempty := by
    by_contra! h
    rw [h, sum_empty] at hmass
    linarith [log_nonneg hn₁]
  have hB : 1 ≤ B := by
    have h := hP p₀ hp₀
    have : (3 : ℝ) ≤ p₀ := by exact_mod_cast h.2.1
    linarith only [this, h.2.2]
  let prodR (s : Finset ℕ) : ℝ := ∏ p ∈ s, (p : ℝ)
  have prod_pos' (s : Finset ℕ) (hs : s ⊆ P) : 0 < prodR s :=
    prod_pos fun p hp ↦ by exact_mod_cast (hP p (hs hp)).1.pos
  have hfull : (n : ℝ) ^ 2 < prodR P := by
    apply (log_lt_log_iff (by positivity) (prod_pos' P Subset.rfl)).mp
    rw [log_pow, log_prod (fun p hp ↦ by exact_mod_cast (hP p hp).1.ne_zero)]
    simpa using hmass
  let feasible := P.powerset.filter fun s ↦ (e : ℝ) * B * prodR s ≤ n
  have hsingle : {p₀} ∈ feasible := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (singleton_subset_iff.mpr hp₀), ?_⟩
    simp only [prodR, prod_singleton]
    calc
      _ ≤ (e : ℝ) * B * B := mul_le_mul_of_nonneg_left (hP p₀ hp₀).2.2 (by positivity)
      _ = (e : ℝ) * B ^ 2 := by ring
      _ ≤ _ := hbudget
  obtain ⟨s, hs, hmax⟩ := feasible.exists_max_image card ⟨_, hsingle⟩
  obtain ⟨hsP, hfit⟩ := mem_filter.mp hs
  have hsub := mem_powerset.mp hsP
  have hne : s.Nonempty := card_pos.mp (by simpa using hmax _ hsingle)
  have heB : 1 ≤ (e : ℝ) * B := one_le_mul_of_one_le_of_one_le he₁ hB
  have hsn : prodR s ≤ n :=
    (le_mul_of_one_le_left (prod_pos' s hsub).le heB).trans hfit
  obtain ⟨q, hqP, hqs⟩ : ∃ q ∈ P, q ∉ s := by
    by_contra! h
    have heq := Subset.antisymm hsub h
    rw [heq] at hsn
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have hmiss : (n : ℝ) < e * B * (q * prodR s) := by
    by_contra! h
    have hi : insert q s ∈ feasible := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hqP hsub), ?_⟩
      simpa only [prodR, prod_insert hqs] using h
    have := hmax _ hi
    simp [card_insert_of_notMem hqs] at this
  let scale := (e : ℝ) * prodR s
  have hscale : 0 < scale := mul_pos (by positivity) (prod_pos' s hsub)
  have hleft : scale * B ≤ n := by simpa [scale, mul_assoc, mul_comm, mul_left_comm] using hfit
  have hright : (n : ℝ) < scale * B ^ 2 := calc
    _ < e * B * (q * prodR s) := hmiss
    _ ≤ e * B * (B * prodR s) := by
      gcongr
      exact (hP q hqP).2.2
    _ = _ := by dsimp [scale] <;> ring
  let r := ⌈8 * (n : ℝ) / scale⌉₊
  have hquot : 0 ≤ 8 * (n : ℝ) / scale := by positivity
  have hrlo : 8 * (n : ℝ) ≤ r * scale :=
    (div_le_iff₀ hscale).mp (Nat.le_ceil _)
  have hrup : (r : ℝ) * scale < 8 * n + scale := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hquot) hscale
    rwa [add_mul, div_mul_cancel₀ _ hscale.ne', one_mul] at h
  have hsn' : scale ≤ n := (le_mul_of_one_le_right hscale.le hB).trans hleft
  have hscale' : scale = ((∏ p ∈ s, p : ℕ) : ℝ) * (e : ℝ) := by simp [scale, prodR, mul_comm]
  have hprodNat : ∏ p ∈ s, p ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    simpa only [Nat.cast_prod] using hsn
  have hn₃ : 3 ≤ n := by
    have hB₃ := (hP p₀ hp₀).2
    have h₃ : (3 : ℝ) ≤ p₀ := by exact_mod_cast hB₃.1
    have := le_mul_of_one_le_left (sq_nonneg B) he₁
    exact_mod_cast (show (3 : ℝ) ≤ n by nlinarith only [h₃, hB₃.2, this, hbudget, sq_nonneg (B - 1)])
  refine ⟨⟨s, hsub, hne, r, ?_, ?_, ?_, ?_, ?_, hprodNat,
    axisCount_le_log_div_loglog hn₃ ((factorial_card_le_prod s
      (fun p hp ↦ (hP p (hsub hp)).1.pos)).trans hprodNat)⟩⟩
  · rw [hscale', mul_comm (r : ℝ)] at hrlo
    exact_mod_cast hrlo
  · have hu : (r : ℝ) * scale ≤ 9 * n := by linarith
    rw [hscale', mul_comm (r : ℝ)] at hu
    exact_mod_cast hu
  · have hi : s ⊆ Icc 1 ⌊B⌋₊ := by
      intro p hp
      exact mem_Icc.mpr ⟨(hP p (hsub hp)).1.one_le, Nat.le_floor (hP p (hsub hp)).2.2⟩
    have hc : s.card ≤ ⌊B⌋₊ := by simpa using card_le_card hi
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))
  · apply le_of_mul_le_mul_right (a := scale) _ hscale
    nlinarith only [hleft, hrlo, hn₁]
  · apply le_of_mul_le_mul_right (a := scale) _ hscale
    nlinarith only [hrup, hright]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetAssembly_JetOpenAssemblyCost
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cost of the three open products at each split jet point

The common packing map is used twice. The return map combines the three
products and reduces each of the surviving rows modulo the fixed monic
power-basis relation. Only those reductions use fixed convolutions.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace JetAssembly

/-- Charge the fixed row products to the shorter-length envelope. -/
theorem blockCost_le {e s : ℕ} (he : 0 < e) (hes : e ≤ s) (h : ℕ) :
    (blockCost e h : ℝ) ≤ 36 * (e : ℝ) * h * convolutionEnvelope s := by
  have hsize : blockCost e h ≤ 24 * e * h + 12 * integralConvolutionCost e * h := calc
    _ ≤ 2 * (2 * e * h) + (3 * (2 * (2 * e * h)) +
        h * (6 * (2 * integralConvolutionCost e + e) + 2 * e)) := by
      unfold blockCost
      gcongr
      exact Nat.sub_le _ _
    _ = _ := by ring
  have hb : (blockCost e h : ℝ) ≤ 24 * e * h + 12 * integralConvolutionCost e * h := by
    exact_mod_cast hsize
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  have hd : (integralConvolutionCost e : ℝ) ≤ convolutionEnvelope s * e :=
    (div_le_iff₀ he').mp (convolutionRate_le_envelope he hes)
  have hE := convolutionEnvelope_one_le (he.trans_le hes)
  have h₁ := mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) h)
  have h₂ := mul_le_mul_of_nonneg_right hE (mul_nonneg he'.le (Nat.cast_nonneg (α := ℝ) h))
  linarith only [hb, h₁, h₂]

variable {B : Type*} [Fintype B]

/-- Each split point gives three equal-length convolution gates. -/
theorem sum_childLength (e h : B → ℕ) :
    (∑ i : B × Fin 3, 2 * e i.1 * h i.1) = 6 * ∑ b, e b * h b := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp
  ring

/-- For a family of split points, the ancillary linear work is at most six
times the total length of the three children per point times the envelope. -/
theorem sum_blockCost_le {s : ℕ} (e h : B → ℕ)
    (he : ∀ b, 0 < e b) (hes : ∀ b, e b ≤ s) :
    ((∑ b, blockCost (e b) (h b) : ℕ) : ℝ) ≤
      6 * ((∑ i : B × Fin 3, 2 * e i.1 * h i.1 : ℕ) : ℝ) * convolutionEnvelope s := by
  rw [sum_childLength]
  push_cast
  calc
    _ ≤ ∑ b, 36 * (e b : ℝ) * h b * convolutionEnvelope s :=
      Finset.sum_le_sum fun b _ => blockCost_le (he b) (hes b) _
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring

/-- For the list protecting two take `k = 4`, and for a dyadic list take
`k = 3`. The number of points is the product of the selected prime widths. -/
theorem sum_childLength_le_of_packing {P : Finset ℕ} {n e : ℕ} {cut : ℝ}
    (pack : PrimeJetPacking P n e cut)
    (hcard : Fintype.card B = ∏ p ∈ pack.axes, p) (h : B → ℕ)
    {k : ℕ} (hh : ∀ b, h b ≤ k * pack.jet) :
    (∑ i : B × Fin 3, 2 * e * h i.1) ≤ 3 * (2*k) * (9*n) := by
  calc
    _ = 6 * ∑ b, e * h b := sum_childLength (fun _ : B => e) h
    _ ≤ 6 * ∑ _ : B, e * (k * pack.jet) := by gcongr with b; exact hh b
    _ = 3 * (2*k) * ((∏ p ∈ pack.axes, p) * e * pack.jet) := by
      simp [hcard]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ pack.volume_upper

/-- Normalized linear overhead for all split products on one packed list. -/
theorem sum_blockCost_div_le_of_packing {P : Finset ℕ} {n e s : ℕ} {cut : ℝ}
    (pack : PrimeJetPacking P n e cut) (hn : 0 < n) (he : 0 < e) (hes : e ≤ s)
    (hcard : Fintype.card B = ∏ p ∈ pack.axes, p) (h : B → ℕ)
    {k : ℕ} (hh : ∀ b, h b ≤ k * pack.jet) :
    ((∑ b, blockCost e (h b) : ℕ) : ℝ) / n ≤ 324 * k * convolutionEnvelope s := by
  have hv : (((∑ i : B × Fin 3, 2 * e * h i.1) : ℕ) : ℝ) ≤ 3 * (2 * (k : ℝ)) * (9 * n) := by
    exact_mod_cast sum_childLength_le_of_packing pack hcard h hh
  have hcost := sum_blockCost_le (fun _ : B => e) h (fun _ => he) (fun _ => hes)
  have hE : 0 ≤ convolutionEnvelope s := zero_le_one.trans (convolutionEnvelope_one_le (he.trans_le hes))
  apply (div_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))).2
  exact hcost.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 6))
    hE).trans_eq (by ring))

end JetAssembly

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralProgramBuilder
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running division-free integral programs on previously computed registers

The value of a register is the evaluation of its formal polynomial. Constants
and inputs can be loaded at no arithmetic cost. A weighted binary sum costs at
most two multiplications and one addition.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MatrixMultiplication.Arithmetic OAI.LinearAlgebra.SpectralBooks MvPolynomial

variable {I J : Type*} {r s : ℕ}

private theorem IntAvailable.step {p : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I r} {f : (I → ℤ) → ℤ}
    (g : Gate ℤ I (Fin r)) (hf : IntAvailable p f) : IntAvailable (p.step g) f := by
  obtain ⟨i, hi⟩ := hf
  exact ⟨i.succ, hi⟩

theorem intAvailable_const (p : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I r) (a : ℤ) :
    IntCanExtend p 0 (fun _ => a) := by
  refine ⟨_, p.step (.constant a), le_rfl, fun _ => IntAvailable.step _, 0, ?_⟩
  intro x
  simp [intRegisterValue, gatePolynomial]

theorem intAvailable_input (p : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I r) (i : I) :
    IntCanExtend p 0 (fun x => x i) := by
  refine ⟨_, p.step (.input i), le_rfl, fun _ => IntAvailable.step _, 0, ?_⟩
  intro x
  simp [intRegisterValue, gatePolynomial]

variable {f g : (I → ℤ) → ℤ}

theorem intAvailable_add (p : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I r) (hf : IntAvailable p f) (hg : IntAvailable p g) :
    IntCanExtend p 1 (fun x => f x + g x) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨_, p.step (.add i j), le_rfl, fun _ => IntAvailable.step _, 0, ?_⟩
  intro x
  simp [intRegisterValue, gatePolynomial, ← hi x, ← hj x]

private theorem intAvailable_sub (p : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I r) (hf : IntAvailable p f)
    (hg : IntAvailable p g) : IntCanExtend p 1 (fun x => f x - g x) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨_, p.step (.sub i j), le_rfl, fun _ => IntAvailable.step _, 0, ?_⟩
  intro x
  simp [intRegisterValue, gatePolynomial, ← hi x, ← hj x]

private theorem intAvailable_mul (p : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I r) (hf : IntAvailable p f)
    (hg : IntAvailable p g) : IntCanExtend p 1 (fun x => f x * g x) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨_, p.step (.mul i j), le_rfl, fun _ => IntAvailable.step _, 0, ?_⟩
  intro x
  simp [intRegisterValue, gatePolynomial, ← hi x, ← hj x]

theorem intAvailable_scale (p : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I r) (a : ℤ) (hf : IntAvailable p f) :
    IntCanExtend p 1 (fun x => a * f x) := by
  obtain ⟨_, q, hq, keep, ha⟩ := intAvailable_const p a
  obtain ⟨m, z, hz, keep', hf'⟩ := intAvailable_mul q ha (keep _ hf)
  exact ⟨m, z, by omega, fun u hu => keep' _ (keep u hu), hf'⟩

theorem intAvailable_combine (p : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I r) (a b : ℤ) (hf : IntAvailable p f)
    (hg : IntAvailable p g) : IntCanExtend p 3 (fun x => a * f x + b * g x) := by
  obtain ⟨_, p₁, h₁, k₁, ha⟩ := intAvailable_scale p a hf
  obtain ⟨_, p₂, h₂, k₂, hb⟩ := intAvailable_scale p₁ b (k₁ _ hg)
  obtain ⟨m, z, hz, k₃, h⟩ := intAvailable_add p₂ (k₂ _ ha) hb
  exact ⟨m, z, by omega, fun u hu => k₃ _ (k₂ _ (k₁ u hu)), h⟩

/-- Execute an integral program using previously computed values as its inputs.
All outputs share a single run and each arithmetic gate is charged once. -/
theorem intSimulateProgram (p : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I r) (q : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ J s)
    (y : (I → ℤ) → J → ℤ) (hy : ∀ i, IntAvailable p (fun x => y x i)) :
    ∃ (m : ℕ) (z : _root_.OAI.MatrixMultiplication.Arithmetic.Program ℤ I m), z.cost ≤ p.cost + q.cost ∧
      (∀ f, IntAvailable p f → IntAvailable z f) ∧
      ∀ i, IntAvailable z (fun x => intRegisterValue q (y x) i) := by
  induction q with
  | nil => exact ⟨r, p, le_rfl, fun _ h => h, fun i => i.elim0⟩
  | @step s q gate ih =>
    obtain ⟨m, z, hz, keep, hav⟩ := ih
    have he : IntCanExtend z gate.cost (fun x => intRegisterValue (q.step gate) (y x) 0) := by
      cases gate with
      | input i =>
        exact ⟨m, z, le_rfl, fun _ h => h, by
          simpa [intRegisterValue, gatePolynomial] using keep _ (hy i)⟩
      | constant c =>
        simpa [intRegisterValue, gatePolynomial, Gate.cost] using intAvailable_const z c
      | add i j =>
        simpa [intRegisterValue, gatePolynomial, Gate.cost] using intAvailable_add z (hav i) (hav j)
      | sub i j =>
        simpa [intRegisterValue, gatePolynomial, Gate.cost] using intAvailable_sub z (hav i) (hav j)
      | mul i j =>
        simpa [intRegisterValue, gatePolynomial, Gate.cost] using intAvailable_mul z (hav i) (hav j)
    obtain ⟨m', z', hz', keep', hgate⟩ := he
    exact ⟨m', z', by rw [Program.cost_step]; omega, fun u hu => keep' _ (keep u hu),
      Fin.cases hgate (fun j => keep' _ (hav j))⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralLinearCompile
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling integral binary linear circuits into arithmetic programs

Two constant multiplications and one addition implement each binary gate. A
scaled readout costs one multiplication. Inputs and previous registers remain
available throughout.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MatrixMultiplication
variable {I J O : Type*}

/-- Append a family of operations to a shared arithmetic program. Each operation
may use the original registers and retains every previously computed register. -/
theorem intProgram_collect {r : ℕ} (p : Arithmetic.Program ℤ I r) {B : Type*} [Fintype B]
    (U : B → Type*) (f : ∀ b, U b → (I → ℤ) → ℤ) (cost : B → ℕ)
    (build : ∀ b {v : ℕ} (q : Arithmetic.Program ℤ I v),
      (∀ h, IntAvailable p h → IntAvailable q h) →
      ∃ m, ∃ z : Arithmetic.Program ℤ I m, z.cost ≤ q.cost + cost b ∧
        (∀ h, IntAvailable q h → IntAvailable z h) ∧ ∀ u, IntAvailable z (f b u)) :
    ∃ m, ∃ z : Arithmetic.Program ℤ I m, z.cost ≤ p.cost + ∑ b, cost b ∧
      (∀ h, IntAvailable p h → IntAvailable z h) ∧ ∀ b u, IntAvailable z (f b u) := by
  classical
  suffices H : ∀ t : Finset B, ∃ m, ∃ z : Arithmetic.Program ℤ I m,
      z.cost ≤ p.cost + ∑ b ∈ t, cost b ∧ (∀ h, IntAvailable p h → IntAvailable z h) ∧
        ∀ b ∈ t, ∀ u, IntAvailable z (f b u) by
    obtain ⟨m, z, hc, hk, hv⟩ := H Finset.univ
    exact ⟨m, z, hc, hk, fun b => hv b (Finset.mem_univ b)⟩
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨r, p, by simp, fun _ h => h, by simp⟩
  | @insert b t hb ih =>
    obtain ⟨v, q, hc, hk, hv⟩ := ih
    obtain ⟨m, z, hc', hk', hv'⟩ := build b q hk
    refine ⟨m, z, ?_, fun _ h => hk' _ (hk _ h), fun i hi u => ?_⟩
    · rw [Finset.sum_insert hb]
      omega
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hv' u
      · exact hk' _ (hv i hi u)

private theorem compileLinearRegisters {v r : ℕ} (p : Arithmetic.Program ℤ I v)
    (q : Program ℤ J r) (y : (I → ℤ) → J → ℤ)
    (hy : ∀ j, IntAvailable p (fun x => y x j)) :
    ∃ m, ∃ z : Arithmetic.Program ℤ I m, z.cost ≤ p.cost + 3 * r ∧
      (∀ f, IntAvailable p f → IntAvailable z f) ∧
      ∀ w : J ⊕ Fin r, IntAvailable z (fun x => Sum.elim (y x) (q.value (y x)) w) := by
  induction q with
  | nil =>
    refine ⟨v, p, by simp, fun _ h => h, ?_⟩
    rintro (j | j)
    · exact hy j
    · exact j.elim0
  | @step r q g ih =>
    obtain ⟨m, z, hc, hk, hv⟩ := ih
    obtain ⟨m', z', hc', hk', hv'⟩ := intAvailable_combine z g.leftCoeff g.rightCoeff
      (hv g.left) (hv g.right)
    refine ⟨m', z', by omega, fun _ h => hk' _ (hk _ h), ?_⟩
    rintro (j | j)
    · exact hk' _ (hk _ (hy j))
    · exact Fin.cases hv' (fun k => hk' _ (hv (.inr k))) j

/-- Append an integer linear circuit to an arithmetic program, using the given
available registers as inputs. -/
theorem intCompileLinear {v s : ℕ} [Fintype O] (p : Arithmetic.Program ℤ I v)
    (q : Circuit ℤ J O s) (y : (I → ℤ) → J → ℤ) (hy : ∀ j, IntAvailable p (fun x => y x j)) :
    ∃ m, ∃ z : Arithmetic.Program ℤ I m, z.cost ≤ p.cost + 3 * s + Fintype.card O ∧
      (∀ f, IntAvailable p f → IntAvailable z f) ∧
      ∀ o, IntAvailable z (fun x => q.eval (y x) o) := by
  obtain ⟨u, r, hc, hk, hv⟩ := compileLinearRegisters p q.program y hy
  let result (o : O) (_ : Unit) (x : I → ℤ) := q.eval (y x) o
  have build (o : O) {l : ℕ} (v : Arithmetic.Program ℤ I l)
      (keep : ∀ h, IntAvailable r h → IntAvailable v h) :
      ∃ m, ∃ z : Arithmetic.Program ℤ I m, z.cost ≤ v.cost + 1 ∧
        (∀ h, IntAvailable v h → IntAvailable z h) ∧ ∀ u : Unit, IntAvailable z (result o u) := by
    cases he : q.output o with
    | zero =>
      obtain ⟨m, z, hc', hk', hv'⟩ := intAvailable_const v 0
      exact ⟨m, z, by omega, hk', fun _ => by simpa [result, Circuit.eval, he, Readout.eval] using hv'⟩
    | scaled a w =>
      obtain ⟨m, z, hc', hk', hv'⟩ := intAvailable_scale v a (keep _ (hv w))
      exact ⟨m, z, hc', hk', fun _ => by simpa [result, Circuit.eval, he, Readout.eval] using hv'⟩
  obtain ⟨m, z, hc', hk', hv'⟩ := intProgram_collect r (fun _ : O => Unit) result (fun _ => 1) build
  exact ⟨m, z, hc'.trans (by simp; omega), fun _ h => hk' _ (hk _ h), fun o => hv' o ()⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OpenConvolutionPolynomial
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.openConvBilinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Polynomial and vector forms of open convolution -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Evaluating the formal convolution coefficient on the two operands gives
the corresponding output of ordinary untruncated convolution. -/
theorem eval_convolutionCoefficient_openConv (R : Type*) [CommRing R] (n : ℕ)
    (x y : Fin n → R) (k : Fin (2*n-1)) :
    MvPolynomial.eval (Sum.elim x y) (convolutionCoefficient R n k.val) =
      openConv R n x y k := by
  simp [convolutionCoefficient, openConv, Finset.mul_sum, apply_ite]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OpenConvolutionCompile
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.openConvBilinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Filling the child gates of an integral open convolution

The two copies of the input circuit run once. Each child arithmetic program
reads its two preprocessed blocks, and the output circuit collects the child
coefficients. Correctness for integral assignments implies the required formal
polynomial identity over the infinite integral domain of integers.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open MatrixMultiplication
open scoped BigOperators

namespace OpenConvolution

variable {B : Type*} [Fintype B] {n : ℕ} {len : B → ℕ}

/-- Gate budget for compiling a particular list of child multiplication programs. -/
theorem compile_integral (p : OpenConvolution ℤ n B len) (hp : p.RealizesMultiple 1)
    {r : B → ℕ} (P : ∀ b, Arithmetic.Program ℤ (Fin (len b) ⊕ Fin (len b)) (r b))
    (out : ∀ b, Fin (2 * len b - 1) → Fin (r b)) (hP : ∀ b, ComputesConvolution (P b) (out b)) :
    ∃ m, ∃ Q : Arithmetic.Program ℤ (Fin n ⊕ Fin n) m, ∃ result,
      ComputesConvolution Q result ∧
      Q.cost ≤ 3 * p.linearCost + 2 * (∑ b, len b) + (2 * n - 1) + ∑ b, (P b).cost := by
  classical
  let I := Fin n ⊕ Fin n
  let z₀ : Arithmetic.Program ℤ I 0 := .nil
  let input (i : I) (_ : Unit) (x : I → ℤ) := x i
  obtain ⟨r₀, Q₀, hc₀, _, h₀⟩ := intProgram_collect z₀ (fun _ : I => Unit) input (fun _ => 0)
    (fun i _ q _ => by
      obtain ⟨m, z, hc, hk, hv⟩ := intAvailable_input q i
      exact ⟨m, z, by omega, hk, fun _ => hv⟩)
  have hzero : Q₀.cost = 0 := by simpa [z₀, Arithmetic.Program.cost] using hc₀
  let left (x : I → ℤ) (i : Fin n) := x (.inl i)
  let right (x : I → ℤ) (i : Fin n) := x (.inr i)
  obtain ⟨_, L, hcL, hkL, hL⟩ := intCompileLinear Q₀ p.input left (fun i => h₀ (.inl i) ())
  -- Both operand arrays stay available while the child programs run.
  obtain ⟨_, R, hcR, hkR, hR⟩ := intCompileLinear L p.input right (fun i => hkL _ (h₀ (.inr i) ()))
  let childInputs (b : B) (x : I → ℤ) := Sum.elim
    (fun i => p.input.eval (left x) ⟨b, i⟩) (fun i => p.input.eval (right x) ⟨b, i⟩)
  let childrenAt (b : B) (k : Fin (2 * len b - 1)) (x : I → ℤ) :=
    p.children (left x) (right x) ⟨b, k⟩
  have build (b : B) {v : ℕ} (q : Arithmetic.Program ℤ I v)
      (keep : ∀ f, IntAvailable R f → IntAvailable q f) :
      ∃ m, ∃ z : Arithmetic.Program ℤ I m, z.cost ≤ q.cost + (P b).cost ∧
        (∀ f, IntAvailable q f → IntAvailable z f) ∧ ∀ k, IntAvailable z (childrenAt b k) := by
    have hy : ∀ i, IntAvailable q (fun x => childInputs b x i) := by
      rintro (i | i)
      · exact keep _ (hkR _ (hL ⟨b, i⟩))
      · exact keep _ (hR ⟨b, i⟩)
    obtain ⟨m, z, hc, hk, hv⟩ := intSimulateProgram q (P b) (childInputs b) hy
    refine ⟨m, z, hc, hk, fun k => ?_⟩
    have he (x : I → ℤ) : intRegisterValue (P b) (childInputs b x) (out b k) = childrenAt b k x := by
      rw [intRegisterValue, hP b k]
      exact eval_convolutionCoefficient_openConv ℤ _ _ _ k
    simpa only [he] using hv (out b k)
  obtain ⟨_, G, hcG, _, hG⟩ := intProgram_collect R _ childrenAt (fun b => (P b).cost) build
  obtain ⟨m, Q, hcQ, _, hQ⟩ := intCompileLinear G p.output (fun x => p.children (left x) (right x))
    (fun i => hG i.1 i.2)
  choose result hresult using hQ
  refine ⟨m, Q, result, ?_, ?_⟩
  · intro k
    apply MvPolynomial.funext
    intro x
    have hy : Sum.elim (left x) (right x) = x := by
      funext i
      cases i <;> rfl
    exact (hresult k x).trans ((hp (left x) (right x) k).trans <| by
      rw [one_mul, ← eval_convolutionCoefficient_openConv, hy])
  · simp only [Fintype.card_sigma, Fintype.card_fin] at hcL hcR hcQ
    unfold linearCost
    omega

/-- The recursive polynomial multiplication cost after filling the child slots with
minimum-cost integral programs. -/
theorem integralConvolutionCost_le (p : OpenConvolution ℤ n B len) (hp : p.RealizesMultiple 1) :
    integralConvolutionCost n ≤
      3 * p.linearCost + 2 * (∑ b, len b) + (2 * n - 1) + ∑ b, integralConvolutionCost (len b) := by
  choose r P out hP hcost using fun b => integralConvolutionCost_attained (len b)
  obtain ⟨m, Q, result, hQ, hc⟩ := compile_integral p hp P out hP
  exact (FiniteFourier.integralConvolutionCost_le hQ).trans (by simpa only [hcost] using hc)

end OpenConvolution

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionDescentBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From open integral reductions to the convolution upper bound

Each open gate is an ordinary shorter convolution. Compiling it incurs its
actual integral circuit cost. The sum of the shorter lengths is at most 540
times the parent length. The normalized costs therefore obey the recurrence
used in the polynomial-convolution theorem.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter

/-- Open integral descent with the stated uniform overhead gives actual
division-free integral programs over every equal length. -/
theorem IntegralOpenDescent.integralConvolutionBound {β α : ℝ} (h : IntegralOpenDescent β)
    (hβ : 0 < β) (hβ' : β ≤ 1) (hβα : β < α) :
    ∃ D > (0 : ℝ), IntegralConvolutionBound α D := by
  obtain ⟨σ, hσ, hσ', C, hC, hstep⟩ := h
  apply integralConvolutionBound_of_recurrence hβ hβ' hβα hσ hσ'
    (by positivity : 0 < 3*C + 1622)
  have ht := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hstep, (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℕ)] with n hh hlog hn
  obtain ⟨s, B, hB, len, p, hs, hshort, hlen, hvol, hp, hcost⟩ := hh
  let _ := hB
  refine ⟨s, hs, hshort, ?_⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let G := convolutionGauge β (Real.log n)
  let A := (Real.log (Real.log n))^3
  let E := convolutionEnvelope s
  have hG : 1 ≤ G := convolutionGauge_one_le hβ.le hβ' _
  have hA : 1 ≤ A := one_le_pow₀ hlog
  have hE : 1 ≤ E := convolutionEnvelope_one_le hs
  have hAE : E ≤ A * E := le_mul_of_one_le_left (zero_le_one.trans hE) hA
  have hcomp := p.integralConvolutionCost_le hp
  have hsum : (∑ i, (integralConvolutionCost (len i) : ℝ)) ≤ (∑ i, (len i : ℝ)) * E := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hi := convolutionRate_le_envelope (hlen i).1 (hlen i).2
    have hlen' : 0 < (len i : ℝ) := by exact_mod_cast (hlen i).1
    exact ((div_le_iff₀ hlen').mp hi).trans_eq (mul_comm ..)
  have hvol' : (∑ i, (len i : ℝ)) ≤ 540 * n := by exact_mod_cast hvol
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right hvol' (zero_le_one.trans hE))
  have hlin : (p.linearCost : ℝ) ≤ C * (G + A*E) * n := (div_le_iff₀ hn').mp hcost
  have hsize : (integralConvolutionCost n : ℝ) ≤ 3*p.linearCost +
      2*(∑ i, (len i : ℝ)) + 2*n + ∑ i, (integralConvolutionCost (len i) : ℝ) := by
    have hcomp' : (integralConvolutionCost n : ℝ) ≤
        3*p.linearCost + 2*(∑ i, (len i : ℝ)) + ((2*n-1 : ℕ) : ℝ) +
        ∑ i, (integralConvolutionCost (len i) : ℝ) := by exact_mod_cast hcomp
    have hreg : ((2*n-1 : ℕ) : ℝ) ≤ 2*n := by exact_mod_cast Nat.sub_le (2*n) 1
    linarith
  change convolutionRate n ≤ (3*C + 1622)*(G+A*E)
  apply (div_le_iff₀ hn').2
  have hgN := mul_le_mul_of_nonneg_right hG hn'.le
  have hEN := mul_le_mul_of_nonneg_right hAE hn'.le
  have hAE0 : 0 ≤ A*E := mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans hE)
  have hN0 := mul_nonneg hAE0 hn'.le
  linarith only [hsize, hlin, hvol', hsum', hgN, hEN, hN0, hn']

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionPackingCost
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Work per coefficient at the packed parameters

Both cutoffs in the convolution descent are eventually bounded by `T²`,
where `T = log n`. The axis count saves one power of `log T` in the tensor
term. The divide-and-conquer Taylor shifts use one further logarithm in the
term for shorter products.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Real

/-- A common cutoff estimate for the linear and the power-law choices of `B`.
It applies with coefficients `3/c₀` and `1` and powers `1` and `1+η/3`. -/
theorem eventually_ceil_power_le_sq {c a : ℝ} (hc : 0 ≤ c) (ha₀ : 0 ≤ a) (ha : a < 2) :
    ∀ᶠ T : ℝ in Filter.atTop, (⌈c * T^a⌉₊ : ℝ) ≤ T^2 := by
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr ha)).eventually_ge_atTop (c+1)] with T hT hscale
  have hpower := one_le_rpow hT ha₀
  have hpos : 0 < T := zero_lt_one.trans_le hT
  calc
    _ ≤ c * T^a + 1 := (Nat.ceil_lt_add_one (mul_nonneg hc (rpow_nonneg hpos.le a))).le
    _ ≤ (c+1)*T^a := by linarith
    _ ≤ T^(2-a)*T^a := mul_le_mul_of_nonneg_right hscale (rpow_nonneg hpos.le a)
    _ = T^2 := by rw [← rpow_add hpos, sub_add_cancel, rpow_two]

/-- Normalized cost at any of the prime and jet packings, with an explicit
common constant for both contributions. -/
theorem PrimeJetPacking.normalizedCost_le {P : Finset ℕ} {n e : ℕ} {B β μ : ℝ}
    (s : PrimeJetPacking P n e B) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hμ : 0 ≤ μ) (hB : 1 ≤ B) (hcut : B ≤ (log n)^2) (hT : 3 ≤ log n) :
    (1+log B)^2 * (((s.axes.card : ℝ)+1)^β + (1+log (2+s.jet))*μ) ≤
      135 * (convolutionGauge β (log n) + (log (log n))^3 * μ) := by
  let T := log n
  let L := log T
  have ht : 3 ≤ T := hT
  have htpos : 0 < T := by linarith
  have hL : 1 ≤ L := ((lt_log_iff_exp_lt htpos).mpr (exp_one_lt_three.trans_le ht)).le
  have hl : 0 < L := by linarith
  have hlogB : log B ≤ 2*L := by
    have hh := log_le_log (show 0 < B by linarith) hcut
    simpa [T, L, log_pow] using hh
  have hb : 0 ≤ 1+log B := by linarith [log_nonneg hB]
  have hsquare : (1+log B)^2 ≤ (3*L)^2 := pow_le_pow_left₀ hb (by linarith) _
  have hcount : (s.axes.card : ℝ) + 1 ≤ 10*T/L := by
    have hc := (le_div_iff₀ hl).mp s.count_le
    apply (le_div_iff₀ hl).mpr
    nlinarith only [hc, log_le_self htpos.le]
  have hten : (10 : ℝ)^β ≤ 10 := by
    simpa using rpow_le_rpow_of_exponent_le (show 1 ≤ (10 : ℝ) by norm_num) hβ'
  have hsum : (1+log B)^2 * ((s.axes.card : ℝ) + 1)^β ≤ 90 * convolutionGauge β T := calc
    _ ≤ (3*L)^2 * (10*T/L)^β := mul_le_mul hsquare
      (rpow_le_rpow (by positivity) hcount hβ) (by positivity) (sq_nonneg _)
    _ ≤ 90 * (T^β * L^(2-β)) := by
      rw [div_rpow (by positivity) hl.le, mul_rpow (by norm_num : (0:ℝ) ≤ 10) htpos.le,
        rpow_sub hl, rpow_two]
      have hm := mul_le_mul_of_nonneg_right hten (rpow_nonneg htpos.le β)
      have hq := div_le_div_of_nonneg_right hm (rpow_nonneg hl.le β)
      calc
        _ ≤ (3*L)^2 * ((10*T^β)/L^β) := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
        _ = _ := by ring
    _ = _ := by simp [convolutionGauge, max_eq_right ht, L]
  have hentry : 2+(s.jet : ℝ) ≤ 11 * B^2 := by
    nlinarith only [s.jet_upper, one_le_pow₀ hB (n := 2)]
  have hjet : 1+log (2+(s.jet : ℝ)) ≤ 15*L := by
    have hj := log_le_log (by positivity : 0 < 2+(s.jet : ℝ)) hentry
    rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat] at hj
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 11)]
  have hj0 : 0 ≤ 1+log (2+(s.jet : ℝ)) := by
    linarith [log_nonneg (show 1 ≤ 2+(s.jet : ℝ) by linarith only [show (0:ℝ) ≤ s.jet by positivity])]
  have hshort := mul_le_mul_of_nonneg_right (mul_le_mul hsquare hjet hj0 (sq_nonneg (3*L))) hμ
  have hg : 0 ≤ convolutionGauge β T := (show (0:ℝ) ≤ 1 by norm_num).trans
    (convolutionGauge_one_le hβ hβ' T)
  change _ ≤ 135 * (convolutionGauge β T + L^3*μ)
  nlinarith only [hsum, hshort, hg]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionBezout
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.openConvBilinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Integer Bézout assembly of the three open reductions

A linear combination of open reductions keeps all their shorter convolutions
as separate gates. The prime lists give an odd first denominator and a
power of two as the greatest common divisor of the two other denominators.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

private theorem selectCircuit_eval {R J T : Type*} [Semiring R] (f : T → J) (x : J → R) :
    (selectCircuit f).eval x = fun i => x (f i) := by
  funext i
  simp [selectCircuit, Circuit.eval, Readout.eval]

namespace OpenConvolution

variable {R : Type*} [CommRing R] {n : ℕ}
    {B₁ B₂ : Type*} {ℓ₁ : B₁ → ℕ} {ℓ₂ : B₂ → ℕ}

/-- Combine two lists while leaving all child convolutions open. The extra
cost is at most one binary addition with prescribed scalars per output. -/
theorem combine (p : OpenConvolution R n B₁ ℓ₁) (q : OpenConvolution R n B₂ ℓ₂)
    (a b : R) :
    ∃ r : OpenConvolution R n (B₁ ⊕ B₂) (Sum.elim ℓ₁ ℓ₂),
      r.linearCost ≤ p.linearCost + q.linearCost + (2*n-1) ∧
      ∀ x y k, r.eval x y k = a*p.eval x y k + b*q.eval x y k := by
  obtain ⟨s, hs, L, hL⟩ := circuit_fanout p.input q.input
  let ℓ := Sum.elim ℓ₁ ℓ₂
  let LR : Circuit R (Fin n) (Σ u, Fin (ℓ u)) s := ⟨L.program, fun ⟨u, i⟩ =>
    match u with
    | .inl j => L.output (.inl ⟨j,i⟩)
    | .inr j => L.output (.inr ⟨j,i⟩)⟩
  have hL₁ x j i : LR.eval x ⟨Sum.inl j, i⟩ = p.input.eval x ⟨j, i⟩ :=
    congrFun (hL x) (.inl ⟨j, i⟩)
  have hL₂ x j i : LR.eval x ⟨Sum.inr j, i⟩ = q.input.eval x ⟨j, i⟩ :=
    congrFun (hL x) (.inr ⟨j, i⟩)
  let J := Σ u, Fin (2*ℓ u-1)
  let f (v : Σ j, Fin (2*ℓ₁ j-1)) : J := ⟨.inl v.1, v.2⟩
  let g (v : Σ j, Fin (2*ℓ₂ j-1)) : J := ⟨.inr v.1, v.2⟩
  obtain ⟨u, hu, U, hU⟩ := circuit_comp (selectCircuit f) p.output
  obtain ⟨v, hv, V, hV⟩ := circuit_comp (selectCircuit g) q.output
  obtain ⟨t, ht, H, hH⟩ := circuit_sumPair J (Fin (2*n-1)) a b U V
  let r : OpenConvolution R n (B₁ ⊕ B₂) ℓ := ⟨s, t, LR, H⟩
  refine ⟨r, ?_, fun x y k => ?_⟩
  · simp only [Fintype.card_fin] at ht
    dsimp [r, linearCost]
    omega
  · have hf : (fun j => r.children x y (f j)) = p.children x y := by
      funext ⟨j,i⟩
      change openConv R (ℓ₁ j) (fun t => LR.eval x ⟨Sum.inl j,t⟩) _ _ = _
      exact congrArg₂ (fun u v => openConv R (ℓ₁ j) u v i)
        (funext fun t => hL₁ x j t) (funext fun t => hL₁ y j t)
    have hg : (fun j => r.children x y (g j)) = q.children x y := by
      funext ⟨j,i⟩
      change openConv R (ℓ₂ j) (fun t => LR.eval x ⟨Sum.inr j,t⟩) _ _ = _
      exact congrArg₂ (fun u v => openConv R (ℓ₂ j) u v i)
        (funext fun t => hL₂ x j t) (funext fun t => hL₂ y j t)
    change H.eval (r.children x y) k = _
    rw [hH, hU, hV, selectCircuit_eval, selectCircuit_eval, hf, hg]
    rfl

end OpenConvolution

/-- The three denominator conditions imply an integer Bézout identity. -/
theorem threeDenominatorBezout {d₀ d₁ d₂ k : ℕ} (h₀ : Odd d₀) (hg : d₁.gcd d₂ = 2^k) :
    ∃ a b c : ℤ, a*d₀+b*d₁+c*d₂ = 1 := by
  let g := d₁.gcd d₂
  have hcop : Nat.Coprime d₀ g := by
    rw [show g = 2^k from hg]
    exact h₀.coprime_two_right.pow_right k
  have h₁ := Nat.gcd_eq_gcd_ab d₀ g
  have h₂ := Nat.gcd_eq_gcd_ab d₁ d₂
  rw [hcop.gcd_eq_one] at h₁
  refine ⟨d₀.gcdA g, d₀.gcdB g * d₁.gcdA d₂, d₀.gcdB g * d₁.gcdB d₂, ?_⟩
  change (g : ℤ) = _ at h₂
  rw [h₂] at h₁
  push_cast at h₁
  linear_combination -h₁

namespace OpenConvolution

/-- The open-descent Bézout step of Theorem 9.3. The child lengths on the
combined list are exactly those of the three input lists. -/
theorem threeListBezout {n : ℕ} {B₀ B₁ B₂ : Type*}
    {ℓ₀ : B₀ → ℕ} {ℓ₁ : B₁ → ℕ} {ℓ₂ : B₂ → ℕ}
    (p₀ : OpenConvolution ℤ n B₀ ℓ₀) (p₁ : OpenConvolution ℤ n B₁ ℓ₁)
    (p₂ : OpenConvolution ℤ n B₂ ℓ₂) {D₀ D₁ D₂ k : ℕ}
    (h₀ : p₀.RealizesMultiple D₀) (h₁ : p₁.RealizesMultiple D₁) (h₂ : p₂.RealizesMultiple D₂)
    (hodd : Odd D₀) (hgcd : D₁.gcd D₂ = 2^k) :
    ∃ p : OpenConvolution ℤ n (B₀ ⊕ (B₁ ⊕ B₂)) (Sum.elim ℓ₀ (Sum.elim ℓ₁ ℓ₂)),
      p.RealizesMultiple 1 ∧
      p.linearCost ≤ p₀.linearCost + p₁.linearCost + p₂.linearCost + 2*(2*n-1) := by
  obtain ⟨a, b, c, hbec⟩ := threeDenominatorBezout hodd hgcd
  obtain ⟨p₁₂, h₁₂, he₁₂⟩ := p₁.combine p₂ b c
  obtain ⟨p, hp, he⟩ := p₀.combine p₁₂ a 1
  refine ⟨p, fun x y i => ?_, by omega⟩
  rw [he, he₁₂, h₀, h₁, h₂, one_mul, one_mul]
  linear_combination (openConv ℤ n x y i) * hbec

end OpenConvolution

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_FractionFreeWires
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clearing rational coefficients in binary linear circuits

Store each rational wire multiplied by its own positive integer scale. Multiplying
by a literal adds its denominator to the scale. At a weighted sum, align the two
resulting scales by a common multiple. Both integer ratios become gate coefficients,
so every wire address and the exact number of binary gates are preserved.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {I O W : Type*} {r : ℕ}

/-- Clear all rational gate and readout weights, preserving every wire address.
The chosen alignment controls how both parent scales combine at each gate. -/
theorem Circuit.clearDenominatorsWith (p : Circuit ℚ I O r) (S : Submonoid ℕ)
    (L : WireAlignment S) (hp : p.DenominatorsIn S) (D : I → ℕ)
    (hD : ∀ i, 0 < D i ∧ D i ∈ S) :
    ∃ (q : Circuit ℤ I O r) (T : O → ℕ), q.wiring = p.wiring ∧
      (∀ o, 0 < T o ∧ T o ∈ S) ∧ ∀ (x : I → ℤ) (o : O),
        (q.eval x o : ℚ) = T o * p.eval (fun i => (x i : ℚ) / D i) o := by
  let u := clearProgram S L D hD p.program hp.1
  let d := Sum.elim D u.scale
  have hd (w) : 0 < d w ∧ d w ∈ S := by cases w with
    | inl i => exact hD i
    | inr j => exact u.supported j
  let v (o) := clearReadout S d hd (p.output o) (hp.2 o)
  refine ⟨⟨u.program, fun o => (v o).readout⟩, fun o => (v o).scale, ?_,
    fun o => (v o).supported, ?_⟩
  · exact congrArg₂ Circuit.mk u.wiring (funext fun o => (v o).wiring)
  · intro x o
    apply (v o).agrees
    intro w
    cases w with
    | inl i => exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (hD i).1.ne')).symm
    | inr j => exact u.agrees x j

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DenominatorPrimes
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prime support of cleared denominators

The first dyadic list has finitely many odd denominator primes. A second list
that avoids all of them has only a power of two in common with the first scale.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Avoiding the prime two gives an odd integer scale for the positive list. -/
theorem odd_of_mem_denominatorsAvoiding_two {d : ℕ} (hd : d ∈ denominatorsAvoiding {2}) :
    Odd d := Nat.coprime_two_left.mp (hd 2 (Finset.mem_singleton_self 2))

/-- The observed odd denominator primes of the first dyadic scale are
disjoint from every prime that was protected in its construction. -/
theorem disjoint_oddFactors_of_mem_denominatorsAvoiding {L : Finset ℕ} {D : ℕ}
    (hD : D ∈ denominatorsAvoiding L) : Disjoint (D.primeFactors.erase 2) L := by
  apply Finset.disjoint_left.mpr
  intro p hp hL
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)
  exact hprime.coprime_iff_not_dvd.mp (hD p hL) hdvd

/-- An odd-prime-free gcd is a power of two, including the value one. -/
theorem gcd_eq_pow_two_of_common_prime {D₁ D₂ : ℕ} (hD₁ : 0 < D₁)
    (h : ∀ p, Nat.Prime p → p ∣ D₁ → p ∣ D₂ → p = 2) :
    ∃ k, Nat.gcd D₁ D₂ = 2 ^ k := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (Nat.gcd_pos_of_pos_left _ hD₁).ne' ?_⟩
  exact fun hp hpd => h _ hp (hpd.trans (Nat.gcd_dvd_left ..)) (hpd.trans (Nat.gcd_dvd_right ..))

theorem gcd_eq_pow_two_of_avoids_oddFactors {D₁ D₂ : ℕ} (hD₁ : 0 < D₁)
    (hD₂ : D₂ ∈ denominatorsAvoiding (D₁.primeFactors.erase 2)) :
    ∃ k, Nat.gcd D₁ D₂ = 2 ^ k := by
  apply gcd_eq_pow_two_of_common_prime hD₁
  intro p hp hd₁ hd₂
  by_contra hn
  exact hp.coprime_iff_not_dvd.mp (hD₂ p (Finset.mem_erase.mpr
    ⟨hn, hp.mem_primeFactors hd₁ hD₁.ne'⟩)) hd₂

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ReadoutAlignment
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Aligning integral scales by free readouts

If the entries in an output block have individual integer scales, multiply each
readout by the product of the other scales in its block. This gives a common
scale for the block without adding gates. Products preserve positivity and
membership in the multiplicative submonoid used for clearing denominators.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {K I O : Type*} {s : ℕ}

theorem Circuit.eval_scaleReadouts [Semiring K] (p : Circuit K I O s) (a : O → K)
    (x : I → K) (o : O) : (p.scaleReadouts a).eval x o = a o * p.eval x o := by
  simp only [eval, scaleReadouts]
  cases p.output o <;> simp [Readout.eval, mul_assoc]

theorem otherOutputScale_mul [Fintype O] (T : O → ℕ) (o : O) :
    otherOutputScale T o * T o = ∏ i, T i := by
  classical
  exact Finset.prod_erase_mul _ T (Finset.mem_univ o)

private theorem scaleProduct_spec [Fintype O] (T : O → ℕ) (S : Submonoid ℕ)
    (hT : ∀ o, 0 < T o ∧ T o ∈ S) : 0 < ∏ i, T i ∧ (∏ i, T i) ∈ S :=
  ⟨Finset.prod_pos (fun i _ => (hT i).1), S.prod_mem (fun i _ => (hT i).2)⟩

private theorem rat_otherOutputScale_mul [Fintype O] (T : O → ℕ) (o : O) (v : ℚ) :
    (otherOutputScale T o : ℚ) * ((T o : ℚ) * v) = ((∏ i, T i : ℕ) : ℚ) * v := by
  rw [← mul_assoc, ← Nat.cast_mul, otherOutputScale_mul]

variable {B : Type*} {F : B → Type*}

theorem Circuit.eval_alignOutputs [Fintype O] (p : Circuit ℤ I O s) (T : O → ℕ)
    (x : I → ℤ) (o : O) :
    (p.alignOutputs T).eval x o = (otherOutputScale T o : ℤ) * p.eval x o :=
  p.eval_scaleReadouts _ _ _

/-- The common-scale integer circuit has the same gates and allowed scale. -/
theorem Circuit.alignOutputs_spec [Fintype O] (p : Circuit ℤ I O s) (T : O → ℕ)
    (S : Submonoid ℕ) (f : (I → ℤ) → O → ℚ) (hT : ∀ o, 0 < T o ∧ T o ∈ S)
    (hEval : ∀ x o, (p.eval x o : ℚ) = (T o : ℚ) * f x o) :
    (0 < ∏ i, T i ∧ (∏ i, T i) ∈ S) ∧
      ∀ x o, ((p.alignOutputs T).eval x o : ℚ) = ((∏ i, T i : ℕ) : ℚ) * f x o := by
  refine ⟨scaleProduct_spec T S hT, fun x o => ?_⟩
  rw [eval_alignOutputs, Int.cast_mul, Int.cast_natCast, hEval]
  exact rat_otherOutputScale_mul T o _

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OpenConvolutionClear
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.openConvBilinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clearing the denominators of an open convolution reduction

The same cleared input map is used on each operand. On each shorter
convolution the two blocks have a common scale, whose square is the scale
of every coefficient passed to the output circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

/-- A common scaling on both blocks scales their entire convolution by its square. -/
theorem openConv_scale {R : Type*} [CommRing R] (n : ℕ) (x y : Fin n → R) (a : R)
    (k : Fin (2*n-1)) :
    openConv R n (fun i => a * x i) (fun j => a * y j) k = a ^ 2 * openConv R n x y k := by
  simp only [openConv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem supportedBlockScale_spec {B : Type*} {F : B → Type*} [∀ b, Fintype (F b)]
    (S : Submonoid ℕ) (T : (Σ b, F b) → ℕ) (hT : ∀ z, 0 < T z ∧ T z ∈ S) (b : B) :
    0 < supportedBlockScale S T b ∧ supportedBlockScale S T b ∈ S ∧
      ∀ i : F b, T ⟨b,i⟩ ∣ supportedBlockScale S T b := by
  classical
  unfold supportedBlockScale
  dsimp only
  split_ifs with hm
  · refine ⟨?_, hm, fun i => Finset.dvd_lcm (Finset.mem_univ i)⟩
    apply Nat.pos_of_ne_zero
    exact Finset.lcm_ne_zero_iff.mpr (fun i _ => (hT ⟨b,i⟩).1.ne')
  · exact ⟨Finset.prod_pos (fun i _ => (hT ⟨b,i⟩).1),
      S.prod_mem (fun i _ => (hT ⟨b,i⟩).2), fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩

namespace OpenConvolution

variable {n : ℕ} {B : Type*} {len : B → ℕ}

/-- A scale common to the two operands of each child becomes that child's
squared scale, even when the shorter convolutions have different lengths. -/
theorem children_cast_of_scale {p : OpenConvolution ℚ n B len} {q : OpenConvolution ℤ n B len}
    (D : B → ℕ)
    (hL : ∀ (x : Fin n → ℤ) z, (q.input.eval x z : ℚ) =
      D z.1 * p.input.eval (fun i => (x i : ℚ)) z)
    (x y : Fin n → ℤ) (z : Σ b, Fin (2 * len b - 1)) :
    (q.children x y z : ℚ) = (D z.1 : ℚ)^2 *
      p.children (fun i => (x i : ℚ)) (fun i => (y i : ℚ)) z := by
  unfold children
  refine (openConv_map (Int.castRingHom ℚ) _ _ _ _).trans ?_
  simp only [Function.comp_def, Int.coe_castRingHom, hL, openConv_scale]

/-- Clear a localized rational formula before filling the convolution gates.
The scale of the resulting integer formula is positive and belongs to the
same denominator submonoid. Both linear circuits retain their gate counts. -/
theorem clearDenominators (p : OpenConvolution ℚ n B len) (S : Submonoid ℕ)
    (hL : p.input.DenominatorsIn S) (hH : p.output.DenominatorsIn S)
    (hp : p.RealizesMultiple 1) :
    ∃ (q : OpenConvolution ℤ n B len) (D : ℕ), 0 < D ∧ D ∈ S ∧
      q.inputSize = p.inputSize ∧ q.outputSize = p.outputSize ∧ q.RealizesMultiple (D : ℤ) := by
  classical
  let rule : WireAlignment S :=
    if h : ∀ {a b : ℕ}, a ∈ S → b ∈ S → a.lcm b ∈ S
    then WireAlignment.lcm S h else WireAlignment.product S
  obtain ⟨L, T, _, hT, hLe⟩ := p.input.clearDenominatorsWith S rule hL (fun _ => 1)
    (fun _ => ⟨Nat.one_pos, S.one_mem⟩)
  let D := supportedBlockScale S T
  have hblock := supportedBlockScale_spec S T hT
  let aligned := L.scaleReadouts (fun z => ((D z.1 / T z : ℕ) : ℤ))
  have hLa (x : Fin n → ℤ) (z : Σ b, Fin (len b)) :
      (aligned.eval x z : ℚ) = D z.1 * p.input.eval (fun i => (x i : ℚ)) z := by
    obtain ⟨b,i⟩ := z
    have hdiv := Nat.div_mul_cancel ((hblock b).2.2 i)
    simp only [aligned, Circuit.eval_scaleReadouts, Int.cast_mul, Int.cast_natCast, hLe,
      Nat.cast_one, div_one, ← mul_assoc, ← Nat.cast_mul, D, hdiv]
  let scale (z : Σ b, Fin (2 * len b - 1)) := (D z.1)^2
  obtain ⟨H, U, _, hU, hHe⟩ := p.output.clearDenominatorsWith S rule hH scale
    (fun z => ⟨pow_pos (hblock z.1).1 _, S.pow_mem (hblock z.1).2.1 _⟩)
  obtain ⟨hD, hHa⟩ := H.alignOutputs_spec U S _ hU hHe
  let q : OpenConvolution ℤ n B len :=
    ⟨p.inputSize, p.outputSize, aligned, H.alignOutputs U⟩
  refine ⟨q, ∏ j, U j, hD.1, hD.2, rfl, rfl, ?_⟩
  intro x y k
  apply Int.cast_injective (α := ℚ)
  have he (z : Σ b, Fin (2 * len b - 1)) :
      (q.children x y z : ℚ) / scale z =
        p.children (fun i => (x i : ℚ)) (fun i => (y i : ℚ)) z := by
    rw [children_cast_of_scale (p := p) (q := q) _ hLa]
    dsimp [scale]
    rw [Nat.cast_pow, mul_div_cancel_left₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (hblock z.1).1.ne')
  change ((H.alignOutputs U).eval (q.children x y) k : ℚ) = _
  rw [hHa, funext he]
  change _ * p.eval _ _ k = _
  rw [hp, one_mul, Int.cast_mul, Int.cast_natCast]
  congr 1
  exact (openConv_map (Int.castRingHom ℚ) _ x y k).symm

end OpenConvolution

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralOpenDescent
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Combining the three localized convolution lists

The quantitative inputs on the lists are separated from their assembly:
the latter retains every child length and applies both operand maps to
separate inputs. In the binary model two additional scalar combinations
suffice per final output.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

namespace OpenConvolution

variable {n : ℕ} {B₀ B₁ B₂ : Type*} {a : B₀ → ℕ} {b : B₁ → ℕ} {c : B₂ → ℕ}

/-- The child length sum from the three split jet lists in Theorem 9.3. -/
theorem childLengthSum_le [Fintype B₀] [Fintype B₁] [Fintype B₂]
    (h₀ : ∑ i, a i ≤ 3 * 8 * (9*n)) (h₁ : ∑ i, b i ≤ 3 * 6 * (9*n))
    (h₂ : ∑ i, c i ≤ 3 * 6 * (9*n)) :
    ∑ i, Sum.elim a (Sum.elim b c) i ≤ 540*n := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  omega

end OpenConvolution

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OpenConvolutionBilinear
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Bilinear coefficients of open convolution reductions -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R I O M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

private theorem map_wire (f : M →ₗ[R] R) {s : ℕ} (p : Program R I s) (x : I → M)
    (w : I ⊕ Fin s) : f (Sum.elim x (moduleValue p x) w) =
      Sum.elim (f ∘ x) (p.value (f ∘ x)) w := by
  induction p with
  | nil => cases w with
    | inl => rfl
    | inr j => exact j.elim0
  | step p g ih =>
    cases w with
    | inl => rfl
    | inr j =>
      refine Fin.cases ?_ (fun i => ih (.inr i)) j
      change f (_ • _ + _ • _) = g.eval _
      simp only [map_add, map_smul, smul_eq_mul, ih, BinaryGate.eval]

private theorem map_eval (f : M →ₗ[R] R) {s : ℕ} (p : Circuit R I O s) (x : I → M) (o : O) :
    f (moduleEval p x o) = p.eval (f ∘ x) o := by
  cases h : p.output o <;> simp [moduleEval, Circuit.eval, h, Readout.eval, map_wire]

namespace OpenConvolution

variable {n : ℕ} {B : Type*} {len : B → ℕ}

private theorem inputBlock_apply (p : OpenConvolution R n B len) (b : B) (x : Fin n → R)
    (i : Fin (len b)) : inputBlock p b x i = p.input.eval x ⟨b, i⟩ :=
  map_eval (LinearMap.applyₗ x) p.input (fun j => LinearMap.proj j) ⟨b, i⟩

@[simp] theorem bilinear_apply (p : OpenConvolution R n B len) (k : Fin (2*n-1))
    (x y : Fin n → R) : p.bilinear k x y = p.eval x y k := by
  unfold bilinear eval
  change ((LinearMap.applyₗ y).comp (LinearMap.applyₗ x)) _ = _
  rw [map_eval]
  congr 1
  funext bk
  simp [Function.comp_apply, children, inputBlock_apply, openConv]

end OpenConvolution

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_OpenConvolution_OpenConvolutionBaseChange
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Change of coefficient ring for open convolution reductions

Each output of an open reduction is bilinear in its operands. Its values on the
pairs of standard basis vectors therefore determine it after any change of ring,
including specialization to positive characteristic or extension to a polynomial ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace OpenConvolution

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} {B : Type*} {len : B → ℕ}

/-- Evaluation commutes with coefficient change on inputs from the original ring. -/
theorem eval_mapCoeff (p : OpenConvolution R n B len) (φ : R →+* S)
    (x y : Fin n → R) (k : Fin (2*n-1)) :
    (p.mapCoeff φ).eval (φ ∘ x) (φ ∘ y) k = φ (p.eval x y k) := by
  have hc : (p.mapCoeff φ).children (φ ∘ x) (φ ∘ y) = φ ∘ p.children x y := by
    funext z
    change openConv S (len z.1) _ _ z.2 = φ (openConv R (len z.1) _ _ z.2)
    rw [openConv_map]
    simp only [mapCoeff, Function.comp_def, Circuit.eval_mapCoeff]
  unfold eval
  rw [hc]
  exact p.output.eval_mapCoeff φ (p.children x y) k

/-- Checking the pairs of standard basis vectors tests the entire reduction. -/
theorem realizesMultiple_iff_basis (p : OpenConvolution R n B len) (D : R) :
    p.RealizesMultiple D ↔
      ∀ i j k, p.eval (Pi.single i 1) (Pi.single j 1) k =
        D * openConv R n (Pi.single i 1) (Pi.single j 1) k := by
  refine ⟨fun h i j k => h _ _ k, ?_⟩
  intro h x y k
  have he : p.bilinear k = D • openConvBilinear R n k := by
    apply LinearMap.ext_basis (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n))
    intro i j
    simpa only [Pi.basisFun_apply, bilinear_apply, LinearMap.smul_apply,
      openConvBilinear_apply, smul_eq_mul] using h i j k
  have hxy := DFunLike.congr_fun (DFunLike.congr_fun he x) y
  simpa only [bilinear_apply, LinearMap.smul_apply, openConvBilinear_apply, smul_eq_mul] using hxy

/-- The scaled convolution identity holds on all inputs in the new ring. -/
theorem RealizesMultiple.mapCoeff {p : OpenConvolution R n B len} {D : R}
    (h : p.RealizesMultiple D) (φ : R →+* S) : (p.mapCoeff φ).RealizesMultiple (φ D) := by
  apply (realizesMultiple_iff_basis _ _).2
  intro i j k
  have hsingle (a : Fin n) : (Pi.single a 1 : Fin n → S) = φ ∘ (Pi.single a 1 : Fin n → R) := by
    funext b
    by_cases hab : b = a <;> simp [hab]
  rw [hsingle i, hsingle j, eval_mapCoeff, h, map_mul, openConv_map]

end OpenConvolution

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ProtectedCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Clearing open reductions over protected rationals

The coefficient embedding from the protected ring records the denominator
condition at every gate. An open reduction over that ring can therefore be
converted to an integer multiple with the same shorter convolution calls
and gate counts.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R I O : Type*} [Semiring R] {s n : ℕ} {B : Type*} {len : B → ℕ}

theorem Program.denominatorsIn_mapCoeff (p : Program R I s) (φ : R →+* ℚ)
    (S : Submonoid ℕ) (hφ : ∀ a, (φ a).den ∈ S) :
    (p.mapCoeff φ).DenominatorsIn S := by
  induction p with
  | nil => trivial
  | step p g ih => exact ⟨ih, hφ _, hφ _⟩

theorem Circuit.denominatorsIn_mapCoeff (p : Circuit R I O s) (φ : R →+* ℚ)
    (S : Submonoid ℕ) (hφ : ∀ a, (φ a).den ∈ S) :
    (p.mapCoeff φ).DenominatorsIn S := by
  refine ⟨p.program.denominatorsIn_mapCoeff φ S hφ, ?_⟩
  intro o
  unfold mapCoeff
  dsimp only
  cases h : p.output o with
  | zero => trivial
  | scaled c w => exact hφ c

theorem Circuit.denominatorsIn_protectedRationals {L : Finset ℕ}
    (p : Circuit (protectedRationals L) I O s) :
    (p.mapCoeff (protectedRationals L).subtype).DenominatorsIn (denominatorsAvoiding L) :=
  p.denominatorsIn_mapCoeff _ _ (fun a => a.property)

/-- A protected-ring open formula gives an integer multiple with denominator
support entirely outside the protected primes. -/
theorem OpenConvolution.clearProtected {L : Finset ℕ}
    (p : OpenConvolution (protectedRationals L) n B len) (hp : p.RealizesMultiple 1) :
    ∃ (q : OpenConvolution ℤ n B len) (D : ℕ), 0 < D ∧ D ∈ denominatorsAvoiding L ∧
      q.inputSize = p.inputSize ∧ q.outputSize = p.outputSize ∧ q.RealizesMultiple (D : ℤ) := by
  let φ := (protectedRationals L).subtype
  exact (p.mapCoeff φ).clearDenominators _ p.input.denominatorsIn_protectedRationals
    p.output.denominatorsIn_protectedRationals (by simpa only [map_one] using hp.mapCoeff φ)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PackedDescent
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Size of the three denominator-protected reductions

The odd prime support of the second root order fixes the protected primes of
the first dyadic list. Clearing that circuit then determines which primes the
second dyadic list must protect. Both lists may choose their wires and child
indices after the protected primes have been specified.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Real Filter

theorem convolutionEnvelope_mono_of_pos {s t : ℕ} (hs : 0 < s) (hst : s ≤ t) :
    convolutionEnvelope s ≤ convolutionEnvelope t := by
  obtain ⟨j, hj, he⟩ := exists_convolutionEnvelope_eq hs
  rw [he]
  simp only [convolutionEnvelope, dite_eq_left (hs.trans_le hst), add_le_add_iff_left]
  exact Finset.le_sup' convolutionRate
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hst⟩)

theorem PrimeJetPacking.listWork_le {P : Finset ℕ} {n e s t : ℕ} {B C β : ℝ}
    (pack : PrimeJetPacking P n e B) (hC : 0 ≤ C) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hB : 1 ≤ B) (hcut : B ≤ (log n)^2) (hT : 3 ≤ log n)
    (hs : 0 < s) (hst : s ≤ t) :
    pack.listWork C β s ≤ 135*C*n *
      (convolutionGauge β (log n) + (log (log n))^3 * convolutionEnvelope t) := by
  have he := convolutionEnvelope_mono_of_pos hs hst
  have hL : 0 ≤ (log (log n))^3 := by
    have := log_nonneg (show 1 ≤ log n by linarith)
    positivity
  have h := pack.normalizedCost_le hβ hβ' (zero_le_one.trans (convolutionEnvelope_one_le hs))
    hB hcut hT
  calc
    _ = C*n*((1 + log B)^2*(((pack.axes.card : ℝ) + 1)^β +
        (1 + log (2 + pack.jet)) * convolutionEnvelope s)) := by unfold listWork; ring
    _ ≤ C*n*(135*(convolutionGauge β (log n) + (log (log n))^3 * convolutionEnvelope s)) :=
      mul_le_mul_of_nonneg_left h (mul_nonneg hC (Nat.cast_nonneg _))
    _ = 135*C*n*(convolutionGauge β (log n) + (log (log n))^3 * convolutionEnvelope s) := by ring
    _ ≤ _ := by gcongr

/-- Combine an odd-denominator list with two families over protected rings.
The order-times-volume products determine the protected sets. The child
types and their lengths may depend on the actual circuit in the first family. -/
theorem assembleProtectedPackedLists {n a b s₀ s₁ s₂ : ℕ} {w₀ w₁ w₂ : ℝ}
    (hb : 0 < b)
    (hdisj : ∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ a → ¬ l ∣ b)
    (h₀ : ProtectedPackedList n {2} (3*8*(9*n)) s₀ w₀)
    (h₁ : ∀ L : Finset ℕ, (∀ l ∈ L, l.Prime ∧ l ≠ 2 ∧ ¬ l ∣ a) →
      ProtectedPackedList n L (3*6*(9*n)) s₁ w₁)
    (h₂ : ∀ L : Finset ℕ, (∀ l ∈ L, l.Prime ∧ l ≠ 2 ∧ ¬ l ∣ b) →
      ProtectedPackedList n L (3*6*(9*n)) s₂ w₂) :
    ∃ (B : Type) (_ : Fintype B) (len : B → ℕ) (p : OpenConvolution ℤ n B len),
      p.RealizesMultiple 1 ∧ (∀ i, 0 < len i ∧ len i ≤ max s₀ (max s₁ s₂)) ∧
      (∑ i, len i) ≤ 540*n ∧ (p.linearCost : ℝ) ≤ w₀ + w₁ + w₂ + 4*n := by
  let L := b.primeFactors.erase 2
  have hL : ∀ l ∈ L, l.Prime ∧ l ≠ 2 ∧ ¬ l ∣ a := by
    intro l hl
    obtain ⟨hodd, hf⟩ := Finset.mem_erase.mp hl
    obtain ⟨hpr, hd, _⟩ := Nat.mem_primeFactors.mp hf
    exact ⟨hpr, hodd, fun ha => hdisj l hpr hodd ha hd⟩
  obtain ⟨B₀, f₀, len₀, p₀, hp₀, hr₀, hv₀, hw₀⟩ := h₀
  obtain ⟨B₁, f₁, len₁, p₁, hp₁, hr₁, hv₁, hw₁⟩ := h₁ L hL
  let _ := f₀
  let _ := f₁
  obtain ⟨q₀, D₀, _, hd₀, hi₀, ho₀, hq₀⟩ := p₀.clearProtected hp₀
  obtain ⟨q₁, D₁, hpos, hd₁, hi₁, ho₁, hq₁⟩ := p₁.clearProtected hp₁
  let U := D₁.primeFactors.erase 2
  have hU : ∀ l ∈ U, l.Prime ∧ l ≠ 2 ∧ ¬ l ∣ b := by
    intro l hl
    obtain ⟨hodd, hf⟩ := Finset.mem_erase.mp hl
    have hpr := (Nat.mem_primeFactors.mp hf).1
    refine ⟨hpr, hodd, fun hd => ?_⟩
    exact Finset.disjoint_left.mp (disjoint_oddFactors_of_mem_denominatorsAvoiding hd₁)
      hl (Finset.mem_erase.mpr ⟨hodd, hpr.mem_primeFactors hd hb.ne'⟩)
  obtain ⟨B₂, f₂, len₂, p₂, hp₂, hr₂, hv₂, hw₂⟩ := h₂ U hU
  let _ := f₂
  obtain ⟨q₂, D₂, _, hd₂, hi₂, ho₂, hq₂⟩ := p₂.clearProtected hp₂
  obtain ⟨k, hk⟩ := gcd_eq_pow_two_of_avoids_oddFactors hpos hd₂
  obtain ⟨p, hp, hw⟩ := OpenConvolution.threeListBezout q₀ q₁ q₂ hq₀ hq₁ hq₂
    (odd_of_mem_denominatorsAvoiding_two hd₀) hk
  refine ⟨_, inferInstance, _, p, hp, ?_, OpenConvolution.childLengthSum_le hv₀ hv₁ hv₂, ?_⟩
  · rintro (i | (i | i))
    · exact ⟨(hr₀ i).1, (hr₀ i).2.trans (le_max_left ..)⟩
    · exact ⟨(hr₁ i).1, (hr₁ i).2.trans ((le_max_left ..).trans (le_max_right ..))⟩
    · exact ⟨(hr₂ i).1, (hr₂ i).2.trans ((le_max_right ..).trans (le_max_right ..))⟩
  · have hsize : p.linearCost ≤ p₀.linearCost+p₁.linearCost+p₂.linearCost+4*n := by
      simp only [OpenConvolution.linearCost, hi₀, ho₀, hi₁, ho₁, hi₂, ho₂] at hw ⊢
      omega
    have hsize' : (p.linearCost : ℝ) ≤ p₀.linearCost+p₁.linearCost+p₂.linearCost+4*n := by
      exact_mod_cast hsize
    linarith only [hsize', hw₀, hw₁, hw₂]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PackedWidthCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Using the whole array width in a synchronized kernel bound

An array of width at most a constant times the parent length can be charged
using its logarithm even when a synchronized kernel slot has many fewer
active axes. The extra logarithm of the prime-axis cutoff is absorbed by an
arbitrarily small increase of the exponent.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Real Filter

private theorem eventually_gauge_dominates_width {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ) (hγ : γ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℝ, 1 ≤ B → B ≤ (log n)^2 →
      (1+log B)^2 * (1+logb 2 n)^β ≤ 27 * convolutionGauge γ (log n) := by
  have hT := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ha := (isLittleO_log_rpow_rpow_atTop γ (sub_pos.mpr hβγ)).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [hT.eventually ha, hT.eventually_ge_atTop 3] with n h hn
  intro B hB hb
  let T := log (n:ℝ)
  let L := log T
  change 3 ≤ T at hn
  have ht : 0 < T := by linarith
  have hl : 1 ≤ L := (le_log_iff_exp_le ht).2 (exp_one_lt_three.le.trans hn)
  have hl' : 0 < L := by linarith
  have hscale : L^γ ≤ T^(γ-β) := by
    change ‖L^γ‖ ≤ 1*‖T^(γ-β)‖ at h
    simpa only [Real.norm_of_nonneg (rpow_nonneg hl'.le γ),
      Real.norm_of_nonneg (rpow_nonneg ht.le (γ-β)), one_mul] using h
  have hs : (1+log B)^2 ≤ (3*L)^2 := by
    have hh := log_le_log (by linarith : 0 < B) hb
    rw [log_pow, Nat.cast_ofNat] at hh
    apply pow_le_pow_left₀ (by linarith [log_nonneg hB]) _ 2
    change log B ≤ 2*L at hh
    linarith
  have hlog₂ : 1+logb 2 n ≤ 3*T := by
    have hpos : 0 < log 2 := log_pos (by norm_num)
    have hle : (1:ℝ) ≤ 2*log 2 := by linarith [log_two_gt_d9]
    have hquot : T / log 2 ≤ 2*T := (div_le_iff₀ hpos).2 (by
      have := mul_le_mul_of_nonneg_left hle ht.le
      linarith only [this])
    change 1 + T / log 2 ≤ 3*T
    linarith
  have hnon : 0 ≤ 1+logb 2 n := by
    have : 0 ≤ T / log 2 := div_nonneg ht.le (log_pos (by norm_num : (1:ℝ) < 2)).le
    change 0 ≤ 1+T/log 2
    linarith
  have hpow : (1+logb 2 n)^β ≤ 3*T^β := calc
    _ ≤ (3*T)^β := rpow_le_rpow hnon hlog₂ hβ
    _ = (3:ℝ)^β*T^β := mul_rpow (by norm_num) ht.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg ht.le β)
      simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) (hβγ.le.trans hγ)
  change _ ≤ 27 * convolutionGauge γ T
  rw [convolutionGauge, max_eq_right hn]
  calc
    _ ≤ (3*L)^2*(3*T^β) := mul_le_mul hs hpow (rpow_nonneg hnon _) (sq_nonneg _)
    _ = 27 * (T^β * L^γ) * L^(2-γ) := by
      have he : L^γ*L^(2-γ) = L^2 := by rw [← rpow_add hl', add_sub_cancel, rpow_two]
      calc
        _ = 27*T^β*(L^γ*L^(2-γ)) := by rw [he]; ring
        _ = _ := by ring
    _ ≤ 27 * (T^β * T^(γ-β)) * L^(2-γ) := by gcongr
    _ = 27*(T^γ*(log T)^(2-γ)) := by
      rw [← rpow_add ht, add_sub_cancel]
      ring

/-- A bound using the logarithm of the global width suffices in the
convolution recurrence at every strictly larger exponent. -/
theorem eventually_widthWork_le {β γ : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ) (hγ : γ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {e s t : ℕ} {P : Finset ℕ} {B C : ℝ}
      (pack : PrimeJetPacking P n e B), 0 ≤ C → 1 ≤ B → B ≤ (log n)^2 → 0 < s → s ≤ t →
      pack.widthWork C β s ≤ 162*C*n*
        (convolutionGauge γ (log n) + (log (log n))^3*convolutionEnvelope t) := by
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gauge_dominates_width hβ hβγ hγ, ht.eventually_ge_atTop 3] with n hwidth hT
  intro e s t P B C pack hC hB hb hs hst
  change 3 ≤ log (n:ℝ) at hT
  have hw := hwidth B hB hb
  have hmain := pack.listWork_le hC (hβ.trans hβγ.le) hγ hB hb hT hs hst
  let G := convolutionGauge γ (log n)
  let Q := (log (log n))^3*convolutionEnvelope t
  have hQ : 0 ≤ Q := by
    have := log_nonneg (show 1 ≤ log (n:ℝ) by linarith)
    have := convolutionEnvelope_one_le (hs.trans_le hst)
    dsimp [Q]
    positivity
  have hadd : 0 ≤ C*n*(1+log B)^2*((pack.axes.card : ℝ)+1)^γ := by positivity
  have hc := mul_le_mul_of_nonneg_left hw (mul_nonneg hC (Nat.cast_nonneg (α := ℝ) n))
  have hq := mul_nonneg (mul_nonneg hC (Nat.cast_nonneg (α := ℝ) n)) hQ
  change C*n*(1+log B)^2*(_ + _) ≤ 135*C*n*(G+Q) at hmain
  change C*n*(1+log B)^2*(_ + _) ≤ 162*C*n*(G+Q)
  change C*n*(_ * _) ≤ C*n*(27*G) at hc
  linarith only [hc, hadd, hmain, hq]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoCost_AtTwoCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Gate costs of the two-local packed transforms

Each tensor word is charged on its full working array including the borrowed
registers. At a fixed height the data widths of all the summands add to the
prime product. Taylor shifts, gathering, and the three child encoders share
the same per-coefficient budget.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace AtTwoCost

open Real Finset

private theorem kernel_nonneg {n : ℕ} (hn : 0 < n) (β : ℝ) : 0 ≤ (1+logb 2 n)^β :=
  by
  have h := logb_nonneg (by norm_num : (1:ℝ)<2) (show (1:ℝ) ≤ n by exact_mod_cast hn)
  exact rpow_nonneg (by linarith) _

private theorem jet_log {r : ℕ} : 0 ≤ log (2+(r:ℝ)) := log_nonneg (by have := Nat.cast_nonneg (α := ℝ) r; linarith)

theorem envelope_le_rate {n r s : ℕ} {B β : ℝ} (hn : 0 < n) (hs : 0 < s) (hB : 1 ≤ B) :
    convolutionEnvelope s ≤ rate n r s B β := by
  have hE := convolutionEnvelope_one_le hs
  have hL := log_nonneg hB
  have hJ := jet_log (r := r)
  have hk := kernel_nonneg hn β
  unfold rate
  calc
    _ ≤ (1+log (2+r))*convolutionEnvelope s := by nlinarith only [mul_nonneg hJ (zero_le_one.trans hE)]
    _ ≤ (1+logb 2 n)^β + _ := le_add_of_nonneg_left hk
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg (log B)])

private theorem kernel_width {W n : ℕ} {K β : ℝ} (hn : 0 < n) (hW : 0 < W)
    (hK : 1 ≤ K) (hcap : (W : ℝ) ≤ K*n) (hβ : 0 ≤ β) :
    (1+logb 2 W)^β ≤ (1+logb 2 K)^β*(1+logb 2 n)^β := by
  have h₂ : (1:ℝ) < 2 := by norm_num
  have hnL := logb_nonneg h₂ (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  have hKL := logb_nonneg h₂ hK
  have hWL := logb_nonneg h₂ (show 1 ≤ (W:ℝ) by exact_mod_cast hW)
  rw [← mul_rpow (by linarith) (by linarith)]
  apply rpow_le_rpow (by linarith) _ hβ
  have h := logb_le_logb_of_le h₂ (show 0 < (W:ℝ) by exact_mod_cast hW) hcap
  rw [logb_mul (by linarith) (by positivity)] at h
  nlinarith only [h, mul_nonneg hKL hnL]

/-- Price a synchronized word on one summand of data width `v`. The
factor `K` bounds total registers per data register, and the depth bound
`L (1+log B)^2` accommodates both prime and endpoint changes of basis. -/
theorem word_le {n e r h s v W D : ℕ} {B K L C β : ℝ}
    (hn : 0 < n) (hs : 0 < s) (hβ : 0 ≤ β)
    (hC : 0 ≤ C) (hK : 1 ≤ K) (hL : 0 ≤ L)
    (hv : v ≤ n) (hW : 0 < W) (hcap : (W:ℝ) ≤ K*v) (hh : h ≤ 4*r)
    (hD : (D:ℝ) ≤ L*(1+log B)^2) :
    (D : ℝ)*(W*(40*e*h*convolutionEnvelope s) + (2*e*h)*(C*W*(1+logb 2 W)^β)) ≤
      (4*K*L*(40 + 2*C*(1+logb 2 K)^β)) * (v*e*r) * rate n r s B β := by
  have hK' := zero_le_one.trans hK
  have hE := zero_le_one.trans (convolutionEnvelope_one_le hs)
  have hj := jet_log (r := r)
  have hx := kernel_nonneg hn β
  have hk := kernel_width hn hW hK (hcap.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) hK')) hβ
  let A := (1+logb 2 K)^β
  let X := (1+logb 2 n)^β
  let Y := (1+log (2+r))*convolutionEnvelope s
  have hA : 0 ≤ A := rpow_nonneg (by linarith [logb_nonneg (by norm_num : (1:ℝ)<2) hK]) _
  have hEY : convolutionEnvelope s ≤ Y := by
    dsimp [Y]
    nlinarith only [mul_nonneg hj hE]
  have hY : 0 ≤ Y := hE.trans hEY
  have hh' : (h:ℝ) ≤ 4*r := by exact_mod_cast hh
  have hk' : (1+logb 2 W)^β ≤ A*X := hk
  have hcore : 40*convolutionEnvelope s + 2*C*(1+logb 2 W)^β ≤
      (40+2*C*A)*(X+Y) := by
    nlinarith only [hEY, mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ 2*C),
      mul_nonneg (show 0 ≤ 2*C*A by positivity) hY, hx]
  calc
    _ = (D*W*e*h : ℝ)*(40*convolutionEnvelope s + 2*C*(1+logb 2 W)^β) := by ring
    _ ≤ ((L*(1+log B)^2)*(K*v)*e*(4*r))*((40+2*C*A)*(X+Y)) := by
      apply mul_le_mul _ hcore (by have := kernel_nonneg hW β; positivity) (by positivity)
      gcongr
    _ = _ := by unfold rate; dsimp [A, X, Y] <;> ring

/-- Price one Taylor shift on the `v` rows of a summand, in either direction.
The degree and each height may vary below the common long-jet bound. -/
theorem taylor_le {n e r h v s : ℕ} {β B : ℝ} (hn : 0 < n) (hh : 0 < h)
    (hmax : h ≤ 4*r) (hs : 0 < s) (hB : 1 ≤ B) :
    (v:ℝ)*(8*e*h*(1+logb 2 h)*convolutionEnvelope s) ≤
      192*(v*e*r)*rate n r s B β := by
  have hJ := jet_log (r := r)
  have hh' : (h:ℝ) ≤ 4*r := by exact_mod_cast hmax
  have hE := zero_le_one.trans (convolutionEnvelope_one_le hs)
  have hl : log h ≤ log 4 + log (2+(r:ℝ)) := by
    rw [← log_mul (by norm_num) (by positivity)]
    apply log_le_log (by exact_mod_cast hh)
    linarith
  have htwo := log_two_gt_d9
  have hfour : log 4 = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have hscale : 1+logb 2 h ≤ 6*(1+log (2+(r:ℝ))) := by
    rw [logb, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
    nlinarith only [hfour, hl, htwo, mul_nonneg hJ (show 0 ≤ log 2 - 1/2 by linarith), hJ]
  have hhL : 0 ≤ 1+logb 2 h := by
    have := logb_nonneg (by norm_num : (1:ℝ)<2) (show (1:ℝ) ≤ h by exact_mod_cast hh)
    linarith
  have hlog := log_nonneg hB
  have hbase := kernel_nonneg hn β
  have htail : (1+log (2+(r:ℝ)))*convolutionEnvelope s ≤ rate n r s B β := by
    unfold rate
    calc
      _ ≤ (1+logb 2 n)^β + _ := le_add_of_nonneg_left hbase
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg (log B)])
  calc
    _ ≤ (v:ℝ)*(8*e*(4*r)*(6*(1+log (2+(r:ℝ))))*convolutionEnvelope s) := by gcongr
    _ = 192*(v*e*r)*((1+log (2+(r:ℝ)))*convolutionEnvelope s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htail (by positivity)

/-- Absolute depth factor for the prime change of basis on a product grid.
The same estimate dominates the endpoint words. -/
theorem stage_depth {B : ℕ} (hB : 6 ≤ B) :
    ((243*(84+6400*(1+Nat.clog 2 (2+B))) : ℕ):ℝ) ≤ 8000000*(1+log B)^2 := by
  have hb : 2 ≤ (B:ℝ) := by exact_mod_cast (show 2 ≤ B by omega)
  have hL := log_nonneg (show 1 ≤ (B:ℝ) by linarith)
  have hlog : log (2+B : ℝ) ≤ log 2 + log B := by
    rw [← log_mul (by norm_num) (by linarith)]
    apply log_le_log (by positivity)
    linarith
  have hcl : (Nat.clog 2 (2+B) : ℝ) ≤ 1 + logb 2 (2+B) := by
    rw [← natCeil_logb_natCast]
    push_cast
    exact (Nat.ceil_lt_add_one (logb_nonneg (by norm_num) (by linarith))).le.trans_eq (add_comm _ _)
  have hh : logb 2 (2+B) ≤ 1+2*log B := by
    rw [logb, div_le_iff₀ (log_pos (by norm_num))]
    nlinarith only [hlog, mul_nonneg hL (show 0 ≤ log 2 - 1/2 by linarith [log_two_gt_d9])]
  push_cast
  nlinarith only [hh, hcl, hL, sq_nonneg (log B)]

theorem wordConstant_nonneg {C β : ℝ} (hC : 0 ≤ C) : 0 ≤ wordConstant C β := by
  have h := logb_nonneg (by norm_num : (1:ℝ)<2) (by norm_num : 1 ≤ (14:ℝ))
  unfold wordConstant
  positivity

/-- Apply the explicit capacity and depth bounds of the prime and both endpoint words. -/
theorem stage_le {n e r h s v W D B : ℕ} {C β : ℝ} (hn : 0 < n)
    (hs : 0 < s) (hB : 6 ≤ B) (hβ : 0 ≤ β) (hC : 0 ≤ C) (hv : v ≤ n)
    (hW : 0 < W) (hcap : W ≤ 14*v) (hh : h ≤ 4*r)
    (hD : D ≤ 243*(84+6400*(1+Nat.clog 2 (2+B)))) :
    (D : ℝ)*(W*(40*e*h*convolutionEnvelope s) + (2*e*h)*(C*W*(1+logb 2 W)^β)) ≤
      wordConstant C β * (v*e*r) * rate n r s B β :=
  word_le hn hs hβ hC (by norm_num) (by norm_num) hv hW (by exact_mod_cast hcap) hh
    ((Nat.cast_le.mpr hD).trans (stage_depth hB))

/-- The exact price of either compiled prime conversion fits the common stage estimate. -/
theorem prime_word_le {n e r h s N B : ℕ} {C β : ℝ} (hn : 0 < n) (hs : 0 < s)
    (hB : 6 ≤ B) (hβ : 0 ≤ β) (hC : 0 ≤ C) (hN : 0 < N) (hNn : N ≤ n) (hh : h ≤ 4*r) :
    ConvolutionGrid.atTwoPrimeGridCost β C B N e h s ≤
      wordConstant C β*(N*e*r)*rate n r s B β := by
  simpa only [ConvolutionGrid.atTwoPrimeGridCost, Nat.cast_mul, Nat.cast_ofNat] using
    stage_le (e := e) (W := 14*N) hn hs hB hβ hC hNn (by positivity) le_rfl hh le_rfl

end AtTwoCost

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_AtTwoGridSectorCircuit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Independent coordinate circuits on all prime-axis sectors

The active axes of a sector can be read from its tuple of optional
coordinates. Relabeling this tuple at the input and output lets each
sector use its own circuit, including when the precision changes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid
open scoped Classical

variable {σ : Type*} [Fintype σ] {K : σ → Type*}

/-- Summing sector sizes counts each optional coordinate tuple once. -/
theorem sum_card_sectors [∀ i, Fintype (K i)] :
    ∑ S : Finset σ, Fintype.card (∀ i : S, K i.val) = Fintype.card (∀ i, Option (K i)) := by
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr sectorEquiv

/-- On an odd prime axis the scalar row plus the quadratic-binomial rows
recover exactly the prime number of monomial coordinates. -/
theorem card_atTwoGrid (p : σ → ℕ) (hp : ∀ i, p i % 4 = 3) :
    Fintype.card (∀ i, Option (Fin 2 × Fin ((p i-1)/2))) = ∏ i, p i := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have := hp i
  omega

/-- The total number of rows across all active subsets is the grid volume. -/
theorem sum_card_atTwoSectors (p : σ → ℕ) (hp : ∀ i, p i % 4 = 3) :
    ∑ S : Finset σ, Fintype.card (∀ i : S, Fin 2 × Fin ((p i.val-1)/2)) = ∏ i, p i :=
  (sum_card_sectors (K := fun i => Fin 2 × Fin ((p i-1)/2))).trans (card_atTwoGrid p hp)

end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoEndpointTransport
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawFourierBasis_inl _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawMonomialBasis_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.binomialPresentation_root _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisInvMatrix_mul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisMatrix_mul_inv _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationEquiv_basis _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationHom_basis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sparse coordinate matrices at the original endpoint of the deformation -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial TensorProduct Module Matrix
open scoped BigOperators Kronecker

variable {A σ : Type*} [CommRing A]

private theorem quadraticTransportColumn {c d : A} (q : QuadraticAxis c ≃ₐ[A] QuadraticAxis d) :
    ∀ i : Fin 2, LinearMap.toMatrix (quadraticBasis c) (quadraticBasis d)
      q.toAlgHom.toLinearMap i 0 = (1 : Matrix (Fin 2) (Fin 2) A) i 0 := by
  intro i
  have he (x : A) : quadraticBasis x 0 = 1 := by simp [quadraticBasis_apply]
  rw [LinearMap.toMatrix_apply, AlgHom.toLinearMap_apply, he, map_one, ← he d,
    Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
  simp [eq_comm]

/-- A change between quadratic generators fixes the constant basis vector and
has a unit coefficient on the linear term. -/
theorem exists_quadraticTransportMatrix {c d : A} (q : QuadraticAxis c ≃ₐ[A] QuadraticAxis d) :
    ∃ x : A, ∃ y : Aˣ, LinearMap.toMatrix (quadraticBasis c) (quadraticBasis d)
      q.toAlgHom.toLinearMap = !![1,x;0,(y:A)] := by
  let M := LinearMap.toMatrix (quadraticBasis c) (quadraticBasis d) q.toAlgHom.toLinearMap
  let N := LinearMap.toMatrix (quadraticBasis d) (quadraticBasis c) q.symm.toAlgHom.toLinearMap
  have hNM : N * M = 1 := by
    rw [show N * M = _ from (LinearMap.toMatrix_comp _ _ _
      q.symm.toAlgHom.toLinearMap q.toAlgHom.toLinearMap).symm]
    have h : q.symm.toAlgHom.toLinearMap.comp q.toAlgHom.toLinearMap = LinearMap.id := by
      ext x
      exact q.symm_apply_apply x
    rw [h, LinearMap.toMatrix_id]
  have hN : N 1 0 = 0 := quadraticTransportColumn q.symm 1
  have hu : N 1 1 * M 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, hN] using congrArg (fun B => B 1 1) hNM
  let u : Aˣ := Units.mkOfMulEqOne (M 1 1) (N 1 1) (by rw [mul_comm]; exact hu)
  refine ⟨M 0 1, u, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact quadraticTransportColumn q 0
  · rfl
  · exact quadraticTransportColumn q 1
  · rfl

private theorem binomialTransportMatrix [Nontrivial A] {a b : A} {m : ℕ} (hm : 0 < m)
    (e : BinomialAxis m a ≃ₐ[A] BinomialAxis m b) (w : Aˣ)
    (hw : e (AdjoinRoot.root _) = algebraMap A _ (w : A) * AdjoinRoot.root _) :
    LinearMap.toMatrix (binomialBasis hm a) (binomialBasis hm b) e.toAlgHom.toLinearMap =
      diagonal (fun j : Fin m => (w : A)^j.val) := by
  ext i j
  rw [LinearMap.toMatrix_apply, AlgHom.toLinearMap_apply]
  change (binomialBasis hm b).repr (e (binomialBasis hm a j)) i = _
  rw [binomialBasis_apply, map_pow, hw, mul_pow, ← map_pow, ← binomialBasis_apply hm b j,
    ← Algebra.smul_def, map_smul, Basis.repr_self]
  by_cases h : i = j <;> simp_all [eq_comm]

variable [Fintype σ] [DecidableEq σ] [Nontrivial A]
variable {m : σ → ℕ} {c d a b : σ → A}

/-- In the full power basis, a coordinatewise algebra transport is the tensor
grid of the local changes in the two generators. -/
theorem blockCongr_toMatrix (hm : ∀ i, 0 < m i)
    (q : ∀ i, QuadraticAxis (c i) ≃ₐ[A] QuadraticAxis (d i))
    (e : ∀ i, BinomialAxis (m i) (a i) ≃ₐ[A] BinomialAxis (m i) (b i)) :
    LinearMap.toMatrix (blockBasis m hm c a) (blockBasis m hm d b)
      (blockCongr q e).toAlgHom.toLinearMap =
    gridTensor (fun i => LinearMap.toMatrix (quadraticBasis (c i)) (quadraticBasis (d i))
      (q i).toAlgHom.toLinearMap ⊗ₖ LinearMap.toMatrix (binomialBasis (hm i) (a i))
        (binomialBasis (hm i) (b i)) (e i).toAlgHom.toLinearMap) := by
  ext s t
  simp only [LinearMap.toMatrix_apply, AlgHom.toLinearMap_apply, AlgEquiv.coe_toAlgHom,
    blockBasis, Basis.piTensorProduct_apply, Basis.tensorProduct_apply', blockCongr_tprod_tmul,
    Basis.piTensorProduct_repr_tprod_apply, gridTensor, kroneckerMap_apply]
  apply Finset.prod_congr rfl
  intro i _
  rw [Basis.tensorProduct_repr_tmul_apply _ _ _ _ (s i).1 (s i).2, smul_eq_mul]
  apply mul_comm

theorem exists_transportGrid (hm : ∀ i, 0 < m i)
    (q : ∀ i, QuadraticAxis (c i) ≃ₐ[A] QuadraticAxis (d i))
    (e : ∀ i, BinomialAxis (m i) (a i) ≃ₐ[A] BinomialAxis (m i) (b i))
    (w : σ → Aˣ) (h : ∀ i, e i (AdjoinRoot.root _) =
        algebraMap A _ (w i : A) * AdjoinRoot.root _) :
    ∃ x y, LinearMap.toMatrix (blockBasis m hm c a) (blockBasis m hm d b)
      (blockCongr q e).toAlgHom.toLinearMap = transportGrid m x y w := by
  choose x y hq using fun i => exists_quadraticTransportMatrix (q i)
  refine ⟨x, y, ?_⟩
  rw [blockCongr_toMatrix]
  simp only [transportGrid, hq, binomialTransportMatrix _ _ _ (h _)]

omit [Nontrivial A] in
private theorem binomialTransport_symm_root {n : ℕ} {a b : A}
    (e : BinomialAxis n a ≃ₐ[A] BinomialAxis n b) (w : Aˣ)
    (h : e (AdjoinRoot.root _) = algebraMap A _ (w : A) * AdjoinRoot.root _) :
    e.symm (AdjoinRoot.root _) = algebraMap A _ (↑w⁻¹ : A) * AdjoinRoot.root _ := by
  apply e.injective
  rw [e.apply_symm_apply, map_mul, e.commutes, h, ← mul_assoc, ← map_mul]
  simp

omit [Fintype σ] [DecidableEq σ] [Nontrivial A] in
private theorem blockCongr_symm
    (q : ∀ i, QuadraticAxis (c i) ≃ₐ[A] QuadraticAxis (d i))
    (e : ∀ i, BinomialAxis (m i) (a i) ≃ₐ[A] BinomialAxis (m i) (b i)) :
    (blockCongr q e).symm = blockCongr (fun i => (q i).symm) (fun i => (e i).symm) := by
  rfl

/-- The same sparse grid description holds on inputs pulled back through the inverse transport. -/
theorem exists_transportGrid_symm (hm : ∀ i, 0 < m i)
    (q : ∀ i, QuadraticAxis (c i) ≃ₐ[A] QuadraticAxis (d i))
    (e : ∀ i, BinomialAxis (m i) (a i) ≃ₐ[A] BinomialAxis (m i) (b i))
    (w : σ → Aˣ) (h : ∀ i, e i (AdjoinRoot.root _) =
        algebraMap A _ (w i : A) * AdjoinRoot.root _) :
    ∃ x y, LinearMap.toMatrix (blockBasis m hm d b) (blockBasis m hm c a)
      (blockCongr q e).symm.toAlgHom.toLinearMap = transportGrid m x y (fun i => (w i)⁻¹) := by
  rw [blockCongr_symm]
  exact exists_transportGrid hm _ _ _ fun i => binomialTransport_symm_root (e i) (w i) (h i)

/-- At the near-one specialization the algebra isomorphism and its inverse both
act on power coordinates by sparse grids. The binomial scalings are reciprocal. -/
theorem exists_transportGridAtOne (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    (z : A) (ρ : σ → A) (β : σ → Aˣ)
    (hz : IsNilpotent z) (hwidth : ∀ i, IsUnit (m i : A))
    (hdisc : ∀ i, IsUnit (1 - 4 * ρ i)) :
    let c := fun i => ρ i * (1 + z)
    let b := fun i => 1 + ((β i : A) - 1) * (1 + z)
    ∃ (e : Block m c b ≃ₐ[A] Block m ρ (fun i => (β i : A)))
      (w : σ → Aˣ) (x : σ → A) (y : σ → Aˣ) (x' : σ → A) (y' : σ → Aˣ),
      LinearMap.toMatrix (blockBasis m hm c b) (blockBasis m hm ρ (fun i => (β i : A)))
        e.toAlgHom.toLinearMap = transportGrid m x y w ∧
      LinearMap.toMatrix (blockBasis m hm ρ (fun i => (β i : A))) (blockBasis m hm c b)
        e.symm.toAlgHom.toLinearMap = transportGrid m x' y' (fun i => (w i)⁻¹) := by
  dsimp only
  choose q _ using fun i => exists_quadraticAxisChangeAtOne z (ρ i) hz (hdisc i)
  choose w _ e he using fun i => binomialAxisAtOne z (β i) hz (m i) (hwidth i)
  obtain ⟨x, y, hf⟩ := exists_transportGrid hm q e w he
  obtain ⟨x', y', hi⟩ := exists_transportGrid_symm hm q e w he
  exact ⟨blockCongr q e, w, x, y, x', y', hf, hi⟩

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoTransportProduct
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplication under a change of specialized block coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Matrix

variable {R A σ : Type*} [CommRing R] [CommRing A] [Nontrivial A]
  [Fintype σ] [DecidableEq σ]

/-- To multiply in the target block, pull both inputs back through the coordinate
matrix of the inverse isomorphism, multiply in the source, and transport the output. -/
theorem transport_block_multiply (φ ψ : R[X] →+* A) (ρ β : σ → R)
    (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    (e : Block m (fun i => φ (C (ρ i) * X)) (fun i => φ (binomial (β i))) ≃ₐ[A]
      Block m (fun i => ψ (C (ρ i) * X)) (fun i => ψ (binomial (β i))))
    (x y : Address m → A) :
    let B := blockBasis m hm (fun i => φ (C (ρ i) * X)) (fun i => φ (binomial (β i)))
    let D := blockBasis m hm (fun i => ψ (C (ρ i) * X)) (fun i => ψ (binomial (β i)))
    let F := LinearMap.toMatrix B D e.toAlgHom.toLinearMap
    let G := LinearMap.toMatrix D B e.symm.toAlgHom.toLinearMap
    F *ᵥ multiply (fun a b k => φ (integralCoeff ρ β m a b k)) (G *ᵥ x) (G *ᵥ y) =
      multiply (fun a b k => ψ (integralCoeff ρ β m a b k)) x y := by
  intro B D F G
  obtain ⟨x, rfl⟩ := D.equivFun.surjective x
  obtain ⟨y, rfl⟩ := D.equivFun.surjective y
  have hg (u) : G *ᵥ D.equivFun u = B.equivFun (e.symm u) :=
    LinearMap.toMatrix_mulVec_repr D B e.symm.toAlgHom.toLinearMap u
  have hf (u) : F *ᵥ B.equivFun u = D.equivFun (e u) :=
    LinearMap.toMatrix_mulVec_repr B D e.toAlgHom.toLinearMap u
  rw [hg, hg, ← blockBasis_mul φ ρ β m hm (e.symm x) (e.symm y),
    hf, ← map_mul, e.apply_symm_apply, blockBasis_mul ψ ρ β m hm]

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoUniformHeight
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovery with a common jet height

In a family of blocks with different numbers of active axes, the same long jet can be
used for all the blocks whenever it dominates each block's recovery threshold.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

variable {R : Type*} [CommRing R]

/-- Recover the integral product at one using any sufficiently long jet at zero. -/
theorem recover_integral_multiply_of_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (r H : ℕ) (hr : 0 < r) (hH : 2 * r + 2 * Fintype.card σ ≤ H)
    (ρ β : σ → R) (m : σ → ℕ) (x y : (∀ i, Fin 2 × Fin (m i)) → Jet R r) (k) :
    let input := specialize (0 : R) H ∘ liftJet 1 r
    readAtOne H r (multiply (fun a b c => specialize 0 H (integralCoeff ρ β m a b c))
        (input ∘ x) (input ∘ y) k) =
      multiply (fun a b c => specialize 1 r (integralCoeff ρ β m a b c)) x y k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hH
  rw [Nat.add_assoc]
  exact
    recover_multiply r (2 * Fintype.card σ + d) hr (integralCoeff ρ β m)
      (fun a b c => (natDegree_integralCoeff ρ β m a b c).trans (Nat.le_add_right ..)) x y k

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoBlockProduct
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.DyadicPrimeAxis.outputBasis_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawFourierBasis_inl _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawMonomialBasis_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.binomialPresentation_root _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisInvMatrix_mul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisMatrix_mul_inv _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationEquiv_basis _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationHom_basis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The integral block product in undeformed coordinates

At the endpoint one, a sparse transport identifies the undeformed block with its
deformation over the short jet. At zero the Fourier nodes give independent products
in a common long jet. The same input transform is applied to both factors.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix Polynomial

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

private theorem transport_product_of_parameters {A : Type*} [CommRing A] [Nontrivial A]
    (φ ψ : R[X] →+* A) (ρ β : σ → R) (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    {c b c' b' : σ → A}
    (hc : (fun i => φ (C (ρ i) * X)) = c) (hb : (fun i => φ (binomial (β i))) = b)
    (hc' : (fun i => ψ (C (ρ i) * X)) = c') (hb' : (fun i => ψ (binomial (β i))) = b')
    (e : Block m c b ≃ₐ[A] Block m c' b') (x y : Address m → A) :
    let B := blockBasis m hm c b
    let D := blockBasis m hm c' b'
    let G := LinearMap.toMatrix D B e.symm.toAlgHom.toLinearMap
    LinearMap.toMatrix B D e.toAlgHom.toLinearMap *ᵥ multiply
      (fun i j k => φ (integralCoeff ρ β m i j k)) (G *ᵥ x) (G *ᵥ y) =
      multiply (fun i j k => ψ (integralCoeff ρ β m i j k)) x y := by
  subst c b c' b'
  exact transport_block_multiply φ ψ ρ β m hm e x y

private theorem exists_shortTransport_product (r : ℕ) [Nontrivial (Jet R r)]
    (ρ : σ → R) (β : σ → Rˣ) (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    (hwidth : ∀ i, IsUnit (m i : Jet R r))
    (hdisc : ∀ i, IsUnit (1 - 4 * algebraMap R (Jet R r) (ρ i))) :
    ∃ (w : σ → (Jet R r)ˣ) (a : σ → Jet R r) (b : σ → (Jet R r)ˣ)
      (a' : σ → Jet R r) (b' : σ → (Jet R r)ˣ), ∀ x y,
      let G := transportGrid m a' b' (fun i => (w i)⁻¹)
      transportGrid m a b w *ᵥ multiply (fun i j k =>
        specialize 1 r (integralCoeff ρ (fun i => (β i:R)) m i j k)) (G *ᵥ x) (G *ᵥ y) =
        multiply (fun i j k => algebraMap R (Jet R r)
          ((integralCoeff ρ (fun i => (β i:R)) m i j k).eval 1)) x y := by
  let g := algebraMap R (Jet R r)
  let z : Jet R r := AdjoinRoot.root (X ^ r)
  let φ := (specialize (1 : R) r).toRingHom
  let ψ := g.comp (evalRingHom (1 : R))
  let β' (i : σ) : (Jet R r)ˣ := Units.map g (β i)
  have hx : φ X = 1 + z := by
    change aeval _ (taylor 1 X) = _
    simp [taylor_X, z, add_comm]
  have hc (x : R) : φ (C x) = g x := (specialize (1 : R) r).commutes x
  have hq (i : σ) : φ (C (ρ i) * X) = g (ρ i) * (1 + z) := by rw [map_mul, hc, hx]
  have hb (i : σ) : φ (binomial (β i : R)) = 1 + ((β' i : Jet R r) - 1) * (1 + z) := by
    simp [binomial, hx, hc, β']
  have hq' (i : σ) : ψ (C (ρ i) * X) = g (ρ i) := by simp [ψ]
  have hb' (i : σ) : ψ (binomial (β i : R)) = (β' i : Jet R r) := by simp [ψ, binomial, β']
  obtain ⟨e, w, a, b, a', b', he, he'⟩ := exists_transportGridAtOne m hm z
    (fun i => g (ρ i)) β' (jetParameter_nilpotent R r) hwidth hdisc
  refine ⟨w, a, b, a', b', fun x y => ?_⟩
  have h := transport_product_of_parameters φ ψ ρ (fun i => (β i:R)) m hm
    (funext hq) (funext hb) (funext hq') (funext hb') e x y
  dsimp only at h
  rw [he, he'] at h
  exact h

/-- For each subset of at most `d` active axes the common height `2*r+2*d`
suffices for the full product. The right hand side uses the original structure
constants evaluated at one in the coefficient ring and then included as constants
in the short jet. Every split quadratic has two nodes separated by a unit. -/
theorem exists_blockProductTransforms (r d : ℕ) (hr : 0 < r) [Nontrivial (Jet R r)]
    (hd : Fintype.card σ ≤ d)
    (ρ : σ → R) (β : σ → Rˣ) (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    (hs : ∀ i, IsUnit (m i : Jet R r))
    (hdisc : ∀ i, IsUnit (1 - 4 * algebraMap R (Jet R r) (ρ i)))
    (ζ : σ → (Jet R (2*r+2*d))ˣ) (hζ : ∀ i, (ζ i)^(m i) = 1)
    (hwidth : ∀ i, IsUnit (m i : Jet R (2*r+2*d)))
    (hsep : ∀ i, Pairwise fun j k : Fin (m i) =>
      IsUnit ((ζ i : Jet R (2*r+2*d))^j.val - (ζ i : Jet R (2*r+2*d))^k.val)) :
    ∃ T : BlockProductTransforms R σ r (2*r+2*d),
      (∀ i, Pairwise fun j k => IsUnit (T.quadraticNodes i j - T.quadraticNodes i k)) ∧
      ∀ x y, T.output m ζ (T.input m ζ x * T.input m ζ y) =
        multiply (fun i j k => algebraMap R (Jet R r)
          ((integralCoeff ρ (fun i => (β i:R)) m i j k).eval 1)) x y := by
  let H := 2*r+2*d
  let β₀ (i : σ) := (β i : R)
  obtain ⟨w, a, b, a', b', ht⟩ := exists_shortTransport_product r ρ β m hm hs hdisc
  obtain ⟨u, v, hu, hv, hdu, hdv⟩ := exists_scaledNodes_atZero H ρ β₀ m hwidth ζ hζ hsep
  refine ⟨⟨w, a, b, a', b', u, v⟩, hdu, fun x y => ?_⟩
  let G := transportGrid m a' b' (fun i => (w i)⁻¹)
  let lift := specialize (0:R) H ∘ liftJet 1 r
  let nodes (i : σ) := scaledNodes (m i) (v i) (ζ i)
  change transportGrid m a b w *ᵥ (readAtOne H r ∘ (interpolationGrid m u nodes *ᵥ
    ((evaluationGrid m u nodes *ᵥ (lift ∘ (G *ᵥ x))) * (evaluationGrid m u nodes *ᵥ (lift ∘ (G *ᵥ y)))))) = _
  rw [interpolate_pointwise (specialize 0 H).toRingHom ρ β₀ m u nodes hu hv hdu hdv]
  have hrec := funext (recover_integral_multiply_of_le r H hr (by dsimp [H]; omega)
    ρ β₀ m (G *ᵥ x) (G *ᵥ y))
  exact (congrArg ((transportGrid m a b w).mulVec) hrec).trans (ht x y)

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformation
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.Dyadic.inverse_scale _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.Dyadic.scaleLinear_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.Dyadic.scale_inverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-parameter deformation of binomial blocks

The dyadic denominator-avoidance branch has one binomial per active axis.
A product of two basis monomials can wrap at most once on each axis.
Consequently a jet of length `2*r + card σ` recovers the product at one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.Dyadic

open Polynomial Matrix
open scoped BigOperators

variable {R A σ : Type*} [CommRing R] [CommRing A]

theorem map_axisCoeff (φ : R →+* A) (β : R) {m : ℕ} (a b k : Fin m) :
    φ (axisCoeff β a b k) = axisCoeff (φ β) a b k := by
  simp only [axisCoeff, apply_ite φ, map_zero, map_one]

/-- A general binomial quotient specializes the deformed one. -/
theorem axisCoeff_normal_form (β y : R) {m : ℕ} (hy : y ^ m = β) (a b : Fin m) :
    ∑ k, axisCoeff β a b k * y ^ k.val = y ^ a.val * y ^ b.val := by
  let φ := evalRingHom (1 : R)
  have he : φ (binomial β) = β := by simp [φ, binomial]
  have h := binomial_normal_form φ β y (hy.trans he.symm) a b
  simpa only [binomialCoeff, apply_ite φ, map_one, map_zero, he, axisCoeff] using h

theorem map_coeff [Fintype σ] (φ : R →+* A) (β : σ → R) (m : σ → ℕ) (a b k : Address m) :
    φ (coeff β m a b k) = coeff (φ ∘ β) m a b k := by
  simp only [coeff, map_prod, map_axisCoeff, Function.comp_apply]

/-- One affine factor per wrap bounds the degree of the common-parameter structure constants. -/
theorem natDegree_coeff [Fintype σ] (β : σ → R) (m : σ → ℕ) (a b k : Address m) :
    (coeff (binomial ∘ β) m a b k).natDegree ≤ Fintype.card σ := by
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : σ, 1 := Finset.sum_le_sum fun i _ => natDegree_binomialCoeff (β i) ..
    _ = _ := by simp

variable [Fintype σ] [DecidableEq σ]

/-- Read the product at one after a single common lift, multiplication at zero, and recovery. -/
theorem recover (r : ℕ) (hr : 0 < r) (β : σ → R) (m : σ → ℕ) (x y : Address m → Jet R r) :
    let H := 2*r + Fintype.card σ
    let input := specialize (0 : R) H ∘ liftJet 1 r
    readAtOne H r ∘ multiply (coeff (fun i => specialize 0 H (binomial (β i))) m)
        (input ∘ x) (input ∘ y) =
      multiply (coeff (fun i => specialize 1 r (binomial (β i))) m) x y := by
  dsimp only
  funext k
  have hmap (t : R) (n : ℕ) (a b k : Address m) :
      specialize t n (coeff (binomial ∘ β) m a b k) =
        coeff (fun i => specialize t n (binomial (β i))) m a b k :=
    map_coeff (specialize t n).toRingHom ..
  simpa only [hmap, Function.comp_apply] using
    recover_multiply r (Fintype.card σ) hr (coeff (binomial ∘ β) m) (natDegree_coeff β m) x y k

theorem interpolation_evaluation (m : σ → ℕ) (v : ∀ i, Fin (m i) → R)
    (hd : ∀ i, Pairwise fun j k => IsUnit (v i j - v i k)) :
    interpolation m v * evaluation m v = 1 := by
  have hdet i : IsUnit (vandermonde (v i)).det := by
    rw [det_vandermonde, IsUnit.prod_univ_iff]
    intro j
    exact IsUnit.prod_iff.mpr fun _ hk => hd i (Finset.mem_Ioi.mp hk).ne'
  simp only [interpolation, evaluation, ← gridTensor_mul, nonsing_inv_mul _ (hdet _),
    gridTensor_one]

/-- Evaluation sends a product in the binomial block to pointwise multiplication. -/
theorem evaluation_multiply (β : σ → R) (m : σ → ℕ) (v : ∀ i, Fin (m i) → R)
    (hv : ∀ i j, v i j ^ m i = β i) (x y : Address m → R) :
    evaluation m v *ᵥ multiply (coeff β m) x y =
      (evaluation m v *ᵥ x) * (evaluation m v *ᵥ y) := by
  let E := evaluation m v
  have hE (s a b : Address m) : ∑ k, coeff β m a b k * E s k = E s a * E s b := by
    simp only [coeff, E, evaluation, gridTensor, vandermonde_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i k => axisCoeff (β i) (a i) (b i) k * v i (s i) ^ k.val)]
    exact Finset.prod_congr rfl fun i _ => axisCoeff_normal_form _ _ (hv i _) _ _
  funext s
  change (∑ k, E s k * (∑ a, ∑ b, x a * y b * coeff β m a b k)) =
    (∑ a, E s a * x a) * ∑ b, E s b * y b
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ k, (x a * y b) * (coeff β m a b k * E s k) := by
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by rw [← Finset.mul_sum, hE]; ring

end Deformation.Dyadic

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformationTransport
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Diagonal transport at the two binomial deformation endpoints

Sending each generator to a scalar multiple of the original generator scales each
basis monomial by one fixed unit, independent of the inputs. This describes the
endpoint changes directly on the arrays used by the circuit.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.Dyadic

open Polynomial Matrix
open scoped BigOperators

variable {R σ : Type*} [CommRing R]

private theorem axisCoeff_scale {m : ℕ} (β w : R) (a b k : Fin m) :
    w ^ k.val * axisCoeff (β * w^m) a b k =
      axisCoeff β a b k * (w ^ a.val * w ^ b.val) := by
  by_cases he : k.val = (a.val + b.val) % m
  · by_cases hwrap : a.val+b.val < m
    · simp [axisCoeff, he, hwrap, Nat.mod_eq_of_lt, pow_add]
    · have ha := a.isLt
      have hb := b.isLt
      have hw : (a.val+b.val) % m + m = a.val+b.val := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [axisCoeff, he, ↓reduceIte, ite_eq_right hwrap, ← pow_add]
      calc
        _ = β * w ^ ((a.val+b.val)%m+m) := by rw [pow_add]; ring
        _ = _ := by rw [hw]
  · simp [axisCoeff, he]

variable [Fintype σ]

variable [DecidableEq σ]

/-- The diagonal generator change intertwines the two wrapped products in coordinates. -/
theorem scale_multiply (m : σ → ℕ) (w : σ → Rˣ) (β β' : σ → R)
    (hw : ∀ i, β i * (w i : R) ^ m i = β' i) (x y : Address m → R) :
    scale m w (multiply (coeff β' m) x y) =
      multiply (coeff β m) (scale m w x) (scale m w y) := by
  have hs (a b k : Address m) :
      (∏ i, (w i : R) ^ (k i).val) * coeff β' m a b k =
        coeff β m a b k * ((∏ i, (w i : R) ^ (a i).val) * ∏ i, (w i : R) ^ (b i).val) := by
    simp only [coeff, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hw i ▸ axisCoeff_scale _ _ (a i) (b i) (k i)
  funext k
  simp only [scale, multiply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = (x a * y b) * ((∏ i, (w i : R) ^ (k i).val) * coeff β' m a b k) := by ring
    _ = _ := by rw [hs]; ring

omit [Fintype σ] [DecidableEq σ] in
/-- The lifted roots at zero and at one define unit scalings of the generators. -/
theorem exists_endpoint_scales (r H : ℕ) (m : σ → ℕ) (β : σ → Rˣ)
    (hm : ∀ i, IsUnit (m i : R)) :
    ∃ (v : σ → (Jet R H)ˣ) (u : σ → (Jet R r)ˣ),
      (∀ i, (v i : Jet R H) ^ m i = specialize 0 H (binomial (β i : R))) ∧
      (∀ i, algebraMap R (Jet R r) (β i : R) * (u i : Jet R r) ^ m i =
        specialize 1 r (binomial (β i : R))) := by
  let z (n : ℕ) : Jet R n := AdjoinRoot.root ((X : R[X]) ^ n)
  have hx (a : R) (n : ℕ) : specialize a n X = algebraMap R _ a + z n := by
    change aeval _ (taylor a X) = _
    simp [z, add_comm]
  have he (a : R) (n : ℕ) (i : σ) :
      specialize a n (binomial (β i : R)) =
        1 + (algebraMap R _ (β i : R) - 1) * (algebraMap R _ a + z n) := by
    simp only [binomial, map_add, map_mul, map_one, hx]
    rw [show specialize a n (C ((β i : R)-1)) = _ from (specialize a n).commutes _,
      map_sub, map_one]
  let g (n : ℕ) := algebraMap R (Jet R n)
  choose v _ hv using fun i => binomialScalingAtZero (z H) (g H (β i : R))
    (jetParameter_nilpotent R H) (m i) (by simpa [g] using (hm i).map (g H))
  choose u _ hu using fun i => binomialScalingAtOne (z r) (Units.map (g r) (β i))
    (jetParameter_nilpotent R r) (m i) (by simpa [g] using (hm i).map (g r))
  refine ⟨v, u, fun i => ?_, fun i => ?_⟩
  · simpa only [he, map_zero, zero_add] using hv i
  · rw [he, map_one]
    exact hu i

end Deformation.Dyadic

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformationProduct
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Split multiplication for the dyadic protected cover

Both operands undergo the same diagonal change at one, Taylor lift,
diagonal change at zero, and tensor Fourier transform. All transform
entries and inverse transform entries come from the base coefficient ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.Dyadic

open Polynomial Matrix
open scoped BigOperators

variable {R σ : Type*} [CommRing R] [Fintype σ]

variable [DecidableEq σ]

private theorem interpolate_base {A : Type*} [CommRing A] (φ : R →+* A) (m : σ → ℕ)
    (ζ : ∀ i, Fin (m i) → R) (hζ : ∀ i j, ζ i j ^ m i = 1)
    (hd : ∀ i, Pairwise fun j k => IsUnit (ζ i j - ζ i k)) (x y : Address m → A) :
    (interpolation m ζ).map φ *ᵥ
      (((evaluation m ζ).map φ *ᵥ x) * ((evaluation m ζ).map φ *ᵥ y)) =
        multiply (coeff (fun _ => 1) m) x y := by
  have he : (evaluation m ζ).map φ = evaluation m (fun i j => φ (ζ i j)) := by
    ext
    simp [evaluation, gridTensor, vandermonde_apply]
  have hinv : (interpolation m ζ).map φ * (evaluation m ζ).map φ = 1 := by
    change φ.mapMatrix _ * φ.mapMatrix _ = _
    rw [← map_mul, interpolation_evaluation m ζ hd, map_one]
  rw [he] at hinv ⊢
  rw [← evaluation_multiply (fun _ => 1) m _ (fun i j => by rw [← map_pow, hζ, map_one]),
    mulVec_mulVec, hinv, one_mulVec]

/-- Dyadic block multiplication at jet length `r` reduces to one pointwise
product per active address at length `2*r + card σ`. The surrounding maps
are built from the base-ring Fourier matrices, fixed jet scalings, and shifts. -/
theorem split_product (r : ℕ) (hr : 0 < r) (m : σ → ℕ) (β : σ → Rˣ)
    (hm : ∀ i, IsUnit (m i : R)) (ζ : ∀ i, Fin (m i) → R)
    (hζ : ∀ i j, ζ i j ^ m i = 1) (hd : ∀ i, Pairwise fun j k => IsUnit (ζ i j - ζ i k)) :
    let H := 2*r + Fintype.card σ
    ∃ (u : σ → (Jet R r)ˣ) (v : σ → (Jet R H)ˣ),
      ∀ x y : Address m → Jet R r,
        transformOutput m u v ζ (transformInput m u v ζ x * transformInput m u v ζ y) =
          multiply (coeff (fun i => algebraMap R (Jet R r) (β i : R)) m) x y := by
  let H := 2*r + Fintype.card σ
  let βR (i : σ) : R := β i
  let B (i : σ) := algebraMap R (Jet R r) (βR i)
  let B0 (i : σ) := specialize 0 H (binomial (βR i))
  let B1 (i : σ) := specialize 1 r (binomial (βR i))
  let L := specialize (0 : R) H ∘ liftJet 1 r
  obtain ⟨v,u,hv,hu⟩ := exists_endpoint_scales r H m β hm
  refine ⟨u,v,fun x y => ?_⟩
  let x' := scale m (fun i => (u i)⁻¹) x
  let y' := scale m (fun i => (u i)⁻¹) y
  let E := (evaluation m ζ).map (algebraMap R (Jet R H))
  let I := (interpolation m ζ).map (algebraMap R (Jet R H))
  change scale m u (readAtOne H r ∘ scale m (fun i => (v i)⁻¹)
      (I *ᵥ ((E *ᵥ scale m v (L ∘ x')) * (E *ᵥ scale m v (L ∘ y'))))) =
    multiply (coeff B m) x y
  have hp := interpolate_base (algebraMap R (Jet R H)) m ζ hζ hd
    (scale m v (L ∘ x')) (scale m v (L ∘ y'))
  have h0 := scale_multiply m v (fun _ => 1) B0 (fun i => (one_mul _).trans (hv i))
    (L ∘ x') (L ∘ y')
  have h1 := scale_multiply m u B B1 hu x' y'
  rw [hp, ← h0, inverse_scale, recover r hr βR m x' y', h1]
  simp [x', y']

end Deformation.Dyadic

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TaylorShiftPolynomial
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficient recursion for denominator-free Taylor shifts

Write a polynomial of length `2n` as a low half plus a high half times `X^n`.
After translating the variable, the multiplier is `(X + C a)^n`, whose product
with the shifted high half is one ordinary open convolution over the base ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped Classical

variable {R : Type*} [CommRing R]

theorem vectorPolynomial_eq_ofFn {n : ℕ} (x : Fin n → R) : vectorPolynomial x = ofFn n x :=
  (ofFn_eq_sum_monomial x).symm

theorem vectorPolynomial_pad {n m : ℕ} (hnm : n ≤ m) (x : Fin n → R) :
    vectorPolynomial (taylorPad (m := m) x) = vectorPolynomial x := by
  simp only [vectorPolynomial_eq_ofFn]
  ext k
  by_cases hk : k < n
  · rw [ofFn_coeff_eq_val_of_lt _ (hk.trans_le hnm), ofFn_coeff_eq_val_of_lt _ hk,
      taylorPad, dite_eq_left hk]
  · rw [ofFn_coeff_eq_zero_of_ge x (Nat.le_of_not_gt hk)]
    by_cases hkm : k < m
    · rw [ofFn_coeff_eq_val_of_lt _ hkm, taylorPad, dite_eq_right hk]
    · exact ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hkm)

theorem shiftedCoefficient_pad (a : R) {n m : ℕ} (hnm : n ≤ m) (x : Fin n → R) (k : ℕ) :
    shiftedCoefficient a (taylorPad (m := m) x) k = shiftedCoefficient a x k := by
  simp only [shiftedCoefficient, vectorPolynomial_pad hnm]

theorem shiftedCoefficient_one (a : R) (x : Fin 1 → R) (k : Fin 1) :
    shiftedCoefficient a x k.val = x k := by
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  simp [shiftedCoefficient, vectorPolynomial]

/-- Translating the variable preserves the degree bound, including the empty vector. -/
theorem shiftedCoefficient_eq_zero_of_ge (a : R) {n : ℕ} (x : Fin n → R) {k : ℕ}
    (hk : n ≤ k) : shiftedCoefficient a x k = 0 := by
  change (taylor a (vectorPolynomial x)).coeff k = 0
  apply coeff_eq_zero_of_degree_lt
  rw [degree_taylor, vectorPolynomial_eq_ofFn]
  exact (ofFn_degree_lt x).trans_le (by exact_mod_cast hk)

theorem vectorPolynomial_split {n : ℕ} (x : Fin (n+n) → R) :
    vectorPolynomial x = vectorPolynomial (fun j => x (Fin.castAdd n j)) +
      vectorPolynomial (fun j => x (Fin.natAdd n j)) * X ^ n := by
  unfold vectorPolynomial
  rw [Fin.sum_univ_add, Finset.sum_mul]
  simp only [Fin.val_castAdd, Fin.val_natAdd, monomial_mul_X_pow, Nat.add_comm n]

private theorem pad_shiftedCoefficient (a : R) {n m : ℕ} (x : Fin n → R) (k : Fin m) :
    taylorPad (fun i : Fin n => shiftedCoefficient a x i.val) k = shiftedCoefficient a x k.val := by
  unfold taylorPad
  split
  · rfl
  · exact (shiftedCoefficient_eq_zero_of_ge a x (by omega)).symm

private theorem ofFn_taylorPad (a : R) {n : ℕ} (x : Fin n → R) :
    ofFn (n+1) (taylorPad (fun i : Fin n => shiftedCoefficient a x i.val)) =
      (vectorPolynomial x).comp (X + C a) := by
  ext k
  by_cases hk : k < n+1
  · rw [ofFn_coeff_eq_val_of_lt _ hk, pad_shiftedCoefficient]
    rfl
  · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hk)]
    exact (shiftedCoefficient_eq_zero_of_ge a x (by omega)).symm

private theorem ofFn_taylorPower (a : R) (n : ℕ) :
    ofFn (n+1) (fun i => ((X + C a)^n).coeff i.val) = (X + C a)^n := by
  have hdeg : ((X + C a)^n).natDegree < n + 1 := by
    nontriviality R
    rw [natDegree_pow_X_add_C]
    omega
  exact ofFn_comp_toFn_eq_id_of_natDegree_lt hdeg

/-- Splitting a length-`2n` Taylor shift into two length-`n` shifts and
one open convolution by a fixed vector. -/
theorem shiftedCoefficient_split (a : R) {n : ℕ} (x : Fin (n+n) → R) (k : Fin (n+n)) :
    shiftedCoefficient a x k.val =
      taylorPad (fun i : Fin n => shiftedCoefficient a (fun j => x (Fin.castAdd n j)) i.val) k +
      openConv R (n+1)
        (taylorPad (fun i : Fin n => shiftedCoefficient a (fun j => x (Fin.natAdd n j)) i.val))
        (fun i => ((X + C a)^n).coeff i.val) ⟨k.val, by omega⟩ := by
  rw [← ofFn_mul_coeff_openConv, ofFn_taylorPad, ofFn_taylorPower, pad_shiftedCoefficient]
  simp only [shiftedCoefficient, vectorPolynomial_split x, add_comp, mul_X_pow_comp, coeff_add]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_TaylorShiftCircuit
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.openConvBilinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Denominator-free Taylor shifts with a recursive convolution budget

For a block of length `2m` the two halves can be translated independently.
A single convolution with the fixed coefficient vector of `(X+C a)^m`
recovers the shifted high half before the two contributions are added.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

variable {R : Type*} [CommRing R]

private theorem padCircuit_eval {n m : ℕ} (x : Fin n → R) :
    (padCircuit n m).eval x = taylorPad x := by
  funext i
  by_cases h : i.val < n <;> simp [taylorPad, padCircuit, Circuit.eval, Readout.eval, h]

private theorem shift_double {n : ℕ} {a : R} {C : ℝ} (h : ShiftAtCost a n C) :
    ShiftAtCost a (n+n) (2*C + integralConvolutionCost (n+1) + 2*n) := by
  obtain ⟨s, p, hs, hp⟩ := h
  let lo := p.rewire (fun i => (1, Fin.castAdd n i)) (fun k => (1, k))
  let hi := p.rewire (fun i => (1, Fin.natAdd n i)) (fun k => (1, k))
  have hlo (x : Fin (n+n) → R) :
      lo.eval x = fun k => shiftedCoefficient a (fun i => x (Fin.castAdd n i)) k.val := by
    funext k
    simp [lo, Circuit.eval_rewire, hp]
  have hhi (x : Fin (n+n) → R) :
      hi.eval x = fun k => shiftedCoefficient a (fun i => x (Fin.natAdd n i)) k.val := by
    funext k
    simp [hi, Circuit.eval_rewire, hp]
  obtain ⟨t, ht, low, hlow⟩ := circuit_comp lo (padCircuit n (n+n))
  obtain ⟨u, hu, high, hhigh⟩ := circuit_comp hi (padCircuit n (n+1))
  let y (i : Fin (n+1)) := ((Polynomial.X + Polynomial.C a)^n).coeff i.val
  obtain ⟨v, hv, mul, hmul⟩ := exists_fixed_convolution_circuit (n+1) y
  let coefficient (k : Fin (n+n)) : Fin (2*(n+1)-1) := ⟨k.val, by have := k.isLt; omega⟩
  obtain ⟨w, hw, product, hprod⟩ := circuit_comp high (restrictOutputs mul coefficient)
  obtain ⟨b, hb, out, hout⟩ := circuit_sumPair (Fin (n+n)) (Fin (n+n)) (1 : R) 1 low product
  refine ⟨b, out, ?_, ?_⟩
  · simp only [Fintype.card_fin] at hb
    have H : b ≤ 2*s + integralConvolutionCost (n+1) + 2*n := by omega
    have := (Nat.cast_le (α := ℝ)).2 H
    push_cast at this
    linarith
  · intro x k
    rw [shiftedCoefficient_split a x k, hout, hlow, hprod, padCircuit_eval, hlo]
    change 1 * _ + 1 * mul.eval (high.eval x) (coefficient k) = _
    rw [hmul, hhigh, padCircuit_eval, hhi]
    simp [y, coefficient]

private theorem shift_power_two (a : R) (k : ℕ) (A : ℝ) (hA : 0 ≤ A)
    (hD : ∀ j : ℕ, 0 < j → j ≤ 2^k → (integralConvolutionCost j : ℝ) ≤ A*j) :
    ShiftAtCost a (2^k) ((k : ℝ) * (2:ℝ)^k * (A+1)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact ⟨0, padCircuit 1 1, by simp, fun x k => by
      rw [padCircuit_eval, shiftedCoefficient_one a x k]
      fin_cases k
      simp [taylorPad]⟩
  | succ k ih =>
    let m := 2^k
    have hm : 0 < m := pow_pos (by decide) _
    have he : 2^(k+1) = m+m := by simp [m, pow_succ, mul_two]
    have hhalf := ih fun j hj hj' => hD j hj (hj'.trans (by rw [he]; omega))
    obtain ⟨s, p, hs, hp⟩ := shift_double hhalf
    rw [he]
    refine ⟨s, p, hs.trans ?_, hp⟩
    have hc := hD (m+1) (by omega) (by rw [he]; omega)
    have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
    have hAm : A ≤ A*(m:ℝ) := le_mul_of_one_le_right hA hm'
    change 2 * ((k:ℝ) * (2:ℝ)^k * (A+1)) + integralConvolutionCost (m+1) + 2*(m:ℝ) ≤ _
    push_cast at hc ⊢
    have hcast : (m:ℝ) = (2:ℝ)^k := by simp [m]
    rw [← hcast, pow_succ, ← hcast]
    nlinarith

/-- Over every commutative ring, the full Taylor shift uses at most
`2 n ⌈log₂ n⌉ (A+1)` gates when all integral convolution costs up to
length `2n` are bounded by `A` per coefficient. -/
theorem exists_taylor_shift_circuit (n : ℕ) (hn : 0 < n) (a : R) {A : ℝ} (hA : 0 ≤ A)
    (hD : ∀ j : ℕ, 0 < j → j ≤ 2*n → (integralConvolutionCost j : ℝ) ≤ A*j) :
    ∃ (s : ℕ) (p : Circuit R (Fin n) (Fin n) s),
      (s : ℝ) ≤ (Nat.clog 2 n : ℝ)*(2*n)*(A+1) ∧
      ∀ x k, p.eval x k = shiftedCoefficient a x k.val := by
  let k := Nat.clog 2 n
  let m := 2^k
  have hnm : n ≤ m := Nat.le_pow_clog (by decide) n
  have hmn : m ≤ 2*n := by
    by_cases h : n ≤ 1
    · simp [m, k, Nat.clog_of_right_le_one h, show n = 1 by omega]
    · have H := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < n)
      have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
      change 2^k ≤ 2*n
      calc
        2^k = 2^((k-1)+1) := by rw [Nat.sub_add_cancel hk]
        _ = 2^(k-1)*2 := pow_succ _ _
        _ ≤ 2*n := by change 2^(k-1) < n at H; omega
  obtain ⟨s, p, hs, hp⟩ := shift_power_two a k A hA (fun j hj hjm => hD j hj (hjm.trans hmn))
  obtain ⟨t, ht, out, hout⟩ := circuit_comp (padCircuit n m) (restrictOutputs p (Fin.castLE hnm))
  refine ⟨t, out, ?_, ?_⟩
  · have hm : (2:ℝ)^k ≤ 2*(n:ℝ) := by exact_mod_cast hmn
    have ht' : (t:ℝ) ≤ (s:ℝ) := by exact_mod_cast (show t ≤ s by simpa using ht)
    exact ht'.trans (hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
      (Nat.cast_nonneg k)) (by linarith)))
  · intro x j
    rw [hout, padCircuit_eval]
    change p.eval (taylorPad x) _ = _
    rw [hp, shiftedCoefficient_pad a hnm]
    rfl

/-- Shift all coefficient coordinates of a length-`h` jet. The circuit
performs one denominator-free shift on each of the `e` coordinates. -/
theorem exists_coordinate_taylor_shift_circuit (e h : ℕ) (hh : 0 < h) (a : R) {A : ℝ}
    (hA : 0 ≤ A)
    (hD : ∀ j : ℕ, 0 < j → j ≤ 2*h → (integralConvolutionCost j : ℝ) ≤ A*j) :
    ∃ (t : ℕ) (q : Circuit R (Fin h × Fin e) (Fin h × Fin e) t),
      (t : ℝ) ≤ 2*e*h*(1+Real.logb 2 h)*(1+A) ∧ ∀ x i k,
        q.eval x (k, i) = shiftedCoefficient a (fun j => x (j, i)) k.val := by
  obtain ⟨s, p, hs, hp⟩ := exists_taylor_shift_circuit h hh a hA hD
  obtain ⟨t, ht, z, hz⟩ := circuit_family (fun _ : Fin e => p)
  let q := z.rewire (fun j => (1, (j.2, j.1)))
    (fun j : Fin h × Fin e => (1, ⟨j.2, j.1⟩))
  refine ⟨t, q, ?_, ?_⟩
  · have hcost : t ≤ e*s := by simpa using ht
    have hlog : 0 ≤ Real.logb 2 h :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hh)
    have hceil : (Nat.clog 2 h : ℝ) ≤ 1 + Real.logb 2 h := by
      rw [← Real.natCeil_logb_natCast]
      simpa only [Nat.cast_ofNat, add_comm] using (Nat.ceil_lt_add_one hlog).le
    calc
      (t : ℝ) ≤ (e : ℝ)*s := by exact_mod_cast hcost
      _ ≤ e*((Nat.clog 2 h : ℝ)*(2*h)*(A+1)) := by gcongr
      _ ≤ e*((1+Real.logb 2 h)*(2*h)*(A+1)) := by gcongr
      _ = _ := by ring
  · intro x i k
    simp [q, Circuit.eval_rewire, hz, hp, Function.comp_def]

/-- The denominator-free Taylor shift estimate used on each list of the
integral descent, with the recursive envelope at any cutoff at least `2h`. -/
theorem exists_taylor_shift_envelope {e h cutoff : ℕ} (hh : 0 < h) (hc : 2*h ≤ cutoff) (a : R) :
    ∃ (t : ℕ) (q : Circuit R (Fin h × Fin e) (Fin h × Fin e) t),
      (t : ℝ) ≤ 4*e*h*(1+Real.logb 2 h)*convolutionEnvelope cutoff ∧ ∀ x i k,
        q.eval x (k, i) = shiftedCoefficient a (fun j => x (j, i)) k.val := by
  have he := convolutionEnvelope_one_le (show 0 < cutoff by omega)
  have hD (j : ℕ) (hj : 0 < j) (hjs : j ≤ 2*h) :
      (integralConvolutionCost j : ℝ) ≤ convolutionEnvelope cutoff * j :=
    (div_le_iff₀ (show 0 < (j : ℝ) by exact_mod_cast hj)).mp
      (convolutionRate_le_envelope hj (hjs.trans hc))
  obtain ⟨t, q, ht, hq⟩ := exists_coordinate_taylor_shift_circuit e h hh a
    (zero_le_one.trans he) hD
  refine ⟨t, q, ht.trans ?_, hq⟩
  have hl : 0 ≤ Real.logb 2 h := Real.logb_nonneg (by norm_num) (by exact_mod_cast hh)
  calc
    _ ≤ 2*e*h*(1+Real.logb 2 h)*(2*convolutionEnvelope cutoff) := by
      gcongr
      linarith
    _ = _ := by ring

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformationTaylor
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinate circuits for the Taylor stages of jet deformation

An integer translation commutes with every additive coordinate decoder. Applying
the denominator-free Taylor circuit to each of the two scalar coordinates of
every cyclotomic coefficient implements both directions of the precision change.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial
open scoped BigOperators Classical

noncomputable section

variable {R A S κ : Type*} [CommRing R] [CommRing A] [CommRing S]

private theorem shift_integer_formula (c : ℤ) {h : ℕ} (x : Fin h → R) (k : ℕ) :
    shiftedCoefficient (c : R) x k =
      ∑ i, (c ^ (i.val-k) * (i.val.choose k : ℤ)) • x i := by
  change (taylor (c : R) (∑ i, monomial i.val (x i))).coeff k = _
  simp only [map_sum, taylor_monomial, finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow,
    zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, mul_comm (x _)]

/-- Every row of the shifted vector decodes to the corresponding coefficient over
the larger ring. Integer shifts only require additivity of the decoder. -/
theorem decode_integer_shift (δ : (κ → R) →+ A) (c : ℤ) {h : ℕ} (x : Fin h → κ → R) (k : ℕ) :
    δ (fun z => shiftedCoefficient (c : R) (fun t => x t z) k) =
      shiftedCoefficient (c : A) (fun t => δ (x t)) k := by
  let w (i : Fin h) := c ^ (i.val-k) * (i.val.choose k : ℤ)
  have hv : (fun z => shiftedCoefficient (c : R) (fun t => x t z) k) = ∑ i, w i • x i := by
    funext z
    simp only [shift_integer_formula, w, Finset.sum_apply, Pi.smul_apply]
  rw [hv, shift_integer_formula, map_sum]
  simp only [map_zsmul, w]

private theorem jetOutputValueOver_eq_rows (φ : R →+* S) (η : S) (m : S[X]) {e h : ℕ}
    (x : (Fin 2 × Fin h) × Fin e → R) :
    jetOutputValueOver φ η m x = AdjoinRoot.mk (X ^ h) (vectorPolynomial (fun t =>
      jetRowDecoder φ η m e (fun i => x ((i.1,t),i.2)))) := by
  simp only [jetOutputValueOver, ofFn_eq_sum_monomial, jetRowDecoder, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, vectorPolynomial, Polynomial.map_sum, map_monomial]

private theorem specialize_as_mk (a : R) (h : ℕ) (p : R[X]) :
    specialize a h p = AdjoinRoot.mk (X ^ h) (taylor a p) := AdjoinRoot.aeval_eq ..

private theorem liftJet_vector (a : R) (h : ℕ) (x : Fin h → R) :
    liftJet a h (AdjoinRoot.mk (X ^ h) (vectorPolynomial x)) = taylor (-a) (vectorPolynomial x) := by
  nontriviality R
  change taylor (-a) (AdjoinRoot.modByMonicHom _ (AdjoinRoot.mk _ _)) = _
  rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff (monic_X_pow h)).mpr]
  rw [vectorPolynomial_eq_ofFn, degree_X_pow]
  exact ofFn_degree_lt x

/-- Forming the represented polynomial after shifting, with truncation or zero padding
to a new length, computes the change of jet center and precision. -/
theorem jetValue_shift (n N : ℕ) (a b : R) (x : Fin n → R) :
    AdjoinRoot.mk (X ^ N)
        (vectorPolynomial (fun j : Fin N => shiftedCoefficient (b-a) x j.val)) =
      specialize b N (liftJet a n (AdjoinRoot.mk (X ^ n) (vectorPolynomial x))) := by
  rw [liftJet_vector, specialize_as_mk, taylor_taylor, ← sub_eq_add_neg,
    AdjoinRoot.mk_eq_mk, X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub, vectorPolynomial_eq_ofFn, ofFn_coeff_eq_val_of_lt _ hk]
  exact sub_self _

/-- Translate every base coordinate by the specialized integer shift and use free
readouts to pad or truncate to the target precision. -/
theorem exists_jet_center_circuit (φ : R →+* S) (η : S) (m : S[X]) (e n N : ℕ)
    (hn : 0 < n) {cutoff : ℕ} (hc : 2*n ≤ cutoff) (a b : ℤ) :
    ∃ (t : ℕ) (p : Circuit R ((Fin 2 × Fin n) × Fin e) ((Fin 2 × Fin N) × Fin e) t),
      (t : ℝ) ≤ 8*e*n*(1+Real.logb 2 n)*convolutionEnvelope cutoff ∧
      ∀ x, jetOutputValueOver φ η m (p.eval x) =
        specialize (b : AdjoinRoot m) N (liftJet (a : AdjoinRoot m) n (jetOutputValueOver φ η m x)) := by
  let c := b-a
  obtain ⟨s, shift, hs, hshift⟩ := exists_taylor_shift_envelope (R := R) (e := e) hn hc (c : R)
  obtain ⟨t, ht, both, hboth⟩ := circuit_rows (Fin 2) shift
  let q := both.rewire (fun i => (1, ((i.1,i.2.1),i.2.2)))
    (fun o : (Fin 2 × Fin n) × Fin e => (1, (o.1.1, o.1.2, o.2)))
  let p : Circuit R ((Fin 2 × Fin n) × Fin e) ((Fin 2 × Fin N) × Fin e) t :=
    ⟨q.program, fun o => if h : o.1.2.val < n then q.output ((o.1.1,⟨o.1.2.val,h⟩),o.2)
      else .zero⟩
  have hval (x : (Fin 2 × Fin n) × Fin e → R) (l : Fin 2) (j : Fin N) (i : Fin e) :
      p.eval x ((l,j),i) = shiftedCoefficient (c : R) (fun t => x ((l,t),i)) j.val := by
    by_cases hj : j.val < n
    · change (if h : j.val < n then q.output ((l,⟨j.val,h⟩),i) else .zero).eval _ = _
      rw [dite_eq_left hj]
      change q.eval x ((l,⟨j.val,hj⟩),i) = _
      simp [q, Circuit.eval_rewire, hboth, hshift]
    · change (if h : j.val < n then q.output ((l,⟨j.val,h⟩),i) else .zero).eval _ = _
      rw [dite_eq_right hj]
      exact (shiftedCoefficient_eq_zero_of_ge _ _ (by omega)).symm
  refine ⟨t,p,?_,fun x => ?_⟩
  · have ht' : (t:ℝ) ≤ 2*s := by exact_mod_cast (show t ≤ 2*s by simpa using ht)
    linarith
  · let δ := jetRowDecoder φ η m e
    let rows (t : Fin n) (i : Fin 2 × Fin e) := x ((i.1,t),i.2)
    simp only [jetOutputValueOver_eq_rows, hval]
    have hj (j : Fin N) :
        δ (fun z => shiftedCoefficient (c : R) (fun t => rows t z) j.val) =
          shiftedCoefficient ((b : AdjoinRoot m)-a) (fun t => δ (rows t)) j.val := by
      simpa only [c, Int.cast_sub] using decode_integer_shift δ c rows j.val
    exact (congrArg (fun f : Fin N → AdjoinRoot m => AdjoinRoot.mk _ (vectorPolynomial f))
      (funext hj)).trans (jetValue_shift n N _ _ _)

/-- The short-to-long input Taylor circuit used by both protected covers. -/
theorem exists_jet_input_shift_circuit (φ : R →+* S) (η : S) (m : S[X]) (e r H : ℕ)
    (hr : 0 < r) {cutoff : ℕ} (hc : 2*r ≤ cutoff) :
    ∃ (t : ℕ) (p : Circuit R ((Fin 2 × Fin r) × Fin e) ((Fin 2 × Fin H) × Fin e) t),
      (t : ℝ) ≤ 8*e*r*(1+Real.logb 2 r)*convolutionEnvelope cutoff ∧
      ∀ x, jetOutputValueOver φ η m (p.eval x) =
        specialize 0 H (liftJet 1 r (jetOutputValueOver φ η m x)) := by
  simpa only [Int.cast_one, Int.cast_zero] using exists_jet_center_circuit φ η m e r H hr hc 1 0

/-- The long-to-short Taylor circuit recovers the endpoint at one. -/
theorem exists_jet_output_shift_circuit (φ : R →+* S) (η : S) (m : S[X]) (e H r : ℕ)
    (hH : 0 < H) {cutoff : ℕ} (hc : 2*H ≤ cutoff) :
    ∃ (t : ℕ) (p : Circuit R ((Fin 2 × Fin H) × Fin e) ((Fin 2 × Fin r) × Fin e) t),
      (t : ℝ) ≤ 8*e*H*(1+Real.logb 2 H)*convolutionEnvelope cutoff ∧
      ∀ x, jetOutputValueOver φ η m (p.eval x) =
        readAtOne H r (jetOutputValueOver φ η m x) := by
  simpa only [readAtOne, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Int.cast_one,
    Int.cast_zero] using exists_jet_center_circuit φ η m e H r hH hc 0 1

end

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformationStages
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinate circuits for deformation stages

The two Taylor changes can change the number of jet coefficients. A row of either
change is independent of all other addresses. Each tensor generator scaling requires
one fixed jet multiplication at each address.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Matrix

variable {R S I σ : Type*} [CommRing R] [CommRing S]

variable {φ : R →+* S} {η : S} {M : S[X]} {e n N H : ℕ}

theorem JetStage.comp {f : (I → JetQuotient M n) → (I → JetQuotient M N)}
    {g : (I → JetQuotient M N) → (I → JetQuotient M H)} {a b : ℝ}
    (hf : JetStage φ η M e n N f a) (hg : JetStage φ η M e N H g b) :
    JetStage φ η M e n H (g ∘ f) (a+b) := by
  obtain ⟨u, hu, p, hp⟩ := hf
  obtain ⟨v, hv, q, hq⟩ := hg
  obtain ⟨t, ht, c, hc⟩ := circuit_comp p q
  refine ⟨t, ?_, c, fun x => ?_⟩
  · exact (show (t:ℝ) ≤ (u:ℝ)+v by exact_mod_cast ht).trans (add_le_add hu hv)
  · simp only [hc, hq, hp, Function.comp_apply]

theorem JetStage.of_matrix [Fintype I] {A : Matrix I I (JetQuotient M n)} {c : ℝ}
    (h : JetMatrixCircuit φ η M e n A c) : JetStage φ η M e n n (A *ᵥ ·) c := h

/-- Run identical precision-changing circuits at all addresses, translating from decoder
order to operand order by free permutations. -/
theorem JetStage.of_rows [Fintype I] {f : JetQuotient M n → JetQuotient M N}
    {c : ℝ} (rows : ∃ (g : ℕ) (p : Circuit R ((Fin 2 × Fin n) × Fin e)
        ((Fin 2 × Fin N) × Fin e) g), (g:ℝ) ≤ c ∧
        ∀ x, jetOutputValueOver φ η M (p.eval x) = f (jetOutputValueOver φ η M x)) :
    JetStage φ η M e n N (fun x : I → _ => f ∘ x) ((Fintype.card I : ℝ)*c) := by
  obtain ⟨g,p,hg,hp⟩ := rows
  obtain ⟨t,ht,q,hq⟩ := circuit_rows I p
  let out := q.rewire (fun j => (1, (j.1,(j.2.1.2,j.2.2),j.2.1.1)))
    (fun j : I × ((Fin N × Fin e) × Fin 2) => (1, (j.1,(j.2.2,j.2.1.1),j.2.1.2)))
  refine ⟨t, ?_, out, fun x => funext fun i => ?_⟩
  · exact (show (t:ℝ) ≤ (Fintype.card I:ℝ)*g by exact_mod_cast ht).trans
      (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))
  · have dec {h : ℕ} (y : (Fin h × Fin e) × Fin 2 → R) :
        jetOperandValue φ η M y = jetOutputValueOver φ η M (fun j => y ((j.1.2,j.2),j.1.1)) :=
      (jetOutputValueOver_eq_jetQuotientValue φ η M (fun j : (Fin 2 × Fin h) × Fin e => y ((j.1.2,j.2),j.1.1))).symm
    simp only [jetOperandArray, Function.comp_apply, dec, out, Circuit.eval_rewire, one_mul, hq, hp]

/-- Shift each short input to the zero-centered long jet before multiplying. -/
theorem jetStage_inputShift [Fintype I] (φ : R →+* S) (η : S) (m : S[X]) (e r H : ℕ)
    (hr : 0 < r) {cutoff : ℕ} (hc : 2*r ≤ cutoff) :
    JetStage φ η m e r H (fun x : I → _ => (specialize 0 H ∘ liftJet 1 r) ∘ x)
      ((Fintype.card I : ℝ) * (8*e*r*(1+Real.logb 2 r)*convolutionEnvelope cutoff)) :=
  JetStage.of_rows (exists_jet_input_shift_circuit φ η m e r H hr hc)

/-- Shift each long product to center one and read its first `r` coefficients. -/
theorem jetStage_outputShift [Fintype I] (φ : R →+* S) (η : S) (m : S[X]) (e H r : ℕ)
    (hH : 0 < H) {cutoff : ℕ} (hc : 2*H ≤ cutoff) :
    JetStage φ η m e H r (fun x : I → _ => readAtOne H r ∘ x)
      ((Fintype.card I : ℝ) * (8*e*H*(1+Real.logb 2 H)*convolutionEnvelope cutoff)) :=
  JetStage.of_rows (exists_jet_output_shift_circuit φ η m e H r hH hc)

variable [Fintype σ] [DecidableEq σ]

/-- A binomial generator change on jet arrays is a single diagonal layer, with the
product of all its axis multipliers already combined. -/
theorem Dyadic.scale_stage (width : σ → ℕ) (w : σ → (JetQuotient M n)ˣ)
    (jets : JetCircuitsOver φ η M e n)
    (basis : Function.Bijective (fun u : Fin 2 → R => φ (u 0) + η * φ (u 1)))
    (hm : M.Monic) (hd : M.natDegree = e) (he : 0 < e) (hn : 0 < n)
    {cutoff : ℕ} (hc : 2*e*n ≤ cutoff) :
    JetStage φ η M e n n (scale width w)
      ((Fintype.card (Address width) : ℝ)*(40*e*n*convolutionEnvelope cutoff)) := by
  let weights (k : Address width) := ∏ i, (w i : JetQuotient M n) ^ (k i).val
  choose cost bound circuit correct using fun k =>
    jets.operandScale_envelope basis hm hd he hn hc (weights k)
  obtain ⟨t, ht, family, hfamily⟩ := circuit_family circuit
  let q := family.rewire (fun j => (1, (j.1,j.2)))
    (fun j : Address width × ((Fin n × Fin e) × Fin 2) => (1, ⟨j.1,j.2⟩))
  refine ⟨t, ?_, q, fun x => funext fun k => ?_⟩
  · have H : (t:ℝ) ≤ ∑ i, (cost i : ℝ) := by exact_mod_cast ht
    exact H.trans (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => bound i)
  · have hv : (fun j => q.eval x (k,j)) = (circuit k).eval (fun j => x (k,j)) := by
      funext j
      simp [q, Circuit.eval_rewire, hfamily, Function.comp_def]
    change jetOperandValue φ η M (fun j => q.eval x (k,j)) = _
    rw [hv, correct]
    rfl

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoEndpointCircuits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Base-ring input and output circuits for one integral deformation block

Both copies of the input run the same transport, translation and evaluation circuit.
The output runs interpolation, translation and transport. Each direction pays for two
matrix words and one translation per address.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.BlockProductTransforms

open Polynomial Matrix

variable {R S : Type*} [CommRing R] [CommRing S] {I : Type} [Fintype I] [DecidableEq I]
variable {φ : R →+* S} {η : S} {M : S[X]} {e r H : ℕ}
variable (T : BlockProductTransforms (AdjoinRoot M) I r H) (m : I → ℕ)
    (ζ : I → (JetQuotient M H)ˣ)

/-- The concrete base-ring implementation of the common short-to-long input map. -/
theorem input_stage {a b : ℝ} (hr : 0 < r) {cutoff : ℕ} (hc : 2*r ≤ cutoff)
    (hA : JetMatrixCircuit φ η M e r
      (transportGrid m T.inputOffset T.inputSlope (fun i => (T.transportScale i)⁻¹)) a)
    (hB : JetMatrixCircuit φ η M e H (evaluationGrid m T.quadraticNodes
      (fun i => scaledNodes (m i) (T.binomialScale i) (ζ i))) b) :
    JetStage φ η M e r H (T.input m ζ)
      (a + (Fintype.card (Address m) : ℝ) * (8*e*r*(1+Real.logb 2 r)*convolutionEnvelope cutoff) + b) :=
  ((JetStage.of_matrix hA).comp (jetStage_inputShift φ η M e r H hr hc)).comp (JetStage.of_matrix hB)

/-- The concrete long-to-short output circuit acting on the pointwise products. -/
theorem output_stage {a b : ℝ} (hH : 0 < H) {cutoff : ℕ} (hc : 2*H ≤ cutoff)
    (hA : JetMatrixCircuit φ η M e H (interpolationGrid m T.quadraticNodes
      (fun i => scaledNodes (m i) (T.binomialScale i) (ζ i))) a)
    (hB : JetMatrixCircuit φ η M e r (transportGrid m T.outputOffset T.outputSlope
      T.transportScale) b) :
    JetStage φ η M e H r (T.output m ζ)
      (a + (Fintype.card (Address m) : ℝ) * (8*e*H*(1+Real.logb 2 H)*convolutionEnvelope cutoff) + b) :=
  ((JetStage.of_matrix hA).comp (jetStage_outputShift φ η M e H r hH hc)).comp (JetStage.of_matrix hB)

end Deformation.BlockProductTransforms

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoEndpointJetWord
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Descent of a synchronized word on the Eisenstein jet at two -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial

private theorem adjoinRoot_nontrivial_of_monic_Q556_p0 {R : Type*} [CommRing R] [Nontrivial R]
    {f : Polynomial R} (hf : f.Monic) (h : 0 < f.degree) : Nontrivial (AdjoinRoot f) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top, hf.isUnit_iff]
  rintro rfl
  simp at h

/-- Each slot uses one fixed jet multiplication per address and one integral shear
on each of its base coordinates. The height may be either endpoint's precision. -/
theorem layerWord_atTwoJetMatrixCircuit {M h s d : ℕ} {β C : ℝ}
    {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I (IntegralJet M h)}
    (hw : LayerWord d A) (hM : 0 < M) (hh : 0 < h) (hc : 2*M.totient*h ≤ s)
    (ht : IntegralShearBound β C) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    JetMatrixCircuit (algebraMap TwoLocalBase TwoLocalQuadratic) (AdjoinRoot.root (cyclotomic 3 TwoLocalBase))
      (cyclotomic M TwoLocalQuadratic) M.totient h A
      (d * ((Fintype.card I : ℝ)*(40*M.totient*h*convolutionEnvelope s) +
        (2*M.totient*h)*(C*(Fintype.card I : ℝ)*(1+Real.logb 2 (Fintype.card I))^β))) := by
  let : Nontrivial TwoLocalQuadratic :=
    adjoinRoot_nontrivial_of_monic_Q556_p0 (cyclotomic.monic 3 TwoLocalBase)
      (degree_cyclotomic_pos 3 _ (by decide))
  exact hw.jetMatrixCircuit (atTwoJetCircuitsOver hM hh) atTwoCoefficientEncoding_bijective
    (cyclotomic.monic _ _) (natDegree_cyclotomic _ _) (Nat.totient_pos.mpr hM) hh hc
    (ht.shearTensorBound TwoLocalBase) hβ hC

/-- Descend a word with thirteen workspace registers per data register, then
discard the workspace. The gate count uses the full synchronized width. -/
theorem occupiedWord_atTwoJetMatrixCircuit {M h s d : ℕ} {β C : ℝ}
    {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I (IntegralJet M h)}
    (hw : OccupiedWord (Fin (Fintype.card I*13)) d A) (hM : 0 < M) (hh : 0 < h)
    (hc : 2*M.totient*h ≤ s) (ht : IntegralShearBound β C) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    JetMatrixCircuit (algebraMap TwoLocalBase TwoLocalQuadratic) (AdjoinRoot.root (cyclotomic 3 TwoLocalBase))
      (cyclotomic M TwoLocalQuadratic) M.totient h A
      (d * ((14*Fintype.card I : ℝ)*(40*M.totient*h*convolutionEnvelope s) +
        (2*M.totient*h)*(C*(14*Fintype.card I)*(1+Real.logb 2 (14*Fintype.card I))^β))) := by
  have hV : Fintype.card (I ⊕ Fin (Fintype.card I*13)) = 14*Fintype.card I := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  simpa only [hV, Nat.cast_mul, Nat.cast_ofNat] using
    (layerWord_atTwoJetMatrixCircuit hw hM hh hc ht hβ hC).eliminateWorkspace

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoEndpointGridWords
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Synchronized words for the split and transport endpoint matrices

The quadratic basis changes have bounded width. The binomial scaling costs one diagonal
layer. Thus the full grid adds only a constant number of slots to the common depth of
the one-axis Fourier words.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix
open scoped Kronecker

variable {A : Type*} [CommRing A] {σ : Type} [Fintype σ] [DecidableEq σ]
variable [Finite (MaximalSpectrum A)]

/-- The same constant bounds the word for either direction of the original endpoint. -/
theorem layerWord_transportGrid (hs : ∀ x : A, ∃ t, IsUnit t ∧ IsUnit (x-t))
    (m : σ → ℕ) (x : σ → A) (y w : σ → Aˣ) : LayerWord 37 (transportGrid m x y w) := by
  apply layerWord_grid
  intro i
  apply layerWord_tensor
  · have h : IsUnit !![(1 : A), x i; 0, (y i : A)] := by
      rw [isUnit_iff_isUnit_det, det_fin_two_of]
      simp
    simpa using layerWord_semilocal_isUnit hs _ h
  · exact (layerWord_of_layer (layerMatrix_diagonal_units (fun j : Fin (m i) =>
      (w i).isUnit.pow j.val))).pad (by decide)

omit [Finite (MaximalSpectrum A)] in
theorem unit_quadratic_vandermonde (v : Fin 2 → A)
    (hu : Pairwise fun i j => IsUnit (v i - v j)) : IsUnit (vandermonde v) := by
  rw [isUnit_iff_isUnit_det, det_fin_two]
  simpa [vandermonde_apply] using hu (show (1 : Fin 2) ≠ 0 by decide)

omit [Finite (MaximalSpectrum A)] in
theorem inv_vandermonde_scaledNodes {m : ℕ} (w ζ : Aˣ) :
    (vandermonde (scaledNodes m w ζ))⁻¹ =
      diagonal (fun j : Fin m => (↑w⁻¹ : A)^j.val) * (dftMatrix m (ζ : A))⁻¹ := by
  rw [vandermonde_scaledNodes, Matrix.mul_inv_rev]
  congr 1
  apply Matrix.inv_eq_left_inv
  rw [diagonal_mul_diagonal]
  simp [← mul_pow, ← diagonal_one]

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoEndpointOccupied
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Split-endpoint words with occupied Fourier workspace

The quadratic transform and the power scalings can run together in the data registers.
The remaining grid consists of two independent copies of each occupied binomial Fourier
word per axis, with the same workspace-to-data ratio as a single copy.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix
open scoped Kronecker

variable {A : Type*} [CommRing A]

private theorem occupied_kronecker_one_left {I J W : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]
    {F : Matrix I I A} {d : ℕ} (h : OccupiedWord W d F) :
    OccupiedWord (W × J) d ((1 : Matrix J J A) ⊗ₖ F) := by
  have hb := h.parallelOccupiedCopies (J := J) (V := W × J) le_rfl
  have hh := OccupiedWord.relabel hb (Equiv.prodComm I J)
  convert hh using 1
  all_goals try with_reducible_and_instances rfl
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases he : i = k <;> simp [he, one_apply, kroneckerMap_apply, blockDiagonal_apply]

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem occupied_split_fourier_grid (m : σ → ℕ) (hm : ∀ i, 0 < m i)
    {F : ∀ i, Matrix (Fin (m i)) (Fin (m i)) A} {D : ℕ}
    (hF : ∀ i, OccupiedWord (Fin (13*m i)) D (F i)) :
    OccupiedWord (Fin (Fintype.card (Address m)*13)) (243*D)
      (gridTensor fun i => (1 : Matrix (Fin 2) (Fin 2) A) ⊗ₖ F i) := by
  apply occupiedWord_gridTensor (c := 14) (W := fun i => Fin (13*m i) × Fin 2) (by decide)
  · intro i
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := hm i
    omega
  · intro i
    simp only [Fintype.card_prod, Fintype.card_fin]
    omega
  · exact fun i => occupied_kronecker_one_left (hF i)

variable [Finite (MaximalSpectrum A)]

private theorem word_split_quadratic_scale (hs : ∀ x : A, ∃ t, IsUnit t ∧ IsUnit (x-t))
    (m : σ → ℕ) (Q : σ → Matrix (Fin 2) (Fin 2) A) (hQ : ∀ i, IsUnit (Q i))
    (w : σ → Aˣ) :
    LayerWord 37 (gridTensor fun i => Q i ⊗ₖ diagonal (fun j : Fin (m i) => (w i : A)^j.val)) := by
  apply layerWord_grid
  intro i
  apply layerWord_tensor
  · simpa using layerWord_semilocal_isUnit hs (Q i) (hQ i)
  · exact (layerWord_of_layer (layerMatrix_diagonal_units (fun j : Fin (m i) =>
      (w i).isUnit.pow j.val))).pad (by decide)

/-- Evaluation with occupied Fourier words on the binomial axes. -/
theorem occupiedWord_evaluationGrid (hs : ∀ x : A, ∃ t, IsUnit t ∧ IsUnit (x-t))
    (m : σ → ℕ) (u : σ → Fin 2 → A) (w ζ : σ → Aˣ) (hm : ∀ i, 0 < m i)
    (hu : ∀ i, Pairwise fun j k => IsUnit (u i j - u i k)) {D : ℕ}
    (hF : ∀ i, OccupiedWord (Fin (13*m i)) D (dftMatrix (m i) (ζ i : A))) :
    OccupiedWord (Fin (Fintype.card (Address m)*13)) (243*D+37)
      (evaluationGrid m u (fun i => scaledNodes (m i) (w i) (ζ i))) := by
  have hq := word_split_quadratic_scale hs m _ (fun i => unit_quadratic_vandermonde _ (hu i)) w
  have hf := occupied_split_fourier_grid m hm hF
  simpa only [evaluationGrid, vandermonde_scaledNodes, ← gridTensor_mul,
    ← mul_kronecker_mul, Matrix.one_mul] using OccupiedWord.mul hf hq.occupied

/-- Interpolation reverses evaluation, using the same occupied registers. -/
theorem occupiedWord_interpolationGrid (hs : ∀ x : A, ∃ t, IsUnit t ∧ IsUnit (x-t))
    (m : σ → ℕ) (u : σ → Fin 2 → A) (w ζ : σ → Aˣ) (hm : ∀ i, 0 < m i)
    (hu : ∀ i, Pairwise fun j k => IsUnit (u i j - u i k)) {D : ℕ}
    (hF : ∀ i, OccupiedWord (Fin (13*m i)) D (dftMatrix (m i) (ζ i : A))⁻¹) :
    OccupiedWord (Fin (Fintype.card (Address m)*13)) (243*D+37)
      (interpolationGrid m u (fun i => scaledNodes (m i) (w i) (ζ i))) := by
  have hq := word_split_quadratic_scale hs m _
    (fun i => isUnit_nonsing_inv_iff.mpr (unit_quadratic_vandermonde _ (hu i)))
    (fun i => (w i)⁻¹)
  have hf := occupied_split_fourier_grid m hm hF
  rw [Nat.add_comm]
  simpa only [interpolationGrid, inv_vandermonde_scaledNodes, ← gridTensor_mul,
    ← mul_kronecker_mul, Matrix.mul_one] using OccupiedWord.mul hq.occupied hf

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoEndpointCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Base gate counts for the two-local endpoint circuits -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Matrix

local notation "O₂" => CyclotomicCoefficients TwoLocalQuadratic
local notation "φ₂" => algebraMap TwoLocalBase TwoLocalQuadratic
local notation "ω₂" => AdjoinRoot.root (cyclotomic 3 TwoLocalBase)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M r H D cutoff : ℕ} {β C : ℝ}

/-- The exact costs of both directions, in base gates, of the integral block deformation.
The two directions charge the Taylor circuit at its own source height. -/
theorem BlockProductTransforms.atTwo_stages (T : BlockProductTransforms (O₂ M) σ r H)
    (m : σ → ℕ) (ζ : σ → (IntegralJet M H)ˣ)
    (hM : 0 < M) (hr : 0 < r) (hH : 0 < H)
    (hcr : 2*M.totient*r ≤ cutoff) (hcH : 2*M.totient*H ≤ cutoff)
    (hm : ∀ i, 0 < m i)
    (hu : ∀ i, Pairwise fun j k => IsUnit (T.quadraticNodes i j - T.quadraticNodes i k))
    (hF : ∀ i, OccupiedWord (Fin (13*m i)) D (dftMatrix (m i) (ζ i : IntegralJet M H)))
    (hF' : ∀ i, OccupiedWord (Fin (13*m i)) D (dftMatrix (m i) (ζ i : IntegralJet M H))⁻¹)
    (hshear : IntegralShearBound β C) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    let w := Fintype.card (Address m)
    let short := atTwoWordCost M.totient r w cutoff 37 β C
    let long := atTwoWordCost M.totient H (14*w) cutoff (243*D+37) β C
    JetStage φ₂ ω₂ (cyclotomic M TwoLocalQuadratic) M.totient r H (T.input m ζ)
        (short + w*(8*(M.totient : ℝ)*r*(1+Real.logb 2 r)*convolutionEnvelope cutoff) + long) ∧
      JetStage φ₂ ω₂ (cyclotomic M TwoLocalQuadratic) M.totient H r (T.output m ζ)
        (long + w*(8*(M.totient : ℝ)*H*(1+Real.logb 2 H)*convolutionEnvelope cutoff) + short) := by
  let := integralJet_semilocal M r
  let := integralJet_semilocal M H
  have he := Nat.totient_pos.mpr hM
  have h2 : 2 ≤ 2*M.totient := by omega
  have htr (x : σ → IntegralJet M r) (y w : σ → (IntegralJet M r)ˣ) :=
    layerWord_atTwoJetMatrixCircuit (layerWord_transportGrid (integralJet_unit_split M r) m x y w)
      hM hr hcr hshear hβ hC
  have hE := occupiedWord_atTwoJetMatrixCircuit (occupiedWord_evaluationGrid
    (integralJet_unit_split M H) m T.quadraticNodes T.binomialScale ζ hm hu hF)
    hM hH hcH hshear hβ hC
  have hI := occupiedWord_atTwoJetMatrixCircuit (occupiedWord_interpolationGrid
    (integralJet_unit_split M H) m T.quadraticNodes T.binomialScale ζ hm hu hF')
    hM hH hcH hshear hβ hC
  constructor
  · simpa only [atTwoWordCost, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
      T.input_stage m ζ hr ((Nat.mul_le_mul_right r h2).trans hcr)
        (htr _ _ _) hE
  · simpa only [atTwoWordCost, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
      T.output_stage m ζ hH ((Nat.mul_le_mul_right H h2).trans hcH)
        hI (htr _ _ _)

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoCost_AtTwoPackedTransformCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform costs for the packed two-local transform

On each active sector, the short change of coordinates uses its data wires
and the long change uses fourteen times as many wires. The Taylor shift acts
only on the data wires. Summing over sectors counts the full grid once.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace AtTwoCost

open Deformation ConvolutionGrid Finset
open scoped Classical

/-- The two directions of the protected endpoint compiler cost the same
per-row upper bound, including the larger workspace of the long endpoint. -/
theorem endpointCosts_le {n e r H w s B D : ℕ} {β C : ℝ}
    (hn : 0 < n) (hs : 0 < s) (hB : 6 ≤ B) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hw : 0 < w) (hwn : w ≤ n) (hr : 0 < r) (hH : 0 < H) (hHr : H ≤ 4*r)
    (hD : D ≤ 6400*(1+Nat.clog 2 (2+B))) :
    let short := atTwoWordCost e r w s 37 β C
    let long := atTwoWordCost e H (14*w) s (243*D+37) β C
    let shift (h : ℕ) := (w:ℝ)*(8*(e:ℝ)*h*(1+Real.logb 2 h)*convolutionEnvelope s)
    let cost := (2*wordConstant C β+192)*(w*e*r)*rate n r s B β
    short + shift r + long ≤ cost ∧ long + shift H + short ≤ cost := by
  have hr4 : r ≤ 4*r := by omega
  have hB' : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have short := stage_le (e := e) (W := w) (D := 37) hn hs hB hβ hC hwn hw
    (by omega) hr4 (by omega)
  have long := stage_le (e := e) (W := 14*w) (D := 243*D+37) hn hs hB hβ hC hwn
    (by positivity) le_rfl hHr (by omega)
  have t₁ := taylor_le (e := e) (v := w) (β := β) hn hr hr4 hs hB'
  have t₂ := taylor_le (e := e) (v := w) (β := β) hn hH hHr hs hB'
  dsimp only [atTwoWordCost]
  constructor <;> linarith only [short, long, t₁, t₂]

variable {σ : Type*} [Fintype σ]

/-- Every sector has at least one row. Its row count is bounded by the
volume of the whole grid, including when no prime axes are active. -/
theorem atTwoSector_card_pos_le (p : σ → ℕ) (hp : ∀ i, p i % 4 = 3)
    (S : Finset σ) : 0 < sectorWidth p S ∧ sectorWidth p S ≤ ∏ i, p i := by
  classical
  constructor
  · apply Fintype.card_pos_iff.mpr
    exact ⟨fun i => (0, ⟨0, by have := hp i.val; omega⟩)⟩
  · rw [← sum_card_atTwoSectors p hp]
    exact single_le_sum (f := fun T : Finset σ => sectorWidth p T)
      (fun _ _ => Nat.zero_le _) (mem_univ S)

/-- Total work for the two input transforms and one output transform, using
each sector's own data width in the endpoint estimates. -/
theorem weighted_cost_le (p : σ → ℕ) (hp : ∀ i, p i % 4 = 3)
    {n e r s B : ℕ} {β C a d : ℝ} {b c : Finset σ → ℝ}
    (hN : 0 < ∏ i, p i) (hNn : ∏ i, p i ≤ n) (hn : 0 < n) (hs : 0 < s)
    (hB : 6 ≤ B) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (ha : a ≤ atTwoPrimeGridCost β C B (∏ i, p i) e r s)
    (hd : d ≤ atTwoPrimeGridCost β C B (∏ i, p i) e r s)
    (hb : ∀ S, b S ≤ (2*wordConstant C β+192)*((sectorWidth p S : ℝ)*e*r)*rate n r s B β)
    (hc : ∀ S, c S ≤ (2*wordConstant C β+192)*((sectorWidth p S : ℝ)*e*r)*rate n r s B β) :
    2*a+d+(∑ S, (2*b S+c S)) ≤
      3*(3*wordConstant C β+192)*(((∏ i, p i : ℕ):ℝ)*e*r)*rate n r s B β := by
  let K := wordConstant C β
  let Q := rate n r s B β
  let T := 3*(2*K+192)*e*r*Q
  have hprime := prime_word_le (e := e) hn hs hB hβ hC hN hNn (by omega : r ≤ 4*r)
  have hsum : ∑ S, (2*b S+c S) ≤ ((∏ i, p i : ℕ):ℝ)*T := calc
    _ ≤ ∑ S, (sectorWidth p S:ℝ)*T := Finset.sum_le_sum fun S _ => by
      have h₁ := hb S
      have h₂ := hc S
      dsimp [T, K, Q]
      linarith only [h₁, h₂]
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast sum_card_atTwoSectors p hp
  dsimp [T, K, Q] at hsum
  linarith only [ha.trans hprime, hd.trans hprime, hsum]

/-- Converting the packed transform budget to the packing lemma's unnormalized
work bound uses the volume estimate once, for a factor of nine. -/
theorem weighted_cost_le_widthWork {P : Finset ℕ} {n e s : ℕ} {B β C : ℝ}
    (pack : PrimeJetPacking P n e B) (hn : 0 < n) (hs : 0 < s) (hB : 1 ≤ B) (hC : 0 ≤ C) :
    3*(3*wordConstant C β+192)*(((∏ p ∈ pack.axes, p : ℕ):ℝ)*e*pack.jet)*
        rate n pack.jet s B β ≤ pack.widthWork (27*(3*wordConstant C β+192)) β s := by
  have hN : ((∏ p ∈ pack.axes, p : ℕ):ℝ)*e*pack.jet ≤ 9*n := by exact_mod_cast pack.volume_upper
  have hQ : 0 ≤ rate n pack.jet s B β := (zero_le_one.trans (convolutionEnvelope_one_le hs)).trans
    (envelope_le_rate hn hs hB)
  have hK := wordConstant_nonneg (β := β) hC
  calc
    _ ≤ 3*(3*wordConstant C β+192)*(9*n)*rate n pack.jet s B β := by gcongr
    _ = _ := by unfold rate PrimeJetPacking.widthWork; ring

end AtTwoCost

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_AtTwoGridTransform
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prime-grid multiplication in the integral deformation

The tensor change of basis on prime addresses decomposes their cyclic
convolution into the undeformed product table on each subset of active axes.
Reassembly uses the inverse tensor change of basis.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid


open Matrix Deformation Polynomial
open scoped BigOperators Classical

variable {R σ : Type*} [CommRing R] [Fintype σ]

local notation "O₂" => CyclotomicCoefficients TwoLocalQuadratic
variable {M : ℕ} {p : σ → ℕ} [∀ i, Fact (p i).Prime] {hM : Odd M}
  {hp : ∀ i, p i % 4 = 3} {h7 : ∀ i, 7 ≤ p i}
  (a : ∀ i, AtTwoPrimeAxis M (p i) hM (hp i) (h7 i))
  (φ : O₂ M →+* R)

local notation "mₚ" => fun i : σ => (p i - 1) / 2
local notation "ρₚ" => fun i : σ => (((p i + 1) / 4 : ℕ) : O₂ M)
local notation "sector" => sectorIndex (K := fun i : σ => Fin 2 × Fin (mₚ i))

/-- The columns restricted to one active sector give exactly the original
quadratic-binomial product table after extending to any jet. -/
theorem atTwo_grid_sector (S : Finset σ) (x y : (∀ i, ZMod (p i)) → R) :
    let F := columns (fun i => (a i).forward.map φ)
    (F *ᵥ cyclicProduct x y) ∘ sector S =
      multiply (coeff (fun i : S => primeAxisActiveCoeff (m := mₚ i.val)
          (φ (ρₚ i.val)) (φ ((a i.val).beta))))
        ((F *ᵥ x) ∘ sector S) ((F *ᵥ y) ∘ sector S) := by
  let A := fun i => (a i).forward.map φ
  let c := fun i => primeAxisActiveCoeff (m := mₚ i) (φ (ρₚ i)) (φ (a i).beta)
  have h₀ (i : σ) (g t : ZMod (p i)) : A i none (g+t) = A i none g * A i none t := by
    simp only [A, AtTwoPrimeAxis.map_forward_none, mul_one]
  have h₁ (i : σ) (g t : ZMod (p i)) (k : Fin 2 × Fin (mₚ i)) :
      A i (some k) (g+t) = multiply (c i) (fun j => A i (some j) g)
        (fun j => A i (some j) t) k := (a i).map_forward_add_some φ g t k
  exact sector_cyclicProduct (G := fun i => ZMod (p i)) (K := fun i => Fin 2 × Fin (mₚ i))
    S A c h₀ h₁ x y

/-- Recovering the product on every sector suffices to recover the cyclic product. -/
theorem atTwo_grid_recover (x y : (∀ i, ZMod (p i)) → R)
    (z : (∀ i, PrimeAxisRow (mₚ i)) → R)
    (hz : ∀ S : Finset σ, z ∘ sector S =
      multiply (coeff (fun i : S => primeAxisActiveCoeff (m := mₚ i.val)
          (φ (ρₚ i.val)) (φ ((a i.val).beta))))
        ((columns (fun i => (a i).forward.map φ) *ᵥ x) ∘ sector S)
        ((columns (fun i => (a i).forward.map φ) *ᵥ y) ∘ sector S)) :
    columns (fun i => (a i).backward.map φ) *ᵥ z = cyclicProduct x y := by
  have he : z = columns (fun i => (a i).forward.map φ) *ᵥ cyclicProduct x y := by
    funext j
    obtain ⟨⟨s,k⟩,rfl⟩ := sectorEquiv.surjective j
    exact congrFun ((hz s).trans (atTwo_grid_sector a φ s x y).symm) k
  rw [he, mulVec_mulVec, columns_mul]
  simp only [AtTwoPrimeAxis.map_backward_mul_forward, columns_identity, one_mulVec]

end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembling the open convolutions for a family of jet products

A common circuit extracts the quadratic coordinates of the jets from each operand.
A return circuit recovers the ordinary product from the coordinates of the block
products. Between these circuits each block has precisely three open convolutions.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped BigOperators

variable {R S B : Type*} [CommRing R] [CommRing S] [Fintype B]
variable {n : ℕ} {e h : B → ℕ}

/-- Assemble all the blocks in parallel and charge the common operand circuit
twice. The local monic reductions and Karatsuba projections are included in
the per-block budget. -/
theorem exists_openConvolution_of_jetBlocks (φ : R →+* S) (η : S) (m : B → S[X])
    (jets : ∀ b, JetCircuitsOver φ η (m b) (e b) (h b)) {a d : ℕ}
    (extract : Circuit R (Fin n) (JetBlockInput e h) a)
    (recover : Circuit R (JetBlockOutput e h) (Fin (2*n-1)) d)
    (correct : RecoversFromJetProducts φ η m extract recover) :
    ∃ p : OpenConvolution R n (B × Fin 3) (jetBlockLength e h), p.RealizesMultiple 1 ∧
      p.linearCost ≤ 2*a + d + ∑ b, (2*(2*e b*h b) + 3*(2*(2*e b*h b)-1) +
        h b*(6*(2*integralConvolutionCost (e b)+e b)+2*e b)) := by
  classical
  choose u v encoder decoder hu hv hproduct using jets
  obtain ⟨i, hi, enc, henc⟩ := circuit_family encoder
  obtain ⟨o, ho, dec, hdec⟩ := circuit_family decoder
  obtain ⟨ii, hii, input, hinput⟩ := circuit_comp extract enc
  let input' : Circuit R (Fin n) (Σ j, Fin (jetBlockLength e h j)) ii :=
    ⟨input.program, fun k => input.output ⟨k.1.1, k.2, k.1.2⟩⟩
  let idx (k : Σ b, Σ _ : Fin (2*(2*e b*h b)-1), Fin 3) :
      Σ j, Fin (2*jetBlockLength e h j-1) := ⟨(k.1,k.2.2), k.2.1⟩
  let dec' := dec.rewire (fun k => (1, idx k)) (fun k => (1,k))
  obtain ⟨oo, hoo, output, houtput⟩ := circuit_comp dec' recover
  let p : OpenConvolution R n (B × Fin 3) (jetBlockLength e h) :=
    ⟨ii,oo,input',output⟩
  refine ⟨p, ?_, ?_⟩
  · intro x y k
    change output.eval (p.children x y) k = _
    rw [houtput, one_mul]
    refine correct x y _ ?_ k
    intro b
    have hinput' (x : Fin n → R) (b : B) (j : Fin 3) (t : Fin (2*e b*h b)) :
        input'.eval x ⟨(b,j),t⟩ = (encoder b).eval (fun i => extract.eval x ⟨b,i⟩) ⟨t,j⟩ := by
      change input.eval x ⟨b, t, j⟩ = _
      simp only [hinput, henc, Function.comp_def]
    have hchildren (j : Fin 3) (t : Fin (2*(2*e b*h b)-1)) :
        p.children x y ⟨(b,j),t⟩ =
          openConv R (2*e b*h b) (fun k => (encoder b).eval (fun i => extract.eval x ⟨b,i⟩) ⟨k,j⟩)
            (fun k => (encoder b).eval (fun i => extract.eval y ⟨b,i⟩) ⟨k,j⟩) t := by
      change openConv R (2*e b*h b) (fun k => input'.eval x ⟨(b,j),k⟩)
        (fun k => input'.eval y ⟨(b,j),k⟩) t = _
      simp only [hinput']
    simpa only [dec', Circuit.eval_rewire, one_mul, Function.comp_def, hdec, idx, hchildren,
      jetBlockValue] using
      (show jetOutputValueOver φ η (m b) (fun t => (decoder b).eval
        (fun k => p.children x y (idx ⟨b,k⟩)) t) = _ from by
        simpa only [idx, hchildren, Function.comp_def, jetBlockValue] using
          hproduct b (fun i => extract.eval x ⟨b,i⟩) (fun i => extract.eval y ⟨b,i⟩))
  · change 2*ii+oo ≤ _
    have H : 2*(∑ b, u b) + (∑ b, v b) ≤
        ∑ b, (2*(2*e b*h b) + 3*(2*(2*e b*h b)-1) +
          h b*(6*(2*integralConvolutionCost (e b)+e b)+2*e b)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b _ => by have := hu b; have := hv b; omega
    omega

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPackedAssemblyCircuit
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Assembly of the prime grid and its deformation sectors

The prime transform has uniform jet height. Its rows split into sectors with
independent endpoint transforms, each of which can use a different jet height.
Grouping these rows and flattening the resulting split points only relabels
circuit wires.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial Matrix
open scoped BigOperators

variable {R T G O S : Type*} [CommRing R] [CommRing T] [Fintype S]
  {K : S → Type*} {φ : R →+* T} {η : T} {M : T[X]} {e r : ℕ}
  {H : S → ℕ} {a : ℝ} {b : S → ℝ}

/-- Run the common prime transform on a packed operand, then run the input
transform of each sector on its own short jets. -/
theorem exists_sectorForwardCircuit [Fintype G] (E : (Σ s, K s) ≃ O)
    {C : Matrix O G (JetQuotient M r)} (hC : JetMatrixCircuit φ η M e r C a)
    {f : ∀ s, (K s → JetQuotient M r) → (K s → JetQuotient M (H s))}
    (hf : ∀ s, JetStage φ η M e r (H s) (f s) (b s)) :
    ∃ t : ℕ, (t : ℝ) ≤ a + ∑ s, b s ∧
      ∃ p : Circuit R (G × ((Fin r × Fin e) × Fin 2))
        (JetBlockInput (fun _ : Σ s, K s => e) (fun j => H j.1)) t,
      ∀ x s (k : K s), jetBlockValue φ η (fun _ => M) (p.eval x) ⟨s,k⟩ =
        f s (fun j => (C *ᵥ jetOperandArray φ η M x) (E ⟨s,j⟩)) k := by
  obtain ⟨u, hu, prime, hprime⟩ := hC
  choose v hv sector hsector using hf
  obtain ⟨n, hn, family, hfamily⟩ := circuit_family sector
  let split := family.rewire
    (fun j => (1, (E ⟨j.1,j.2.1⟩,j.2.2)))
    (fun j : JetBlockInput (fun _ : Σ s, K s => e) (fun j => H j.1) =>
      (1, ⟨j.1.1,j.1.2,j.2⟩))
  obtain ⟨t, ht, p, hp⟩ := circuit_comp prime split
  refine ⟨t, ?_, p, fun x s k => ?_⟩
  · have hfam : (n : ℝ) ≤ ∑ s, (v s : ℝ) := by exact_mod_cast hn
    exact (show (t : ℝ) ≤ (u : ℝ) + n by exact_mod_cast ht).trans
      (add_le_add hu (hfam.trans (Finset.sum_le_sum fun s _ => hv s)))
  · let z (j : K s × ((Fin r × Fin e) × Fin 2)) := prime.eval x (E ⟨s,j.1⟩,j.2)
    have hs : (fun j => p.eval x ⟨⟨s,k⟩,j⟩) = fun j => (sector s).eval z (k,j) := by
      funext j
      simp [hp, split, Circuit.eval_rewire, hfamily, Function.comp_def, z]
    change jetOperandValue φ η M (fun j => p.eval x ⟨⟨s,k⟩,j⟩) = _
    rw [hs]
    change jetOperandArray φ η M ((sector s).eval z) k = _
    rw [hsector]
    have hz : jetOperandArray φ η M z = fun j => (C *ᵥ jetOperandArray φ η M x) (E ⟨s,j⟩) :=
      funext fun j => congrFun (hprime x) (E ⟨s,j⟩)
    rw [hz]

/-- Interpolate the split points independently in each sector and then apply
the common inverse prime transform to their short jets. -/
theorem exists_sectorBackwardCircuit [Fintype O] (E : (Σ s, K s) ≃ O)
    {D : Matrix G O (JetQuotient M r)} (hD : JetMatrixCircuit φ η M e r D a)
    {g : ∀ s, (K s → JetQuotient M (H s)) → (K s → JetQuotient M r)}
    (hg : ∀ s, JetStage φ η M e (H s) r (g s) (b s)) :
    ∃ t : ℕ, (t : ℝ) ≤ a + ∑ s, b s ∧
      ∃ p : Circuit R (JetBlockInput (fun _ : Σ s, K s => e) (fun j => H j.1))
        (G × ((Fin r × Fin e) × Fin 2)) t,
      ∀ x, jetOperandArray φ η M (p.eval x) =
        D *ᵥ (fun o => g (E.symm o).1
          (fun k => jetBlockValue φ η (fun _ => M) x ⟨(E.symm o).1,k⟩) (E.symm o).2) := by
  obtain ⟨u, hu, prime, hprime⟩ := hD
  choose v hv sector hsector using hg
  obtain ⟨n, hn, family, hfamily⟩ := circuit_family sector
  let join := family.rewire
    (fun j => (1, (⟨⟨j.1,j.2.1⟩,j.2.2⟩ : JetBlockInput
      (fun _ : Σ s, K s => e) (fun j => H j.1))))
    (fun j : O × ((Fin r × Fin e) × Fin 2) => (1, ⟨(E.symm j.1).1,(E.symm j.1).2,j.2⟩))
  obtain ⟨t, ht, p, hp⟩ := circuit_comp join prime
  refine ⟨t, ?_, p, fun x => ?_⟩
  · have hfam : (n : ℝ) ≤ ∑ s, (v s : ℝ) := by exact_mod_cast hn
    rw [add_comm]
    exact (show (t : ℝ) ≤ (n : ℝ) + u by exact_mod_cast ht).trans
      (add_le_add (hfam.trans (Finset.sum_le_sum fun s _ => hv s)) hu)
  · rw [hp, hprime]
    congr 1
    funext o
    let i := E.symm o
    let z (j : K i.1 × ((Fin (H i.1) × Fin e) × Fin 2)) := x ⟨⟨i.1,j.1⟩,j.2⟩
    have hs : (fun j => join.eval x (o,j)) = fun j => (sector i.1).eval z (i.2,j) := by
      funext j
      simp [join, Circuit.eval_rewire, hfamily, Function.comp_def, i, z]
    change jetOperandValue φ η M (fun j => join.eval x (o,j)) = _
    rw [hs]
    exact congrFun (hsector i.1 z) i.2

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_PackedAssemblyProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering the packed cyclic product from its split points

Every active sector certifies its own product. The inverse prime matrix
reassembles the sector products on the entire residue grid. This charges the
common input circuit twice and the return circuit once.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Deformation Matrix Polynomial
open scoped Classical BigOperators

variable {R T G B : Type*} [CommRing R] [CommRing T] [Fintype G] [Add G] [DecidableEq G]

/-- Group the prime transforms' rows into sectors, apply each endpoint circuit
on its own rows, and reassemble the full cyclic product. -/
theorem exists_sectorProductCircuits {O S : Type*} [Fintype O] [Fintype S] {K : S → Type*}
    (E : (Σ s, K s) ≃ O) {φ : R →+* T} {η : T} {M : T[X]} {e r : ℕ} {H : S → ℕ}
    {C : Matrix O G (JetQuotient M r)} {D : Matrix G O (JetQuotient M r)}
    {a d : ℝ} {b c : S → ℝ}
    (hC : JetMatrixCircuit φ η M e r C a) (hD : JetMatrixCircuit φ η M e r D d)
    {f : ∀ s, (K s → JetQuotient M r) → (K s → JetQuotient M (H s))}
    {g : ∀ s, (K s → JetQuotient M (H s)) → (K s → JetQuotient M r)}
    (hf : ∀ s, JetStage φ η M e r (H s) (f s) (b s))
    (hg : ∀ s, JetStage φ η M e (H s) r (g s) (c s))
    (hrec : ∀ (x y : G → JetQuotient M r) (z : O → JetQuotient M r),
      (∀ s, (fun k => z (E ⟨s,k⟩)) =
        g s (f s (fun k => (C *ᵥ x) (E ⟨s,k⟩)) * f s (fun k => (C *ᵥ y) (E ⟨s,k⟩)))) →
      D *ᵥ z = cyclicProduct x y) :
    HasGridProductCircuits φ η M G e r (fun k : Σ s, K s => H k.1)
      (2*a+d+∑ s, (2*b s+c s)) := by
  obtain ⟨qsize, hqsize, q, hq⟩ := exists_sectorForwardCircuit E hC hf
  obtain ⟨tsize, htsize, t, ht⟩ := exists_sectorBackwardCircuit E hD hg
  let forward (x : G → JetQuotient M r) (k : Σ s, K s) :=
    f k.1 (fun j => (C *ᵥ x) (E ⟨k.1,j⟩)) k.2
  let backward (y : ∀ k : Σ s, K s, JetQuotient M (H k.1)) :=
    D *ᵥ fun o => g (E.symm o).1 (fun j => y ⟨(E.symm o).1,j⟩) (E.symm o).2
  refine ⟨qsize, tsize, q, t, forward, backward, ?_, fun x k => hq x k.1 k.2, ht, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    push_cast
    linarith
  · intro x y
    apply hrec
    intro s
    funext k
    exact congrArg (fun i : Σ s, K s => g i.1 (fun j =>
      forward x ⟨i.1,j⟩ * forward y ⟨i.1,j⟩) i.2) (E.symm_apply_apply ⟨s,k⟩)

end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoPackedBlockProduct
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual active prime blocks over the two-local cyclotomic jets

Each subset uses the same long height and the roots of its chosen prime-axis
presentations. Its transforms recover exactly the product table used by the
prime-grid convolution in this sector.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial
open scoped BigOperators Classical

private theorem eval_integralCoeff_atOne {R A σ : Type*} [CommRing R] [CommRing A] [Fintype σ]
    (φ : R →+* A) (ρ β : σ → R) (m : σ → ℕ) (a b k : Address m) :
    φ ((integralCoeff ρ β m a b k).eval 1) =
      ConvolutionGrid.coeff (fun i => primeAxisActiveCoeff (m := m i) (φ (ρ i)) (φ (β i))) a b k := by
  simp only [integralCoeff, eval_prod, map_prod, ConvolutionGrid.coeff]
  apply Finset.prod_congr rfl
  intro i _
  simp only [primeAxisActiveCoeff, quadraticCoeff, binomialCoeff, binomial, eval_mul]
  split_ifs <;> simp

local notation "O₂" => CyclotomicCoefficients TwoLocalQuadratic

variable {σ : Type*} [Fintype σ] {M : ℕ} {p : σ → ℕ} [∀ i, Fact (p i).Prime]
  {hM : Odd M} {hp : ∀ i, p i % 4 = 3} {h7 : ∀ i, 7 ≤ p i}
  (a : ∀ i, AtTwoPrimeAxis M (p i) hM (hp i) (h7 i))

/-- The nonscalar subproduct has common split-point transforms whose multiplication
law is the cyclic grid's actual sector law. The empty subset is included. -/
theorem exists_atTwoSectorTransforms (r : ℕ) (hr : 0 < r) (S : Finset σ) :
    let H := 2*r + 2*Fintype.card σ
    let φ := algebraMap (O₂ M) (IntegralJet M r)
    let m := fun i : S => (p i.val-1)/2
    let ζ := fun i : S => (a i.val).jetRoot H
    ∃ T : BlockProductTransforms (O₂ M) S r H,
      (∀ i, Pairwise fun j k => IsUnit (T.quadraticNodes i j - T.quadraticNodes i k)) ∧
      ∀ x y, T.output m ζ (T.input m ζ x * T.input m ζ y) =
        multiply (ConvolutionGrid.coeff fun i : S => primeAxisActiveCoeff (m := m i)
          (φ (((p i.val + 1)/4 : ℕ) : O₂ M)) (φ ((a i.val).beta : O₂ M))) x y := by
  classical
  intro H φ m ζ
  let := atTwoJet_nontrivial hM.pos hr
  let ρ (i : S) : O₂ M := ((p i.val + 1)/4 : ℕ)
  let β (i : S) : (O₂ M)ˣ := (a i.val).beta
  let g := algebraMap (O₂ M) (IntegralJet M H)
  have hwidth (i : S) (l : ℕ) := (primeAxis_jet_units M l (hp i.val)).2.1
  have hdisc (i : S) : IsUnit (1 - 4 * φ (ρ i)) := by
    simpa [φ, ρ] using (primeAxis_jet_units M r (hp i.val)).2.2
  have hζ (i : S) : (ζ i)^(m i) = 1 := by
    simp only [ζ, AtTwoPrimeAxis.jetRoot, m, ← map_pow, AtTwoPrimeAxis.root_pow, map_one]
  have hsep (i : S) : Pairwise fun j k : Fin (m i) =>
      IsUnit ((ζ i : IntegralJet M H)^j.val - (ζ i : IntegralJet M H)^k.val) := by
    intro j k hjk
    simpa [ζ, AtTwoPrimeAxis.jetRoot, g] using ((a i.val).separated j k hjk).map g
  have hm (i : S) : 0 < m i := by dsimp [m]; have := h7 i.val; omega
  obtain ⟨T, hu, he⟩ := exists_blockProductTransforms r (Fintype.card σ) hr
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective) ρ β m hm
    (fun i => hwidth i r) hdisc ζ hζ (fun i => hwidth i H) hsep
  refine ⟨T, hu, fun x y => ?_⟩
  rw [he]
  simp only [eval_integralCoeff_atOne]
  rfl

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoAxisJetWords
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Protected Fourier transforms on a prime axis of the two-local jet -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.AtTwoPrimeAxis

/-- The forward and inverse transforms on one half-length prime axis have common
logarithmic depth, using the separated ternary roots in the coefficient tower. -/
theorem jetRoot_words {M p : ℕ} [Fact p.Prime] {hM : Odd M} {hp : p % 4 = 3}
    {hp7 : 7 ≤ p} (a : AtTwoPrimeAxis M p hM hp hp7) (h B : ℕ)
    (hle : (p-1)/2 ≤ B) (h3 : ∀ j, 3^j ≤ 8*B → 3^j ∣ M) :
    let m := (p-1)/2
    let D := 6400*(1 + Nat.clog 2 (2+B))
    OccupiedWord (Fin (13*m)) D (dftMatrix m (a.jetRoot h : IntegralJet M h)) ∧
    OccupiedWord (Fin (13*m)) D (dftMatrix m (a.jetRoot h : IntegralJet M h))⁻¹ := by
  intro m D
  let φ := algebraMap (CyclotomicCoefficients TwoLocalQuadratic M) (IntegralJet M h)
  have hs : Pairwise fun i k : Fin m =>
      IsUnit ((a.jetRoot h : IntegralJet M h)^i.val - (a.jetRoot h : IntegralJet M h)^k.val) := by
    intro i k hik
    simpa [jetRoot, φ] using (a.separated i k hik).map φ
  have roots (j : ℕ) (hj : 3^j ≤ 8*B) : IsUnit ((3^j : ℕ) : IntegralJet M h) ∧
      ∃ u : (IntegralJet M h)ˣ, u^(3^j) = 1 ∧
        Pairwise fun i k : Fin (3^j) => IsUnit ((u : IntegralJet M h)^i.val - (u : IntegralJet M h)^k.val) := by
    obtain ⟨u, _, hu, hsep⟩ := integralJet_axisRoot hM (h3 j hj) h
    exact ⟨isUnit_odd_inIntegralJet _ _ (hM.of_dvd_nat (h3 j hj)), u, hu, hsep⟩
  have pos : 0 < m := by dsimp [m]; omega
  rw [← geometricMatrix_eq_dftMatrix]
  constructor
  · exact protectedFourier_word_up_to (Or.inr rfl) pos hle roots (integralJet_unit_split M h)
      (a.jetRoot h).isUnit hs (Or.inl rfl)
  · exact protectedFourier_word_up_to (Or.inr rfl) pos hle roots (integralJet_unit_split M h)
      (a.jetRoot h).isUnit hs (Or.inr rfl)

end Deformation.AtTwoPrimeAxis

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_AtTwoEndpointSector
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Two-local circuits for the actual prime-sector product

The two coordinate circuits use the same split and transport nodes that give
the sector multiplication law. Ternary padding supplies their axis transforms
up to the common width bound.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Polynomial
open scoped Classical

local notation "O₂" => CyclotomicCoefficients TwoLocalQuadratic
local notation "φ₂" => algebraMap TwoLocalBase TwoLocalQuadratic
local notation "ω₂" => AdjoinRoot.root (cyclotomic 3 TwoLocalBase)

variable {σ : Type} [Fintype σ] {M : ℕ} {p : σ → ℕ} [∀ i, Fact (p i).Prime]
  {hM : Odd M} {hp : ∀ i, p i % 4 = 3} {h7 : ∀ i, 7 ≤ p i}
  (a : ∀ i, AtTwoPrimeAxis M (p i) hM (hp i) (h7 i))

/-- Both base-ring stage bounds and the exact sector product hold for one
choice of common input map and linear output map, on any subset of axes. -/
theorem atTwo_sector_stages {β C : ℝ} (r B cutoff : ℕ) (hr : 0 < r) (S : Finset σ)
    (hwidth : ∀ i, (p i-1)/2 ≤ B) (h3 : ∀ j, 3^j ≤ 8*B → 3^j ∣ M)
    (hcH : 2*M.totient*(2*r+2*Fintype.card σ) ≤ cutoff)
    (hshear : IntegralShearBound β C) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    let H := 2*r + 2*Fintype.card σ
    let φ := algebraMap (O₂ M) (IntegralJet M r)
    let m := fun i : S => (p i.val-1)/2
    let ζ := fun i : S => (a i.val).jetRoot H
    let w := Fintype.card (Address m)
    let D := 6400*(1+Nat.clog 2 (2+B))
    let short := atTwoWordCost M.totient r w cutoff 37 β C
    let long := atTwoWordCost M.totient H (14*w) cutoff (243*D+37) β C
    ∃ T : BlockProductTransforms (O₂ M) S r H,
      (∀ x y, T.output m ζ (T.input m ζ x * T.input m ζ y) =
        multiply (ConvolutionGrid.coeff fun i : S => primeAxisActiveCoeff (m := m i)
          (φ (((p i.val + 1)/4 : ℕ) : O₂ M)) (φ ((a i.val).beta : O₂ M))) x y) ∧
      JetStage φ₂ ω₂ (cyclotomic M TwoLocalQuadratic) M.totient r H (T.input m ζ)
        (short + w*(8*(M.totient : ℝ)*r*(1+Real.logb 2 r)*convolutionEnvelope cutoff) + long) ∧
      JetStage φ₂ ω₂ (cyclotomic M TwoLocalQuadratic) M.totient H r (T.output m ζ)
        (long + w*(8*(M.totient : ℝ)*H*(1+Real.logb 2 H)*convolutionEnvelope cutoff) + short) := by
  intro H φ m ζ w D short long
  obtain ⟨T, hu, hproduct⟩ := exists_atTwoSectorTransforms a r hr S
  have hwords (i : S) := (a i.val).jetRoot_words H B (hwidth i.val) h3
  have hm (i : S) : 0 < m i := by
    have := h7 i.val
    dsimp [m]
    omega
  have hrH : r ≤ H := by dsimp [H]; omega
  refine ⟨T, hproduct, ?_⟩
  exact T.atTwo_stages m ζ hM.pos hr (hr.trans_le hrH)
    ((Nat.mul_le_mul_left (2*M.totient) hrH).trans hcH) hcH hm hu
    (fun i => (hwords i).1) (fun i => (hwords i).2) hshear hβ hC

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_AtTwoGridAssembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete pair of transforms for the two-local convolution grid -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Deformation Polynomial Matrix
open scoped BigOperators Classical

local notation "φ₂" => algebraMap TwoLocalBase TwoLocalQuadratic
local notation "ω₂" => AdjoinRoot.root (cyclotomic 3 TwoLocalBase)
local notation "O₂" => CyclotomicCoefficients TwoLocalQuadratic

variable {σ : Type} [Fintype σ] {p : σ → ℕ} [∀ i, Fact (p i).Prime]
  {M n r B s : ℕ} {β C : ℝ} {hM : Odd M} {hp : ∀ i, p i % 4 = 3} {h7 : ∀ i, 7 ≤ p i}

/-- The actual input and output circuits on all prime addresses. The same
input circuit is used for both operands. Its two evaluations and the decoder
satisfy the normalized work estimate simultaneously. -/
theorem assembleAtTwoGrid (a : ∀ i, AtTwoPrimeAxis M (p i) hM (hp i) (h7 i))
    (hwidth : ∀ i, (p i-1)/2 ≤ B) (h3 : ∀ k, 3^k ≤ 8*B → 3^k ∣ M)
    (hr : 0 < r) (hd : Fintype.card σ ≤ r)
    (hcH : 2*M.totient*(2*r+2*Fintype.card σ) ≤ s)
    (hNn : ∏ i, p i ≤ n) (hB : 6 ≤ B)
    (ht : IntegralShearBound β C) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    HasGridProductCircuits φ₂ ω₂ (cyclotomic M TwoLocalQuadratic) (∀ i, ZMod (p i)) M.totient r
      (fun _ : Σ S : Finset σ, ∀ i : S, Fin 2 × Fin ((p i.val-1)/2) =>
        2*r+2*Fintype.card σ)
      (3*(3*AtTwoCost.wordConstant C β+192)*(((∏ i, p i : ℕ):ℝ)*M.totient*r)*
        AtTwoCost.rate n r s B β) := by
  let H := 2*r+2*Fintype.card σ
  let e := M.totient
  let D := 6400*(1+Nat.clog 2 (2+B))
  let m (S : Finset σ) (i : S) := (p i.val-1)/2
  let ζ (S : Finset σ) (i : S) := (a i.val).jetRoot H
  let w := AtTwoCost.sectorWidth p
  let short (S : Finset σ) := atTwoWordCost e r (w S) s 37 β C
  let long (S : Finset σ) := atTwoWordCost e H (14*w S) s (243*D+37) β C
  let shift (S : Finset σ) (j : ℕ) := (w S : ℝ)*(8*(e : ℝ)*j*(1+Real.logb 2 j)*convolutionEnvelope s)
  let b (S : Finset σ) := short S + shift S r + long S
  let c (S : Finset σ) := long S + shift S H + short S
  let P := atTwoPrimeGridCost β C B (∏ i, p i) e r s
  have hrH : r ≤ H := by dsimp [H]; omega
  have hH : 0 < H := hr.trans_le hrH
  have hHr : H ≤ 4*r := by dsimp [H]; omega
  have he := Nat.totient_pos.mpr hM.pos
  have hs : 0 < s := (by positivity : 0 < 2*M.totient*H).trans_le hcH
  have hN : 0 < ∏ i, p i := Finset.prod_pos (fun i _ => by have := h7 i; omega)
  have hn := hN.trans_le hNn
  obtain ⟨hF,hV⟩ := atTwo_primeGrid_circuits a hwidth h3 hr
    ((Nat.mul_le_mul_left _ hrH).trans hcH) ht hβ hC
  choose T hprod hf hg using fun S => atTwo_sector_stages a r B s hr S hwidth h3 hcH ht hβ hC
  let f (S : Finset σ) := (T S).input (m S) (ζ S)
  let g (S : Finset σ) := (T S).output (m S) (ζ S)
  have hbc (S : Finset σ) := by
    obtain ⟨hw,hwn⟩ := AtTwoCost.atTwoSector_card_pos_le p hp S
    exact AtTwoCost.endpointCosts_le (e := e) hn hs hB hβ hC hw (hwn.trans hNn)
      hr hH hHr (le_rfl : D ≤ _)
  have hw := AtTwoCost.weighted_cost_le p hp hN hNn hn hs hB hβ hC
    (le_rfl : P ≤ _) (le_rfl : P ≤ _) (b := b) (c := c) (fun S => (hbc S).1) (fun S => (hbc S).2)
  have h := exists_sectorProductCircuits (sectorEquiv (K := fun i => Fin 2 × Fin ((p i-1)/2)))
    hF hV (f := f) (g := g) (b := b) (c := c) hf hg (by
      intro x y z hz
      apply atTwo_grid_recover a (algebraMap (O₂ M) (IntegralJet M r)) x y z
      intro S
      exact (hz S).trans (hprod S _ _))
  obtain ⟨u,v,q,t,inMap,outMap,hprice,hq,ht',hprod'⟩ := h
  exact ⟨u,v,q,t,inMap,outMap,hprice.trans hw,hq,ht',hprod'⟩

end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_AtTwoJetPowerBasis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Power coordinates of a truncated monogenic jet algebra -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Module Polynomial

noncomputable section

variable {S : Type*} [CommRing S] {m : S[X]} {e : ℕ}
    (hm : m.Monic) (hd : m.natDegree = e) (he : 0 < e) (r : ℕ)

/-- Packing a jet array preserves its coefficients in the transposed order. -/
theorem jetPowerBasis_repr_value (x : JetArray S e r) (j : Fin e × Fin r) :
    (jetPowerBasis hm hd he r).repr (jetQuotientValue m x) j = x (j.2, j.1) := by
  change (jetPowerBasis hm hd he r).repr (jetArrayEquiv hm hd he r x) j = _
  simp [jetPowerBasis, Basis.repr_reindex_apply, -Basis.repr_reindex, Prod.swap]

/-- Each basis vector is a coefficient-generator power times a jet-variable power. -/
theorem jetPowerBasis_apply (j : Fin e × Fin r) :
    jetPowerBasis hm hd he r j =
      algebraMap (AdjoinRoot m) (JetQuotient m r) (AdjoinRoot.root m)^j.1.val *
        AdjoinRoot.root (X^r)^j.2.val := by
  rw [jetPowerBasis, Basis.reindex_apply, Basis.coe_ofEquivFun]
  change jetQuotientValue m (Pi.single (j.2,j.1) 1) = _
  rw [jetQuotientValue_eq_sum, Finset.sum_eq_single (j.2,j.1)]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

end
end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionPacking
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.openConvBilinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing ordinary convolution into a cyclic jet algebra

The three indices enumerate powers of a cyclotomic generator, the truncated
jet variable, and the cyclic variable. Inputs use only the lower half of each
range. Products of occupied monomials stay inside the basis, and coordinates
of equal mixed-radix address are added to recover the ordinary convolution.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

private lemma packingAddress_addDigits {e r N : ℕ}
    (v w : Address (halfRadix e) (halfRadix r) (halfRadix N)) :
    packingAddress e r (addDigits v w) = packingAddress e r v + packingAddress e r w := by
  dsimp [packingAddress, addDigits, addHalfDigits]
  ring

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {n e r N : ℕ}

private theorem gather_basis (b : Module.Basis (Fin e × Fin r × Fin N) R A) (k : ℕ) (p : Address e r N) :
    gatherConvolutionOutput b k (b p) = if packingAddress e r p = k then 1 else 0 := by
  classical
  unfold gatherConvolutionOutput
  rw [LinearMap.sum_apply, Finset.sum_eq_single p]
  · split <;> simp_all [Module.Basis.coord_apply]
  · intro j _ hj
    split <;> simp_all [Module.Basis.coord_apply]
  · simp

/-- On three power bases the only multiplications performed during packing
remain below every relation. This applies directly to the cyclotomic, jet,
and cyclic powers, even when their unused high coordinates satisfy relations. -/
theorem gather_packed_product (b : Module.Basis (Fin e × Fin r × Fin N) R A)
    (u v w : A) (hb : ∀ i, b i = u^i.1.val * v^i.2.1.val * w^i.2.2.val)
    (he : 0 < e) (hr : 0 < r) (hcap : 8*n ≤ e*r*N) (x y : Fin n → R) (k : Fin (2*n-1)) :
    gatherConvolutionOutput b k
      (packConvolutionInput b he hr hcap x * packConvolutionInput b he hr hcap y) =
      openConv R n x y k := by
  classical
  let digits := unpackDigits he hr (halfRadix_capacity hcap)
  have hprod (i j : Fin n) : b (widenDigits (digits i)) * b (widenDigits (digits j)) =
      b (addDigits (digits i) (digits j)) := by
    simp only [hb, widenDigits, addDigits, addHalfDigits, Fin.val_castLE, pow_add]
    ring
  unfold packConvolutionInput openConv
  rw [Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul]
  change x i * y j * (gatherConvolutionOutput b k) (b (widenDigits (digits i)) * b (widenDigits (digits j))) = _
  rw [hprod, gather_basis, packingAddress_addDigits, packingAddress_unpackDigits,
    packingAddress_unpackDigits]
  split <;> simp_all

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGather
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear cost of mixed-radix input packing and output gathering -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

/-- All sums grouped by a common address are obtained in at most one gate
per input. Empty fibers give zero readouts. -/
theorem exists_gather_circuit {R I O : Type*} [Semiring R] [Fintype I] [DecidableEq O] (key : I → O) :
    ∃ s ≤ Fintype.card I, ∃ p : Circuit R I O s, ∀ x o,
      p.eval x o = ∑ i, if key i = o then x i else 0 := by
  classical
  have aux (S : Finset I) : ∃ s ≤ S.card, ∃ p : Program R I s, ∀ o,
      Available p (fun x ↦ ∑ i ∈ S, if key i = o then x i else 0) := by
    induction S using Finset.induction with
    | empty => exact ⟨0, by simp, .nil, fun o => ⟨.zero, by simp [Readout.eval]⟩⟩
    | @insert i S hi ih =>
      obtain ⟨s, hs, p, h⟩ := ih
      have hin : Available p (fun x => x i) := ⟨.scaled 1 (.inl i), by simp [Readout.eval]⟩
      obtain ⟨t, ht, q, hkeep, hnew⟩ := available_combine p 1 1 hin (h (key i))
      refine ⟨t, by rw [Finset.card_insert_of_notMem hi]; omega, q, ?_⟩
      intro o
      by_cases he : key i = o
      · subst o
        simpa only [Finset.sum_insert hi, ite_true, if_true, eq_self, one_mul] using hnew
      · simpa only [Finset.sum_insert hi, ite_eq_right he, zero_add] using hkeep _ (h o)
  obtain ⟨s, hs, p, hp⟩ := aux Finset.univ
  choose outs houts using hp
  exact ⟨s, hs, ⟨p, outs⟩, fun x o => houts o x⟩

/-- Reading only the coefficients of interest costs no extra gates. -/
theorem exists_convolutionGather_circuit (R : Type*) [CommRing R] (e r N n : ℕ) :
    ∃ s ≤ e*r*N, ∃ p : Circuit R (Fin e × Fin r × Fin N) (Fin (2*n-1)) s, ∀ x k,
      p.eval x k = ∑ j, if packingAddress e r j = k.val then x j else 0 := by
  obtain ⟨s, hs, p, hp⟩ := exists_gather_circuit (R := R) (packingAddress e r (e' := e) (r' := r) (N' := N))
  refine ⟨s, ?_, ⟨p.program, fun k => p.output k.val⟩, fun x k => hp x k.val⟩
  simpa [Nat.mul_assoc] using hs

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_AtTwoGridPacking
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mixed-radix packing on the grid of prime cyclic axes

The cyclic factor in the packing is the additive group algebra of the whole
CRT grid. Its coordinate product is exactly cyclic convolution, and the
integer exponents in the packing basis map to the same residue on every axis.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Module
open scoped BigOperators Classical

noncomputable section

variable {R J G : Type*} [CommRing R] [CommRing J] [Algebra R J] [AddCommMonoid G]
  {e r N n : ℕ}

omit [AddCommMonoid G] in
theorem packingBasis_apply (b : Basis (Fin e × Fin r) R J) (E : Fin N ≃ G)
    (j : Fin e × Fin r × Fin N) :
    packingBasis b E j = AddMonoidAlgebra.single (E j.2.2) (b (j.1,j.2.1)) := by
  simp [packingBasis, Basis.smulTower_apply]

omit [AddCommMonoid G] in
/-- Reading group coefficients directly in the mixed-radix basis. -/
theorem packingBasis_repr (b : Basis (Fin e × Fin r) R J) (E : Fin N ≃ G)
    (v : AddMonoidAlgebra J G) (j : Fin e × Fin r × Fin N) :
    (packingBasis b E).repr v j = b.repr (v.coeff (E j.2.2)) (j.1,j.2.1) := by
  simp [packingBasis, Basis.smulTower_repr, AddMonoidAlgebra.basis]

/-- The product in the grid group algebra agrees with the bilinear cyclic
convolution used in the prime-axis tensor transformation. -/
theorem coeff_mul_cyclicProduct [Fintype G] (x y : AddMonoidAlgebra J G) :
    ⇑(x*y).coeff = cyclicProduct (R := J) x.coeff y.coeff := by
  funext g
  rw [AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum_fintype _ _ (by intro i; simp)]
  apply Finset.sum_congr rfl
  intro i _
  exact Finsupp.sum_fintype _ _ (fun j => by simp)

theorem primeResidues_apply {ι : Type*} [Fintype ι] (p : ι → ℕ) [NeZero (∏ i, p i)]
    (cop : Pairwise (Function.onFun Nat.Coprime p)) (k : Fin (∏ i, p i)) :
    primeResidues p cop k = k.val • (1 : ∀ i, ZMod (p i)) := by
  have hfin (a : ℕ) [NeZero a] (k : Fin a) : ZMod.finEquiv a k = (k.val : ZMod a) := by
    cases a with
    | zero => exact False.elim ((NeZero.ne 0) rfl)
    | succ a => exact (Fin.cast_val_eq_self k).symm
  change ZMod.prodEquivPi p cop (ZMod.finEquiv _ k) = _
  rw [hfin, map_natCast]
  simp [nsmul_eq_mul]

end
end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyGather
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.openConvBilinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Recovering open convolution from quadratic coordinates

The product in the mixed-radix monomial basis has one coefficient in the
quadratic algebra at each address. Gathering the first base-ring coordinates
recovers ordinary convolution, since the sum in the quadratic algebra belongs
to the image of the base ring.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open scoped BigOperators

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra S A]
variable {n E r N : ℕ}

/-- A quadratic encoding with unique coordinates permits the mixed-radix gather
to read only the constant coordinate of each entry. -/
theorem exists_quadraticGather_circuit (φ : R →+* S) (η : S)
    (hinj : Function.Injective (fun t : Fin 2 → R => φ (t 0) + η * φ (t 1)))
    (b : Module.Basis (Fin E × Fin r × Fin N) S A)
    (u v w : A) (hb : ∀ i, b i = u^i.1.val * v^i.2.1.val * w^i.2.2.val)
    (he : 0 < E) (hr : 0 < r) (hcap : 8*n ≤ E*r*N) :
    ∃ s ≤ E*r*N, ∃ p : Circuit R ((Fin E × Fin r × Fin N) × Fin 2) (Fin (2*n-1)) s,
      ∀ (x y : Fin n → R) (z : (Fin E × Fin r × Fin N) × Fin 2 → R),
      (∀ i, φ (z (i,0)) + η * φ (z (i,1)) =
        b.repr (packConvolutionInput b he hr hcap (φ ∘ x) *
          packConvolutionInput b he hr hcap (φ ∘ y)) i) →
      ∀ k, p.eval z k = openConv R n x y k := by
  classical
  obtain ⟨s, hs, q, hq⟩ := exists_convolutionGather_circuit R E r N n
  refine ⟨s, hs, q.rewire (fun i => (1,(i,0))) (fun k => (1,k)), ?_⟩
  intro x y z hz k
  let coords : Fin 2 → R := fun d =>
    ∑ i : Fin E × Fin r × Fin N, if packingAddress E r i = k.val then z (i,d) else 0
  let target : Fin 2 → R := fun d => if d = 0 then openConv R n x y k else 0
  have henc : φ (coords 0) + η * φ (coords 1) = φ (target 0) + η * φ (target 1) := by
    simp only [target, ite_true, if_true, one_ne_zero, ite_false, if_false, map_zero, mul_zero, add_zero,
      openConv_map]
    rw [← gather_packed_product b u v w hb he hr hcap (φ ∘ x) (φ ∘ y) k]
    simp only [coords, map_sum, apply_ite φ, map_zero, Finset.mul_sum,
      ← Finset.sum_add_distrib, gatherConvolutionOutput, LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp_all [Module.Basis.coord_apply]
  have h := congrFun (hinj henc) 0
  simpa only [Circuit.eval_rewire, one_mul, hq, coords, target, ite_true, if_true] using h

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyPacking
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Mixed-radix packing into quadratic coordinates -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section

open scoped Classical

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra S A]
variable {n e r N : ℕ}

/-- Decoding the routed coordinates gives the power-basis coefficients of the
packed operand after scalar extension. -/
theorem quadraticPackingCircuit_decode (φ : R →+* S) (η : S)
    (b : Module.Basis (Fin e × Fin r × Fin N) S A)
    (he : 0 < e) (hr : 0 < r) (hcap : 8*n ≤ e*r*N) (x : Fin n → R)
    (j : Fin e × Fin r × Fin N) :
    QuadraticDescent.decode φ η ((quadraticPackingCircuit he hr hcap).eval x) j =
      b.repr (packConvolutionInput b he hr hcap (φ ∘ x)) j := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [QuadraticDescent.decode, quadraticPackingCircuit, Circuit.eval, ite_true, if_true,
    ite_eq_right h10, Readout.eval, map_zero, mul_zero, add_zero,
    packConvolutionInput, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, Function.comp_apply]
  by_cases h : ∃ i, packingInputPosition he hr hcap i = j
  · rw [dite_eq_left h, Finset.sum_eq_single h.choose]
    · simp [h.choose_spec]
    · intro i _ hi
      have hn : packingInputPosition he hr hcap i ≠ j := fun hj =>
        hi ((packingInputPosition he hr hcap).injective (hj.trans h.choose_spec.symm))
      simp [hn]
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    · simp
    · intro i _
      simp [show packingInputPosition he hr hcap i ≠ j from fun H => h ⟨i,H⟩]

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_JetOpenAssemblyTransforms
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From the multiplication transforms to a protected open list

The transforms start and end in the quadratic coordinates of the three power
bases. Input packing, the split products, and output gathering then give a single
localized open list. The estimates retain the child lengths and all linear costs.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial
open scoped BigOperators

variable {R S A U B : Type*} [CommRing R] [CommRing S] [CommRing A] [Algebra S A]
variable {e h : B → ℕ} {a d : ℕ}

variable [Fintype B] {n E r N : ℕ}

/-- A product transform on the mixed-radix packing gives a common-encoder open
formula for the ordinary product. The gather costs at most one gate per address. -/
theorem exists_packedOpenConvolution (φ : R →+* S) (η : S)
    (hcoord : Function.Injective (fun u : Fin 2 → R => φ (u 0) + η * φ (u 1)))
    (m : B → S[X]) (jets : ∀ b, JetCircuitsOver φ η (m b) (e b) (h b))
    (basis : Module.Basis (Fin E × Fin r × Fin N) S A) (u v w : A)
    (hb : ∀ i, basis i = u^i.1.val * v^i.2.1.val * w^i.2.2.val)
    (hE : 0 < E) (hr : 0 < r) (hcap : 8*n ≤ E*r*N)
    (forward : Circuit R ((Fin E × Fin r × Fin N) × Fin 2) (JetBlockInput e h) a)
    (backward : Circuit R (JetBlockOutput e h) ((Fin E × Fin r × Fin N) × Fin 2) d)
    (correct : RecoversAlgebraProduct φ η m basis forward backward) :
    ∃ p : OpenConvolution R n (B × Fin 3) (jetBlockLength e h), p.RealizesMultiple 1 ∧
      p.linearCost ≤ 2*a+d+E*r*N+∑ b, JetAssembly.blockCost (e b) (h b) := by
  obtain ⟨g, hg, gather, hgather⟩ := exists_quadraticGather_circuit φ η hcoord
    basis u v w hb hE hr hcap
  let pack := quadraticPackingCircuit (R := R) hE hr hcap
  obtain ⟨l, hl, extract, hextract⟩ := circuit_comp pack forward
  obtain ⟨t, ht, recover, hrecover⟩ := circuit_comp backward gather
  have H : RecoversFromJetProducts φ η m extract recover := by
    intro x y z hz k
    rw [hrecover]
    apply hgather x y (backward.eval z)
    apply correct _ _ (pack.eval x) (pack.eval y)
      (quadraticPackingCircuit_decode φ η basis hE hr hcap x)
      (quadraticPackingCircuit_decode φ η basis hE hr hcap y) z
    simpa only [hextract] using hz
  obtain ⟨p,hp,hcost⟩ := exists_openConvolution_of_jetBlocks φ η m jets extract recover H
  refine ⟨p,hp,?_⟩
  simp only [JetAssembly.blockCost, ← Nat.add_assoc] at hcost ⊢
  omega

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_DyadicPackedAssembly
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From multiplication on CRT grid coefficients to an open convolution

Packing uses the two monogenic coordinates of a jet followed by the CRT address.
The internal transforms use the CRT address first and the jet coordinates in operand
order. The two changes of wire labels are free. -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Module Polynomial
open scoped BigOperators Classical

noncomputable section

variable {R S G B : Type*} [CommRing R] [CommRing S] [AddCommMonoid G] [Fintype G] [Fintype B]
  {n e r N a d : ℕ} {H : B → ℕ}

/-- Run the grid transforms on their jet arrays, with the mixed-radix input/output
order and the three-child decoder order required by the open convolution constructor. -/
theorem exists_openConvolution_of_grid (φ : R →+* S) (η : S)
    (hcoord : Function.Injective (fun u : Fin 2 → R => φ (u 0) + η * φ (u 1)))
    (M : S[X]) (jet : ∀ b, JetCircuitsOver φ η M e (H b))
    (b : Basis (Fin e × Fin r) S (JetQuotient M r)) (u v : JetQuotient M r)
    (hb : ∀ i j, b (i,j) = u^i.val*v^j.val)
    (hdec : ∀ (x : (Fin r × Fin e) × Fin 2 → R) (z : JetQuotient M r),
      jetOperandValue φ η M x = z ↔
        ∀ i : Fin e × Fin r, QuadraticDescent.decode φ η (fun j => x ((j.1.2,j.1.1),j.2)) i =
          b.repr z i)
    (E : Fin N ≃ G) (g : G) (hE : ∀ k : Fin N, E k = k.val • g)
    (he : 0 < e) (hr : 0 < r) (hcap : 8*n ≤ e*r*N)
    (q : Circuit R (G × ((Fin r × Fin e) × Fin 2)) (JetBlockInput (fun _ : B => e) H) a)
    (t : Circuit R (JetBlockInput (fun _ : B => e) H) (G × ((Fin r × Fin e) × Fin 2)) d)
    (f : (G → JetQuotient M r) → ∀ b, JetQuotient M (H b))
    (j : (∀ b, JetQuotient M (H b)) → G → JetQuotient M r)
    (hf : ∀ x b, jetBlockValue φ η (fun _ => M) (q.eval x) b = f (jetOperandArray φ η M x) b)
    (hj : ∀ x, jetOperandArray φ η M (t.eval x) = j (jetBlockValue φ η (fun _ => M) x))
    (hh : ∀ x y, j (f x * f y) = cyclicProduct x y) :
    ∃ p : OpenConvolution R n (B × Fin 3) (jetBlockLength (fun _ => e) H), p.RealizesMultiple 1 ∧
      p.linearCost ≤ 2*a+d+e*r*N+∑ b, JetAssembly.blockCost e (H b) := by
  let packed := packingBasis b E
  let wire (t : G × ((Fin r × Fin e) × Fin 2)) := ((t.2.1.2,t.2.1.1,E.symm t.1),t.2.2)
  let unWire (t : (Fin e × Fin r × Fin N) × Fin 2) := (E t.1.2.2,(t.1.2.1,t.1.1),t.2)
  let q' := q.rewire (fun i => (1,wire i)) (fun i => (1,i))
  let uWire (i : JetBlockInput (fun _ : B => e) H) : JetBlockOutput (fun _ => e) H :=
    ⟨i.1,(i.2.2,i.2.1.1),i.2.1.2⟩
  let t' := t.rewire (fun i => (1,uWire i)) (fun i => (1,unWire i))
  refine exists_packedOpenConvolution φ η hcoord (fun _ => M) jet packed
    (AddMonoidAlgebra.single 0 u) (AddMonoidAlgebra.single 0 v) (AddMonoidAlgebra.single g 1)
    ?_ he hr hcap q' t' ?_
  · intro i
    rw [show packed i = _ from packingBasis_apply b E i, hb, hE]
    simp [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single]
  intro X Y x y hx hy z hz i
  have row (X : AddMonoidAlgebra (JetQuotient M r) G) (x) (hx : ∀ i,
      QuadraticDescent.decode φ η x i = packed.repr X i) :
      jetOperandArray φ η M (x ∘ wire) = X.coeff := by
    funext k
    apply (hdec _ _).2
    intro t
    have hr := hx (t.1,t.2,E.symm k)
    simpa only [packed, packingBasis_repr, E.apply_symm_apply, QuadraticDescent.decode, wire,
      Function.comp_apply] using hr
  have readInput (x) (i : B) : jetBlockValue φ η (fun _ => M) (q'.eval x) i =
      f (jetOperandArray φ η M (x ∘ wire)) i := by
    have hq : q'.eval x = q.eval (x ∘ wire) := by
      funext k
      simp [q', Circuit.eval_rewire, Function.comp_def]
    rw [hq, hf]
  have hz' : jetBlockValue φ η (fun _ => M) (z ∘ uWire) = f X.coeff * f Y.coeff := by
    funext b
    have his := hz b
    rw [readInput, readInput, row _ _ hx, row _ _ hy] at his
    rw [jetOutputValueOver_eq_jetQuotientValue] at his
    exact his
  have ret := hj (z ∘ uWire)
  rw [hz', hh, ← coeff_mul_cyclicProduct] at ret
  have hr := (hdec _ _).1 (congrFun ret (E i.2.2)) (i.1,i.2.1)
  simpa only [packed, packingBasis_repr, t', unWire, QuadraticDescent.decode, Circuit.eval_rewire,
    Function.comp_def, one_mul] using hr

end
end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_AtTwoPackedOpen
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The protected open convolution at two

The cyclotomic jet transforms recover multiplication on a product of prime
cyclic groups. Number the grid by CRT and use the monomial jet coordinates
to pack both operands and gather the product. -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Deformation Polynomial
open scoped Classical BigOperators

local notation "φ₂" => algebraMap TwoLocalBase TwoLocalQuadratic
local notation "ω₂" => AdjoinRoot.root (cyclotomic 3 TwoLocalBase)

private theorem cyclicProduct_instance_independent {R G : Type*} [CommSemiring R]
    [Add G] (f g : Fintype G) (d d' : DecidableEq G) (x y : G → R) :
    @cyclicProduct R _ G f _ d x y = @cyclicProduct R _ G g _ d' x y := by
  cases Subsingleton.elim f g
  cases Subsingleton.elim d d'
  rfl

private theorem adjoinRoot_nontrivial_of_monic_Q556_p0 {R : Type*} [CommRing R] [Nontrivial R]
    {f : Polynomial R} (hf : f.Monic) (h : 0 < f.degree) : Nontrivial (AdjoinRoot f) := by
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top, hf.isUnit_iff]
  rintro rfl
  simp at h

/-- From the charged product circuits on the prime grid, form a common-operand
open convolution over the two-local ring. The transform budget is preserved
explicitly for the subsequent packing estimate. -/
theorem exists_openConvolution_of_atTwoGrid {σ B : Type*} [Fintype σ] [Fintype B]
    (p : σ → ℕ) [∀ i, Fact (p i).Prime] (cop : Pairwise (Function.onFun Nat.Coprime p))
    {n M r : ℕ} (hM : 0 < M) (hr : 0 < r) {H : B → ℕ} (hH : ∀ b, 0 < H b)
    (hcap : 8*n ≤ M.totient*r*(∏ i, p i)) {cost : ℝ}
    (grid : HasGridProductCircuits φ₂ ω₂ (cyclotomic M TwoLocalQuadratic) (∀ i, ZMod (p i))
      M.totient r H cost) :
    ∃ a d : ℕ, ((2*a+d : ℕ) : ℝ) ≤ cost ∧
      ∃ q : OpenConvolution TwoLocalBase n (B × Fin 3) (jetBlockLength (fun _ => M.totient) H),
        q.RealizesMultiple 1 ∧ q.linearCost ≤ 2*a+d+M.totient*r*(∏ i, p i)+
          ∑ b, JetAssembly.blockCost M.totient (H b) := by
  classical
  let : Nontrivial TwoLocalQuadratic :=
    adjoinRoot_nontrivial_of_monic_Q556_p0 (cyclotomic.monic 3 TwoLocalBase)
      (degree_cyclotomic_pos 3 _ (by decide))
  let : NeZero (∏ i, p i) := ⟨Finset.prod_ne_zero_iff.mpr fun i _ => (Fact.out : (p i).Prime).ne_zero⟩
  let m := cyclotomic M TwoLocalQuadratic
  have hm : m.Monic := cyclotomic.monic _ _
  have hd : m.natDegree = M.totient := natDegree_cyclotomic _ _
  have he := Nat.totient_pos.mpr hM
  let b := jetPowerBasis hm hd he r
  have hdec (x : (Fin r × Fin M.totient) × Fin 2 → TwoLocalBase) (z : JetQuotient m r) :
      jetOperandValue φ₂ ω₂ m x = z ↔ ∀ i : Fin M.totient × Fin r,
        QuadraticDescent.decode φ₂ ω₂ (fun j => x ((j.1.2,j.1.1),j.2)) i = b.repr z i := by
    have h (i : Fin M.totient × Fin r) : b.repr (jetOperandValue φ₂ ω₂ m x) i =
        QuadraticDescent.decode φ₂ ω₂ (fun j => x ((j.1.2,j.1.1),j.2)) i :=
      jetPowerBasis_repr_value hm hd he r _ i
    constructor
    · rintro rfl i
      exact (h i).symm
    · intro hz
      exact b.repr.injective (DFunLike.ext _ _ fun i => (h i).trans (hz i))
  obtain ⟨a, d, q, t, f, j, hcost, hf, hj, hh⟩ := grid
  refine ⟨a, d, hcost, exists_openConvolution_of_grid φ₂ ω₂ atTwoCoefficientEncoding_bijective.injective
    m (fun i => atTwoJetCircuitsOver hM (hH i)) b _ _ (fun i k => jetPowerBasis_apply hm hd he r (i,k))
    hdec (primeResidues p cop) 1 (primeResidues_apply p cop) he hr hcap q t f j hf hj ?_⟩
  exact fun x y => (hh x y).trans (cyclicProduct_instance_independent _ _ _ _ _ _)

end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.Jacobsthal_Primes_IntervalPrimesDefinition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace Erdos970

section

namespace Erdos970Dependency.SiegelWalfisz
open Finset

theorem mem_intervalPrimes (x H : ℝ) (q : ℕ) (r : ℤ) (p : ℕ) :
    p ∈ intervalPrimes x H q r ↔
      p.Prime ∧ x < (p:ℝ) ∧ (p:ℝ) ≤ x+H ∧ Int.ModEq (q:ℤ) (p:ℤ) r := by
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le ?_),h⟩
    exact (Nat.le_floor_iff (le_max_right _ _)).mpr (h.2.2.1.trans (le_max_left _ _))

end Erdos970Dependency.SiegelWalfisz

end

end Erdos970

end OAI
end

section
-- module Solutions.OAIQ556U.Jacobsthal_Primes_PrimeIntervalFlags
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! q556 top-down cut: OpenAI's PrimeIntervalFlags with only its first section (the elementary
counting and logarithmic-integral lemmas the Fourier upper bound uses). Its later sections rest on
PrimeNumberTheoremAnd and are not ported. `logarithmicIntegral` is OpenAI's definition from
Jacobsthal/Primes/PrimeCountAbel (which imports PrimeNumberTheoremAnd), restated here under its own
name. -/

namespace OAI

namespace Erdos970

section

namespace Erdos970Dependency.SiegelWalfisz
open _root_.Finset _root_.MeasureTheory
open scoped Topology
open ErdosPrimeInputs.PrimeCountAbel (logarithmicIntegral)

lemma intervalPrimes_eq_sdiff {u v : ℝ} (hu : 0 ≤ u) (q : ℕ) (r : ℤ) :
    intervalPrimes u (v-u) q r = intervalPrimes 0 v q r \ intervalPrimes 0 u q r := by
  ext p
  simp only [mem_sdiff,mem_intervalPrimes,zero_add,add_sub_cancel]
  constructor
  · rintro ⟨hp,hlo,hhi,hm⟩
    refine ⟨⟨hp,by linarith,hhi,hm⟩,?_⟩
    rintro ⟨_,_,hpu,_⟩
    linarith
  · rintro ⟨⟨hp,h0,hhi,hm⟩,hnot⟩
    refine ⟨hp,?_,hhi,hm⟩
    by_contra h
    exact hnot ⟨hp,h0,le_of_not_gt h,hm⟩

lemma intervalPrimes_count_sub {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (q : ℕ) (r : ℤ) :
    ((intervalPrimes u (v-u) q r).card:ℝ) =
      ((intervalPrimes 0 v q r).card:ℝ)-((intervalPrimes 0 u q r).card:ℝ) := by
  have hs : intervalPrimes 0 u q r ⊆ intervalPrimes 0 v q r := by
    intro p hp
    obtain ⟨hpr,h0,hpu,hm⟩ := (mem_intervalPrimes _ _ _ _ _).mp hp
    exact (mem_intervalPrimes _ _ _ _ _).mpr ⟨hpr,h0,by linarith,hm⟩
  rw [intervalPrimes_eq_sdiff hu,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]

lemma inv_log_intervalIntegrable {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (fun t:ℝ => 1/Real.log t) volume u v := by
  apply ContinuousOn.intervalIntegrable_of_Icc huv
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hl0 : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
  exact ContinuousAt.continuousWithinAt (by fun_prop)

lemma logarithmicIntegral_sub {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    logarithmicIntegral v-logarithmicIntegral u = ∫ t in u..v, 1/Real.log t := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (inv_log_intervalIntegrable (by norm_num) hu) (inv_log_intervalIntegrable hu huv)
  unfold logarithmicIntegral
  linarith

lemma logarithmicIntegral_sub_lower {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    (v-u)/Real.log v ≤ logarithmicIntegral v-logarithmicIntegral u := by
  have hv1 : 1 < v := by linarith
  rw [logarithmicIntegral_sub hu huv]
  calc
    _ = ∫ _t in u..v, 1/Real.log v := by simp <;> ring
    _ ≤ _ := intervalIntegral.integral_mono_on huv (by simp)
      (inv_log_intervalIntegrable hu huv) (fun t ht => by
        have ht1 : 1 < t := by linarith [ht.1]
        have hl : Real.log t ≤ Real.log v := Real.log_le_log (by linarith) ht.2
        exact one_div_le_one_div_of_le (Real.log_pos ht1) hl)

end Erdos970Dependency.SiegelWalfisz

end

end Erdos970

end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionDyadicProgressions
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Dyadic prime counts in small arithmetic progressions

Apply the project's Siegel–Walfisz theorem at both ends of the dyadic
interval. The same estimate with modulus one compares each progression
directly with the total number of primes in that interval.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Filter Real
open Erdos970.Erdos970Dependency.SiegelWalfisz
open Erdos970.ErdosPrimeInputs.PrimeCountAbel (logarithmicIntegral)

private theorem axisShiftFibre_one (B : ℕ) : axisShiftFibre B 1 = dyadicAxisPrimes B := by
  simp [axisShiftFibre]

private theorem axisShiftFibre_eq_interval (B q : ℕ) :
    axisShiftFibre B q = intervalPrimes ((B : ℝ)/2) (B - (B : ℝ)/2) q 1 := by
  ext p
  simp only [axisShiftFibre, mem_filter, mem_dyadicAxisPrimes, mem_intervalPrimes, add_sub_cancel]
  constructor
  · rintro ⟨⟨hp, hlo, hhi⟩, hmod⟩
    refine ⟨hp, ?_, by exact_mod_cast hhi, ?_⟩
    · exact (div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : B < p * 2))
    · have h := ((Nat.modEq_iff_dvd' hp.one_le).mpr hmod).symm
      exact_mod_cast Int.natCast_modEq_iff.mpr h
  · rintro ⟨hp, hlo, hhi, hmod⟩
    refine ⟨⟨hp, ?_, by exact_mod_cast hhi⟩, ?_⟩
    · have hh := (div_lt_iff₀ (by norm_num)).mp hlo
      have : B < p * 2 := by exact_mod_cast hh
      omega
    · apply (Nat.modEq_iff_dvd' hp.one_le).mp
      apply Nat.ModEq.symm
      apply Int.natCast_modEq_iff.mp
      exact_mod_cast hmod

/-- A common error bound covers both the ordinary dyadic count and all
progressions of prime modulus at most the fourth power of the logarithm. -/
theorem eventually_dyadicPrimeProgression_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
      (B : ℝ) / (4 * log B) ≤ (dyadicAxisPrimes B).card ∧
      ∀ l : ℕ, l.Prime → 3 ≤ l → (l : ℝ) ≤ (log B) ^ 4 →
        ((axisShiftFibre B l).card : ℝ) ≤
          (dyadicAxisPrimes B).card / ((l : ℝ) - 1) + C * B / (log B) ^ 6 := by
  obtain ⟨K, X₀, hK, hX₀, hsw⟩ := siegel_walfisz 6 6 (by norm_num) (by norm_num)
  refine ⟨66 * K, by positivity, ?_⟩
  have hL : Tendsto (fun B : ℕ => log (B : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually_ge_atTop (max 8 (132 * K)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * X₀)] with B hLB hXB
  let X := (B : ℝ)
  let L := log X
  have hL8 : 8 ≤ L := (le_max_left ..).trans hLB
  have hlarge : 132 * K ≤ L := (le_max_right ..).trans hLB
  have hLpos : 0 < L := by linarith
  have hx : X₀ ≤ X / 2 := by dsimp [X] <;> linarith
  have hXpos : 0 < X := by linarith
  have hlogHalf : L / 2 ≤ log (X / 2) := by
    rw [log_div hXpos.ne' (by norm_num)]
    change L / 2 ≤ L - log 2
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hhalf : 0 < L / 2 := by positivity
  have hpow : L ^ 4 ≤ (L / 2) ^ 6 := by
    have hs : 64 ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 8)]
    nlinarith only [mul_le_mul_of_nonneg_left hs (pow_nonneg hLpos.le 4)]
  let D := logarithmicIntegral X - logarithmicIntegral (X / 2)
  let E := 33 * K * X / L ^ 6
  have hE : 0 ≤ E := by dsimp [E] <;> positivity
  have herr (q : ℕ) (hq : 0 < q) (hb : (q : ℝ) ≤ L ^ 4) :
      |((axisShiftFibre B q).card : ℝ) - D / q.totient| ≤ E := by
    have estimate (t : ℝ) (ht : X₀ ≤ t) (hlt : (q : ℝ) ≤ (log t) ^ (6 : ℕ)) :
        |((intervalPrimes 0 t q 1).card : ℝ) - logarithmicIntegral t / q.totient| ≤
          K * t / (log t) ^ (6 : ℕ) := by
      have h := hsw t ht q 1 hq isCoprime_one_left (by simpa using hlt)
      simpa using h
    have hhalfBound := hb.trans (hpow.trans (pow_le_pow_left₀ hhalf.le hlogHalf 6))
    have hfullBound := hb.trans (hpow.trans (pow_le_pow_left₀ hhalf.le (show L / 2 ≤ L by linarith) 6))
    have eX := estimate X (by linarith) hfullBound
    have eY := estimate (X / 2) hx hhalfBound
    have hhalfError : K * (X / 2) / (log (X / 2)) ^ (6 : ℕ) ≤ 32 * K * X / L ^ 6 := calc
      _ ≤ K * (X / 2) / (L / 2) ^ (6 : ℕ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hhalf.le hlogHalf _)
      _ = _ := by rw [div_pow]; ring
    rw [axisShiftFibre_eq_interval, intervalPrimes_count_sub (by positivity) (show X / 2 ≤ X by linarith)]
    change |(_ - _) - (logarithmicIntegral X - logarithmicIntegral (X / 2)) / _| ≤ E
    rw [sub_div]
    calc
      _ = |(((intervalPrimes 0 X q 1).card : ℝ) - logarithmicIntegral X / q.totient) -
          (((intervalPrimes 0 (X / 2) q 1).card : ℝ) - logarithmicIntegral (X / 2) / q.totient)| := by
            congr 1
            ring
      _ ≤ _ := (abs_sub ..).trans <| (add_le_add eX (eY.trans hhalfError)).trans (by dsimp [E, L]; ring_nf; rfl)
  have hone := herr 1 (by decide) (by simpa using (one_le_pow₀ (n := 4) (show 1 ≤ L by linarith)))
  simp only [axisShiftFibre_one, Nat.totient_one, Nat.cast_one, div_one, abs_le] at hone
  constructor
  · have hli : (X - X / 2) / L ≤ D := logarithmicIntegral_sub_lower (by linarith) (by linarith)
    have hscale : 132 * K ≤ L ^ 5 := hlarge.trans (by
      have := one_le_pow₀ (n := 4) (show 1 ≤ L by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left this hLpos.le])
    have he : E ≤ X / (4 * L) := by
      dsimp [E]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul_of_nonneg_right hscale (mul_nonneg hXpos.le hLpos.le)
      nlinarith only [hh]
    change X / (4 * L) ≤ _
    have hh : (X - X / 2) / L = 2 * (X / (4 * L)) := by ring
    linarith only [hh, hli, hone.1, he]
  · intro l hl hl₃ hlB
    have he := (abs_le.mp (herr l hl.pos hlB)).2
    rw [Nat.totient_prime hl, Nat.cast_sub hl.one_le, Nat.cast_one] at he
    have hden : (1 : ℝ) ≤ (l : ℝ) - 1 := by
      have : (3 : ℝ) ≤ l := by exact_mod_cast hl₃
      linarith
    have hd := div_le_div_of_nonneg_right (show D ≤ (dyadicAxisPrimes B).card + E by linarith only [hone.1])
      (by linarith : 0 ≤ (l : ℝ) - 1)
    rw [add_div] at hd
    have hEdiv := div_le_self hE hden
    have hh : 66 * K * B / (log B) ^ 6 = 2 * E := by dsimp [E, L, X] <;> ring
    linarith only [hh, hd, he, hEdiv]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionAtTwoProgression
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Filter Real
open Erdos970.Erdos970Dependency.SiegelWalfisz
open Erdos970.ErdosPrimeInputs.PrimeCountAbel (logarithmicIntegral)

private lemma atTwoDyadicPrimes_eq_interval {B : ℕ} (hB : 12 ≤ B) :
    atTwoDyadicPrimes B = intervalPrimes ((B : ℝ) / 2) (B - (B : ℝ) / 2) 4 3 := by
  ext p
  simp only [atTwoDyadicPrimes, mem_filter, mem_dyadicAxisPrimes, mem_intervalPrimes,
    add_sub_cancel]
  constructor
  · rintro ⟨⟨hp, hlo, hhi⟩, hmod, _⟩
    refine ⟨hp, (div_lt_iff₀ (by norm_num)).mpr ?_, by exact_mod_cast hhi, ?_⟩
    · exact_mod_cast (by omega : B < p * 2)
    · exact_mod_cast Int.natCast_modEq_iff.mpr (show Nat.ModEq 4 p 3 from hmod)
  · rintro ⟨hp, hlo, hhi, hmod⟩
    have hh : B < p * 2 := by exact_mod_cast (div_lt_iff₀ (by norm_num)).mp hlo
    have hm : Nat.ModEq 4 p 3 := Int.natCast_modEq_iff.mp (by exact_mod_cast hmod)
    exact ⟨⟨hp, by omega, by exact_mod_cast hhi⟩, hm, by omega⟩

/-- The dyadic interval eventually contains logarithmic mass at least `B/32`
from primes congruent to three modulo four. -/
theorem atTwoDyadicPrimes_log_mass : ∀ᶠ B : ℕ in atTop,
    (B : ℝ) / 32 ≤ ∑ p ∈ atTwoDyadicPrimes B, log p := by
  obtain ⟨K, X₀, hK, hX₀, hsw⟩ := siegel_walfisz 1 2 (by norm_num) (by norm_num)
  have ht : Tendsto (fun B : ℕ => log (B : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (max 8 (64 * K)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * X₀),
    eventually_ge_atTop 12] with B hlog hX hB
  let X := (B : ℝ)
  let L := log X
  have hL8 : 8 ≤ L := (le_max_left ..).trans hlog
  have hLlarge : 64 * K ≤ L := (le_max_right ..).trans hlog
  have hx : X₀ ≤ X / 2 := by dsimp [X] <;> linarith
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < L := by linarith
  have hhalf : L / 2 ≤ log (X / 2) := by
    rw [log_div hXpos.ne' (by norm_num)]
    change L / 2 ≤ L - log 2
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have est (t : ℝ) (ht₀ : X₀ ≤ t) (htL : L / 2 ≤ log t) :
      |((intervalPrimes 0 t 4 3).card : ℝ) - logarithmicIntegral t / 2| ≤
        t / (32 * log t) := by
    have hlogt : 0 < log t := by linarith
    have herr := hsw t ht₀ 4 3 (by decide) ⟨-1, 1, by norm_num⟩ (by simp <;> linarith)
    have hφ : Nat.totient 4 = 2 := by decide
    simp only [hφ, Nat.cast_ofNat, rpow_two] at herr
    refine herr.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_)
    have hKt : 32 * K ≤ log t := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hKt (mul_nonneg (show 0 ≤ t by linarith) hlogt.le)]
  have hi := (abs_le.mp (est X (by linarith) (by dsimp [L] <;> linarith))).1
  have lo := (abs_le.mp (est (X / 2) hx hhalf)).2
  have hloErr : (X / 2) / (32 * log (X / 2)) ≤ X / (32 * L) := by
    apply (div_le_div_iff₀ (by nlinarith) (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hhalf hXpos.le]
  have hli := logarithmicIntegral_sub_lower (u := X / 2) (v := X) (by linarith) (by linarith)
  have hcard : X / (16 * L) ≤ (atTwoDyadicPrimes B).card := by
    rw [atTwoDyadicPrimes_eq_interval hB, intervalPrimes_count_sub (by positivity) (show X / 2 ≤ X by linarith)]
    change -(X / (32 * L)) ≤ _ at hi
    have hscale : (X - X / 2) / log X = 8 * (X / (16 * L)) := by dsimp [L] <;> ring
    have herr : X / (32 * L) = (X / (16 * L)) / 2 := by ring
    have hnon : 0 ≤ X / (16 * L) := by positivity
    linarith only [hi, lo, hloErr, hli, hscale, herr, hnon]
  calc
    (B : ℝ) / 32 = X / (16 * L) * (L / 2) := by change X / 32 = _; field_simp [hLpos.ne'] <;> ring
    _ ≤ (atTwoDyadicPrimes B).card * (L / 2) := by gcongr
    _ = ∑ _p ∈ atTwoDyadicPrimes B, L / 2 := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have hlo := (mem_dyadicAxisPrimes.mp (mem_filter.mp hp).1).2.1
      apply hhalf.trans (log_le_log (by positivity) ?_)
      apply (div_le_iff₀ (by norm_num)).mpr
      dsimp [X]
      exact_mod_cast (by omega : B ≤ p * 2)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.JointDickman_Arithmetic_DivisorSumReindex
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Reindexing a finite divisor sum over its two factors -/
namespace JointDickman
open Finset

lemma sum_Ioc_divisors_reindex {R : Type*} [AddCommMonoid R]
    (G : ℕ → ℕ → R) (X : ℕ) :
    (∑ n ∈ Ioc 0 X, ∑ d ∈ n.divisors, G d (n/d)) =
      ∑ d ∈ Ioc 0 X, ∑ k ∈ Ioc 0 (X/d), G d k := by
  have hprod : (∑ n ∈ Ioc 0 X, ∑ d ∈ n.divisors, G d (n/d)) =
      ∑ x ∈ (Ioc 0 X ×ˢ Ioc 0 X).filter (fun x => x.1*x.2 ≤ X), G x.1 x.2 := by
    calc
      _ = ∑ n ∈ Ioc 0 X, ∑ x ∈ (Ioc 0 X ×ˢ Ioc 0 X).filter
          (fun x => x.1*x.2=n), G x.1 x.2 := by
        apply sum_congr rfl
        intro n hn
        rw [←Nat.sum_divisorsAntidiagonal G,
          Nat.divisorsAntidiagonal_eq_prod_filter_of_le (mem_Ioc.mp hn).1.ne' (mem_Ioc.mp hn).2]
      _ = _ := by
        simp_rw [sum_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro x hx
        obtain ⟨hx1,hx2⟩ := mem_product.mp hx
        have hpos : 0 < x.1*x.2 := Nat.mul_pos (mem_Ioc.mp hx1).1 (mem_Ioc.mp hx2).1
        simp [hpos,eq_comm]
  rw [hprod,sum_filter,sum_product]
  apply sum_congr rfl
  intro d hd
  simp only [sum_ite,not_le,sum_const_zero,add_zero]
  congr 1
  ext k
  simp only [mem_filter,mem_Ioc]
  have hd0 := (mem_Ioc.mp hd).1
  constructor
  · rintro ⟨⟨hk0,hkX⟩,hmul⟩
    exact ⟨hk0,(Nat.le_div_iff_mul_le hd0).mpr (by simpa [mul_comm] using hmul)⟩
  · rintro ⟨hk0,hkdiv⟩
    have hmul := (Nat.le_div_iff_mul_le hd0).mp hkdiv
    exact ⟨⟨hk0,hkdiv.trans (Nat.div_le_self _ _)⟩,by simpa [mul_comm] using hmul⟩

end JointDickman

end OAI
end

section
-- module Solutions.OAIQ556U.JointDickman_Amplification_GcdReciprocalMean
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A logarithmic bound for a gcd-weighted reciprocal-square sum -/
namespace JointDickman
open Finset

lemma reciprocal_square_initial_sum (X : ℕ) :
    (∑ k ∈ Ioc 0 X, 1/(k:ℝ)^2) ≤ 2 := by
  have he : Ioc 0 X = Ioo 0 (X+1) := by
    ext k
    simp only [mem_Ioc,mem_Ioo]
    omega
  rw [he]
  simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 (X+1))

lemma reciprocal_initial_sum (q : ℕ) :
    (∑ r ∈ Ioc 0 q, 1/(r:ℝ)) ≤ 1+Real.log q := by
  have he : Ioc 0 q = Icc 1 q := by
    ext r
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [he]
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div] using
    harmonic_le_one_add_log q

end JointDickman

end OAI
end

section
-- module Solutions.OAIQ556U.JointDickman_Amplification_ReciprocalTail
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Quantitative reciprocal-square tails

The error in the independent-product replacement is controlled by the tail
of all integers; no prime number theorem is needed here.
-/

namespace JointDickman

open Finset

theorem sum_reciprocal_square_tail (Q : Finset ℕ) {N : ℕ} (hN : N ≠ 0)
    (hQ : ∀ q ∈ Q, N < q) : (∑ q ∈ Q, 1 / (q : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  let M := max N (Q.sup id)
  have hsub : Q ⊆ Ioc N M := by
    intro q hq
    exact mem_Ioc.mpr ⟨hQ q hq, (le_sup (f := id) hq).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ q ∈ Ioc N M, 1 / (q : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _ ≤ 1 / (N : ℝ) - 1 / (M : ℝ) := by
      simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α := ℝ) hN (le_max_left _ _))
    _ ≤ _ := sub_le_self _ (by positivity)

end JointDickman

end OAI
end

section
-- module Solutions.OAIQ556U.JointDickman_Amplification_LogProductBounds
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Finite logarithmic errors for prime-product normalizations

The quadratic logarithmic error is summable above the lower prime cutoff.
The inverse factors in the exact Bernoulli product mass are controlled
separately by a reciprocal sum over the selected primes.
-/

namespace JointDickman

open Finset

theorem log_one_sub_add_error {x : ℝ} (hx : 0 ≤ x) (hxhalf : x ≤ 1 / 2) :
    |Real.log (1 - x) + x| ≤ 2 * x ^ 2 := by
  have habs : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have h := Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x) + x| ≤ x ^ 2 / (1 - x) := by
    simpa [abs_of_nonneg hx, add_comm] using h
  have hden : 0 < 1 - x := by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]

/-- The exact odds correction is bounded by an exponential of the
selected reciprocal mass, uniformly in the number of allowed primes. -/
theorem inverse_product_le_exp {ι : Type*} (P : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ P, 0 ≤ x i ∧ x i ≤ 1 / 2) :
    (∏ i ∈ P, (1 - x i)⁻¹) ≤ Real.exp (2 * ∑ i ∈ P, x i) := by
  have hpoint (i : ι) (hi : i ∈ P) : (1 - x i)⁻¹ ≤ Real.exp (2 * x i) := by
    have hpos : 0 < 1 - x i := by linarith [(hx i hi).2]
    have herr := log_one_sub_add_error (hx i hi).1 (hx i hi).2
    have hlog : Real.log ((1 - x i)⁻¹) ≤ 2 * x i := by
      rw [Real.log_inv]
      have hmul := mul_nonneg (hx i hi).1 (show 0 ≤ 1 - 2 * x i by linarith [(hx i hi).2])
      nlinarith [(abs_le.mp herr).1]
    calc
      _ = Real.exp (Real.log ((1 - x i)⁻¹)) := (Real.exp_log (inv_pos.mpr hpos)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlog
  calc
    _ ≤ ∏ i ∈ P, Real.exp (2 * x i) := Finset.prod_le_prod
      (fun i hi => inv_nonneg.mpr (by linarith [(hx i hi).2])) hpoint
    _ = Real.exp (∑ i ∈ P, 2 * x i) := (Real.exp_sum P (fun i => 2 * x i)).symm
    _ = _ := by rw [← mul_sum]

end JointDickman

end OAI
end

section
-- module Solutions.OAIQ556U.JointDickman_Arithmetic_TotientLogBound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Totient denominators on the major arcs -/

namespace JointDickman
open Filter Finset
open scoped Topology

theorem totient_eq_prime_product_real (q : ℕ) :
    (q.totient : ℝ) = q*∏ p ∈ q.primeFactors, (1-1/(p : ℝ)) := by
  have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
    Rat.cast_one,Rat.cast_inv,one_div] using h

end JointDickman

end OAI
end

section
-- module Solutions.OAIQ556U.JointDickman_Arithmetic_TotientDivisorBound
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A divisor majorant for the totient correction -/
namespace JointDickman
open Finset

lemma prime_subset_reciprocal_product_le_divisors {n : ℕ} (hn : 0 < n) :
    (∏ p ∈ n.primeFactors, (1+1/(p:ℝ))) ≤
      ∑ d ∈ n.divisors, 1/(d:ℝ) := by
  classical
  rw [prod_one_add]
  let e := fun S : Finset ℕ => ∏ p ∈ S, p
  have hi : Set.InjOn e n.primeFactors.powerset := by
    intro S hS T hT he
    change S ∈ n.primeFactors.powerset at hS
    change T ∈ n.primeFactors.powerset at hT
    have hSP := mem_powerset.mp hS
    have hTP := mem_powerset.mp hT
    have hpS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hSP hp)
    have hpT : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hTP hp)
    have he' := congrArg Nat.primeFactors he
    simpa only [e,Nat.primeFactors_prod hpS,Nat.primeFactors_prod hpT] using he'
  have him : n.primeFactors.powerset.image e ⊆ n.divisors := by
    intro d hd
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨
      (prod_dvd_prod_of_subset S n.primeFactors id (mem_powerset.mp hS)).trans
        (Nat.prod_primeFactors_dvd n),hn.ne'⟩
  apply sum_le_sum_of_injOn e hi him
  · intro S hS
    dsimp [e]
    simp only [Nat.cast_prod,one_div,prod_inv_distrib]
    exact le_rfl
  · intro d hd _
    positivity

lemma totient_ratio_prime_product {n : ℕ} (hn : 0 < n) :
    (n:ℝ)/n.totient = ∏ p ∈ n.primeFactors, (1-1/(p:ℝ))⁻¹ := by
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < 1-1/(p:ℝ) := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hprod : 0 < ∏ p ∈ n.primeFactors, (1-1/(p:ℝ)) := prod_pos hfactor
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [totient_eq_prime_product_real,prod_inv_distrib]
  field_simp

/-- The absolute constant is uniform in n. This is the divisor expansion
needed when summing a rational phase with weight n/φ(n). -/
theorem totient_ratio_le_divisor_reciprocals {n : ℕ} (hn : 0 < n) :
    (n:ℝ)/n.totient ≤ Real.exp 2 * ∑ d ∈ n.divisors, 1/(d:ℝ) := by
  have hp2 (p : ℕ) (hp : p ∈ n.primeFactors) : (2:ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hx (p : ℕ) (hp : p ∈ n.primeFactors) :
      0 ≤ 1/(p:ℝ)^2 ∧ 1/(p:ℝ)^2 ≤ 1/2 := by
    constructor
    · positivity
    · have hp' := hp2 p hp
      apply (div_le_iff₀ (sq_pos_of_pos (by linarith : (0:ℝ) < p))).mpr
      nlinarith
  have hquad := inverse_product_le_exp n.primeFactors (fun p => 1/(p:ℝ)^2) hx
  have hsum : (∑ p ∈ n.primeFactors, 1/(p:ℝ)^2) ≤ 1 := by
    simpa using sum_reciprocal_square_tail n.primeFactors (N := 1) (by decide)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt)
  have hquad' : (∏ p ∈ n.primeFactors, (1-1/(p:ℝ)^2)⁻¹) ≤ Real.exp 2 :=
    hquad.trans (Real.exp_le_exp.mpr (by linarith))
  have he (p : ℕ) (hp : p ∈ n.primeFactors) :
      (1-1/(p:ℝ))⁻¹ = (1+1/(p:ℝ))*(1-1/(p:ℝ)^2)⁻¹ := by
    have hp' := hp2 p hp
    have hp0 : (p:ℝ) ≠ 0 := by linarith
    have h1 : 1-1/(p:ℝ) ≠ 0 := by
      have hh := (div_lt_one (by linarith : (0:ℝ) < p)).mpr (by linarith : (1:ℝ) < p)
      linarith
    have h2 : 1-1/(p:ℝ)^2 ≠ 0 := by linarith [(hx p hp).2]
    have hid : (1-1/(p:ℝ))*(1+1/(p:ℝ)) = 1-1/(p:ℝ)^2 := by
      field_simp
      ring
    rw [←div_eq_mul_inv]
    apply (eq_div_iff h2).mpr
    rw [←hid,←mul_assoc,inv_mul_cancel₀ h1,one_mul]
  rw [totient_ratio_prime_product hn]
  calc
    _ = (∏ p ∈ n.primeFactors, (1+1/(p:ℝ))) *
        (∏ p ∈ n.primeFactors, (1-1/(p:ℝ)^2)⁻¹) := by
      rw [←prod_mul_distrib]
      exact prod_congr rfl he
    _ ≤ (∏ p ∈ n.primeFactors, (1+1/(p:ℝ))) * Real.exp 2 :=
      mul_le_mul_of_nonneg_left hquad' (prod_nonneg (fun p hp => by positivity))
    _ ≤ Real.exp 2 * ∑ d ∈ n.divisors, 1/(d:ℝ) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (prime_subset_reciprocal_product_le_divisors hn) (Real.exp_pos 2).le

end JointDickman

end OAI
end

section
-- module Solutions.OAIQ556U.JointDickman_Arithmetic_TotientWeightedKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Replacing the totient weight by a divisor sum -/
namespace JointDickman
open Finset

theorem totient_weighted_sum_le_divisor_sum (F : ℕ → ℝ)
    (hF : ∀ n, 0 ≤ F n) (X : ℕ) :
    (∑ h ∈ Ioc 0 X, ((h:ℝ)/h.totient)*F h) ≤
      Real.exp 2 * ∑ d ∈ Ioc 0 X, (1/(d:ℝ)) * ∑ k ∈ Ioc 0 (X/d), F (d*k) := by
  have hpoint (h : ℕ) (hh : h ∈ Ioc 0 X) :
      ((h:ℝ)/h.totient)*F h ≤
        Real.exp 2 * ∑ d ∈ h.divisors, (1/(d:ℝ))*F (d*(h/d)) := by
    calc
      _ ≤ (Real.exp 2 * ∑ d ∈ h.divisors, 1/(d:ℝ))*F h :=
        mul_le_mul_of_nonneg_right (totient_ratio_le_divisor_reciprocals (mem_Ioc.mp hh).1) (hF h)
      _ = Real.exp 2 * ∑ d ∈ h.divisors, (1/(d:ℝ))*F (d*(h/d)) := by
        rw [mul_assoc,sum_mul]
        congr 1
        apply sum_congr rfl
        intro d hd
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  calc
    _ ≤ ∑ h ∈ Ioc 0 X, Real.exp 2 * ∑ d ∈ h.divisors, (1/(d:ℝ))*F (d*(h/d)) :=
      sum_le_sum hpoint
    _ = Real.exp 2 * ∑ d ∈ Ioc 0 X, ∑ k ∈ Ioc 0 (X/d), (1/(d:ℝ))*F (d*k) := by
      rw [←mul_sum]
      exact congrArg (fun x : ℝ => Real.exp 2*x)
        (sum_Ioc_divisors_reindex (fun d k => (1/(d:ℝ))*F (d*k)) X)
    _ = _ := by simp only [mul_sum]

end JointDickman

end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionTotientHarmonic
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The harmonic sum of reciprocal totients

In the divisor expansion of the totient correction, writing `h = d * k`
leaves a reciprocal square in `d` and a harmonic sum in `k`.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset

/-- The sum of `1 / φ(h)` up to `H` grows at most logarithmically. -/
theorem exists_reciprocal_totient_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      (∑ h ∈ Icc 1 H, (h.totient : ℝ)⁻¹) ≤ C * (1 + Real.log H) := by
  refine ⟨Real.exp 2 * 2, by positivity, ?_⟩
  intro H hH
  have hint : Icc 1 H = Ioc 0 H := by ext x; simp [Nat.lt_iff_add_one_le]
  rw [hint]
  have hsum := JointDickman.totient_weighted_sum_le_divisor_sum (fun k => 1 / (k : ℝ))
    (fun k => by positivity) H
  have hleft (h : ℕ) (hh : h ∈ Ioc 0 H) :
      (h : ℝ) / h.totient * (1 / (h : ℝ)) = (h.totient : ℝ)⁻¹ := by
    have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hh).1.ne'
    field_simp
  have hinner (d : ℕ) :
      (∑ k ∈ Ioc 0 (H / d), 1 / (k : ℝ)) ≤ 1 + Real.log H := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      (JointDickman.reciprocal_initial_sum H)
    exact Ioc_subset_Ioc le_rfl (Nat.div_le_self H d)
  have hterm (d : ℕ) :
      1 / (d : ℝ) * ∑ k ∈ Ioc 0 (H / d), 1 / ((d*k : ℕ) : ℝ) ≤
        1 / (d : ℝ)^2 * (1 + Real.log H) := by
    simp only [Nat.cast_mul, one_div, mul_inv]
    rw [← mul_sum, ← mul_assoc, ← mul_inv, ← sq]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hinner d) (by positivity)
  rw [sum_congr rfl hleft] at hsum
  calc
    _ ≤ _ := hsum
    _ ≤ Real.exp 2 * ∑ d ∈ Ioc 0 H, 1 / (d : ℝ)^2 * (1 + Real.log H) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => hterm d) (Real.exp_pos _).le
    _ = Real.exp 2 * ((∑ d ∈ Ioc 0 H, 1 / (d : ℝ)^2) * (1 + Real.log H)) := by rw [sum_mul]
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (JointDickman.reciprocal_square_initial_sum H)
        (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ H by exact_mod_cast hH)]))
        (Real.exp_pos _).le

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionShiftedPrimes
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Primes with smooth predecessors

The smoothness cutoff is real. We express the largest-prime-factor test by
quantifying over the finite set of prime divisors of the predecessor. The
Selberg estimate for the two linear polynomials is uniform in the cofactor.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology

section

lemma mem_smoothPredecessorPrimes {B η : ℝ} (hB : 0 ≤ B) {p : ℕ} :
    p ∈ smoothPredecessorPrimes B η ↔
      p.Prime ∧ 3 ≤ p ∧ (p : ℝ) ≤ B ∧
        ∀ q ∈ (p - 1).primeFactors, (q : ℝ) ≤ B ^ (1 - η) := by
  simp only [smoothPredecessorPrimes, mem_filter, mem_erase, Nat.mem_primesLE, Nat.le_floor_iff hB]
  constructor
  · rintro ⟨⟨hne, hpB, hp⟩, hs⟩
    exact ⟨hp, by have := hp.two_le; omega, hpB, hs⟩
  · rintro ⟨hp, hp₃, hpB, hs⟩
    exact ⟨⟨by omega, hpB, hp⟩, hs⟩

private lemma rough_card_le_pairs {B η : ℝ} (hB : 1 < B) :
    (roughPredecessorPrimes B η).card ≤
      ∑ h ∈ Icc 1 ⌊B ^ η⌋₊, (TotientAsymptotic.allShiftedPrimePairs h ⌈B / h⌉₊).card := by
  let pairs (h : ℕ) := TotientAsymptotic.allShiftedPrimePairs h ⌈B / h⌉₊
  let images (h : ℕ) := (pairs h).image (fun q ↦ h*q+1)
  have hsub : roughPredecessorPrimes B η ⊆ (Icc 1 ⌊B ^ η⌋₊).biUnion images := by
    intro p hp
    simp only [roughPredecessorPrimes, mem_filter] at hp
    obtain ⟨hp', q, hq, hbig⟩ := hp
    obtain ⟨hp₂, hp'⟩ := mem_erase.mp hp'
    obtain ⟨hpB, hprime⟩ := Nat.mem_primesLE.mp hp'
    obtain ⟨hqprime, ⟨h, heq⟩, _⟩ := Nat.mem_primeFactors.mp hq
    have he : h*q+1 = p := by rw [mul_comm, ← heq]; have := hprime.pos; omega
    have hh : 0 < h := by
      by_contra! hh
      have hz : h = 0 := by omega
      have := hprime.two_le
      simp [hz] at he
      omega
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh
    have hpR : (p : ℝ) ≤ B := (Nat.le_floor_iff (by linarith)).mp hpB
    have hm : (h : ℝ)*q ≤ B := by
      have : (↑(h*q+1) : ℝ) ≤ B := he ▸ hpR
      push_cast at this
      linarith
    have hfac : B ^ η * B ^ (1-η) = B := by
      rw [← Real.rpow_add (by linarith : 0 < B)]
      simp
    have hcut : (h : ℝ) ≤ B ^ η := by
      apply le_of_mul_le_mul_right (a := B ^ (1-η)) _ (Real.rpow_pos_of_pos (by linarith) _)
      rw [hfac]
      exact (mul_le_mul_of_nonneg_left hbig.le hhR.le).trans hm
    have hqcut : q ≤ ⌈B / h⌉₊ := by
      apply (Nat.cast_le (α := ℝ)).mp
      exact ((le_div_iff₀ hhR).mpr (by simpa [mul_comm] using hm)).trans (Nat.le_ceil _)
    apply mem_biUnion.mpr
    refine ⟨h, mem_Icc.mpr ⟨hh, Nat.le_floor hcut⟩, mem_image.mpr ⟨q, ?_, he⟩⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hqprime.one_le, hqcut⟩, hqprime, he.symm ▸ hprime⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ ↦ card_image_le))

private lemma pair_log_mass_le {B η C : ℝ} (hB : 1 < B) (hη : η ≤ 1/4) (hC : 0 < C)
    (hsieve : ∀ h : ℕ, 0 < h → ∀ X : ℕ, 2 ≤ X →
      ((TotientAsymptotic.allShiftedPrimePairs h X).card : ℝ) ≤
        C * X * ((h : ℝ)/h.totient) / (log X)^2)
    {h : ℕ} (hh : h ∈ Icc 1 ⌊B ^ η⌋₊) :
    ((TotientAsymptotic.allShiftedPrimePairs h ⌈B / h⌉₊).card : ℝ) * log B ≤
      8*C*B/log B * (h.totient : ℝ)⁻¹ := by
  obtain ⟨hh₁, hh₂⟩ := mem_Icc.mp hh
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh₁
  have hbpos : 0 < B := by linarith
  have hlog := log_pos hB
  have hexp : 0 < 1-η := by linarith
  have hcut : (h : ℝ) ≤ B ^ η := (Nat.le_floor_iff (Real.rpow_nonneg hbpos.le _)).mp hh₂
  have hpow : B ^ (1-η) ≤ B / h := by
    apply (le_div_iff₀ hhpos).mpr
    calc
      _ ≤ B ^ (1-η)*B ^ η := mul_le_mul_of_nonneg_left hcut (Real.rpow_nonneg hbpos.le _)
      _ = B := by rw [← Real.rpow_add hbpos]; simp
  let X := ⌈B / h⌉₊
  have hx : 1 < B / h := (Real.one_lt_rpow hB hexp).trans_le hpow
  have hx₁ : 1 < X := Nat.lt_ceil.mpr (by simpa using hx)
  have hxlog : log B / 2 ≤ log X := by
    have hhlog := log_le_log (Real.rpow_pos_of_pos hbpos _) (hpow.trans (Nat.le_ceil _))
    rw [log_rpow hbpos] at hhlog
    nlinarith [mul_nonneg (show 0 ≤ 1/2-η by linarith) hlog.le]
  have hxupper : (X : ℝ) ≤ 2*B/h := by
    have hl := Nat.ceil_lt_add_one (by linarith : 0 ≤ B / h)
    change (↑⌈B / h⌉₊ : ℝ) ≤ _
    rw [mul_div_assoc]
    linarith
  have hφ : (0 : ℝ) < h.totient := by exact_mod_cast Nat.totient_pos.mpr hh₁
  calc
    _ ≤ (C * X * ((h : ℝ)/h.totient) / (log X)^2) * log B :=
      mul_le_mul_of_nonneg_right (hsieve h hh₁ X hx₁) hlog.le
    _ ≤ (C * (2*B/h) * ((h : ℝ)/h.totient) / (log B/2)^2) * log B := by
      apply mul_le_mul_of_nonneg_right _ hlog.le
      apply div_le_div₀ (by positivity) _ (by positivity)
        (pow_le_pow_left₀ (by positivity) hxlog 2)
      gcongr
    _ = _ := by field_simp <;> ring

/-- The Selberg bound after summing over all possible cofactors. It controls the
number of discarded primes even when some of them are small. -/
theorem roughPredecessor_card_mul_log_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ B η : ℝ, 1 < B → 0 < η → η ≤ 1/4 →
      ((roughPredecessorPrimes B η).card : ℝ) * log B ≤ K*B*(η + 1/log B) := by
  obtain ⟨C, hC, hsieve⟩ := TotientAsymptotic.uniform_prime_pair_bound
  obtain ⟨D, hD, htot⟩ := exists_reciprocal_totient_sum_bound
  refine ⟨8*C*D, by positivity, ?_⟩
  intro B η hB hη hη'
  let H := ⌊B ^ η⌋₊
  have hbpos : 0 < B := by linarith
  have hlog := log_pos hB
  have hpow := Real.one_le_rpow hB.le hη.le
  have hH : 1 ≤ H := Nat.le_floor (by simpa using hpow)
  have hHlog : log H ≤ η*log B := by
    rw [← log_rpow hbpos]
    exact log_le_log (by exact_mod_cast hH) (Nat.floor_le (by positivity))
  have hcard : ((roughPredecessorPrimes B η).card : ℝ) ≤
      ∑ h ∈ Icc 1 H, ((TotientAsymptotic.allShiftedPrimePairs h ⌈B / h⌉₊).card : ℝ) := by
    exact_mod_cast rough_card_le_pairs (η := η) hB
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard hlog.le
    _ = _ := sum_mul ..
    _ ≤ ∑ h ∈ Icc 1 H, 8*C*B/log B * (h.totient : ℝ)⁻¹ :=
      sum_le_sum fun _ hh ↦ pair_log_mass_le hB hη' hC hsieve hh
    _ = _ := (mul_sum ..).symm
    _ ≤ 8*C*B/log B * (D*(1+log H)) := mul_le_mul_of_nonneg_left (htot H hH) (by positivity)
    _ ≤ 8*C*B/log B * (D*(1+η*log B)) := by gcongr
    _ = _ := by field_simp <;> ring

/-- The uniform estimate for the discarded logarithmic mass in
Lemma `poly:lem:elementary-supply`. -/
theorem roughPredecessor_mass_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ B η : ℝ, 1 < B → 0 < η → η ≤ 1/4 →
      (∑ p ∈ roughPredecessorPrimes B η, log p) ≤ K*B*(η + 1/log B) := by
  obtain ⟨K, hK, hcard⟩ := roughPredecessor_card_mul_log_bound
  refine ⟨K, hK, ?_⟩
  intro B η hB hη hη'
  have hbpos : 0 < B := by linarith
  calc
    _ ≤ (roughPredecessorPrimes B η).card * log B := by
      simpa using sum_le_card_nsmul (roughPredecessorPrimes B η) (fun p ↦ log p) (log B)
        (fun p hp ↦ by
          simp only [roughPredecessorPrimes, mem_filter, mem_erase, Nat.mem_primesLE] at hp
          obtain ⟨hpB, hprime⟩ := hp.1.2
          exact log_le_log (by exact_mod_cast hprime.pos) ((Nat.le_floor_iff hbpos.le).mp hpB))
    _ ≤ _ := hcard B η hB hη hη'

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_WorkingLengths
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coprime working lengths for the geometric-grid algorithm

A prefix of the available small primes is padded by a single radix power.
The chosen working length is within a factor of three of the requested
convolution length and all its factors are small and prime to the characteristic.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset Polynomial

/-- The field generated by a primitive `M`th root has degree at most `M` over
the base field, even when the cyclotomic polynomial is reducible there. -/
theorem working_cyclotomic_finrank_le (K : Type*) [Field K] {M : ℕ} [NeZero M] [NeZero (M : K)] :
    Module.finrank K (CyclotomicField M K) ≤ M := by
  let ζ := IsCyclotomicExtension.zeta M K (CyclotomicField M K)
  have hζ : IsPrimitiveRoot ζ M := IsCyclotomicExtension.zeta_spec M K _
  rw [(hζ.powerBasis K).finrank, hζ.powerBasis_dim K]
  have hd : minpoly K ζ ∣ (X ^ M - C (1 : K)) := minpoly.dvd K ζ (by simp [hζ.pow_eq_one])
  simpa only [natDegree_X_pow_sub_C] using Polynomial.natDegree_le_of_dvd hd (X_pow_sub_C_ne_zero (NeZero.pos _) (1 : K))

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionSmoothPacking
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing smooth prime axes with a common root order

The order is the product of the largest prime powers at most `8B` for
primes through the smoothness threshold. Its logarithm is sublinear in
the input logarithm, even after including the jet arithmetic overhead.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Real Finset Filter
open scoped BigOperators Topology

lemma smoothRootOrder_pos (B η : ℝ) : 0 < smoothRootOrder B η :=
  prod_pos fun _ hq ↦ Nat.pow_pos (Nat.mem_primesLE.mp hq).2.pos

/-- Every smooth integer through `8B` divides the common order. -/
lemma dvd_smoothRootOrder {B η : ℝ} {m : ℕ} (hm : 0 < m) (hmB : (m : ℝ) ≤ 8*B)
    (hs : ∀ q ∈ m.primeFactors, (q : ℝ) ≤ B ^ (1-η)) :
    m ∣ smoothRootOrder B η := by
  calc
    m = ∏ q ∈ m.primeFactors, q ^ m.factorization q := Nat.prod_primeFactors_pow_factorization hm.ne'
    _ ∣ ∏ q ∈ m.primeFactors, q ^ Nat.log q ⌊8*B⌋₊ := by
      apply prod_dvd_prod_of_dvd
      intro q hq
      apply pow_dvd_pow
      exact Nat.le_log_of_pow_le (Nat.prime_of_mem_primeFactors hq).one_lt
        ((Nat.ordProj_le q hm.ne').trans (Nat.le_floor hmB))
    _ ∣ smoothRootOrder B η := prod_dvd_prod_of_subset _ _ _ fun q hq ↦
      Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs q hq), Nat.prime_of_mem_primeFactors hq⟩

theorem predecessor_dvd_smoothRootOrder {B η : ℝ} (hB : 0 ≤ B) {p : ℕ}
    (hp : p ∈ smoothPredecessorPrimes B η) : p-1 ∣ smoothRootOrder B η := by
  obtain ⟨_, hp₃, hpB, hs⟩ := (mem_smoothPredecessorPrimes hB).mp hp
  apply dvd_smoothRootOrder (by omega) _ hs
  have : ((p-1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  linarith

theorem two_pow_dvd_smoothRootOrder {B η : ℝ} (hcut : 2 ≤ B ^ (1-η)) {k : ℕ}
    (hpow : ((2^k : ℕ) : ℝ) ≤ 8*B) : 2^k ∣ smoothRootOrder B η := by
  have hk := Nat.le_log_of_pow_le Nat.one_lt_two (Nat.le_floor hpow)
  apply (pow_dvd_pow 2 hk).trans
  exact dvd_prod_of_mem _ (Nat.mem_primesLE.mpr ⟨Nat.le_floor (by simpa using hcut), Nat.prime_two⟩)

theorem log_smoothRootOrder_le {B η : ℝ} (hB : 1 ≤ B) :
    log (smoothRootOrder B η) ≤ B ^ (1-η) * log (8*B) := by
  let P := Nat.primesLE ⌊B ^ (1-η)⌋₊
  have hcard : (P.card : ℝ) ≤ B ^ (1-η) := by
    have hsub : P ⊆ Icc 1 ⌊B ^ (1-η)⌋₊ := fun q hq ↦
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hq).2.one_le, (Nat.mem_primesLE.mp hq).1⟩
    have h : P.card ≤ ⌊B ^ (1-η)⌋₊ := by simpa using card_le_card hsub
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  have hf : 1 ≤ ⌊8*B⌋₊ := Nat.le_floor (by push_cast <;> linarith)
  rw [smoothRootOrder, Nat.cast_prod, log_prod (fun q hq ↦ by
    exact_mod_cast (Nat.pow_pos (Nat.mem_primesLE.mp hq).2.pos).ne')]
  calc
    _ ≤ P.card * log (8*B) := by
      simpa using sum_le_card_nsmul P (fun q ↦ log ((q ^ Nat.log q ⌊8*B⌋₊ : ℕ) : ℝ)) (log (8*B))
        (fun q hq ↦ log_le_log (by exact_mod_cast Nat.pow_pos (Nat.mem_primesLE.mp hq).2.pos)
          ((Nat.cast_le.mpr (Nat.pow_log_le_self q (by omega : ⌊8*B⌋₊ ≠ 0))).trans
            (Nat.floor_le (by linarith))))
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (log_nonneg (by linarith))

theorem tendsto_smoothPackingCutoff {c : ℝ} (hc : 0 < c) :
    Tendsto (fun T ↦ (smoothPackingCutoff c T : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b*c/3)] with t ht
  exact ((le_div_iff₀ hc).mpr (by linarith)).trans (Nat.le_ceil _)

/-- Finite bound for the product of the common order, the jet length and the
constant factor six in the rational descent. -/
theorem log_smoothRootOrder_jet_le {B η : ℝ} (hB : 1 ≤ B) (hη : η ≤ 1) :
    log (6*(smoothRootOrder B η : ℝ)*(8*B^2+1)) ≤ 3*B^(1-η)*log (8*B) := by
  have hR : 0 < (smoothRootOrder B η : ℝ) := by exact_mod_cast smoothRootOrder_pos B η
  have hexp : 0 ≤ 1-η := by linarith
  have hpoly : log (6*(8*B^2+1)) ≤ 2*log (8*B) := by
    rw [show (2:ℝ)*log (8*B) = log ((8*B)^2) by rw [log_pow]; norm_num]
    apply log_le_log (by positivity)
    nlinarith [sq_nonneg (B-1)]
  rw [show 6*(smoothRootOrder B η : ℝ)*(8*B^2+1) =
    smoothRootOrder B η * (6*(8*B^2+1)) by ring, log_mul hR.ne' (by positivity)]
  have hpow := one_le_rpow hB hexp
  have hnon := log_nonneg (show 1 ≤ 8*B by linarith)
  nlinarith only [log_smoothRootOrder_le (η := η) hB, hpoly,
    mul_nonneg (sub_nonneg.mpr hpow) hnon]

/-- The logarithmic cost of the largest permitted short product, with
extension degree replaced by its upper bound `M`. -/
theorem eventually_log_smoothRootOrder_mul_jet {a η c : ℝ} (ha : 0 < a) (hη : 0 < η) (hη' : η ≤ 1)
    (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, let B : ℝ := smoothPackingCutoff c T
      log (a * (smoothRootOrder B η : ℝ) * (8*B^2+1)) ≤ T ^ (1-η/2) := by
  let A := 3/c+1
  have hA : 0 < A := by dsimp [A] <;> positivity
  let C := 8 * A^(1-η)
  have hC : 0 < C := by dsimp [C] <;> positivity
  have hlog := (isLittleO_log_rpow_atTop (show 0 < η/2 by positivity)).bound (inv_pos.mpr hC)
  filter_upwards [hlog, eventually_ge_atTop (1:ℝ), eventually_ge_atTop (8*A),
    (tendsto_smoothPackingCutoff hc).eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_smoothPackingCutoff hc).eventually (eventually_ge_atTop a)]
    with T hl hT hT' hB haB
  let B : ℝ := smoothPackingCutoff c T
  change 1 ≤ B at hB
  change a ≤ B at haB
  change log (a * (smoothRootOrder B η : ℝ) * (8*B^2+1)) ≤ _
  have hTp : 0 < T := by linarith
  have hBp : 0 < B := by linarith
  have hexp : 0 ≤ 1-η := by linarith
  have hlarge : B ≤ A*T := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*T/c)
    change (↑⌈3*T/c⌉₊ : ℝ) ≤ (3/c+1)*T
    calc
      _ ≤ 3*T/c+1 := h.le
      _ ≤ 3*T/c+T := by linarith
      _ = _ := by ring
  have hlogB : log (8*B) ≤ 2*log T := by
    rw [← Nat.cast_ofNat (n := 2), ← log_pow]
    apply log_le_log (by positivity)
    nlinarith only [hlarge, mul_nonneg (sub_nonneg.mpr hT') hTp.le]
  have hR : 0 < (smoothRootOrder B η : ℝ) := by exact_mod_cast smoothRootOrder_pos B η
  have hshort : log (a * (smoothRootOrder B η : ℝ) * (8*B^2+1)) ≤
      4*B^(1-η)*log (8*B) := by
    have haB : log (a/6) ≤ log (8*B) := log_le_log (by positivity) (by linarith)
    have hsplit : a*(smoothRootOrder B η : ℝ)*(8*B^2+1) =
        (a/6)*(6*(smoothRootOrder B η : ℝ)*(8*B^2+1)) := by ring
    rw [hsplit, log_mul (by positivity) (by positivity)]
    have hnon := log_nonneg (show 1 ≤ 8*B by linarith)
    nlinarith only [haB, log_smoothRootOrder_jet_le hB hη',
      mul_nonneg (sub_nonneg.mpr (one_le_rpow hB hexp)) hnon]
  have hpow : B^(1-η) ≤ A^(1-η)*T^(1-η) := by
    rw [← mul_rpow hA.le hTp.le]
    exact Real.rpow_le_rpow hBp.le hlarge hexp
  change ‖log T‖ ≤ C⁻¹*‖T^(η/2)‖ at hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hT),
    abs_of_nonneg (Real.rpow_nonneg hTp.le _)] at hl
  calc
    _ ≤ 4*B^(1-η)*log (8*B) := hshort
    _ ≤ 4*(A^(1-η)*T^(1-η))*(2*log T) := by
      gcongr
      exact log_nonneg (by linarith)
    _ = T^(1-η)*(C*log T) := by dsimp [C] <;> ring
    _ ≤ T^(1-η)*T^(η/2) := by
      apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hTp.le _)
      simpa [mul_assoc, hC.ne'] using mul_le_mul_of_nonneg_left hl hC.le
    _ = _ := by rw [← rpow_add hTp]; congr 1; ring

/-- Short-product length with the coefficient eight in the integral descent. -/
theorem eventually_log_smoothRootOrder_jet_eight {η c : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, let B : ℝ := smoothPackingCutoff c T
      log (8 * (smoothRootOrder B η : ℝ) * (8*B^2+1)) ≤ T ^ (1-η/2) :=
  eventually_log_smoothRootOrder_mul_jet (by norm_num) hη hη' hc

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionOddRootOrder
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The odd common root order for packing at characteristic two

For axes congruent to three modulo four, the half-predecessors are odd.
Their least common multiple and the largest admissible power of three give
an odd divisor of the smooth root order.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

private lemma odd_nat_lcm {m n : ℕ} (hm : Odd m) (hn : Odd n) : Odd (Nat.lcm m n) :=
  (hm.mul hn).of_dvd_nat (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))

lemma atTwoRootOrder_odd {P : Finset ℕ} {B : ℕ} (hP : ∀ p ∈ P, p % 4 = 3) :
    Odd (atTwoRootOrder P B) := by
  apply odd_nat_lcm _ (show Odd (3 : ℕ) by decide).pow
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    rw [Finset.lcm_insert]
    apply odd_nat_lcm
    · have := hP p (Finset.mem_insert_self p P)
      rw [Nat.odd_iff]
      omega
    · exact ih fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)

lemma half_predecessor_dvd_atTwoRootOrder {P : Finset ℕ} {B p : ℕ} (hp : p ∈ P) :
    (p - 1) / 2 ∣ atTwoRootOrder P B :=
  (Finset.dvd_lcm (f := fun q ↦ (q - 1) / 2) hp).trans (Nat.dvd_lcm_left _ _)

lemma three_pow_dvd_atTwoRootOrder {P : Finset ℕ} {B k : ℕ} (hk : 3 ^ k ≤ 8 * B) :
    3 ^ k ∣ atTwoRootOrder P B :=
  (pow_dvd_pow 3 (Nat.le_log_of_pow_le (by decide) hk)).trans (Nat.dvd_lcm_right _ _)

lemma atTwoRootOrder_dvd_smoothRootOrder {P : Finset ℕ} {B : ℕ} {η : ℝ}
    (hP : ∀ p ∈ P, p ∈ smoothPredecessorPrimes (B : ℝ) η)
    (hcut : 3 ≤ (B : ℝ) ^ (1 - η)) :
    atTwoRootOrder P B ∣ smoothRootOrder B η := by
  apply Nat.lcm_dvd
  · apply Finset.lcm_dvd
    intro p hp
    have hmem := hP p hp
    obtain ⟨hprime, h3, _, _⟩ := (mem_smoothPredecessorPrimes (Nat.cast_nonneg B)).mp hmem
    have heven := (hprime.even_sub_one (by omega)).two_dvd
    exact (Nat.div_dvd_of_dvd heven).trans (predecessor_dvd_smoothRootOrder (Nat.cast_nonneg B) hmem)
  · have hthree : 3 ∈ Nat.primesLE ⌊(B : ℝ) ^ (1 - η)⌋₊ :=
      Nat.mem_primesLE.mpr ⟨Nat.le_floor (by simpa using hcut), Nat.prime_three⟩
    have hfloor : ⌊8 * (B : ℝ)⌋₊ = 8 * B := by
      rw [show (8 : ℝ) * B = ((8 * B : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast]
    simpa only [smoothRootOrder, hfloor] using
      (Finset.dvd_prod_of_mem (fun q : ℕ ↦ q ^ Nat.log q ⌊8 * (B : ℝ)⌋₊) hthree)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionAtTwoPrimes
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selection and packing of the prime axes at two

For the descent over the rationals with odd denominators, choose primes
congruent to three modulo four. The two orbits on each axis have odd length.
The root order is formed before choosing the axes for the packed product.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Finset Real

/-- The smooth axes in the required progression have positive lower
logarithmic mass relative to the cutoff. -/
theorem atTwoEligiblePrimes_mass :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 0 < c ∧
      ∀ᶠ B : ℕ in atTop, c*B ≤ ∑ p ∈ atTwoEligiblePrimes B η, log p := by
  obtain ⟨K, hK, hr⟩ := roughPredecessor_mass_bound
  let η := min (1/4) (1/(256*K))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η ≤ 1/4 := min_le_left _ _
  have hKη : K*η ≤ 1/256 := by
    have h := (le_div_iff₀ (by positivity : 0 < 256*K)).mp
      (min_le_right (1/4 : ℝ) (1/(256*K)))
    dsimp [η]
    linarith only [h]
  refine ⟨η, 1/64, hη, hη', by norm_num, ?_⟩
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [atTwoDyadicPrimes_log_mass, ht.eventually_ge_atTop (256*K),
    eventually_ge_atTop (2 : ℕ)] with B hmass hl hB
  have hBp : 1 < (B : ℝ) := by exact_mod_cast hB
  have hL := log_pos hBp
  change 256*K ≤ log (B : ℝ) at hl
  have hs : K*(η+1/log B) ≤ 1/128 := by
    have h := (div_le_iff₀ hL).mpr (show K ≤ (1/256)*log B by linarith)
    rw [mul_add, mul_one_div]
    linarith only [hKη, h]
  have hrough := hr B η hBp hη hη'
  let D := atTwoDyadicPrimes B
  let S := smoothPredecessorPrimes B η
  have hsub : D \ S ⊆ roughPredecessorPrimes B η := by
    intro p hp
    obtain ⟨hpD, hpS⟩ := mem_sdiff.mp hp
    obtain ⟨hpd, _, hp7⟩ := mem_filter.mp hpD
    obtain ⟨hpprime, _, hpB⟩ := mem_dyadicAxisPrimes.mp hpd
    have hn : ¬ ∀ l ∈ (p-1).primeFactors, (l : ℝ) ≤ (B : ℝ)^(1-η) :=
      fun h => hpS ((mem_smoothPredecessorPrimes (Nat.cast_nonneg B)).mpr
        ⟨hpprime, by omega, by exact_mod_cast hpB, h⟩)
    simp only [roughPredecessorPrimes, mem_filter, mem_erase, Nat.mem_primesLE, Nat.floor_natCast]
    exact ⟨⟨by omega, hpB, hpprime⟩, by push Not at hn; exact hn⟩
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => log p) hsub
    (fun p hp _ => by
      obtain ⟨⟨_, _, hprim⟩, _⟩ := (by simpa only [roughPredecessorPrimes, mem_filter, mem_erase,
        Nat.mem_primesLE] using hp)
      exact log_nonneg (by exact_mod_cast Nat.Prime.one_le hprim))
  have hdecomp := sum_inter_add_sum_sdiff D S (fun p : ℕ => log p)
  change (1/64 : ℝ)*B ≤ ∑ p ∈ D ∩ S, log p
  change (B : ℝ)/32 ≤ ∑ p ∈ D, log p at hmass
  nlinarith only [hrough, hsum, hdecomp, hmass, mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg B)]

/-- The numerical and divisibility conditions in the parameter choice of
Proposition `int-positive`, with the cyclotomic degree exactly `φ(M)`. -/
theorem eventually_atTwoPrimeJetPacking :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let T := log n
      let B := smoothPackingCutoff c T
      let P := atTwoEligiblePrimes B η
      let M := atTwoRootOrder P B
      Odd M ∧ (∀ k : ℕ, 3^k ≤ 8*B → 3^k ∣ M) ∧
        ∃ s : PrimeJetPacking P n M.totient B,
          (∀ p ∈ s.axes, 7 ≤ p ∧ p % 4 = 3 ∧ (p-1)/2 ∣ M) ∧
          log (8*(M.totient : ℝ)*s.jet) ≤ T^(1-η/2) := by
  obtain ⟨η, c, hη, hη', hc, hsupply⟩ := atTwoEligiblePrimes_mass
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hb := (tendsto_smoothPackingCutoff hc).comp ht
  have hbn : Tendsto (fun n : ℕ => smoothPackingCutoff c (log n)) atTop atTop :=
    tendsto_natCast_atTop_iff.mp hb
  have hthree := (tendsto_rpow_atTop (show 0 < 1-η by linarith)).comp hb
  refine ⟨η, c, hη, hη', hc, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop 1,
    hb.eventually_ge_atTop 1, hthree.eventually_ge_atTop 3, hbn.eventually hsupply,
    ht.eventually (eventually_log_smoothRootOrder_jet_eight hη (by linarith) hc)] with
    n hn hT hB hcut hmass hshort
  let T := log (n : ℝ)
  let B := smoothPackingCutoff c T
  let P := atTwoEligiblePrimes B η
  let M := atTwoRootOrder P B
  change 1 ≤ T at hT
  change 1 ≤ (B : ℝ) at hB
  change (3 : ℝ) ≤ (B : ℝ)^(1-η) at hcut
  change c*B ≤ ∑ p ∈ P, log p at hmass
  change log (8*(smoothRootOrder B η : ℝ)*(8*(B : ℝ)^2+1)) ≤ T^(1-η/2) at hshort
  change Odd M ∧ _
  have hP (p : ℕ) (hp : p ∈ P) : p % 4 = 3 ∧ 7 ≤ p :=
    (mem_filter.mp (mem_inter.mp hp).1).2
  have hodd : Odd M := atTwoRootOrder_odd fun p hp => (hP p hp).1
  have he : 1 ≤ M.totient := Nat.totient_pos.mpr (by obtain ⟨k, hk⟩ := hodd; omega)
  have hMle := Nat.le_of_dvd (smoothRootOrder_pos B η) (atTwoRootOrder_dvd_smoothRootOrder
    (P := P) (fun _ hp => (mem_inter.mp hp).2) hcut)
  have heM : (M.totient : ℝ) ≤ smoothRootOrder B η := by exact_mod_cast M.totient_le.trans hMle
  have hBp : 0 < (B : ℝ) := by linarith
  have hMp : 0 < (smoothRootOrder B η : ℝ) := by exact_mod_cast smoothRootOrder_pos B η
  have hep : 0 < (M.totient : ℝ) := by exact_mod_cast he
  have hbudget : (M.totient : ℝ)*(B : ℝ)^2 ≤ n := by
    apply (log_le_log_iff (by positivity) (by exact_mod_cast hn)).mp
    calc
      _ ≤ log (8*(smoothRootOrder B η : ℝ)*(8*(B : ℝ)^2+1)) := by
        apply log_le_log (by positivity)
        calc
          _ ≤ (smoothRootOrder B η : ℝ)*(B : ℝ)^2 := by gcongr
          _ ≤ _ := by nlinarith only [mul_nonneg hMp.le (sq_nonneg (B : ℝ)), hMp.le]
      _ ≤ T^(1-η/2) := hshort
      _ ≤ T := (rpow_le_rpow_of_exponent_le hT (by linarith : 1-η/2 ≤ 1)).trans_eq (rpow_one T)
  have hpf (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 3 ≤ p ∧ (p : ℝ) ≤ B := by
    obtain ⟨h₁, h₂, h₃, _⟩ := (mem_smoothPredecessorPrimes (Nat.cast_nonneg B)).mp (mem_inter.mp hp).2
    exact ⟨h₁,h₂,h₃⟩
  have hmass' : 2*log n < ∑ p ∈ P, log p := by
    have h := (div_le_iff₀ hc).mp (Nat.le_ceil (3*T/c))
    change 3*T ≤ B*c at h
    change 2*T < _
    linarith
  obtain ⟨s⟩ := exists_primeJetPacking P hn he hpf hmass' hbudget
  refine ⟨hodd, fun _ hk => three_pow_dvd_atTwoRootOrder hk, s, ?_, ?_⟩
  · intro p hp
    have hm := s.axes_subset hp
    exact ⟨(hP p hm).2, (hP p hm).1, half_predecessor_dvd_atTwoRootOrder hm⟩
  · refine le_trans ?_ hshort
    apply log_le_log
    · have hj := hBp.trans_le s.jet_lower
      positivity
    · gcongr
      exact s.jet_upper

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionDyadicCutoff
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The power cutoff for the two disjoint prime lists

Taking the ceiling of `T ^ (1 + η / 3)` supplies enough primes while
preserving the short-operand and volume bounds in the transfer estimate.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
section

open Real Filter
open scoped Topology

theorem tendsto_dyadicPackingCutoff {η : ℝ} (hη : 0 < η) :
    Tendsto (fun T ↦ (dyadicPackingCutoff η T : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun T ↦ Nat.le_ceil (T ^ (1 + η / 3)))
    (tendsto_rpow_atTop (by linarith : 0 < 1 + η / 3))

/-- Both costs of the common order at the power cutoff. The logarithmic
slack absorbs the factor of `log B` in the prime-power product. -/
theorem eventually_dyadicPackingCutoff_bounds {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∀ᶠ T : ℝ in atTop, let B : ℝ := dyadicPackingCutoff η T
      log (6 * (smoothRootOrder B η : ℝ) * (8*B^2+1)) ≤ T ^ (1-η/2) ∧
      (smoothRootOrder B η : ℝ) * B^2 ≤ exp T := by
  have hlog := (isLittleO_log_rpow_atTop (show 0 < η/6 by positivity)).bound
    (by norm_num : (0 : ℝ) < 1/18)
  filter_upwards [hlog, eventually_ge_atTop (16 : ℝ)] with T hl hT
  let B : ℝ := dyadicPackingCutoff η T
  change log (6 * (smoothRootOrder B η : ℝ) * (8*B^2+1)) ≤ _ ∧ _ * B^2 ≤ _
  have hTp : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hin : 1 ≤ T ^ (1 + η / 3) := one_le_rpow hT1 (by linarith)
  have hB : 1 ≤ B := hin.trans (Nat.le_ceil _)
  have hBlarge : B ≤ 2 * T ^ (1+η/3) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ T ^ (1+η/3))
    change (⌈T ^ (1+η/3)⌉₊ : ℝ) ≤ _
    linarith
  have hBpoly : B ≤ 2*T^2 := by
    refine hBlarge.trans ?_
    rw [← Real.rpow_natCast T 2]
    gcongr
    norm_num
    linarith
  have hlogB : log (8*B) ≤ 3*log T := by
    rw [show (3 : ℝ)*log T = log (T^3) by rw [log_pow]; norm_num]
    apply log_le_log (by positivity : 0 < 8*B)
    nlinarith only [hBpoly, mul_nonneg (sub_nonneg.mpr hT) (sq_nonneg T)]
  have hβ : 0 ≤ 1-η := by linarith
  have hpow : B^(1-η) ≤ 2 * T^((1+η/3)*(1-η)) := by
    calc
      _ ≤ (2 * T^(1+η/3))^(1-η) := Real.rpow_le_rpow (by positivity) hBlarge hβ
      _ = (2:ℝ)^(1-η) * T^((1+η/3)*(1-η)) := by
        rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity), rpow_mul hTp.le]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hTp.le _)
        simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          (by linarith : 1-η ≤ 1)
  change ‖log T‖ ≤ (1/18 : ℝ)*‖T^(η/6)‖ at hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg hT1),
    abs_of_nonneg (rpow_nonneg hTp.le _)] at hl
  have hshort : log (6 * (smoothRootOrder B η : ℝ) * (8*B^2+1)) ≤ T ^ (1-η/2) := by
    calc
      _ ≤ 3 * B^(1-η) * log (8*B) := log_smoothRootOrder_jet_le hB (by linarith)
      _ ≤ 3 * (2 * T^((1+η/3)*(1-η))) * (3*log T) := by
        gcongr
        exact log_nonneg (by linarith)
      _ = T^((1+η/3)*(1-η)) * (18*log T) := by ring
      _ ≤ T^((1+η/3)*(1-η)) * T^(η/6) :=
        mul_le_mul_of_nonneg_left (by linarith) (rpow_nonneg hTp.le _)
      _ ≤ _ := by
        rw [← rpow_add hTp]
        exact rpow_le_rpow_of_exponent_le hT1 (by nlinarith [sq_nonneg η])
  refine ⟨hshort, ?_⟩
  have hM : (0:ℝ) < smoothRootOrder B η := by exact_mod_cast smoothRootOrder_pos B η
  apply (log_le_iff_le_exp (by positivity)).mp
  calc
    _ ≤ log (6 * (smoothRootOrder B η : ℝ) * (8*B^2+1)) := by
      apply log_le_log (by positivity)
      nlinarith only [mul_nonneg hM.le (sq_nonneg B), hM.le]
    _ ≤ T ^ (1-η/2) := hshort
    _ ≤ T := (rpow_le_rpow_of_exponent_le hT1 (by linarith : 1-η/2 ≤ 1)).trans_eq (rpow_one T)

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionDyadicErrors
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- A floor cutoff at the fourth power of the logarithmic parameter controls both dyadic errors. -/
theorem dyadicFloorErrors_le {B L C D : ℝ} (hB : 0 ≤ B) (hC : 0 < C)
    (hL : 64 * (C + 1) ≤ L) (hD : B / (4 * L) ≤ D) :
    5 * (⌊L ^ 4⌋₊ : ℝ) * (C * B / L ^ 6) ^ 2 + B ^ 2 / (⌊L ^ 4⌋₊ : ℝ) ≤ D ^ 2 / 8 := by
  have hL64 : 64 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hL2 : 4096 ≤ L ^ 2 := by nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 64) hL64]
  have hL4 : 2 ≤ L ^ 4 := by nlinarith [sq_nonneg (L ^ 2 - 1)]
  have hfloor := Nat.floor_le (show 0 ≤ L ^ 4 by positivity)
  have hhalf : L ^ 4 / 2 ≤ (⌊L ^ 4⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (L ^ 4)]
  have hfloorpos : 0 < (⌊L ^ 4⌋₊ : ℝ) := by linarith
  have hCL : C ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 1)]
  have hmain : 5 * (⌊L ^ 4⌋₊ : ℝ) * (C * B / L ^ 6) ^ 2 ≤ 5 * B ^ 2 / L ^ 4 := by
    calc
      _ ≤ 5 * L ^ 4 * (L ^ 2 * B / L ^ 6) ^ 2 := by gcongr
      _ = _ := by field_simp
  have htail : B ^ 2 / (⌊L ^ 4⌋₊ : ℝ) ≤ 2 * B ^ 2 / L ^ 4 := by
    calc
      _ ≤ B ^ 2 / (L ^ 4 / 2) := by gcongr
      _ = _ := by ring
  have hshrink : 7 / L ^ 4 ≤ 1 / (128 * L ^ 2) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_nonneg (sq_nonneg L) (show 0 ≤ L ^ 2 - 896 by linarith)]
  calc
    _ ≤ 5 * B ^ 2 / L ^ 4 + 2 * B ^ 2 / L ^ 4 := add_le_add hmain htail
    _ = B ^ 2 * (7 / L ^ 4) := by ring
    _ ≤ B ^ 2 * (1 / (128 * L ^ 2)) := by gcongr
    _ = (B / (4 * L)) ^ 2 / 8 := by ring
    _ ≤ _ := by gcongr

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionPrimeFactorCount
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The number of odd-prime color constraints -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Real

/-- The number of ordered pairs of subsets of the prime factors of any integer
up to `B²` grows more slowly than every positive power of `B`. -/
theorem eventually_two_pow_twice_card_primeFactors_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, ∀ n ≤ B ^ 2,
      (2 : ℝ) ^ (2 * n.primeFactors.card) ≤ (B : ℝ) ^ ε := by
  have hloglog : Tendsto (fun B : ℕ => log (log (B : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hloglog.eventually_ge_atTop (36 * log 2 / ε),
    eventually_ge_atTop (3 : ℕ)] with B hthreshold hB
  have hB₁ : 1 < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hBpos : 0 < (B : ℝ) := lt_trans zero_lt_one hB₁
  have hlog := log_pos hB₁
  have hlogSq : log ((B ^ 2 : ℕ) : ℝ) = 2 * log B := by
    rw [Nat.cast_pow, log_pow, Nat.cast_ofNat]
  have hscale : 36 * log 2 ≤ log (log ((B ^ 2 : ℕ) : ℝ)) * ε := by
    apply (div_le_iff₀ hε).mp
    refine hthreshold.trans (log_le_log hlog ?_)
    rw [hlogSq]
    linarith
  intro n hn
  rcases n.eq_zero_or_pos with rfl | hpos
  · simpa using one_le_rpow hB₁.le hε.le
  have hfac := factorial_card_le_prod n.primeFactors (fun _ => Nat.pos_of_mem_primeFactors)
  have hcard := axisCount_le_log_div_loglog (n := B ^ 2) (by nlinarith)
    (hfac.trans ((Nat.le_of_dvd hpos n.prod_primeFactors_dvd).trans hn))
  have hden : 0 < log (log ((B ^ 2 : ℕ) : ℝ)) := by
    have hleft := mul_pos (by norm_num : 0 < (36 : ℝ)) (log_pos (by norm_num : 1 < (2 : ℝ)))
    exact pos_of_mul_pos_left (hleft.trans_le hscale) hε.le
  have hcard' := (le_div_iff₀ hden).mp hcard
  rw [hlogSq] at hcard' hscale
  apply (log_le_log_iff (by positivity) (rpow_pos_of_pos hBpos ε)).mp
  rw [log_pow, log_rpow hBpos]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hcard' hε.le,
    mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg n.primeFactors.card : (0 : ℝ) ≤ _)]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionPrimeColoring
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coloring disjoint prime supports

Count red subsets of a finite set of colors. A disjoint ordered pair of supports
can be given its prescribed colors in exactly one out of every two to the power
of the sum of the support sizes colorings. This is the finite averaging step
of the two-lists lemma for dyadic convolution circuits.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset

private theorem prescribedColors_count {ι : Type*} [DecidableEq ι]
    {U S T : Finset ι} (hS : S ⊆ U) (hT : T ⊆ U) (hd : Disjoint S T) :
    (U.powerset.filter (fun C => S ⊆ C ∧ Disjoint C T)).card *
      2 ^ (S.card + T.card) = U.powerset.card := by
  have hs : S ⊆ U \ T := subset_sdiff.mpr ⟨hS, hd⟩
  have heq : U.powerset.filter (fun C => S ⊆ C ∧ Disjoint C T) = Icc S (U \ T) := by
    ext C
    simp only [mem_filter, mem_powerset, mem_Icc, subset_sdiff]
    tauto
  rw [heq, card_Icc_finset hs, card_powerset, ← pow_add]
  congr 1
  have hst := card_le_card hs
  rw [card_sdiff_of_subset hT] at hst ⊢
  have := card_le_card hT
  omega

/-- Given a family of disjoint ordered pairs, one red/blue coloring gives
monochromatic lists whose product of sizes is at least the number of pairs
divided by the largest reciprocal probability of the prescribed colors. -/
theorem exists_disjointSupport_lists {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (P : Finset α) (s : α → Finset ι) (G : Finset (α × α)) (K : ℝ)
    (hpairs : G ⊆ P ×ˢ P)
    (hd : ∀ z ∈ G, Disjoint (s z.1) (s z.2)) (hK : 0 ≤ K)
    (hsize : ∀ z ∈ G, (2 : ℝ) ^ ((s z.1).card + (s z.2).card) ≤ K) :
    ∃ R ⊆ P, ∃ B ⊆ P, (∀ p ∈ R, ∀ q ∈ B, Disjoint (s p) (s q)) ∧
      (G.card : ℝ) ≤ K * R.card * B.card := by
  classical
  let U := P.biUnion s
  let red (C : Finset ι) := P.filter (fun p => s p ⊆ C)
  let blue (C : Finset ι) := P.filter (fun q => Disjoint C (s q))
  let score (C : Finset ι) := (red C).card * (blue C).card
  let fits (C : Finset ι) (z : α × α) := s z.1 ⊆ C ∧ Disjoint C (s z.2)
  obtain ⟨C, _, hmax⟩ := U.powerset.exists_max_image score ⟨∅, by simp⟩
  refine ⟨red C, filter_subset _ _, blue C, filter_subset _ _, ?_, ?_⟩
  · intro p hp q hq
    exact (mem_filter.mp hq).2.mono_left (mem_filter.mp hp).2
  have hcount (z : α × α) (hz : z ∈ G) :
      (U.powerset.card : ℝ) ≤ K * (U.powerset.filter (fun C => fits C z)).card := by
    obtain ⟨hx, hy⟩ := mem_product.mp (hpairs hz)
    have h := prescribedColors_count (U := U) (subset_biUnion_of_mem s hx)
      (subset_biUnion_of_mem s hy) (hd z hz)
    calc
      _ = (2 : ℝ) ^ ((s z.1).card + (s z.2).card) *
          (U.powerset.filter (fun C => fits C z)).card := by
            rw [mul_comm]
            exact_mod_cast h.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsize z hz) (Nat.cast_nonneg _)
  have hscore (D : Finset ι) : (G.filter (fits D)).card ≤ score D := by
    rw [show score D = ((red D) ×ˢ (blue D)).card by simp [score]]
    apply card_le_card
    intro z hz
    obtain ⟨hz, hfit⟩ := mem_filter.mp hz
    obtain ⟨hp, hq⟩ := mem_product.mp (hpairs hz)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hp, hfit.1⟩, mem_filter.mpr ⟨hq, hfit.2⟩⟩
  have hsum : (G.card : ℝ) * U.powerset.card ≤ (U.powerset.card : ℝ) * (K * score C) := calc
    _ = ∑ _ ∈ G, (U.powerset.card : ℝ) := by simp
    _ ≤ ∑ z ∈ G, K * (U.powerset.filter (fun D => fits D z)).card := sum_le_sum hcount
    _ = K * ∑ D ∈ U.powerset, ((G.filter (fits D)).card : ℝ) := by
      simp_rw [natCast_card_filter]
      rw [← mul_sum, sum_comm]
    _ ≤ K * ∑ _ ∈ U.powerset, (score C : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact sum_le_sum (fun D hD => by exact_mod_cast (hscore D).trans (hmax D hD))
    _ = _ := by simp <;> ring
  have hpos : (0 : ℝ) < U.powerset.card := by rw [card_powerset]; positivity
  rw [mul_comm (G.card : ℝ)] at hsum
  have h := le_of_mul_le_mul_left hsum hpos
  simpa [score, mul_assoc] using h

/-- Given `B^(2-o(1))` eligible disjoint pairs in a dyadic interval, both
disjoint-prime lists have `B^(1-o(1))` members. -/
theorem dyadicPrimeLists_of_pairCount {η : ℝ}
    (hpairs : ∀ δ : ℝ, 0 < δ → ∀ᶠ B : ℕ in Filter.atTop,
      (B : ℝ) ^ (2 - δ) ≤ (dyadicDisjointPairs B η).card)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in Filter.atTop,
      ∃ R ⊆ dyadicEligibleAxes B η, ∃ S ⊆ dyadicEligibleAxes B η,
        (B : ℝ) ^ (1 - ε) ≤ R.card ∧ (B : ℝ) ^ (1 - ε) ≤ S.card ∧
          ∀ p ∈ R, ∀ q ∈ S, ∀ l : ℕ, l.Prime → l ≠ 2 →
            l ∣ p * (p - 1) → ¬ l ∣ q * (q - 1) := by
  classical
  have hδ : 0 < ε / 2 := half_pos hε
  filter_upwards [hpairs (ε / 2) hδ, eventually_two_pow_twice_card_primeFactors_le hδ,
    Filter.eventually_ge_atTop (1 : ℕ)] with B hG hbound hB
  let P := dyadicEligibleAxes B η
  let G := dyadicDisjointPairs B η
  let K := (B : ℝ) ^ (ε / 2)
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hK : 0 < K := Real.rpow_pos_of_pos hB' _
  have hgp : G ⊆ P ×ˢ P := filter_subset _ _
  have hterm {p : ℕ} (hp : p ∈ P) :
      (2 : ℝ) ^ (2 * (axisOddPrimeSupport p).card) ≤ K := by
    have hle := (mem_dyadicEligibleAxes.mp hp).1.2
    have hn : p * (p - 1) ≤ B ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hle (by omega)
    apply le_trans _ (hbound _ hn)
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 (card_le_card (erase_subset ..)))
  have hsize (z : ℕ × ℕ) (hz : z ∈ G) :
      (2 : ℝ) ^ ((axisOddPrimeSupport z.1).card + (axisOddPrimeSupport z.2).card) ≤ K := by
    obtain ⟨hp, hq⟩ := mem_product.mp (hgp hz)
    rcases le_total (axisOddPrimeSupport z.1).card (axisOddPrimeSupport z.2).card with h | h
    · exact (pow_le_pow_right₀ (by norm_num) (show _ ≤ 2 * (axisOddPrimeSupport z.2).card by omega)).trans
        (hterm hq)
    · exact (pow_le_pow_right₀ (by norm_num) (show _ ≤ 2 * (axisOddPrimeSupport z.1).card by omega)).trans
        (hterm hp)
  obtain ⟨R, hR, S, hS, hd, hprod⟩ := exists_disjointSupport_lists P axisOddPrimeSupport G K hgp
    (fun _ hz => (mem_filter.mp hz).2) hK.le hsize
  have hPc : P.card ≤ B := by
    have h := card_le_card (show P ⊆ Ioc (B / 2) B from
      fun _ hp => mem_Ioc.mpr (mem_dyadicEligibleAxes.mp hp).1)
    rw [Nat.card_Ioc] at h
    omega
  have hone {r t : ℕ} (ht : t ≤ B) (hfit : (G.card : ℝ) ≤ K * r * t) :
      (B : ℝ) ^ (1 - ε) ≤ r := by
    apply le_of_mul_le_mul_left (a := K * B) _ (mul_pos hK hB')
    calc
      K * B * (B : ℝ) ^ (1 - ε) = (B : ℝ) ^ (2 - ε / 2) := by
        dsimp [K]
        conv_lhs => arg 1; arg 2; rw [← Real.rpow_one (B : ℝ)]
        rw [← Real.rpow_add hB', ← Real.rpow_add hB']
        congr 1
        ring
      _ ≤ (G.card : ℝ) := hG
      _ ≤ K * r * t := hfit
      _ ≤ K * r * B := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)
      _ = _ := by ring
  refine ⟨R, hR, S, hS, hone ((card_le_card hS).trans hPc) hprod,
    hone ((card_le_card hR).trans hPc) (by simpa [mul_right_comm] using hprod), ?_⟩
  intro p hp q hq l hl hl₂ hlp hlq
  have hp₂ := (mem_dyadicEligibleAxes.mp (hR hp)).2.1.two_le
  have hq₂ := (mem_dyadicEligibleAxes.mp (hS hq)).2.1.two_le
  exact disjoint_left.mp (hd p hp q hq) ((mem_axisOddPrimeSupport hp₂).mpr ⟨hl₂, hl, hlp⟩)
    ((mem_axisOddPrimeSupport hq₂).mpr ⟨hl₂, hl, hlq⟩)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionPrimeCollisions
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Counting shared odd prime factors on two axes

A collision on distinct dyadic prime axes must divide both predecessors.
The contribution from large moduli follows by counting all multiples, and
the small-modulus sum uses the progression counts at residue one.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
open Finset Real
open scoped BigOperators Classical

section

private lemma no_axis_dvd_shift {B p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp₀ : B/2 < p) (hq' : q ≤ B)
    (hpp : p ≠ 2) (hqq : q ≠ 2) : ¬ p ∣ q - 1 := by
  rintro ⟨k, hk⟩
  have hkpos : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    simp [this] at hk
    have := hq.two_le
    omega
  have hklt : k < 2 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left p h
    omega
  have : k = 1 := by omega
  simp [this] at hk
  have hpodd := hp.mod_two_eq_one_iff_ne_two.mpr hpp
  have hqodd := hq.mod_two_eq_one_iff_ne_two.mpr hqq
  omega

private lemma odd_prime_shift_sum (L : Finset ℕ)
    (hL : ∀ l ∈ L, l.Prime ∧ 3 ≤ l) :
    ∑ l ∈ L, 1 / ((l : ℝ)-1)^2 ≤ 1/2 := by
  let half (l : ℕ) := l/2
  have heq (l : ℕ) (hl : l ∈ L) : l = 2 * half l + 1 := by
    have h := (hL l hl).1.mod_two_eq_one_iff_ne_two.mpr (by have := (hL l hl).2; omega)
    dsimp [half]
    omega
  let Q := L.image half
  have hhalf (l : ℕ) (hl : l ∈ L) : (l : ℝ) - 1 = 2 * (half l : ℝ) := by
    have eq := congrArg (fun n : ℕ ↦ (n : ℝ)) (heq l hl)
    push_cast at eq
    linarith
  have hpow : ∑ q ∈ Q, 1/(q : ℝ)^2 ≤ 2 := by
    have htail := JointDickman.sum_reciprocal_square_tail (Q.erase 1) (N := 1) (by decide)
      (by
        intro q hq
        obtain ⟨hne, hQ⟩ := mem_erase.mp hq
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hQ
        have := (hL l hl).2
        dsimp [half] at *
        omega)
    norm_num at htail
    by_cases h : 1 ∈ Q
    · rw [← sum_erase_add _ _ h]
      norm_num
      linarith
    · simpa [erase_eq_of_notMem h] using htail.trans (by norm_num : (1 : ℝ) ≤ 2)
  have hsum : (∑ l ∈ L, 1/((l : ℝ)-1)^2) =
      (1/4 : ℝ) * ∑ q ∈ Q, 1/(q : ℝ)^2 := by
    rw [mul_sum, sum_image]
    · apply sum_congr rfl
      intro l hl
      rw [hhalf l hl]
      ring
    · intro l hl k hk eq
      rw [heq l hl, heq k hk, eq]
  linarith

private lemma count_shift_fibre_le {B l : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ p ≤ B) (hl : 0 < l) :
    ((P.filter (l ∣ · - 1)).card : ℝ) ≤ B/l := by
  let T := (range (B+1)).filter fun m ↦ m ≠ 0 ∧ l ∣ m
  have h : (P.filter (l ∣ · - 1)).card ≤ T.card := by
    apply card_le_card_of_injOn (fun p ↦ p-1)
    · intro p hp
      obtain ⟨hp, hl⟩ := mem_filter.mp hp
      obtain ⟨hp₀, hp₁⟩ := hP p hp
      change p-1 ∈ T
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hl⟩
    · intro p hp q hq he
      have p2 := (hP p (mem_filter.mp hp).1).1
      have q2 := (hP q (mem_filter.mp hq).1).1
      dsimp at he
      omega
  have h' : (P.filter (l ∣ · - 1)).card ≤ B/l := by
    simpa only [T, Nat.card_multiples'] using h
  apply (le_div_iff₀ (by exact_mod_cast hl : (0 : ℝ) < l)).mpr
  exact_mod_cast (Nat.mul_le_mul_right l h').trans (Nat.div_mul_le_self B l)

private lemma shift_fibre_squares {B H : ℕ} (P : Finset ℕ) (L : Finset ℕ) {a : ℝ}
    (hP : ∀ p ∈ P, 2 ≤ p ∧ p ≤ B)
    (hL : ∀ l ∈ L, l.Prime ∧ 3 ≤ l)
    (hH : 1 ≤ H) (_ha : 0 ≤ a)
    (hsmall : ∀ l ∈ L, l ≤ H →
      ((P.filter (l ∣ · - 1)).card : ℝ) ≤ P.card / ((l : ℝ)-1) + a) :
    (∑ l ∈ L, ((P.filter (l ∣ · - 1)).card : ℝ)^2) ≤
      (5/8 : ℝ) * (P.card : ℝ)^2 + 5 * H * a^2 + (B : ℝ)^2 / H := by
  let S := L.filter (· ≤ H)
  let T := L.filter (fun l ↦ ¬l ≤ H)
  let f (l : ℕ) : ℝ := (P.filter (l ∣ · - 1)).card
  have hsplit : (∑ l ∈ S, (f l)^2) + (∑ l ∈ T, (f l)^2) = ∑ l ∈ L, (f l)^2 :=
    sum_filter_add_sum_filter_not L (· ≤ H) _
  have hS : (S.card : ℝ) ≤ H := by
    have hi : S ⊆ Icc 1 H := fun l hl ↦ mem_Icc.mpr ⟨by
      have := (hL l (mem_filter.mp hl).1).2; omega, (mem_filter.mp hl).2⟩
    exact_mod_cast (show S.card ≤ H by simpa using card_le_card hi)
  have hsumS : ∑ l ∈ S, (f l)^2 ≤ 5/8 * (P.card : ℝ)^2 + 5*H*a^2 := calc
    _ ≤ ∑ l ∈ S, (((5/4 : ℝ) * (P.card : ℝ)^2) * (1/((l : ℝ)-1)^2) + 5*a^2) := by
      apply sum_le_sum
      intro l hl
      have h := hsmall l (mem_filter.mp hl).1 (mem_filter.mp hl).2
      have hn : 0 ≤ f l := Nat.cast_nonneg _
      have hy : (f l)^2 ≤ (P.card / ((l : ℝ)-1) + a)^2 := by
        apply pow_le_pow_left₀ hn h
      have hxy := sq_nonneg ((P.card : ℝ)/((l : ℝ)-1) - 4*a)
      have heq : ((P.card : ℝ)/((l : ℝ)-1))^2 = (P.card : ℝ)^2 * (1/((l : ℝ)-1)^2) := by rw [div_pow, div_eq_mul_one_div]
      nlinarith only [hy, hxy, heq]
    _ = ((5/4 : ℝ) * (P.card : ℝ)^2) * (∑ l ∈ S, 1/((l : ℝ)-1)^2) + S.card * (5*a^2) := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hx := mul_le_mul_of_nonneg_left (odd_prime_shift_sum S
        (fun l hl ↦ hL l (mem_filter.mp hl).1)) (show 0 ≤ (5/4 : ℝ) * (P.card : ℝ)^2 by positivity)
      nlinarith only [hx, mul_le_mul_of_nonneg_right hS (sq_nonneg a)]
  have hsumT : ∑ l ∈ T, (f l)^2 ≤ (B : ℝ)^2/H := calc
    _ ≤ ∑ l ∈ T, (B : ℝ)^2 * (1 / (l : ℝ)^2) := by
      apply sum_le_sum
      intro l hl
      have hl₀ := (hL l (mem_filter.mp hl).1).2
      have h := pow_le_pow_left₀ (show 0 ≤ f l from Nat.cast_nonneg _)
        (count_shift_fibre_le P hP (show 0 < l by omega)) 2
      simpa [div_pow, mul_pow, div_eq_mul_inv] using h
    _ = (B : ℝ)^2 * ∑ l ∈ T, 1/(l : ℝ)^2 := (mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (JointDickman.sum_reciprocal_square_tail T (by omega)
        (fun l hl ↦ lt_of_not_ge (mem_filter.mp hl).2)) (sq_nonneg _)
  change ∑ l ∈ L, (f l)^2 ≤ _
  linarith

/-- Diagonal, ineligible, and shared-predecessor pairs cover the complement
of the disjoint eligible pairs. -/
private lemma count_axis_collisions {B : ℕ} (P E R : Finset ℕ) (hB : 8 ≤ B)
    (hP : ∀ p ∈ P, p.Prime ∧ B / 2 < p ∧ p ≤ B)
    (helig : ∀ p ∈ P, p ∈ E ∨ p ∈ R) :
    let G := (E ×ˢ E).filter fun z ↦ Disjoint (axisOddPrimeSupport z.1) (axisOddPrimeSupport z.2)
    let L := (Icc 3 B).filter Nat.Prime
    (P.card)^2 ≤ G.card + 2 * R.card * P.card + P.card +
      ∑ l ∈ L, ((P.filter (l ∣ · - 1)).card)^2 := by
  intro G L
  let F (l : ℕ) := P.filter (l ∣ · - 1)
  let A := P.image fun p ↦ (p,p)
  let C := L.biUnion fun l ↦ F l ×ˢ F l
  have hsub : P ×ˢ P ⊆ G ∪ (R ×ˢ P) ∪ (P ×ˢ R) ∪ A ∪ C := by
    rintro ⟨p,q⟩ hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    simp only [mem_union, mem_product]
    by_cases eq : p = q
    · left; right
      exact mem_image.mpr ⟨p, hp, by simp [eq]⟩
    obtain ⟨pp,p₁,p₂⟩ := hP p hp
    obtain ⟨pq,q₁,q₂⟩ := hP q hq
    rcases helig p hp with hpE | hpR
    · rcases helig q hq with hqE | hqR
      · by_cases hd : Disjoint (axisOddPrimeSupport p) (axisOddPrimeSupport q)
        · left; left; left; left
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hpE,hqE⟩,hd⟩
        right
        obtain ⟨l, hlp, hlq⟩ := Finset.not_disjoint_iff.mp hd
        obtain ⟨hl₂, hlprime, hdvp⟩ := (mem_axisOddPrimeSupport pp.two_le).mp hlp
        obtain ⟨_, _, hdvq⟩ := (mem_axisOddPrimeSupport pq.two_le).mp hlq
        have hpq' := no_axis_dvd_shift pp pq p₁ q₂ (by omega) (by omega)
        have hqp' := no_axis_dvd_shift pq pp q₁ p₂ (by omega) (by omega)
        have hshift : l ∣ p-1 ∧ l ∣ q-1 := by
          rcases hlprime.dvd_mul.mp hdvp with hp' | hp' <;>
            rcases hlprime.dvd_mul.mp hdvq with hq' | hq'
          · exact (eq (((Nat.prime_dvd_prime_iff_eq hlprime pp).mp hp').symm.trans
              ((Nat.prime_dvd_prime_iff_eq hlprime pq).mp hq'))).elim
          · exact (hpq' ((Nat.prime_dvd_prime_iff_eq hlprime pp).mp hp' ▸ hq')).elim
          · exact (hqp' ((Nat.prime_dvd_prime_iff_eq hlprime pq).mp hq' ▸ hp')).elim
          · exact ⟨hp',hq'⟩
        have hlB : l ≤ B := (Nat.le_of_dvd (by omega : 0 < p-1) hshift.1).trans (by omega)
        have hlL : l ∈ L := mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hlprime.two_le; omega, hlB⟩, hlprime⟩
        exact mem_biUnion.mpr ⟨l, hlL, mem_product.mpr
          ⟨mem_filter.mpr ⟨hp,hshift.1⟩, mem_filter.mpr ⟨hq,hshift.2⟩⟩⟩
      · left; left; right; exact ⟨hp,hqR⟩
    · left; left; left; right; exact ⟨hpR,hq⟩
  have hC : C.card ≤ ∑ l ∈ L, (F l).card ^ 2 := by
    simpa only [C, card_product, sq] using
      (card_biUnion_le (s := L) (t := fun l ↦ F l ×ˢ F l))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h₁ := card_union_le (G ∪ (R ×ˢ P) ∪ (P ×ˢ R)) A
  have h₂ := card_union_le (G ∪ (R ×ˢ P)) (P ×ˢ R)
  have h₃ := card_union_le G (R ×ˢ P)
  have hA : A.card ≤ P.card := card_image_le
  simp only [card_product] at h h₁ h₂ h₃
  change P.card ^ 2 ≤ _ + ∑ l ∈ L, (F l).card ^ 2
  nlinarith only [h, h₁, h₂, h₃, hA, hC]

/-- Finite collision estimate for the pair count. Small progressions enter
with additive error `a`. All moduli larger than `H` cost at most `B²/H`. -/
theorem dyadicPairLoss_bound (B H : ℕ) (η a : ℝ) (hB : 8 ≤ B) (hH : 1 ≤ H)
    (ha : 0 ≤ a)
    (hprog : ∀ l : ℕ, l.Prime → 3 ≤ l → l ≤ H →
      ((axisShiftFibre B l).card : ℝ) ≤ (dyadicAxisPrimes B).card / ((l : ℝ)-1) + a) :
    ((dyadicAxisPrimes B).card : ℝ)^2 ≤ (dyadicDisjointPairs B η).card +
      2 * (roughPredecessorPrimes B η).card * (dyadicAxisPrimes B).card +
      (dyadicAxisPrimes B).card + 5/8 * ((dyadicAxisPrimes B).card : ℝ)^2 +
      5 * H * a^2 + (B : ℝ)^2 / H := by
  let P := dyadicAxisPrimes B
  let E := dyadicEligibleAxes B η
  let R := roughPredecessorPrimes B η
  let L := (Icc 3 B).filter Nat.Prime
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ B/2 < p ∧ p ≤ B := by
    obtain ⟨h₁,h₂,h₃⟩ := mem_dyadicAxisPrimes.mp hp
    exact ⟨h₁,by omega,h₃⟩
  have helig (p : ℕ) (hp : p ∈ P) : p ∈ E ∨ p ∈ R := by
    obtain ⟨h₁,h₂,h₃⟩ := hP p hp
    by_cases hsm : ∀ l ∈ (p-1).primeFactors, (l : ℝ) ≤ (B : ℝ)^(1-η)
    · exact Or.inl (mem_dyadicEligibleAxes.mpr ⟨⟨h₂,h₃⟩, h₁, hsm⟩)
    · push Not at hsm
      right
      change p ∈ roughPredecessorPrimes (B : ℝ) η
      simp only [roughPredecessorPrimes, mem_filter]
      exact ⟨mem_erase.mpr ⟨by omega,
        Nat.mem_primesLE.mpr ⟨by simpa using h₃, h₁⟩⟩, hsm⟩
  have hcount : (P.card : ℝ)^2 ≤ (dyadicDisjointPairs B η).card + 2*R.card*P.card +
      P.card + ∑ l ∈ L, ((P.filter (l ∣ · - 1)).card : ℝ)^2 := by
    have h := count_axis_collisions P E R hB hP helig
    dsimp only at h
    exact_mod_cast h
  have hL (l : ℕ) (hl : l ∈ L) : l.Prime ∧ 3 ≤ l :=
    ⟨(mem_filter.mp hl).2,(mem_Icc.mp (mem_filter.mp hl).1).1⟩
  have hshift := shift_fibre_squares P L (fun p hp ↦ ⟨(hP p hp).1.two_le,(hP p hp).2.2⟩)
    hL hH ha (fun l hl hh ↦ hprog l (hL l hl).1 (hL l hl).2 hh)
  change (P.card : ℝ)^2 ≤ (dyadicDisjointPairs B η).card + 2 * R.card * P.card + P.card +
    5/8 * (P.card : ℝ)^2 + 5 * H * a^2 + (B : ℝ)^2/H
  linarith only [hcount, hshift]

end

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionDyadicSupply
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Large dyadic lists of primes with disjoint odd supports

The uniform sieve for rough predecessors and the estimates for small
progressions leave a positive proportion of the ordered pairs of dyadic
primes. Coloring their odd supports then produces both lists simultaneously.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Finset Real

private lemma eventually_power_le_div_log {s : ℝ} (hs : 0 < s) :
    ∀ᶠ B : ℕ in atTop, 16 * (B : ℝ) ^ (1-s) ≤ B / (4 * log B) := by
  have hsmall := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_atTop hs).bound (show (0 : ℝ) < 1/64 by norm_num))
  filter_upwards [hsmall, eventually_ge_atTop (2 : ℕ)] with B h hB
  have hpos : (1 : ℝ) < B := by exact_mod_cast hB
  have hlog := log_pos hpos
  have hbound : log B ≤ (1/64) * (B : ℝ)^s := by
    simpa only [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (Real.rpow_nonneg
      (Nat.cast_nonneg B) _)] using h
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = 64 * (B : ℝ) ^ (1-s) * log B := by ring
    _ ≤ 64 * (B : ℝ) ^ (1-s) * ((1/64) * (B : ℝ)^s) := by gcongr
    _ = (B : ℝ) ^ (1-s) * (B : ℝ)^s := by ring
    _ = (B : ℝ) := by rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]

/-- There are `B^(2-o(1))` eligible dyadic pairs with disjoint odd supports
for a single fixed positive smoothness exponent. -/
theorem dyadicDisjointPairs_supply :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ B : ℕ in atTop,
      (B : ℝ) ^ (2-δ) ≤ (dyadicDisjointPairs B η).card := by
  obtain ⟨K, hK, hr⟩ := roughPredecessor_card_mul_log_bound
  obtain ⟨C, hC, hp⟩ := eventually_dyadicPrimeProgression_bounds
  let η := min (1/4) (1/(512*K))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η ≤ 1/4 := min_le_left _ _
  have hKη : K * η ≤ 1/512 := by
    have h := (le_div_iff₀ (by positivity : 0 < 512*K)).mp
      (min_le_right (1/4 : ℝ) (1/(512*K)))
    dsimp [η]
    linarith only [h]
  refine ⟨η, hη, hη', ?_⟩
  intro δ hδ
  have htop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hp, eventually_ge_atTop (8 : ℕ), htop.eventually_ge_atTop (512*K),
    htop.eventually_ge_atTop (64*(C+1)), eventually_power_le_div_log (s := 1) zero_lt_one,
    eventually_power_le_div_log (half_pos hδ)] with B hpr hB hLK hLC hlarge hpower
  let L := log (B : ℝ)
  let D : ℝ := (dyadicAxisPrimes B).card
  let R : ℝ := (roughPredecessorPrimes B η).card
  let G : ℝ := (dyadicDisjointPairs B η).card
  let H := ⌊L^4⌋₊
  let a := C * B / L^6
  change 512*K ≤ L at hLK
  change 64*(C+1) ≤ L at hLC
  obtain ⟨hcount, hfibre⟩ := hpr
  change (B : ℝ)/(4*L) ≤ D at hcount
  have hL : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hBp : 1 < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hD : 16 ≤ D := by
    simpa using hlarge.trans hcount
  have hηL : K * (η+1/L) ≤ 1/256 := by
    have h := (div_le_iff₀ hLpos).mpr (show K ≤ (1/512)*L by linarith)
    rw [mul_add, mul_one_div]
    linarith only [hKη, h]
  have hR : R ≤ D/64 := by
    have hb := hr B η hBp hη hη'
    change R * L ≤ K*B*(η+1/L) at hb
    have hmul := mul_le_mul_of_nonneg_right hηL (Nat.cast_nonneg B)
    have hcount' := (div_le_iff₀ (by positivity : 0 < 4*L)).mp hcount
    apply le_of_mul_le_mul_right (a := L) _ hLpos
    nlinarith only [hb, hmul, hcount']
  have hH : 1 ≤ H := Nat.le_floor (by simpa using one_le_pow₀ hL (n := 4))
  have herrors := dyadicFloorErrors_le (Nat.cast_nonneg B) hC hLC hcount
  change 5*(H : ℝ)*a^2 + (B : ℝ)^2/H ≤ D^2/8 at herrors
  have hinc := dyadicPairLoss_bound B H η a hB hH (show 0 ≤ a by
    dsimp [a] <;> positivity) (by
    intro l hl hl₃ hlH
    exact hfibre l hl hl₃ ((Nat.cast_le.mpr hlH).trans (Nat.floor_le (by positivity))))
  change D^2 ≤ G + 2*R*D + D + (5/8 : ℝ)*D^2 + 5*(H : ℝ)*a^2 + (B : ℝ)^2/H at hinc
  have hG : D^2 / 8 ≤ G := by
    nlinarith only [hinc, herrors, mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ D),
      mul_nonneg (show 0 ≤ D by positivity) (sub_nonneg.mpr hD)]
  have hpower' : 16 * (B : ℝ)^(1-δ/2) ≤ D := hpower.trans hcount
  have hsq := pow_le_pow_left₀ (show 0 ≤ 16*(B : ℝ)^(1-δ/2) by positivity) hpower' 2
  have heq : ((B : ℝ)^(1-δ/2))^2 = (B : ℝ)^(2-δ) := by
    rw [← Real.rpow_natCast ((B : ℝ)^(1-δ/2)) 2, ← Real.rpow_mul (Nat.cast_nonneg B)]
    norm_num
    congr 1
    ring
  rw [mul_pow, heq] at hsq
  change (B : ℝ)^(2-δ) ≤ G
  nlinarith only [hsq, hG, Real.rpow_nonneg (Nat.cast_nonneg B) (2-δ)]

/-- Two lists of `B^(1-o(1))` eligible primes with coprime odd supports
between lists, for every sufficiently large dyadic cutoff. -/
theorem dyadic_good_prime_lists :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℕ in atTop,
      ∃ R ⊆ dyadicEligibleAxes B η, ∃ S ⊆ dyadicEligibleAxes B η,
        (B : ℝ)^(1-ε) ≤ R.card ∧ (B : ℝ)^(1-ε) ≤ S.card ∧
        ∀ p ∈ R, ∀ q ∈ S, ∀ l : ℕ, l.Prime → l ≠ 2 →
          l ∣ p*(p-1) → ¬ l ∣ q*(q-1) := by
  obtain ⟨η, hη, hcut, hp⟩ := dyadicDisjointPairs_supply
  exact ⟨η, hη, hcut, fun _ hε => dyadicPrimeLists_of_pairCount hp hε⟩

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionRootOrders
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Root orders for the two lists of prime axes

The order for each list combines its predecessor lengths with the largest power
of two allowed by the transform width. Every odd prime dividing this order or
an axis length occurs in the support of a member of the list.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Finset

theorem two_pow_dvd_axisRootOrder (axes : Finset ℕ) {k K : ℕ} (hk : 2^k ≤ K) :
    2^k ∣ axisRootOrder axes K :=
  (pow_dvd_pow 2 (Nat.le_log_of_pow_le Nat.one_lt_two hk)).trans (Nat.dvd_lcm_left _ _)

/-- Odd primes occurring in the list's order or volume divide the product of
a single axis length and its predecessor. -/
theorem exists_axis_of_odd_prime_dvd_rootOrder_mul_prod {axes : Finset ℕ} {K l : ℕ}
    (hl : l.Prime) (hodd : l ≠ 2) (hd : l ∣ axisRootOrder axes K * ∏ p ∈ axes, p) :
    ∃ p ∈ axes, l ∣ p * (p - 1) := by
  rcases hl.dvd_mul.mp hd with h | h
  · rcases hl.dvd_or_dvd_of_dvd_lcm h with htwo | hpred
    · exact (hodd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
        (hl.dvd_of_dvd_pow htwo))).elim
    · obtain ⟨p, hp, hd⟩ := (hl.prime.dvd_finsetProd_iff (fun a : ℕ => a - 1)).mp
        (hpred.trans (lcm_dvd_prod axes _))
      exact ⟨p, hp, dvd_mul_of_dvd_right hd _⟩
  · obtain ⟨p, hp, hd⟩ := (hl.prime.dvd_finsetProd_iff id).mp h
    exact ⟨p, hp, dvd_mul_of_dvd_left hd _⟩

/-- Disjoint odd supports give disjoint odd prime divisors of the two
order-times-volume products. -/
theorem odd_prime_not_dvd_both_axisRootOrders {R S : Finset ℕ} (K : ℕ)
    (hd : ∀ p ∈ R, ∀ q ∈ S, ∀ l : ℕ, l.Prime → l ≠ 2 →
      l ∣ p * (p - 1) → ¬ l ∣ q * (q - 1))
    {l : ℕ} (hl : l.Prime) (ho : l ≠ 2) :
    l ∣ axisRootOrder R K * ∏ p ∈ R, p → ¬ l ∣ axisRootOrder S K * ∏ q ∈ S, q := by
  intro hr hs
  obtain ⟨p, hp, hpr⟩ := exists_axis_of_odd_prime_dvd_rootOrder_mul_prod hl ho hr
  obtain ⟨q, hq, hqs⟩ := exists_axis_of_odd_prime_dvd_rootOrder_mul_prod hl ho hs
  exact hd p hp q hq l hl ho hpr hqs

/-- Packing may select subsets of the two lists after fixing their root
orders. The two resulting order-times-volume products still have disjoint
odd prime divisors. -/
theorem odd_prime_not_dvd_both_packedOrders {R S R' S' : Finset ℕ} (K : ℕ)
    (hR : R' ⊆ R) (hS : S' ⊆ S)
    (hd : ∀ p ∈ R, ∀ q ∈ S, ∀ l : ℕ, l.Prime → l ≠ 2 →
      l ∣ p * (p - 1) → ¬ l ∣ q * (q - 1))
    {l : ℕ} (hl : l.Prime) (ho : l ≠ 2) :
    l ∣ axisRootOrder R K * ∏ p ∈ R', p → ¬ l ∣ axisRootOrder S K * ∏ q ∈ S', q := by
  intro hr hs
  apply odd_prime_not_dvd_both_axisRootOrders K hd hl ho
  · exact hr.trans (mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ id hR))
  · exact hs.trans (mul_dvd_mul_left _ (prod_dvd_prod_of_subset _ _ id hS))

/-- In a dyadic interval above two, every eligible axis belongs to the
full list of primes with smooth predecessor. -/
theorem dyadicEligibleAxes_subset_smoothPredecessorPrimes {B : ℕ} {η : ℝ} (hB : 4 ≤ B) :
    dyadicEligibleAxes B η ⊆ smoothPredecessorPrimes B η := by
  intro p hp
  obtain ⟨⟨hl, hu⟩, hpr, hs⟩ := mem_dyadicEligibleAxes.mp hp
  exact (mem_smoothPredecessorPrimes (Nat.cast_nonneg B)).mpr
    ⟨hpr, by omega, Nat.cast_le.mpr hu, hs⟩

/-- A list supported on smooth predecessors has order dividing the common
smooth order, so the common logarithmic cost bound applies to either list. -/
theorem axisRootOrder_dvd_smoothRootOrder {axes : Finset ℕ} {B η : ℝ}
    (hB : 1 ≤ B) (hcut : 2 ≤ B ^ (1-η))
    (haxes : axes ⊆ smoothPredecessorPrimes B η) :
    axisRootOrder axes ⌊8*B⌋₊ ∣ smoothRootOrder B η := by
  apply Nat.lcm_dvd
  · apply two_pow_dvd_smoothRootOrder hcut
    have hfloor : 1 ≤ ⌊8*B⌋₊ := Nat.le_floor (by push_cast <;> linarith)
    exact (Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega : ⌊8*B⌋₊ ≠ 0))).trans
      (Nat.floor_le (by linarith))
  · exact lcm_dvd fun p hp => predecessor_dvd_smoothRootOrder (by linarith) (haxes hp)

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionDyadicPacking
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packing two smooth, separated lists of Fourier axes

At the cutoff `B = ⌈T^(1+η/3)⌉`, even the cardinality bound for each
monochromatic list exceeds `2T`. This supplies the logarithmic mass for
the two applications of the jet packing lemma.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Finset Real

private theorem eventually_dyadicCard_exceeds {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) :
    ∀ᶠ T : ℝ in atTop,
      2*T < (⌈T ^ (1+η/3)⌉₊ : ℝ) ^ (1-η/8) := by
  let a := 1 + η / 3
  let b := 1 - η / 8
  have hexp : 0 < a * b - 1 := by
    dsimp [a, b]
    nlinarith [mul_pos hη (show 0 < 5 - η by linarith)]
  filter_upwards [(tendsto_rpow_atTop hexp).eventually_ge_atTop 3,
    eventually_gt_atTop (0:ℝ)] with T h₃ hT
  calc
    _ < T * T ^ (a*b-1) := by nlinarith [mul_le_mul_of_nonneg_left h₃ hT.le]
    _ = T ^ (a*b) := by
      conv_lhs => arg 1; rw [← rpow_one T]
      rw [← rpow_add hT]
      congr 1
      ring
    _ = (T ^ a) ^ b := rpow_mul hT.le _ _
    _ ≤ _ := rpow_le_rpow (rpow_nonneg hT.le _) (Nat.le_ceil _) (by dsimp [b] <;> linarith)

/-- For one fixed smoothness exponent both separated lists have enough
logarithmic mass at the cutoff used for dyadic transfer. -/
theorem eventually_dyadicLogMass_lists :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∀ᶠ T : ℝ in atTop,
      let B := dyadicPackingCutoff η T
      ∃ R ⊆ dyadicEligibleAxes B η, ∃ S ⊆ dyadicEligibleAxes B η,
        2*T < ∑ p ∈ R, log p ∧ 2*T < ∑ q ∈ S, log q ∧
          ∀ p ∈ R, ∀ q ∈ S, ∀ l : ℕ, l.Prime → l ≠ 2 →
            l ∣ p*(p-1) → ¬ l ∣ q*(q-1) := by
  obtain ⟨η, hη, hη', hsupply⟩ := dyadic_good_prime_lists
  refine ⟨η, hη, hη', ?_⟩
  have hcut : Tendsto (dyadicPackingCutoff η) atTop atTop :=
    tendsto_natCast_atTop_iff.mp (tendsto_dyadicPackingCutoff hη)
  filter_upwards [hcut.eventually (hsupply (η/8) (by positivity)),
    eventually_dyadicCard_exceeds hη hη', hcut.eventually_ge_atTop 6] with T hpair hc hB
  let B := dyadicPackingCutoff η T
  obtain ⟨R, hR, S, hS, hcR, hcS, hd⟩ := hpair
  have hmass (P : Finset ℕ) (hp : P ⊆ dyadicEligibleAxes B η) (hcard : 2*T < P.card) :
      2*T < ∑ p ∈ P, log p := by
    apply hcard.trans_le
    calc
      _ = ∑ _ ∈ P, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p h
        have hlow := (mem_dyadicEligibleAxes.mp (hp h)).1.1
        have hh : 3 ≤ p := by change 6 ≤ B at hB; omega
        exact (lt_log_iff_exp_lt (by positivity)).mpr (exp_one_lt_three.trans_le (by exact_mod_cast hh)) |>.le
  exact ⟨R, hR, S, hS, hmass _ hR (hc.trans_le hcR), hmass _ hS (hc.trans_le hcS), hd⟩

/-- A colored list with sufficient mass can be packed using the degree of
its own root order. -/
private theorem packDyadicList (F : Type*) [Field F] [CharZero F] {n B : ℕ} {η : ℝ}
    (hn : 0 < n) (hB : 6 ≤ B) (hcut : 2 ≤ (B : ℝ) ^ (1-η))
    (hbudget : (smoothRootOrder B η : ℝ) * (B : ℝ)^2 ≤ n)
    (hshort : log (6 * (smoothRootOrder B η : ℝ) * (8*(B : ℝ)^2+1)) ≤ (log n) ^ (1-η/2))
    (P : Finset ℕ) (hP : P ⊆ dyadicEligibleAxes B η) (hmass : 2*log n < ∑ p ∈ P, log p) :
    ∃ D : DyadicAxisPacking F η n B, D.pool = P := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have hprops (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 3 ≤ p ∧ (p : ℝ) ≤ B := by
    obtain ⟨⟨hl, hu⟩, hpr, _⟩ := mem_dyadicEligibleAxes.mp (hP hp)
    exact ⟨hpr, by omega, by exact_mod_cast hu⟩
  have hsub := hP.trans (dyadicEligibleAxes_subset_smoothPredecessorPrimes (by omega))
  let M := axisRootOrder P (8*B)
  have hMdvd : M ∣ smoothRootOrder B η := by
    have hf : ⌊8 * (B : ℝ)⌋₊ = 8 * B := by norm_cast; exact Nat.floor_natCast _
    simpa only [M, hf] using axisRootOrder_dvd_smoothRootOrder hB' hcut hsub
  have hM : 0 < M := axisRootOrder_pos _ fun p hp ↦ (hprops p hp).1.two_le
  let : NeZero M := ⟨hM.ne'⟩
  let : NeZero (M : F) := ⟨Nat.cast_ne_zero.mpr hM.ne'⟩
  let : FiniteDimensional F (CyclotomicField M F) := IsCyclotomicExtension.finite_of_singleton M F _
  let e := listCyclotomicDegree F P B
  have he : 0 < e := Module.finrank_pos (R := F) (M := CyclotomicField M F)
  have heM : e ≤ M := working_cyclotomic_finrank_le F
  have hes : (e : ℝ) ≤ smoothRootOrder B η :=
    Nat.cast_le.mpr (heM.trans (Nat.le_of_dvd (smoothRootOrder_pos B η) hMdvd))
  have heB := (mul_le_mul_of_nonneg_right hes (sq_nonneg (B : ℝ))).trans hbudget
  obtain ⟨pack⟩ := exists_primeJetPacking P hn he hprops hmass heB
  have hr : (0 : ℝ) < pack.jet := (lt_of_lt_of_le zero_lt_one hB').trans_le pack.jet_lower
  refine ⟨⟨P, hP, hMdvd, pack, ?_⟩, rfl⟩
  change log (6 * (e : ℝ) * pack.jet) ≤ _
  apply le_trans _ hshort
  apply log_le_log (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hes (by norm_num)) pack.jet_upper hr.le (by positivity)

/-- At every sufficiently large input length there are two packed boxes.
The head field may in particular be the Gaussian rationals. Each extension
degree is computed from its pool before the subset of axes is selected, and
the two order-times-volume products have disjoint odd-prime support. -/
theorem eventually_dyadicAxisPacking (F : Type*) [Field F] [CharZero F] :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧ ∀ᶠ n : ℕ in atTop,
      let B := dyadicPackingCutoff η (log n)
      ∃ D₁ D₂ : DyadicAxisPacking F η n B, ∀ l : ℕ, l.Prime → l ≠ 2 →
        l ∣ axisRootOrder D₁.pool (8*B) * (∏ p ∈ D₁.packing.axes, p) →
          ¬ l ∣ axisRootOrder D₂.pool (8*B) * (∏ q ∈ D₂.packing.axes, q) := by
  obtain ⟨η, hη, hη', hlists⟩ := eventually_dyadicLogMass_lists
  refine ⟨η, hη, hη', ?_⟩
  have hT : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hBt := (tendsto_dyadicPackingCutoff hη).comp hT
  have hcut := ((tendsto_rpow_atTop (show 0 < 1-η by linarith)).comp hBt).eventually_ge_atTop 2
  filter_upwards [hT.eventually hlists, hT.eventually (eventually_dyadicPackingCutoff_bounds hη hη'),
    hcut, hBt.eventually_ge_atTop 6, eventually_gt_atTop (0:ℕ)] with n hmass hbounds hc hB hn
  let B := dyadicPackingCutoff η (log n)
  obtain ⟨R, hR, S, hS, hmR, hmS, hsep⟩ := hmass
  obtain ⟨hshort, hbudget⟩ := hbounds
  rw [exp_log (by positivity)] at hbudget
  change (6 : ℝ) ≤ (B : ℝ) at hB
  have hB' : 6 ≤ B := by exact_mod_cast hB
  obtain ⟨D₁, h₁⟩ := packDyadicList F hn hB' hc hbudget hshort R hR hmR
  obtain ⟨D₂, h₂⟩ := packDyadicList F hn hB' hc hbudget hshort S hS hmS
  subst R S
  refine ⟨D₁, D₂, ?_⟩
  intro l hl hodd
  exact odd_prime_not_dvd_both_packedOrders (8*B) D₁.packing.axes_subset D₂.packing.axes_subset hsep hl hodd

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PackedParameters
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Simultaneous choice of the three packed prime lists

The progression at two and the disjoint dyadic lists may have different
smoothness exponents. The maximum of their two contraction exponents gives
a common cutoff for the recurrence, independent of the kernel exponent.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Real Filter Finset

theorem PrimeJetPacking.childCutoff_pos {P : Finset ℕ} {n e k : ℕ} {B : ℝ}
    (pack : PrimeJetPacking P n e B) (hn : 0 < n) (hk : 0 < k) : 0 < pack.childCutoff k := by
  have hvol : 0 < (∏ p ∈ pack.axes, p)*e*pack.jet :=
    (by omega : 0 < 8*n).trans_le pack.volume_lower
  have he : e ≠ 0 := by rintro rfl; simp at hvol
  have hr : pack.jet ≠ 0 := by intro hz; simp [hz] at hvol
  exact Nat.mul_pos (Nat.mul_pos hk (Nat.pos_of_ne_zero he)) (Nat.pos_of_ne_zero hr)

/-- For every sufficiently large parent length, the three local circuits
may use one common child cutoff with a fixed contraction exponent. -/
theorem eventually_protectedPackings (F : Type*) [Field F] [CharZero F] :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ᶠ n : ℕ in atTop, Nonempty (ProtectedPackings F n σ) := by
  obtain ⟨η₀, c, hη₀, hη₀', hc, hat⟩ := eventually_atTwoPrimeJetPacking
  obtain ⟨η, hη, hη', hdy⟩ := eventually_dyadicAxisPacking F
  let σ := max (1-η₀/2) (1-η/2)
  have hσ₀ : 1-η₀/2 ≤ σ := le_max_left ..
  have hσ₁ : 1-η/2 ≤ σ := le_max_right ..
  refine ⟨σ, (by linarith : 0 < 1-η₀/2).trans_le hσ₀, max_lt (by linarith) (by linarith), ?_⟩
  have ht : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwidth₀ := ((tendsto_smoothPackingCutoff hc).comp ht).eventually_ge_atTop 6
  have hwidth := ((tendsto_dyadicPackingCutoff hη).comp ht).eventually_ge_atTop 6
  have hb₀ := ht.eventually (eventually_ceil_power_le_sq (c := 3/c) (by positivity)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num))
  have hb := ht.eventually (eventually_ceil_power_le_sq (c := 1) (by norm_num)
    (by linarith : (0:ℝ) ≤ 1+η/3) (by linarith))
  filter_upwards [hat, hdy, hwidth₀, hwidth, hb₀, hb, ht.eventually_ge_atTop 1]
    with n ha hd hwidth₀ hwidth hb₀ hb hT
  let T := log (n:ℝ)
  let B₀ := smoothPackingCutoff c T
  let B := dyadicPackingCutoff η T
  let P := atTwoEligiblePrimes B₀ η₀
  let M := atTwoRootOrder P B₀
  change 1 ≤ T at hT
  change (6:ℝ) ≤ B₀ at hwidth₀
  change (6:ℝ) ≤ B at hwidth
  change (⌈3/c * T^(1:ℝ)⌉₊ : ℝ) ≤ T^2 at hb₀
  change (⌈1*T^(1+η/3)⌉₊ : ℝ) ≤ T^2 at hb
  obtain ⟨hodd, hthree, A, hsp, hshort₀⟩ := ha
  obtain ⟨D₁, D₂, hsep⟩ := hd
  change PrimeJetPacking P n M.totient B₀ at A
  change DyadicAxisPacking F η n B at D₁ D₂
  have hcut₀ : (B₀ : ℝ) ≤ T^2 := by simpa only [B₀, smoothPackingCutoff, rpow_one,
    div_mul_eq_mul_div] using hb₀
  have hcut : (B : ℝ) ≤ T^2 := by simpa only [B, dyadicPackingCutoff, one_mul] using hb
  refine ⟨⟨B₀, B, by exact_mod_cast hwidth₀, by exact_mod_cast hwidth, hcut₀, hcut, P, M,
    hodd, hthree, A, ?_, η, D₁, D₂, hsep, ?_⟩⟩
  · intro p hp
    have hmem := A.axes_subset hp
    obtain ⟨hd, _⟩ := Finset.mem_inter.mp hmem
    obtain ⟨hd, _⟩ := Finset.mem_filter.mp hd
    obtain ⟨hpr, _, hup⟩ := mem_dyadicAxisPrimes.mp hd
    exact ⟨hpr, hup, hsp p hp⟩
  · have h₀ : log (A.childCutoff 8 : ℕ) ≤ T^σ := by
      apply le_trans _ (rpow_le_rpow_of_exponent_le hT hσ₀)
      simpa only [PrimeJetPacking.childCutoff, Nat.cast_mul, Nat.cast_ofNat] using hshort₀
    have hD (D : DyadicAxisPacking F η n B) : log (D.packing.childCutoff 6 : ℕ) ≤ T^σ := by
      apply le_trans _ (rpow_le_rpow_of_exponent_le hT hσ₁)
      simpa only [PrimeJetPacking.childCutoff, Nat.cast_mul, Nat.cast_ofNat] using D.short_log
    rcases le_total (A.childCutoff 8) (max (D₁.packing.childCutoff 6) (D₂.packing.childCutoff 6)) with h | h
    · rw [max_eq_right h]
      rcases le_total (D₁.packing.childCutoff 6) (D₂.packing.childCutoff 6) with h' | h'
      · simpa only [max_eq_right h'] using hD D₂
      · simpa only [max_eq_left h'] using hD D₁
    · simpa only [max_eq_left h] using h₀

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PackedReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # From the two local prime-axis constructions to integral open descent -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Filter Real

/-- The packing and contraction parameters can be selected independently
of the gate-work estimate. At the chosen lengths the two local circuit
constructions give precisely the integer recurrence with coefficient 540. -/
theorem integralOpenDescent_of_packedCircuits {F : Type*} [Field F] [CharZero F]
    {β γ C₀ C₁ : ℝ} (hβ : 0 ≤ β) (hβγ : β < γ) (hγ : γ ≤ 1) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (ha : AtTwoPackedCircuits β C₀) (hd : DyadicPackedCircuits F β C₁) :
    IntegralOpenDescent γ := by
  obtain ⟨σ, hσ, hσ', hpack⟩ := eventually_protectedPackings F
  refine ⟨σ, hσ, hσ', 162*(C₀+2*C₁)+4, by positivity, ?_⟩
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hpack, ht.eventually_ge_atTop 3, eventually_gt_atTop (0:ℕ),
    eventually_widthWork_le hβ hβγ hγ] with n ⟨d⟩ hT hn hwork
  change 3 ≤ log (n:ℝ) at hT
  let a := d.atTwo.childCutoff 8
  let b := d.first.packing.childCutoff 6
  let c := d.second.packing.childCutoff 6
  let s := max a (max b c)
  have ha' : a ≤ s := le_max_left ..
  have hb' : b ≤ s := (le_max_left ..).trans (le_max_right ..)
  have hc' : c ≤ s := (le_max_right ..).trans (le_max_right ..)
  have hapos : 0 < a := d.atTwo.childCutoff_pos hn (by decide)
  have hbpos : 0 < b := d.first.packing.childCutoff_pos hn (by decide)
  have hcpos : 0 < c := d.second.packing.childCutoff_pos hn (by decide)
  obtain ⟨B, hB, len, p, hp, hlen, hvol, hcost⟩ := assembleProtectedPackedLists
    d.second.orderTimesVolume_pos d.separate
    (ha n d.B₀ d.M d.P d.atTwo hn d.width₀ d.order_odd d.three_dvd d.axis_spec)
    (hd d.η n d.B d.first hn d.width) (hd d.η n d.B d.second hn d.width)
  let _ := hB
  refine ⟨s, B, hB, len, p, hapos.trans_le ha', d.short, hlen, hvol, hp, ?_⟩
  let W := convolutionGauge γ (log n) + (log (log n))^3 * convolutionEnvelope s
  have hx : (1:ℝ) ≤ d.B₀ := by exact_mod_cast (by have := d.width₀; omega : 1 ≤ d.B₀)
  have hy : (1:ℝ) ≤ d.B := by exact_mod_cast (by have := d.width; omega : 1 ≤ d.B)
  have h₀ := hwork d.atTwo hC₀ hx d.cutoff₀ hapos ha'
  have h₁ := hwork d.first.packing hC₁ hy d.cutoff hbpos hb'
  have h₂ := hwork d.second.packing hC₁ hy d.cutoff hcpos hc'
  have hone : 1 ≤ W := by
    have hlog := log_nonneg (by linarith : 1 ≤ log (n:ℝ))
    have henv := convolutionEnvelope_one_le (hapos.trans_le ha')
    exact (convolutionGauge_one_le (hβ.trans hβγ.le) hγ _).trans (le_add_of_nonneg_right (by positivity))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  change (p.linearCost : ℝ)/n ≤ (162*(C₀+2*C₁)+4)*W
  apply (div_le_iff₀ hn').mpr
  change (p.linearCost : ℝ) ≤ d.atTwo.widthWork C₀ β a + d.first.packing.widthWork C₁ β b +
    d.second.packing.widthWork C₁ β c + 4*n at hcost
  change _ ≤ 162*C₀*n*W at h₀
  change _ ≤ 162*C₁*n*W at h₁ h₂
  have h₄ : 4*(n:ℝ) ≤ 4*n*W := le_mul_of_one_le_right (by positivity) hone
  linarith only [hcost, h₀, h₁, h₂, h₄]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeJetPacking_AtTwoPackedAxes
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual two-local axes of a prime jet packing

The primes in the packing simultaneously specify its CRT address, the
two-orbit transforms, and the total number of split products. All products
use the same long height, including the sector with no active axes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace PrimeJetPacking

open Deformation
open scoped BigOperators Classical

variable {P : Finset ℕ} {n B M : ℕ} (A : PrimeJetPacking P n M.totient B)

theorem card_atTwoPoint (hp : ∀ i : A.axes, i.val % 4 = 3) :
    Fintype.card A.AtTwoPoint = ∏ p ∈ A.axes, p := by
  let K (i : A.axes) := Fin 2 × Fin ((i.val-1)/2)
  let e : A.AtTwoPoint ≃ (∀ i, Option (K i)) := ConvolutionGrid.sectorEquiv (K := K)
  calc
    Fintype.card A.AtTwoPoint = Fintype.card (∀ i, Option (K i)) := Fintype.card_congr e
    _ = ∏ i : A.axes, i.val := by
      convert! ConvolutionGrid.card_atTwoGrid (fun i : A.axes => i.val) hp using 1
      all_goals try with_reducible_and_instances rfl
      simp only [← Nat.card_eq_fintype_card, K]
    _ = _ := Finset.prod_coe_sort A.axes id

end PrimeJetPacking

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_PrimeJetPacking_DyadicPackedAssemblyCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The volume and linear work of the split products in a protected list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace PrimeJetPacking

open Real
open scoped BigOperators

variable {P L : Finset ℕ} {n e : ℕ} {B C β : ℝ} (pack : PrimeJetPacking P n e B)

theorem card_dyadicPoint (hp : ∀ p ∈ pack.axes, 0 < p) :
    Fintype.card pack.DyadicPoint = ∏ p ∈ pack.axes, p := by
  classical
  rw [Fintype.card_congr (ConvolutionGrid.sectorEquiv (K := fun i : pack.axes => Fin (i.val-1))),
    Fintype.card_pi, ← Finset.prod_coe_sort pack.axes (fun p => p)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fintype.card_option, Fintype.card_fin]
  have := hp i.val i.property
  omega

/-- The recovery threshold at a sector never exceeds three times the input jet height. -/
theorem dyadicHeight_le (S : Finset pack.axes) : 2*pack.jet + S.card ≤ 3*pack.jet := by
  have h : pack.axes.card ≤ pack.jet := by exact_mod_cast pack.axes_le.trans pack.jet_lower
  have hS := S.card_le_univ
  rw [Fintype.card_coe] at hS
  omega

/-- Add the gather and the local jet encoders and decoders to the two input
transforms and the output transform. The child-length factor is six for
the dyadic list (`k=3`) and eight for the at-two list (`k=4`). -/
theorem protectedList_of_jetBlockCost {J : Type} [Fintype J]
    (hn : 0 < n) (hB : 1 ≤ B) {k : ℕ} (hk : 0 < k)
    (hcard : Fintype.card J = ∏ p ∈ pack.axes, p)
    (h : J → ℕ) (hh : ∀ j, 0 < h j ∧ h j ≤ k*pack.jet) {a d : ℕ}
    (q : OpenConvolution (protectedRationals L) n (J × Fin 3) (jetBlockLength (fun _ => e) h))
    (hq : q.RealizesMultiple 1)
    (hcost : q.linearCost ≤ 2*a+d+e*pack.jet*(∏ p ∈ pack.axes, p) +
      ∑ j, JetAssembly.blockCost e (h j))
    (htrans : ((2*a+d : ℕ) : ℝ) ≤ pack.widthWork C β (pack.childCutoff (2*k))) :
    ProtectedPackedList n L (3*(2*k)*(9*n)) (pack.childCutoff (2*k))
      (pack.widthWork (C+9+324*k) β (pack.childCutoff (2*k))) := by
  have hv : 0 < (∏ p ∈ pack.axes, p) * e * pack.jet :=
    (by omega : 0 < 8*n).trans_le pack.volume_lower
  have he : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  have hr : 0 < pack.jet := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hv)
  let s := pack.childCutoff (2*k)
  have hes : e ≤ s := by
    change e ≤ (2*k)*e*pack.jet
    calc
      e ≤ (2*k)*e := Nat.le_mul_of_pos_left e (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ hr
  refine ⟨_, inferInstance, _, q, hq, ?_,
    JetAssembly.sum_childLength_le_of_packing pack hcard h (fun j => (hh j).2), ?_⟩
  · intro j
    change 0 < 2*e*h j.1 ∧ 2*e*h j.1 ≤ (2*k)*e*pack.jet
    refine ⟨by have := (hh j.1).1; positivity, ?_⟩
    exact (Nat.mul_le_mul_left (2*e) (hh j.1).2).trans_eq (by ring)
  · have hc := JetAssembly.sum_blockCost_div_le_of_packing pack hn he hes hcard h (fun j => (hh j).2)
    have hc' := (div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mp hc
    let W := (1+log B)^2 * ((1+logb 2 n)^β + (1+log (2+pack.jet))*convolutionEnvelope s)
    have hEW : convolutionEnvelope s ≤ W := AtTwoCost.envelope_le_rate hn (he.trans_le hes) hB
    have hW := (convolutionEnvelope_one_le (he.trans_le hes)).trans hEW
    have hvol : e*pack.jet*(∏ p ∈ pack.axes, p) ≤ 9*n := by
      simpa only [mul_rotate] using pack.volume_upper
    have hcost' : (q.linearCost : ℝ) ≤ ((2*a+d : ℕ):ℝ) + 9*n +
        ((∑ j, JetAssembly.blockCost e (h j) : ℕ):ℝ) := by
      exact_mod_cast hcost.trans (Nat.add_le_add_right (Nat.add_le_add_left hvol _) _)
    have hgather := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ 9*(n:ℝ))
    have hblock := mul_le_mul_of_nonneg_left hEW (by positivity : 0 ≤ 324*(k:ℝ)*n)
    change ((2*a+d : ℕ):ℝ) ≤ C*n*(1+log B)^2*_ at htrans
    change _ ≤ (C+9+324*(k:ℝ))*n*(1+log B)^2*_
    dsimp only [W,s] at hW hEW hgather hblock hc'
    linarith only [hcost', htrans, hc', hgather, hblock]

/-- The split products on all the dyadic sectors give the required protected
list. In addition to the transform work, 981 times the width factor covers
the packing gather and every jet decoder and encoder. -/
theorem protectedList_of_dyadicSectors (hn : 0 < n) (hB : 1 ≤ B)
    (hp : ∀ p ∈ pack.axes, 0 < p) {a d : ℕ}
    (q : OpenConvolution (protectedRationals L) n (pack.DyadicPoint × Fin 3)
      (jetBlockLength (fun _ => e) (fun j => 2*pack.jet + j.1.card)))
    (hq : q.RealizesMultiple 1)
    (hcost : q.linearCost ≤ 2*a+d+e*pack.jet*(∏ p ∈ pack.axes, p) +
      ∑ j : pack.DyadicPoint, JetAssembly.blockCost e (2*pack.jet+j.1.card))
    (htrans : ((2*a+d : ℕ) : ℝ) ≤ pack.widthWork C β (pack.childCutoff 6)) :
    ProtectedPackedList n L (3*6*(9*n)) (pack.childCutoff 6)
      (pack.widthWork (C+981) β (pack.childCutoff 6)) := by
  have hr : 0 < pack.jet := by
    have h := (by omega : 0 < 8*n).trans_le pack.volume_lower
    exact Nat.pos_of_ne_zero fun hz => by simp [hz] at h
  have H := pack.protectedList_of_jetBlockCost hn hB (k := 3) (by decide)
    (pack.card_dyadicPoint hp) (fun j => 2*pack.jet+j.1.card)
    (fun j => ⟨by positivity, pack.dyadicHeight_le j.1⟩) q hq hcost htrans
  convert H using 2
  all_goals try with_reducible_and_instances rfl
  norm_num
  ring

end PrimeJetPacking

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_AtTwoPackedReduction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The packed open convolution at the prime two

Each transformed grid position has a jet of height twice the original height
plus twice the number of prime axes. All three product calls at that position
fit the child length cutoff, and the transform work is charged to the volume
of the original packing.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open ConvolutionGrid Deformation Polynomial
open scoped BigOperators Classical

variable {n B M : ℕ}

/-- The protected prime-axis and jet circuits, followed by CRT packing and
readout, compute ordinary convolution at the cost of the two transforms,
the gather, and the point products. -/
private theorem open_convolution_at_two {σ : Type} [Fintype σ] {p : σ → ℕ}
    [∀ i, Fact (p i).Prime] {hM : Odd M} {hp : ∀ i, p i % 4 = 3} {h7 : ∀ i, 7 ≤ p i}
    {r s : ℕ} {β C : ℝ} (a : ∀ i, AtTwoPrimeAxis M (p i) hM (hp i) (h7 i))
    (width : ∀ i, (p i-1)/2 ≤ B) (h3 : ∀ k, 3^k ≤ 8*B → 3^k ∣ M)
    (hr : 0 < r) (hd : Fintype.card σ ≤ r) (hs : 2*M.totient*(2*r+2*Fintype.card σ) ≤ s)
    (hv : ∏ i, p i ≤ n) (hB : 6 ≤ B) (cop : Pairwise (Function.onFun Nat.Coprime p))
    (cap : 8*n ≤ M.totient*r*(∏ i, p i)) (ht : IntegralShearBound β C) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    let J := Σ S : Finset σ, ∀ i : S, Fin 2 × Fin ((p i.val-1)/2)
    let H := fun _ : J => 2*r+2*Fintype.card σ
    ∃ u v : ℕ, ((2*u+v : ℕ) : ℝ) ≤ 3*(3*AtTwoCost.wordConstant C β+192)*
        (((∏ i, p i : ℕ) : ℝ)*M.totient*r)*AtTwoCost.rate n r s B β ∧
      ∃ q : OpenConvolution TwoLocalBase n (J × Fin 3) (jetBlockLength (fun _ => M.totient) H),
        q.RealizesMultiple 1 ∧ q.linearCost ≤ 2*u+v+M.totient*r*(∏ i, p i)+
          ∑ b, JetAssembly.blockCost M.totient (H b) := by
  intro J H
  have grid := assembleAtTwoGrid a width h3 hr hd hs hv hB ht hβ hC
  exact exists_openConvolution_of_atTwoGrid p cop hM.pos hr
    (B := J) (H := H) (fun _ => by dsimp [H]; omega) cap grid

/-- The long jet height and the number of sectors give the required child
length, total child volume and linear work in this packing. -/
theorem PrimeJetPacking.protectedList_of_atTwoOpen {n B M : ℕ} {P : Finset ℕ}
    (A : PrimeJetPacking P n M.totient B) (hn : 0 < n) (hB : 6 ≤ B)
    {hM : Odd M} (a : A.AtTwoPackedAxes hM) {β C : ℝ} (hC : 0 ≤ C)
    {u v : ℕ}
    (huv : ((2*u+v:ℕ) : ℝ) ≤ 3*(3*AtTwoCost.wordConstant C β+192)*
      (((∏ i : A.axes, i.val : ℕ) : ℝ)*M.totient*A.jet)*
      AtTwoCost.rate n A.jet (A.childCutoff 8) B β)
    (q : OpenConvolution TwoLocalBase n (A.AtTwoPoint × Fin 3)
      (jetBlockLength (fun _ => M.totient) (fun _ => 2*A.jet+2*Fintype.card A.axes)))
    (hq : q.RealizesMultiple 1)
    (hc : q.linearCost ≤ 2*u+v+M.totient*A.jet*(∏ i : A.axes, i.val) +
      ∑ _ : A.AtTwoPoint, JetAssembly.blockCost M.totient (2*A.jet+2*Fintype.card A.axes)) :
    ProtectedPackedList n {2} (3*8*(9*n)) (A.childCutoff 8)
      (A.widthWork (27*(3*AtTwoCost.wordConstant C β+192)+1305) β (A.childCutoff 8)) := by
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hh := AtTwoCost.weighted_cost_le_widthWork (β := β) A hn (A.childCutoff_pos hn (by decide : 0 < 8)) hB' hC
  have hprod : (∏ i : A.axes, i.val) = ∏ p ∈ A.axes, p := Finset.prod_coe_sort A.axes id
  rw [hprod] at huv hc
  have hp := A.protectedList_of_jetBlockCost (L := {2}) (C := 27*(3*AtTwoCost.wordConstant C β+192))
    (β := β) (J := A.AtTwoPoint) hn hB' (k := 4) (by decide) (A.card_atTwoPoint a.mod4)
    (fun _ => 2*A.jet+2*Fintype.card A.axes) (fun _ => a.long_height) q hq hc (huv.trans hh)
  convert hp using 2
  all_goals try with_reducible_and_instances rfl
  norm_num
  ring

private theorem sum_instance_eq {ι : Type*} (a b : Fintype ι) (f : ι → ℕ) :
    Finset.sum (@Finset.univ ι a) f = Finset.sum (@Finset.univ ι b) f := by
  cases Subsingleton.elim a b
  rfl

/-- The unit-shear tensor circuit supplies the two-local list for the
integral convolution descent, with an absolute work multiplier depending
only on the exponent and the shear bound. -/
theorem atTwoPackedCircuits_of_integralShear {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (ht : IntegralShearBound β C) : ∃ K > (0 : ℝ), AtTwoPackedCircuits β K := by
  have hK := AtTwoCost.wordConstant_nonneg (β := β) hC
  refine ⟨27*(3*AtTwoCost.wordConstant C β+192)+1305, by positivity, ?_⟩
  intro n B M P A hn hB hM h3 hp
  let a := A.atTwoPackedAxes hM hp
  let := a.prime
  have hc : 2*M.totient*(2*A.jet+2*Fintype.card A.axes) ≤ A.childCutoff 8 := by
    change _ ≤ 8*M.totient*A.jet
    calc
      _ ≤ 2*M.totient*(4*A.jet) := Nat.mul_le_mul_left _ a.long_height.2
      _ = _ := by ring
  obtain ⟨u, v, huv, q, hq, hcost⟩ := open_convolution_at_two a.axis a.half_le h3 a.jet_pos
    a.count_le hc a.volume_le hB a.coprime a.capacity ht hβ hC
  apply A.protectedList_of_atTwoOpen hn hB a hC huv q hq
  refine hcost.trans (Nat.add_le_add_left (le_of_eq ?_) _)
  exact sum_instance_eq _ _ _

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPrimeWordLift
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Extending a prime-orbit word by the scalar address -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation

open Matrix

variable {R : Type*} {m : ℕ}

/-- A protected scalar address does not change the depth or workspace of an orbit word. -/
theorem occupiedWord_dyadicPrimeOrbitBlock [CommSemiring R] {W : Type}
    [Fintype W] [DecidableEq W] {d : ℕ} {A : Matrix (Fin m) (Fin m) R}
    (h : OccupiedWord W d A) : OccupiedWord W d (dyadicPrimeOrbitBlock A) := by
  let split := (Equiv.optionEquivSumPUnit.{0} (Fin m)).trans (Equiv.sumComm _ _)
  let e := (split.sumCongr (Equiv.refl W)).trans (Equiv.sumAssoc _ _ _)
  have hp := (layerWord_parallel (layerWord_one (I := PUnit) d) h).relabel e.symm
  convert hp using 1
  all_goals try with_reducible_and_instances rfl
  ext (i | w) (j | v)
  · cases i <;> cases j <;> rfl
  · cases i <;> rfl
  · cases j <;> rfl
  · rfl

/-- Multiplication acts independently on the scalar and orbit blocks. -/
theorem dyadicPrimeOrbitBlock_mul [Semiring R] (A B : Matrix (Fin m) (Fin m) R) :
    dyadicPrimeOrbitBlock (A * B) = dyadicPrimeOrbitBlock A * dyadicPrimeOrbitBlock B := by
  ext i j
  cases i <;> cases j <;> simp [dyadicPrimeOrbitBlock, Matrix.mul_apply, Fintype.sum_option]

theorem dyadicPrimeOrbitBlock_one [Semiring R] :
    dyadicPrimeOrbitBlock (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [dyadicPrimeOrbitBlock, Matrix.one_apply]

/-- Inversion of an invertible orbit block fixes the distinguished address. -/
theorem dyadicPrimeOrbitBlock_inv [CommRing R] {A : Matrix (Fin m) (Fin m) R} (hA : IsUnit A) :
    (dyadicPrimeOrbitBlock A)⁻¹ = dyadicPrimeOrbitBlock A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← dyadicPrimeOrbitBlock_mul, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA),
    dyadicPrimeOrbitBlock_one]

end Deformation

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPrimeWordMix
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The singleton and constant frequency in the dyadic prime transform

With orbit length `m = p - 1`, first add the orbit sum to the singleton.
Multiplying the constant frequency by `-p/m` and adding the new singleton then
gives the binomial constant coefficient. All other frequencies only need scaling.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
namespace Deformation

open Matrix

variable {R : Type*} [CommRing R] {m : ℕ}

private theorem dyadicShearPair {I : Type} [Fintype I] [DecidableEq I]
    {i j : I} (hij : i ≠ j) :
    let T := transvection i j (1:R)
    LayerWord 3 T ∧ LayerWord 3 T⁻¹ := by
  have hinv : (transvection i j (1:R))⁻¹ = transvection i j (-1) :=
    Matrix.inv_eq_left_inv (by rw [transvection_mul_transvection_same _ _ hij,
      neg_add_cancel, transvection_zero])
  exact ⟨layerWord_transvection_unit hij 1,
    hinv ▸ layerWord_transvection_unit hij (-1)⟩

/-- Both directions of the singleton conversion have bounded depth independently
of the prime. -/
theorem dyadicPrimeMix_layerWords (z : Fin m) (hm : IsUnit (m:R))
    (hp : IsUnit ((m:R) + 1)) (d : Fin m → Rˣ) :
    LayerWord 7 (dyadicPrimeMix z hm hp d) ∧ LayerWord 7 (dyadicPrimeMix z hm hp d)⁻¹ := by
  let s := dyadicPrimeScales z hm hp d
  let D := diagonal (fun i => (s i : R))
  have hD : LayerWord 1 D :=
    layerWord_of_layer (layerMatrix_diagonal_units fun i => (s i).isUnit)
  have hE : D⁻¹ = diagonal fun i => (↑(s i)⁻¹ : R) :=
    Matrix.inv_eq_left_inv (by simp [D, diagonal_mul_diagonal])
  have hDi : LayerWord 1 D⁻¹ := hE ▸
    layerWord_of_layer (layerMatrix_diagonal_units fun i => (s i)⁻¹.isUnit)
  have hA := dyadicShearPair (R := R) (Option.some_ne_none z)
  have hB := dyadicShearPair (R := R) (Option.some_ne_none z).symm
  refine ⟨layerWord_mul hA.1 (layerWord_mul hD hB.1), ?_⟩
  unfold dyadicPrimeMix
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  exact layerWord_mul (layerWord_mul hB.2 hDi) hA.2

end Deformation

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPrimeWord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Prime-axis words for the dyadic-list CRT

An arbitrary-order Fourier transform runs on the nonzero orbit with its original
occupied workspace. A diagonal and two row additions then convert to the scalar
and binomial basis. The inverse uses the factors in reverse order.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
namespace Deformation

open Matrix

variable {R : Type*} [CommRing R] {m : ℕ}

theorem dyadicPrimeForwardMatrix_factor (z : Fin m) (hz : z.val = 0)
    (u : Rˣ) (hm : IsUnit (m:R)) (hp : IsUnit ((m:R) + 1))
    (d : Fin m → Rˣ) (hd : (d z : R) = -1) :
    dyadicPrimeForwardMatrix z u hm d =
      dyadicPrimeMix z hm hp d * dyadicPrimeOrbitBlock (geometricMatrix m (u:R)) := by
  have hm' : (m:R) * (↑hm.unit⁻¹ : R) = 1 := by
    nth_rw 1 [← hm.unit_spec]
    exact hm.unit.mul_inv
  have hzero : -(((m:R)+1) * (↑hm.unit⁻¹ : R)) + 1 = -(↑hm.unit⁻¹ : R) := by
    linear_combination -hm'
  ext i j
  rw [dyadicPrimeMix, Matrix.mul_assoc, Matrix.mul_assoc]
  cases i with
  | none =>
    cases j <;> simp [dyadicPrimeForwardMatrix, dyadicPrimeScales, diagonal_mul,
      dyadicPrimeOrbitBlock, hz]
  | some i =>
    by_cases hi : i = z
    · subst i
      cases j <;> simp [dyadicPrimeForwardMatrix, dyadicPrimeScales, diagonal_mul,
        dyadicPrimeOrbitBlock, hz, hd, hzero]
    · cases j <;> simp [dyadicPrimeForwardMatrix, dyadicPrimeScales, diagonal_mul,
        dyadicPrimeOrbitBlock, hi]

/-- The forward and inverse prime-axis conversions incur seven additional slots
beyond the corresponding orbit Fourier word and reuse precisely its workspace. -/
theorem occupiedWord_dyadicPrimeForwardMatrix_pair {W : Type} [Fintype W] [DecidableEq W]
    {D : ℕ} (z : Fin m) (hz : z.val = 0) (u : Rˣ) (hm : IsUnit (m:R))
    (hp : IsUnit ((m:R) + 1)) (hu : u^m = 1)
    (hsep : Pairwise fun i j : Fin m => IsUnit ((u:R)^i.val - (u:R)^j.val))
    (d : Fin m → Rˣ) (hd : (d z : R) = -1)
    (hF : OccupiedWord W D (geometricMatrix m (u:R)))
    (hG : OccupiedWord W D (geometricMatrix m (u:R))⁻¹) :
    OccupiedWord W (7 + D) (dyadicPrimeForwardMatrix z u hm d) ∧
    OccupiedWord W (7 + D) (dyadicPrimeForwardMatrix z u hm d)⁻¹ := by
  rw [dyadicPrimeForwardMatrix_factor z hz u hm hp d hd]
  have hL := dyadicPrimeMix_layerWords z hm hp d
  refine ⟨hL.1.occupied.mul (occupiedWord_dyadicPrimeOrbitBlock hF), ?_⟩
  have hunit : IsUnit (geometricMatrix m (u:R)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse
      (inverse_geometricMatrix_mul_of_separated u hu hm hsep))
  rw [Matrix.mul_inv_rev, dyadicPrimeOrbitBlock_inv hunit, Nat.add_comm]
  exact (occupiedWord_dyadicPrimeOrbitBlock hG).mul hL.2.occupied

end Deformation

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformationBlock
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness in the tensor product of binomial algebras

The monomial-coordinate product computed by the common deformation represents
multiplication in the original tensor product of the active axes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.Dyadic

open Polynomial Module TensorProduct
open scoped BigOperators

variable {A σ : Type*} [CommRing A]

theorem axisBasis_repr_mul [Nontrivial A] {m : ℕ} (hm : 0 < m)
    (β : A) (a b k : Fin m) :
    let B := binomialBasis hm β
    B.repr (B a * B b) k = axisCoeff β a b k := by
  let B := binomialBasis hm β
  let g := algebraMap A (BinomialAxis m β)
  let y := AdjoinRoot.root ((X : A[X])^m - C β)
  have hs : B.equivFun.symm (axisCoeff β a b) = B a * B b := by
    rw [Basis.equivFun_symm_apply]
    simpa only [B, Algebra.smul_def, binomialBasis_apply, map_axisCoeff] using
      axisCoeff_normal_form (g β) y (binomialAxis_root_pow m β) a b
  exact congrFun ((B.equivFun.symm_apply_eq).mp hs).symm k

end Deformation.Dyadic

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPrimeAxis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawFourierBasis_inl _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.atTwoRawMonomialBasis_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.blockCongr_tprod_tmul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisInvMatrix_mul _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisMatrix_mul_inv _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_none _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisOutputBasis_repr_some _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationEquiv_basis _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.primeAxisPresentationHom_basis _root_.OAI.LinearAlgebra.FiniteFourier.PrimeAxisOrbit.optionEquiv_none _root_.OAI.LinearAlgebra.FiniteFourier.PrimeAxisOrbit.optionEquiv_some
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scalar extension of a dyadic-list prime-axis matrix

All choices in the binomial presentation are made over the coefficient order.
The same coefficient matrices then act on the two jet rings.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

noncomputable section
namespace Deformation

open Polynomial Module Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} [Fact p.Prime]

namespace DyadicPrimeAxis

variable {C : PrimeAxisOrbit p} {u : Rˣ} {hm : IsUnit ((p-1 : ℕ) : R)}
    (a : DyadicPrimeAxis R p C u hm)
local notation "m" => (p-1)

theorem forward_none (g : ZMod p) : a.forward none g = (a.equiv (primeCyclicBasis R p g)).1 := by
  simp [forward, LinearMap.toMatrix_apply]

theorem forward_some (g : ZMod p) (k : Fin m) :
    a.forward (some k) g = (binomialBasis mpos (a.beta:R)).repr (a.equiv (primeCyclicBasis R p g)).2 k := by
  simp [forward, LinearMap.toMatrix_apply]

@[simp] theorem forward_none_zero : a.forward none 0 = 1 := by
  rw [forward_none, primeCyclicBasis_apply]
  simp

@[simp] theorem forward_some_zero (k : Fin m) :
    a.forward (some k) 0 = if k = ⟨0,mpos⟩ then 1 else 0 := by
  rw [forward_some, primeCyclicBasis_apply]
  simp only [ZMod.val_zero, pow_zero, map_one, Prod.snd_one]
  have h : binomialBasis mpos (a.beta:R) ⟨0,mpos (p := p)⟩ = 1 := by simp [binomialBasis_apply]
  rw [← h, Basis.repr_self, Finsupp.single_apply]
  simp [eq_comm]

private theorem equiv_orbit (t : Fin m) :
    a.equiv (primeCyclicBasis R p (C.equiv t)) =
      (1, ∑ j : Fin m, (((↑hm.unit⁻¹ : R) * (u:R)^(j.val * t.val)) *
        (a.diagonal j : R)) • binomialBasis mpos (a.beta:R) j) := by
  classical
  simpa [dyadicPrimeSums, mul_ite, ite_smul] using
    a.transform 0 (fun i => if i = t then 1 else 0)

@[simp] theorem forward_none_orbit (t : Fin m) : a.forward none (C.equiv t) = 1 := by
  rw [forward_none, equiv_orbit]

theorem forward_some_orbit (k t : Fin m) :
    a.forward (some k) (C.equiv t) =
      (↑hm.unit⁻¹ : R) * (a.diagonal k : R) * (u:R)^(k.val*t.val) := by
  rw [forward_some, equiv_orbit]
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, if_true]
  ring

theorem forward_add_none (g t : ZMod p) : a.forward none (g+t) = a.forward none g * a.forward none t := by
  simp [forward_none, primeCyclicBasis_add]

/-- Images of cyclic monomials multiply by the wrapped binomial product. -/
theorem forward_add_some (g t : ZMod p) (k : Fin m) :
    a.forward (some k) (g+t) = multiply (Dyadic.axisCoeff (a.beta:R))
      (fun j => a.forward (some j) g) (fun j => a.forward (some j) t) k := by
  let B := binomialBasis (mpos (p := p)) (a.beta:R)
  let x := (a.equiv (primeCyclicBasis R p g)).2
  let y := (a.equiv (primeCyclicBasis R p t)).2
  simp only [forward_some, primeCyclicBasis_add, map_mul, Prod.snd_mul]
  change B.coord k (x*y) = _
  calc
    _ = B.coord k ((∑ i, B.repr x i • B i) * (∑ j, B.repr y j • B j)) := by
      rw [B.sum_repr, B.sum_repr]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
        smul_eq_mul, Basis.coord_apply, B, Dyadic.axisBasis_repr_mul, multiply, x, y]
      exact Finset.sum_comm

section Map

variable {S : Type*} [CommRing S] (φ : R →+* S)

theorem map_forward_add_none (g t : ZMod p) :
    a.forward.map φ none (g+t) = a.forward.map φ none g * a.forward.map φ none t := by
  simp only [Matrix.map_apply, forward_add_none, map_mul]

theorem map_forward_add_some (g t : ZMod p) (k : Fin m) :
    a.forward.map φ (some k) (g+t) = multiply (Dyadic.axisCoeff (φ (a.beta:R)))
      (fun j => a.forward.map φ (some j) g) (fun j => a.forward.map φ (some j) t) k := by
  simpa only [Matrix.map_apply, map_multiply, Function.comp_def, Dyadic.map_axisCoeff] using
    congrArg φ (a.forward_add_some g t k)

end Map
end DyadicPrimeAxis
end Deformation

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicPrimeWordReindex
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Relabeling the occupied prime-axis word

The nonzero cyclic powers use multiplicative-orbit order, while the output
binomial basis uses frequency order. Independent row and column label changes
use one monomial slot and preserve the original contents of the workspace.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix

variable {R : Type*} [CommRing R] {I J W : Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]
  {d : ℕ} {A : Matrix I I R}

/-- Relabel both sides independently, acting as the identity on the entire workspace. -/
theorem OccupiedWord.submatrixEquivs (h : OccupiedWord W d A) (rows cols : J ≃ I) :
    OccupiedWord W (d + 1) (A.submatrix rows cols) := by
  have h' := LayerWord.submatrixEquivs h (rows.sumCongr (Equiv.refl W)) (cols.sumCongr (Equiv.refl W))
  convert h' using 1
  all_goals try with_reducible_and_instances rfl
  ext (i | i) (j | j) <;> rfl

/-- Transport a mutually inverse pair of coordinate matrices from a common
orbit ordering to independent physical labels for the input and output. -/
theorem occupiedWord_rectangular_reindex_pair {T : Type} [Fintype T] [DecidableEq T]
    {F : Matrix I T R} {B : Matrix T I R} (hFB : F * B = 1) (orbit : I ≃ T)
    (hF : OccupiedWord W d (F.submatrix id orbit))
    (hB : OccupiedWord W d (F.submatrix id orbit)⁻¹)
    (rows : J ≃ I) (cols : J ≃ T) :
    OccupiedWord W (d + 1) (F.submatrix rows cols) ∧
    OccupiedWord W (d + 1) (B.submatrix cols rows) := by
  have hInv : (F.submatrix id orbit)⁻¹ = B.submatrix orbit id := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.submatrix_mul_equiv, hFB, Matrix.submatrix_id_id]
  rw [hInv] at hB
  let q := cols.trans orbit.symm
  constructor
  · convert hF.submatrixEquivs rows q using 2
    all_goals try with_reducible_and_instances rfl
    ext i j
    simp [Matrix.submatrix, q]
  · convert hB.submatrixEquivs q rows using 2
    all_goals try with_reducible_and_instances rfl
    ext i j
    simp [Matrix.submatrix, q]

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPrimeWordIdentify
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Rader matrix in the binomial deformation basis -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.DyadicPrimeAxis

variable {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} [Fact p.Prime]
    {C : PrimeAxisOrbit p} {u : Rˣ} {hm : IsUnit ((p-1 : ℕ) : R)} (a : DyadicPrimeAxis R p C u hm)

/-- In the multiplicative orbit order the algebra map has the matrix synthesized by
the Fourier word, unit diagonal and two-channel zero-frequency mixer. -/
theorem forward_submatrix :
    a.forward.submatrix id C.optionEquiv =
      dyadicPrimeForwardMatrix ⟨0, by have := (Fact.out : p.Prime).two_le; omega⟩ u hm a.diagonal := by
  ext (k | k) (t | t) <;> simp [Matrix.submatrix_apply, dyadicPrimeForwardMatrix,
    forward_some_orbit, forward_some_zero]

end Deformation.DyadicPrimeAxis

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPrimeAxisWords
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realizing the dyadic prime-axis algebra map on physical registers

The Rader Fourier word and its inverse use the same occupied workspace.
Seven mixing slots and one relabeling slot suffice beyond the Fourier depth.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.DyadicPrimeAxis

open Matrix

variable {R : Type*} [CommRing R] [Nontrivial R] {p : ℕ} [Fact p.Prime]
  {C : PrimeAxisOrbit p} {u : Rˣ} {hm : IsUnit ((p-1 : ℕ) : R)} (a : DyadicPrimeAxis R p C u hm)
  {J : Type}

local notation "m" => (p-1)

variable [Fintype J] [DecidableEq J] {W : Type} [Fintype W] [DecidableEq W] {D : ℕ}

/-- Compile both directions of the prime-axis algebra isomorphism for arbitrary
physical orderings of the source cyclic powers and target split monomials. -/
theorem occupiedWord_pair (rows : J ≃ Option (Fin m)) (cols : J ≃ ZMod p)
    (hp : IsUnit (p:R)) (hu : u^m = 1)
    (hs : Pairwise fun i j : Fin m => IsUnit ((u:R)^i.val - (u:R)^j.val))
    (hF : OccupiedWord W D (geometricMatrix m (u:R)))
    (hB : OccupiedWord W D (geometricMatrix m (u:R))⁻¹) :
    OccupiedWord W (D+8) (a.forward.submatrix rows cols) ∧
    OccupiedWord W (D+8) (a.backward.submatrix cols rows) := by
  have hptwo := (Fact.out : p.Prime).two_le
  have hm1 : m + 1 = p := by omega
  have hp' : IsUnit (((m : ℕ) : R) + 1) := by
    rw [← Nat.cast_add_one, hm1]
    exact hp
  let z : Fin m := ⟨0, by omega⟩
  have h := occupiedWord_dyadicPrimeForwardMatrix_pair z rfl u hm hp' hu hs
    a.diagonal a.diagonal_zero hF hB
  rw [show D + 8 = (7+D)+1 by omega]
  apply occupiedWord_rectangular_reindex_pair a.forward_mul_backward C.optionEquiv _ _ rows cols
  · rw [a.forward_submatrix]
    exact h.1
  · rw [a.forward_submatrix]
    exact h.2

end Deformation.DyadicPrimeAxis

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The protected Gaussian cyclotomic coefficient tower

The relative minimal polynomial of a primitive root of unity over the
Gaussian rationals has Gaussian integer coefficients. Extending those
coefficients to the protected Gaussian order gives a monic presentation of
the same degree, embedded in the original cyclotomic field.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

noncomputable section

/-- Every protected Gaussian coefficient is represented by a pair of protected rationals. -/
theorem protectedGaussian_span (L : Finset ℕ) (s : protectedGaussian L) :
    ∃ a b : protectedRationals L, algebraMap _ _ a + protectedGaussianI L * algebraMap _ _ b = s := by
  let φ := algebraMap (protectedRationals L) GaussianRationals
  have H (x : GaussianRationals) (hx : x ∈ protectedGaussian L) :
      ∃ a b, φ a + gaussianI * φ b = x := by
    refine Algebra.adjoin_induction (p := fun x _ => ∃ a b, φ a + gaussianI * φ b = x)
      ?_ ?_ ?_ ?_ hx
    · rintro _ rfl
      exact ⟨0, 1, by simp⟩
    · intro r
      exact ⟨r, 0, by simp [φ]⟩
    · rintro _ _ _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
      exact ⟨a+c,b+d,by simp only [map_add] <;> ring⟩
    · rintro _ _ _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
      exact ⟨a*c-b*d,a*d+b*c,by
        simp only [map_sub, map_mul, map_add]
        linear_combination -(φ b * φ d) * gaussianI_sq⟩
  obtain ⟨a,b,h⟩ := H s s.property
  exact ⟨a,b,Subtype.ext h⟩

/-- Real and imaginary coordinates in the protected Gaussian order are unique. -/
theorem protectedGaussian_coord_injective (L : Finset ℕ) :
    Function.Injective (fun u : Fin 2 → protectedRationals L =>
      algebraMap _ (protectedGaussian L) (u 0) + protectedGaussianI L * algebraMap _ _ (u 1)) := by
  intro x y h
  let φ := algebraMap ℚ GaussianRationals
  let a : ℚ := (x 0 : ℚ) - y 0
  let b : ℚ := (x 1 : ℚ) - y 1
  have he : φ a + gaussianI * φ b = 0 := by
    have H := congrArg Subtype.val h
    change φ (x 0) + gaussianI * φ (x 1) = φ (y 0) + gaussianI * φ (y 1) at H
    dsimp only [a, b]
    simp only [map_sub]
    linear_combination H
  have hs : a^2 + b^2 = 0 := by
    apply φ.injective
    simp only [map_add, map_pow, map_zero]
    linear_combination (φ a - gaussianI * φ b) * he + (φ b)^2 * gaussianI_sq
  have ha : a = 0 := by nlinarith [sq_nonneg b]
  have hb : b = 0 := by nlinarith [sq_nonneg a]
  funext j
  fin_cases j
  · exact Subtype.ext (sub_eq_zero.mp ha)
  · exact Subtype.ext (sub_eq_zero.mp hb)

theorem gaussianIntegerToProtected_comp (L : Finset ℕ) :
    (protectedGaussian L).val.toRingHom.comp (gaussianIntegerToProtected L) =
      algebraMap GaussianInt GaussianRationals := by
  apply Zsqrtd.hom_ext
  simp [gaussianIntegerToProtected, protectedGaussianI, gaussianI]

/-- The root can be oriented so its fourth-root power is the specified Gaussian unit. -/
theorem exists_primitiveRoot_over_gaussian {M : ℕ} [NeZero M] (h₄ : 4 ∣ M) :
    ∃ ξ : CyclotomicField M GaussianRationals, IsPrimitiveRoot ξ M ∧
      ξ ^ (M/4) = algebraMap GaussianRationals _ gaussianI := by
  let F := GaussianRationals
  let K := CyclotomicField M GaussianRationals
  obtain ⟨ξ, hξ⟩ : ∃ ξ : K, IsPrimitiveRoot ξ M := ⟨_, IsCyclotomicExtension.zeta_spec M F K⟩
  have h₀ := NeZero.pos M
  have hξ₄ : IsPrimitiveRoot (ξ^(M/4)) 4 := hξ.pow h₀ (Nat.div_mul_cancel h₄).symm
  have hs : (ξ^(M/4))^2 = -1 := (hξ₄.pow (by decide) (by decide : 4 = 2*2)).eq_neg_one_of_two_right
  let i := algebraMap F K gaussianI
  have hi : i^2 = -1 := by
    dsimp only [i, F]
    rw [← map_pow, gaussianI_sq, map_neg, map_one]
  obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hi.symm)
  · exact ⟨ξ,hξ,h⟩
  · refine ⟨ξ⁻¹,hξ.inv, ?_⟩
    change (ξ⁻¹)^(M/4) = i
    rw [inv_pow, h]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -hi

theorem protectedGaussianModulus_map (L : Finset ℕ) {M : ℕ} [NeZero M]
    {ξ : CyclotomicField M GaussianRationals} (hξ : IsPrimitiveRoot ξ M) :
    (protectedGaussianModulus L ξ).map (protectedGaussian L).val.toRingHom =
      minpoly GaussianRationals ξ := by
  rw [protectedGaussianModulus, map_map, gaussianIntegerToProtected_comp]
  exact (minpoly.isIntegrallyClosed_eq_field_fractions' _ (IsIntegral.of_pow (NeZero.pos M) (hξ.pow_eq_one ▸ isIntegral_one))).symm

theorem protectedGaussianModulus_monic (L : Finset ℕ) {M : ℕ} [NeZero M]
    {ξ : CyclotomicField M GaussianRationals} (hξ : IsPrimitiveRoot ξ M) :
    (protectedGaussianModulus L ξ).Monic :=
  (minpoly.monic (A := GaussianInt) (IsIntegral.of_pow (NeZero.pos M) (hξ.pow_eq_one ▸ isIntegral_one))).map _

theorem protectedGaussianModulus_natDegree (L : Finset ℕ) {M : ℕ} [NeZero M]
    {ξ : CyclotomicField M GaussianRationals} (hξ : IsPrimitiveRoot ξ M) :
    (protectedGaussianModulus L ξ).natDegree =
      Module.finrank GaussianRationals (CyclotomicField M GaussianRationals) := by
  rw [← (protectedGaussianModulus_monic L hξ).natDegree_map (protectedGaussian L).val.toRingHom,
    protectedGaussianModulus_map L hξ, ← hξ.powerBasis_dim GaussianRationals]
  exact (hξ.powerBasis GaussianRationals).finrank.symm

/-- Embedding the relative monic presentation in the cyclotomic field. -/
theorem exists_protectedGaussian_embedding (L : Finset ℕ) {M : ℕ} [NeZero M]
    {ξ : CyclotomicField M GaussianRationals} (hξ : IsPrimitiveRoot ξ M) :
    let m := protectedGaussianModulus L ξ
    ∃ f : AdjoinRoot m →+* CyclotomicField M GaussianRationals,
      Function.Injective f ∧ f (AdjoinRoot.root m) = ξ ∧
      f.comp (algebraMap (protectedGaussian L) (AdjoinRoot m)) =
        (algebraMap GaussianRationals _).comp (protectedGaussian L).val.toRingHom := by
  intro m
  let K := CyclotomicField M GaussianRationals
  let ι := (protectedGaussian L).val.toRingHom
  let φ := (algebraMap GaussianRationals K).comp ι
  have hm : m.map ι = minpoly GaussianRationals ξ := protectedGaussianModulus_map L hξ
  have heval (q : (protectedGaussian L)[X]) : q.eval₂ φ ξ = aeval ξ (q.map ι) := by
    rw [aeval_def, eval₂_map]
  have hz : m.eval₂ φ ξ = 0 := by rw [heval, hm, minpoly.aeval]
  let f := AdjoinRoot.lift φ ξ hz
  refine ⟨f, ?_, AdjoinRoot.lift_root .., AdjoinRoot.lift_comp_of ..⟩
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective x
  change AdjoinRoot.lift φ ξ hz (AdjoinRoot.mk m q) = 0 at hx
  rw [AdjoinRoot.lift_mk, heval] at hx
  apply AdjoinRoot.mk_eq_zero.mpr
  apply (map_dvd_map ι (Subtype.coe_injective) (protectedGaussianModulus_monic L hξ)).mp
  rw [hm]
  exact minpoly.dvd _ _ hx

/-- Each dyadic list admits a relative presentation at its prescribed degree,
with a primitive root reducing to the specified fourth root in the Gaussian subring. -/
theorem exists_protectedGaussian_presentation (L : Finset ℕ) {M : ℕ} [NeZero M] (h₄ : 4 ∣ M) :
    ∃ m : (protectedGaussian L)[X], m.Monic ∧
      m.natDegree = Module.finrank GaussianRationals (CyclotomicField M GaussianRationals) ∧
      IsDomain (AdjoinRoot m) ∧ IsPrimitiveRoot (AdjoinRoot.root m) M ∧
      AdjoinRoot.root m ^ (M/4) = algebraMap _ (AdjoinRoot m) (protectedGaussianI L) := by
  obtain ⟨ξ,hξ,h₄ξ⟩ := exists_primitiveRoot_over_gaussian h₄
  let m := protectedGaussianModulus L ξ
  obtain ⟨f,hinj,hf,hcomp⟩ := exists_protectedGaussian_embedding L hξ
  refine ⟨m,protectedGaussianModulus_monic L hξ, protectedGaussianModulus_natDegree L hξ,
    hinj.isDomain f, IsPrimitiveRoot.of_map_of_injective (f := f) (ζ := AdjoinRoot.root m) (by rw [hf]; exact hξ) hinj, hinj ?_⟩
  rw [map_pow, hf, h₄ξ]
  exact (RingHom.congr_fun hcomp (protectedGaussianI L)).symm

/-- All rings in the protected coefficient tower are semilocal. -/
theorem protectedGaussian_presentation_semilocal (L : Finset ℕ) (hL : ∀ p ∈ L, p.Prime)
    {m : (protectedGaussian L)[X]} (hm : m.Monic) : Finite (MaximalSpectrum (AdjoinRoot m)) := by
  let := finite_maximalSpectrum_protectedRationals hL
  have h₄ : gaussianI^4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, gaussianI_sq]; norm_num
  let : Finite (MaximalSpectrum (protectedGaussian L)) :=
    finite_maximalSpectrum_adjoin_root (protectedRationals L) (by decide : 0 < 4) h₄
  let := hm.finite_adjoinRoot
  exact finite_maximalSpectrum_of_finite_algebra (protectedGaussian L) _

/-- Jet multiplication over the protected Gaussian coefficient tower reduces to
three identical length-`2eh` products over the protected rational base. -/
theorem protectedGaussian_jet_circuits (L : Finset ℕ) {e h : ℕ} (he : 0 < e) (hh : 0 < h)
    (m : (protectedGaussian L)[X]) (hm : m.Monic) (hd : m.natDegree = e) :
    JetCircuitsOver (algebraMap (protectedRationals L) (protectedGaussian L))
      (protectedGaussianI L) m e h :=
  exists_jetProduct_circuits_over _ _ (-1) 0 (by simp [protectedGaussianI_sq])
    (protectedGaussian_span L) he hh hm hd

end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicCoefficientsPacking
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coefficients and Fourier nodes for a packed dyadic list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Polynomial

noncomputable section

variable {η : ℝ} {n B : ℕ}

namespace DyadicAxisPacking

theorem binaryPower_dvd (D : DyadicAxisPacking GaussianRationals η n B)
    {k : ℕ} (hk : 2^k ≤ 8*B) : 2^k ∣ D.rootOrder :=
  two_pow_dvd_axisRootOrder _ hk

end DyadicAxisPacking

/-- Realize a tower at the chosen list degree whenever the specified primes avoid the list. -/
theorem exists_dyadicCoefficientTower (D : DyadicAxisPacking GaussianRationals η n B)
    (L : Finset ℕ) (hB : 6 ≤ B) (hL : ∀ l ∈ L, l.Prime)
    (ha : ∀ l ∈ L, ¬ l ∣ D.orderTimesVolume) : Nonempty (DyadicCoefficientTower D L) := by
  let : NeZero D.rootOrder := ⟨D.rootOrder_pos.ne'⟩
  have h₄ : 4 ∣ D.rootOrder := D.binaryPower_dvd (k := 2) (by norm_num; omega)
  obtain ⟨m,hm,hd,dom,prim,gauss⟩ := exists_protectedGaussian_presentation L h₄
  exact ⟨⟨m,hm,hd,dom,prim,gauss,hB,hL,fun l hl => (hL l hl).coprime_iff_not_dvd.mpr (ha l hl)⟩⟩

namespace DyadicCoefficientTower

variable {D : DyadicAxisPacking GaussianRationals η n B} {L : Finset ℕ} (T : DyadicCoefficientTower D L)

theorem two_unit {A : Type*} [CommRing A] (f : T.Order →+* A) : IsUnit (2 : A) := by
  have hd := D.binaryPower_dvd (k := 1) (by have := T.width; norm_num; omega)
  simpa using (T.transform_nodes hd f).1

theorem semilocal : Finite (MaximalSpectrum T.Order) :=
  protectedGaussian_presentation_semilocal L T.protected_prime T.monic

theorem split (x : T.Order) : ∃ t : T.Order, IsUnit t ∧ IsUnit (x-t) := by
  let := T.semilocal
  exact exists_unit_split (T.two_unit (RingHom.id _)) x

/-- The two rational components of a Gaussian coefficient are unique and exhaustive. -/
theorem protectedGaussian_coordinates (L : Finset ℕ) :
    Function.Bijective (fun t : Fin 2 → protectedRationals L =>
      algebraMap _ (protectedGaussian L) (t 0) + protectedGaussianI L * algebraMap _ _ (t 1)) := by
  refine ⟨protectedGaussian_coord_injective L, fun s => ?_⟩
  obtain ⟨a,b,h⟩ := protectedGaussian_span L s
  exact ⟨![a,b],h⟩

theorem jets {h : ℕ} (hh : 0 < h) :
    JetCircuitsOver (algebraMap (protectedRationals L) (protectedGaussian L)) (protectedGaussianI L)
      T.modulus (listCyclotomicDegree GaussianRationals D.pool B) h :=
  protectedGaussian_jet_circuits L degree_pos hh T.modulus T.monic T.degree_eq

end DyadicCoefficientTower
end

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicCoefficientTower_DyadicFourierAxis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fourier words on the dyadic list and its jet extensions -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace DyadicCoefficientTower

variable {η : ℝ} {n B a : ℕ} {D : DyadicAxisPacking GaussianRationals η n B} {L : Finset ℕ}
  (T : DyadicCoefficientTower D L) {R : Type*} [CommRing R]

/-- A common dyadic order supplies the short binary transforms for every
unit-separated axis of width at most `B`, in the order or in any of its jets. -/
theorem fourierWord (f : T.Order →+* R) (ha : 0 < a) (haB : a ≤ B)
    (hs : ∀ s : R, ∃ t : R, IsUnit t ∧ IsUnit (s-t)) {q : R} (hq : IsUnit q)
    (hsep : Pairwise fun i j : Fin a ↦ IsUnit (q^i.val - q^j.val))
    {A : Matrix (Fin a) (Fin a) R} (hA : A = dftMatrix a q ∨ A = (dftMatrix a q)⁻¹) :
    OccupiedWord (Fin (13*a)) (6400*(1+Nat.clog 2 (2+B))) A := by
  apply protectedFourier_word_up_to (Or.inl (rfl : 2 = 2)) ha haB _ hs hq hsep
    (by simpa only [geometricMatrix_eq_dftMatrix] using hA)
  intro j hj
  obtain ⟨hb,u,_,hu,hsep'⟩ := T.transform_nodes (D.binaryPower_dvd hj) f
  exact ⟨hb,u,hu,fun i k hik ↦ hsep' i k hik⟩

end DyadicCoefficientTower

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicCoefficientTower_DyadicPrimeWordPacking
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform cost of the prime-axis transforms on a protected dyadic list -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace DyadicCoefficientTower

open Matrix Deformation

variable {η : ℝ} {n B : ℕ} {D : DyadicAxisPacking GaussianRationals η n B} {L : Finset ℕ}
  (T : DyadicCoefficientTower D L) {p : ℕ} [Fact p.Prime] [Nontrivial T.Order]
  {J : Type} [Fintype J] [DecidableEq J]

/-- The two actual basis changes of a packed prime axis, over the common coefficient
order. The workspace consists of thirteen registers per nonzero cyclic address. -/
theorem primeAxis_words (hp : p ∈ D.packing.axes)
    (rows : J ≃ Option (Fin (p-1))) (cols : J ≃ ZMod p) :
    OccupiedWord (Fin (13*(p-1))) (6400*(1+Nat.clog 2 (2+B))+8)
      ((T.primeAxis hp).forward.submatrix rows cols) ∧
    OccupiedWord (Fin (13*(p-1))) (6400*(1+Nat.clog 2 (2+B))+8)
      ((T.primeAxis hp).backward.submatrix cols rows) := by
  have hpos := T.axis_large hp
  have hle := (D.axis_properties T.width hp).2.2.1
  have hsep := T.axisRoot_separate hp
  apply (T.primeAxis hp).occupiedWord_pair rows cols (T.axis_unit hp (RingHom.id _))
    (T.axisRoot_pow hp) hsep
  · apply T.fourierWord (RingHom.id _) (by omega) (by omega) T.split (T.axisRoot hp).isUnit hsep
    exact Or.inl (geometricMatrix_eq_dftMatrix _ _)
  · apply T.fourierWord (RingHom.id _) (by omega) (by omega) T.split (T.axisRoot hp).isUnit hsep
    exact Or.inr (congrArg Inv.inv (geometricMatrix_eq_dftMatrix _ _))

end DyadicCoefficientTower

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicWordTransport
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
attribute [-simp] _root_.OAI.ExactFourier.Reindexed.apply_symm_apply _root_.OAI.ExactFourier.Reindexed.symm_apply_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Base change for synchronized transform words

A unital coefficient map sends permutations with unit scalings to permutations
with unit scalings. Tensor products, block sums, and the elementary shear are
preserved, including the identity on all occupied workspace registers.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Matrix
open scoped Kronecker

variable {R S : Type*} [CommSemiring R] [CommSemiring S]
variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- Every synchronized layer remains a layer of the same kind after base change. -/
theorem LayerMatrix.mapCoefficients {kind : LayerKind} {A : Matrix I I R}
    (h : LayerMatrix kind A) (φ : R →+* S) : LayerMatrix kind (A.map φ) := by
  induction h with
  | id k => simpa using LayerMatrix.id (K := S) k
  | monomial e d =>
    have he : Matrix.map (fun i j => if e i = j then (d i : R) else 0) φ =
        (fun i j => if e i = j then (Units.map φ.toMonoidHom (d i) : S) else 0) := by
      ext i j
      change φ (if e i = j then (d i : R) else 0) = if e i = j then φ (d i : R) else 0
      split <;> simp_all
    rw [he]
    exact LayerMatrix.monomial e (fun i => Units.map φ.toMonoidHom (d i))
  | unitShear =>
    convert LayerMatrix.unitShear (K := S) using 1
    all_goals try with_reducible_and_instances rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp [FiniteFourier.unitShear]
  | relabel e _ ih => exact ih.relabel e
  | tensor _ _ ihA ihB =>
    convert LayerMatrix.tensor ihA ihB using 1
    all_goals try with_reducible_and_instances rfl
    ext i j
    simp
  | parallel _ _ ihA ihB =>
    simpa [fromBlocks_map] using LayerMatrix.parallel ihA ihB
  | grid _ ih =>
    convert LayerMatrix.grid ih using 1
    all_goals try with_reducible_and_instances rfl
    ext i j
    simp [gridTensor]
  | blocks _ ih =>
    rw [blockDiagonal'_map _ _ (map_zero φ)]
    exact LayerMatrix.blocks ih

/-- A word specializes entrywise with exactly its original number of layer pairs. -/
theorem LayerWord.mapCoefficients {d : ℕ} {A : Matrix I I R} (h : LayerWord d A)
    (φ : R →+* S) : LayerWord d (A.map φ) := by
  induction d generalizing A with
  | zero =>
    obtain rfl : A = 1 := h
    exact φ.mapMatrix.map_one
  | succ d ih =>
    obtain ⟨M, T, P, hM, hT, hP, rfl⟩ := h
    exact ⟨M.map φ, T.map φ, P.map φ, hM.mapCoefficients φ, hT.mapCoefficients φ, ih hP,
      by simp only [Matrix.map_mul]⟩

/-- Specializing a workspace word preserves its action on the data and restores
the original contents of every workspace register. -/
theorem OccupiedWord.mapCoefficients {d : ℕ} {A : Matrix I I R} (h : OccupiedWord W d A)
    (φ : R →+* S) : OccupiedWord W d (A.map φ) := by
  simpa [OccupiedWord, fromBlocks_map] using LayerWord.mapCoefficients h φ

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicCoefficientTower_DyadicGridConversion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Tensor compilation of the dyadic prime-axis changes of basis

Each prime of the selected list has a square physical register array of length
`p`. The forward and backward changes may use different logical row labels.
The synchronized tensor keeps one shared workspace of relative width thirteen,
and its base-ring gate count is charged to the packed parent length.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace DyadicCoefficientTower

open Real Matrix ConvolutionGrid

variable {η β C : ℝ} {n B : ℕ} {D : DyadicAxisPacking GaussianRationals η n B} {L : Finset ℕ}
    (T : DyadicCoefficientTower D L)

local notation "φ" => algebraMap (protectedRationals L) (protectedGaussian L)
local notation "e" => listCyclotomicDegree GaussianRationals D.pool B
local notation "r" => D.packing.jet
local notation "s" => D.packing.childCutoff 6
local notation "depth" => (6400*(1+Nat.clog 2 (2+B))+8 : ℕ)

/-- Either global prime change of basis costs at most nine times the stage
constant in the parent budget. This bound is uniform in the protected primes. -/
theorem primeGridMatrixCircuit (hn : 0 < n) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (ht : ShearTensorBound (protectedRationals L) β C)
    {I O : D.packing.axes → Type} [∀ i, Fintype (I i)]
    (A : ∀ i, Matrix (O i) (I i) (JetQuotient T.modulus r))
    (rows : ∀ i : D.packing.axes, Fin i.val ≃ O i)
    (cols : ∀ i : D.packing.axes, Fin i.val ≃ I i)
    (words : ∀ i : D.packing.axes,
      OccupiedWord (Fin (13*(i.val-1))) depth ((A i).submatrix (rows i) (cols i))) :
    JetMatrixCircuit φ (protectedGaussianI L) T.modulus e r (columns A)
      (D.packing.widthWork (9*AtTwoCost.wordConstant C β) β s) := by
  classical
  let N := ∏ p ∈ D.packing.axes, p
  have hpr (i : D.packing.axes) : i.val.Prime := (D.axis_properties T.width i.property).1
  have hN : 0 < N := Finset.prod_pos (fun p hp => (hpr ⟨p,hp⟩).pos)
  have hcard : Fintype.card (∀ i : D.packing.axes, Fin i.val) = N := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.univ_eq_attach, N]
    exact Finset.prod_attach _ id
  have hr : 0 < r := by
    have := (show 1 ≤ (B:ℝ) by exact_mod_cast (show 1 ≤ B by have := T.width; omega)).trans D.packing.jet_lower
    exact_mod_cast this
  have hc : 2*e*r ≤ s := Nat.mul_le_mul_right r (Nat.mul_le_mul_right e (by decide : 2 ≤ 6))
  have hs : 0 < s := D.packing.childCutoff_pos hn (by decide)
  have w := occupiedGridMatrixCircuit A rows cols (by decide : 0 < 14)
    (fun i => by simpa using (hpr i).two_le)
    (fun i => by
      simp only [Fintype.card_fin]; omega) words
    (T.jets hr) (protectedGaussian_coordinates L) T.monic T.degree_eq degree_pos hr hc ht hβ hC
  rw [hcard] at w
  obtain ⟨t, ht', q, hq⟩ := w
  refine ⟨t, ht'.trans ?_, q, hq⟩
  have hstage := AtTwoCost.stage_le («e» := e) («r» := r) (h := r) («s» := s) (W := 14*N)
    (D := 243*depth) (v := N) hn hs T.width hβ hC D.packing.product_le
    (by positivity) le_rfl (by omega) (by omega)
  have hd : fiberDepthFactor 14 = 243 := by decide
  simp only [occupiedGridJetCost, hd, Nat.cast_mul, Nat.cast_ofNat] at hstage ⊢
  apply hstage.trans
  let rate := AtTwoCost.rate n r s B β
  have hrate : 0 ≤ rate := (zero_le_one.trans (convolutionEnvelope_one_le hs)).trans
    (AtTwoCost.envelope_le_rate hn hs (by exact_mod_cast (show 1 ≤ B by have := T.width; omega)))
  have hV : (N:ℝ)*e*r ≤ 9*n := by exact_mod_cast D.packing.volume_upper
  have hK := AtTwoCost.wordConstant_nonneg (β := β) hC
  calc
    _ ≤ AtTwoCost.wordConstant C β * (9*n)*rate :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hK) hrate
    _ = _ := by unfold PrimeJetPacking.widthWork rate AtTwoCost.rate; ring

variable [∀ i : D.packing.axes, Fact i.val.Prime] [Nontrivial T.Order]

/-- Both directions on the simultaneous CRT grid of every prime in the list.
The same chosen prime presentations are used for the two operands. -/
theorem primeGrid_circuits (hn : 0 < n) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (ht : ShearTensorBound (protectedRationals L) β C) :
    let f := algebraMap T.Order (JetQuotient T.modulus r)
    let cost := D.packing.widthWork (9*AtTwoCost.wordConstant C β) β s
    JetMatrixCircuit φ (protectedGaussianI L) T.modulus e r
      (columns fun i : D.packing.axes => (T.primeAxis i.property).forward.map f) cost ∧
    JetMatrixCircuit φ (protectedGaussianI L) T.modulus e r
      (columns fun i : D.packing.axes => (T.primeAxis i.property).backward.map f) cost := by
  classical
  let f := algebraMap T.Order (JetQuotient T.modulus r)
  let cols (i : D.packing.axes) := (ZMod.finEquiv i.val).toEquiv
  let rows (i : D.packing.axes) := (cols i).trans (T.axisOrbit i.property).optionEquiv.symm
  have words (i : D.packing.axes) := T.primeAxis_words i.property (rows i) (cols i)
  constructor
  · exact T.primeGridMatrixCircuit hn hβ hC ht _ rows cols fun i => (words i).1.mapCoefficients f
  · exact T.primeGridMatrixCircuit hn hβ hC ht _ cols rows fun i => (words i).2.mapCoefficients f

end DyadicCoefficientTower

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_DyadicPrimeGrid
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multiplication on a dyadic prime grid

Tensor the prime-axis transforms after scalar extension and recover the entire
cyclic product from the binomial product on each active subset.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Matrix Deformation
open scoped BigOperators Classical

variable {O R σ : Type*} [CommRing O] [Nontrivial O] [CommRing R] [Fintype σ]
  {p : σ → ℕ} [∀ i, Fact (p i).Prime] {C : ∀ i, PrimeAxisOrbit (p i)} {u : σ → Oˣ}
  {hm : ∀ i, IsUnit ((p i-1 : ℕ) : O)}
  (a : ∀ i, DyadicPrimeAxis O (p i) (C i) (u i) (hm i)) (φ : O →+* R)

local notation "sector" => sectorIndex (K := fun i : σ => Fin (p i-1))

/-- The tensor of the scalar-extended transforms sends a cyclic product to
the wrapped product on every active subset, with the binomials defined over the base. -/
theorem dyadic_grid_sector (S : Finset σ) (x y : (∀ i, ZMod (p i)) → R) :
    let F := columns (fun i => (a i).forward.map φ)
    (F *ᵥ cyclicProduct x y) ∘ sector S =
      multiply (Dyadic.coeff (fun i : S => φ ((a i.val).beta : O)) (fun i : S => p i.val-1))
        ((F *ᵥ x) ∘ sector S) ((F *ᵥ y) ∘ sector S) := by
  let A := fun i => (a i).forward.map φ
  let c := fun i => Dyadic.axisCoeff (m := p i-1) (φ ((a i).beta:O))
  have h₀ (i : σ) (g t : ZMod (p i)) : A i none (g+t) = A i none g * A i none t :=
    (a i).map_forward_add_none φ g t
  have h₁ (i : σ) (g t : ZMod (p i)) (k : Fin (p i-1)) :
      A i (some k) (g+t) = multiply (c i) (fun j => A i (some j) g)
        (fun j => A i (some j) t) k := (a i).map_forward_add_some φ g t k
  have h := sector_cyclicProduct (K := fun i => Fin (p i-1)) (G := fun i => ZMod (p i))
    S A c h₀ h₁ x y
  have hc : coeff (fun i : S => c i.val) =
      Dyadic.coeff (fun i : S => φ ((a i.val).beta:O)) (fun i : S => p i.val-1) := rfl
  rw [hc] at h
  exact h

/-- Inverting the mapped tensor transform reads the cyclic product from its sectors. -/
theorem dyadic_grid_recover (x y : (∀ i, ZMod (p i)) → R)
    (z : (∀ i, Option (Fin (p i-1))) → R)
    (hz : ∀ S : Finset σ, z ∘ sector S =
      multiply (Dyadic.coeff (fun i : S => φ ((a i.val).beta : O)) (fun i : S => p i.val-1))
        ((columns (fun i => (a i).forward.map φ) *ᵥ x) ∘ sector S)
        ((columns (fun i => (a i).forward.map φ) *ᵥ y) ∘ sector S)) :
    columns (fun i => (a i).backward.map φ) *ᵥ z = cyclicProduct x y := by
  have he : z = columns (fun i => (a i).forward.map φ) *ᵥ cyclicProduct x y := by
    funext j
    obtain ⟨⟨s,k⟩,rfl⟩ := sectorEquiv.surjective j
    exact congrFun ((hz s).trans (dyadic_grid_sector a φ s x y).symm) k
  rw [he, mulVec_mulVec, columns_mul]
  simp only [DyadicPrimeAxis.map_backward_mul_forward, columns_identity, one_mulVec]

end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_ConvolutionGrid_DyadicPackedAssemblyProduct
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed grid multiplication at the dyadic primes -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace ConvolutionGrid

open Deformation Matrix Polynomial
open scoped Classical BigOperators

variable {R T : Type*} [CommRing R] [CommRing T]
variable {σ O : Type*} [CommRing O] [Nontrivial O] [Fintype σ] {p : σ → ℕ} [∀ i, Fact (p i).Prime]
  {C : ∀ i, PrimeAxisOrbit (p i)} {u : σ → Oˣ} {hm : ∀ i, IsUnit ((p i-1 : ℕ) : O)}

local notation "Addr" => fun s : Finset σ => Dyadic.Address (fun i : s => p (Subtype.val i)-1)

/-- If each split endpoint returns the binomial product of its active axes,
the paired grid circuits return the cyclic product over the original residues. -/
theorem exists_dyadicGridCircuits (axis : ∀ i, DyadicPrimeAxis O (p i) (C i) (u i) (hm i))
    {φ : R →+* T} {η : T} {M : T[X]} {e r : ℕ} {H : Finset σ → ℕ}
    (ψ : O →+* JetQuotient M r) {a d : ℝ} {b c : Finset σ → ℝ}
    (hC : JetMatrixCircuit φ η M e r (columns fun i => (axis i).forward.map ψ) a)
    (hD : JetMatrixCircuit φ η M e r (columns fun i => (axis i).backward.map ψ) d)
    {f : ∀ s, (Addr s → JetQuotient M r) → (Addr s → JetQuotient M (H s))}
    {g : ∀ s, (Addr s → JetQuotient M (H s)) → (Addr s → JetQuotient M r)}
    (hf : ∀ s, JetStage φ η M e r (H s) (f s) (b s))
    (hg : ∀ s, JetStage φ η M e (H s) r (g s) (c s))
    (hsg : ∀ s (x y : Addr s → JetQuotient M r), g s (f s x * f s y) =
      multiply (Dyadic.coeff (fun i : s => ψ ((axis i.val).beta : O)) (fun i : s => p i.val-1)) x y) :
    HasGridProductCircuits φ η M (∀ i, ZMod (p i)) e r (fun k : Σ s, Addr s => H k.1)
      (2*a+d+∑ s, (2*b s+c s)) := by
  apply exists_sectorProductCircuits (sectorEquiv (K := fun i => Fin (p i-1))) hC hD hf hg
  intro x y z hz
  apply dyadic_grid_recover axis ψ x y z
  intro s
  exact (hz s).trans (hsg s _ _)

end ConvolutionGrid

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicDeformationCircuits
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The common dyadic block encoder and decoder

Each Fourier matrix acts at long precision. Its circuit is composed with the
two fixed diagonal scalings and the one Taylor circuit on each input/output path.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.Dyadic

open Polynomial Matrix

variable {R S σ : Type*} [CommRing R] [CommRing S] [Fintype σ] [DecidableEq σ]
variable {φ : R →+* S} {η : S} {M : S[X]} {e r H cutoff : ℕ}

theorem transformInput_stage (m : σ → ℕ) (u : σ → (JetQuotient M r)ˣ)
    (v : σ → (JetQuotient M H)ˣ) (ζ : ∀ i, Fin (m i) → AdjoinRoot M)
    (jr : JetCircuitsOver φ η M e r) (jH : JetCircuitsOver φ η M e H)
    (basis : Function.Bijective (fun x : Fin 2 → R => φ (x 0) + η * φ (x 1)))
    (hM : M.Monic) (hd : M.natDegree = e) (he : 0 < e) (hr : 0 < r) (hH : 0 < H)
    (hcr : 2*e*r ≤ cutoff) (hcH : 2*e*H ≤ cutoff) {C : ℝ}
    (fourier : JetMatrixCircuit φ η M e H
      ((evaluation m ζ).map (algebraMap (AdjoinRoot M) (JetQuotient M H))) C) :
    JetStage φ η M e r H (transformInput m u v ζ)
      (C + endpointCost (Fintype.card (Address m)) e r H cutoff) := by
  have sc := scale_stage m (fun i => (u i)⁻¹) jr basis hM hd he hr hcr
  have shift := jetStage_inputShift (I := Address m) φ η M e r H hr
    ((show 2*r ≤ 2*e*r by gcongr; omega).trans hcr)
  have sc' := scale_stage m v jH basis hM hd he hH hcH
  have h := ((sc.comp shift).comp sc').comp (JetStage.of_matrix fourier)
  convert h using 1
  · funext x
    rfl
  · unfold endpointCost
    ring

theorem transformOutput_stage (m : σ → ℕ) (u : σ → (JetQuotient M r)ˣ)
    (v : σ → (JetQuotient M H)ˣ) (ζ : ∀ i, Fin (m i) → AdjoinRoot M)
    (jr : JetCircuitsOver φ η M e r) (jH : JetCircuitsOver φ η M e H)
    (basis : Function.Bijective (fun x : Fin 2 → R => φ (x 0) + η * φ (x 1)))
    (hM : M.Monic) (hd : M.natDegree = e) (he : 0 < e) (hr : 0 < r) (hH : 0 < H)
    (hcr : 2*e*r ≤ cutoff) (hcH : 2*e*H ≤ cutoff) {C : ℝ}
    (fourier : JetMatrixCircuit φ η M e H
      ((interpolation m ζ).map (algebraMap (AdjoinRoot M) (JetQuotient M H))) C) :
    JetStage φ η M e H r (transformOutput m u v ζ)
      (C + endpointCost (Fintype.card (Address m)) e H r cutoff) := by
  have sc := scale_stage m (fun i => (v i)⁻¹) jH basis hM hd he hH hcH
  have shift := jetStage_outputShift (I := Address m) φ η M e H r hH
    ((show 2*H ≤ 2*e*H by gcongr; omega).trans hcH)
  have sc' := scale_stage m u jr basis hM hd he hr hcr
  have h := (((JetStage.of_matrix fourier).comp sc).comp shift).comp sc'
  convert h using 1
  · funext x
    rfl
  · unfold endpointCost
    ring

end Deformation.Dyadic

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_Deformation_DyadicPackedAssemblyStages
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two coordinate transforms for multiplication on one active sector -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace Deformation.Dyadic

open Polynomial Matrix
open scoped BigOperators

variable {R S σ : Type*} [CommRing R] [CommRing S] [Fintype σ] [DecidableEq σ]
  {φ : R →+* S} {η : S} {M : S[X]} {e r s H : ℕ}

/-- The Fourier words and lifted generator scalings give a pair of circuits
which recover the sector product from the products at its split points. -/
theorem exists_productStages (m : σ → ℕ) (β : σ → (AdjoinRoot M)ˣ)
    (hm : ∀ i, IsUnit (m i : AdjoinRoot M))
    (w : σ → (AdjoinRoot M)ˣ) (hw : ∀ i, w i ^ m i = 1)
    (hs : ∀ i, Pairwise fun j k : Fin (m i) =>
      IsUnit ((w i : AdjoinRoot M)^j.val - (w i : AdjoinRoot M)^k.val))
    (basis : Function.Bijective (fun x : Fin 2 → R => φ (x 0) + η * φ (x 1)))
    (hM : M.Monic) (hd : M.natDegree = e) (he : 0 < e) (hr : 0 < r)
    (jets : ∀ t : ℕ, 0 < t → JetCircuitsOver φ η M e t)
    (height : H = 2*r+Fintype.card σ) (hc : 2*e*H ≤ s) {Cf Cb : ℝ}
    (hF : JetMatrixCircuit φ η M e H
      ((evaluation m (fun i j => (w i : AdjoinRoot M)^j.val)).map
        (algebraMap (AdjoinRoot M) (JetQuotient M H))) Cf)
    (hI : JetMatrixCircuit φ η M e H
      ((interpolation m (fun i j => (w i : AdjoinRoot M)^j.val)).map
        (algebraMap (AdjoinRoot M) (JetQuotient M H))) Cb) :
    ∃ (f : (Address m → JetQuotient M r) → (Address m → JetQuotient M H))
      (g : (Address m → JetQuotient M H) → (Address m → JetQuotient M r)),
      JetStage φ η M e r H f (Cf+endpointCost (Fintype.card (Address m)) e r H s) ∧
      JetStage φ η M e H r g (Cb+endpointCost (Fintype.card (Address m)) e H r s) ∧
      ∀ x y, g (f x * f y) = multiply
        (coeff (fun i => algebraMap (AdjoinRoot M) (JetQuotient M r) (β i : AdjoinRoot M)) m) x y := by
  subst H
  let H := 2*r+Fintype.card σ
  let ζ (i : σ) (j : Fin (m i)) := (w i : AdjoinRoot M)^j.val
  have hζ (i : σ) (j : Fin (m i)) : ζ i j ^ m i = 1 := by
    have h := congrArg (fun u : (AdjoinRoot M)ˣ => (u : AdjoinRoot M)) (hw i)
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at h
    rw [show ζ i j = (w i : AdjoinRoot M)^j.val from rfl, ← pow_mul, Nat.mul_comm j.val, pow_mul, h, one_pow]
  obtain ⟨u,v,huv⟩ := split_product r hr m β hm ζ hζ hs
  have hH : 0 < H := by dsimp [H]; omega
  have hcr : 2*e*r ≤ s := (Nat.mul_le_mul_left (2*e) (by omega : r ≤ H)).trans hc
  exact ⟨_, _, transformInput_stage m u v ζ (jets r hr) (jets H hH) basis hM hd he hr hH hcr hc hF,
    transformOutput_stage m u v ζ (jets r hr) (jets H hH) basis hM hd he hr hH hcr hc hI, huv⟩

end Deformation.Dyadic

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicCoefficientTower_DyadicCoefficientsBasis
attribute [-instance] _root_.OAI.LinearAlgebra.FiniteFourier.characterFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered power coordinates for dyadic-list packing and jet circuits -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace DyadicCoefficientTower

open Polynomial Module

noncomputable section

variable {η : ℝ} {n B : ℕ} {D : DyadicAxisPacking GaussianRationals η n B} {L : Finset ℕ}
    (T : DyadicCoefficientTower D L)

local notation "e" => listCyclotomicDegree GaussianRationals D.pool B
local notation "φ" => algebraMap (protectedRationals L) (protectedGaussian L)
local notation "η₀" => protectedGaussianI L

/-- Every packed basis vector is the corresponding monomial in the two generators. -/
theorem packedBasis_apply (r : ℕ) (j : Fin e × Fin r) :
    T.packedBasis r j =
      algebraMap T.Order (JetQuotient T.modulus r) (AdjoinRoot.root T.modulus)^j.1.val *
        AdjoinRoot.root (X^r)^j.2.val := by
  rw [packedBasis, Basis.reindex_apply, Basis.coe_ofEquivFun]
  change jetQuotientValue T.modulus (Pi.single (j.2,j.1) 1) = _
  rw [jetQuotientValue_eq_sum, Finset.sum_eq_single (j.2,j.1)]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

/-- Quadratic coordinates in encoder order and power coordinates in packing order
represent the same jet precisely when they agree after interchanging the two power indices. -/
theorem jetOperandValue_eq_iff {r : ℕ}
    (x : (Fin r × Fin e) × Fin 2 → protectedRationals L) (z : JetQuotient T.modulus r) :
    jetOperandValue φ η₀ T.modulus x = z ↔ ∀ i : Fin e × Fin r,
      QuadraticDescent.decode φ η₀ (fun j => x ((j.1.2,j.1.1),j.2)) i =
        (T.packedBasis r).repr z i := by
  let a := quadraticJetArray φ η₀ (fun i : Fin r × Fin e => x (i,0)) (fun i => x (i,1))
  have hrepr (i : Fin e × Fin r) : (T.packedBasis r).repr z i = (T.arrayEquiv r).symm z (i.2,i.1) := by
    simp [packedBasis, Basis.repr_reindex_apply, -Basis.repr_reindex, Prod.swap]
  simp only [hrepr]
  change T.arrayEquiv r a = z ↔ ∀ i : Fin e × Fin r, a (i.2,i.1) = (T.arrayEquiv r).symm z (i.2,i.1)
  rw [← LinearEquiv.eq_symm_apply]
  constructor
  · intro h i
    exact congrFun h (i.2,i.1)
  · intro h
    funext i
    exact h (i.2,i.1)

end
end DyadicCoefficientTower

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicTransformCost
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Costs of dyadic deformation at the two jet centers

In each direction a sector uses one Taylor shift, one short-jet scaling, and
one long-jet scaling. The degree-volume bound controls their total over all
sectors, including the sector with no active axes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

open Real Deformation.Dyadic

/-- Charge both scalings and the shift to the short jet's coefficient count.
The combined heights in either direction are at most four times the short height. -/
theorem dyadic_endpointCost_le {n e r h H W s : ℕ} {B β : ℝ} (hn : 0 < n) (hB : 1 ≤ B)
    (hh : 0 < h) (hmax : h+H ≤ 4*r) (hs : 0 < s) :
    endpointCost W e h H s ≤ 352*((W:ℝ)*e*r)*AtTwoCost.rate n r s B β := by
  let q := AtTwoCost.rate n r s B β
  have hE := AtTwoCost.envelope_le_rate (β := β) (r := r) hn hs hB
  have hT := AtTwoCost.taylor_le (e := e) (v := W) (β := β) hn hh
    (show h ≤ 4*r by omega) hs hB
  have hE₀ := zero_le_one.trans (convolutionEnvelope_one_le hs)
  have hscale : (W:ℝ)*(40*e*(h+H))*convolutionEnvelope s ≤ 160*(W*e*r)*q := by
    calc
      _ ≤ (W:ℝ)*(40*e*(4*r))*q := by
        have hmax' : (h:ℝ)+H ≤ 4*r := by exact_mod_cast hmax
        dsimp only [q]; gcongr
      _ = _ := by ring
  unfold endpointCost
  dsimp only [q] at hscale
  linarith only [hscale, hT]

namespace PrimeJetPacking

variable {P : Finset ℕ} {n e : ℕ} {B β : ℝ} (pack : PrimeJetPacking P n e B)

theorem sum_dyadicSectorWidth (hp : ∀ p ∈ pack.axes, 0 < p) :
    ∑ S, pack.dyadicSectorWidth S = ∏ p ∈ pack.axes, p := by
  simpa only [DyadicPoint, Fintype.card_sigma] using pack.card_dyadicPoint hp

/-- Total charge for the two inputs and one output, leaving the Fourier stages'
costs explicit. The constant is independent of the list and of the shear exponent. -/
theorem dyadic_endpointCosts_le (hn : 0 < n) (hB : 1 ≤ B)
    (hp : ∀ p ∈ pack.axes, 0 < p) (s : ℕ) (hs : 0 < s)
    (inp out : Finset pack.axes → ℝ) :
    let r := pack.jet
    let H (S : Finset pack.axes) := 2*r + S.card
    2*(∑ S, (inp S + endpointCost (pack.dyadicSectorWidth S) e r (H S) s)) +
      (∑ S, (out S + endpointCost (pack.dyadicSectorWidth S) e (H S) r s)) ≤
      2*(∑ S, inp S) + (∑ S, out S) + pack.widthWork 9504 β s := by
  intro r H
  let q := AtTwoCost.rate n r s B β
  have hr : 0 < r := by
    have h : (1:ℝ) ≤ r := hB.trans pack.jet_lower
    exact_mod_cast h
  have hmax (S : Finset pack.axes) : r + H S ≤ 4*r := by
    have := pack.dyadicHeight_le S
    change r + (2*r+S.card) ≤ 4*r
    dsimp [r] at *
    omega
  have hOne (i : Bool) :
      (∑ S, endpointCost (pack.dyadicSectorWidth S) e (if i then r else H S)
        (if i then H S else r) s) ≤ 352*(9*n)*q := by
    calc
      _ ≤ ∑ S, 352*((pack.dyadicSectorWidth S:ℝ)*e*r)*q := by
        apply Finset.sum_le_sum
        intro S _
        apply dyadic_endpointCost_le hn hB _ _ hs
        · cases i <;> dsimp [H] <;> omega
        · cases i <;> simpa only [Bool.false_eq_true, ↓reduceIte, add_comm (H S)] using hmax S
      _ = ((∑ S, pack.dyadicSectorWidth S : ℕ):ℝ)*(352*e*r*q) := by
        push_cast
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by
        rw [pack.sum_dyadicSectorWidth hp]
        have hv : ((∏ p ∈ pack.axes, p : ℕ):ℝ)*e*r ≤ 9*n := by exact_mod_cast pack.volume_upper
        have hq : 0 ≤ q := (zero_le_one.trans (convolutionEnvelope_one_le hs)).trans
          (AtTwoCost.envelope_le_rate hn hs hB)
        nlinarith only [mul_le_mul_of_nonneg_right hv hq]
  have h₁ := hOne true
  have h₂ := hOne false
  simp only [Bool.false_eq_true, ↓reduceIte] at h₁ h₂
  have hW : pack.widthWork 9504 β s = 9504*n*q := by
    unfold widthWork q AtTwoCost.rate
    ring
  rw [hW]
  simp only [Finset.sum_add_distrib]
  linarith only [h₁, h₂]

/-- Combine the whole-grid transforms, the Fourier transforms on the individual
sectors, and the two local endpoint operations on each path. -/
theorem dyadic_transformCosts_le (hn : 0 < n) (hB : 1 ≤ B)
    (hp : ∀ p ∈ pack.axes, 0 < p) {s : ℕ} (hs : 0 < s)
    (inp out : Finset pack.axes → ℝ) {cf cb C₁ C₂ : ℝ}
    (hprime : 2*cf+cb ≤ pack.widthWork C₁ β s)
    (hfourier : ∑ S, (2*inp S + out S) ≤ pack.widthWork C₂ β s) :
    let r := pack.jet
    let H (S : Finset pack.axes) := 2*r + S.card
    2*cf + cb + ∑ S, (2*(inp S + endpointCost (pack.dyadicSectorWidth S) e r (H S) s) +
      (out S + endpointCost (pack.dyadicSectorWidth S) e (H S) r s)) ≤
      pack.widthWork (C₁+C₂+9504) β s := by
  intro r H
  have h := pack.dyadic_endpointCosts_le (β := β) hn hB hp s hs inp out
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hfourier ⊢
  have hW : pack.widthWork (C₁+C₂+9504) β s =
      pack.widthWork C₁ β s + pack.widthWork C₂ β s + pack.widthWork 9504 β s := by
    unfold widthWork
    ring
  rw [hW]
  change 2*(∑ S, (inp S + endpointCost (pack.dyadicSectorWidth S) e r (H S) s)) +
    (∑ S, (out S + endpointCost (pack.dyadicSectorWidth S) e (H S) r s)) ≤ _ at h
  simp only [Finset.sum_add_distrib] at h
  linarith only [h, hprime, hfourier]

/-- The synchronized endpoint words work on fourteen registers per data entry.
Summing the three transforms over all sectors charges the packing volume once
per transform, for a total multiplier of at most twenty-seven. -/
theorem dyadic_fourierCosts_le {B : ℕ} (pack : PrimeJetPacking P n e B)
    (hn : 0 < n) (hB : 6 ≤ B) (hp : ∀ p ∈ pack.axes, 2 ≤ p)
    {s : ℕ} (hs : 0 < s) {C : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β) :
    let F (S : Finset pack.axes) := ConvolutionGrid.occupiedGridJetCost β C 14
      (6400*(1+Nat.clog 2 (2+B))) (pack.dyadicSectorWidth S) e (2*pack.jet+S.card) s
    ∑ S, (2*F S+F S) ≤ pack.widthWork (27*AtTwoCost.wordConstant C β) β s := by
  intro F
  let q := AtTwoCost.rate n pack.jet s B β
  let c := AtTwoCost.wordConstant C β
  have hq : 0 ≤ q := (zero_le_one.trans (convolutionEnvelope_one_le hs)).trans
    (AtTwoCost.envelope_le_rate hn hs (by exact_mod_cast (show 1 ≤ B by omega)))
  have hc : 0 ≤ c := AtTwoCost.wordConstant_nonneg hC
  have hcard := pack.sum_dyadicSectorWidth (fun p h => by have := hp p h; omega)
  have hloc (S : Finset pack.axes) : F S ≤ c*((pack.dyadicSectorWidth S:ℝ)*e*pack.jet)*q := by
    have hnS : pack.dyadicSectorWidth S ≤ n :=
      ((Finset.single_le_sum (fun i _ => Nat.zero_le (pack.dyadicSectorWidth i))
        (Finset.mem_univ S)).trans hcard.le).trans pack.product_le
    have hpos : 0 < pack.dyadicSectorWidth S := Fintype.card_pos_iff.mpr
      ⟨fun i => ⟨0, by have := hp i.val.val i.val.property; omega⟩⟩
    have hD : fiberDepthFactor 14 = 243 := by decide
    simpa only [F, ConvolutionGrid.occupiedGridJetCost, Nat.cast_mul, Nat.cast_ofNat, hD] using
      AtTwoCost.stage_le (C := C) (e := e) (W := 14*pack.dyadicSectorWidth S)
        (D := fiberDepthFactor 14 * (6400*(1+Nat.clog 2 (2+B)))) hn hs hB hβ hC hnS
        (by positivity) le_rfl ((pack.dyadicHeight_le S).trans (by omega)) (by rw [hD]; omega)
  have hW : pack.widthWork (27*c) β s = (27*c)*n*q := by unfold widthWork q AtTwoCost.rate; ring
  change _ ≤ pack.widthWork (27*c) β s
  rw [hW]
  calc
    _ ≤ ∑ S, ((pack.dyadicSectorWidth S:ℝ)*(3*c*e*pack.jet*q)) := by
      exact Finset.sum_le_sum fun S _ => by linarith only [hloc S]
    _ = ((∏ p ∈ pack.axes, p : ℕ):ℝ)*(3*c*e*pack.jet*q) := by
      rw [← Finset.sum_mul, ← hcard]; push_cast; rfl
    _ ≤ _ := by
      have hv : ((∏ p ∈ pack.axes, p : ℕ):ℝ)*e*pack.jet ≤ 9*n := by exact_mod_cast pack.volume_upper
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hc) hq]

end PrimeJetPacking

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicCoefficientTower_DyadicPackedAssemblyFinal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The protected dyadic open list from its Fourier circuits -/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace DyadicCoefficientTower

open Deformation ConvolutionGrid Polynomial Matrix
open scoped Classical BigOperators

private theorem changeJetFintype {R S I O : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} {η : S} {M : S[X]} {e h : ℕ}
    {A : Matrix O I (JetQuotient M h)} {c : ℝ} {i j : Fintype I}
    (H : @JetMatrixCircuit R S _ _ φ η M e h I O i A c) :
    @JetMatrixCircuit R S _ _ φ η M e h I O j A c := (Subsingleton.elim i j) ▸ H

private theorem changeCyclicProduct {R G : Type*} [CommRing R] [Add G]
    {i j : Fintype G} {d d' : DecidableEq G} {x y z : G → R}
    (H : z = @cyclicProduct R _ G i _ d x y) : z = @cyclicProduct R _ G j _ d' x y := by
  cases Subsingleton.elim i j
  cases Subsingleton.elim d d'
  exact H

private theorem changeGridFintype {R S G K : Type*} [CommRing R] [CommRing S] [Add G]
    {i j : Fintype G} {d d' : DecidableEq G} {φ : R →+* S} {η : S} {M : S[X]}
    {e r : ℕ} {H : K → ℕ} {c : ℝ}
    (h : @HasGridProductCircuits R S K _ _ φ η M G i _ d e r H c) :
    @HasGridProductCircuits R S K _ _ φ η M G j _ d' e r H c := by
  cases Subsingleton.elim i j
  cases Subsingleton.elim d d'
  exact h

private theorem changeProductFintype {J A : Type*} [CommRing A] {i j : Fintype J}
    {c : J → J → J → A} {x y z : J → A} (h : z = @multiply J A i _ c x y) :
    z = @multiply J A j _ c x y := (Subsingleton.elim i j) ▸ h

variable {η β C₁ C₂ : ℝ} {n B : ℕ} {D : DyadicAxisPacking GaussianRationals η n B}
  {L : Finset ℕ} (T : DyadicCoefficientTower D L) [Nontrivial T.Order]
  [∀ i : D.packing.axes, Fact i.val.Prime]

local notation "σ" => Subtype (fun p => p ∈ D.packing.axes)
local notation "e" => listCyclotomicDegree GaussianRationals D.pool B
local notation "r" => D.packing.jet
local notation "cut" => D.packing.childCutoff 6
local notation "φ" => algebraMap (protectedRationals L) (protectedGaussian L)
local notation "η₀" => protectedGaussianI L
local notation "width" => fun (S : Finset σ) (i : S) => Subtype.val (Subtype.val i) - 1
local notation "long" => fun S : Finset σ => 2*r + Finset.card S
local notation "rootNodes" => fun (S : Finset σ) (i : S) (j : Fin (width S i)) =>
  (T.axisRoot (Subtype.property (Subtype.val i)) : T.Order)^(Fin.val j)

set_option maxHeartbeats 300000 in
/-- In one dyadic protected list, a prime-grid transform and one Fourier transform
on each sector implement the whole common-encoder convolution. The constant 10485
accounts for the jet shifts, fixed multipliers, local encoders, and gathering. -/
theorem protectedList_of_fourierCircuits (hn : 0 < n) {cf cb : ℝ} {af ab : Finset σ → ℝ}
    (pf : JetMatrixCircuit φ η₀ T.modulus e r
      (columns fun i : σ => (T.primeAxis i.property).forward.map
        (algebraMap T.Order (JetQuotient T.modulus r))) cf)
    (pb : JetMatrixCircuit φ η₀ T.modulus e r
      (columns fun i : σ => (T.primeAxis i.property).backward.map
        (algebraMap T.Order (JetQuotient T.modulus r))) cb)
    (sf : ∀ S : Finset σ, JetMatrixCircuit φ η₀ T.modulus e (long S)
      ((Dyadic.evaluation (width S) (rootNodes S)).map
        (algebraMap T.Order (JetQuotient T.modulus (long S)))) (af S))
    (sb : ∀ S : Finset σ, JetMatrixCircuit φ η₀ T.modulus e (long S)
      ((Dyadic.interpolation (width S) (rootNodes S)).map
        (algebraMap T.Order (JetQuotient T.modulus (long S)))) (ab S))
    (hprime : 2*cf+cb ≤ D.packing.widthWork C₁ β cut)
    (hfourier : ∑ S, (2*af S+ab S) ≤ D.packing.widthWork C₂ β cut) :
    ProtectedPackedList n L (3*6*(9*n)) cut (D.packing.widthWork (C₁+C₂+10485) β cut) := by
  have he : 0 < e := degree_pos
  have hB : 1 ≤ (B : ℝ) := by exact_mod_cast (by have := T.width; omega : 1 ≤ B)
  have hr : 0 < r := by exact_mod_cast (zero_lt_one.trans_le (hB.trans D.packing.jet_lower))
  have hlong (S : Finset σ) : 0 < long S := by dsimp; omega
  have hs : 0 < cut := D.packing.childCutoff_pos hn (by decide)
  have hp (p : ℕ) (hp : p ∈ D.packing.axes) : 0 < p := (T.axis_prime hp).pos
  have support (S : Finset σ) : 2*e*(long S) ≤ cut :=
    (Nat.mul_le_mul_left (2*e) (D.packing.dyadicHeight_le S)).trans_eq (by
      change 2*e*(3*r) = 6*e*r
      ring)
  have split (S : Finset σ) := Dyadic.exists_productStages («σ» := S) («r» := r) (s := cut)
    (H := long S) (Cf := af S) (Cb := ab S) (width S)
    (fun i : S => (T.primeAxis i.val.property).beta)
    (fun i => T.axisPredecessorUnit i.val.property) (fun i => T.axisRoot i.val.property)
    (fun i => T.axisRoot_pow i.val.property) (fun i => T.axisRoot_separate i.val.property)
    (protectedGaussian_coordinates L) T.monic T.degree_eq he hr (fun _ hh => T.jets hh)
    (by rw [Fintype.card_coe]) (support S) (sf S) (sb S)
  choose f j hf hj hmul using split
  let costF (S : Finset σ) := af S + Dyadic.endpointCost (D.packing.dyadicSectorWidth S) e r (long S) cut
  let costB (S : Finset σ) := ab S + Dyadic.endpointCost (D.packing.dyadicSectorWidth S) e (long S) r cut
  have grid : HasGridProductCircuits φ η₀ T.modulus (∀ i : σ, ZMod i.val) e r
      (fun k : D.packing.DyadicPoint => long k.1) (2*cf+cb+∑ S, (2*costF S+costB S)) := by
    have aux := exists_dyadicGridCircuits (p := fun i : σ => i.val)
      (C := fun i => T.axisOrbit i.property) (u := fun i => T.axisRoot i.property)
      (hm := fun i => T.axisPredecessorUnit i.property)
      («φ» := φ) (η := η₀) (M := T.modulus) («e» := e) («r» := r) (H := long)
      (a := cf) (d := cb)
      (b := costF) (c := costB)
      (f := f) (g := j) (fun i : σ => T.primeAxis i.property)
      (algebraMap T.Order (JetQuotient T.modulus r)) (changeJetFintype pf) (changeJetFintype pb)
    refine changeGridFintype (aux hf hj ?_)
    intro S x y
    exact changeProductFintype (hmul S x y)
  obtain ⟨a,d,q,t,f',j',hcost,hq,ht,hmul'⟩ := grid
  have cop : Pairwise (Function.onFun Nat.Coprime (fun i : σ => i.val)) := fun i j hij =>
    (Nat.coprime_primes (T.axis_prime i.property) (T.axis_prime j.property)).2
      (fun heq => hij (Subtype.ext heq))
  have : NeZero (∏ i : σ, i.val) := ⟨(Finset.prod_pos fun i _ => hp i.val i.property).ne'⟩
  have hprod : (∏ i : σ, i.val) = ∏ p ∈ D.packing.axes, p := Finset.prod_coe_sort _ (fun p => p)
  have hvol : 8*n ≤ e*r*(∏ i : σ, i.val) := by
    rw [hprod]
    simpa only [mul_rotate] using D.packing.volume_lower
  obtain ⟨z,hz,hzCost⟩ := exists_openConvolution_of_grid φ η₀ (protectedGaussian_coordinates L).injective
    T.modulus (fun b : D.packing.DyadicPoint => T.jets (hlong b.1)) (T.packedBasis r)
    _ _ (fun i j => T.packedBasis_apply r (i,j)) (fun x z => T.jetOperandValue_eq_iff x z)
    (primeResidues (fun i : σ => i.val) cop) 1 (primeResidues_apply _ cop) he hr hvol
    q t f' j' hq ht (fun x y => changeCyclicProduct (hmul' x y))
  rw [hprod] at hzCost
  have hcost' := hcost.trans (D.packing.dyadic_transformCosts_le hn hB hp hs af ab hprime hfourier)
  convert D.packing.protectedList_of_dyadicSectors hn hB hp z hz hzCost hcost' using 2
  all_goals try with_reducible_and_instances rfl
  ring

end DyadicCoefficientTower

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicCoefficientTower_DyadicSectorWords
attribute [-simp] _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.Dyadic.inverse_scale _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.Dyadic.scaleLinear_apply _root_.OAI.LinearAlgebra.FiniteFourier.Deformation.Dyadic.scale_inverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Forward and inverse tensor Fourier circuits within each dyadic sector

An active axis contributes the Fourier transform on the nonzero residue
orbit. Both endpoint matrices are mapped from the protected coefficient
order into the long jet. All axes of a sector share the occupied registers,
including when the sector is empty.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

namespace DyadicCoefficientTower

open Matrix ConvolutionGrid Deformation.Dyadic

variable {η : ℝ} {n B : ℕ} {D : DyadicAxisPacking GaussianRationals η n B}
  {L : Finset ℕ} (T : DyadicCoefficientTower D L)

private theorem map_grid_columns {σ R K : Type*} [Fintype σ] [CommRing R] [CommRing K]
    {P : σ → Type*} (f : R →+* K) (v : ∀ i, Matrix (P i) (P i) R) :
    (gridTensor v).map f = columns (fun i => (v i).map f) := by
  ext x y
  simp [gridTensor, columns]

/-- For the selected unit roots, the true evaluation and interpolation
operators on the long jets both use the same explicit base-ring budget. -/
theorem sectorFourierCircuits (S : Finset D.packing.axes) (w : D.packing.axes → T.Orderˣ)
    (hsep : ∀ i : D.packing.axes, Pairwise fun j k : Fin (i.val-1) =>
      IsUnit ((w i : T.Order)^j.val - (w i : T.Order)^k.val))
    {H s : ℕ} (hH : 0 < H) (hs : 2*(listCyclotomicDegree GaussianRationals D.pool B)*H ≤ s)
    {β C : ℝ} (ht : IntegralShearBound β C) (hβ : 0 ≤ β) (hC : 0 ≤ C) :
    let m := fun i : S => i.val.val-1
    let ζ := fun (i : S) (j : Fin (m i)) => (w i.val : T.Order)^j.val
    let e := listCyclotomicDegree GaussianRationals D.pool B
    let f := algebraMap T.Order (JetQuotient T.modulus H)
    let φ := algebraMap (protectedRationals L) (protectedGaussian L)
    let W := Fintype.card (_root_.OAI.LinearAlgebra.FiniteFourier.Deformation.Dyadic.Address m)
    let cost := occupiedGridJetCost β C 14 (6400*(1+Nat.clog 2 (2+B))) W e H s
    JetMatrixCircuit φ (protectedGaussianI L) T.modulus e H ((evaluation m ζ).map f) cost ∧
      JetMatrixCircuit φ (protectedGaussianI L) T.modulus e H ((interpolation m ζ).map f) cost := by
  classical
  intro m ζ e f φ W cost
  let P (i : S) := Fin (m i)
  have hin (i : S) := D.axis_properties T.width i.val.property
  have ha (i : S) : 2 ≤ m i := by
    dsimp [m]
    have := (hin i).2.1
    omega
  have hwords (dir : Bool) (i : S) :
      let V := vandermonde (ζ i)
      let A := if dir then V else V⁻¹
      OccupiedWord (Fin (13*m i)) (6400*(1+Nat.clog 2 (2+B))) (A.map f) := by
    intro V A
    have heq : V = dftMatrix (m i) (w i.val : T.Order) := by
      ext j k
      simp [V, ζ, vandermonde_apply, dftMatrix, pow_mul]
    have hB : m i ≤ B := (Nat.sub_le ..).trans (hin i).2.2.1
    have hw := T.fourierWord (RingHom.id _) (by have := ha i; omega : 0 < m i) hB
      T.split (w i.val).isUnit (hsep i.val) (A := A) (by
        dsimp only [A]
        cases dir <;> simp [heq])
    exact hw.mapCoefficients f
  have hdir (dir : Bool) :
      let A := fun i : S => if dir then vandermonde (ζ i) else (vandermonde (ζ i))⁻¹
      JetMatrixCircuit φ (protectedGaussianI L) T.modulus e H ((gridTensor A).map f) cost := by
    intro A
    rw [map_grid_columns]
    apply occupiedGridMatrixCircuit (X := P) (W := fun i => Fin (13*m i))
      _ (fun _ => Equiv.refl _) (fun _ => Equiv.refl _) (by decide : 0 < 14)
      (by simpa [P] using ha) (by simp [P, Nat.mul_comm])
    · intro i
      exact hwords dir i
    · exact T.jets hH
    · exact protectedGaussian_coordinates L
    · exact T.monic
    · exact T.degree_eq
    · exact degree_pos (D := D)
    · exact hH
    · exact hs
    · exact ht.shearTensorBound _
    · exact hβ
    · exact hC
  exact ⟨by simpa [evaluation] using hdir true, by simpa [interpolation] using hdir false⟩

end DyadicCoefficientTower

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_DyadicPackedCircuits
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The denominator-protected dyadic convolution reductions

For each of the two disjoint dyadic prime lists a single encoder acts on both
inputs. Its coefficient ring avoids every excluded denominator, with the same
cost constant for all finite sets of excluded primes.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- Lemma 7.2 of the predecessor, in the open form used for Theorem 9.3 of the
companion. The estimate requires only the integral unit-shear tensor circuits. -/
theorem dyadicPackedCircuits_of_integralShear {β C : ℝ} (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (ht : IntegralShearBound β C) : ∃ K > 0, DyadicPackedCircuits GaussianRationals β K := by
  classical
  let A := AtTwoCost.wordConstant C β
  have hA : 0 ≤ A := AtTwoCost.wordConstant_nonneg hC
  refine ⟨27*A+27*A+10485, by positivity, ?_⟩
  intro η n B D hn hB L hL
  obtain ⟨T⟩ := exists_dyadicCoefficientTower D L hB (fun l hl => (hL l hl).1)
    (fun l hl => (hL l hl).2.2)
  let := T.domain
  let (p : D.packing.axes) : Fact p.val.Prime := ⟨T.axis_prime p.property⟩
  let r := D.packing.jet
  let e := listCyclotomicDegree GaussianRationals D.pool B
  let cut := D.packing.childCutoff 6
  let H (S : Finset D.packing.axes) := 2*r + S.card
  have hr : 0 < r := by
    have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
    exact_mod_cast (zero_lt_one.trans_le (hb.trans D.packing.jet_lower))
  have hs (S : Finset D.packing.axes) : 2*e*(H S) ≤ cut := by
    calc
      _ ≤ 2*e*(3*r) := Nat.mul_le_mul_left _ (D.packing.dyadicHeight_le S)
      _ = _ := by change 2*e*(3*r) = 6*e*r; ring
  obtain ⟨pf,pb⟩ := T.primeGrid_circuits hn hβ hC (ht.shearTensorBound _)
  have sectors (S : Finset D.packing.axes) := T.sectorFourierCircuits S
    (fun i => T.axisRoot i.property) (fun i j k hjk => T.axisRoot_separate i.property j k hjk)
    (by dsimp [H]; omega : 0 < H S) (hs S) ht hβ hC
  apply T.protectedList_of_fourierCircuits hn pf pb
    (fun S => (sectors S).1) (fun S => (sectors S).2)
  · apply le_of_eq
    unfold PrimeJetPacking.widthWork
    dsimp only [A]
    ring
  · exact D.packing.dyadic_fourierCosts_le hn hB (fun _ hp => (T.axis_prime hp).two_le)
      (D.packing.childCutoff_pos hn (by decide)) hC hβ

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_IntegralConvolutionTheorem
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Division-free convolution for the finite abelian Fourier upper bound

The three protected reductions and the prime tensor kernels give the total
gate estimate for integer polynomial multiplication used in Theorem 1.1.
The exponent has two strict intermediates to absorb the width overhead and
the polylogarithmic cost of the shorter products.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

/-- The Gaussian dyadic circuits and the ternary circuit at two have
uniform budgets for every exponent above one half. -/
theorem protectedConvolutionCircuits {β : ℝ} (hβ : 1/2 < β) :
    ∃ C₀ C₁ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧
      AtTwoPackedCircuits β C₀ ∧ DyadicPackedCircuits GaussianRationals β C₁ := by
  have hβ' : 0 ≤ β := by linarith
  obtain ⟨C, hC, ht⟩ := integralShearBound hβ
  obtain ⟨C₀, h₀, ha⟩ := atTwoPackedCircuits_of_integralShear hβ' hC.le ht
  obtain ⟨C₁, h₁, hd⟩ := dyadicPackedCircuits_of_integralShear hβ' hC.le ht
  exact ⟨C₀, C₁, h₀, h₁, ha, hd⟩

/-- For every exponent above one half there are formal integer polynomial
multiplication circuits with total cost at most `C n (1 + log₂ n)^α`, for one
constant over all input lengths. -/
theorem integralConvolutionBound {α : ℝ} (hα : 1/2 < α) :
    ∃ C > (0 : ℝ), IntegralConvolutionBound α C := by
  obtain ⟨γ, hγ, hγ'⟩ := exists_between (lt_min hα (by norm_num : (1/2:ℝ) < 1))
  obtain ⟨β, hβ, hβγ⟩ := exists_between hγ
  obtain ⟨C₀, C₁, h₀, h₁, ha, hd⟩ := protectedConvolutionCircuits hβ
  have hγ₁ := (lt_min_iff.mp hγ').2.le
  have hs := integralOpenDescent_of_packedCircuits (by linarith : 0 ≤ β) hβγ hγ₁ h₀.le h₁.le ha hd
  exact hs.integralConvolutionBound (by linarith) hγ₁ (lt_min_iff.mp hγ').1

end FiniteFourier
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ556U.FiniteFourier_CompanionUpper
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unconditional upper bounds for finite abelian Fourier transforms

The integer convolution and shear circuits can be specialized in any
characteristic. Their constants precede the choices of group, field and roots.
-/

namespace OAI
namespace LinearAlgebra
namespace FiniteFourier

universe u v

/-- The two integral constructions that supply the geometric-grid algorithm. -/
theorem integralCircuitInputs_oai : IntegralCircuitInputs :=
  IntegralCircuitInputs.of_separate_bounds (fun _ h _ => integralConvolutionBound h)
    (fun _ h _ => integralShearBound h)

end FiniteFourier
end LinearAlgebra
end OAI
end

theorem solution : type_of% @OAI.LinearAlgebra.FiniteFourier.integralCircuitInputs_oai := @OAI.LinearAlgebra.FiniteFourier.integralCircuitInputs_oai
