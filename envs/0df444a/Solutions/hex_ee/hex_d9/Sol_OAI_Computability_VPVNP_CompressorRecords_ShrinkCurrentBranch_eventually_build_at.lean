-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.eventually_build_at
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:03:39.169368+00:00
-- url     : https://prove2.me/submissions/a3bb0a2d-eb91-4b30-be43-58ad770ee31c

import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Init
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.WithBot
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.SeparationQuotient.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval
import Definitions.hex_9b.hex_d2.Def_OAIQ684E024
import Theorems.hex_80.hex_94.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkCurrentBranch_build

section
-- module Solutions.OAIQ684.VPVNP_RAMParameters
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer computations of the transcript parameters

The prescribed rational multiples of the binary logarithm can be rounded
using only integer powers and integer logarithms. In particular a processor
need not compute any real-valued function to determine its field widths.
The virtual site count is the least power of two satisfying the budget
inequality of Section 11.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

theorem clog_le_log2_succ (n : ℕ) : Nat.clog 2 n ≤ n.log2 + 1 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  cases n with
  | zero => simp
  | succ n => exact ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)).le

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CursorBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Size of the routed network before compression

In §§11–12 of *VP and VNP differ over every field*, the virtual group uses the least
power-of-two site count that accommodates the pair parser's budget. One circuit of
cursor positions routes each message, with separate fields for each mask. These exact
choices give the position and maximum-width bounds needed in equation (12.1).
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CursorBounds

open VPVNP.Compression

/-- At most two extra logarithmic terms in the virtual processor address length:
one for the word length `n`, one for its rounded binary logarithm. -/
theorem virtualBits_le (B n : ℕ) : virtualBits B n ≤ (B + 2) * Nat.clog 2 n := by
  let c := Nat.clog 2 n
  have hn : n ≤ 2 ^ c := Nat.le_pow_clog Nat.one_lt_two _
  have hc : c ≤ 2 ^ c := Nat.lt_two_pow_self.le
  unfold virtualBits BurstRAM.virtualSiteExponent
  apply (Nat.sub_le _ _).trans
  apply Nat.clog_le_of_le_pow
  calc
    processorCount B n * n * c ≤ 2 ^ (B * c) * 2 ^ c * 2 ^ c :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ (B * c)) hn) hc
    _ = 2 ^ ((B + 2) * c) := by rw [← pow_add, ← pow_add]; ring_nf

end CursorBounds

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PolynomialBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Closure properties of nonuniform polynomial bounds

The index of a p-projection may revisit small lengths infinitely often. A global
bound by a power of `n + 1` handles those lengths when composing two indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PolynomiallyBounded

variable {f g : ℕ → ℕ}

/-- An eventual upper estimate by a polynomially bounded function suffices. -/
theorem of_eventually_le (hg : PolynomiallyBounded g) (N : ℕ)
    (h : ∀ n ≥ N, f n ≤ g n) : PolynomiallyBounded f := by
  obtain ⟨A, d, M, hM⟩ := hg
  refine ⟨A, d, max N M, fun n hn => ?_⟩
  exact (h n ((le_max_left ..).trans hn)).trans (hM n ((le_max_right ..).trans hn))

theorem succ : PolynomiallyBounded (fun n => n + 1) := id.add (const 1)

end PolynomiallyBounded

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCursorCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word space for initializing the cursor records

At fixed degree, the number of rows is polynomial in the input length and
independent of where the physical address is split into base and lane blocks.
The same word accommodates the initial width, the six arrays and a timestamp
for every probe of the scan. A polynomially bounded starting offset can be
chosen before the eventual length threshold.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CursorRAM

open CursorBounds Filter

/-- The number of actual cursor positions is polynomially bounded for fixed address exponent. -/
theorem bounded_positions (B : ℕ) : PolynomiallyBounded (initialPositions B) := by
  let upper := ((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).pow (B+2)
  refine (upper.mul upper).of_eventually_le 1 fun n hn ↦ ?_
  have hlog : 2 ^ n.log2 ≤ n := (Nat.le_log2 (by omega : n ≠ 0)).mp le_rfl
  have hc : 2 ^ Nat.clog 2 n ≤ 2*n := calc
    _ ≤ 2 ^ (n.log2 + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (BurstRAM.clog_le_log2_succ n)
    _ = 2 * 2 ^ n.log2 := pow_succ' ..
    _ ≤ _ := Nat.mul_le_mul_left _ hlog
  have hv : 2 ^ virtualBits B n ≤ (2*n) ^ (B+2) := calc
    _ ≤ 2 ^ ((B+2)*Nat.clog 2 n) := Nat.pow_le_pow_right Nat.zero_lt_two (virtualBits_le B n)
    _ = (2 ^ Nat.clog 2 n) ^ (B+2) := by rw [Nat.mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hc _
  exact Nat.mul_le_mul hv (Nat.lt_two_pow_self.le.trans hv)

end CompressorRecords.CursorRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordScores
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing the common layout from two word counters

In the second descriptor scan of Appendix E, each term contributes its squared supply
widths to two totals. Clearing the fixed denominators yields nonnegative integers, and
the common positive arc mass cancels. One native word block accumulates an edge's
contribution with two probes. One comparison of the two counters picks the same layout
as the real energy comparison of §7.2, including the tie case.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression.ShrinkEnergy

variable {M T : Type*} [Fintype M] [Fintype T]

theorem layoutScore_le (q : T → ℚ) (width : M → Bool → T → ℕ) (W : ℕ)
    (hW : ∀ m l e, width m l e ≤ W) (l : Bool) :
    layoutScore q width l ≤ Fintype.card M * (∑ e, MotifAdmission.weight q e) * W ^ 2 := by
  unfold layoutScore MotifAdmission.energy
  calc
    _ ≤ ∑ _m : M, ∑ e, MotifAdmission.weight q e * W ^ 2 := by gcongr; apply hW
    _ = _ := by simp [← Finset.sum_mul, mul_assoc]

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorChoiceGridStage
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing rounded-grid selection and outer term choice on demand records

The demand scanner and the fixed grid tests share a register file in one
compiled call. The call returns the first covering grid row. The term reader
computes its repetition count from the same demand records and chooses the
outer supply vector. The code uses the ordered grid fixed by Theorem 6.1.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DemandPreparation

/-- The fixed motif's word requirement is eventually met by the Section 9.1
machine uniformly over every polynomial bound on intermediate demand widths. -/
theorem eventually_live_word_fits (B : ℕ) (hB : 0 < B) (K L C A : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ M, M ≤ C * n^A →
      K + L * Nat.clog 2 (M+1) ≤ (BurstRAM.addressWidth B n + 10)^4 := by
  let c₀ := K + L * (C+1).size + L*A + 1
  filter_upwards [Filter.eventually_ge_atTop (2^c₀)] with n hn M hM
  let c := Nat.clog 2 n
  have hc : c₀ ≤ c := by simpa [c,Nat.clog_pow _ _ (by decide : 1 < 2)] using Nat.clog_mono_right 2 hn
  have hpos : 0 < n := (Nat.two_pow_pos c₀).trans_le hn
  have hbound : Nat.clog 2 (M+1) ≤ (C+1).size + A*c := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, Nat.mul_comm A c, pow_mul]
    have hi : M+1 ≤ (C+1)*n^A := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hM (pow_pos hpos _)
    exact hi.trans (Nat.mul_le_mul (Nat.lt_size_self (C+1)).le
      (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two n) A))
  have hC : K + L * (C+1).size ≤ c := (show K + L * (C+1).size ≤ c₀ by dsimp [c₀]; omega).trans hc
  have hA : L*A ≤ c := (show L*A ≤ c₀ by dsimp [c₀]; omega).trans hc
  have hR : c ≤ BurstRAM.addressWidth B n := Nat.le_mul_of_pos_left _ hB
  calc
    K + L*Nat.clog 2 (M+1) ≤ K + L*((C+1).size + A*c) := Nat.add_le_add_left (Nat.mul_le_mul_left _ hbound) K
    _ = (K + L * (C+1).size) + (L*A)*c := by ring
    _ ≤ c + c*c := Nat.add_le_add hC (Nat.mul_le_mul_right _ hA)
    _ ≤ (c+10)^2 := by nlinarith
    _ ≤ (BurstRAM.addressWidth B n+10)^2 := Nat.pow_le_pow_left (Nat.add_le_add_right hR _) 2
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

end CompressorRecords.DemandPreparation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CursorDescriptorWords
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor arithmetic in the live cursor word format

The chosen field length envelope controls the input to every motif scan.
The two layout scores fit after multiplying the old slot count by the
squared supply width and the fixed denominator-cleared weights. The word
width also gives a uniform polylogarithmic budget for one motif visit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open Compression CursorNetwork CursorBounds Filter PairSimulation.LocalHistory
open scoped Classical

/-- Binary instruction budget per motif visit, including the full payload word scan. -/
theorem word_plus_clog_le (b n M : ℕ) (hM : M ≤ n) :
    wordBits b n + Nat.clog 2 (M+1) + 1 ≤ ((b+10)^4+2)*(n.log2+1)^4 := by
  let L := n.log2+1
  have hb : wordBits b n ≤ ((b+10)*L)^4 := by
    unfold wordBits addressBits BurstRAM.addressWidth
    apply Nat.pow_le_pow_left
    have h := Nat.mul_le_mul_left b (BurstRAM.clog_le_log2_succ n)
    dsimp [L]; nlinarith only [h,Nat.zero_le n.log2]
  have hlog : Nat.clog 2 (M+1) ≤ L := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    ((Nat.succ_le_succ hM).trans Nat.lt_log2_self)
  have hl : 1 ≤ L := Nat.succ_pos _
  have hl4 : L ≤ L^4 := by simpa using (Nat.pow_le_pow_right hl (by decide : 1 ≤ 4))
  have h := Nat.add_le_add (Nat.add_le_add hb (hlog.trans hl4)) (hl.trans hl4)
  apply h.trans_eq
  dsimp only [L] <;> ring

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k}

/-- The bound consumed by the two native score counters at a genuine
shrinking pass, with payload-plus-selector supply widths on every role. -/
theorem shrink_layoutScore_le (B : S.Templates) {a g : ℕ} (X : State a (packingLaneBits a g))
    (c : ∀ m, X.packingData.ShrinkChoice X.shrinkNumber X.packingWidth B.shrink m) (l : Bool) :
    layoutScore ShrinkMotif.relativeMass
        (fun m l t ↦ X.packingData.shrinkSupplyWidths X.shrinkNumber X.packingWidth B.shrink m (c m) (l,t)) l ≤
      ((∑ t, MotifAdmission.weight ShrinkMotif.relativeMass t) * (ShrinkMotif.fieldFactor B.shrink)^2) *
        (shrinkMotifOrder X).length * (X.maxWireWidth+1)^2 := by
  have hs := layoutScore_le ShrinkMotif.relativeMass
    (fun m l t ↦ X.packingData.shrinkSupplyWidths X.shrinkNumber X.packingWidth B.shrink m (c m) (l,t))
    (ShrinkMotif.fieldFactor B.shrink*(X.maxWireWidth+1))
    (fun m l t ↦ ((X.packingData.shrinkTerm_bounds (State.two_le_packingColors _) (Nat.two_pow_pos _)
      X.shrinkNumber X.packingWidth (fun e ↦ X.width_le_maxWireWidth _) B.shrink m (c m)).2 (l,t)).2) l
  exact hs.trans_eq (by change _ = _ * Fintype.card X.packingData.Motif * _; ring)

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockShrinkPrefixFits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word and instruction bounds for the shrinking prefix

The six current incidence columns end before the first scratch table. The
fixed block's table geometry holds the ten-word term array at every selected
degree. A single eventual threshold handles the capacity of the sorted
bundle totals and the arithmetic performed by the nondeterministic term
worker. Its clock is quartic in the binary input length.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBranch

open Compression BurstRAM CursorBounds DescriptorSpace Filter
open scoped Classical

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem prefix_clock {b n M : ℕ} (hM : M ≤ n) :
    ShrinkDemandGather.cost < prefixClock B b n ∧
      TermWorker.budget B.shrink 2 8 (wordBits b n) M ≤ prefixClock B b n := by
  let L := (n.log2+1)^4
  let G := SelectedTerms.shrinkGrid B
  have hL : 1 ≤ L := pow_pos (Nat.succ_pos _) _
  have hs := (G.steps_le (wordBits b n) M).trans (Nat.mul_le_mul_left G.stepConstant (word_plus_clog_le b n M hM))
  have eqn : TermWorker.budget B.shrink 2 8 (wordBits b n) M =
      TermRecordScan.eventsPerRow G.block G.d G.e (wordBits b n) M+7 := by
    change TermWorker.budget B.shrink 2 8 _ _ = TermRecordScan.eventsPerRow B.shrink 2 8 _ _+7
    unfold TermWorker.budget TermRecordScan.eventsPerRow TermRecordScan.prepFuel; omega
  rw [eqn]
  change ShrinkDemandGather.cost < (G.stepConstant*((b+10)^4+2)+7+ShrinkDemandGather.cost+1)*L ∧
    _ ≤ (G.stepConstant*((b+10)^4+2)+7+ShrinkDemandGather.cost+1)*L
  change _ ≤ G.stepConstant*(((b+10)^4+2)*L) at hs
  rw [← Nat.mul_assoc] at hs
  have grow (x : ℕ) := Nat.le_mul_of_pos_right x hL
  simp only [Nat.add_mul,Nat.one_mul]
  have := grow 7
  have := grow ShrinkDemandGather.cost
  omega

/-- Every current incidence column, indexed with the actual row count, ends
before every scratch table, including the zeroth table. -/
theorem incidence_before (L : Layout) (w level rows : ℕ) (table : Fin L.shape.tables)
    (fits : rows ≤ slotCapacity L) (c : Fin 6) :
    ((packedIncidence L w level rows).column c).val+rows ≤ tableBase L level table := by
  rw [packed_column]
  have h := Nat.mul_le_mul_right rows c.isLt
  rw [Nat.succ_mul] at h
  have hc := h.trans (Nat.mul_le_mul_left 6 fits)
  exact (Nat.add_le_add_right (Nat.mod_le ..) _).trans (by
    change incidenceStart L level+c.val*rows+rows ≤ incidenceStart L level+6*slotCapacity L+table.val*tableWords L
    omega)

/-- In the compiled block allocation the exclusive ends of the six
incidence columns precede the term workspace. The sole ambient address
bound is that the allocated levels fit in the machine word. -/
theorem prefix_layout {a g w : ℕ} (i : Fin S.steps) (h : a = S.degreeExponent i.castSucc)
    (X : State a (packingLaneBits a g)) (base pos blocks : ℕ)
    (level : Fin (BlockProgram.layout B base pos blocks).levels)
    (positions : X.positions ≤ pos)
    (room : endAddress (BlockProgram.layout B base pos blocks) < 2^w) :
    let L := BlockProgram.layout B base pos blocks
    let T := packedIncidence L w level.val (DemandRAM.oldCount X)
    let start := tableBase L level.val (0 : Fin 6)
    (∀ c : Fin 6, (T.column c).val+DemandRAM.oldCount X ≤ start) ∧
      ShrinkInput.termEnd X start 10 < 2^w := by
  subst a
  intro L T start
  have sites : Fintype.card X.Base*2^(packingLaneBits (S.degreeExponent i.castSucc) g) = X.positions := by
    simp only [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv _),Fintype.card_fin]
  have deg : 2^S.degreeExponent i.castSucc ≤ slotDegree S :=
    (Finset.le_sup (f := fun j : Fin (S.steps+1) => 2^S.degreeExponent j) (Finset.mem_univ _)).trans
      (le_max_right ..)
  have rs : DemandRAM.oldCount X ≤ slotCapacity L := by
    change Fintype.card X.Base*2^_*2^_ ≤ pos*slotDegree S
    rw [sites]
    exact Nat.mul_le_mul positions deg
  refine ⟨incidence_before L w level.val (DemandRAM.oldCount X) (0 : Fin 6) rs,?_⟩
  have fit := (BlockProgram.field_rates B base pos blocks).1
  have size : X.positions*ShrinkLevelSpace.tableFactor S ≤ tableWords L := by
    change _ ≤ pos*slotDegree S*BlockProgram.fieldCount B
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul positions fit
  exact (ShrinkLevelSpace.packed_ends S i X start 0 0 0 w).2.1.trans_lt (tableStop_lt L level (0 : Fin 6) size room)

private theorem prefix_numeric {a g w : ℕ} (X : State a (packingLaneBits a g))
    (T : IncidenceDirectory w) (start cap : ℕ)
    (cols : ∀ c : Fin 6, (T.column c).val+DemandRAM.oldCount X ≤ start)
    (room : ShrinkInput.termEnd X start 10 < 2^w) (ten : 10 < 2^w)
    (width : ShrinkRankSpace.cap a*X.maxWireWidth < 2^w)
    (bits : ShrinkTermSelection.fitConstant B.shrink+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (gather : ShrinkDemandGather.cost < cap) (clock : TermWorker.budget B.shrink 2 8 w X.maxWireWidth ≤ cap) :
    PrefixFits B X T start (Fin.ofNat _ 10) cap := by
  have stride : (Fin.ofNat (2^w) 10).val = 10 := Nat.mod_eq_of_lt ten
  exact ⟨cols,stride.ge,by rw [stride]; exact room,width,bits,gather,clock⟩

set_option maxHeartbeats 1200000 in
/-- One input threshold works for every level, every split of the lane bits
and every allowed shrinking choice. The current position and width bounds
are exactly the bounds supplied by the selected cursor execution. -/
theorem eventually_prefixFits_at (b : ℕ) (hb : 1 ≤ b) : ∀ᶠ n : ℕ in atTop,
    ∀ (capacity : ℕ) (i : Fin S.steps) {g : ℕ}
      (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g)),
      X.positions ≤ capacity → X.maxWireWidth ≤ n →
      ∀ (base blocks : ℕ) (level : Fin (BlockProgram.layout B base capacity blocks).levels),
      let w := wordBits b n
      let L := BlockProgram.layout B base capacity blocks
      let T := packedIncidence L w level.val (DemandRAM.oldCount X)
      let start := tableBase L level.val (0 : Fin 6)
      endAddress L < 2^w → ∀ cap, prefixClock B b n ≤ cap → PrefixFits B X T start (Fin.ofNat _ 10) cap := by
  let Q := Finset.univ.sup fun i : Fin S.steps => ShrinkRankSpace.cap (S.degreeExponent i.castSucc)
  filter_upwards [CursorRAM.eventual_word_room b hb ((PolynomiallyBounded.const Q).mul PolynomiallyBounded.id),
    CursorRAM.eventual_word_room b hb (PolynomiallyBounded.const 10),
    DemandPreparation.eventually_live_word_fits b hb (ShrinkTermSelection.fitConstant B.shrink) 4 1 1]
    with n product ten words
  intro capacity i g X positions width base blocks level w L T start room cap enough
  have layout := prefix_layout B i rfl X base capacity blocks level positions room
  have clocks := prefix_clock B (b := b) width
  have wordFit := words X.maxWireWidth (by simpa using width)
  have q : ShrinkRankSpace.cap (S.degreeExponent i.castSucc) ≤ Q := Finset.le_sup (f := fun j : Fin S.steps => ShrinkRankSpace.cap (S.degreeExponent j.castSucc)) (Finset.mem_univ i)
  exact prefix_numeric B X T start cap layout.1 layout.2 ten ((Nat.mul_le_mul q width).trans_lt product)
    wordFit (clocks.1.trans_le enough) (clocks.2.trans enough)

end CompressorRecords.ShrinkBranch

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPrefixScoreFit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Both selected layout scores fit at every reachable shrinking state

The bound depends on the number of old sites and the largest old wire.
The selected term may be followed by an empty admissible set at a later
stage. Both score words are already bounded when the term is chosen.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.PrefixLevelScale

open Compression CursorBounds Filter ShrinkMotif
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (shrinkMotif_count)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

open Classical in
theorem eventually_scores (b : ℕ) (hb : 1 ≤ b) : ∀ᶠ n : ℕ in atTop,
    B.shrink.selectorBits < 2 ^ wordBits b n ∧
    (∀ t : Fin 4, MotifAdmission.weight relativeMass t < 2 ^ wordBits b n) ∧
    ∀ (i : Fin S.steps) {g : ℕ}
      (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g)),
      X.positions ≤ initialPositions b n → X.maxWireWidth ≤ n →
      ∀ (s : SelectedScore.Selection B X) (l : Bool),
        layoutScore relativeMass (X.packingData.termWidths B.shrink X.shrinkNumber X.packingWidth s)
          l < 2 ^ wordBits b n := by
  let weights := ∑ t : Fin 4, MotifAdmission.weight relativeMass t
  let K := weights * (fieldFactor B.shrink) ^ 2
  let bound n := K * (initialPositions b n * slotDegree S) * (n + 1) ^ 2
  have poly : PolynomiallyBounded bound :=
    ((PolynomiallyBounded.const K).mul ((CursorRAM.bounded_positions b).mul
      (PolynomiallyBounded.const (slotDegree S)))).mul (PolynomiallyBounded.succ.pow 2)
  filter_upwards [CursorRAM.eventual_word_room b hb poly,
    CursorRAM.eventual_word_room b hb (PolynomiallyBounded.const weights),
    CursorRAM.eventual_word_room b hb (PolynomiallyBounded.const B.shrink.selectorBits)]
    with n large weightRoom selector
  refine ⟨selector, fun t ↦ ?_, fun i g X sites width s l ↦ ?_⟩
  · exact (Finset.single_le_sum (f := MotifAdmission.weight relativeMass)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)).trans_lt weightRoom
  · have deg : 2 ^ S.degreeExponent i.castSucc ≤ slotDegree S :=
      (Finset.le_sup (f := fun j : Fin (S.steps + 1) ↦ 2 ^ S.degreeExponent j)
        (Finset.mem_univ i.castSucc)).trans (le_max_right _ _)
    have motifs := (shrinkMotif_count X).trans (Nat.mul_le_mul sites deg)
    exact (shrink_layoutScore_le B X s l).trans_lt
      ((Nat.mul_le_mul (Nat.mul_le_mul_left K motifs)
        (Nat.pow_le_pow_left (Nat.succ_le_succ width) 2)).trans_lt large)

end CompressorRecords.PrefixLevelScale

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkCurrentBounds
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing all shrinking continuations within the input-length bounds

One threshold fixes the word width for the entire physical shrinking
boundary. After publication the actual selector and geometry runs exist
for every typed choice, independently of the later branch.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkCurrentBranch

open BurstRAM Compression DescriptorSpace CurrentGraph CursorBounds Filter
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem eventually_build_at_oai (factor : ℕ) (hb : 1 ≤ factor) : ∀ᶠ n : ℕ in atTop,
    ∀ capacity ≤ initialPositions factor n, ∀ {R : Type*} [CommRing R] (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps) {g : ℕ}
      (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g)),
      X.positions ≤ capacity → X.maxWireWidth ≤ n → ∀ (base blocks : ℕ)
      (old new : Fin (BlockProgram.layout B base capacity blocks).levels)
      (m : Memory (wordBits factor n)) (fuel : ℕ),
      let L := BlockProgram.layout B base capacity blocks
      let w := wordBits factor n
      let start := tableBase L old (0 : Fin 6)
      let T := packedIncidence L w old (DemandRAM.oldCount X)
      Current L old X n m → old.val+1=new.val → endAddress L < 2^w → ShrinkBranch.prefixClock B factor n ≤ fuel →
      ShrinkBranch.PrefixFits B X T start (10 : Word w) fuel ∧
        Nonempty (Common B f hf i X base capacity blocks old new m fuel) := by
  filter_upwards [ShrinkBranch.eventually_prefixFits_at B factor hb,PrefixLevelScale.eventually_scores B factor hb,
    CursorRAM.eventual_word_room factor hb (CursorRAM.bounded_positions factor),
    CursorRAM.eventual_word_room factor hb (PolynomiallyBounded.const (slotDegree S))] with n prefixes scores sites degrees
  intro capacity avail R _ f hf i g X pos mx base blocks old new m fuel L w start T current next fit clock
  have pre := prefixes capacity i X pos mx base blocks old fit fuel clock
  exact ⟨pre,build B f hf i X base _ blocks old new m n fuel current next pos ((pos.trans avail).trans_lt sites) degrees fit pre
    (Nat.mod_eq_of_lt scores.1) scores.2.1 (scores.2.2 i X (pos.trans avail) mx)⟩

end CompressorRecords.ShrinkCurrentBranch

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.eventually_build_at_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkCurrentBranch.eventually_build_at_oai.{u_1, u_2}
