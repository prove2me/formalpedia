-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.TemplateArithmetic.sumLocal_poly
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:26:41.523804+00:00
-- url     : https://prove2.me/submissions/efc8cd30-b5ea-4299-b214-04cb53dafd7b

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Group.Action.Pretransitive
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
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
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Module.Rat
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Computability.TuringMachine.Tape
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Finset.Dedup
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
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Star
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Infix
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Sort
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.ViaEmbedding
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
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Equiv.List
import Mathlib.Logic.Equiv.Nat
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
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
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Group
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Filter.AtTopBot.Basic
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
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Norm.Basic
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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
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
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_12.hex_2a.Def_OAIQ684E011
import Definitions.hex_81.hex_88.Def_OAIQ684E012

section
-- module Solutions.OAIQ684.MultitapeWeakETH_WitnessWalkSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Space used on an accepted depth-first traversal -/

namespace OAI.Computability.MultitapeWeakETH.WitnessWalk

open IntegerMultiplication Code

variable {D : Type} (visit : Visit D) (ctx : D)

variable {visit ctx}

private theorem size_list_le {A : Type} [Codec A] (xs : List A) (b : ℕ) (room : ∀ x ∈ xs, size x ≤ b) :
    size xs ≤ (b+1)*xs.length+1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have small := room x List.mem_cons_self
    have rest := ih (fun y hy => room y (List.mem_cons_of_mem _ hy))
    rw [size_cons,List.length_cons,Nat.mul_succ]
    omega

end OAI.Computability.MultitapeWeakETH.WitnessWalk
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidueFold
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.StackInterpreter.instCodecLabelOfFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite sums and products of bounded integral-basis representatives -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code Bits Grid
open _root_.OAI.Computability.MultitapeWeakETH.TemplateArithmetic (literal)
open _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk (size_list_le)
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {m : ℕ} (basis : Module.Basis (Fin m) ℤ R)

theorem FitsWidth.size_le {w : ℕ} {ws : Rep} (fit : FitsWidth m w ws) : size ws ≤ (2*w+4)*m+1 := by
  have bound := size_list_le ws (2*w+3) (fun a mem => by
    simp only [size_prod,size_word,fit.2 _ mem]
    have b : size a.1 = 1 := by cases a.1 <;> rfl
    omega)
  rw [fit.1] at bound
  exact bound

private theorem fold_poly (op : Combine) (cost : Poly op) (fits : ∀ w a b, FitsWidth m w (op (tally w,a,b))) :
    Poly (fun q : List Rep × FoldState => q.1.foldl (fun s x => foldStep op (s,x)) q.2) := by
  have step : Poly (foldStep op) :=
    (Easy.fst.compose Easy.fst).poly.pair ((show Poly (fun x : FoldState × Rep => (x.1.1,x.1.2,x.2)) by fun_prop).compose cost)
  have bound (xs : List Rep) (start : FoldState) :
      let out := xs.foldl (fun s x => foldStep op (s,x)) start
      out.1 = start.1 ∧ (out.2 = start.2 ∨ FitsWidth m start.1.length out.2) := by
    induction xs generalizing start with
    | nil => exact ⟨rfl,Or.inl rfl⟩
    | cons x xs ih =>
      obtain ⟨eqn,old | done⟩ := ih (foldStep op (start,x))
      · exact ⟨eqn,Or.inr (old ▸ (by simpa only [foldStep,recover_tally] using fits start.1.length start.2 x))⟩
      · exact ⟨eqn,Or.inr done⟩
  apply Poly.fold_left step (8*m+8) 1
  intro q xs _
  let out := xs.foldl (fun s x => foldStep op (s,x)) q.2
  have pair := size_prod out
  have hx := size_tally q.2.1
  obtain ⟨eqn,old | small⟩ := bound xs q.2
  · change size out ≤ _
    change out.1 = _ at eqn
    change out.2 = _ at old
    rw [pair,eqn,old]
    simp only [size_prod,pow_one]
    nlinarith
  · change size out ≤ _
    change out.1 = _ at eqn
    have s : size out.2 ≤ _ := small.size_le
    rw [pair,eqn]
    simp only [size_prod,pow_one]
    nlinarith

private theorem fold_step_eq (op : Combine) (ls : List Rep) (w : Tally) (a : Rep) :
    ls.foldl (fun s x => foldStep op (s,x)) (w,a) = (w,ls.foldl (fun s x => op (w,s,x)) a) := by
  induction ls generalizing a with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem foldRep_poly (op : Combine) (cost : Poly op) (fits : ∀ w a b, FitsWidth m w (op (tally w,a,b))) :
    Poly (foldRep op) := by
  convert (Easy.exchange.poly.compose (fold_poly op cost fits)).sndCompose using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  exact (congrArg Prod.snd (fold_step_eq op q.2 q.1.1 q.1.2)).symm

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_PaddedSearch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing all fixed-length searches in polynomial time in the candidate pool size -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code VPVNP ReaderEnumeration Strip Staff Carry
open _root_.OAI.Computability.MultitapeWeakETH.CNFNetwork.SyntaxProgram (allFields)
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] {m : ℕ} {basis : Module.Basis (Fin m) ℤ R} (ops : ResidueOps basis)

theorem sumReps_poly : Poly (sumReps ops) :=
  ((Easy.fst.poly.pair (Code.Poly.const _)).pair Easy.snd.poly).compose (foldRep_poly _ ops.add_cost ops.add_fit)

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.SubexponentialSAT_SqrtLogSpace_VisitedTape
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Passive absolute-coordinate instrumentation for the primitive machine.
The interval on every tape includes its initial input cells and every visited
head coordinate. The instrumentation never changes a primitive transition. -/

namespace OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

open OAI.Algorithms.SubexponentialSAT.Computation
open scoped BigOperators

@[simp] theorem LocatedCfg.monitor_config {machine : PrimitiveMachine}
    (c : LocatedCfg machine) (config : machine.Cfg) :
    (c.monitor config).config = config := by
  cases hs : c.config.state with
  | inl answer => simp [LocatedCfg.monitor, hs]
  | inr q =>
      cases ht : machine.transition q (c.config.tapes (machine.scan q)).head with
      | inl answer => simp [LocatedCfg.monitor, hs, ht]
      | inr result =>
          obtain ⟨next, action⟩ := result
          simp [LocatedCfg.monitor, hs, ht]


end OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ResidueMonomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Modular numerators of monomials from chronological coefficient labels -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code
open _root_.OAI.Computability.MultitapeWeakETH.TemplateArithmetic (factors)
open scoped Classical NumberField
noncomputable section

variable {I K : Type} [Fintype I] [Field K] [NumberField K] {hist m : ℕ}
    (order : I ≃ Fin hist) (f : I → K) (d : ℤ) (clear : ∀ i, IsIntegral ℤ ((d:K)*f i))
    (basis : Module.Basis (Fin m) ℤ (𝓞 K)) (ops : ResidueOps basis)

omit [Fintype I] [NumberField K] in
private theorem coeff_poly : Poly (coeff order f d clear basis) :=
  ((Code.Poly.const _).pair Poly.identity).compose (Iter.facile _).poly

omit [Fintype I] [NumberField K] in
theorem monomial_poly : Poly (monomial order f d clear basis ops) := by
  have pad := (((Easy.ruler (Easy.snd (X:=Tally × Tally) (Y:=List Tally))).pair (Easy.fst.compose Easy.snd)).compose
    (easy_cut Easy.identity)).sndCompose
  have padding := pad.poly.compose (show Poly (fill (constant basis (d : 𝓞 K))) from (easy_fill _ Easy.identity).poly)
  have keys := (Easy.snd (X:=Tally × Tally) (Y:=List Tally)).poly.compose
    (Poly.maps _ (coeff_poly order f d clear basis))
  exact (((Easy.fst.compose Easy.fst).poly.pair (Code.Poly.const _)).pair (padding.app keys)).compose
    (foldRep_poly ops.mul ops.mul_cost ops.mul_fit)

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_LocalResidue
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete polynomial-time summation of the private index on a supplied pool -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open IntegerMultiplication Code VPVNP NetworkKernel PairSimulation.LocalHistory
open ReaderEnumeration FactorizedCompression
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (bind_poly)
open scoped Classical NumberField
noncomputable section

variable {I K X : Type} [Fintype I] [Field K] [NumberField K] {hist m : ℕ}
    (order : I ≃ Fin hist) (f : I → K) (d : ℤ) (clear : ∀ i, IsIntegral ℤ ((d:K)*f i))
    (basis : Module.Basis (Fin m) ℤ (𝓞 K)) (ops : ResidueOps basis)
    (run : X × Bits.Word → Option (List Tally))

omit [NumberField K] [Fintype I] in
private theorem valueAt_poly [Codec X] (prog : Poly run) : Poly (valueAt order f d clear basis ops run) := by
  let T := LocalArgs X × Bits.Word
  have key := ((show Poly (fun q : T => (q.1.2,q.2)) by dsimp only [T]; fun_prop)).compose prog
  have someKey := key.compose (NearSquareRoot.PhaseTable.easyOption false (fun _ => true) (Easy.const true)).poly
  have item := key.compose (NearSquareRoot.PhaseTable.easyOption [] id Easy.identity).poly
  have params : Poly (fun q : T => q.1.1) := by dsimp only [T]; fun_prop
  have eval := (params.pair item).compose (monomial_poly order f d clear basis ops)
  convert Poly.choose someKey eval (Code.Poly.const (constant basis 0)) using 1
  all_goals try with_reducible_and_instances rfl
  funext q
  cases e : run (q.1.2,q.2) <;> simp [valueAt,e]

omit [Fintype I] [NumberField K] in
theorem sumLocal_poly_oai [Codec X] [Inhabited X] (prog : Poly run) : Poly (sumLocal order f d clear basis ops run) :=
  ((show Poly (fun q : LocalSumQuery X => q.1.1.1) by fun_prop).pair
    (Poly.push default [] (valueAt_poly order f d clear basis ops run prog))).compose (sumReps_poly ops)

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.TemplateArithmetic.sumLocal_poly_oai := @OAI.Computability.MultitapeWeakETH.TemplateArithmetic.sumLocal_poly_oai
