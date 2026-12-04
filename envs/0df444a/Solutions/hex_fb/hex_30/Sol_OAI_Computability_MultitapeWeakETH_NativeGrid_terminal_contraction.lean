-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_contraction
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:48:29.025017+00:00
-- url     : https://prove2.me/submissions/121ad4f8-2a47-40a7-b011-ec4448b5dcbf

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
import Definitions.hex_b5.hex_12.Def_OAIQ684E019
import Theorems.hex_12.hex_b7.Thm_OAI_Computability_MultitapeWeakETH_NativeGrid_terminal_size

section
-- module Solutions.OAIQ684.MultitapeWeakETH_FactorizedCompression
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Factorized evaluation of a branch of the iterated wire compressor

Commit to the motif indices and the final shared bit strings first. At that
point each surviving position evaluates only the factors in its own placement
fiber. This order of summation is used by the characteristic-zero counter.
-/

namespace OAI.Computability.MultitapeWeakETH.FactorizedCompression

open VPVNP VPVNP.Compression VPVNP.NetworkKernel Finset
open scoped BigOperators Classical
noncomputable section

variable {R : Type*} [CommSemiring R]

private theorem cast_evaluate {N N' Y : _root_.OAI.Computability.VPVNP.NetworkKernel.Network} (h : N = N') (chain : TermChain R N' Y)
    (F : Factors R N) :
    evaluate (h.symm ▸ chain : TermChain R N Y) F =
      evaluate chain (h ▸ F : Factors R N') := by cases h; rfl

attribute [local instance] OAI.Computability.MultitapeWeakETH.FactorizedCompression.instFintypeChoices
/-- The terminal factor evaluations have independent hidden sums after fixing
the outer choices. Only the final edge assignment is shared by all positions. -/
theorem contract_factorized {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (rec : E.Records) (F : Factors R X.network) :
    contract X.network F = ∑ h : E.Choices,
      ∑ z : (e : (E.finalState h).network.Edge) → (E.finalState h).network.Payload e,
        ∏ v, evaluate (E.termChain rec h) F v
          (WireTensor.edgeAssignment (E.finalState h).network.src (E.finalState h).network.dst z v) := by
  induction E with
  | done X =>
    change _ = ∑ _ : Unit, _
    rw [Fintype.sum_unique]
    exact contract_edgeSum X.network F
  | more p tail ih =>
    rw [p.step.contract_eq_sum]
    change _ = ∑ h : (i : p.step.Choice) × (tail i).Choices, _
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro i _
    let Fi : Factors R (p.next i).network := p.output_eq i ▸ (p.step.term i).push F
    have transfer {N M : _root_.OAI.Computability.VPVNP.NetworkKernel.Network} (h : N = M) (A : Factors R N) :
        contract N A = contract M (h ▸ A : Factors R M) := by cases h; rfl
    rw [transfer (p.output_eq i), ih i (rec.2 i) Fi]
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro z _
    apply prod_congr rfl
    intro v _
    exact congrFun (congrFun (cast_evaluate (p.output_eq i) ((tail i).termChain (rec.2 i) h)
      ((p.step.term i).push F)).symm v) _

end
end OAI.Computability.MultitapeWeakETH.FactorizedCompression
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_CompressionCounts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numbers of outer terms and summands at an individual final site -/

namespace OAI.Computability.MultitapeWeakETH.FactorizedCompression

open VPVNP Compression NetworkKernel CompressorRecords PairSimulation.LocalHistory
open scoped Classical
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
    (f : B.Entry → R) (hf : B.IsSolution f) {n : ℕ} (T : ℕ) (h : T*S.laneBits ≤ n)
    (X : State (S.degreeExponent 0) n)

/-- Local readers from the verified compressor evaluate the same recursively
pushed factor used in the factorized contraction identity. -/
theorem finalParsers_factors {L : Type} [Fintype L] {κ : L → R} {N Y : _root_.OAI.Computability.VPVNP.NetworkKernel.Network}
    (c : TermChain R N Y) (r : ChainParsers κ c) (P : SiteParsers κ N) :
    (finalParsers c r P).factors = evaluate c P.factors := by
  induction c with
  | done => rfl
  | more t rec tail ih => exact ih _ _

end
end OAI.Computability.MultitapeWeakETH.FactorizedCompression
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_TemplateArithmetic
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed number-field coordinates for the characteristic-zero templates -/

namespace OAI.Computability.MultitapeWeakETH
open VPVNP Compression NumberField
open scoped NumberField Classical BigOperators
noncomputable section

namespace TemplateArithmetic

variable {I K : Type} [Fintype I] [Field K] [NumberField K] (f : I → K) (d : ℤ)
    (integral : ∀ i, IsIntegral ℤ ((d:K)*f i))

omit [Fintype I] [NumberField K] in
theorem scaled_product (is : List I) :
    algebraMap (𝓞 K) K (is.map (numerator f d integral)).prod =
      (d:K)^is.length*(is.map f).prod := by
  induction is with
  | nil => simp
  | cons a is ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,map_mul,ih,pow_succ]
    change (d*f a)*(_*_) = _; ring

end TemplateArithmetic
end
end OAI.Computability.MultitapeWeakETH
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IntegralSums
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-denominator accumulation of variable-degree template monomials -/

namespace OAI.Computability.MultitapeWeakETH.TemplateArithmetic

open NumberField VPVNP
open scoped NumberField Classical BigOperators
noncomputable section

variable {I K : Type} [Fintype I] [Field K] [NumberField K] (f : I → K) (d : ℤ)
    (integral : ∀ i, IsIntegral ℤ ((d:K)*f i))

private theorem factors_degree (e : I → ℕ) : (factors e).length = ∑ i, e i := by
  simp [factors,List.length_flatMap]

omit [NumberField K] in
private theorem factors_product (e : I → ℕ) :
    ((factors e).map f).prod = Diagonal.labelMonomial f e := by
  simp [factors,Diagonal.labelMonomial,List.flatMap_def,List.prod_flatten,Function.comp_def]

omit [NumberField K] in
theorem scaled_term_eq (M : ℕ) (e : I → ℕ) (bound : (∑ i, e i) ≤ M) :
    algebraMap (𝓞 K) K (scaledTerm f d integral M e) = (d:K)^M*Diagonal.labelMonomial f e := by
  simp only [scaledTerm,zsmul_eq_mul,map_mul,map_pow,map_intCast,Int.cast_pow,scaled_product,
    factors_degree,factors_product,← mul_assoc,← pow_add,Nat.sub_add_cancel bound]

end
end OAI.Computability.MultitapeWeakETH.TemplateArithmetic
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_ReaderEnumeration
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Deterministic enumeration of the compressor's self-delimiting choices

Parse each fixed-length candidate once and accept only zero padding. This
gives a streaming sum even when valid codes have different lengths. The
canonical-padding check prevents repeated contributions to an exact count.
-/

namespace OAI.Computability.MultitapeWeakETH.ReaderEnumeration

open VPVNP.CompressorRecords Finset
variable {J R : Type} (parser : ChoiceReader J)

theorem decode_iff {bits : List Bool} {j : J} :
    decode parser bits = some j ↔ (parser.encode j).length ≤ bits.length ∧
      bits = padded parser bits.length j := by
  unfold decode
  cases h : parser.read bits with
  | none =>
    simp only [Option.bind_none,reduceCtorEq,false_iff,not_and]
    intro _ eq
    have parse := (parser.read_iff bits j _).mpr eq
    rw [h] at parse
    contradiction
  | some pair =>
    obtain ⟨i,tail⟩ := pair
    have eq := (parser.read_iff _ _ _).mp h
    have len := congrArg List.length eq
    rw [List.length_append] at len
    constructor
    · intro ok
      simp only [Option.bind_some] at ok
      split at ok
      · rename_i zeros
        obtain rfl := Option.some.inj ok
        refine ⟨by omega,?_⟩
        unfold padded
        rw [show bits.length-(parser.encode i).length = tail.length by omega]
        exact eq.trans (congrArg (parser.encode i ++ ·) zeros)
      · contradiction
    · rintro ⟨_,matchBits⟩
      have read := (parser.read_iff bits j _).mpr matchBits
      rw [h] at read
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
      simp

theorem treeSum_eq [AddCommMonoid R] (term : List Bool → R) (k : ℕ) (acc : List Bool) :
    treeSum term k acc = ∑ word : Fin k → Bool, term ((List.ofFn word) ++ acc) := by
  induction k generalizing acc with
  | zero => simp [treeSum]
  | succ k ih =>
    rw [treeSum,ih,ih]
    let e := Fin.snocEquiv (fun _ : Fin (k+1) => Bool)
    symm
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,add_comm]
    have snoc (x : Fin k → Bool) (b : Bool) : List.ofFn (e (b,x)) = List.ofFn x ++ [b] := by
      change List.ofFn (Fin.snoc x b) = _
      rw [List.ofFn_succ',List.concat_eq_append]
      simp
    simp only [snoc,List.append_assoc,List.cons_append,List.nil_append]

open scoped Classical in
theorem sum_decode [Fintype J] [AddCommMonoid R] (L : ℕ) (bound : ∀ j, (parser.encode j).length ≤ L)
    (term : J → R) :
    treeSum (fun bits => (decode parser bits).elim 0 term) L [] = ∑ j, term j := by
  let key (j : J) : Fin L → Bool := fun i =>
    (padded parser L j)[i.val]'(by simp [padded,bound j])
  have repr (j : J) : List.ofFn (key j) = padded parser L j := by
    apply List.ext_getElem <;> simp [key,padded,bound j]
  have exactly (w : Fin L → Bool) (j : J) : decode parser (List.ofFn w) = some j ↔ w = key j := by
    rw [decode_iff,List.length_ofFn, and_iff_right (bound j),← repr j]
    exact List.ofFn_injective.eq_iff
  rw [treeSum_eq]; simp only [List.append_nil]
  calc
    _ = ∑ w : Fin L → Bool, ∑ j, if w = key j then term j else 0 := by
      apply sum_congr rfl
      intro w _
      simp_rw [← exactly]
      cases h : decode parser (List.ofFn w) with
      | none => simp
      | some j =>
        simp only [Option.some.injEq,Option.elim_some]
        rw [sum_eq_single j]
        · simp
        · intro i _ ne; simp [Ne.symm ne]
        · simp
    _ = _ := by rw [sum_comm]; simp

end OAI.Computability.MultitapeWeakETH.ReaderEnumeration
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_StreamExpansion
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact enumeration with separate outer and local Boolean loops -/

namespace OAI.Computability.MultitapeWeakETH.FactorizedCompression

open VPVNP Compression NetworkKernel PairSimulation.LocalHistory ReaderEnumeration Finset
open scoped Classical
noncomputable section

variable {k R : Type} [Field k] [Field R] {S : BlockSchedule k} (B : S.Templates) (f : B.Entry → R)
    (hf : B.IsSolution f) {g : ℕ} (T : ℕ) (h : T*S.laneBits ≤ g) (X : State (S.degreeExponent 0) g)

theorem localSum_eq {I : Type} [Fintype I] {f : I → R} {N : _root_.OAI.Computability.VPVNP.NetworkKernel.Network}
    (Q : SiteParsers f N) (L : ℕ) (v : N.Site) (b : N.Half v)
    (hl : ∀ c, ((Q.read v b).encode c).length ≤ L) : localSum Q L v b = Q.factors v b :=
  (sum_decode (Q.read v b) L hl _).trans (Q.witnesses v b).evaluates

end
end OAI.Computability.MultitapeWeakETH.FactorizedCompression
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_IntegralStream
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact streamed accumulation in the fixed ring of integers -/

namespace OAI.Computability.MultitapeWeakETH.FactorizedCompression

open VPVNP Compression PairSimulation.LocalHistory NetworkKernel ReaderEnumeration TemplateArithmetic
open scoped NumberField Classical BigOperators
noncomputable section

private theorem map_search {A R : Type} [CommRing A] [CommRing R] (φ : A →+* R) (c : R)
    (g : List Bool → A) (f : List Bool → R) (term : ∀ w, φ (g w) = c*f w) (k : ℕ) (acc : List Bool) :
    φ (treeSum g k acc) = c*treeSum f k acc := by
  induction k generalizing acc with
  | zero => exact term acc
  | succ k ih => simp only [treeSum,map_add,ih,mul_add]

variable {I K : Type} [Fintype I] [Field K] [NumberField K] (f : I → K) (d : ℤ)
    (integral : ∀ i, IsIntegral ℤ ((d:K)*f i))

omit [NumberField K] in
theorem integralLocal_eq {N : _root_.OAI.Computability.VPVNP.NetworkKernel.Network} (Q : SiteParsers f N) (L M : ℕ) (v : N.Site) (a : N.Half v)
    (deg : ∀ c, (∑ i, (Q.witnesses v a).exponents c i) ≤ M) :
    algebraMap (𝓞 K) K (integralLocal f d integral Q L M v a) = (d:K)^M*localSum Q L v a := by
  apply map_search
  intro w
  cases h : decode (Q.read v a) w with
  | none => simp
  | some c => exact scaled_term_eq f d integral M _ (deg c)

end
end OAI.Computability.MultitapeWeakETH.FactorizedCompression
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
-- module Solutions.OAIQ684.MultitapeWeakETH_TerminalContraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common denominator for all physical terminal products -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression CompressorRecords PairSimulation LocalHistory
open NetworkKernel DyadicBudget FactorizedCompression TemplateArithmetic
open scoped NumberField Classical
noncomputable section

variable {k K : Type} [_root_.Field k] [_root_.Field K] [NumberField K] {S : BlockSchedule k}
    (B : S.Templates) (f : B.Entry → K) (hf : B.IsSolution f) (d : ℤ) (clear : ∀ i, IsIntegral ℤ ((d:K)*f i))
    (volume : Tally)

variable (P : SiteParsers f (source B (gridIndex B volume)).network)

attribute [local irreducible] BlockProgram.script BlockProgram.layout OnlineWorkspace.table source scale entryMemory

set_option maxHeartbeats 1400000 in
/-- All paths have exactly the same terminal site count, so each product
carries the same power of the integer denominator. -/
theorem terminal_contraction_oai (L count : ℕ)
    (value : contract (source B (gridIndex B volume)).network P.factors = (count:K))
    (bounds : ∀ z : (gridExecution B f hf volume).Choices,
      let Y := (gridExecution B f hf volume).finalState z
      let Q := gridParsers B f hf volume z P
      ∀ p u, let a := sharedHalf Y p u
        (∀ x, ((Q.read u a).encode x).length ≤ L) ∧ (∀ x, (∑ i, (Q.witnesses u a).exponents x i) ≤ L)) :
    let E := gridExecution B f hf volume
    let _ : Fintype E.Choices := choiceFintype E
    ∑ z : E.Choices, ∑ p : (e : (E.finalState z).network.Edge) → (E.finalState z).network.Payload e,
        ∏ u, terminalFactor B f hf d clear volume P L z p u =
      ((d^(L*sites B (gridIndex B volume))*(count:ℤ) : ℤ) : 𝓞 K) := by
  intro E inst
  let s := gridIndex B volume
  let X := source B s
  let recs := B.records f hf s (lanes_fit B s) X
  let φ := algebraMap (𝓞 K) K
  apply IsFractionRing.injective (𝓞 K) K
  simp only [map_sum,map_prod,Int.cast_mul,Int.cast_pow,Int.cast_natCast,map_mul,map_pow,map_intCast,map_natCast]
  rw [← value,contract_factorized E recs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  let Y := E.finalState z
  let Q := gridParsers B f hf volume z P
  have atSite (u : Y.network.Site) : φ (terminalFactor B f hf d clear volume P L z p u) =
      (d:K)^L * evaluate (E.termChain recs z) P.factors u (sharedHalf Y p u) := by
    let a := sharedHalf Y p u
    obtain ⟨len,deg⟩ := bounds z p u
    change algebraMap (𝓞 K) K (integralLocal f d clear Q L L u a) = _
    rw [integralLocal_eq _ _ _ _ _ _ _ _ deg,localSum_eq _ _ _ _ len]
    exact congrArg ((d:K)^L * ·) (congrFun (congrFun (finalParsers_factors _ _ P) u) a)
  change (∏ u, φ (terminalFactor B f hf d clear volume P L z p u)) = _
  simp only [atSite,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,← pow_mul]
  have card : Fintype.card Y.network.Site = sites B s := (terminal_size B f hf s z).1.symm
  rw [card]

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_contraction_oai := @OAI.Computability.MultitapeWeakETH.NativeGrid.terminal_contraction_oai
