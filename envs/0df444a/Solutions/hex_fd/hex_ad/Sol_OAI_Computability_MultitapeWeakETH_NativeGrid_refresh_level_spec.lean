-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.NativeGrid.refresh_level_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:38:20.615964+00:00
-- url     : https://prove2.me/submissions/f388b66a-ff82-48c9-ab20-5662e9e68c97

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Rat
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
import Definitions.hex_02.hex_79.Def_OAIQ684E015

section
-- module Solutions.OAIQ684.VPVNP_PairRefreshTraversalLabels
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Labels of the resident refresh role

The two stored node arguments select the same diagonal tests and scalar list as the
dyadic refresh kernel. The physical parent may receive its old half through any
placement with the prescribed singleton child.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TraversalPlan

open Compression Compression.Refresh Compression.DegreeRefresh NetworkKernel PairSimulation
open MotifConversion MotifEntry MotifDemandPadding MotifSelector LocalHistory RefreshMapOperands

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  {hist g : ℕ} (order : B.Entry ≃ Fin hist) (X : State S.portExponent (S.portExponent + g))
  (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
  (v : (X.Base × BitWord g) × Fin (2 ^ S.portExponent))
  (old : X.network.Half (oldSite X v))
  (new : (dyadicRefreshNext X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order))
    B.refresh S.port_order S.degree_bounds.2 choice).network.Half (promotedSites v))

local notation "G" => splitSlots X
local notation "port" => bitWordFinEquiv (S.portExponent)
local notation "widths" => splitWidths X
local notation "t" => oldPortMatching G port
local notation "ws" => groupedWidths port widths
local notation "P" => S.graph.toSlotGraph
local notation "hd" => And.right S.degree_bounds
local notation "hc" => And.left (S.port_bound.connected_and_pos S.port_order)
local notation "supply" =>
  blockSupplyWidths G port widths S.graph (Nat.two_pow_pos _) hc B.refresh choice
local notation "oldArg" => oldHalf X v old
local notation "seg" => segments X v P S.port_order hd supply new
local notation "I" => entryInput B X choice v old new
local notation "splitIso" => relaneIso X.slots (splitBitWord S.portExponent g) X.width

set_option maxHeartbeats 1800000 in
-- Matching the two label formulas unfolds the complete dependent refresh entry.
/-- The addressable labels, including repetitions, are the exact common scalar
indices of the refresh kernel for these arguments. -/
theorem emitted_eq_indices
    (before : Placed (refreshPositions port) (actualWireGraph G widths).Half (promotedSites v))
    (child : before (originalSites port v)
      (by simp [promotedSites, originalSites, refreshPositions]) =
      (splitIso).pullHalf (originalSites port v) old) :
    emitted B order X choice v old new =
      ((refreshEntryIndices G port widths S.graph
        (Nat.two_pow_pos _) hc B.refresh S.port_order hd choice
        v before new).map List.ofFn).map (List.map (fun e => order (.inr e))) := by
  classical
  let good := (oldArg).1 ((v.1, v.2), v.2) rfl = (seg).1 v.2 ∧
    (seg).2 v.2 = incomingHalf (R := ℤ) t ws v.1 v.2 v.2 oldArg
  have diag : portDiagonal t ws v.1 v.2 oldArg seg = (1 : ℤ) ↔ good := by
    unfold portDiagonal segmentTest
    dsimp only [good]
    split <;> split <;> rename_i h₁ h₂
    · exact ⟨fun _ => ⟨h₁, h₂⟩, fun _ => rfl⟩
    · exact ⟨by norm_num, fun h => (h₂ h.2).elim⟩
    · exact ⟨by norm_num, fun h => (h₁ h.1).elim⟩
    · exact ⟨by norm_num, fun h => (h₁ h.1).elim⟩
  unfold emitted refreshEntryIndices
  dsimp only
  rw [child]
  let ids := entry B.refresh (fun _ => zero_lt_one) (EntryInput.demand I) (EntryInput.payload I) v.2
    (EntryInput.demandBits I) (EntryInput.supplyBits I)
  change (if portDiagonal t ws v.1 v.2 oldArg seg = (1 : ℤ) then _ else none) =
    ((if good then ids else none).map List.ofFn).map (List.map (fun e => order (.inr e)))
  by_cases eqn : good
  · rw [ite_eq_left (diag.mpr eqn), ite_eq_left eqn]
    exact congrArg (Option.map (List.map (fun e => order (.inr e))))
      (runEntry_list B.refresh (fun _ => zero_lt_one) (EntryInput.demand I) (EntryInput.payload I)
        v.2 (EntryInput.demandBits I) (EntryInput.supplyBits I))
  · rw [ite_eq_right (mt diag.mp eqn), ite_eq_right eqn]
    rfl

end CompressorRecords.PortRefresh.TraversalPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairRefreshTraversalValue
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Evaluation of the local refresh action

The old physical node is the unique preimage of the promoted site. The product
of the scalar labels emitted by the native local visit is the selected dyadic
refresh kernel over every specialization of the common parameter equations.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TraversalPlan

open Compression Compression.Refresh Compression.DegreeRefresh NetworkKernel
open PairSimulation MotifConversion RefreshMapOperands

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  {hist g : ℕ} (order : B.Entry ≃ Fin hist) (X : State S.portExponent (S.portExponent + g))
  (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
  (v : (X.Base × BitWord g) × Fin (2 ^ S.portExponent))

local notation "port" => bitWordFinEquiv S.portExponent
local notation "splitIso" => relaneIso X.slots (splitBitWord S.portExponent g) X.width

variable (old : X.network.Half (oldSite X v))
  (new : (dyadicRefreshNext X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh
    S.port_order S.degree_bounds.2 choice).network.Half (promotedSites v))

variable (before : Placed (place X) X.network.Half (promotedSites v))
local notation "older" => before (oldSite X v) (old_place X v)

theorem splitPlaced_child :
    splitPlaced X v before (originalSites port v)
      (by simp [promotedSites, originalSites, refreshPositions]) =
      (splitIso).pullHalf (originalSites port v) older := rfl

end CompressorRecords.PortRefresh.TraversalPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairRefreshTraversalOriginBits
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bits consumed by the selected refresh origin reader

The promoted site's placement fiber has one member. Its actual parser reads the
old outgoing and incoming slots in physical order. The successful local map
contributes an empty choice word, so the node consumes exactly that child packet.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TraversalPlan

open Compression Compression.Refresh Compression.DegreeRefresh NetworkKernel
open PairSimulation PairSimulation.NodeArguments PairSimulation.LocalHistory RefreshMapOperands

private theorem ofFn_unique {I : Type} {α : Type*} (o : Order I) (one : I) (unique : ∀ i, i = one)
    (f : I → α) : List.ofFn (fun j => f (o.entries j)) = [f one] := by
  let singleton : I ≃ Fin 1 :=
    ⟨fun _ => 0, fun _ => one, fun i => (unique i).symm, fun _ => Subsingleton.elim ..⟩
  have size : o.length = 1 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (o.entries.trans singleton)
  have same : (fun j => f (o.entries j)) = fun _ => f one := funext fun j => congrArg f (unique _)
  rw [same, List.ofFn_const, size]
  rfl

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  {K : Type*} [CommRing K] (f : B.Entry → K) (hf : B.IsSolution f)
  {g : ℕ} (X : State S.portExponent (S.portExponent + g))
  (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
  (v : (X.Base × BitWord g) × Fin (2^S.portExponent))
  (before : Placed (place X) X.network.Half (promotedSites v))

local notation "hc" => And.left (S.port_bound.connected_and_pos S.port_order)
local notation "hd" => And.right S.degree_bounds
local notation "site" => promotedSites v
local notation "reader" => originReader B f hf (PassOrigin.refresh X) choice

variable (new : (dyadicRefreshNext X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh
    S.port_order S.degree_bounds.2 choice).network.Half (promotedSites v))
  (witness : ((originReader B f hf (PassOrigin.refresh X) choice).witness (promotedSites v) before new).Choice)

set_option maxHeartbeats 1800000 in
/-- Once a local refresh witness exists, its map requires no additional bits. -/
theorem origin_kernelBits : ((reader).read site before new).encode witness = [] := by
  apply List.length_eq_zero_iff.mp
  exact listedEntryReader_length (f ∘ Sum.inr) _ _
    (refreshNames_spec (splitSlots X) (bitWordFinEquiv _) (splitWidths X) S.graph (Nat.two_pow_pos _) hc
      B.refresh S.port_order hd choice site (splitPlaced X v before) new) witness

end CompressorRecords.PortRefresh.TraversalPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairRefreshTraversalWitness
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Witnesses and histogram exponents at the selected refresh node

An emitted list corresponds to one local witness, even when a selected scalar is
zero in the field. Each histogram bin records exactly the exponent of the matching
parameter in that witness.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TraversalPlan

open Compression Compression.Refresh Compression.DegreeRefresh NetworkKernel
open PairSimulation MotifConversion RefreshMapOperands

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  {hist g : ℕ} (order : B.Entry ≃ Fin hist) (X : State S.portExponent (S.portExponent + g))
  (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
  (v : (X.Base × BitWord g) × Fin (2 ^ S.portExponent))
  (new : (dyadicRefreshNext X S.graph (Nat.two_pow_pos _)
    (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh
    S.port_order S.degree_bounds.2 choice).network.Half (promotedSites v))
  (before : Placed (place X) X.network.Half (promotedSites v))
  {K : Type*} [CommRing K] (f : B.Entry → K) (hf : B.IsSolution f)

local notation "port" => bitWordFinEquiv S.portExponent
local notation "hc" => And.left (S.port_bound.connected_and_pos S.port_order)
local notation "hd" => And.right S.degree_bounds
local notation "hsol" => And.right (Iff.mp (B.solution_iff f) hf)
local notation "older" => before (oldSite X v) (old_place X v)
local notation "idx" => refreshEntryIndices (splitSlots X) port (splitWidths X)
  S.graph (Nat.two_pow_pos _) hc B.refresh S.port_order hd choice v (splitPlaced X v before) new
local notation "W" => dyadicRefreshKernelWitness X S.graph (Nat.two_pow_pos _) hc B.refresh
  S.port_order hd (f ∘ Sum.inr) hsol choice (promotedSites v) before new

private theorem count_right {L M : Type} {u : ℕ}
    (ord : L ⊕ M ≃ Fin hist) (labels : Fin u → M) (a : L ⊕ M) :
    ((List.ofFn labels).map (fun e => ord (.inr e))).count (ord a) =
      Sum.elim (fun _ => 0) (entryMultiplicity labels) a := by
  classical
  have h := PrivateLabels.count_entry (fun i => (Sum.inr (labels i) : L ⊕ M)) ord a
  rw [List.map_ofFn] at h ⊢
  refine h.trans ?_
  cases a with
  | inl l => simp [entryMultiplicity]
  | inr l => simp [entryMultiplicity]

private theorem choices_of_indices {Label : Type} [Fintype Label] {u : ℕ}
    (scalar : Label → K) (indices : Option (Fin u → Label)) :
    Nonempty (entryWitness scalar indices).Choice ↔ indices.isSome = true := by
  cases indices with
  | none => exact ⟨fun ⟨c⟩ => c.elim, fun h => by cases h⟩
  | some _ => exact ⟨fun _ => rfl, fun _ => ⟨()⟩⟩

set_option maxHeartbeats 1600000 in
-- Identify the reindexed witness with its finite entry choice.
/-- The branch is admissible exactly when the native role emits a list. -/
theorem emitted_iff_witness :
    (emitted B order X choice v older new).isSome = true ↔ Nonempty (W).Choice := by
  rw [emitted_eq_indices B order X choice v older new (splitPlaced X v before)
    (splitPlaced_child X v before)]
  simp only [Option.isSome_map]
  exact (choices_of_indices (f ∘ Sum.inr) idx).symm

private theorem indexed_counts {L M : Type} [Fintype M] {u : ℕ}
    (ord : L ⊕ M ≃ Fin hist) (scalar : M → K) (ids : Option (Fin u → M))
    (w : (entryWitness scalar ids).Choice) (label : L ⊕ M) :
    ((ids.map List.ofFn |>.map (List.map (fun e => ord (.inr e)))).getD []).count (ord label) =
      Sum.elim (fun _ => 0) ((entryWitness scalar ids).exponents w) label := by
  cases ids with
  | none => exact w.elim
  | some labels => exact count_right ord labels label

set_option maxHeartbeats 1800000 in
-- Compare the reindexed exponent with the count in the selected label list.
/-- Histogram multiplicity of every global parameter equals the exponent of the
scheduled refresh witness, including the zero exponents on shrinking parameters. -/
theorem emitted_count (w : (W).Choice) (label : B.Entry) :
    ((emitted B order X choice v older new).getD []).count (order label) =
      (MonomialWitness.right f W).exponents w label := by
  rw [emitted_eq_indices B order X choice v older new (splitPlaced X v before)
    (splitPlaced_child X v before)]
  change (((idx).map List.ofFn |>.map (List.map (fun e => order (.inr e)))).getD []).count
    (order label) = Sum.elim (fun _ => 0) ((entryWitness (f ∘ Sum.inr) idx).exponents w) label
  exact indexed_counts order (f ∘ Sum.inr) idx w label

local notation "reader" => LocalHistory.originReader B f hf
  (VPVNP.CompressorRecords.PassOrigin.refresh X) choice

/-- The scheduled term reader has a kernel witness exactly on the accepted
branch, for every physical specialization of the common equations. -/
theorem origin_emitted_iff :
    (emitted B order X choice v older new).isSome = true ↔
      Nonempty ((reader).witness (promotedSites v) before new).Choice :=
  emitted_iff_witness B order X choice v new before f hf

/-- Per-bin effect in the exact exponent ABI of the selected term reader. -/
theorem origin_emitted_count (w : ((reader).witness (promotedSites v) before new).Choice)
    (label : B.Entry) :
    ((emitted B order X choice v older new).getD []).count (order label) =
      ((reader).witness (promotedSites v) before new).exponents w label :=
  emitted_count B order X choice v new before f hf w label

end CompressorRecords.PortRefresh.TraversalPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryKernelSpec
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Private words and global exponents of the two scheduled kernel readers -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif CompressorRecords NetworkKernel
open Compression.DegreeRefresh Compression.Refresh PairSimulation LocalHistory PortRefresh RefreshMapOperands
open ShrinkMap
open PortRefresh.TraversalPlan
open scoped Classical Fin.CommRing
noncomputable section

private theorem fixedEmission {X L : Type} {hist : ℕ} (order : L ≃ Fin hist)
    (enc : X → Bits.Word) (exps : X → L → ℕ) (em : Option (List (Fin hist)))
    (present : em.isSome = true ↔ Nonempty X) (empty : ∀ x, enc x = [])
    (counts : ∀ x l, (em.getD []).count (order l) = exps x l) :
    KernelSpec order enc exps (fun bits => (em.map (List.map (tally ∘ Fin.val))).bind fun ls => some (ls,bits)) := by
  refine ⟨fun _ => em.getD [],counts,?_⟩
  intro bits labels tail
  cases em with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨x,_⟩; exact Bool.noConfusion (present.mpr ⟨x⟩)
  | some ls =>
    obtain ⟨x⟩ := present.mp rfl
    simp only [Option.map_some,Option.bind_some,Option.some.injEq,Prod.mk.injEq,empty,List.nil_append,Option.getD_some]
    exact ⟨fun ⟨names,word⟩ => ⟨x,word,names.symm⟩,fun ⟨_,word,names⟩ => ⟨names.symm,word⟩⟩

set_option allowUnsafeReducibility true in
attribute [local reducible] PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
attribute [local irreducible] ShrinkEnergy.chosenLayout
set_option quotPrecheck false in
local notation "scheduled" => (shrinkPassReaders B f hf i rfl z.state).termParsers z.choice

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryRefreshKernelSpec
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Global exponents of the selected refresh reader -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression Compression.Refresh Compression.DegreeRefresh
open CompressorRecords NetworkKernel PairSimulation LocalHistory PortRefresh RefreshMapOperands PortRefresh.TraversalPlan
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (fixedEmission)
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist g : ℕ} (order : B.Entry ≃ Fin hist) (f : B.Entry → R) (hf : B.IsSolution f)

local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1800000 in
theorem refresh_kernel_spec (Z : State S.portExponent (S.portExponent+g))
    (choice : DyadicRefreshChoice (a₀:=S.degreeExponent 0) (g:=g) Z S.graph hE hC B.refresh)
    (port : (Z.Base × BitWord g) × Fin (2^S.portExponent))
    (old : Placed (TraversalPlan.place (S:=S) Z) Z.network.Half (promotedSites port))
    (new : (dyadicRefreshNext Z S.graph hE hC B.refresh S.port_order S.degree_bounds.2 choice).network.Half
      (promotedSites port)) (run : Option (List Tally))
    (checked : run = (TraversalPlan.emitted B order Z choice port (old _ (TraversalPlan.old_place (S:=S) Z port)) new).map (List.map (tally ∘ Fin.val))) :
    KernelSpec order ((originReader B f hf (PassOrigin.refresh Z) choice).read (promotedSites port) old new).encode
      ((originReader B f hf (PassOrigin.refresh Z) choice).witness (promotedSites port) old new).exponents
      (fun bits => run.bind fun labels => some (labels,bits)) := by
  subst run
  exact fixedEmission order _ _ _ (TraversalPlan.origin_emitted_iff B order Z choice port new old f hf)
    (TraversalPlan.origin_kernelBits B f hf Z choice port old new)
    (TraversalPlan.origin_emitted_count B order Z choice port new old f hf)

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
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
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryKernelLevel
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Typed operands of a chronological kernel call -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif CompressorRecords NetworkKernel
open Compression.DegreeRefresh Compression.Refresh PairSimulation LocalHistory NodeArguments TraversalRows
open PortRefresh RefreshMapOperands ShrinkBlockInputs ShrinkMap TreeDecode
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkPreimages (next_number)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.TraversalPlan (ofFn_unique)
open PortRefresh.TraversalPlan
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
    {hist : ℕ} (order : B.Entry ≃ Fin hist) (f : B.Entry → R) (hf : B.IsSolution f)

variable {g : ℕ} (w : ℕ) (point : ℕ → HistorySite)
set_option allowUnsafeReducibility true in
attribute [local reducible] PackingData.shrinkTermLayout
set_option allowUnsafeReducibility true in
attribute [local irreducible] ShrinkEnergy.chosenLayout

local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)

set_option maxHeartbeats 1200000 in
theorem refresh_level_spec_oai (X : State S.portExponent (S.portExponent+g))
    (c : DyadicRefreshChoice (a₀:=S.degreeExponent 0) X S.graph hE hC B.refresh)
    (tape : List Bool) (run : RefreshQuery → Option (List Tally))
    (checked : ∀ p old new, run (point (NewSlots.sites X.baseIndex (bitWordFinEquiv g) p).val,
        packed X (oldSite X p) old,
        packed (dyadicRefreshNext X S.graph hE hC B.refresh S.port_order S.degree_bounds.2 c) (promotedSites p) new) =
        (TraversalPlan.emitted B order X c p old new).map (List.map (tally ∘ Fin.val))) :
    LevelKernelSpec order f hf (RefreshPlacement.selectedLevel B f hf X c tape) w point (refreshKernel run) := by
  intro u old new o bank packet row
  rcases u with ⟨⟨v,p⟩,lane⟩
  let port := ((v,lane),p)
  let one : {u // promotedSites port = place X u} := ⟨oldSite X port,old_place X port⟩
  have unique (j : {u // promotedSites port = place X u}) : j = one :=
    Subtype.ext ((place X).injective (j.property.symm.trans one.property))
  have packets : bank.2 = [packed X (oldSite X port) (old _ one.property)] :=
    ofFn_unique o one unique (fun j => packed X j.val (old j.val j.prop))
  let a := packed X (oldSite X port) (old _ one.property)
  let result := run (point row,a,packet)
  have hit := checked port (old _ one.property) new
  have spec := refresh_kernel_spec order f hf X c port old new result hit
  change KernelSpec _ _ _ (fun bits => (run (point row,bank.2.headD [],packet)).bind fun ls => some (ls,bits))
  rw [packets]
  exact spec

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.NativeGrid.refresh_level_spec_oai := @OAI.Computability.MultitapeWeakETH.NativeGrid.refresh_level_spec_oai
