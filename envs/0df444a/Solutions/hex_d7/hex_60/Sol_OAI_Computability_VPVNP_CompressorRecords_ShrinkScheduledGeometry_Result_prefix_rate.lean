-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledGeometry.Result.prefix_rate
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:05:34.370858+00:00
-- url     : https://prove2.me/submissions/346c2f56-dc4b-4927-bd81-4dec9b713d3a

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
import Definitions.hex_e8.hex_7d.Def_OAIQ684E022

section
-- module Solutions.OAIQ684.VPVNP_RAMBuckets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Partitioning RAM calls by cumulative cost

In Lemma 10.1 of *VP and VNP differ over every field*, the site of a call is
determined by its starting cost. A call costs one plus its number of external
probes. The construction below preserves the full sequence of calls, so calls
with identical costs but different nondeterministic choices remain distinct.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMBuckets

variable {Call : Type*}

theorem cost_eq_length_add_probes (probes : Call → ℕ) (xs : List Call) :
    cost probes xs = xs.length + probeCount probes xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [cost, ih, List.length_cons, probeCount]; omega

end RAMBuckets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_RAMFinite
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite path counts for burst RAMs

The fuel bound makes the event history of an individual call finite. The
charge for starting a call also bounds the number of calls in an accepting
execution. These two bounds suffice even when the set of private machine
configurations is infinite. Fixing all shared bits leaves an independent
choice of a valid report list at each site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace BurstRAM

variable {w : ℕ} {C : Type*}

/-- Every locally replayed call obeys its own instruction bound. -/
theorem localSegment_event_bound {P : Program w C} {fuel s rs}
    (h : LocalSegment P fuel s rs) : ∀ r ∈ rs, r.events.length < fuel := by
  induction rs generalizing s with
  | nil => simp
  | cons a rs ih =>
    cases s with
    | none => contradiction
    | some s =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact h.1.length_lt
      · exact ih h.2 _ hmem

end BurstRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRowRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing a compressor worker row from a live level header

A recipe is a finite straight-line word program. It may read a public word,
the current level pointer carried in persistent state, or external memory
through any computed address. Its assignments finish before it writes the
destination row, so its values describe the input memory even when a row
overlaps cells used to compute it. Two additional registers hold the output
cursor and the constant one.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RowRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {r k g w : ℕ}

private theorem storeCode_length (fs : List (Fin r)) :
    (fs.flatMap (storeCode (k := k))).length = 2*fs.length := by
  induction fs with
  | nil => rfl
  | cons x xs ih => simp [storeCode, ih, Nat.mul_succ]

theorem code_length (R : Recipe r k g) : R.code.length = R.lines.length + 2*(g+3)+4 := by
  simp only [Recipe.code, List.length_append, List.length_map, storeCode_length, fields_length,
    List.length_cons, List.length_nil]
  omega

end CompressorRecords.RowRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorOrdinalProgress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guard progress and work of a native packet

An ordered list of successful cursor returns determines the guard
progress needed to replay that packet in the online dispatcher. The
same report list also determines its calls-plus-probes charge.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM
open scoped Fin.CommRing

variable {w : ℕ}

theorem packet_cost (rs : List (Report w)) :
    RAMBuckets.cost Report.probes rs = rs.length+countProbes (eventLog rs) := by
  rw [RAMBuckets.cost_eq_length_add_probes]
  congr 1
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change r.probes + RAMBuckets.probeCount Report.probes rs = countProbes (r.events ++ eventLog rs)
    rw [ih]
    rw [Greedy.probes_append]; rfl

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTermScores
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two layout counters on the stored motif terms

The dense term row has its repetition count at offset one and its vector of payload
coordinates starting at offset two. One pass visits all motif rows for a fixed role
and layout. Its native worker computes the supply width, including the selector bits.
Eight such passes are preceded by a two-cell clear and followed by one comparison
that writes the common layout into its level's cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermScores

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem execute_clear (L : Tables w) (m : Memory w) :
    let M := clearMachine L
    execute M.program 7 (M.program.start 0) m [] = some (clearReport L) := rfl

theorem execute_compare (L : Tables w) (m : Memory w) :
    let M := compareMachine L
    execute M.program 10 (M.program.start 0) m [] = some (compareReport L m) := by
  let M := compareMachine L
  let c := (((M.program.start 0).put 1 0 L.scoreBase).put 2 1 (m L.scoreBase.val)).put 3 2 1
  let d := (c.put 4 0 (L.scoreBase+1)).put 5 3 (m (L.scoreBase+1).val)
  let pc := if m (L.scoreBase+1).val < m L.scoreBase.val then (6 : Fin 11) else 7
  change (execute M.program 4 { d with pc := pc } m []
    |>.map (Report.prepend .tick) |>.map (Report.prepend (.read (L.scoreBase+1) (m (L.scoreBase+1).val)))
    |>.map (Report.prepend .tick) |>.map (Report.prepend .tick)
    |>.map (Report.prepend (.read L.scoreBase (m L.scoreBase.val))) |>.map (Report.prepend .tick)) = _
  by_cases h : m (L.scoreBase+1).val < m L.scoreBase.val <;>
    simp only [pc, h, ↓reduceIte, compareReport, bit] <;> rfl

theorem compare_report_cost (L : Tables w) (m : Memory w) :
    let r := compareReport L m
    r.events.length = 9 ∧ r.probes = 3 ∧ choiceBits r.events = [] := ⟨rfl, rfl, rfl⟩

end CompressorRecords.TermScores

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotPhaseCosts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Costs of the physical slot and slice passes of Appendix E

A pass is charged for every worker call and external probe, including visits to
empty records. The site count multiplies constants determined by the degree and
the subdivision template. Field widths affect the values stored in words, while
the directory allocations count fields and candidate intersections.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseCosts

open BurstRAM Compression

variable {w : ℕ}

/-- Each report in a successful native segment obeys the segment worker cap. -/
theorem run_cap {C : Type*} {P : BurstRAM.Program w C} {fuel st mem bs rs}
    (hr : runSegment P fuel st mem bs = some rs) : ∀ r ∈ rs, r.events.length + 1 ≤ fuel :=
  fun r h ↦ localSegment_event_bound ((runSegment_iff ..).mp hr).1 r h

end CompressorRecords.PhaseCosts

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPortRankRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed-degree rank worker indexed by the old outgoing port

The burst call loads the port's classified owner, its key, and its owner's
count. It scans a fixed number of cells in the owner's key row. A saturating
countdown masks the unused tail of a thick row, so the initial contents of the
tail cells are immaterial. The resulting rank is written at the old port's
absolute address, and the returned cursor advances to the next port.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRankRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem visit_length (cap : ℕ) : (visit cap).length = 19 + 9*cap := by
  have h (n : ℕ) : (walk n).length = 9*n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [walk, step, ih]; omega
  simp [visit, setup, finish, h]; omega

end CompressorRecords.PortRankRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsChosenGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shrinking geometry after an admitted native term stream

The term pass writes each CD motif's grid row, repetition count and eight payload
widths. Its post-memory goes directly into the comparison, chosen placement,
absolute role scan, and bounded preimage builder. All previously written term rows
remain accessible at their original motif ordinals throughout.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ChosenGeometry

open Compression BurstRAM ShrinkMotif SelectedArena
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable (dense term stride selectors : Word w) (p₀ : Fin 14 → Word w) (T : IncidenceDirectory w)
variable (cap : ℕ) (s : SelectedScore.Selection B X) (before : Memory w) (terms : List (Report w))

theorem Run.charge (r : Construction w) (h : Run B X term stride selectors p₀ T s before terms r) :
    RAMBuckets.cost Report.probes r.reports = (40*motifs X+7) + 9*positions X + 11*DemandRAM.oldCount X +
      (2*ShrinkPreimages.newCount X+5*ShrinkPreimages.oldCount X) := by
  simp only [Construction.reports,SelectedStage.Passes.all,RAMBuckets.cost_append]
  rw [RAMBuckets.cost_eq_length_add_probes _ r.placed.scores,h.scores,h.scoreProbes,h.placementCost,h.roleCost,
    ← RAMBuckets.cost_append,h.geometry.raw.cost]
  omega

end CompressorRecords.ChosenGeometry

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkGreedy
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing the shrinking placement directory from the old incidence table

The tag extraction visits the old outgoing slots and initializes the zero
operand. A color scan and an offset scan then fill their disjoint fresh
directories. The full old displacement word remains available to the
placement worker, while the offset worker sees only the projected tag.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.GreedyArena

open BurstRAM Compression Greedy
open scoped Fin.CommRing

variable {w a g : ℕ}


namespace Run

variable {X : ShrinkingState a g} {T : IncidenceDirectory w} {origin : ℕ} {m : Memory w} (r : Run X T origin m)

theorem reports_length : r.reports.length = Fintype.card X.Base * (2 ^ a + 4) + 1 := by
  simp only [reports, List.length_append, r.projection.calls, r.color.prepLength, r.color.readLength,
    r.offsets.prepLength, r.offsets.readLength]
  ring

private theorem readCost {N width degree : ℕ} {L : WalkLayout w N width} {V A : Type*} {U : PortTables w}
    {G : SlotGraph V degree} {order : V ≃ Fin N} {rows : OperandRows degree} {arity tests : ℕ}
    {src : Memory w} {encode : A → Word w} {f : V → A} (P : Assignment L U G order rows arity tests src encode f) :
    RAMBuckets.cost Report.probes P.reads = N * (4 + 2 * arity * tests * tests) := by
  have h (rs : List (Report w)) (hw : ∀ r ∈ rs, r.probes = 3 + 2 * arity * tests * tests) :
      RAMBuckets.cost Report.probes rs = rs.length * (4 + 2 * arity * tests * tests) := by
    induction rs with
    | nil => simp [RAMBuckets.cost]
    | cons r rs ih =>
      rw [RAMBuckets.cost, hw r List.mem_cons_self, ih (fun s hs => hw s (List.mem_cons_of_mem _ hs))]
      simp only [List.length_cons, Nat.succ_mul]
      omega
  rw [h _ (fun z hz => (P.readWork z hz).2), P.readLength]

/-- Total native calls plus probes depend linearly on the number of base
vertices for each of the fixed degrees used by the compressor. -/
theorem reports_cost :
    let d := 2 ^ a
    let t := WalkLayout.tagCount d
    RAMBuckets.cost Report.probes r.reports =
      2 + Fintype.card X.Base * (16 + 7*d + 8*d^2 + 5*t + 8*t^2) := by
  simp only [reports, RAMBuckets.cost_append, r.projection.cost, r.color.prepCost, readCost,
    r.offsets.prepCost, colorOperandRows, tagOperandRows, List.length_map, incidences_length,
    tagTests_length, WalkLayout.tagCount]
  ring

end Run

end CompressorRecords.GreedyArena

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkInput
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical input to term selection at a shrinking level

Starting from the old incidence directory, run the two greedy assignments, a
preliminary layout, arc classification and ranking, width sorting, and both
prefix constructions. The preliminary layout places thin sites at their bundle
source. The thick-wire and CD assignments computed before term selection
depend only on the two thickness flags, the old slot, and the assigned bundle.

The report lists in the execution begin with the memory produced by their
predecessors. All counters needed by the list pass are explicitly cleared.
The original directory, the greedy colors and offsets, and the preliminary
placement records remain readable alongside the sorted AB and CD inputs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression PrimedStackRAM BundleKeys ShrinkRankSpace

variable {w a g : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "N" => Fintype.card X.Base
local notation "S" => N*2^(packingLaneBits a g)
local notation "A" => S*2^a

local notation "Z" => plan X start

namespace Run

variable {X T start} {m : Memory w} (r : Run X T start m)

/-- The exact deterministic pre-selection cost. All factors multiplying the
site, bundle and port counts depend only on the degree. -/
theorem reports_cost :
    let d := 2^a
    let t := Greedy.WalkLayout.tagCount d
    RAMBuckets.cost Report.probes r.reports =
      2+N*(16+7*d+8*d^2+5*t+8*t^2) + 9*S + 4*(Z).B + ((Z).Q+33)*A + 4*((Z).B*(Z).Q) := by
  intro d t
  have hg := r.greedy.reports_cost
  have hs := r.siteWork.cost
  have hz := r.ranking.clearCharge
  have hr := r.ranking.ranked.cost
  have hw := r.widths.cost
  change RAMBuckets.cost Report.probes r.greedy.reports = 2+N*(16+7*d+8*d^2+5*t+8*t^2) at hg
  change RAMBuckets.cost Report.probes r.sites = 9*S at hs
  change RAMBuckets.cost Report.probes r.classify + RAMBuckets.cost Report.probes r.append +
    RAMBuckets.cost Report.probes r.gather + RAMBuckets.cost Report.probes r.rank = ((Z).Q+23)*A at hr
  change RAMBuckets.cost Report.probes r.scatter + RAMBuckets.cost Report.probes r.thickPrefixes +
    RAMBuckets.cost Report.probes r.cdPrefixes + RAMBuckets.cost Report.probes r.abPieces =
    10*A+4*((Z).B*(Z).Q) at hw
  simp only [reports,RAMBuckets.cost_append]
  rw [Nat.add_mul] at hr ⊢
  change RAMBuckets.cost Report.probes r.clear = 4*(Z).B at hz
  omega

end Run

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledGreedyRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform traffic of the shrinking assignment and level publishers

The greedy run contains all six native projection, preparation and read visits.
At each substep two scalar rows and one array-head row are published.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open Compression BurstRAM Greedy Greedy.WalkLayout
open PhaseRecipe DescriptorSpace

variable {w : ℕ}

private theorem assignmentCap {V A : Type*} {N d width arity tests : ℕ}
    {L : WalkLayout w N width} {T : PortTables w} {G : SlotGraph V d}
    {order : V ≃ Fin N} {rows : OperandRows d} {src : Memory w} {encode : A → Word w} {f : V → A}
    (h : GreedyArena.Assignment L T G order rows arity tests src encode f) :
    ∀ r ∈ h.prep++h.reads, r.events.length+1 ≤ CatalogRates.greedyCap rows.length width arity
      tests := by
  intro r hr
  rcases List.mem_append.mp hr with hp|hq
  · apply le_trans _ (le_max_left ..)
    have := (h.prepWork r hp).1; omega
  · rw [(h.readWork r hq).1]
    exact le_trans (by omega) (le_max_right ..)

/-- The six fixed rows in `GreedyLevelPlan.visits` run on the incoming state.
Projection, both relocated preparers, and both readers have degree-only clocks. -/
theorem greedyProgram {a g : ℕ} (X : GreedyArena.ShrinkingState a g)
    (T : IncidenceDirectory w) (origin : ℕ) (m : Memory w) (r : GreedyArena.Run X T origin m) :
    r.reports.length = Fintype.card X.Base*(2^a+4)+1 ∧
      RAMBuckets.cost Report.probes r.reports ≤ X.positions*greedyRate (2^a) ∧
      ∀ rep ∈ r.reports, rep.events.length+1 ≤ max 14 (CatalogRates.greedyShrinkCap (2^a)) := by
  have hc := r.reports_cost
  let d := 2^a
  let K := 16+7*d+8*d^2+5*tagCount d+8*(tagCount d)^2
  have hn : Fintype.card X.Base ≤ X.positions := by
    rw [State.positions,Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hc' : RAMBuckets.cost Report.probes r.reports = 2+Fintype.card X.Base*K := hc
  refine ⟨r.reports_length,?_,?_⟩
  · rw [hc',show greedyRate (2^a) = 2+K from by dsimp [greedyRate,K,d]; ring]
    exact (Nat.add_le_add (by have := X.positions_pos; omega : 2 ≤ X.positions*2)
      (Nat.mul_le_mul_right K hn)).trans_eq (Nat.mul_add ..).symm
  · intro rep hr
    have color := assignmentCap r.color rep
    have off := assignmentCap r.offsets rep
    have csz : (colorOperandRows (2^a)).length = 2*2^a := by simp [colorOperandRows]
    have tsz : (tagOperandRows (2^a)).length = tagCount (2^a) := by simp [tagOperandRows,tagCount]
    rw [csz] at color; rw [tsz] at off
    simp only [GreedyArena.Run.reports,List.mem_append] at hr
    rcases hr with (((hp|cp)|cr)|tp)|tr
    · apply le_trans _ (le_max_left ..)
      have := (r.projection.work rep hp).1; omega
    · exact (color (List.mem_append_left _ cp)).trans ((le_max_left ..).trans (le_max_right ..))
    · exact (color (List.mem_append_right _ cr)).trans ((le_max_left ..).trans (le_max_right ..))
    · exact (off (List.mem_append_left _ tp)).trans ((le_max_right ..).trans (le_max_right ..))
    · exact (off (List.mem_append_right _ tr)).trans ((le_max_right ..).trans (le_max_right ..))

private theorem publisherCounts {g : ℕ} (R : FormulaRow g) (p : Fin 5 → Word w)
    (s : Word w) (m : Memory w) :
    let r := R.recipe.report p s m
    execute (R.recipe.table.instantiate w p).program (publisherCap R)
      ((R.recipe.table.instantiate w p).program.start s) m [] = some r ∧
    1+r.probes = publisherRate R ∧ r.events.length+1 = publisherCap R := by
  intro r
  obtain ⟨hl,hp,_⟩ := RowRecipe.report_cost R.recipe p s m
  refine ⟨RowRecipe.execute_row R.recipe p s m [] _ (Nat.lt_succ_self _),?_,?_⟩
  · change 1+(R.recipe.report p s m).probes = _
    rw [hp]; unfold publisherRate; omega
  · change (R.recipe.report p s m).events.length+1 = _
    rw [hl,publisherCap,RowRecipe.code_length]

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCompleteShrinkRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform traffic of a complete admitted shrinking branch

The source trace includes the relocated greedy program, all dense rank and width
scans, the admitted motif calls, chosen scores, roles and preimages, and the
physical surviving-width and slot outputs. The coefficients precede the state
and its term choices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledRates

open BurstRAM Compression Compression.PackingData Compression.ShrinkMotif
open PhaseCosts ShrinkBranch

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (packed_le)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (motif_le)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (selected_motifs)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (positions_eq)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a b g w : ℕ} {δ : ℝ} (X : State a (packingLaneBits a g))
variable (ready : Ready (2 ^ a) (Shrink.colors a) (2 ^ b) δ)
variable (T : IncidenceDirectory w) (start : ℕ) (stride selectors : Word w) (cap : ℕ)

private theorem scoreAxesCap (L : TermScores.Tables w) (n : ℕ) (as : List (TermScores.Axis w))
    (m : Memory w) (rs : List (Report w)) (h : TermScores.runAxes L n as m = some rs) :
    ∀ r ∈ rs, r.events.length+1 ≤ 27 := by
  induction as generalizing m rs with
  | nil =>
    have e : [] = rs := Option.some.inj h
    simp [← e]
  | cons a as ih =>
    simp only [TermScores.runAxes,Bind.bind] at h
    cases h₁ : runSegment (TermScores.workerMachine L a).program 27 (some 0) m
      (List.replicate n []) with
    | none => simp [h₁] at h
    | some first =>
      cases h₂ : TermScores.runAxes L n as (after m (eventLog first)) with
      | none => simp [h₁,h₂] at h
      | some last =>
        have e : first++last = rs := by simpa [h₁,h₂] using h
        subst rs
        intro r hr
        exact (List.mem_append.mp hr).elim (run_cap h₁ r) (ih _ _ h₂ r)

private theorem scoreCap (L : TermScores.Tables w) (n : ℕ) (as : List (TermScores.Axis w))
    (m : Memory w) (rs : List (Report w)) (h : TermScores.run L n as m = some rs) :
    ∀ r ∈ rs, r.events.length+1 ≤ 27 := by
  simp only [TermScores.run,TermScores.execute_clear,Bind.bind,Option.bind_some] at h
  let m₁ := after m (TermScores.clearReport L).events
  cases hs : TermScores.runAxes L n as m₁ with
  | none => rw [hs] at h; contradiction
  | some rows =>
    let m₂ := after m₁ (eventLog rows)
    rw [hs] at h
    simp only [Option.bind_some,TermScores.execute_compare, pure, Option.some.injEq] at h
    subst rs
    intro rep hr
    simp only [List.mem_cons,List.mem_append,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl|hh|rfl
    · exact (by decide : 6+1 ≤ 27)
    · exact scoreAxesCap L n as m₁ rows hs rep hh
    · rw [(TermScores.compare_report_cost L m₂).1]; decide

private theorem inputClock {m : Memory w} (p : ShrinkInput.Run X T start m) (cap : ℕ) :
    ∀ r ∈ p.reports, r.events.length+1 ≤ completeCap a cap := by
  classical
  have fixed : 66 ≤ completeCap a cap :=
    ((le_max_left ..).trans (le_max_left ..)).trans (le_max_left ..)
  have rank : 20+9*ShrinkRankSpace.cap a ≤ completeCap a cap :=
    ((le_max_right ..).trans (le_max_left ..)).trans (le_max_left ..)
  have greedy : max 14 (CatalogRates.greedyShrinkCap (2^a)) ≤ completeCap a cap :=
    max_le ((by decide : 14 ≤ 66).trans fixed) ((le_max_right ..).trans (le_max_left ..))
  intro r hr
  simp only [ShrinkInput.Run.reports,List.mem_append] at hr
  rcases hr with (((((((((g|p₀)|cl)|cf)|ap)|ga)|rk)|sc)|th)|cd)|ab
  · exact ((greedyProgram X T start m p.greedy).2.2 r g).trans greedy
  · exact (run_cap p.positions r p₀).trans ((by decide : 65 ≤ 66).trans fixed)
  · exact (run_cap p.ranking.clear r cl).trans ((by decide : 8 ≤ 66).trans fixed)
  · exact (run_cap p.ranking.ranked.classify r cf).trans ((by decide : 66 ≤ 66).trans fixed)
  · exact (run_cap p.ranking.ranked.append r ap).trans ((by decide : 23 ≤ 66).trans fixed)
  · exact (run_cap p.ranking.ranked.gather r ga).trans ((by decide : 29 ≤ 66).trans fixed)
  · rw [(p.ranking.ranked.rank.calls r rk).2,PortRankRAM.visit_length]
    exact (by omega : 19+9*ShrinkRankSpace.cap a+1 ≤ 20+9*ShrinkRankSpace.cap a).trans rank
  · exact (run_cap p.widths.scatter r sc).trans ((by decide : 19 ≤ 66).trans fixed)
  · exact (run_cap p.widths.prefixes.thick.executed r th).trans ((by decide : 25 ≤ 66).trans fixed)
  · exact (run_cap p.widths.prefixes.motif.executed r cd).trans ((by decide : 25 ≤ 66).trans fixed)
  · exact (run_cap p.widths.ab r ab).trans ((by decide : 30 ≤ 66).trans fixed)

local notation "term" => ShrinkInput.termHead (w := w) X start

/-- Charge and instruction clock of the real pre-slice execution. The
coefficient depends on the transition degree and the finite term block. -/
theorem selectedReports {m : Memory w} {p : Prefix X T start cap m} {s : SelectedScore.Selection B X}
    (selected : Selected B X T start stride selectors cap m p s) :
    RAMBuckets.cost Report.probes (p.reports++selected.reports) ≤ X.positions*selectedRate B a ∧
      ∀ rep ∈ p.reports++selected.reports, rep.events.length+1 ≤ completeCap a cap := by
  classical
  let d := 2^a
  let Q := ShrinkRankSpace.cap a
  let N := Fintype.card X.Base
  let V := X.positions
  let P := ShrinkPreimages.newCount X
  let D := P*d
  let A := V*d
  let Tm := TermRecordScan.probesPerRow B.shrink 2 8
  let t := Greedy.WalkLayout.tagCount d
  let G := 16+7*d+8*d^2+5*t+8*t^2
  have hN : N ≤ V := by
    change Fintype.card X.Base ≤ X.positions
    rw [← positions_eq X]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hP : P ≤ V := packed_le X
  have hD : D ≤ V*d := Nat.mul_le_mul_right _ hP
  have hM : ShrinkOutput.motifCount X ≤ V*(d*Q) := motif_le X
  have pre := p.input.reports_cost
  change RAMBuckets.cost Report.probes p.input.reports =
    2+N*G+9*ShrinkPreimages.oldCount X+4*D+(Q+33)*(ShrinkPreimages.oldCount X*d)+4*(ShrinkOutput.motifCount X) at pre
  rw [show ShrinkPreimages.oldCount X = V from positions_eq X] at pre
  have abs : RAMBuckets.cost Report.probes p.absolute = 5*A := by
    rw [p.absoluteRun.charge]; change 5*(ShrinkPreimages.oldCount X*d) = 5*A
    rw [show ShrinkPreimages.oldCount X = V from positions_eq X]
  have gather : RAMBuckets.cost Report.probes p.gather = 5*(ShrinkOutput.motifCount X) := by
    rw [SourceOnline.packet_cost,p.gatherRun.count,p.gatherRun.probes]; change (ShrinkOutput.motifCount X)+4*(ShrinkOutput.motifCount X) = 5*(ShrinkOutput.motifCount X); ring
  have terms : RAMBuckets.cost Report.probes selected.terms ≤ (ShrinkOutput.motifCount X)*(1+Tm) := by
    have n : ShrinkTermInputs.motifCount X = ShrinkOutput.motifCount X := selected_motifs X
    have small := selected.termRun.probes
    rw [n] at small
    rw [SourceOnline.packet_cost,selected.termRun.count,n,Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add_left small _
  have geometry := ChosenGeometry.Run.charge B X term stride selectors _ T s _ _
    selected.geometry selected.postTerm
  change RAMBuckets.cost Report.probes selected.geometry.reports =
    (40*SelectedArena.motifs X+7)+9*SelectedArena.positions X+11*DemandRAM.oldCount X+
      (2*P+5*ShrinkPreimages.oldCount X) at geometry
  rw [selected_motifs X,show SelectedArena.positions X = V from positions_eq X,
    show DemandRAM.oldCount X = A from congrArg (·*d) (positions_eq X),
    show ShrinkPreimages.oldCount X = V from positions_eq X] at geometry
  have eqRate : selectedRate B a = G+2+32+(Q+53)*d+(50+Tm)*(d*Q) := by
    dsimp only [selectedRate,greedyRate,G,d,Q,Tm,t] <;> ring
  constructor
  · simp only [Prefix.reports,Selected.reports,RAMBuckets.cost_append]
    rw [pre,abs,gather,geometry,eqRate]
    change _ ≤ V*_
    dsimp only [A] at *
    linarith only [terms,hD,hP,Nat.mul_le_mul_right G hN,X.positions_pos,
      Nat.mul_le_mul_right (50+Tm) hM]
  · have fixed : 66 ≤ completeCap a cap :=
      ((le_max_left ..).trans (le_max_left ..)).trans (le_max_left ..)
    have cap' : cap ≤ completeCap a cap := (le_max_right ..).trans (le_max_right ..)
    intro rep hr
    simp only [Prefix.reports,Selected.reports,
      ChosenGeometry.Construction.reports,SelectedStage.Passes.all,List.mem_append] at hr
    rcases hr with ((ip|ia)|ig)|(it|((hs|hp)|hd)|hc|hf)
    · exact inputClock X T start p.input cap rep ip
    · exact (run_cap p.absoluteRun.native rep ia).trans ((by decide : 25 ≤ 66).trans fixed)
    · exact (run_cap p.gatherRun.run rep ig).trans cap'
    · exact (run_cap selected.termRun.run rep it).trans cap'
    · exact (scoreCap _ _ _ _ _ selected.postTerm.placed.scores rep hs).trans
        ((by decide : 27 ≤ 66).trans fixed)
    · exact (run_cap selected.postTerm.placed.positions rep hp).trans
        ((by decide : 65 ≤ 66).trans fixed)
    · exact (run_cap selected.postTerm.placed.roles rep hd).trans
        ((by decide : 65 ≤ 66).trans fixed)
    · exact (run_cap selected.postTerm.geometry.raw.clear rep hc).trans
        ((by decide : 8 ≤ 66).trans fixed)
    · exact (run_cap selected.postTerm.geometry.raw.collect rep hf).trans
        ((by decide : 23 ≤ 66).trans fixed)

end CompressorRecords.ScheduledRates

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorPublishedHeadWindows
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Installing consecutive header writes at their block ordinals

The emitted source reports determine both the frame at every intermediate
visit and the physical branch tapes. The global fixed catalog supplies a
uniform clock for the six-instruction publishers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PublishedHeads

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe SourceTransport Schedule
open scoped Fin.CommRing


variable {w N : ℕ}

theorem chronological_tapes {A : Script} (m : Memory w)
    (ps : List (SourceWalk.Packet (SourceOnline.Visit A w) w)) (chron : SourceWalk.Chronological SourceOnline.Visit.Runs m ps) :
    ps.flatMap (fun p ↦ p.stage.choices) = branchPaths (ps.flatMap SourceWalk.Packet.reports) := by
  induction ps generalizing m with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨rfl,run,tail⟩ := chron
    rw [List.flatMap_cons,List.flatMap_cons,branchPaths,List.map_append,ih _ tail]
    exact congrArg (· ++ _) ((runSegment_iff ..).mp run).2.2.symm

end CompressorRecords.PublishedHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentCosts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Linear cost of the shrinking resident-directory phases -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentLayout

open Compression Compression.PackingData PairSimulation.LocalHistory

variable {a g : ℕ} (X : State a (packingLaneBits a g))

theorem motif_le_slots :
    (shrinkMotifOrder X).length ≤ ShrinkPreimages.oldCount X * 2^a := by
  let d := 2^a
  let c := Shrink.colors a
  have hQ : pieceCount d c ≤ ShrinkPreimages.capacity a := by
    change 3*(2^c*d)/4 ≤ 2^c*d
    omega
  have count := Fintype.card_congr (ShrinkMotifOrder.stateNumber X)
  rw [Fintype.card_fin] at count
  change Fintype.card X.packingData.Motif ≤ _
  rw [count,ShrinkPreimages.oldCount_eq]
  exact (Nat.mul_le_mul_left (ShrinkPreimages.newCount X*d) hQ).trans_eq (by dsimp only [d]; ac_rfl)

end CompressorRecords.ShrinkResidentLayout

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGeometryCharge
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calls and probes of installed selected shrinking geometry -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BlockPlanner BurstRAM Schedule

theorem groupCost_le {w : ℕ} (A : Script) (ps : List (SourceOnline.Packet A w)) (units dataRate rowRate : ℕ)
    (data : RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) ≤ units*dataRate)
    (rows : ps.length ≤ units*rowRate) : groupCost A ps ≤ units*groupRate A dataRate rowRate := by
  rw [groupRate,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ data) (Nat.mul_le_mul_right _ rows)

end CompressorRecords.ScheduledTrace

namespace CompressorRecords.SelectedTailPackets

open BurstRAM Compression BlockPlanner DescriptorSpace Schedule ScheduledTrace
open scoped Fin.CommRing Classical
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (positions_eq)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkLevelSpace (packed_le)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))
variable (T : IncidenceDirectory w) (start : ℕ) (stride selectors : Word w)
variable {fuel : ℕ} {s : SelectedScore.Selection B X} {m : Memory w} {p : ShrinkBranch.Prefix X T start fuel m}
variable (v : ShrinkBranch.Selected B X T start stride selectors fuel m p s)

theorem geometry_charge :
    RAMBuckets.cost Report.probes v.geometry.reports ≤ X.positions*geometryRate a ∧
      v.geometry.reports.length = selectedCalls X := by
  let P := X.positions
  let M := SelectedArena.motifs X
  let V := ShrinkPreimages.newCount X
  let old := SelectedArena.positions X
  let arcs := DemandRAM.oldCount X
  have hp : old=P := positions_eq X
  have ho : ShrinkPreimages.oldCount X=P := positions_eq X
  have ha : arcs=P*2^a := congrArg (·*2^a) (positions_eq X)
  have hm : M ≤ P*2^a := (ShrinkResidentLayout.motif_le_slots X).trans_eq (congrArg (·*2^a) ho)
  have hv : V ≤ P := packed_le X
  have pos : 1 ≤ P := X.positions_pos
  have ch := ChosenGeometry.Run.charge B X _ stride selectors _ T s _ _ v.geometry v.postTerm
  change RAMBuckets.cost Report.probes v.geometry.reports = (40*M+7)+9*old+11*arcs+(2*V+5*ShrinkPreimages.oldCount X) at ch
  constructor
  · rw [ch,hp,ha,ho]
    change _ ≤ P*(51*2^a+23)
    rw [Nat.mul_add,Nat.mul_left_comm P 51]
    linarith only [hm,hv,pos]
  · let calls {Q : Type} {prog : BurstRAM.Program w Q} {f : ℕ} {st : Option (Word w)} {mem : Memory w} {n : ℕ} {rs : List (Report w)}
        (h : runSegment prog f st mem (List.replicate n [])=some rs) : rs.length=n := by
          simpa only [branchPaths,List.length_map,List.length_replicate] using congrArg List.length ((runSegment_iff ..).mp h).2.2
    have len := v.postTerm.scores
    have lp := calls v.postTerm.placed.positions
    have lr := calls v.postTerm.placed.roles
    have lc := v.postTerm.geometry.raw.clearCount
    have la := v.postTerm.geometry.raw.collectCount
    simp only [ChosenGeometry.Construction.reports,SelectedStage.Passes.all,List.length_append,len,lp,lr,lc,la,selectedCalls,Nat.add_assoc]

/-- Changing the two score cursors preserves the number of calls and the
full event log, hence the exact calls-plus-probes cost. -/
theorem geometry_cost_eq {A : Script} {mem : Memory w} {ps : List (SourceOnline.Packet A w)}
    (chron : SourceWalk.Chronological SourceOnline.Visit.Runs mem ps)
    (events : eventLog (ps.flatMap SourceWalk.Packet.reports)=eventLog v.geometry.reports)
    (tapes : ps.flatMap (fun q => q.stage.choices)=List.replicate (selectedCalls X) []) :
    RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) = RAMBuckets.cost Report.probes v.geometry.reports := by
  have count := congrArg List.length ((PublishedHeads.chronological_tapes mem ps chron).symm.trans tapes)
  simp only [branchPaths,List.length_map,List.length_replicate] at count
  rw [SourceOnline.packet_cost,SourceOnline.packet_cost,events,count,(geometry_charge B X T start stride selectors v).2]

end CompressorRecords.SelectedTailPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkPrefixCharge
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Traffic of the first thirty-six scheduled shrinking rows

The three header reports have a fixed charge. The greedy, placement,
bundle, term, and chosen-geometry workers use a bounded number of calls
and probes per old position. For the installed geometry group the two
score cursor conventions give the same events and number of calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledPrefix

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe Schedule SourceOnline Compression
open BlockHeaderRun ShrinkBlockInputs ScheduledRates ScheduledTrace
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ScheduledRates (publisherCounts)

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps) {g w : ℕ}
variable (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X) (tape : List Bool)
variable (base : Word w) (positions blocks : ℕ) (old new : ℕ) (raw : Memory w)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "v" => PairSimulation.TraversalRows.shrinkLevel B f hf i X sel tape
local notation "initialReports" => BlockHeaderRun.reports v L old new raw
local notation "pub₀" => BlockHeaderRun.scalarPorts (header w L old)
local notation "pub₁" => BlockHeaderRun.scalarPorts (header w L new)
local notation "pub₂" => BlockHeaderRun.headPorts (header w L new) (header w L 0)
local notation "inMem" => BlockHeaderRun.inputMemory v L old raw
local notation "outMem" => BlockHeaderRun.outputMemory v L old new raw

set_option maxHeartbeats 1100000 in
private theorem headerCharge :
    RAMBuckets.cost Report.probes initialReports = fixedHeaderRate B i ∧
      ∀ r ∈ initialReports, r.events.length+1 ≤ fixedHeaderCap B i := by
  let r₀ := scalarReport (inputRow v) (header w L old) (header w L old) raw
  let r₁ := scalarReport (outputRow v) (header w L old) (header w L new) inMem
  let r₂ := headReport L new outMem
  have h₀ := (publisherCounts (inputRow v) pub₀ (header w L old) raw).2
  have h₁ := (publisherCounts (outputRow v) pub₁ (header w L old) inMem).2
  have h₂ := (publisherCounts (DescriptorHeads.publisher (L).shape) pub₂ (0 : Word w) outMem).2
  change 1+r₀.probes = _ ∧ r₀.events.length+1 = _ at h₀
  change 1+r₁.probes = _ ∧ r₁.events.length+1 = _ at h₁
  change 1+r₂.probes = _ ∧ r₂.events.length+1 = _ at h₂
  constructor
  · change (1+r₀.probes)+(1+r₁.probes+(1+r₂.probes+0)) = _
    rw [h₀.1,h₁.1,h₂.1,Nat.add_zero,← Nat.add_assoc]
    rfl
  · intro r hr
    change r ∈ [r₀,r₁,r₂] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact h₀.2.le.trans (le_max_left ..)
    · exact h₁.2.le.trans ((le_max_left ..).trans (le_max_right ..))
    · exact h₂.2.le.trans ((le_max_right ..).trans (le_max_right ..))

variable (T : IncidenceDirectory w) (start : ℕ) (stride selectors : Word w) {fuel : ℕ} {m : Memory w}
variable {p : ShrinkBranch.Prefix X T start fuel m}
    (chosen : ShrinkBranch.Selected B X T start stride selectors fuel m p sel)

/-- Charge and clock of each actual source call, including all three
fixed header rows on the live input memories. -/
theorem raw_charge :
    RAMBuckets.cost Report.probes (initialReports++(p.reports++chosen.reports)) ≤
      fixedHeaderRate B i+X.positions*selectedRate B (a i) ∧
    ∀ r ∈ initialReports++(p.reports++chosen.reports),
      r.events.length+1 ≤ max (fixedHeaderCap B i) (completeCap (a i) fuel) := by
  obtain ⟨hc,ht⟩ := headerCharge B f hf i X sel tape base positions blocks old new raw
  obtain ⟨sc,st⟩ := selectedReports B X T start stride selectors fuel chosen
  refine ⟨?_,?_⟩
  · rw [RAMBuckets.cost_append,hc]
    exact Nat.add_le_add_left sc _
  · intro r hr
    exact (List.mem_append.mp hr).elim (fun hh ↦ (ht r hh).trans (le_max_left ..)) (fun hs ↦ (st r hs).trans (le_max_right ..))

local notation "scr" => BlockProgram.script B
local notation "Pkt₀" => SourceOnline.Packet scr w

/-- Apply the exact report and tape identities returned by the twenty-two
preparation and selection rows and the fourteen chosen-geometry rows. -/
theorem group_charge {pre geo : List Pkt₀} {last : Pkt₀} {mem : Memory w}
    (before : pre.flatMap SourceWalk.Packet.reports = initialReports++p.reports)
    (select : last.reports = chosen.terms) (preLen : pre.length=21) (geoLen : geo.length=14)
    (geoRun : SourceWalk.Chronological Visit.Runs mem geo)
    (events : eventLog (geo.flatMap SourceWalk.Packet.reports) = eventLog chosen.geometry.reports)
    (tapes : geo.flatMap (fun q ↦ q.stage.choices) = List.replicate (SelectedTailPackets.selectedCalls X) []) :
    let all := pre++last::geo
    RAMBuckets.cost Report.probes (all.flatMap SourceWalk.Packet.reports) ≤ fixedHeaderRate B i+X.positions*selectedRate B (a i) ∧
      all.length=36 ∧ groupCost scr all ≤ X.positions*groupRate scr (prefixRate B i) 36 := by
  intro all
  have gCost := SelectedTailPackets.geometry_cost_eq B X T start stride selectors chosen geoRun events tapes
  have sum := (raw_charge B f hf i X sel tape base positions blocks old new raw T start stride selectors chosen).1
  have data : RAMBuckets.cost Report.probes (all.flatMap SourceWalk.Packet.reports) ≤ fixedHeaderRate B i+X.positions*selectedRate B (a i) := by
    simp only [all,List.flatMap_append,List.flatMap_cons,before,select,RAMBuckets.cost_append,gCost]
    simp only [ShrinkBranch.Selected.reports,RAMBuckets.cost_append] at sum
    omega
  have len : all.length=36 := by simp only [all,List.length_append,List.length_cons,preLen,geoLen]
  refine ⟨data,len,groupCost_le scr all _ _ _ ?_ ?_⟩
  · apply data.trans
    rw [prefixRate,Nat.mul_add]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_left _ X.positions_pos) _
  · rw [len]
    exact Nat.le_mul_of_pos_left _ X.positions_pos

end CompressorRecords.ShrinkScheduledPrefix

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkGeometryRate
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the selected group after a common shrinking prefix -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledGeometry

open BurstRAM BlockPlanner DescriptorSpace Compression BlockHeaderRun SourceOnline
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable {B : S.Templates} {f : B.Entry → R} {hf : B.IsSolution f} {i : Fin S.steps}
variable {g w : ℕ} {X : GreedyArena.ShrinkingState (ShrinkBlockInputs.a i) g}
variable {sel : SelectedScore.Selection B X} {tape : List Bool} {base : Word w} {positions blocks t : ℕ}
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "level" => PairSimulation.TraversalRows.shrinkLevel B f hf i X sel tape
local notation "Pkt" => SourceOnline.Packet prog w
variable {old new : Fin (BlockProgram.layout B base.val positions blocks).levels} {m : Memory w}
local notation "start" => tableBase L old (0 : Fin 6)
local notation "T" => packedIncidence L w old (DemandRAM.oldCount X)
local notation "initial" => finalMemory level L old new m
local notation "headers" => BlockHeaderRun.reports level L old new m

set_option maxHeartbeats 1000000 in
/-- A prefix with the same native reports and number of calendar rows as
this branch incurs the same traffic when the chosen geometry follows it. -/
theorem Result.prefix_rate_oai {fuel : ℕ} {p : ShrinkBranch.Prefix X T start fuel initial}
    {v : ShrinkBranch.Selected B X T start (10 : Word w) (B.shrink.selectorBits : Word w) fuel initial p sel}
    {pre : List Pkt} {selector : Pkt} {tail : List Pkt} {cap : ℕ}
    (h : Result B f hf i X sel tape base positions blocks t old new m fuel p v cap pre selector tail)
    (shared : List Pkt) (count : shared.length=21)
    (logs : shared.flatMap SourceWalk.Packet.reports = headers++p.reports) :
    ScheduledTrace.groupCost prog (shared++selector::tail) ≤
      X.positions*ScheduledTrace.groupRate prog (ShrinkScheduledPrefix.prefixRate B i) 36 :=
  (ShrinkScheduledPrefix.group_charge B f hf i X sel tape base positions blocks old new m T start
    (10 : Word w) (B.shrink.selectorBits : Word w) (p:=p) v (pre:=shared) (last:=selector) (geo:=tail)
    (mem:=selector.output) logs h.selectReports count h.suffixLength h.suffix.chronological h.suffixEvents h.suffixTapes).2.2

end CompressorRecords.ShrinkScheduledGeometry

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledGeometry.Result.prefix_rate_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledGeometry.Result.prefix_rate_oai.{u_1, u_2}
