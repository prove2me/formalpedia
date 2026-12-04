-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.CurrentGraph.Current.publish
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:33:12.78137+00:00
-- url     : https://prove2.me/submissions/f4fbe917-3d3f-4434-92ac-8dc429713e93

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
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Nat.Basic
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
import Definitions.hex_b3.hex_e4.Def_OAIQ684E035

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCursorInit
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing the scheduler row for the cursor incidence scan

The initializer reads eight public words. It multiplies the degree, cursor
count and two binary radices to obtain the loop count. Successive additions
give the starts of the six incidence columns. A single burst then writes the
worker tag, first row, row count and the worker's eleven parameters.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CursorRAM.ScheduleInit

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

private theorem stores_at {m : Memory w} (xs : List (Word w)) (row : Word w)
    (h : Greedy.Stores m row xs) (fit : row.val + xs.length ≤ 2^w) {i : ℕ} (hi : i < xs.length) :
    m (row.val + i) = xs[i] := by
  induction xs generalizing row i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => exact h.1
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have room : row.val + 1 < 2^w := by simp only [List.length_cons] at fit; omega
      have inc : (row + 1).val = row.val + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2^w), Nat.mod_eq_of_lt room]
      have ht := ih (row+1) h.2 (by rw [inc]; simp only [List.length_cons] at fit; omega) hi'
      simpa only [inc, Nat.add_right_comm, Nat.add_assoc, Nat.one_add, List.getElem_cons_succ] using ht

end CompressorRecords.CursorRAM.ScheduleInit

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsRowRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- Every field is computed from entry memory. No disjointness between metadata
and the destination row is needed to install the result. -/
theorem row_stores (R : Recipe r k g) (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (fit : (R.address pub s m).val + (g+3) ≤ 2^w) :
    Greedy.Stores (after m (R.report pub s m).events) (R.address pub s m) (R.words pub s m) := by
  rw [after_row]
  exact Greedy.writeRow_stores _ _ _ (by simpa [Recipe.words, fields_length] using fit)

end CompressorRecords.RowRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFormulaRow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native publication of a consecutive row of computed descriptor fields

The finite program evaluates the destination and all field expressions against
entry memory before performing any store. The program works at every word width
and its instruction and probe counts depend only on the expressions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM RowRecipe
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.emit)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.out)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.formulas)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (emit_list)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (run)
open _root_.OAI.Computability.VPVNP.CompressorRecords.CursorRAM.ScheduleInit (stores_at)

namespace FormulaRow

variable {g w : ℕ} (R : FormulaRow g)

private theorem eval_param (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) (j : Fin (g+4)) :
    R.recipe.values pub s m (Phase.out R.carrier (paramIndex j)) =
      Expr.eval pub s m (Fin.cons (α := fun _ ↦ Expr) R.dest R.fields j) := by
  change run pub s m (((List.finRange (g+4)).map paramIndex).flatMap (Phase.emit R.carrier)) _ _ = _
  rw [emit_list]
  have h : paramIndex j ∈ (List.finRange (g+4)).map paramIndex :=
    List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  rw [ite_eq_left h]
  simp only [paramIndex, Phase.formulas, Fin.cons_succ, carrier]

theorem recipe_address (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) :
    R.recipe.address pub s m = R.dest.eval pub s m := by
  exact R.eval_param pub s m 0

theorem recipe_words (pub : Fin 5 → Word w) (s : Word w) (m : Memory w) :
    R.recipe.words pub s m = List.ofFn (fun j ↦ (R.fields j).eval pub s m) := by
  rw [Recipe.words, Recipe.fields]
  simp only [List.map_cons, List.map_ofFn]
  conv_rhs => rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  change R.recipe.values pub s m (Phase.out R.carrier (paramIndex (0 : Fin (g+3)).succ)) ::
    R.recipe.values pub s m (Phase.out R.carrier (paramIndex (0 : Fin (g+2)).succ.succ)) ::
    R.recipe.values pub s m (Phase.out R.carrier (paramIndex (0 : Fin (g+1)).succ.succ.succ)) ::
    List.ofFn (fun j : Fin g ↦ R.recipe.values pub s m
      (Phase.out R.carrier (paramIndex j.succ.succ.succ.succ))) = _
  simp only [eval_param, Fin.cons_succ]

/-- Normal entry executes one burst, returns the next state, installs each
field at its natural address and preserves all words outside the row. -/
theorem execute (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (fit : (R.dest.eval pub s m).val + (g+3) ≤ 2^w) :
    let M := R.recipe.table.instantiate w pub
    let rep := R.recipe.report pub s m
    let dest := (R.dest.eval pub s m).val
    BurstRAM.execute M.program (R.recipe.code.length+1) (M.program.start s) m [] = some rep ∧
      rep.result = some (s+1) ∧
      (∀ j : Fin (g+3), after m rep.events (dest+j.val) = (R.fields j).eval pub s m) ∧
      (∀ a, a < dest ∨ dest + (g+3) ≤ a → after m rep.events a = m a) ∧
      rep.events.length = R.recipe.code.length ∧ rep.probes = R.recipe.reads+(g+3) ∧
      choiceBits rep.events = [] := by
  intro M rep dest
  have hf : (R.recipe.address pub s m).val + (g+3) ≤ 2^w := R.recipe_address pub s m ▸ fit
  have hs := row_stores R.recipe pub s m hf
  rw [recipe_address, recipe_words] at hs
  obtain ⟨he,hp,hc⟩ := report_cost R.recipe pub s m
  refine ⟨execute_row R.recipe pub s m [] _ (by omega), rfl, ?_, ?_, he.trans (code_length _).symm, hp, hc⟩
  · intro j
    have hj : j.val < (List.ofFn (fun i ↦ (R.fields i).eval pub s m)).length := by simpa only [List.length_ofFn] using j.isLt
    exact (stores_at _ _ hs (by simpa using fit) hj).trans (List.getElem_ofFn hj)
  · intro a ha
    exact row_outside R.recipe pub s m hf a (R.recipe_address pub s m ▸ ha)

end FormulaRow

end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorHeads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the pointer words of a compressor level

After the scalar publisher has installed the current base count, degree and
lane count, a fixed burst writes the six incidence column heads and the heads
of all fixed-width record tables. The current row count comes from the current
header. The rectangular table capacity comes from the initial header, whose
base count times lane count gives the initial number of positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorHeads

open BurstRAM BurstRAM.PrivateRAM DescriptorSpace PhaseRecipe
open scoped Fin.CommRing

variable {w : ℕ}

variable (L : Layout) (i : Fin L.levels) (pub : Fin 5 → Word w) (m : Memory w)

/-- Natural addresses calculated by the native code, expressed in the same
level-major coordinates as the cursor, shrink and refresh consumers. -/
theorem publish (s : Word w) (fit : endAddress L < 2^w)
    (current : pub 0 = (levelStart L i : Word w)) (first : pub 1 = (levelStart L 0 : Word w))
    {V D lanes V₀ D₀ lanes₀ : ℕ} (h : CountsAt (levelStart L i : Word w) m V D lanes)
    (h₀ : CountsAt (levelStart L 0 : Word w) m V₀ D₀ lanes₀)
    (hP : V₀ * lanes₀ = L.positions) :
    let R := publisher L.shape
    let M := R.recipe.table.instantiate w pub
    let rep := R.recipe.report pub s m
    let out := after m rep.events
    execute M.program (R.recipe.code.length+1) (M.program.start s) m [] = some rep ∧
      rep.result = some (s+1) ∧
      (∀ c : Fin 6, out (incidenceHead L i c) = (incidenceBase L i (V*lanes*D) c : Word w)) ∧
      (∀ a : Fin L.shape.tables, out (tableHead L i a) = (tableBase L i a : Word w)) ∧
      (∀ a, a < levelStart L i + L.shape.scalarFields ∨ incidenceStart L i ≤ a → out a = m a) ∧
      rep.events.length = R.recipe.code.length ∧ rep.probes = R.recipe.reads + (L.shape.tables+3+3) ∧
      choiceBits rep.events = [] := by
  intro R M rep out
  have hs := level_room L fit i
  have hh : incidenceStart L i ≤ levelStart L (i.val+1) := by
    simp only [incidenceStart, levelStart, Nat.succ_mul, levelWords]
    omega
  have hroom := hh.trans_lt hs
  change levelStart L i + (L.shape.scalarFields + 6 + L.shape.tables) < 2^w at hroom
  have dest : R.dest.eval pub s m = ((levelStart L i + L.shape.scalarFields : ℕ) : Word w) := by
    simp [R, publisher, Expr.eval, Expr.add, BinaryOp.eval, current]
  have hv : (R.dest.eval pub s m).val = levelStart L i + L.shape.scalarFields := by
    rw [dest, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hfit : (R.dest.eval pub s m).val + (L.shape.tables+3+3) ≤ 2^w := by rw [hv]; omega
  have run := R.execute pub s m hfit
  have hV : m (levelStart L i % 2^w) = (V : Word w) := h.vertices
  have hV₀ : m (levelStart L 0 % 2^w) = (V₀ : Word w) := h₀.vertices
  have rows : rowCount.eval pub s m = ((V * lanes * D : ℕ) : Word w) := by
    simp [rowCount, loadAt, Expr.add, Expr.mul, Expr.eval, BinaryOp.eval, current,
      hV, h.degree, h.replicas]
  have cap : (capacity L.shape).eval pub s m = (slotCapacity L : Word w) := by
    simp [capacity, loadAt, Expr.add, Expr.mul, Expr.eval, BinaryOp.eval, first,
      hV₀, h₀.replicas, slotCapacity, ← hP]
  have col : (firstColumn L.shape).eval pub s m = (incidenceStart L i : Word w) := by
    simp [firstColumn, Expr.eval, Expr.add, BinaryOp.eval, current, incidenceStart, levelHeaderWords]
  refine ⟨run.1, run.2.1, ?_, ?_, ?_, run.2.2.2.2⟩
  · intro c
    let j : Fin (L.shape.tables+3+3) := ⟨c.val, by have := c.isLt; omega⟩
    have hw := run.2.2.1 j
    rw [hv] at hw
    change out (incidenceHead L i c) = _
    have hf : (R.fields j).eval pub s m =
        (incidenceBase L i (V * lanes * D) c : Word w) := by
      change (if c.val < 6 then _ else _ : Expr).eval pub s m = _
      rw [ite_eq_left c.isLt]
      simp only [j, Expr.add, Expr.mul, Expr.eval, BinaryOp.eval, col, rows, incidenceBase, Nat.cast_add,
        Nat.cast_mul]
    exact hw.trans hf
  · intro a
    let j : Fin (L.shape.tables+3+3) := ⟨6+a.val, by have := a.isLt; omega⟩
    have hw := run.2.2.1 j
    rw [hv] at hw
    have hf : (R.fields j).eval pub s m = (tableBase L i a : Word w) := by
      change (if 6+a.val < 6 then _ else _ : Expr).eval pub s m = _
      rw [ite_eq_right (by omega)]
      simp only [j, Expr.add, Expr.mul, Expr.eval, BinaryOp.eval, col, cap,
        Nat.add_sub_cancel_left, tableBase, tableWords, arrayBase, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat]
    simpa only [j, tableHead, Nat.add_assoc] using hw.trans hf
  · intro a ha
    apply run.2.2.2.1
    rw [hv]
    simpa only [incidenceStart, levelHeaderWords, Nat.add_assoc, Nat.add_comm 6 L.shape.tables] using ha

end CompressorRecords.DescriptorHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLevelCounts
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizes of the actual arrays scanned at a selected compressor level

Shrinking indexes motifs by old arcs and refresh indexes motifs by port blocks.
The bounds here follow the chosen term through its original state pass. They
control the base, site, arc, motif and resulting slot scans uniformly along
the execution, as well as the largest input field of every intermediate level.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open Compression PairSimulation.LocalHistory
open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (shrinkMotif_count)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

namespace SelectedLevel

variable (v : SelectedLevel B f hf)

theorem outputSites_le : v.outputSites ≤ v.input.positions := v.origin.next_positions_le v.term

end SelectedLevel

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDescriptorScalars
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the six level scalars for the online compressor

A header describes the current graph and the fixed pass that will consume it.
The initial burst reads the generated cursor parameter frame. Each subsequent
burst reads the preceding level header. Its vertex count grows by the tag radix
for a shrink and by the old degree for a refresh. Its lane count is the preceding
residual radix. The destination address is the worker's first public operand.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DescriptorSpace.Scalars

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe Compression
open scoped Fin.CommRing

variable {a b c w : ℕ}

private theorem word_of_val {z : Word w} {n : ℕ} (h : z.val = n) : z = (n : Word w) := by
  subst n
  exact Fin.ext (Nat.mod_eq_of_lt z.isLt).symm

private theorem eval_fields (p : Pass a b) (V l : ℕ) (vertices degree lanes : Expr)
    (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (hv : vertices.eval pub s m = (V : Word w)) (hd : degree.eval pub s m = ((2^a : ℕ) : Word w))
    (hl : lanes.eval pub s m = ((2^l : ℕ) : Word w)) (spent : p.spent ≤ l)
    (laneFit : 2^l < 2^w) (j : Fin 6) :
    (fields p vertices degree lanes j).eval pub s m = (values p V l j : Word w) := by
  have divisor : 2^p.spent < 2^w := (Nat.pow_le_pow_right (by decide) spent).trans_lt laneFit
  have quot : 2^l / 2^p.spent = 2^(l-p.spent) := by
    conv_lhs => rw [← Nat.sub_add_cancel spent, pow_add]
    exact Nat.mul_div_cancel _ (Nat.two_pow_pos _)
  fin_cases j
  · exact hv
  · exact hd
  · exact hl
  · change Fin.ofNat _ ((lanes.eval pub s m).val / ((2^p.spent : ℕ) : Word w).val) = _
    rw [hl, Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt laneFit, Nat.mod_eq_of_lt divisor, quot]
    rfl
  · rfl
  · rfl

theorem advance_fields (p : Pass a b) (q : Pass b c) (pub : Fin 5 → Word w) (src : Word w)
    (m : Memory w) {V l : ℕ} (input : Present p V l src m) (spent : q.spent ≤ l-p.spent)
    (j : Fin 6) : ((advanceRow p q).fields j).eval pub src m =
      (values q (V*p.baseFactor) (l-p.spent) j : Word w) := by
  have read (i : Fin 6) : (Expr.header i.val).eval pub src m = (values p V l i : Word w) :=
    word_of_val (input i)
  have laneFit : values p V l 3 < 2^w := by rw [← input]; exact Fin.isLt _
  apply eval_fields q _ _ _ _ _ pub src m _ _ _ spent laneFit j
  · cases p with
    | shrink b =>
      change (Expr.header 0).eval pub src m * ((2^packingTagBits (2^a) : ℕ) : Word w) = _
      change (Expr.header (0 : Fin 6).val).eval pub src m * _ = _
      rw [read, Nat.cast_mul]
      rfl
    | refresh b e =>
      change (Expr.header 0).eval pub src m * (Expr.header 1).eval pub src m = _
      change (Expr.header (0 : Fin 6).val).eval pub src m * (Expr.header (1 : Fin 6).val).eval pub src m = _
      rw [read, read, Nat.cast_mul]
      rfl
    | terminal =>
      change (Expr.header 0).eval pub src m = ((V*1 : ℕ) : Word w)
      rw [Nat.mul_one]
      exact read (0 : Fin 6)
  · exact read (4 : Fin 6)
  · exact read (3 : Fin 6)

theorem origin_counts {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
    {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f} {l g : ℕ}
    {X : State a l} {pass : StatePass R X b g} (o : PassOrigin B f hf pass)
    (term : pass.step.Choice) :
    l = (ofOrigin o).spent+g ∧ Fintype.card (pass.next term).Base =
      Fintype.card X.Base * (ofOrigin o).baseFactor := by
  cases o with
  | shrink i h X =>
    subst h
    refine ⟨by simp only [ofOrigin, Pass.spent, packingLaneBits]; omega, ?_⟩
    change Fintype.card (X.Base × BitWord (packingTagBits (2^S.degreeExponent i.castSucc))) = _
    rw [Fintype.card_prod, Fintype.card_congr (bitWordFinEquiv _), Fintype.card_fin]
    rfl
  | refresh X =>
    refine ⟨rfl, ?_⟩
    change Fintype.card (X.Base × Fin (2^S.portExponent)) = _
    rw [Fintype.card_prod, Fintype.card_fin]
    rfl

private theorem headerRoom (L : Layout) {i : Fin L.levels} (six : 6 ≤ L.shape.scalarFields)
    (fit : endAddress L < 2^w) : levelStart L i.val+6 ≤ 2^w := by
  have h := level_room L fit i
  have hstep : levelStart L (i.val+1) = levelStart L i.val + levelWords L := by
    simp only [levelStart, Nat.succ_mul, Nat.add_assoc]
  rw [hstep] at h
  have hhead : 6 ≤ levelWords L := by unfold levelWords levelHeaderWords; omega
  omega

private theorem publish (L : Layout) (i : Fin L.levels) (six : 6 ≤ L.shape.scalarFields)
    (fit : endAddress L < 2^w) (row : FormulaRow 3) (p : Pass a b) (V l : ℕ)
    (pub : Fin 5 → Word w) (src : Word w) (m : Memory w)
    (dst : (pub 0).val = levelStart L i) (address : row.dest = .publicWord 0)
    (words : ∀ j, (row.fields j).eval pub src m = (values p V l j : Word w))
    (fits : Fits p V l w) : Publishes L i six row p V l pub src m := by
  have room := headerRoom L (i := i) six fit
  have atDst : (row.dest.eval pub src m).val = levelStart L i := by rw [address]; exact dst
  obtain ⟨run,ret,fields,outside,cost⟩ := row.execute pub src m (by rw [atDst]; exact room)
  rw [atDst] at fields outside
  let out := after m (row.recipe.report pub src m).events
  have read (j : Fin 6) : (out (levelStart L i+j.val)).val = values p V l j := by
    rw [show out (levelStart L i+j.val) = _ from fields j, words j, Fin.val_natCast, Nat.mod_eq_of_lt (fits j)]
  refine ⟨run,ret,read,?_,outside,cost⟩
  intro j
  have hj := j.isLt
  change (out ((pub 0)+(j.val : Word w)).val).val = _
  rw [Fin.val_add, dst, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : j.val < 2^w),
    Nat.mod_eq_of_lt (by omega : levelStart L i+j.val < 2^w)]
  exact read j

theorem advance (L : Layout) (i : Fin L.levels) (six : 6 ≤ L.shape.scalarFields)
    (fit : endAddress L < 2^w) (p : Pass a b) (q : Pass b c) (pub : Fin 5 → Word w)
    (src : Word w) (m : Memory w) {V l : ℕ} (dst : (pub 0).val = levelStart L i)
    (input : Present p V l src m) (spent : q.spent ≤ l-p.spent)
    (fits : Fits q (V*p.baseFactor) (l-p.spent) w) :
    Publishes L i six (advanceRow p q) q (V*p.baseFactor) (l-p.spent) pub src m :=
  publish L i six fit _ q _ _ pub src m dst rfl (advance_fields p q pub src m input spent) fits

/-- The fixed pass's scalars fit whenever the current graph and the two
degree bounds fit. No condition on the remaining lane length is needed. -/
theorem fits_state (p : Pass a b) {l : ℕ} (X : State a l)
    (sites : X.positions < 2^w) (degree : 2^a < 2^w) (nextDegree : 2^b < 2^w)
    (expander : p.expanderDegree < 2^w) : Fits p (Fintype.card X.Base) l w := by
  have pos : X.positions = Fintype.card X.Base * 2^l := by
    rw [State.positions, Fintype.card_prod, Fintype.card_congr (bitWordFinEquiv l), Fintype.card_fin]
  have lanes : 2^l < 2^w := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans_lt (pos ▸ sites)
  intro j
  fin_cases j
  · exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)).trans_lt (pos ▸ sites)
  · exact degree
  · exact lanes
  · exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans_lt lanes
  · exact nextDegree
  · exact expander

/-- Every selected input level fits under the schedule's common maximum degree. -/
theorem fits_selected {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
    {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
    (v : SelectedLevel B f hf) (sites : v.input.positions < 2^w) (slots : slotDegree S < 2^w) :
    Fits (ofOrigin v.origin) (Fintype.card v.input.Base) v.inputLanes w := by
  apply fits_state _ _ sites (v.oldDegree_le.trans_lt slots) (v.outputDegree_le.trans_lt slots)
  obtain ⟨a,l,b,g,X,p,o,term,selector⟩ := v
  cases o with
  | shrink => exact Nat.two_pow_pos _
  | refresh =>
    exact ((Nat.le_of_succ_le S.degree_bounds.2).trans_lt
      (Finset.le_sup (f := fun j : Fin (S.steps+1) ↦ 2^S.degreeExponent j) (Finset.mem_univ 0)
        |>.trans (le_max_right _ _) |>.trans_lt slots))

/-- The next published vertex count is the base cardinality of the actual
output state, even when its topology and widths depend on the selected term. -/
theorem advance_selected {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
    {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
    {a b l g : ℕ} {X : State a l} {pass : StatePass R X b g} (o : PassOrigin B f hf pass)
    (term : pass.step.Choice) (q : Pass b c) (L : Layout) (i : Fin L.levels)
    (six : 6 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w)
    (pub : Fin 5 → Word w) (src : Word w) (m : Memory w)
    (dst : (pub 0).val = levelStart L i) (input : Present (ofOrigin o) (Fintype.card X.Base) l src m)
    (spent : q.spent ≤ g) (fits : Fits q (Fintype.card (pass.next term).Base) g w) :
    Publishes L i six (advanceRow (ofOrigin o) q) q (Fintype.card (pass.next term).Base)
      g pub src m := by
  obtain ⟨hg,hv⟩ := origin_counts o term
  have rem : l-(ofOrigin o).spent = g := by omega
  rw [hv] at fits ⊢
  have h := advance L i six fit _ q pub src m dst input (by rwa [rem]) (by rwa [rem])
  rwa [rem] at h

end CompressorRecords.DescriptorSpace.Scalars

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological publication of selected compressor level headers

The input header of each substep begins in terminal format. The first visit
relabels it in place using the selected pass. The second visit computes the
output state's terminal scalars. The third visits the new header and writes
its incidence and table pointers using the initial level's capacities.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockHeaderRun

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe DescriptorSpace LevelFields
open scoped Fin.CommRing

variable {w a b : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

private theorem span (L : Layout) (i : ℕ) :
    levelStart L i + L.shape.scalarFields ≤ levelStart L (i+1) := by
  change levelsBase L + i*levelWords L + L.shape.scalarFields ≤ levelsBase L + (i+1)*levelWords L
  have h : L.shape.scalarFields ≤ levelWords L := by unfold levelWords levelHeaderWords; omega
  rw [Nat.succ_mul]; omega

private theorem fit_fields (L : Layout) (i : Fin L.levels) (fit : endAddress L < 2^w) :
    levelStart L i + L.shape.scalarFields < 2^w := (span L i).trans_lt (level_room L fit i)

private theorem address_val (L : Layout) (i n : ℕ) (h : levelStart L i+n < 2^w) :
    (header w L i+(n : Word w)).val = levelStart L i+n := by
  change (((levelStart L i : ℕ) : Word w)+(n : Word w)).val = _
  rw [← Nat.cast_add, Fin.val_natCast,Nat.mod_eq_of_lt h]

private theorem header_val (L : Layout) (i : Fin L.levels) (fit : endAddress L < 2^w) :
    (header w L i).val = levelStart L i := Nat.mod_eq_of_lt (by have := fit_fields L i fit; omega)

private theorem as_word {z : Word w} {n : ℕ} (h : z.val = n) : z = (n : Word w) := by
  subst n
  exact Fin.ext (Nat.mod_eq_of_lt z.isLt).symm

theorem present_counts {p : Scalars.Pass a b} {V l : ℕ} {base : Word w} {m : Memory w}
    (h : Scalars.Present p V l base m) : DescriptorHeads.CountsAt base m V (2^a) (2^l) := by
  have hw (i : Fin 6) := as_word (h i)
  constructor
  · simpa [headerCell,Scalars.values] using hw 0
  · simpa [headerCell,Scalars.values] using hw 1
  · simpa [headerCell,Scalars.values] using hw 2

private theorem keep_counts {base : Word w} {m out : Memory w} {V D lanes : ℕ}
    (h : DescriptorHeads.CountsAt base m V D lanes)
    (keep : ∀ i : Fin 3, out (base+(i.val : Word w)).val = m (base+(i.val : Word w)).val) :
    DescriptorHeads.CountsAt base out V D lanes := by
  have h₀ : out base.val = m base.val := by simpa using keep 0
  have h₁ : out (base+1).val = m (base+1).val := by simpa using keep 1
  have h₂ : out (base+2).val = m (base+2).val := by simpa using keep 2
  exact ⟨h₀.trans h.vertices,h₁.trans h.degree,h₂.trans h.replicas⟩

/-- The pass origin identifies the lane count remaining in the actual output
state. This converts six natural scalar loads to the consumer's typed header. -/
theorem published_of_present (L : Layout) (i : Fin L.levels) (six : 6 ≤ L.shape.scalarFields)
    (fit : endAddress L < 2^w) (v : SelectedLevel B f hf) (m : Memory w)
    (h : Scalars.Present (Scalars.ofOrigin v.origin) (Fintype.card v.input.Base) v.inputLanes (header w L i) m) :
    Published L i v (Scalars.ofOrigin v.origin).expanderDegree m := by
  let p := Scalars.ofOrigin v.origin
  have room := fit_fields L i fit
  have read (j : Fin 6) :
      m (levelStart L i+j.val) = (Scalars.values p (Fintype.card v.input.Base) v.inputLanes j : Word w) := by
    have eqn := as_word (h j)
    change m (header w L i+(j.val : Word w)).val = _ at eqn
    rwa [address_val L i j.val (by have := j.isLt; omega)] at eqn
  have lane := (Scalars.origin_counts v.origin v.term).1
  have rem : v.inputLanes-p.spent = v.outputLanes := by change v.inputLanes = p.spent+v.outputLanes at lane; omega
  refine ⟨by omega,read 0,read 1,read 2,?_,read 4,read 5⟩
  simpa [Scalars.values,rem] using read 3

theorem heads_run (L : Layout) (i : Fin L.levels) (m : Memory w) (fit : endAddress L < 2^w)
    {V D lanes V₀ D₀ lanes₀ : ℕ} (h : DescriptorHeads.CountsAt (header w L i) m V D lanes)
    (h₀ : DescriptorHeads.CountsAt (header w L 0) m V₀ D₀ lanes₀) (hP : V₀*lanes₀ = L.positions) :
    HeadsRun L i (V*lanes*D) m := by
  obtain ⟨he,hr,hi,ht,hf,hc⟩ := DescriptorHeads.publish L i (headPorts (header w L i) (header w L 0)) m 0 fit
    rfl rfl h h₀ hP
  exact ⟨he,by simpa only [headReport,zero_add] using hr,hi,ht,hf,hc⟩

private theorem keep_present {p : Scalars.Pass a b} {V l : ℕ} {base : Word w} {m out : Memory w}
    (input : Scalars.Present p V l base m)
    (keep : ∀ j : Fin 6, out (base+(j.val : Word w)).val = m (base+(j.val : Word w)).val) :
    Scalars.Present p V l base out := by
  intro j
  change (out (base+(j.val : Word w)).val).val = _
  rw [keep]
  exact input j

private theorem counts_agree {base : Word w} {m out : Memory w} {V D lanes : ℕ}
    (h : DescriptorHeads.CountsAt base m V D lanes) (h' : DescriptorHeads.CountsAt base out V D lanes)
    (i : Fin 3) : out (base+(i.val : Word w)).val = m (base+(i.val : Word w)).val := by
  fin_cases i
  · simpa using h'.vertices.trans h.vertices.symm
  · exact h'.degree.trans h.degree.symm
  · exact h'.replicas.trans h.replicas.symm

variable (v : SelectedLevel B f hf)

theorem substep_run (L : Layout) (i j : Fin L.levels) (next : i.val+1 = j.val)
    (six : 6 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w) (m : Memory w)
    (input : Scalars.Present (.terminal v.inputExponent) (Fintype.card v.input.Base) v.inputLanes (header w L i) m)
    {V₀ D₀ lanes₀ : ℕ} (h₀ : DescriptorHeads.CountsAt (header w L 0) m V₀ D₀ lanes₀)
    (hP : V₀*lanes₀ = L.positions) (sites : v.input.positions < 2^w) (slots : slotDegree S < 2^w) :
    Substep v L i j six m := by
  let p := Scalars.ofOrigin v.origin
  let m₁ := inputMemory v L i m
  let m₂ := outputMemory v L i j m
  let m₃ := finalMemory v L i j m
  have spent := (Scalars.origin_counts v.origin v.term).1
  change v.inputLanes = p.spent+v.outputLanes at spent
  have fs := Scalars.fits_selected v sites slots
  have h1 : Scalars.Publishes L i six (inputRow v) p (Fintype.card v.input.Base) v.inputLanes
      (scalarPorts (header w L i)) (header w L i) m := by
    simpa only [inputRow,p,Scalars.Pass.baseFactor, Nat.mul_one, Scalars.Pass.spent, Nat.sub_zero] using
      Scalars.advance L i six fit (.terminal v.inputExponent) p (scalarPorts (header w L i)) (header w L i) m
        (header_val L i fit) input (by change p.spent ≤ v.inputLanes-0; omega)
        (by simpa only [Scalars.Pass.baseFactor,Nat.mul_one,Scalars.Pass.spent,Nat.sub_zero] using fs)
  have live : Scalars.Present p (Fintype.card v.input.Base) v.inputLanes (header w L i) m₁ :=
    h1.2.2.2.1
  have targetFit : Scalars.Fits (.terminal v.outputExponent) (Fintype.card (v.pass.next v.term).Base)
      v.outputLanes w := Scalars.fits_state _ _ (v.outputSites_le.trans_lt sites)
        (v.outputDegree_le.trans_lt slots) (v.outputDegree_le.trans_lt slots) (Nat.two_pow_pos _)
  have h2 := Scalars.advance_selected v.origin v.term (.terminal v.outputExponent) L j six fit
    (scalarPorts (header w L j)) (header w L i) m₁ (header_val L j fit) live (Nat.zero_le _) targetFit
  have successor : Scalars.Present (.terminal v.outputExponent) (Fintype.card (v.pass.next v.term).Base)
      v.outputLanes (header w L j) m₂ := h2.2.2.2.1
  have before := span L i
  rw [next] at before
  have zeroLe := levelStart_mono L (Nat.zero_le i.val)
  let z : Fin L.levels := ⟨0, by have := i.isLt; omega⟩
  have zeroRoom : levelStart L 0+L.shape.scalarFields < 2^w := fit_fields L z fit
  have oldRoom := fit_fields L i fit
  have newRoom := fit_fields L j fit
  have c₁ : DescriptorHeads.CountsAt (header w L 0) m₁ V₀ D₀ lanes₀ := by
    apply keep_counts h₀
    intro t
    by_cases eqn : i.val = 0
    · have hsame := counts_agree (present_counts input) (present_counts live) t
      simpa only [eqn] using hsame
    · have le := levelStart_mono L (show 1 ≤ i.val by omega)
      have sep : levelStart L 0+L.shape.scalarFields ≤ levelStart L 1 := span L 0
      rw [address_val L 0 t.val (by have := t.isLt; omega)]
      exact h1.2.2.2.2.1 _ (.inl (by have := t.isLt; omega))
  have c₂ : DescriptorHeads.CountsAt (header w L 0) m₂ V₀ D₀ lanes₀ := by
    apply keep_counts c₁
    intro t
    rw [address_val L 0 t.val (by have := t.isLt; omega)]
    exact h2.2.2.2.2.1 _ (.inl (by have := t.isLt; omega))
  have head := heads_run L j m₂ fit (present_counts successor) c₂ hP
  have outSlots : Fintype.card (v.pass.next v.term).Base * 2^v.outputLanes * 2^v.outputExponent = v.outputSlots := by
    rw [SelectedLevel.outputSlots,SelectedLevel.outputSites,State.positions,Fintype.card_prod,
      Fintype.card_congr (bitWordFinEquiv _),Fintype.card_fin]
  refine ⟨h1,h2,outSlots ▸ head,?_,?_,?_,?_⟩
  · apply published_of_present L i six fit v m₃
    apply keep_present live
    intro t
    rw [address_val L i t.val (by have := t.isLt; omega)]
    exact (head.outside _ (.inl (by have := t.isLt; omega))).trans
      (h2.2.2.2.2.1 _ (.inl (by have := t.isLt; omega)))
  · apply keep_present successor
    intro t
    rw [address_val L j t.val (by have := t.isLt; omega)]
    exact head.outside _ (.inl (by have := t.isLt; omega))
  · intro t
    rw [← counts_agree h₀ c₂ t]
    exact head.outside _ (.inl (by
      rw [address_val L 0 t.val (by have := t.isLt; omega)]
      have := t.isLt; omega))
  · intro x hx hy hz
    exact (head.outside _ hz).trans ((h2.2.2.2.2.1 _ hy).trans (h1.2.2.2.2.1 _ hx))

end CompressorRecords.BlockHeaderRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshTraversalHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Refresh operands at a completed DFS node

The persistent state names the input level header. Public operands zero, one and two
name the owner site, popped parent node, and current level header. The sole child is
read through the parent row pointer. The parent node uses the canonical inverse-slot
and width columns named by the current header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TraversalHeaders

open BurstRAM PhaseRecipe Compression Compression.Refresh Compression.DegreeRefresh NewSlots
open OperandInputs RefreshMapOperands PairSimulation PairSimulation.NodeArguments DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

variable (s : LevelRecipe.Shape) {g : ℕ} (X : State s.a (s.a + g))
  (p : (X.Base × BitWord g) × Fin (2 ^ s.a)) (P : SlotGraph (Fin (2 ^ s.a)) s.dH)
  (hD : 1 < 2 ^ s.a) (hd : s.dH + 1 ≤ 2 ^ s.a₀)
  (internal : X.Base × BitWord g → Fin (2 ^ s.a) × Fin s.dH → ℕ)
  (A : Arena) (T U : IncidenceDirectory w) (C : LevelRecipe.Context w)

private theorem header_before {L : Layout} {i j : ℕ} (order : i < j) :
    levelStart L i + levelHeaderWords L ≤ levelStart L j := by
  refine le_trans ?_ (levelStart_mono L order)
  unfold levelStart; rw [Nat.succ_mul]; unfold levelWords; omega

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f} {v : SelectedLevel B f hf}

/-- The scalar relabel and successor publisher retain the old pointers and produce
the new incidence/table heads in the same memory. -/
theorem headBanks_of_substep {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    {rows : ℕ} {m : Memory w} (run : BlockHeaderRun.Substep v L i j six m)
    (order : i.val < j.val) (old : HeadBank L i rows m) :
    HeadBank L i rows (BlockHeaderRun.finalMemory v L i j m) ∧
      HeadBank L j v.outputSlots (BlockHeaderRun.finalMemory v L i j m) := by
  refine ⟨old.keep_pointers ?_, ⟨run.heads.incidence, run.heads.tables⟩⟩
  have span := header_before (L := L) order
  intro n lower upper
  apply run.outside
  all_goals omega

end CompressorRecords.PortRefresh.TraversalHeaders

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCurrentGraph
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The current graph at a selected compression boundary

A boundary carries the actual terminal scalars and the packed incidence
columns of its current state. The initial position count is retained at
level zero. Publishing the next header preserves the current graph's old
incidence columns, even at the first shrinking substep.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CurrentGraph

open BurstRAM Compression DescriptorSpace BlockHeaderRun PortRefresh.TraversalHeaders SourceTransport
open scoped Fin.CommRing

variable {w a g : ℕ}

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (keep_counts)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (keep_present)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (address_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace (incidence_end_le)

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {f : B.Entry → R} {hf : B.IsSolution f}

/-- The stored current state supplies the source data of all three physical
header bursts. The old graph and the new head bank coexist in their output. -/
theorem Current.publish_oai {L : Layout} {n : ℕ} (v : SelectedLevel B f hf) (old new : Fin L.levels)
    {m : Memory w} (cur : Current L old v.input n m) (next : old.val+1=new.val)
    (six : 6 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w)
    (size : IncidenceDirectory.slotCount v.input ≤ slotCapacity L)
    (sites : v.input.positions < 2^w) (degree : slotDegree S < 2^w) :
    let out := finalMemory v L old new m
    Substep v L old new six m ∧
      (packedIncidence L w old (IncidenceDirectory.slotCount v.input)).Represents v.input out ∧
      HeadBank L old (IncidenceDirectory.slotCount v.input) out ∧ HeadBank L new v.outputSlots out := by
  obtain ⟨V,D,lanes,cnt,hpos⟩ := cur.startup.counts
  have run := substep_run v L old new next six fit m cur.terminal cnt hpos sites degree
  have banks := headBanks_of_substep run (by omega) cur.heads
  refine ⟨run,incidence_keep L old v.input fit size cur.incidence ?_,banks⟩
  intro x low high
  have nextAddr := incidence_end_le L old
  rw [next] at nextAddr
  have lower : levelStart L old+6 ≤ incidenceStart L old := by unfold incidenceStart levelHeaderWords; omega
  exact run.outside x (.inr (lower.trans low)) (.inl (high.trans_le nextAddr))
    (.inl ((high.trans_le nextAddr).trans_le (Nat.le_add_right ..)))


end CompressorRecords.CurrentGraph

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.CurrentGraph.Current.publish_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.CurrentGraph.Current.publish_oai.{u_1, u_2}
