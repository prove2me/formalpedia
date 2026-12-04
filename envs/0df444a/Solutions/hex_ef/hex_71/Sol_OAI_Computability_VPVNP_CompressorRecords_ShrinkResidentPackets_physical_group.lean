-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.physical_group
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:47.89544+00:00
-- url     : https://prove2.me/submissions/07505796-4af0-47ad-8363-1322f5b7833f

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
import Definitions.hex_e2.hex_fa.Def_OAIQ684E037
import Theorems.hex_b0.hex_65.Thm_OAI_Computability_VPVNP_CompressorRecords_BlockProgram_directory_rows
import Theorems.hex_f7.hex_1a.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkResidentDirectory_absolute_address
import Theorems.hex_66.hex_75.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkResidentDirectory_role_address

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounded incidence lists in the descriptor scans

The third scan of Appendix E appends old-position and role identifiers to bounded lists at
their new owners. In the first scan the same operation records members of each wire bundle.
The arrays store the count and the contiguous identifier slots separately. The code below
executes one insertion in the burst RAM. Its three external probes and seven instructions
are independent of the payload width described by the identifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- Under the row address bounds, the post-state represents the old list followed by the
new identifier, in the order in which the outer scan visits its incidences. -/
theorem appendRecord_represents {mem : Memory w} {count row cap value : Word w}
    {xs : List (Word w)} (hrep : rowRepresents mem count row xs)
    (hcap : xs.length < cap.val) (hfit : row.val + cap.val ≤ 2 ^ w)
    (hdisjoint : count.val < row.val ∨ row.val + cap.val ≤ count.val) :
    rowRepresents
      (writeMemory (writeMemory mem (row + mem count.val) value)
        count (mem count.val + 1)) count row (xs ++ [value]) := by
  obtain ⟨hlen, hvals⟩ := hrep
  have hadd : (row + mem count.val).val = row.val + xs.length := by
    rw [Fin.val_add, hlen, Nat.mod_eq_of_lt (by omega)]
  have hplus : (mem count.val + 1).val = xs.length + 1 := by
    have hv := cap.isLt
    have h1 : 1 % (2^w) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, Fin.val_one' _, h1, hlen, Nat.mod_eq_of_lt (by omega)]
  constructor
  · simp [writeMemory, hplus]
  · intro i
    have hi : i.val < xs.length + 1 := by simpa using i.isLt
    have hne : row.val + i.val ≠ count.val := by omega
    simp only [writeMemory, ite_eq_right hne]
    by_cases hpre : i.val < xs.length
    · have hx : row.val + i.val ≠ (row + mem count.val).val := by omega
      rw [ite_eq_right hx, List.getElem_append_left hpre]
      exact hvals ⟨i.val, hpre⟩
    · have hi' : i.val = xs.length := by omega
      have he : row.val + i.val = (row + mem count.val).val := by omega
      rw [ite_eq_left he, List.getElem_append_right (by omega)]
      simp [hi']

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning the placement array into local preimage lists

In the third scan of Appendix E, the selected layout has assigned each old site to one
new owner. Visit the old sites in index order. One fixed RAM call reads the selected
owner, appends the old site's index to that owner's bounded list, and returns the next
old index in the persistent state. The call rejects a malformed owner or an exhausted
row. The local traversal of §13 then has all immediate preimages in directly addressed
order, even when the same old vertex supplied several distinct motif roles.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem collectPreimage_trace (pub : Fin 6 → Word w) (i : Word w) (regs : Regs w 7)
    (mem : Memory w) (hi : i < pub 0) (ho : ownerAt pub mem i < pub 2)
    (hcap : mem (countAt pub (ownerAt pub mem i)).val < pub 4) :
    ∃ rs, trace pub i collectPreimage regs mem =
      some (collectEvents pub mem i, rs, collectUpdate pub mem i) ∧ rs 3 = i + 1 := by
  unfold ownerAt countAt at *
  simp (config := { decide := true }) [collectPreimage, prepareRow, appendRecord, trace,
    Op.effect, BinaryOp.eval, Function.update, hi, ho, hcap, collectEvents, collectUpdate,
    ownerAt, countAt, rowAt]
  exact ⟨⟨rfl, rfl⟩, rfl⟩

theorem collectPreimage_invalid (pub : Fin 6 → Word w) (i : Word w) (regs : Regs w 7)
    (mem : Memory w) (h : ¬(i < pub 0 ∧ ownerAt pub mem i < pub 2 ∧
      mem (countAt pub (ownerAt pub mem i)).val < pub 4)) :
    trace pub i collectPreimage regs mem = none := by
  unfold ownerAt countAt at h
  by_cases hi : i < pub 0 <;>
    by_cases ho : mem (pub 1 + i).val < pub 2 <;>
    simp (config := { decide := true }) [collectPreimage, prepareRow, appendRecord, trace,
      Op.effect, BinaryOp.eval, Function.update, hi, ho] at h ⊢
  simp [not_lt_of_ge h]

/-- The physical write log implements precisely the two updates used in the next call. -/
theorem after_collectEvents (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w) :
    after mem (collectEvents pub mem i) = collectUpdate pub mem i := rfl

theorem collectEvents_work (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w) :
    (collectEvents pub mem i).length = 22 ∧ countProbes (collectEvents pub mem i) = 4 := by
  exact ⟨rfl, rfl⟩

/-- A scan visit through the fixed native table, starting with zeroed private state. -/
theorem collectPreimage_native (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w)
    (hi : i < pub 0) (ho : ownerAt pub mem i < pub 2)
    (hcap : mem (countAt pub (ownerAt pub mem i)).val < pub 4) :
    let M := (template collectPreimage 3).instantiate w pub
    execute M.program 23 (M.program.start i) mem [] =
      some ⟨collectEvents pub mem i, some (i + 1)⟩ := by
  obtain ⟨rs, ht, hrs⟩ := collectPreimage_trace pub i (fun _ => 0) mem hi ho hcap
  let M := (template collectPreimage 3).instantiate w pub
  change execute M.program (1 + collectPreimage.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hrs]

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPreimageScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The preimage-list pass of the descriptor builder

Store the selected placement in increasing old-site order, followed by a count per new
site and a rectangular array of bounded preimage lists. The native visit from
`CompressorRecordPreimages` appends one old-site identifier to exactly its selected row.
The complete pass builds the placement fibers in scan order using five calls-plus-probes
per old site, starting with a zero count in each new-site row.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem preimagePrefix_succ (place : Word w → Word w) (owner : Word w) (k : ℕ) :
    preimagePrefix place owner (k + 1) =
      preimagePrefix place owner k ++ (if place (Fin.ofNat (2 ^ w) k) = owner then [(Fin.ofNat (2 ^ w) k)] else []) := by
  simp only [preimagePrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil,
    List.filter_append, List.filter_cons, List.filter_nil, beq_iff_eq]

private theorem preimagePrefix_mono (place : Word w → Word w) (owner : Word w) :
    Monotone (fun k => (preimagePrefix place owner k).length) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [preimagePrefix_succ, List.length_append]
  omega

/-- A valid row of a different owner is disjoint from the current owner's row. -/
private theorem rows_apart {pub : Fin 6 → Word w} (a : RowRegions pub)
    {v u : Word w} (hv : v < pub 2) (hu : u < pub 2) (hne : v ≠ u) :
    (rowAt pub v).val + (pub 4).val ≤ (rowAt pub u).val ∨
    (rowAt pub u).val + (pub 4).val ≤ (rowAt pub v).val := by
  rw [rowAt_val a hv, rowAt_val a hu]
  have hn : v.val ≠ u.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hn with h | h
  · left
    have hh := Nat.mul_le_mul_right (pub 4).val (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    omega
  · right
    have hh := Nat.mul_le_mul_right (pub 4).val (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at hh
    omega

private theorem count_before_row {pub : Fin 6 → Word w} (a : RowRegions pub)
    {u v : Word w} (hu : u < pub 2) (hv : v < pub 2) :
    (countAt pub u).val < (rowAt pub v).val := by
  rw [countAt_val a hu, rowAt_val a hv]
  change u.val < (pub 2).val at hu
  have := a.countsBeforeRows
  omega

theorem preimagesAt_step {pub : Fin 6 → Word w} (a : RowRegions pub) {place : Word w → Word w}
    (legal : ∀ i : Word w, i < pub 0 → place i < pub 2)
    (capacity : ∀ v : Word w, v < pub 2 →
      (preimagePrefix place v (pub 0).val).length ≤ (pub 4).val)
    {i : Word w} (hi : i < pub 0) {mem : Memory w} (h : PreimagesAt pub place mem i.val) :
    ownerAt pub mem i < pub 2 ∧ mem (countAt pub (ownerAt pub mem i)).val < pub 4 ∧
      PreimagesAt pub place (collectUpdate pub mem i) (i.val + 1) := by
  let v := place i
  have hv : v < pub 2 := legal i hi
  have howner : ownerAt pub mem i = v := h.owners i hi
  have row := h.rows v hv
  have hi' : i.val + 1 ≤ (pub 0).val := hi
  have hiCast : Fin.ofNat (2 ^ w) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hprefix : preimagePrefix place v (i.val + 1) = preimagePrefix place v i.val ++ [i] := by
    rw [preimagePrefix_succ, hiCast, ite_eq_left (show place i = v from rfl)]
  have hlen : (preimagePrefix place v i.val).length < (pub 4).val := by
    have hh := (preimagePrefix_mono place v hi').trans (capacity v hv)
    simp only [hprefix, List.length_append, List.length_singleton] at hh
    omega
  have hcap : (mem (countAt pub v).val).val < (pub 4).val := row.1.trans_lt hlen
  refine ⟨howner ▸ hv, howner ▸ hcap, ?_⟩
  let addr := rowAt pub v + mem (countAt pub v).val
  have haddr : addr.val = (rowAt pub v).val + (mem (countAt pub v).val).val := by
    have := row_fits a hv
    rw [show addr = _ from rfl, Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  have hwrite : collectUpdate pub mem i =
      writeMemory (writeMemory mem addr i) (countAt pub v) (mem (countAt pub v).val + 1) := by
    simp [collectUpdate, howner, addr]
  rw [hwrite]
  constructor
  · intro j hj
    have hstart := a.ownersBeforeCounts
    change j.val < (pub 0).val at hj
    have hbefore : (pub 1 + j).val < (countAt pub v).val := by
      rw [countAt_val a hv, Fin.val_add, Nat.mod_eq_of_lt (by have := (pub 3).isLt; omega)]
      omega
    have hrow := count_before_row a hv hv
    simpa [ownerAt, writeMemory, hbefore.ne, show (pub 1 + j).val ≠ addr.val by omega]
      using h.owners j hj
  · intro u hu
    by_cases he : u = v
    · subst u
      rw [hprefix]
      exact appendRecord_represents row hlen (row_fits a hv) (Or.inl (count_before_row a hv hv))
    · rw [preimagePrefix_succ, hiCast, ite_eq_right (Ne.symm he), List.append_nil]
      have hca : (countAt pub u).val ≠ (countAt pub v).val := by
        rw [countAt_val a hu, countAt_val a hv]
        exact fun hh => he (Fin.ext (Nat.add_left_cancel hh))
      have hur := count_before_row a hu hv
      have huc := count_before_row a hv hu
      obtain ⟨hl, hvals⟩ := h.rows u hu
      constructor
      · simpa [writeMemory, hca, show (countAt pub u).val ≠ addr.val by omega] using hl
      · intro b
        have hb := (preimagePrefix_mono place u (Nat.le_of_lt hi)).trans (capacity u hu)
        change (preimagePrefix place u i.val).length ≤ (pub 4).val at hb
        have hbl := b.isLt
        have hrows := rows_apart a hu hv he
        simpa [writeMemory, show (rowAt pub u).val + b.val ≠ (countAt pub v).val by omega,
          show (rowAt pub u).val + b.val ≠ addr.val by omega] using hvals b

/-- All calls of the actual preimage pass, starting at any valid intermediate cursor.
The final memory contains the complete ordered fibers through the resulting cursor. -/
theorem collectPreimages_run {pub : Fin 6 → Word w} (a : RowRegions pub)
    {place : Word w → Word w} (legal : ∀ i : Word w, i < pub 0 → place i < pub 2)
    (capacity : ∀ v : Word w, v < pub 2 →
      (preimagePrefix place v (pub 0).val).length ≤ (pub 4).val)
    {mem : Memory w} {k : ℕ} (h : PreimagesAt pub place mem k)
    (steps : ℕ) (hb : k + steps ≤ (pub 0).val) :
    let M := (template collectPreimage 3).instantiate w pub
    ∃ rs, runSegment M.program 23 (some (Fin.ofNat (2^w) k)) mem (List.replicate steps []) = some rs ∧
      PreimagesAt pub place (after mem (eventLog rs)) (k + steps) ∧
      rs.length = steps ∧ ∀ r ∈ rs, r.events.length = 22 ∧ countProbes r.events = 4 := by
  let M := (template collectPreimage 3).instantiate w pub
  induction steps generalizing k mem with
  | zero => exact ⟨[], rfl, h, rfl, by simp⟩
  | succ s ih =>
    let i := Fin.ofNat (2 ^ w) k
    have hmax := (pub 0).isLt
    have hval : i.val = k := Nat.mod_eq_of_lt (by omega)
    have hi : i < pub 0 := by change i.val < _; omega
    obtain ⟨ho, hcap, hnext⟩ := preimagesAt_step a legal capacity hi (hval ▸ h)
    have h1 : 1 % (2^w) = 1 := Nat.mod_eq_of_lt (by omega)
    have hnexti : i + 1 = Fin.ofNat (2^w) (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one' _, h1, hval]
      rfl
    let es := collectEvents pub mem i
    let r : Report w := ⟨es, some (i + 1)⟩
    obtain ⟨rs, hrun, hrows, hlength, hcounts⟩ := ih (k := k + 1) (hval ▸ hnext) (by omega)
    refine ⟨r :: rs, ?_, ?_, by simp [hlength], ?_⟩
    · change runSegment M.program 23 (some i) mem (List.replicate (s+1) []) = _
      rw [List.replicate_succ, runSegment, collectPreimage_native pub mem i hi ho hcap]
      simp only [M, r, es, after_collectEvents, hnexti, hrun, Option.map_some]
    · have hm : after mem (eventLog (r :: rs)) = after (collectUpdate pub mem i) (eventLog rs) := by
        change List.foldl update mem (es ++ eventLog rs) = _
        rw [List.foldl_append]
        rfl
      simpa [hm, Nat.add_assoc, Nat.add_comm 1 s] using hrows
    · intro rep hr
      rcases List.mem_cons.mp hr with rfl | hs
      · exact collectEvents_work pub mem i
      · exact hcounts rep hs

/-- In particular the pass uses exactly one call and four external probes per old site. -/
theorem preimagePass_cost {rs : List (Report w)} (h : ∀ r ∈ rs, countProbes r.events = 4) :
    RAMBuckets.cost (fun r : Report w => countProbes r.events) rs = 5 * rs.length := by
  induction rs with
  | nil => simp [RAMBuckets.cost]
  | cons r rs ih =>
    rw [RAMBuckets.cost, h r (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      List.length_cons, Nat.mul_succ]
    omega

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelCalendar
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online controller for repeated descriptor phases

The finite controller contains the planner tags for an initial sequence and
for one compression block. On each entry it reads the current ordinal and
the total number of phases. A quotient and remainder recover the current
block and its phase. The controller writes the planner tag and returns the address of the
current block header. The subsequent row launch increments the ordinal.
At the total it accepts. The same finite instruction table serves every block count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Schedule.LevelCalendar

open BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w d : ℕ}

theorem Calendar.block_phase (A : Calendar d) (t : ℕ) (i : Fin A.block.length) :
    A.phase (A.initial.length + t*A.block.length+i.val) = A.initial.length+i.val ∧
    A.level (A.initial.length + t*A.block.length+i.val) = t := by
  have hi := i.isLt
  simp only [Calendar.phase, Calendar.level, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_mod_of_lt hi]
  simp only [show ¬ A.initial.length+(t*A.block.length+i.val) < A.initial.length by omega, ↓reduceIte]
  rw [Nat.mul_comm t, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
  trivial

end CompressorRecords.Schedule.LevelCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsLevelFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical header operands for online compressor recipes

Each recipe enters at the first level of its block. A fixed substep offset
and the runtime level stride select the input or output header. Scalar,
incidence, and scratch-array operands use the published pointer cells. The
directory holds exactly the rows visited by the calendar, which may occupy
less space than the polynomial bound reserved in the capacity calculation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.LevelFields

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe DescriptorSpace
open scoped Fin.CommRing

variable {w : ℕ}

variable {L : DescriptorSpace.Layout} {first : ℕ} {pub : Fin 5 → Word w} {state : Word w}
    {m : Memory w}

theorem eval_table (e : Entry L first pub state m) (step : ℕ) (j : Fin L.shape.tables)
    (room : (tableHead L) (first + step) j < 2 ^ w) :
    (table L.shape step j).eval pub state m = m ((tableHead L) (first+step) j) := by
  simpa only [table,tableHead,Nat.add_assoc] using eval_scalar e step (L.shape.scalarFields+6+j.val)
    (by simpa only [tableHead,Nat.add_assoc] using room)

theorem eval_calendar_entry {d : ℕ} (A : Schedule.LevelCalendar.Calendar d) (pub : Fin 5 → Word w)
    (m : Memory w) (L : DescriptorSpace.Layout)
    (dir : pub 1 = ((directoryBase L) : Word w)) (pitch : A.rowPitch = L.shape.arity + 3)
    (total : m (pub 3).val = ((directoryRows L) : Word w))
    (strideEq : m (pub 1 - 1).val = ((levelWords L) : Word w)) :
    Entry L (A.levelsPerBlock*A.level (m (pub 2).val).val) pub
      (Schedule.LevelCalendar.header A pub m) m := by
  refine ⟨?_,strideEq⟩
  unfold Schedule.LevelCalendar.header
  rw [dir, pitch, total, ← dir, strideEq, dir]
  simp only [levelStart, levelsBase, Nat.cast_add, Nat.cast_mul]
  ring

end CompressorRecords.LevelFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling a finite block of native scans

Each phase contains its worker and exactly the expressions for that worker's
public bank. The phase's position in the program determines the tag written
by its planner. The initial sequence and one complete block determine the
instruction table. The number of repeated blocks enters through the runtime
row count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe PrimedStackRAM Schedule
open scoped Fin.CommRing

theorem publish_native {w : ℕ} (dest value : Expr) (pub : Fin 2 → Word w) (s : Word w)
    (m : Memory w) :
    let M := ((publish dest value).worker.table.instantiate w pub).program
    let es := [.tick,.tick,.tick,.write (pub 0) (pub 1),.tick,.tick]
    execute M 7 (M.start s) m [] = some ⟨es,some (s+1)⟩ ∧
      after m es = writeMemory m (pub 0) (pub 1) ∧ countProbes es = 1 ∧ choiceBits es = [] := by
  refine ⟨?_,rfl,rfl,rfl⟩
  change execute ((PrimedStackRAM.template put 0).instantiate w pub).program (1+put.length)
    ⟨((PrimedStackRAM.template put 0).instantiate w pub).entry,s,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template,run_eq_trace]
  rfl

namespace Script

variable (A : Script)

theorem calendar_total (t : ℕ) : (Schedule.Online.calendar A.plan).total t =
    A.initial.length+t*A.block.length := by
  simp [Schedule.Online.calendar, Schedule.LevelCalendar.recipeCalendar,
    Schedule.LevelCalendar.Calendar.total]

theorem block_phase (t : ℕ) (j : Fin A.block.length) :
    (Schedule.Online.calendar A.plan).phase (A.initial.length+t*A.block.length+j.val) =
      (j.natAdd A.initial.length).val ∧
    (Schedule.Online.calendar A.plan).level (A.initial.length+t*A.block.length+j.val) = t := by
  let K := Schedule.Online.calendar A.plan
  have hb : K.block.length = A.block.length :=
    by simp [K,Schedule.Online.calendar,Schedule.LevelCalendar.recipeCalendar]
  have hi : K.initial.length = A.initial.length :=
    by simp [K,Schedule.Online.calendar,Schedule.LevelCalendar.recipeCalendar]
  simpa only [hb,hi,Fin.val_cast,Fin.val_natAdd] using K.block_phase t (j.cast hb.symm)

end Script

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePreparation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the interval-scan workspace

The workspace consists, in order, of two totals, two incidence-count arrays
and two field-start arrays. A single clearing sweep initializes both totals
and both count arrays. Two prefix sweeps then produce the starts from the
original external width arrays. The pair records begin immediately after this
workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SliceRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem clearVisit_native (base i : Word w) (mem : Memory w) :
    let M := (template clearOps 0).instantiate w (fun _ => base)
    execute M.program 8 (M.program.start i) mem [] = some (clearReport base i) := by
  let M := (template clearOps 0).instantiate w (fun _ => base)
  change execute M.program (1 + clearOps.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace]
  simp (config := { decide := true }) [clearOps, trace, Op.effect, BinaryOp.eval,
    Function.update, clearReport]
  rfl

/-- The clearing segment starts from arbitrary memory and writes each visited
cell once. All addresses outside its interval retain their original contents. -/
theorem clearPass_run (base : Word w) (n : ℕ) (hfit : base.val + n ≤ 2^w)
    (hlen : n < 2^w) (mem : Memory w) :
    let M := (template clearOps 0).instantiate w (fun _ => base)
    ∃ rs, runSegment M.program 8 (some 0) mem (List.replicate n []) = some rs ∧
      (∀ x, base.val ≤ x → x < base.val + n → after mem (eventLog rs) x = 0) ∧
      (∀ x, (x < base.val ∨ base.val + n ≤ x) → after mem (eventLog rs) x = mem x) ∧
      endState (some 0) rs = some (Fin.ofNat (2^w) n) ∧ rs.length = n ∧
      ∀ r ∈ rs, r.probes = 1 ∧ r.events.length + 1 = 8 := by
  let M := (template clearOps 0).instantiate w (fun _ => base)
  induction n with
  | zero => exact ⟨[], rfl, fun _ _ _ => by omega, fun _ _ => rfl, rfl, rfl, by simp⟩
  | succ n ih =>
    let i := Fin.ofNat (2^w) n
    have hi : i.val = n := Nat.mod_eq_of_lt (by omega)
    have ha : (base + i).val = base.val + n := by
      rw [Fin.val_add, hi, Nat.mod_eq_of_lt (by omega)]
    have he : i + 1 = Fin.ofNat (2^w) (n+1) := by
      apply Fin.ext
      rw [Fin.val_add, hi, Fin.val_one', Nat.mod_eq_of_lt (show 1 < 2^w by omega)]
      rfl
    obtain ⟨rs,hr,hzero,hout,hend,hℓ,hcost⟩ := ih (by omega) (by omega)
    let r := clearReport base i
    have hm : after mem (eventLog (rs ++ [r])) =
        writeMemory (after mem (eventLog rs)) (base + i) 0 := by
      simp only [eventLog, List.flatMap_append, after, List.foldl_append]
      rfl
    refine ⟨rs ++ [r], ?_, ?_, ?_, ?_, by simp [hℓ], ?_⟩
    · rw [List.replicate_succ', PrimedSchedule.runSegment_append, hr]
      simp only [Option.bind_some, hend, runSegment, clearVisit_native, Option.map_some]
      rfl
    · intro x h₁ h₂
      rw [hm]
      by_cases hx : x = base.val + n
      · simp [writeMemory, ha, hx]
      · simpa [writeMemory, ha, hx] using hzero x h₁ (by omega)
    · intro x hx
      rw [hm]
      simpa [writeMemory, ha, show x ≠ base.val + n by omega] using hout x (by omega)
    · rw [endState_append]
      change some (i + 1) = _
      rw [he]
    · intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact hcost _ h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨rfl,rfl⟩

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The persistent cursor and memory frame of the preimage pass

Every successful call checks the owner and the current row length before its two
writes. Thus a scan in one descriptor level preserves other levels' tables, even
when the initial contents of the latter are arbitrary. The persistent cursor
advances once per call, including in a partial scan.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem collectPreimage_reject (pub : Fin 6 → Word w) (mem : Memory w) (i : Word w)
    (bad : ¬ (i < pub 0 ∧ ownerAt pub mem i < pub 2 ∧ mem (countAt pub (ownerAt pub mem i)).val < pub 4)) :
    let M := (template collectPreimage 3).instantiate w pub
    execute M.program 23 (M.program.start i) mem [] = none := by
  change execute ((template collectPreimage 3).instantiate w pub).program (1 + collectPreimage.length)
    ⟨_, i, fun _ => 0, fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace, collectPreimage_invalid pub i _ mem bad]
  rfl

private theorem collectUpdate_frame {pub : Fin 6 → Word w} (regions : RowRegions pub)
    (mem : Memory w) (i : Word w) (ho : ownerAt pub mem i < pub 2)
    (hcap : mem (countAt pub (ownerAt pub mem i)).val < pub 4) (addr : ℕ)
    (outside : OutsidePreimageWrites pub addr) : collectUpdate pub mem i addr = mem addr := by
  let owner := ownerAt pub mem i
  let length := mem (countAt pub owner).val
  change owner.val < (pub 2).val at ho
  change length.val < (pub 4).val at hcap
  have hc := regions.countsBeforeRows
  have hf := regions.rowsFit
  have hb := (pub 5).isLt
  have hcval : (countAt pub owner).val = (pub 3).val + owner.val := by
    rw [countAt, Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  have hmul := Nat.mul_le_mul_right (pub 4).val (Nat.succ_le_of_lt ho)
  rw [Nat.succ_mul] at hmul
  have hrval : (rowAt pub owner + length).val = (pub 5).val + owner.val * (pub 4).val + length.val := by
    rw [Fin.val_add, rowAt, Fin.val_add, Fin.val_mul, Nat.add_mod_mod,
      Nat.mod_eq_of_lt (show (pub 5).val + owner.val * (pub 4).val < 2^w by omega),
      Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hcount, hrow⟩ := outside
  have ha : addr ≠ (countAt pub owner).val := by rw [hcval]; omega
  have hd : addr ≠ (rowAt pub owner + length).val := by rw [hrval]; omega
  change writeMemory (writeMemory mem (rowAt pub owner + length) i) (countAt pub owner) (length+1) addr = _
  simp only [writeMemory, ite_eq_right ha, ite_eq_right hd]

/-- Any successful native scan retains its exact end cursor and preserves each
address outside the two writable intervals. This applies directly to the reports
produced by `collectPreimages_run`. -/
theorem collectPreimages_cursor_frame {pub : Fin 6 → Word w} (regions : RowRegions pub)
    {mem : Memory w} {k steps : ℕ} {rs : List (Report w)}
    (hrun : runSegment ((template collectPreimage 3).instantiate w pub).program 23
      (some (Fin.ofNat (2^w) k)) mem (List.replicate steps []) = some rs) :
    endState (some (Fin.ofNat (2^w) k)) rs = some (Fin.ofNat (2^w) (k+steps)) ∧
      ∀ addr, OutsidePreimageWrites pub addr → after mem (eventLog rs) addr = mem addr := by
  induction steps generalizing k mem rs with
  | zero =>
    change some [] = some rs at hrun
    cases hrun
    exact ⟨rfl, fun _ _ => rfl⟩
  | succ steps ih =>
    let i := Fin.ofNat (2^w) k
    let owner := ownerAt pub mem i
    let valid := i < pub 0 ∧ owner < pub 2 ∧ mem (countAt pub owner).val < pub 4
    rw [List.replicate_succ, runSegment] at hrun
    by_cases h : valid
    · obtain ⟨hi, ho, hcap⟩ := h
      rw [collectPreimage_native pub mem i hi ho hcap] at hrun
      have hnext : i + 1 = Fin.ofNat (2^w) (k+1) := by
        apply Fin.ext
        simp [i, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
      simp only [after_collectEvents, hnext, Option.map_eq_some_iff] at hrun
      obtain ⟨tail, htail, rfl⟩ := hrun
      obtain ⟨hs, hf⟩ := ih htail
      refine ⟨?_, ?_⟩
      · change endState (some (Fin.ofNat (2^w) (k+1))) tail = _
        rw [hs, show k+1+steps = k+(steps+1) by omega]
      · intro addr ha
        change ((collectEvents pub mem i ++ eventLog tail).foldl update mem) addr = _
        rw [List.foldl_append]
        exact (hf addr ha).trans (collectUpdate_frame regions mem i ho hcap addr ha)
    · rw [collectPreimage_reject pub mem i h] at hrun
      cases hrun

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected layout, placement, role and child-directory visits

The two scores and chosen layout bit follow the strided term array.
Four placement columns and the absolute arc role rows follow. The
preimage collector appends old sites in their numeric order after clearing
a counter for each new site. The one-shot score stages return cursor one
after writing their result to its designated cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPlan

open BurstRAM BurstRAM.PrivateRAM Compression BlockPlanner PhaseRecipe PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

variable (I : Inputs)

theorem visits_length (a : ℕ) : (visits I a).length = 14 := by simp [visits]

end CompressorRecords.SelectedPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBlockInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Connecting the shrinking passes to the fixed block

A single persistent arena starts with the two greedy directories. The
ranked AB and CD inputs determine the fused motif worker's term addresses.
The stored terms determine the score, selected placement, arc roles and
child directory. All later slot visitors read the same common layout bit.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkBlockInputs

open BurstRAM PhaseRecipe BlockPlanner Compression Compression.ShrinkMotif

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  (F : DescriptorSpace.Shape) (i : Fin S.steps)

theorem beforeSlices_length (origin : Expr) : (beforeSlices B F i origin).length = 36 := by
  simp only [beforeSlices, List.length_append, BlockHeaderPlan.substep_length,
    GreedyLevelPlan.visits_length,
    ShrinkBundlePlan.visits_length,termVisits_length,SelectedPlan.visits_length]

end CompressorRecords.ShrinkBlockInputs

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Chronological source kernels in external memory

The native descriptor recipe consists of heterogeneous kernels, with
each segment starting from the data memory produced by the preceding one.
Packets retain the source ordinal, actual input memory and report list
when the online dispatcher inserts its control calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords
open BurstRAM

theorem SourceWalk.append {w : ℕ} {J : Type*} {source : J → Memory w → List (Report w) → Prop}
    {is js : List J} {m : Memory w} {rs ts : List (Report w)}
    (h : SourceWalk source is m rs) (h' : SourceWalk source js (after m (eventLog rs)) ts) :
    SourceWalk source (is++js) m (rs++ts) := by
  induction h with
  | done => exact h'
  | @next j is m xs ys hx _ ih =>
    rw [after_append] at h'
    simpa only [List.cons_append,List.append_assoc] using SourceWalk.next hx (ih h')

theorem SourceWalk.singleton {w : ℕ} {J : Type*} {source : J → Memory w → List (Report w) → Prop}
    {i : J} {m : Memory w} {rs : List (Report w)} (h : source i m rs) :
    SourceWalk source [i] m rs := by simpa using SourceWalk.next h (SourceWalk.done _)

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ordered resident hidden fields and maps of a shrinking history node

Each dense motif/type or motif/party ordinal is appended exactly once to its
packed owner. Reading the resulting row recovers the same restricted order
as the mathematical parser, including occurrences sharing a motif or owner.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkHistoryRows

open Compression Compression.PackingData BurstRAM PrimedStackRAM PairSimulation.LocalHistory PairSimulation.TraversalRows
open scoped Classical Fin.CommRing

variable {I J : Type} [Fintype I] [DecidableEq J] {w : ℕ}

open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

theorem directory_of_rows (old : Order I) (next : Order J) (place : I → J)
    (p : Fin 6 → Word w) (areas : RowRegions p) (ho : (p 0).val = old.length) (hn : (p 2).val = next.length)
    (mem : Memory w) (h : PreimagesAt p (encodedPlacement old.entries.symm next.entries.symm place) mem old.length) :
    Directory old next place p mem := by
  have oldFits := ho ▸ (p 0).isLt.le
  have newFits := hn ▸ (p 2).isLt.le
  have hv (v : J) : (siteWord w next v).val = (next.entries.symm v).val :=
    Nat.mod_eq_of_lt ((next.entries.symm v).isLt.trans_le newFits)
  have valid (v : J) : siteWord w next v < p 2 := by
    change (siteWord w next v).val < (p 2).val
    rw [hv,hn]
    exact (next.entries.symm v).isLt
  let physical := encodedPlacement (w := w) old.entries.symm next.entries.symm place
  have eq (v : J) := preimagePrefix_eq_orderedIds old next place physical
    (encodedPlacement_represents old next place oldFits newFits) oldFits newFits v
  have row (v : J) := h.rows (siteWord w next v) (valid v)
  constructor
  · intro v
    have h := (row v).1
    rw [countAt_val areas (valid v),hv,eq] at h
    simpa only [orderedIds,List.length_ofFn] using h
  · intro v j
    have h := (row v).2
    rw [eq] at h
    have a := h ⟨j.val,by simpa only [orderedIds,List.length_ofFn] using j.isLt⟩
    rw [rowAt_val areas (valid v),hv] at a
    simpa only [orderedIds,List.getElem_ofFn] using a

/-- Clear the chosen site's counters and append each dense occurrence through
the native four-probe collector. The row capacity follows from the typed
fiber cardinality, independently of the chosen layout and the bit assignments. -/
theorem build (old : Order I) (next : Order J) (place : I → J) (p : Fin 6 → Word w)
    (areas : RowRegions p) (ho : (p 0).val = old.length) (hn : (p 2).val = next.length)
    (hcap : ∀ v : J, Fintype.card {u : I // place u = v} ≤ (p 4).val) (mem : Memory w)
    (owner : ∀ i : Word w, i < p 0 → ownerAt p mem i = encodedPlacement old.entries.symm next.entries.symm place i) :
    ∃ cs rs, let mid := after mem (eventLog cs)
      let out := after mid (eventLog rs)
      runSegment ((template SliceRAM.clearOps 0).instantiate w (fun _ => p 3)).program 8
        (some 0) mem (List.replicate next.length []) = some cs ∧
      runSegment ((template collectPreimage 3).instantiate w p).program 23
        (some 0) mid (List.replicate old.length []) = some rs ∧
      Directory old next place p out ∧ cs.length=next.length ∧ rs.length=old.length ∧
      (∀ r ∈ cs, r.probes=1 ∧ r.events.length+1=8) ∧ (∀ r ∈ rs, r.probes=4 ∧ r.events.length+1=23) ∧
      (∀ j, OutsidePreimageWrites p j → out j = mem j) := by
  have hOld := ho ▸ (p 0).isLt
  have hNew := hn ▸ (p 2).isLt
  have upper := hn ▸ areas.countsBeforeRows
  obtain ⟨cs,clear,zero,frame,_,clen,cwork⟩ :=
    SliceRAM.clearPass_run (p 3) next.length (upper.trans (p 5).isLt.le) hNew mem
  let mid := after mem (eventLog cs)
  let phys := encodedPlacement (w := w) old.entries.symm next.entries.symm place
  have live (i : Word w) (hi : i < p 0) : ownerAt p mid i = phys i := by
    change mid (p 1+i).val = phys i
    have small : (p 1+i).val < (p 3).val := (Nat.mod_le ..).trans_lt
      ((Nat.add_lt_add_left hi _).trans_le areas.ownersBeforeCounts)
    rw [show mid (p 1+i).val = mem (p 1+i).val from frame _ (.inl small)]
    exact owner i hi
  have legal (i : Word w) (hi : i < p 0) : phys i < p 2 := by
    let j : Fin old.length := ⟨i.val,ho ▸ hi⟩
    have e : Fin.ofNat (2^w) j.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    change (encodedPlacement _ _ _ i).val < (p 2).val
    rw [← e,encodedPlacement_eq old.entries.symm next.entries.symm place hOld.le hNew.le j,hn]
    exact (next.entries.symm _).isLt
  have cap (v : Word w) (hv : v < p 2) : (preimagePrefix phys v (p 0).val).length ≤ (p 4).val := by
    let j : Fin next.length := ⟨v.val,hn ▸ hv⟩
    let site := next.entries j
    have eq : Fin.ofNat (2^w) (next.entries.symm site).val = v := by
      rw [show next.entries.symm site = j from Equiv.symm_apply_apply _ _]
      exact Fin.ext (Nat.mod_eq_of_lt v.isLt)
    rw [ho,← eq,encodedPlacement_rowLength old.entries.symm next.entries.symm place hOld.le hNew.le site]
    exact hcap site
  have start : PreimagesAt p phys mid 0 := by
    refine ⟨live,fun v hv => ?_⟩
    have addr := countAt_val areas hv
    have zz : mid (countAt p v).val = 0 := by
      apply zero
      · omega
      · have hh : v.val < (p 2).val := hv
        omega
    simp [rowRepresents,preimagePrefix,zz]
    exact fun i => Fin.elim0 i
  obtain ⟨rs,scan,rows,rlen,rwork⟩ := collectPreimages_run areas legal cap start old.length (by simp [ho])
  obtain ⟨_,rframe⟩ := collectPreimages_cursor_frame (k := 0) areas scan
  refine ⟨cs,rs,clear,scan,directory_of_rows old next place p areas ho hn _ (by simpa using rows),clen,rlen,cwork,?_,?_⟩
  · intro r hr
    exact ⟨(rwork r hr).2,by rw [(rwork r hr).1]⟩
  · intro j hj
    have hf := frame j (by simpa only [← hn] using hj.1)
    exact (rframe j hj).trans hf

end CompressorRecords.ShrinkHistoryRows

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentOwners
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native generation of the shrinking resident owner columns

A history cursor combines its motif number with either a party ordinal or an
absorbed edge type. The worker uses the sorted absolute-CD column and the
selected layout's A/B/D role words to write the owner at that cursor. It needs
two memory reads and one write.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ResidentOwners

open Compression Compression.ShrinkMotif BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable {w : ℕ}

theorem native (maps : Bool) (p : Fin 4 → Word w) (s : Word w) (m : Memory w) :
    let M := (worker maps).table.instantiate w p
    execute M.program (1+(code maps).length) (M.program.start s) m [] = some (report maps p s m) ∧
      after m (report maps p s m).events = writeMemory m (p 3+s) (m (roleAddr maps p m s).val) ∧
      countProbes (report maps p s m).events = 3 ∧ (report maps p s m).events.length = (code maps).length ∧
      choiceBits (report maps p s m).events = [] := by
  intro M
  refine ⟨?_,?_,?_,?_,?_⟩
  · change execute ((template (code maps) 0).instantiate w p).program (1+(code maps).length)
      ⟨((template (code maps) 0).instantiate w p).entry,s,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
    rw [execute_template,run_eq_trace]
    cases maps <;> rfl
  all_goals cases maps <;> rfl

end CompressorRecords.ResidentOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentsPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native planner rows for the six-party resident directories

Build hidden and map owner columns, clear their counters, append the dense
ordinals, and publish the six absolute heads in level header cells 30–35.
The chosen layout is read from the score comparison's actual output cell.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentsPlan

open BurstRAM BlockPlanner PhaseRecipe PrimedStackRAM ShrinkResidentLayout
open scoped Fin.CommRing

variable (I : SelectedPlan.Inputs) (first : Expr)

theorem visits_length (oldLevel absoluteCD : Expr) (a : ℕ) :
    (visits I first oldLevel absoluteCD a).length = 12 := by simp [visits,phases,publications]

section Words

variable {w : ℕ} (pub : Fin 5 → Word w) (st : Word w) (mem : Memory w) (L : Layout)
local notation "ev" => Expr.eval pub st mem

variable (h : Ready I first pub st mem L)

private theorem eval_add (a b : Expr) : ev (a.add b) = ev a + ev b := rfl
private theorem eval_mul (a b : Expr) : ev (a.mul b) = ev a * ev b := rfl
private theorem eval_lit (n : ℕ) : ev (.lit n) = (n : Word w) := rfl

include h in
theorem size_val (maps : Bool) : ev (size I maps) = (L.size maps : Word w) := by
  simp only [size,Layout.size,eval_mul,eval_lit,h.motifs,Nat.cast_mul]

include h in
theorem owner_val (maps : Bool) : ev (owner I first maps) = (L.owner maps : Word w) := by
  cases maps <;> simp [owner,Layout.owner,eval_add,h.arena,size_val I first pub st mem L h,h.sites,Nat.cast_add]

include h in
theorem counts_val (maps : Bool) : ev (counts I first maps) = (L.counts maps : Word w) := by
  simp only [counts,Layout.counts,eval_add,owner_val I first pub st mem L h,size_val I first pub st mem L h,Nat.cast_add]

include h in
theorem rows_val (maps : Bool) : ev (rows I first maps) = (L.rows maps : Word w) := by
  simp only [rows,Layout.rows,eval_add,counts_val I first pub st mem L h,h.sites,Nat.cast_add]

include h in
theorem bank_val (a : ℕ) (maps : Bool) :
    (fun i => ev (bank I first a maps i)) = L.params a maps w := by
  funext i
  fin_cases i <;> first | exact size_val I first pub st mem L h maps | exact owner_val I first pub st mem L h maps
                         | exact h.sites | exact counts_val I first pub st mem L h maps | rfl | exact rows_val I first pub st mem L h maps

end Words
end CompressorRecords.ShrinkResidentsPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceLaunch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical launch certificate for the current script phase -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM Schedule BlockPlanner DescriptorSpace

variable {w : ℕ} (A : Script) (base : Word w)
local notation "g₀" => arity A.catalog
local notation "P₀" => Workspace.ports g₀ base

/-- Public field evaluation is all that a typed source stage needs to supply
to identify its computed runtime launch. -/
theorem launch_of_evaluation (L : Layout) (hg : g₀=L.shape.arity) (hb : base.val=L.base) (fit : levelStart L 0 < 2^w)
    (m : Memory w) (v : Visit A w) (room : (m (P₀).ordinal.val).val < directoryRows L)
    (active : m (P₀).ordinal.val < m (P₀).rows.val)
    (st : A.operand base m v.phase (A.visit v.phase).initial = v.start)
    (stop : A.operand base m v.phase (A.visit v.phase).stop = v.stop)
    (args : ∀ i, A.operand base m v.phase ((A.visit v.phase).params i) = v.params i) : v.Launch P₀ m := by
  have eq : evaluated A base m v.phase v.fuel v.choices = v := by
    cases v
    simp_all [evaluated]
    exact funext args
  exact eq ▸ evaluated_launch A base L hg hb fit m v.phase v.fuel v.choices room active

end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderPacket
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native header packets at their actual script occurrences -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.HeaderPacket

open BurstRAM PhaseRecipe BlockPlanner BlockHeaderRun DescriptorSpace SourceTransport SourceOnline
open scoped Fin.CommRing

variable {w : ℕ}

theorem attach_runs {L : Layout} (A : Script) (j : Fin A.size) {v pub s m rs fuel bits}
    (occurrence : A.visit j = v) (h : Run (w := w) L pub s v m rs fuel bits) :
    (attach A j pub s m fuel bits).Runs m rs := by
  subst v
  exact h.execute

theorem attach_checked {L : Layout} (A : Script) (j : Fin A.size) {v pub s m rs fuel bits}
    (occurrence : A.visit j = v) (h : Run (w := w) L pub s v m rs fuel bits) (cap : ℕ)
    (recipe : (A.plan.recipes j).2.code.length+1+2*Schedule.Online.N A.size A.size+5 ≤ cap)
    (clock : fuel+3+4*((A.catalog j).params+1)+2*Schedule.Online.N A.size A.size+5 ≤ cap) :
    Checked A L cap ⟨attach A j pub s m fuel bits,m,rs⟩ := by
  subst v
  exact ⟨h.positive,recipe,clock,h.progress,h.read,h.write⟩

open Compression LevelFields

end CompressorRecords.HeaderPacket

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWindowPrepared
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderPlan.substep_length _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing script-window packets from their source operands

During online planning the recipe sees the same persistent data and
level stride as the physical source computation. Its block-header state
is determined by the actual calendar ordinal. Structural read footprints
therefore suffice to replay each operand formula and to obtain the typed
worker launch.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule BlockPlanner DescriptorSpace SourceTransport PhaseRecipe
open scoped Fin.CommRing

theorem PhaseRecipe.Expr.eval_eq_of_reads {w : ℕ} {data : ℕ → Prop} {pub : Fin 5 → Word w} {s : Word w}
    {m m' : Memory w} (e : Expr) (reads : e.ReadsFrom data pub s m) (h : Agree data m m') :
    e.eval pub s m = e.eval pub s m' := by
  induction e with
  | lit | publicWord | state => rfl
  | load a ih =>
    change m (a.eval pub s m).val = m' (a.eval pub s m').val
    exact (h _ reads.2).trans (congrArg (fun i : Word w ↦ m' i.val) (ih reads.1))
  | binary op a b ih₁ ih₂ => exact congrArg₂ op.eval (ih₁ reads.1) (ih₂ reads.2)

namespace BlockPlanner.Window

variable {w : ℕ} {A : Script} {visits : List BlockPlanner.Visit} (W : Window A visits)
variable (L : Layout) (base : Word w)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "H" => levelStart L 0
local notation "gap" => Fin.val (Schedule.Ports.directory pt - 1)

open _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineFootprint (port_bounds)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)

private theorem calendar_agree (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base)
    (fit : H < 2^w) (ref m : Memory w) (j : Fin A.size) (suffix : Agree (H ≤ ·) ref m)
    (rows : ref (pt).rows.val = m (pt).rows.val) (pitch : ref gap = m gap) :
    Agree (operandRegion A L base) ref (Online.calendarMemory (d := A.size) pt m j) := by
  obtain ⟨hdir,_,ht,_⟩ := port_bounds A L base hg hb fit
  have hd : directoryBase L ≤ H := by
    change directoryBase L ≤ levelsBase L + 0*levelWords L
    dsimp only [levelsBase]; omega
  have hf : base.val + (11 + arity A.catalog) < 2^w := by
    rw [hb,hg]; exact (by dsimp only [directoryBase,plannerTag,frameBase] at hd; omega)
  have hv := field_addresses (arity A.catalog) base hf
  have gapval : gap = directoryBase L - 1 := by
    rw [Fin.val_sub_one_of_ne_zero]
    · rw [hdir]
    · intro h
      have h₀ : directoryBase L = 0 := hdir.symm.trans (h ▸ rfl)
      simp [directoryBase,plannerTag,frameBase] at h₀
  intro x hx
  rcases hx with rfl | rfl | h
  · have hne : (pt).rows.val ≠ (pt).tag.val := by rw [hv.2.2.1,hv.1]; omega
    simpa only [Online.calendarMemory,writeMemory,ite_eq_right hne] using rows
  · have hne : gap ≠ (pt).tag.val := by rw [gapval,ht]; dsimp only [directoryBase,plannerTag,frameBase]; omega
    simpa only [Online.calendarMemory,writeMemory,ite_eq_right hne] using pitch
  · have hne : x ≠ (pt).tag.val := by
      rw [ht]; dsimp only [directoryBase,plannerTag,frameBase] at hd; omega
    simpa only [Online.calendarMemory,writeMemory,ite_eq_right hne] using suffix x h

/-- The same packet is launched in every scheduler memory satisfying the
actual ordinal, row count, pitch and persistent-data invariants. -/
theorem prepared (hg : arity A.catalog = L.shape.arity) (hb : base.val = L.base) (fit : H < 2^w)
    (i : Fin visits.length) (t : ℕ) (p : SourceWalk.Packet (SourceOnline.Visit A w) w)
    (ref : Memory w) (raw : Agree (H ≤ ·) ref p.input)
    (total : ref (pt).rows.val = (directoryRows L : Word w)) (pitch : ref gap = (levelWords L : Word w))
    (live : A.initial.length+t*A.block.length+(W.position i).val < directoryRows L)
    (ev : Evaluated W L base i t ref p.stage) :
    SourceOnline.Prepared A L base (A.initial.length+t*A.block.length+(W.position i).val) (directoryRows L) p := by
  intro m suffix ord rows _ stride
  have active : m (pt).ordinal.val < m (pt).rows.val := Fin.lt_def.mpr (ord ▸ rows ▸ live)
  have room := ord ▸ live
  have count : m (pt).rows.val = (directoryRows L : Word w) := by
    apply Fin.ext; rw [Fin.val_natCast,← rows,Nat.mod_eq_of_lt (m _).isLt]
  have phase := A.block_phase t (W.position i)
  have pc : p.stage.phase = (W.position i).natAdd A.initial.length := ev.index
  refine ⟨phase.1.trans (congrArg Fin.val pc.symm),?_⟩
  have hdir := (port_bounds A L base hg hb fit).1
  have dir : (pt).data 1 = (directoryBase L : Word w) := by
    change (pt).directory = _; apply Fin.ext; rw [Fin.val_natCast,← hdir,Nat.mod_eq_of_lt (pt).directory.isLt]
  have entry := LevelFields.eval_calendar_entry (Online.calendar A.plan) (pt).data m L dir
    (show (Online.calendar A.plan).rowPitch = L.shape.arity+3 from congrArg (·+3) hg) count stride
  have state : A.recipeState base m = (levelStart L (A.levelsPerBlock*t) : Word w) := by
    change LevelCalendar.header (Online.calendar A.plan) (pt).data m = _
    have ptr := entry.pointer
    change LevelCalendar.header (Online.calendar A.plan) (pt).data m =
      (levelStart L (A.levelsPerBlock*(Online.calendar A.plan).level (m (pt).ordinal.val).val) : Word w) at ptr
    rwa [ord,phase.2] at ptr
  have ag := calendar_agree L base hg hb fit ref m p.stage.phase
    (fun x h ↦ (raw x h).trans (suffix x h)) (total.trans count.symm) (pitch.trans stride.symm)
  have same (e : Expr) (r : e.ReadsFrom (operandRegion A L base) (pt).data (levelStart L (A.levelsPerBlock*t)) ref) :
      A.operand base m p.stage.phase e = e.eval (pt).data (levelStart L (A.levelsPerBlock*t)) ref := by
    unfold Script.operand
    rw [state]; exact (e.eval_eq_of_reads r ag).symm
  apply SourceOnline.launch_of_evaluation A base L hg hb fit m p.stage room active
  · exact (same _ ev.startReads).trans ev.start
  · exact (same _ ev.stopReads).trans ev.stop
  · intro j; exact (same _ (ev.paramReads j)).trans (ev.params j)

end BlockPlanner.Window
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeadReads
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Read footprints of the shrinking and refresh head formulas

The online recipe can read its pitch and the graph data suffix. The four
level scalars and six table pointers lie in that suffix, as does the
selected shrinking layout bit. Arithmetic on these operands makes no
additional external reads.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockHeadReads

open BurstRAM BurstRAM.PrivateRAM DescriptorSpace PhaseRecipe Schedule BlockPlanner Compression LevelFields
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (recordsEnd)
open _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan (firstRecord)

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {A : Script} {L : Layout} {base state : Word w} {m : Memory w} {first : ℕ}

private theorem add_reads {w : ℕ} (d : ℕ → Prop) (p : Fin 5 → Word w) (s : Word w) (mem : Memory w)
    (x y : Expr) : (x.add y).ReadsFrom d p s mem ↔ x.ReadsFrom d p s mem ∧ y.ReadsFrom d p s mem := Iff.rfl

private theorem mul_reads {w : ℕ} (d : ℕ → Prop) (p : Fin 5 → Word w) (s : Word w) (mem : Memory w)
    (x y : Expr) : (x.mul y).ReadsFrom d p s mem ↔ x.ReadsFrom d p s mem ∧ y.ReadsFrom d p s mem := Iff.rfl

private theorem lit_reads {w : ℕ} (d : ℕ → Prop) (p : Fin 5 → Word w) (s : Word w) (mem : Memory w) (n : ℕ) :
    (Expr.lit n).ReadsFrom d p s mem := trivial

variable (i : Fin S.steps)

local notation "st" => i.val
local notation "a" => ShrinkBlockInputs.a i
local notation "F" => BlockProgram.geometry B
local notation "o" => BlockProgram.arena B st 0
local notation "c" => ShrinkBlockInputs.selectedInputs B F i o

section Core

variable {d : ℕ → Prop} {p : Fin 5 → Word w}
local notation "reads" => Expr.ReadsFrom d p state m

private theorem bundle_heads (h : Inputs B st d p state m) :
    reads (ShrinkBundlePlan.owner st a o) ∧ reads (ShrinkBundlePlan.ranks st a o) ∧
    reads (ShrinkBundlePlan.ids st a o) ∧ reads (ShrinkBundlePlan.sorted st a o) ∧
    reads (ShrinkBundlePlan.prefixStart st a o) ∧ reads (ShrinkBundlePlan.abStart st a o) ∧
    reads (ShrinkBundlePlan.absoluteCD st a o) ∧ reads (ShrinkBundlePlan.blockSize st a) := by
  simp only [ShrinkBundlePlan.absoluteCD,ShrinkBundlePlan.prefixStart,ShrinkBundlePlan.abStart,
    ShrinkBundlePlan.totalStart,ShrinkBundlePlan.sorted,ShrinkBundlePlan.ranks,ShrinkBundlePlan.gathered,
    ShrinkBundlePlan.ids,ShrinkBundlePlan.counts,ShrinkBundlePlan.owner,ShrinkBundlePlan.preliminary,
    ShrinkBundlePlan.rectangle,ShrinkBundlePlan.bucketCount,ShrinkBundlePlan.blockSize,ShrinkBundlePlan.bundles,
    GreedyLevelPlan.greedyStop,GreedyLevelPlan.zeroAddress,GreedyLevelPlan.shiftBase,GreedyLevelPlan.offsetBase,
    recordsEnd,firstRecord,LevelFields.sites,LevelFields.slots,add_reads,mul_reads,lit_reads,h.arena,h.vertex,h.deg,h.lane,h.residual,and_self]

private theorem selected_heads (h : Inputs B st d p state m) :
    reads (c).termBase ∧ reads (ShrinkTermRecipe.dense a (ShrinkBundlePlan.termInputs st a o)) ∧
    reads (SelectedPlan.roleBase c) ∧ reads (SelectedPlan.layoutCell c) ∧ reads (c).newSites ∧ reads (c).motifs := by
  have hab := (bundle_heads B i h).2.2.2.2.2.1
  simp only [ShrinkBlockInputs.selectedInputs,ShrinkBlockInputs.newSites,SelectedPlan.roleBase,SelectedPlan.placementBase,
    SelectedPlan.layoutCell,SelectedPlan.scoreBase,ShrinkTermRecipe.term,ShrinkTermRecipe.dense,ShrinkTermRecipe.count,
    ShrinkTermRecipe.bundles,ShrinkBundlePlan.termInputs,LevelFields.sites,add_reads,mul_reads,lit_reads,
    h.vertex,h.deg,h.lane,h.residual,hab,and_self]

end Core

/-- The same operand proof applies to a smaller region preserved by the
preceding calls. Only the pitch, four scalars, six table heads and the chosen
layout bit need to be available in that region. -/
theorem resident_operands_of (d : ℕ → Prop) {p : Fin 5 → Word w} (entry : Entry L first p state m)
    (room : levelStart L (first+st)+66 ≤ 2^w) (pitch : d (p 1-1).val)
    (scalars : ∀ j : Fin 4, d (levelStart L (first+st)+j.val))
    (tables : ∀ j : Fin 6, d (levelStart L (first+st)+(60+j.val)))
    (score : d ((SelectedPlan.layoutCell c).eval p state m).val) :
    let reads := Expr.ReadsFrom d p state m
    reads (c).newSites ∧ reads (c).motifs ∧ reads (BlockProgram.arena B st 5) ∧ reads (SelectedPlan.roleBase c) ∧
    reads (SelectedPlan.layout c) ∧ reads (ShrinkBundlePlan.absoluteCD st a o) ∧ reads (atLevel st) := by
  have lev : (atLevel st).ReadsFrom d p state m := ⟨trivial,trivial,⟨trivial,trivial⟩,pitch⟩
  have cell (j : ℕ) (small : j < 66) (atCell : d (levelStart L (first+st)+j)) :
      (scalar st j).ReadsFrom d p state m := by
    refine ⟨⟨lev,trivial⟩,?_⟩
    rw [eval_address entry,Fin.val_natCast,Nat.mod_eq_of_lt ((Nat.add_lt_add_left small _).trans_le room)]
    exact atCell
  have h : Inputs B st d p state m :=
    ⟨cell 0 (by decide) (scalars 0),cell 1 (by decide) (scalars 1),cell 2 (by decide) (scalars 2),
      cell 3 (by decide) (scalars 3),fun j => cell (60+j.val) (by have := j.isLt; omega) (tables j)⟩
  obtain ⟨_,_,roles,layoutAddress,newSites,motifs⟩ := selected_heads B i h
  exact ⟨newSites,motifs,h.arena 5,roles,⟨layoutAddress,score⟩,(bundle_heads B i h).2.2.2.2.2.2.1,lev⟩

end CompressorRecords.BlockHeadReads

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScanProgress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheduler guard progress of a finite ordinal scan

When the exclusive stop fits in a word, every natural strict inequality
in the source trace is the same inequality tested by the scheduler.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM
open scoped Fin.CommRing

theorem StageFrame.Scanned.toProgress {w first N : ℕ} {rs : List (Report w)}
    (shape : StageFrame.Scanned first N rs) (fit : N < 2^w) :
    SourceOnline.Progress (N : Word w) (first : Word w) rs := by
  induction shape with
  | done => exact .done le_rfl
  | @next j N rep tail live returned scanned ih =>
    have active : (j : Word w) < (N : Word w) := by
      change j % 2^w < N % 2^w
      rwa [Nat.mod_eq_of_lt (live.trans fit), Nat.mod_eq_of_lt fit]
    exact .next active returned (ih fit)

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorWindowPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Checked chronological packets of an installed block window

Each stage runs with its own actual input memory. Source writes lie above
the controller words, so the row count and pitch stay valid throughout the
window. The native online launcher reads the same operands at the stage's
actual repeated-block ordinal.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockPlanner.Window

open BurstRAM Schedule DescriptorSpace PhaseRecipe SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {A : Script} {visits : List BlockPlanner.Visit} (W : Window A visits)
variable (L : Layout) (base : Word w) (t : ℕ)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "pub" => Schedule.Ports.data pt
local notation "st" => (levelStart L (A.levelsPerBlock*t) : Word w)
local notation "D" => operandRegion A L base
local notation "H" => levelStart L 0
local notation "gap" => Fin.val (Schedule.Ports.directory pt - 1)
local notation "Pkt" => SourceWalk.Packet (SourceOnline.Visit A w) w

theorem indices_map : (indices W).map A.visit = visits := by
  rw [indices,List.map_ofFn,show A.visit ∘ W.index = visits.get from funext W.visit]
  exact List.ofFn_get _

theorem ordinal_index (j : Fin visits.length) : ordinal (A:=A) t (W.index j) =
    A.initial.length+t*A.block.length+(W.position j).val := by
  simp only [ordinal,index,Fin.val_natAdd,Nat.add_sub_cancel_left]

private theorem attached (hg : arity A.catalog = L.shape.arity) (hb : base.val=L.base) (fit : H < 2^w)
    (j : Fin visits.length) (fuel : ℕ) (bits : List (List Bool)) (raw : Memory w) (rs : List (Report w))
    (rows : raw (pt).rows.val = (directoryRows L : Word w)) (stride : raw gap = (levelWords L : Word w))
    (live : ordinal (A:=A) t (W.index j) < directoryRows L)
    (supp : HeaderOperands.Supported D pub st raw (A.visit (W.index j))) :
    let p : Pkt := ⟨HeaderPacket.attach A (W.index j) pub st raw fuel bits,raw,rs⟩
    SourceOnline.Prepared A L base (ordinal (A:=A) t p.stage.phase) (directoryRows L) p := by
  intro p
  rw [show p.stage.phase = W.index j from rfl,W.ordinal_index]
  apply W.prepared L base hg hb fit j t p raw (fun _ _ => rfl) rows stride ((W.ordinal_index t j) ▸ live)
  exact ⟨rfl,rfl,rfl,fun _ => rfl,supp.initial,supp.stop,supp.params⟩

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockPlanner.Script (field_addresses)

/-- Attach native reports to the global catalog, preserving their exact
chronology and proving the launch condition in every matching live memory. -/
theorem packets (hg : arity A.catalog = L.shape.arity) (hb : base.val=L.base) (fit : H < 2^w)
    (cap bound : ℕ) (m : Memory w) (rs : List (Report w))
    (walk : SourceWalk (Raw (A:=A) L base t bound) visits m rs)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (stride : m gap = (levelWords L : Word w))
    (live : ∀ j : Fin visits.length, ordinal (A:=A) t (W.index j) < directoryRows L)
    (rc : ∀ j ∈ W.indices, (A.plan.recipes j).2.code.length+1+2*Online.N A.size A.size+5 ≤ cap)
    (dc : ∀ j ∈ W.indices, bound+3+4*((A.catalog j).params+1)+2*Online.N A.size A.size+5 ≤ cap) :
    ∃ ps : List Pkt, SourceWalk.Chronological SourceOnline.Visit.Runs m ps ∧
      ps.map (fun p => p.stage.phase)=W.indices ∧ ps.flatMap SourceWalk.Packet.reports=rs ∧
      ∀ p ∈ ps, SourceOnline.Checked A L cap p ∧
        SourceOnline.Prepared A L base (ordinal (A:=A) t p.stage.phase) (directoryRows L) p := by
  have bounds := lowCells (A:=A) L base hg hb fit
  have loop (js : List (Fin A.size)) (inside : ∀ j ∈ js, j ∈ W.indices) (mem : Memory w) (logs : List (Report w))
      (raw : SourceWalk (Raw (A:=A) L base t bound) (js.map A.visit) mem logs)
      (nr : mem (pt).rows.val=(directoryRows L : Word w)) (np : mem gap=(levelWords L : Word w)) :
      ∃ ps : List Pkt, SourceWalk.Chronological SourceOnline.Visit.Runs mem ps ∧
        ps.map (fun p => p.stage.phase)=js ∧ ps.flatMap SourceWalk.Packet.reports=logs ∧
        ∀ p ∈ ps, SourceOnline.Checked A L cap p ∧
          SourceOnline.Prepared A L base (ordinal (A:=A) t p.stage.phase) (directoryRows L) p := by
    induction js generalizing mem logs with
    | nil => cases raw; exact ⟨[],trivial,rfl,rfl,by simp⟩
    | cons j js ih =>
      cases raw with
      | @next _ _ _ head tail current rest =>
        obtain ⟨fuel,bits,hfuel,run,supp⟩ := current
        have hj := inside j List.mem_cons_self
        obtain ⟨k,hk⟩ := List.mem_ofFn.mp hj
        let p : Pkt := ⟨HeaderPacket.attach A j pub st mem fuel bits,mem,head⟩
        have next (x : ℕ) (hx : x < H) : p.output x = mem x := after_outside _ run.write (Nat.not_le_of_lt hx)
        obtain ⟨ps,hchron,hphase,hreports,hall⟩ := ih (fun j h => inside j (List.mem_cons_of_mem _ h))
          p.output tail rest ((next _ bounds.1).trans nr) ((next _ bounds.2).trans np)
        refine ⟨p::ps,⟨rfl,HeaderPacket.attach_runs A j rfl run,hchron⟩,congrArg (j::·) hphase,
          congrArg (head++·) hreports,?_⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl|hq
        · refine ⟨HeaderPacket.attach_checked A j rfl run cap (rc j hj) (by have := dc j hj; omega),?_⟩
          subst j
          exact attached W L base t hg hb fit k fuel bits mem head nr np (live k) supp
        · exact hall q hq
  exact loop W.indices (fun _ h => h) m rs ((W.indices_map).symm ▸ walk) rows stride

/-- Package the proved launches at consecutive ordinals for appending this
window to preceding and succeeding source groups. -/
theorem group (hg : arity A.catalog = L.shape.arity) (hb : base.val=L.base) (fit : H < 2^w)
    (cap bound : ℕ) (m : Memory w) (rs : List (Report w))
    (walk : SourceWalk (Raw (A:=A) L base t bound) visits m rs)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (stride : m gap = (levelWords L : Word w))
    (live : ∀ j : Fin visits.length, ordinal (A:=A) t (W.index j) < directoryRows L)
    (rc : ∀ j ∈ W.indices, (A.plan.recipes j).2.code.length+1+2*Online.N A.size A.size+5 ≤ cap)
    (dc : ∀ j ∈ W.indices, bound+3+4*((A.catalog j).params+1)+2*Online.N A.size A.size+5 ≤ cap) :
    ∃ ps : List Pkt, SourceOnline.Group A L base cap (A.initial.length+t*A.block.length+W.before.length)
      (directoryRows L) m ps ∧ ps.map (fun p => p.stage.phase)=W.indices ∧
      ps.flatMap SourceWalk.Packet.reports=rs := by
  obtain ⟨ps,chron,labels,reports,checked⟩ := W.packets L base t hg hb fit cap bound m rs walk rows stride live rc dc
  refine ⟨ps,⟨chron,fun p hp => (checked p hp).1,?_⟩,labels,reports⟩
  intro j
  have len : ps.length=visits.length := by simpa only [indices,List.length_map,List.length_ofFn] using congrArg List.length labels
  let i : Fin visits.length := j.cast len
  have phase : ps[j.val].stage.phase=W.index i := by
    have h := List.getElem_of_eq (i:=j.val) labels (by simpa only [List.length_map] using j.isLt)
    simp only [indices,List.getElem_map,List.getElem_ofFn] at h
    exact h.trans (congrArg W.index (Fin.ext rfl))
  have eqn : ordinal (A:=A) t ps[j.val].stage.phase = A.initial.length+t*A.block.length+W.before.length+j.val := by
    rw [phase,W.ordinal_index]
    simp only [Window.position,i,Fin.val_cast,Nat.add_assoc]
  exact eqn ▸ (checked _ (List.getElem_mem ..)).2

end CompressorRecords.BlockPlanner.Window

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
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentFormula
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading resident owners in the selected shrinking layout

A dense resident ordinal consists of a motif number followed by a four-way
absorbed-edge digit or a six-way map-party digit. Its owner word is the
corresponding role in the four-word row of the absolute CD arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentFormula

open Compression Compression.SurvivingSlots BurstRAM PairSimulation.LocalHistory ShrinkHistoryRows

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

variable {layout : Bool} {base : ℕ} {mem : Memory w}

private theorem readback_at {n : ℕ} (role : Fin n → PackedRole)
    (roles : DemandRAM.RoleColumns X layout base mem)
    (oldFit : ((shrinkMotifOrder X).prod (Order.fin n)).length ≤ 2^w)
    (newFit : (packedOrder X).length ≤ 2^w)
    (j : Fin ((shrinkMotifOrder X).prod (Order.fin n)).length) :
    let old := (shrinkMotifOrder X).prod (Order.fin n)
    let p := old.entries j
    mem (base + 4 * (DemandRAM.absoluteIndex X p.1.val).val + SlotOwners.roleOffset (role p.2)) =
      encodedPlacement old.entries.symm (packedOrder X).entries.symm
        (fun x => packedSiteEquiv (X.packingData.survivingRole layout (role x.2) x.1)) (Fin.ofNat _ j.val) := by
  let old := (shrinkMotifOrder X).prod (Order.fin n)
  apply Fin.ext
  rw [encodedPlacement_eq _ _ _ oldFit newFit j]
  exact roles.packed (old.entries j).1 (role (old.entries j).2)

theorem hidden_readback_at (roles : DemandRAM.RoleColumns X layout base mem)
    (oldFit : (hiddenOrder X).length ≤ 2^w) (newFit : (packedOrder X).length ≤ 2^w)
    (j : Fin (hiddenOrder X).length) :
    let p := (hiddenOrder X).entries j
    mem (base + 4 * (DemandRAM.absoluteIndex X p.1.val).val +
      SlotOwners.roleOffset (ShrinkMotif.internalRole layout p.2)) =
      encodedPlacement (hiddenOrder X).entries.symm (packedOrder X).entries.symm
        (X.packingData.shrinkInternalOwner layout) (Fin.ofNat _ j.val) :=
  readback_at X (ShrinkMotif.internalRole layout) roles oldFit newFit j

theorem map_readback_at (roles : DemandRAM.RoleColumns X layout base mem)
    (oldFit : (mapOrder X).length ≤ 2^w) (newFit : (packedOrder X).length ≤ 2^w)
    (j : Fin (mapOrder X).length) :
    let p := (mapOrder X).entries j
    mem (base + 4 * (DemandRAM.absoluteIndex X p.1.val).val +
      SlotOwners.roleOffset (ShrinkMotif.partyRole layout p.2)) =
      encodedPlacement (mapOrder X).entries.symm (packedOrder X).entries.symm
        (fun x => X.packingData.shrinkPartySite layout x.1 x.2) (Fin.ofNat _ j.val) :=
  readback_at X (ShrinkMotif.partyRole layout) roles oldFit newFit j

end CompressorRecords.ShrinkResidentFormula

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing the dense resident owner scan

The role and absolute-CD input cells lie outside the fresh output column.
A pass preserves its source cells while writing exactly one owner for each
dense history index.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ResidentOwners

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open scoped Fin.CommRing

variable {w : ℕ}

private theorem scan_from (maps : Bool) (p : Fin 4 → Word w) (old : Memory w) (N : ℕ)
    (fits : (p 3).val+N ≤ 2^w)
    (inputs : ∀ i : Word w, i.val < N →
      ((absoluteAddr maps p i).val < (p 3).val ∨ (p 3).val+N ≤ (absoluteAddr maps p i).val) ∧
      ((roleAddr maps p old i).val < (p 3).val ∨ (p 3).val+N ≤ (roleAddr maps p old i).val))
    {k n : ℕ} {m : Memory w} (bound : k+n ≤ N) (done : Written maps p old m k) :
    let W := (worker maps).table.instantiate w p
    ∃ rs, runSegment W.program (1+(code maps).length) (some (k : Word w)) m (List.replicate n []) = some rs ∧
      Written maps p old (after m (eventLog rs)) (k+n) ∧ rs.length = n ∧
      (∀ r ∈ rs, r.events.length = (code maps).length ∧ countProbes r.events = 3 ∧ choiceBits r.events = []) ∧
      RAMBuckets.cost Report.probes rs = 4*n := by
  intro W
  induction n generalizing k m with
  | zero => exact ⟨[],rfl,done,rfl,by simp,rfl⟩
  | succ n ih =>
    let i : Word w := (k : Word w)
    have hk : k < N := by omega
    have hi : i.val = k := Nat.mod_eq_of_lt (by omega)
    have hr := inputs i (hi ▸ hk)
    have keep (addr : ℕ) (ha : addr < (p 3).val ∨ (p 3).val+N ≤ addr) : m addr = old addr :=
      done.2 addr (by omega)
    have hrole : roleAddr maps p m i = roleAddr maps p old i := by
      unfold roleAddr
      rw [keep _ hr.1]
    have hval : m (roleAddr maps p m i).val = old (roleAddr maps p old i).val := by
      rw [hrole]; exact keep _ hr.2
    have haddr : (p 3+i).val = (p 3).val+k := by
      rw [Fin.val_add,hi,Nat.mod_eq_of_lt (by omega)]
    let u := writeMemory m (p 3+i) (m (roleAddr maps p m i).val)
    have step : Written maps p old u (k+1) := by
      refine ⟨fun j hj ↦ ?_, fun a ha ↦ ?_⟩
      · by_cases eq : j = k
        · subst j; simpa only [u,writeMemory,haddr,ite_true, if_true] using hval
        · rw [show u ((p 3).val+j) = m ((p 3).val+j) by simp [u,writeMemory,haddr,eq]]
          exact done.1 j (by omega)
      · have hne : a ≠ (p 3).val+k := by omega
        simp only [u,writeMemory,haddr,ite_eq_right hne]
        exact done.2 _ (by omega)
    obtain ⟨rs,run,stored,len,work,cost⟩ := ih (k := k+1) (m := u) (by omega) step
    let head := report maps p i m
    obtain ⟨call,update,reads,ticks,choices⟩ := native maps p i m
    have next : head.result = some ((k+1 : ℕ) : Word w) := by
      change some ((k : Word w)+1) = _; simp
    have combined : after m (eventLog (head::rs)) = after u (eventLog rs) := by
      change after m (head.events++eventLog rs) = _
      exact (List.foldl_append ..).trans (congrArg (fun s ↦ after s (eventLog rs)) update)
    refine ⟨head::rs,?_,combined ▸ (by simpa only [Nat.add_assoc,Nat.add_comm 1 n] using stored),
      by simp [len],?_,?_⟩
    · rw [List.replicate_succ,runSegment]
      rw [call]
      change (runSegment W.program _ head.result (after m head.events) _).map _ = _
      rw [next,update,run]; rfl
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨ticks,reads,choices⟩
      · exact work r hr
    · change 1+countProbes head.events+RAMBuckets.cost Report.probes rs = _
      rw [reads,cost]; omega

/-- Exact terminal owner table, source-frame preservation and probe count on
the real fixed instruction sequence. -/
theorem scan_separate (maps : Bool) (p : Fin 4 → Word w) (m : Memory w) (N : ℕ)
    (fits : (p 3).val+N ≤ 2^w)
    (inputs : ∀ i : Word w, i.val<N →
      ((absoluteAddr maps p i).val < (p 3).val ∨ (p 3).val+N ≤ (absoluteAddr maps p i).val) ∧
      ((roleAddr maps p m i).val < (p 3).val ∨ (p 3).val+N ≤ (roleAddr maps p m i).val)) :
    let W := (worker maps).table.instantiate w p
    ∃ rs, runSegment W.program (1+(code maps).length) (some 0) m (List.replicate N []) = some rs ∧
      (∀ i : Fin N, after m (eventLog rs) ((p 3).val+i.val) = m (roleAddr maps p m (i.val : Word w)).val) ∧
      (∀ a, a<(p 3).val ∨ (p 3).val+N≤a → after m (eventLog rs) a = m a) ∧ rs.length=N ∧
      (∀ r ∈ rs, r.events.length=(code maps).length ∧ countProbes r.events=3 ∧ choiceBits r.events=[]) ∧
      RAMBuckets.cost Report.probes rs = 4*N := by
  have start : Written maps p m m 0 := ⟨fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, fun _ _ ↦ rfl⟩
  obtain ⟨rs,run,done,len,work,cost⟩ := scan_from maps p m N fits inputs (n := N) (by omega) start
  simp only [Nat.zero_add] at done
  exact ⟨rs,run,fun i ↦ done.1 _ i.isLt,done.2,len,work,cost⟩

/-- The planner receives the incremented cursor after the last row. -/
theorem endState_of_run (maps : Bool) (p : Fin 4 → Word w) (start : Word w)
    (m : Memory w) (N : ℕ) (rs : List (Report w))
    (h : runSegment ((worker maps).table.instantiate w p).program (1+(code maps).length)
      (some start) m (List.replicate N []) = some rs) :
    endState (some start) rs = some (start+(N : Word w)) := by
  induction N generalizing rs m start with
  | zero =>
    change some [] = some rs at h
    rw [← Option.some.inj h]
    simp [endState]
  | succ n ih =>
    rw [List.replicate_succ,runSegment,(native maps p start m).1] at h
    cases eq : runSegment ((worker maps).table.instantiate w p).program (1+(code maps).length)
      (some (start+1)) (after m (report maps p start m).events) (List.replicate n []) with
    | none =>
      change Option.map _ (runSegment _ _ (some (start+1)) _ _) = _ at h
      rw [eq] at h; contradiction
    | some ts =>
      change Option.map _ (runSegment _ _ (some (start+1)) _ _) = _ at h
      rw [eq] at h
      rw [← Option.some.inj h]
      change endState (some (start+1)) ts = _
      simpa [Nat.cast_succ,add_assoc,add_comm,add_left_comm] using ih (start+1) _ ts eq

end CompressorRecords.ResidentOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native owner columns for hidden and map residents of a shrinking node

The dense CD array comes from the classified old-port scatter. The selected
layout supplies the absolute role rows. A scan over the motif-major order
uses exactly these two inputs to materialize each resident's packed owner.
-/

namespace OAI
namespace Computability
namespace VPVNP

set_option maxHeartbeats 1500000

namespace CompressorRecords.ShrinkResidentDirectory

open Compression Compression.SurvivingSlots BurstRAM BurstRAM.PrivateRAM
open PrimedStackRAM PairSimulation.LocalHistory ShrinkHistoryRows ResidentOwners
open scoped Fin.CommRing

variable {a g w : ℕ} (X : State a (packingLaneBits a g))

variable (maps : Bool) (p : Fin 4 → Word w)

private theorem motif_lt (m : X.packingData.Motif) : (ShrinkMotifOrder.stateNumber X m).val < (shrinkMotifOrder X).length :=
  ((shrinkMotifOrder X).entries.symm m).isLt

private theorem cast_val (x : Word w) : (x.val : Word w) = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)

private theorem offset_lt (r : PackedRole) : SlotOwners.roleOffset r < 4 := by cases r <;> decide

private theorem role_lt_end (m : X.packingData.Motif) (r : PackedRole) :
    (p 1).val + 4*(DemandRAM.absoluteIndex X m.val).val + SlotOwners.roleOffset r < (p 1).val + 4 * DemandRAM.absoluteCount X := by
  have bound {i n k : ℕ} (hi : i < n) (hk : k < 4) : 4*i+k < 4*n := by omega
  rw [Nat.add_assoc]
  exact Nat.add_lt_add_left (bound (DemandRAM.absoluteIndex X m.val).isLt (offset_lt r)) _

private theorem role_read {layout : Bool} {mem : Memory w} (areas : Areas X maps p)
    (newFit : (packedOrder X).length ≤ 2^w) (roles : DemandRAM.RoleColumns X layout (p 1).val mem)
    (j : Fin (oldOrder X maps).length) :
    let x := (oldOrder X maps).entries j
    mem ((p 1).val + 4*(DemandRAM.absoluteIndex X x.1.val).val + SlotOwners.roleOffset (role maps layout x.2)) =
      physical (w := w) X maps layout (j.val : Word w) := by
  have oldFit : (oldOrder X maps).length ≤ 2^w := (Nat.le_add_left ..).trans areas.ownerRoom
  cases maps with
  | false => exact ShrinkResidentFormula.hidden_readback_at X roles oldFit newFit j
  | true => exact ShrinkResidentFormula.map_readback_at X roles oldFit newFit j

/-- Each native owner word supplies the exact input read of the preimage collector. -/
theorem Written.ownerAt {layout : Bool} {mem : Memory w} {rs : List (Report w)}
    (written : Written X maps p layout mem rs) (areas : Areas X maps p)
    (q : Fin 6 → Word w) (head : q 1 = p 3) (length : (q 0).val = (oldOrder X maps).length)
    (i : Word w) (hi : i < q 0) :
    CompressorRecords.ownerAt q (after mem (eventLog rs)) i = physical X maps layout i := by
  let j : Fin (oldOrder X maps).length := ⟨i.val,(show i.val < (q 0).val from hi).trans_eq length⟩
  have fit : (p 3).val+i.val < 2^w := (Nat.add_lt_add_left j.isLt _).trans_le areas.ownerRoom
  have word : (j.val : Word w) = i := cast_val i
  change after mem (eventLog rs) (q 1+i).val = _
  rw [head,Fin.val_add,Nat.mod_eq_of_lt fit]
  exact (written.owner j).trans (congrArg (physical X maps layout) word)

/-- Scan the sorted absolute-CD input and selected role rows to form the
four-way hidden or six-way map owner column, preserving all other words. -/
theorem run {layout : Bool} {mem : Memory w} (side : p 2 = (layout.toNat : Word w))
    (areas : Areas X maps p) (newFit : (packedOrder X).length ≤ 2^w)
    (dir : Absolute X (p 0) mem) (roles : DemandRAM.RoleColumns X layout (p 1).val mem) :
    ∃ rs, Written X maps p layout mem rs := by
  let n := (oldOrder X maps).length
  have input (i : Word w) (hi : i.val < n) :
      ((absoluteAddr maps p i).val < (p 3).val ∨ (p 3).val+n ≤ (absoluteAddr maps p i).val) ∧
      ((roleAddr maps p mem i).val < (p 3).val ∨ (p 3).val+n ≤ (roleAddr maps p mem i).val) := by
    let j : Fin n := ⟨i.val,hi⟩
    let x := (oldOrder X maps).entries j
    have word : (j.val : Word w) = i := cast_val i
    have absAddr := absolute_address X maps p areas j
    have roleAddr := role_address X maps p side areas dir j
    rw [word] at absAddr roleAddr
    rw [absAddr,roleAddr]
    constructor
    · exact areas.absoluteApart.imp (fun h => (Nat.add_lt_add_left (motif_lt X x.1) _).trans_le h)
        (fun h => h.trans (Nat.le_add_right ..))
    · exact areas.roleApart.imp (fun h => (role_lt_end X p x.1 (role maps layout x.2)).trans_le h)
        (fun h => (h.trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..))
  obtain ⟨rs,exec,read,frame,count,work,charge⟩ :=
    scan_separate maps p mem n areas.ownerRoom input
  have cursor := endState_of_run maps p 0 mem n rs exec
  refine ⟨rs,exec,fun j => ?_,frame,by simpa only [zero_add] using cursor,count,work,charge⟩
  rw [read j,role_address X maps p side areas dir j]
  exact role_read X maps p areas newFit roles j

end CompressorRecords.ShrinkResidentDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Native construction of both local resident tables in chronological memory -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentRun

open Compression BurstRAM PrimedStackRAM PairSimulation.LocalHistory
open ShrinkResidentLayout
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (first : ℕ)
variable (absolute roleHead : Word w) (side : Bool)

variable {X first absolute roleHead} (space : Areas X first absolute roleHead)

include space in
theorem Areas.owner (maps : Bool) : ShrinkResidentDirectory.Areas X maps (ownerBank X first absolute roleHead side maps) := by
  let L := layout X first
  have dims : (ShrinkResidentDirectory.oldOrder X maps).length = L.size maps := rfl
  obtain ⟨start,cnt,rows,stop⟩ := L.ranges maps
  have fit : L.endAddr < 2^w := space.fit
  have word : (ownerBank X first absolute roleHead side maps 3).val = L.owner maps := Nat.mod_eq_of_lt (show L.owner maps < 2^w by omega)
  refine ⟨space.absoluteRoom,space.roleRoom,?_,?_,?_,space.tagFit⟩
  · rw [word,dims]; omega
  · rw [word,dims]; exact space.absoluteApart.imp (fun h => h.trans start) (fun h => (show L.owner maps+L.size maps ≤ L.endAddr by omega).trans h)
  · rw [word,dims]; exact space.roleApart.imp (fun h => h.trans start) (fun h => (show L.owner maps+L.size maps ≤ L.endAddr by omega).trans h)

theorem Passes.after_all (p : Passes w) (m : Memory w) : after m (eventLog p.all) = p.final m := by
  simp only [all,final,cleared,mid,eventLog,List.flatMap_append,after,List.foldl_append]

variable (X first absolute roleHead) (maps : Bool)

private theorem clearCost (rs : List (Report w)) (h : ∀ r ∈ rs, r.probes = 1) :
    RAMBuckets.cost Report.probes rs = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [RAMBuckets.cost, h r (List.mem_cons_self ..), ih (fun _ hv => h _ (List.mem_cons_of_mem _ hv)), List.length_cons,Nat.mul_succ]
    omega

include space in
/-- Starting from actual CD and role data, this deterministic three-stage
scan gives precisely the ordered local hidden IDs or map IDs. -/
theorem run (mem : Memory w) (dir : ShrinkResidentDirectory.Absolute X absolute mem)
    (roles : DemandRAM.RoleColumns X side roleHead.val mem) :
    ∃ p : Passes w, Built X first absolute roleHead side maps mem p := by
  let L := layout X first
  let bank := outputBank (w := w) X first maps
  have ho : (ShrinkResidentDirectory.oldOrder X maps).length = L.size maps := rfl
  have hn : (ShrinkHistoryRows.packedOrder X).length = L.sites := rfl
  obtain ⟨areas,h0,h1,h2,h3,h4,h5⟩ := ShrinkResidentLayout.frame X first maps space.fit
  change (bank 0).val=L.size maps at h0
  change (bank 1).val=L.owner maps at h1
  change (bank 2).val=L.sites at h2
  change (bank 3).val=L.counts maps at h3
  change (bank 4).val=rowCapacity a maps at h4
  change (bank 5).val=L.rows maps at h5
  have newFit : (ShrinkHistoryRows.packedOrder X).length ≤ 2^w := (h2 ▸ (bank 2).isLt).le
  have allowed := space.owner side maps
  obtain ⟨own,hw⟩ := ShrinkResidentDirectory.run X maps (ownerBank X first absolute roleHead side maps) rfl allowed newFit dir roles
  have cap (v) : Fintype.card {x // ShrinkResidentDirectory.place X maps side x = v} ≤ (bank 4).val := by
    exact (show Fintype.card {x // ShrinkResidentDirectory.place X maps side x = v} ≤ rowCapacity a maps from by
      cases maps
      · exact (ShrinkHistoryRows.hidden_count X side v).le
      · exact (ShrinkHistoryRows.map_count X side v).le).trans h4.symm.le
  obtain ⟨cs,rs,hc,hr,rows,clen,rlen,cwork,rwork,rf⟩ := ShrinkHistoryRows.build
    (ShrinkResidentDirectory.oldOrder X maps) (ShrinkHistoryRows.packedOrder X)
    (ShrinkResidentDirectory.place X maps side) bank areas h0 h2 cap (after mem (eventLog own))
    (hw.ownerAt X maps (ownerBank X first absolute roleHead side maps) allowed bank rfl h0)
  let pass : Passes w := ⟨own,cs,rs⟩
  refine ⟨pass,hw,hc,hr,rows,?_,?_⟩
  · intro x hx
    obtain ⟨_,oc,cr,_⟩ := L.ranges maps
    have ss := size_eq_rows X first maps
    change L.size maps=L.sites*rowCapacity a maps at ss
    have other : OutsidePreimageWrites bank x := by
      change (x < (bank 3).val ∨ (bank 3).val+(bank 2).val ≤ x) ∧
        (x < (bank 5).val ∨ (bank 5).val+(bank 2).val*(bank 4).val ≤ x)
      rw [h3,h2,h5,h4,←ss]
      change x < L.owner maps ∨ L.rows maps+L.size maps ≤ x at hx
      omega
    have wo : (ownerBank X first absolute roleHead side maps 3).val = L.owner maps := h1
    apply (rf x other).trans (hw.frame x ?_)
    rw [wo,ho]
    change x < L.owner maps ∨ L.rows maps+L.size maps ≤ x at hx
    omega
  · change RAMBuckets.cost Report.probes ((own++cs)++rs) = _
    have rc : RAMBuckets.cost Report.probes rs = 5*rs.length := preimagePass_cost (fun r h => (rwork r h).1)
    rw [RAMBuckets.cost_append,RAMBuckets.cost_append,hw.charge,clearCost cs (fun r h => (cwork r h).1),rc,clen,rlen,ho,hn]
    change 4*L.size maps+2*L.sites+5*L.size maps = 9*L.size maps+2*L.sites
    omega

/-- The entire resident workspace is disjoint from the two persistent
input arrays. A finished stage therefore leaves their typed readbacks live
for the next stage. -/
theorem Built.inputs {m : Memory w} {r : Passes w} (h : Built X first absolute roleHead side maps m r)
    (dir : ShrinkResidentDirectory.Absolute X absolute m) (roles : DemandRAM.RoleColumns X side roleHead.val m)
    (sp : Areas X first absolute roleHead) :
    ShrinkResidentDirectory.Absolute X absolute (r.final m) ∧
      DemandRAM.RoleColumns X side roleHead.val (r.final m) := by
  let L := layout X first
  obtain ⟨before,_,_,endBound⟩ := L.ranges maps
  have same (x : ℕ) (hx : x < first ∨ L.endAddr ≤ x) : r.final m x = m x :=
    h.frame x (hx.imp (fun lo => lo.trans_le before) (fun hi => endBound.trans hi))
  have absSafe {i : ℕ} (hi : i < (shrinkMotifOrder X).length) :
      absolute.val+i < first ∨ L.endAddr ≤ absolute.val+i :=
    sp.absoluteApart.imp (fun ha => (Nat.add_lt_add_left hi _).trans_le ha) (fun ha => ha.trans (Nat.le_add_right ..))
  have roleSafe {i j : ℕ} (hi : i<DemandRAM.absoluteCount X) (hj : j<4) :
      roleHead.val+4*i+j < first ∨ L.endAddr ≤ roleHead.val+4*i+j :=
    sp.roleApart.imp (fun ha => (show _ < roleHead.val+4*DemandRAM.absoluteCount X by omega).trans_le ha)
      (fun ha => (ha.trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..))
  constructor
  · intro i
    have hc := Fintype.card_congr (ShrinkMotifOrder.stateNumber X)
    rw [Fintype.card_fin] at hc
    have hi : i.val < (shrinkMotifOrder X).length := i.isLt.trans_eq hc.symm
    rw [same _ (absSafe hi)]
    exact dir i
  · constructor
    · intro e
      rw [same _ (roleSafe (DemandRAM.absoluteIndex X e).isLt (by decide : 3<4))]
      exact roles.cd e
    · intro e role
      have small : SlotOwners.roleOffset role < 4 := by cases role <;> decide
      rw [same _ (roleSafe (DemandRAM.absoluteIndex X e.val).isLt small)]
      exact roles.packed e role

private theorem hidden_length_le (v) : (ShrinkHistoryRows.residents (ShrinkHistoryRows.hiddenOrder X)
    (X.packingData.shrinkInternalOwner side) v).length ≤ rowCapacity a false := by
  let f := X.packingData.shrinkInternalOwner side
  have changeFiber : {u // v=f u} ≃ {u // f u=v} := Equiv.subtypeEquivRight fun _ => eq_comm
  exact (Fintype.card_congr changeFiber).le.trans (ShrinkHistoryRows.hidden_count X side v).le

/-- The later map-directory calls retain both the earlier hidden counts
and every earlier hidden ID. -/
theorem retained_hidden {m : Memory w} {h r : Passes w}
    (hb : Built X first absolute roleHead side false m h)
    (rb : Built X first absolute roleHead side true (h.final m) r)
    (fit : (layout X first).endAddr < 2^w) :
    ShrinkHistoryRows.Directory (ShrinkHistoryRows.hiddenOrder X) (ShrinkHistoryRows.packedOrder X)
      (X.packingData.shrinkInternalOwner side) (outputBank X first false) (r.final (h.final m)) := by
  let L := layout X first
  let p := outputBank (w := w) X first false
  obtain ⟨_,_,_,hSites,hCount,hCap,hRow⟩ := ShrinkResidentLayout.frame X first false fit
  change (p 2).val=L.sites at hSites
  change (p 3).val=L.counts false at hCount
  change (p 4).val=rowCapacity a false at hCap
  change (p 5).val=L.rows false at hRow
  have order (v) : ((ShrinkHistoryRows.packedOrder X).entries.symm v).val < L.sites :=
    ((ShrinkHistoryRows.packedOrder X).entries.symm v).isLt
  have next : L.owner true = L.rows false+L.size false := rfl
  constructor
  · intro v
    have addr : (p 3).val+((ShrinkHistoryRows.packedOrder X).entries.symm v).val < L.owner true := by
      rw [hCount,next]
      have := order v
      change L.counts false+_ < L.counts false+L.sites+L.size false
      omega
    rw [rb.frame _ (.inl addr)]
    exact hb.directory.count v
  · intro v j
    have vv := Nat.mul_le_mul_right (rowCapacity a false) (order v)
    rw [Nat.succ_mul] at vv
    have hv := j.isLt.trans_le (hidden_length_le X side v)
    have dim := size_eq_rows X first false
    change L.size false=L.sites*rowCapacity a false at dim
    have addr : (p 5).val+((ShrinkHistoryRows.packedOrder X).entries.symm v).val*(p 4).val+j.val < L.owner true := by
      rw [hRow,hCap,next,dim]
      omega
    rw [rb.frame _ (.inl addr)]
    exact hb.directory.idAt v j

include space in
/-- Six deterministic native visits execute on the same memory image
as the two resident headers describe. No guessed bits are used to recover
the resident lists. -/
theorem both (m : Memory w) (dir : ShrinkResidentDirectory.Absolute X absolute m)
    (roles : DemandRAM.RoleColumns X side roleHead.val m) :
    ∃ h r : Passes w, Built X first absolute roleHead side false m h ∧
      Built X first absolute roleHead side true (h.final m) r ∧
      ShrinkHistoryRows.Directory (ShrinkHistoryRows.hiddenOrder X) (ShrinkHistoryRows.packedOrder X)
        (X.packingData.shrinkInternalOwner side) (outputBank X first false) (r.final (h.final m)) ∧
      RAMBuckets.cost Report.probes (h.all++r.all) = 90*(layout X first).motifs+4*(layout X first).sites := by
  obtain ⟨h,hh⟩ := run X first absolute roleHead side space false m dir roles
  obtain ⟨dir',roles'⟩ := hh.inputs X first absolute roleHead side false dir roles space
  obtain ⟨r,hr⟩ := run X first absolute roleHead side space true (h.final m) dir' roles'
  refine ⟨h,r,hh,hr,retained_hidden X first absolute roleHead side hh hr space.fit,?_⟩
  rw [RAMBuckets.cost_append,hh.charge,hr.charge]
  change 9*((layout X first).motifs*4)+2*(layout X first).sites +
    (9*((layout X first).motifs*6)+2*(layout X first).sites) = _
  omega

end CompressorRecords.ShrinkResidentRun

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorResidentGeometry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical table capacity for the shrinking resident group

The old absolute and role arrays are bounded by table zero and the two
resident directories are bounded by table five. A fitted block workspace
therefore supplies the required disjoint ranges and represents the selected
score cell without word truncation.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe DescriptorSpace
open ShrinkResidentRun ShrinkResidentLayout
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
variable (base : Word w) (positions blocks : ℕ)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "H" => levelStart L 0

private theorem prefix_order {a g : ℕ} (Y : State a (packingLaneBits a g)) (start : ℕ) :
    let Z := ShrinkInput.plan Y start
    start ≤ Z.gathered+Z.B*Z.Q ∧ Z.gathered+Z.B*Z.Q+ShrinkTermInputs.motifCount Y ≤ ShrinkInput.stop Y start := by
  intro Z
  have motif : ShrinkTermInputs.motifCount Y = Z.B*Z.Q := ShrinkTermSelection.motifCount_eq Y
  have first : start ≤ Z.origin := by
    change start ≤ ShrinkInput.placementBase Y start + _
    rw [ShrinkInput.placementBase,GreedyArena.greedyStop_eq]
    omega
  change start ≤ Z.gathered+Z.B*Z.Q ∧ Z.gathered+Z.B*Z.Q+ShrinkTermInputs.motifCount Y ≤
    (Z.gathered+Z.rectangleSize+Z.A)+6*(Z.B*Z.Q)+2*Z.B
  have mid : Z.origin ≤ Z.gathered := by
    change Z.origin ≤ (Z.origin+2*Z.A+2*Z.B)+Z.rectangleSize
    omega
  omega

theorem geometry (old : Fin (L).levels) (size : X.positions ≤ positions) (room : endAddress L < 2^w) :
    let start := tableBase L old (0 : Fin 6)
    let arena := tableBase L old (5 : Fin 6)
    let abs : Word w := absoluteWord X start
    let roles : Word w := roleWord X start
    Areas X arena abs roles ∧ H ≤ abs.val ∧ H ≤ roles.val ∧
      levelStart L old+36 ≤ scoreAddr (w := w) X start ∧ scoreAddr (w := w) X start < arena ∧
      ShrinkInput.termEnd X start 10 < 2^w ∧ 10 < 2^w ∧ levelStart L old+66 ≤ 2^w ∧
      roles.val = SelectedArena.roleBase X (ShrinkInput.termHead (w := w) X start) (10 : Word w) := by
  intro start arena abs roles
  let Z := ShrinkInput.plan X start
  let N := Z.B*Z.Q
  let term : Word w := ShrinkInput.termHead X start
  let stride : Word w := 10
  let end0 := start+tableWords L
  have budget : X.positions*ShrinkLevelSpace.tableFactor S ≤ tableWords L := by
    change X.positions*ShrinkLevelSpace.tableFactor S ≤ positions*(BlockProgram.allocationShape B).slots*(BlockProgram.allocationShape B).fields
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul size (BlockProgram.field_rates B base.val positions blocks).1
  have ptr := (ShrinkLevelSpace.packed_ends S i X start 0 0 0 w)
  have res := (ShrinkLevelSpace.resident_table S i X start arena w).2
  have endFit : end0 < 2^w := tableStop_lt L old (0 : Fin 6) le_rfl room
  have arenaFit : (layout X arena).endAddr < 2^w := res.trans_lt (tableStop_lt L old (5 : Fin 6) budget room)
  have before : end0 ≤ arena := tableEnd_le_tableBase L old (a := (0 : Fin 6)) (b := (5 : Fin 6)) (by decide : (0 : Fin 6)<5)
  have src : ShrinkInput.stop X start ≤ end0 := ptr.1.trans (Nat.add_le_add_left budget _)
  have termCap : ShrinkInput.termEnd X start 10 ≤ end0 := ptr.2.1.trans (Nat.add_le_add_left budget _)
  have selected : SelectedFinish.stop X term stride ≤ end0 := ptr.2.2.1.trans (Nat.add_le_add_left budget _)
  have low := levelStart_mono L (Nat.zero_le old.val)
  have hbase : levelStart L old+66 ≤ start := by
    change levelStart L old+66 ≤ (levelStart L old+66)+6*slotCapacity L+0*tableWords L
    omega
  have hstart : start ≤ end0 := Nat.le_add_right ..
  have hrange := prefix_order X start
  change start ≤ Z.gathered+N ∧ Z.gathered+N+ShrinkTermInputs.motifCount X ≤ ShrinkInput.stop X start at hrange
  have absVal : abs.val=Z.gathered+N := Nat.mod_eq_of_lt (show Z.gathered+N < 2^w by omega)
  have termVal : term.val = ShrinkInput.stop X start+2*N := by
    apply Nat.mod_eq_of_lt
    change ShrinkInput.stop X start+2*N < 2^w
    change ShrinkInput.stop X start+2*N+N*10 ≤ end0 at termCap
    omega
  have upto : SelectedArena.roleBase X term stride+4*DemandRAM.absoluteCount X ≤ end0 := by
    apply le_trans _ selected
    change SelectedArena.endAddr X term stride ≤ SelectedArena.endAddr X term stride + _ + _
    omega
  have roleVal : roles.val = SelectedArena.roleBase X term stride := Nat.mod_eq_of_lt (show SelectedArena.roleBase X term stride < 2^w by omega)
  have lower : term.val ≤ SelectedArena.origin X term stride := Nat.le_add_right ..
  have split : SelectedArena.origin X term stride+2 < SelectedArena.roleBase X term stride := by
    change SelectedArena.origin X term stride+2 < SelectedArena.origin X term stride+3+4*_
    omega
  have length : (PairSimulation.LocalHistory.shrinkMotifOrder X).length = ShrinkTermInputs.motifCount X := rfl
  have all : Areas X arena abs roles := by
    refine ⟨arenaFit,?_,?_,.inl ?_,.inl ?_,by omega⟩
    · rw [absVal,length]; omega
    · rw [roleVal]; omega
    · rw [absVal,length]; omega
    · rw [roleVal]; omega
  change Areas X arena abs roles ∧ H ≤ abs.val ∧ H ≤ roles.val ∧
    levelStart L old+36 ≤ SelectedArena.origin X term stride+2 ∧ SelectedArena.origin X term stride+2 < arena ∧
    ShrinkInput.termEnd X start 10 < 2^w ∧ 10 < 2^w ∧ levelStart L old+66 ≤ 2^w ∧ roles.val=_
  rw [absVal,roleVal]
  exact ⟨all,by omega,by omega,by omega,by omega,termCap.trans_lt endFit,by omega,by omega,rfl⟩

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentHeaders
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Publishing the six resident-directory heads of a shrinking level -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentsPlan

open BurstRAM BlockPlanner PhaseRecipe ShrinkResidentLayout
open scoped Fin.CommRing

variable {w : ℕ}

theorem header_bank_eq (I : SelectedPlan.Inputs) (first oldLevel : Expr) (pub : Fin 5 → Word w)
    (st : Word w) (m : Memory w) (level : ℕ) (L : Layout) (h : Ready I first pub st m L)
    (levelWord : Expr.eval pub st m oldLevel = (level : Word w)) (i : Fin 6) :
    (fun j => Expr.eval pub st m ((headerVisit I first oldLevel i).params j)) = headerBank level L w i := by
  funext j
  fin_cases j
  · change Expr.eval pub st m oldLevel + ((30+i.val : ℕ) : Word w) = ((level+(30+i.val) : ℕ) : Word w)
    simp only [levelWord,Nat.cast_add]
  · change Expr.eval pub st m (heads I first i) = (headValues L i : Word w)
    fin_cases i
    · exact owner_val I first pub st m L h false
    · exact counts_val I first pub st m L h false
    · exact rows_val I first pub st m L h false
    · exact owner_val I first pub st m L h true
    · exact counts_val I first pub st m L h true
    · exact rows_val I first pub st m L h true

theorem header_source (I : SelectedPlan.Inputs) (first oldLevel : Expr) (level : ℕ) (L : Layout)
    (i : Fin 6) (m : Memory w) :
    headerSource I first oldLevel level L i m [headerReport level L w i] := by
  have run := (publish_native (oldLevel.add (.lit (30+i.val))) (heads I first i) (headerBank level L w i) 0 m).1
  dsimp only [headerSource,runSegment,headerVisit]
  rw [run,zero_add]
  rfl

private theorem addr_word (level : ℕ) (L : Layout) (fit : level+36 ≤ 2^w) (i : Fin 6) :
    (headerBank level L w i 0).val = level+(30+i.val) := Nat.mod_eq_of_lt (by have := i.isLt; omega)

/-- A list of successful publishers sets exactly its addressed head cells. -/
private theorem publish_effect (level : ℕ) (L : Layout) (fit : level+36 ≤ 2^w)
    (is : List (Fin 6)) (m : Memory w) :
    let out := after m (eventLog (is.map (headerReport level L w)))
    (∀ i ∈ is, out (level+(30+i.val)) = (headValues L i : Word w)) ∧
      (∀ x, (∀ i ∈ is, x ≠ level+(30+i.val)) → out x = m x) := by
  induction is generalizing m with
  | nil => exact ⟨fun _ hi => False.elim (List.not_mem_nil hi),fun _ _ => rfl⟩
  | cons i is ih =>
    let one := writeMemory m (headerBank level L w i 0) (headerBank level L w i 1)
    have frame : after m (eventLog ((i::is).map (headerReport level L w))) =
        after one (eventLog (is.map (headerReport level L w))) := by
      change after m ((headerReport level L w i).events ++ eventLog _) = _
      rw [after,List.foldl_append]; rfl
    obtain ⟨written,kept⟩ := ih one
    dsimp only
    rw [frame]
    constructor
    · intro j hj
      by_cases found : j ∈ is
      · exact written j found
      · have same : j=i := (List.mem_cons.mp hj).resolve_right found
        subst j
        have unique (k : Fin 6) (hk : k ∈ is) : level+(30+i.val) ≠ level+(30+k.val) := by
          intro eq
          have same : i=k := Fin.ext (by omega)
          exact found (same.symm ▸ hk)
        rw [kept _ unique]
        change (if _ then _ else _) = _
        rw [addr_word level L fit,ite_eq_left rfl]; rfl
    · intro x hx
      rw [kept x (fun j hj => hx j (List.mem_cons_of_mem _ hj))]
      change (if _ then _ else _) = _
      rw [addr_word level L fit,ite_eq_right (hx i (List.mem_cons_self ..))]

/-- The six heads are available at fixed offsets 30 through 35, and
other addresses retain their contents after these one-write calls. -/
theorem published (level : ℕ) (L : Layout) (fit : level+36 ≤ 2^w) (m : Memory w) :
    let out := after m (eventLog (List.ofFn (headerReport level L w)))
    (∀ i : Fin 6, out (level+(30+i.val)) = (headValues L i : Word w)) ∧
      (∀ x, x<level+30 ∨ level+36≤x → out x = m x) := by
  obtain ⟨stored,frame⟩ := publish_effect level L fit (List.finRange 6) m
  rw [← List.ofFn_eq_map] at stored frame
  exact ⟨fun i => stored i (List.mem_finRange i),fun x hx => frame x (fun i _ => by have := i.isLt; omega)⟩

end CompressorRecords.ShrinkResidentsPlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotOrdinals
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guarded cursors of the shrinking slot program

Each successful slot worker advances the dense ordinal by exactly one,
including the guarded append into an owner's row. A run whose writes lie
outside the active scheduler controls passes every dispatch guard when
the initial row is ready and its exclusive stop fits the word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan.Scheduled

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Schedule
open scoped Fin.CommRing

variable {w d : ℕ}

private theorem result_of_run {Q : Type*} {M : BurstRAM.Program w Q} {f : ℕ} {i : Word w}
    {m : Memory w} {r : Report w} {es : List (Event w)}
    (known : execute M f (M.start i) m [] = some ⟨es,some (i+1)⟩)
    (run : execute M f (M.start i) m [] = some r) : r.result = some (i+1) :=
  congrArg Report.result (Option.some.inj (run.symm.trans known))

private theorem append_result (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (r : Report w) :
    let M := (template collectPreimage 3).instantiate w p
    execute M.program 23 (M.program.start i) m [] = some r → r.result = some (i+1) := by
  intro M run
  by_cases h : i < p 0 ∧ ownerAt p m i < p 2 ∧ m (countAt p (ownerAt p m i)).val < p 4
  · exact result_of_run (collectPreimage_native p m i h.1 h.2.1 h.2.2) run
  · change execute M.program (1+collectPreimage.length) ⟨M.entry,i,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _ at run
    rw [execute_template,run_eq_trace,collectPreimage_invalid p i _ m h] at run
    contradiction

end CompressorRecords.ShrinkSlotPlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFillFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Probe addresses in the shrinking slot array passes

The append pass reads the owner and count columns and writes the count and row
columns. Scattering the resulting real rows, or the base-mate permutation, reads
the forward column and writes the inverse column. These bounds apply to the
actual chronological event log, so a scheduler can change unrelated control cells
and replay the same native calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotFillFootprint

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectPreimage_reject)
open _root_.OAI.Computability.VPVNP.CompressorRecords (countAt_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

variable {w : ℕ}

private theorem append_visit {p : Fin 6 → Word w} (regions : RowRegions p) (m : Memory w) (i : Word w)
    (hi : i < p 0) (ho : ownerAt p m i < p 2) (hcap : m (countAt p (ownerAt p m i)).val < p 4) :
    Reads (AppendReads p) (collectEvents p m i) ∧ Writes (AppendWrites p) (collectEvents p m i) := by
  let u := ownerAt p m i
  let len := m (countAt p u).val
  have hb := regions.ownersBeforeCounts
  have hw := (p 3).isLt
  have hfit := regions.rowsFit
  change i.val < (p 0).val at hi
  change u.val < (p 2).val at ho
  change len.val < (p 4).val at hcap
  have oaddr : InColumn (p 1).val (p 0).val (p 1 + i).val := by
    rw [InColumn, Fin.val_add, Nat.mod_eq_of_lt (by omega)]; omega
  have caddr : InColumn (p 3).val (p 2).val (countAt p u).val := by
    rw [InColumn, countAt_val regions ho]; omega
  have mul := Nat.mul_le_mul_right (p 4).val (Nat.succ_le_of_lt ho)
  rw [Nat.succ_mul] at mul
  have daddr : InColumn (p 5).val ((p 2).val*(p 4).val) (rowAt p u + len).val := by
    rw [InColumn, Fin.val_add, rowAt_val regions ho, Nat.mod_eq_of_lt (by omega)]; omega
  constructor <;> intro a v h
  · simp only [collectEvents, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
      Event.read.injEq] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inl oaddr
    · exact .inr caddr
  · simp only [collectEvents, List.mem_cons, List.not_mem_nil, or_false, false_or, reduceCtorEq,
      Event.write.injEq] at h
    rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact .inr daddr
    · exact .inl caddr

/-- Native append bounds for a successful partial or complete scan. The guards
on each call suffice for these bounds even with arbitrary starting memory. -/
theorem append_run {p : Fin 6 → Word w} (regions : RowRegions p) {m : Memory w} {i : Word w}
    {steps : ℕ} {rs : List (Report w)}
    (run : runSegment ((template collectPreimage 3).instantiate w p).program 23 (some i) m
      (List.replicate steps []) = some rs) :
    Reads (AppendReads p) (eventLog rs) ∧ Writes (AppendWrites p) (eventLog rs) := by
  induction steps generalizing m i rs with
  | zero =>
    change some [] = some rs at run
    cases run
    simp [eventLog, Reads, Writes]
  | succ steps ih =>
    rw [List.replicate_succ, runSegment] at run
    by_cases ok : i < p 0 ∧ ownerAt p m i < p 2 ∧ m (countAt p (ownerAt p m i)).val < p 4
    · rw [collectPreimage_native p m i ok.1 ok.2.1 ok.2.2] at run
      obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp run
      obtain ⟨tr, tw⟩ := ih ht
      obtain ⟨hr, hw⟩ := append_visit regions m i ok.1 ok.2.1 ok.2.2
      exact ⟨fun a v h => (List.mem_append.mp h).elim (hr a v) (tr a v),
        fun a v h => (List.mem_append.mp h).elim (hw a v) (tw a v)⟩
    · rw [collectPreimage_reject p m i ok] at run
      cases run

open SlotLevel

end CompressorRecords.SlotFillFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedScans
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Progress and address bounds of selected layout and child-directory scans -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkHistoryTrace

open BurstRAM Compression PrimedStackRAM SourceTransport SelectedArena
open scoped Fin.CommRing Classical

variable {w : ℕ}

theorem emptyScanned {Q : Type*} (P : BurstRAM.Program w Q) (f : ℕ)
    (advance : ∀ m i r, execute P f (P.start i) m [] = some r → r.result=some (i+1))
    {j n N : ℕ} (size : j+n=N) (m : Memory w) (rs : List (Report w))
    (run : runSegment P f (some (j : Word w)) m (List.replicate n [])=some rs) :
    StageFrame.Scanned j N rs := by
  induction n generalizing j rs m with
  | zero =>
    change some []=some rs at run
    rw [← Option.some.inj run,show j=N by omega]
    exact .done _
  | succ n ih =>
    rw [List.replicate_succ,runSegment] at run
    cases head : execute P f (P.start (j : Word w)) m [] with
    | none => rw [head] at run; contradiction
    | some r =>
      rw [head] at run
      obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp run
      have ret := advance m (j : Word w) r head
      rw [← Nat.cast_add_one] at ret
      rw [ret] at ht
      exact .next (by omega) ret (ih (by omega) _ tail ht)

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.Scheduled (append_result)

theorem append_scanned (p : Fin 6 → Word w) (n : ℕ) (m : Memory w) (rs : List (Report w))
    (run : runSegment ((template collectPreimage 3).instantiate w p).program 23 (some 0) m (List.replicate n [])=some rs) :
    StageFrame.Scanned 0 n rs :=
  emptyScanned _ _ (append_result p) (Nat.zero_add n) m rs run

theorem clear_scanned (b : Word w) (n : ℕ) (room : b.val+n ≤ 2^w) (m : Memory w) (rs : List (Report w))
    (run : runSegment ((template SliceRAM.clearOps 0).instantiate w (fun _ => b)).program 8 (some 0) m (List.replicate n [])=some rs) :
    StageFrame.Scanned 0 n rs ∧ Reads (fun _ => False) (eventLog rs) ∧
      Writes (SlotFillFootprint.InColumn b.val n) (eventLog rs) := by
  obtain ⟨hs,_,hr,hw⟩ := StageFrame.scan _ 8 0 n (fun _ _ => True)
    (fun _ i => (SliceRAM.clearReport b i).events) (fun _ => False) (SlotFillFootprint.InColumn b.val n)
    (fun j _ _ mem => SliceRAM.clearVisit_native b (j : Word w) mem) (fun j _ hj mem _ => by
      have addr : (b+(j : Word w)).val=b.val+j := by
        rw [Fin.val_add,Fin.val_natCast,Nat.mod_eq_of_lt (show j<2^w by omega),Nat.mod_eq_of_lt (show b.val+j<2^w by omega)]
      refine ⟨trivial,?_,?_⟩
      · intro a v h; simp [SliceRAM.clearReport] at h
      · intro a v h
        simp [SliceRAM.clearReport] at h
        rw [h.1,addr]; exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)
    (Nat.zero_le n) m rs trivial (by simpa only [Nat.sub_zero,Nat.cast_zero] using run)
  exact ⟨hs,hr,hw⟩

end CompressorRecords.ShrinkHistoryTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorResidentPacketScans
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Cursors and probe addresses in the resident counter, append, and publication scans -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM PrimedStackRAM SourceTransport SourceOnline ShrinkResidentLayout ShrinkResidentRun
open scoped Fin.CommRing

variable {w : ℕ}

theorem clear_bounds {base : Word w} {n : ℕ} (fit : base.val+n < 2^w) {m : Memory w} {rs : List (Report w)}
    (run : runSegment ((template SliceRAM.clearOps 0).instantiate w (fun _ => base)).program 8 (some 0) m
      (List.replicate n []) = some rs) :
    Progress (n : Word w) 0 rs ∧ Reads (fun _ => False) (eventLog rs) ∧
      Writes (fun x => base.val ≤ x ∧ x < base.val+n) (eventLog rs) := by
  obtain ⟨order,read,write⟩ := ShrinkHistoryTrace.clear_scanned base n fit.le m rs run
  exact ⟨order.toProgress (by omega),read,write⟩

theorem append_bounds {p : Fin 6 → Word w} (regions : RowRegions p) {m : Memory w} {rs : List (Report w)}
    (run : runSegment ((template collectPreimage 3).instantiate w p).program 23 (some 0) m
      (List.replicate (p 0).val []) = some rs) :
    Progress (p 0) 0 rs ∧ Reads (SlotFillFootprint.AppendReads p) (eventLog rs) ∧
      Writes (SlotFillFootprint.AppendWrites p) (eventLog rs) := by
  have order := ShrinkHistoryTrace.append_scanned p (p 0).val m rs run
  have prog := order.toProgress (p 0).isLt
  have word : ((p 0).val : Word w) = p 0 := Fin.ext (Nat.mod_eq_of_lt (p 0).isLt)
  rw [word] at prog
  exact ⟨prog,SlotFillFootprint.append_run regions run⟩

variable {a g : ℕ} (X : State a (packingLaneBits a g)) (first : ℕ) (absolute roles : Word w) (side maps : Bool)
variable {m : Memory w} {r : Passes w} (h : Built X first absolute roles side maps m r)

include h in
theorem counter_scan (fit : (layout X first).endAddr < 2^w) :
    Progress ((layout X first).sites : Word w) 0 r.clear ∧ Reads (fun _ => False) (eventLog r.clear) ∧
      Writes (fun x => (layout X first).counts maps ≤ x ∧ x < (layout X first).rows maps) (eventLog r.clear) := by
  obtain ⟨_,_,_,_,hc,_,_⟩ := frame X first maps fit
  obtain ⟨_,_,next,stop⟩ := (layout X first).ranges maps
  let p := outputBank (w := w) X first maps
  change (p 3).val = _ at hc
  have bound : (p 3).val+(layout X first).sites < 2^w := by omega
  obtain ⟨prog,rd,wr⟩ := clear_bounds bound h.clear
  rw [hc,next] at wr
  exact ⟨prog,rd,wr⟩

include h in
theorem preimage_scan (fit : (layout X first).endAddr < 2^w) :
    Progress ((layout X first).size maps : Word w) 0 r.collect ∧
      Reads (fun x => first ≤ x ∧ x < (layout X first).endAddr) (eventLog r.collect) ∧
      Writes (fun x => first ≤ x ∧ x < (layout X first).endAddr) (eventLog r.collect) := by
  let L := layout X first
  let p := outputBank (w := w) X first maps
  obtain ⟨reg,h0,h1,h2,h3,h4,h5⟩ := frame X first maps fit
  have h0p : (p 0).val = L.size maps := h0
  have run := h.collect
  change runSegment _ 23 _ _ (List.replicate (L.size maps) []) = some r.collect at run
  rw [← h0p] at run
  obtain ⟨prog,rd,wr⟩ := append_bounds reg run
  obtain ⟨owner,counts,rows,last⟩ := L.ranges maps
  have size := size_eq_rows X first maps
  refine ⟨prog,?_,?_⟩
  · intro a v hit
    have ha := rd a v hit
    simp only [SlotFillFootprint.AppendReads,SlotFillFootprint.InColumn,h0,h1,h3,h2] at ha
    change first ≤ a.val ∧ a.val < L.endAddr
    change (L.owner maps ≤ a.val ∧ a.val < L.owner maps+L.size maps) ∨
      (L.counts maps ≤ a.val ∧ a.val < L.counts maps+L.sites) at ha
    change first ≤ L.owner maps at owner
    omega
  · intro a v hit
    have ha := wr a v hit
    simp only [SlotFillFootprint.AppendWrites,SlotFillFootprint.InColumn,h3,h2,h5,h4] at ha
    change first ≤ a.val ∧ a.val < L.endAddr
    change (L.counts maps ≤ a.val ∧ a.val < L.counts maps+L.sites) ∨
      (L.rows maps ≤ a.val ∧ a.val < L.rows maps+L.sites*rowCapacity _ maps) at ha
    change L.size maps = L.sites*rowCapacity _ maps at size
    change first ≤ L.owner maps at owner
    omega

theorem header_scan (level : ℕ) (L : Layout) (j : Fin 6) (fit : level+36 ≤ 2^w) :
    let rs := [ShrinkResidentsPlan.headerReport level L w j]
    Progress (1 : Word w) 0 rs ∧ Reads (fun _ => False) (eventLog rs) ∧
      Writes (fun x => x = level+(30+j.val)) (eventLog rs) := by
  refine ⟨.next ?_ rfl (.done le_rfl),?_,?_⟩
  · change 0 % (2^w) < 1 % (2^w)
    rw [Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1 < 2^w)]
    decide
  · intro a v hv
    simp [eventLog,ShrinkResidentsPlan.headerReport] at hv
  · intro a v hv
    simp only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil,ShrinkResidentsPlan.headerReport,
      List.mem_cons,List.not_mem_nil,or_false,false_or,reduceCtorEq,Event.write.injEq] at hv
    obtain ⟨rfl,_⟩ := hv
    exact Nat.mod_eq_of_lt (by have := j.isLt; omega)

end CompressorRecords.ShrinkResidentPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.choiceBits_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Accesses and guard progress of the two native resident-owner scans -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkResidentDirectory

open BurstRAM Compression SourceTransport ResidentOwners PairSimulation.LocalHistory
open scoped Fin.CommRing Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (maps : Bool) (p : Fin 4 → Word w)

open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory (role_lt_end)
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentDirectory (motif_lt)

set_option maxHeartbeats 1800000 in
/-- At each reset the absolute-CD word is still live, so the second
indirect read lies in the selected role rows. Each write advances through
the dense owner column. -/
theorem Written.scanned {side : Bool} {m : Memory w} {rs : List (Report w)}
    (written : Written X maps p side m rs) (hs : p 2 = (side.toNat : Word w))
    (areas : Areas X maps p) (dir : Absolute X (p 0) m) :
    StageFrame.Scanned 0 (oldOrder X maps).length rs ∧
    Reads (readable X p) (eventLog rs) ∧ Writes (writable X maps p) (eventLog rs) := by
  let n := (oldOrder X maps).length
  let W := (worker maps).table.instantiate w p
  let es := fun (mem : Memory w) (i : Word w) => (report maps p i mem).events
  have step (j : ℕ) (_ : 0 ≤ j) (hj : j < n) (mem : Memory w) (hd : Absolute X (p 0) mem) :
      Absolute X (p 0) (after mem (es mem (j : Word w))) ∧
        Reads (readable X p) (es mem (j : Word w)) ∧ Writes (writable X maps p) (es mem (j : Word w)) := by
    let i : Fin n := ⟨j,hj⟩
    let u := (oldOrder X maps).entries i
    let word := (j : Word w)
    have room := areas.ownerRoom
    change (p 3).val+n ≤ 2^w at room
    have val : word.val=j := Nat.mod_eq_of_lt (by omega)
    have ow : (p 3+word).val=(p 3).val+j := by rw [Fin.val_add,val,Nat.mod_eq_of_lt (by omega)]
    have absRead : readable X p (absoluteAddr maps p word).val := by
      change readable X p (absoluteAddr maps p (i.val : Word w)).val
      rw [absolute_address X maps p areas i]
      exact .inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left (motif_lt X u.1) _⟩
    have roleRead : readable X p (roleAddr maps p mem word).val := by
      change readable X p (roleAddr maps p mem (i.val : Word w)).val
      rw [role_address X maps p hs areas hd i]
      exact .inr ⟨(Nat.le_add_right ..).trans (Nat.le_add_right ..),role_lt_end X p u.1 _⟩
    have write : writable X maps p (p 3+word).val := by rw [ow]; exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩
    refine ⟨?_,?_,?_⟩
    · intro b
      have eqLen := Fintype.card_congr (ShrinkMotifOrder.stateNumber X)
      rw [Fintype.card_fin] at eqLen
      have hb : b.val < (shrinkMotifOrder X).length := b.isLt.trans_eq eqLen.symm
      have neq : (p 0).val+b.val ≠ (p 3+word).val := by
        rw [ow]
        rcases areas.absoluteApart with h | h <;> dsimp only [n] at hj <;> omega
      change (after mem (report maps p word mem).events ((p 0).val+b.val)).val = _
      rw [(ResidentOwners.native maps p word mem).2.1,writeMemory,ite_eq_right neq]
      exact hd b
    · intro a v hv
      change Event.read a v ∈ (report maps p word mem).events at hv
      simp [report] at hv
      rcases hv with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact absRead
      · exact roleRead
    · intro a v hv
      change Event.write a v ∈ (report maps p word mem).events at hv
      simp [report] at hv
      exact hv.1 ▸ write
  obtain ⟨shape,_,rd,wr⟩ := StageFrame.scan W.program (1+(code maps).length) 0 n
    (fun _ mem => Absolute X (p 0) mem) es (readable X p) (writable X maps p)
    (fun _ _ _ mem => (ResidentOwners.native maps p _ mem).1) step (Nat.zero_le _) m rs dir (by simpa only [Nat.sub_zero,Nat.cast_zero] using written.native)
  exact ⟨shape,rd,wr⟩

end CompressorRecords.ShrinkResidentDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The twelve resident-directory visits in the installed compressor script

The old hidden and map directories each use an owner scan, a counter clear
and a guarded append. Six single-word publishers then install their heads
at offsets 30 through 35. The window starts after the 36 preceding visits
of the same shrinking substep.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe DescriptorSpace PrimedStackRAM SourceTransport
open ShrinkResidentRun ShrinkResidentLayout
open scoped Fin.CommRing

theorem Plan.ordered (P : Plan) : order.map (Stage.visit P) = P.visits := by
  simp only [order,List.map_append,List.map_map,Plan.visits,ShrinkResidentsPlan.visits,
    ShrinkResidentsPlan.publications,List.ofFn_eq_map]
  rfl

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)

theorem window_offset : (window B i).before.length = (BlockIndex.earlier B i).length+36 := by
  change (BlockIndex.earlier B i ++ prior B i).length = _
  rw [List.length_append,prior,ShrinkBlockInputs.beforeSlices_length]

variable {w : ℕ}

theorem Stage.clock (j : Stage) : 0 < j.fuel ∧ j.fuel ≤ 40 := by
  cases j with
  | owners maps => cases maps <;> decide
  | clear | append | header => simp [Stage.fuel]

theorem OperandValues.words {P : Plan} {D : Values w} {pub : Fin 5 → Word w} {st : Word w} {mem : Memory w}
    (h : OperandValues P D pub st mem) (j : Stage) :
    (j.visit P).initial.eval pub st mem = 0 ∧ (j.visit P).stop.eval pub st mem = (j.limit D : Word w) ∧
      (fun t => ((j.visit P).params t).eval pub st mem) = j.bank P D := by
  have size := ShrinkResidentsPlan.size_val P.chosen P.first pub st mem D.layout h.ready
  have owner := ShrinkResidentsPlan.owner_val P.chosen P.first pub st mem D.layout h.ready
  have counts := ShrinkResidentsPlan.counts_val P.chosen P.first pub st mem D.layout h.ready
  cases j with
  | owners maps =>
    refine ⟨rfl,size maps,?_⟩
    funext t
    fin_cases t <;> first | exact h.absolute | exact h.role | exact h.side | exact owner maps
  | clear maps => exact ⟨rfl,h.ready.sites,funext fun _ => counts maps⟩
  | append maps => exact ⟨rfl,size maps,ShrinkResidentsPlan.bank_val P.chosen P.first pub st mem D.layout h.ready P.exponent maps⟩
  | header t => exact ⟨rfl,rfl,ShrinkResidentsPlan.header_bank_eq P.chosen P.first P.oldLevel pub st mem D.level D.layout h.ready h.oldLevel t⟩

theorem OperandReads.supported {P : Plan} {data : ℕ → Prop} {pub : Fin 5 → Word w} {st : Word w} {mem : Memory w}
    (h : OperandReads P data pub st mem) (j : Stage) : HeaderOperands.Supported data pub st mem (j.visit P) := by
  let rd := fun x : Expr => x.ReadsFrom data pub st mem
  have size (b) : rd (ShrinkResidentsPlan.size P.chosen b) := ⟨h.motifs,trivial⟩
  have owner (b) : rd (ShrinkResidentsPlan.owner P.chosen P.first b) := by
    cases b
    · exact h.first
    · exact ⟨⟨⟨h.first,size false⟩,h.sites⟩,size false⟩
  have counts (b) : rd (ShrinkResidentsPlan.counts P.chosen P.first b) := ⟨owner b,size b⟩
  have rows (b) : rd (ShrinkResidentsPlan.rows P.chosen P.first b) := ⟨counts b,h.sites⟩
  cases j with
  | owners b =>
    refine ⟨trivial,size b,?_⟩
    intro t; fin_cases t <;> first | exact h.absolute | exact h.role | exact h.layout | exact owner b
  | clear b => exact ⟨trivial,h.sites,fun _ => counts b⟩
  | append b =>
    refine ⟨trivial,size b,?_⟩
    intro t; fin_cases t <;> first | exact size b | exact owner b | exact h.sites | exact counts b | exact rows b | trivial
  | header i =>
    refine ⟨trivial,trivial,?_⟩
    intro t
    fin_cases t
    · exact ⟨h.level,trivial⟩
    · fin_cases i <;> first | exact owner false | exact counts false | exact rows false
                            | exact owner true | exact counts true | exact rows true

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorResidentNativeWalk
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Chronological native source walk of the resident directories -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe SourceTransport SourceOnline
open ShrinkResidentRun ShrinkResidentLayout
open scoped Fin.CommRing

variable {w : ℕ}

variable (P : Plan) {g : ℕ} (X : State P.exponent (packingLaneBits P.exponent g))
variable (first level : ℕ) (absolute role : Word w) (side : Bool)

local notation "D" => values P X first level absolute role side

theorem scan_walk (maps : Bool) {m : Memory w} {r : Passes w}
    (built : Built X first absolute role side maps m r)
    (space : Areas X first absolute role) (dir : ShrinkResidentDirectory.Absolute X absolute m)
    (low : ℕ) (dataStart : low ≤ first) (absStart : low ≤ absolute.val) (roleStart : low ≤ role.val) :
    SourceWalk (Native P D low) (scans maps) m r.all := by
  let L := layout X first
  let p := ownerBank X first absolute role side maps
  obtain ⟨shape,rd,wr⟩ := built.owners.scanned X maps p rfl (space.owner side maps) dir
  obtain ⟨_,h0,h1,_,_,_,_⟩ := frame X first maps space.fit
  change (p 3).val = L.owner maps at h1
  have nfit : L.size maps < 2^w := h0 ▸ ((layout X first).params P.exponent maps w 0).isLt
  obtain ⟨owner,counts,rows,last⟩ := L.ranges maps
  change first ≤ L.owner maps at owner
  have owners : Native P D low (.owners maps) m r.owners := by
    refine ⟨built.owners.native,shape.toProgress nfit,?_,?_⟩
    · intro a v ha
      rcases rd a v ha with h|h
      · exact absStart.trans h.1
      · exact roleStart.trans h.1
    · intro a v ha
      have h := wr a v ha
      change (p 3).val ≤ a.val ∧ a.val < (p 3).val+L.size maps at h
      rw [h1] at h
      exact .inl ⟨owner.trans h.1,by change a.val < L.endAddr; omega⟩
  obtain ⟨cp,cr,cw⟩ := counter_scan X first absolute role side maps built space.fit
  have clear : Native P D low (.clear maps) (r.mid m) r.clear := by
    refine ⟨built.clear,cp,fun a v hv => False.elim (cr a v hv),?_⟩
    intro a v hv
    have ha := cw a v hv
    change L.counts maps ≤ a.val ∧ a.val < L.rows maps at ha
    exact .inl ⟨by change first ≤ a.val; omega,by change a.val < L.endAddr; omega⟩
  obtain ⟨ap,ar,aw⟩ := preimage_scan X first absolute role side maps built space.fit
  have append : Native P D low (.append maps) (r.cleared m) r.collect :=
    ⟨built.collect,ap,fun a v h => dataStart.trans (ar a v h).1,fun a v h => .inl (aw a v h)⟩
  have path := SourceWalk.next owners (SourceWalk.next clear (SourceWalk.singleton append))
  simpa only [scans,Passes.all,List.append_assoc] using path

theorem publish_walk (low : ℕ) (fit : level+36 ≤ 2^w) (m : Memory w) :
    SourceWalk (Native P D low) ((List.finRange 6).map Stage.header) m
      (List.ofFn (ShrinkResidentsPlan.headerReport level (layout X first) w)) := by
  let L := layout X first
  have go (is : List (Fin 6)) (mem : Memory w) :
      SourceWalk (Native P D low) (is.map Stage.header) mem (is.map (ShrinkResidentsPlan.headerReport level L w)) := by
    induction is generalizing mem with
    | nil => exact .done _
    | cons i is ih =>
      have shape := header_scan (w := w) level L i fit
      refine SourceWalk.next (rs := [ShrinkResidentsPlan.headerReport level L w i]) ?_ (ih _)
      refine ⟨ShrinkResidentsPlan.header_source P.chosen P.first P.oldLevel level L i mem,shape.1,
        fun a v ha => False.elim (shape.2.1 a v ha),?_⟩
      intro a v ha
      have h := shape.2.2 a v ha
      change (first ≤ a.val ∧ a.val < L.endAddr) ∨ (level+30 ≤ a.val ∧ a.val < level+36)
      exact .inr (by have := i.isLt; omega)
  simpa only [List.ofFn_eq_map] using go (List.finRange 6) m

/-- Both tables and the six headers execute against the post-memory of the
preceding stage. All modified cells lie in the declared two intervals. -/
theorem native_walk (space : Areas X first absolute role) (m : Memory w)
    (dir : ShrinkResidentDirectory.Absolute X absolute m) (roles : DemandRAM.RoleColumns X side role.val m)
    (low : ℕ) (dataStart : low ≤ first) (absStart : low ≤ absolute.val) (roleStart : low ≤ role.val)
    (hdrFit : level+36 ≤ 2^w) :
    ∃ h r : Passes w, Built X first absolute role side false m h ∧
      Built X first absolute role side true (h.final m) r ∧
      SourceWalk (Native P D low) order m
        ((h.all++r.all)++List.ofFn (ShrinkResidentsPlan.headerReport level (layout X first) w)) := by
  obtain ⟨h,r,hh,hr,_,_⟩ := both X first absolute role side space m dir roles
  have dir' := (hh.inputs X first absolute role side false dir roles space).1
  have hw := scan_walk P X first level absolute role side false hh space dir low dataStart absStart roleStart
  have rw := scan_walk P X first level absolute role side true hr space dir' low dataStart absStart roleStart
  rw [← h.after_all m] at rw
  exact ⟨h,r,hh,hr,(hw.append rw).append (publish_walk P X first level absolute role side low hdrFit _)⟩

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotOperandTransport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Replaying shrinking slot operands after earlier workers

When memory agrees on the original roots, every load computes the same
address. The structural footprint therefore holds in the next memory and
may be widened to the scheduler's persistent operand region.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM PhaseRecipe SourceTransport

variable {w : ℕ} {small data : ℕ → Prop} {pub : Fin 5 → Word w} {state : Word w} {m m' : Memory w}

/-- A footprint is preserved when its input cells retain their contents,
including for a load whose address is computed by a nested load. -/
theorem PhaseRecipe.Expr.reads_transport (e : Expr) (reads : e.ReadsFrom small pub state m)
    (same : Agree small m m') (widen : ∀ x, small x → data x) : e.ReadsFrom data pub state m' := by
  induction e with
  | lit | state | publicWord => trivial
  | binary op a b ha hb => exact ⟨ha reads.1,hb reads.2⟩
  | load a ha =>
    refine ⟨ha reads.1,?_⟩
    rw [← a.eval_eq_of_reads reads.1 same]
    exact widen _ reads.2

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPacketGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packet groups from chronological source walks

The ordinal of a source packet is its position in the window, even when
two workers or two visits coincide. Each packet retains the source
segment's input memory, reports and tapes. An invariant can be carried
along the original report sequence to justify its launch operands.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM

namespace SourceWalk

variable {w : ℕ} {J : Type*} {src : J → Memory w → List (Report w) → Prop}
variable {js : List J} {m : Memory w} {rs : List (Report w)}

/-- Carry a memory invariant into the input of every source segment and
through the complete report log. -/
theorem with_invariant (walk : SourceWalk src js m rs) {I : Memory w → Prop} (start : I m)
    (step : ∀ j mem logs, src j mem logs → I mem → I (after mem (eventLog logs))) :
    SourceWalk (fun j mem logs ↦ src j mem logs ∧ I mem) js m rs ∧ I (after m (eventLog rs)) := by
  induction walk with
  | done => exact ⟨.done _, start⟩
  | @next j js m xs ys head _ ih =>
    obtain ⟨tail,finish⟩ := ih (step _ _ _ head start)
    exact ⟨.next ⟨head,start⟩ tail, by rwa [after_append]⟩

end SourceWalk

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorResidentPacketGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Launching the resident directory group in the repeated block

The planner rereads its size, address and layout inputs before every native
stage. The current group writes only the fresh table and the six designated
header cells. The inputs therefore keep their physical values through all
twelve stages, even though each stage sees the preceding report log.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe SourceTransport SourceOnline DescriptorSpace
open ShrinkResidentRun ShrinkResidentLayout
open scoped Classical Fin.CommRing

private theorem map_walk {J K : Type*} {w : ℕ} {source : J → Memory w → List (Report w) → Prop}
    {dest : K → Memory w → List (Report w) → Prop} (f : J → K)
    (convert : ∀ j m rs, source j m rs → dest (f j) m rs) {js : List J} {m : Memory w} {rs : List (Report w)}
    (walk : SourceWalk source js m rs) : SourceWalk dest (js.map f) m rs := by
  induction walk with
  | done => exact .done _
  | next head _ ih => exact .next (convert _ _ _ head) ih

theorem raw_walk {w : ℕ} {P : Plan} (D : Values w) {A : Script} (L : DescriptorSpace.Layout)
    (base : Word w) (t : ℕ) (m : Memory w) (rs : List (Report w))
    (values : OperandValues P D (Workspace.ports (Schedule.arity A.catalog) base).data (levelStart L (A.levelsPerBlock*t)) m)
    (roots : OperandReads P (fun x => Window.operandRegion A L base x ∧ ¬ Mutable D x)
      (Workspace.ports (Schedule.arity A.catalog) base).data (levelStart L (A.levelsPerBlock*t)) m)
    (lowArena : levelStart L 0 ≤ D.layout.first) (lowHeader : levelStart L 0 ≤ D.level)
    (walk : SourceWalk (Native P D (levelStart L 0)) order m rs) :
    SourceWalk (Window.Raw («A» := A) L base t 40) P.visits m rs := by
  let region := Window.operandRegion A L base
  let keep := fun x => region x ∧ ¬ Mutable D x
  let pub := (Workspace.ports (Schedule.arity A.catalog) base).data
  let state : Word w := levelStart L (A.levelsPerBlock*t)
  have stay (j : Stage) (mem : Memory w) (logs : List (Report w)) (native : Native P D (levelStart L 0) j mem logs)
      (same : Agree keep m mem) : Agree keep m (after mem (eventLog logs)) :=
    fun x hx => (same x hx).trans (after_outside mem native.write hx.2).symm
  have h := (walk.with_invariant (I := Agree keep m) (fun _ _ => rfl) stay).1
  rw [← P.ordered]
  apply map_walk (Stage.visit P) _ h
  intro j mem logs info
  obtain ⟨native,same⟩ := info
  let v := j.visit P
  have support := roots.supported j
  obtain ⟨first,stop,bank⟩ := values.words j
  have start : v.initial.eval pub state mem = 0 := (v.initial.eval_eq_of_reads support.initial same).symm.trans first
  have limit : v.stop.eval pub state mem = (j.limit D : Word w) := (v.stop.eval_eq_of_reads support.stop same).symm.trans stop
  have args : (fun k => (v.params k).eval pub state mem) = j.bank P D :=
    funext fun k => ((v.params k).eval_eq_of_reads (support.params k) same).symm.trans (congrFun bank k)
  refine ⟨j.fuel,List.replicate (j.limit D) [],j.clock.2,?_,?_⟩
  · refine ⟨j.clock.1,?_,?_,native.read,?_⟩
    · change runSegment ((v.worker.table.instantiate w (fun k => (v.params k).eval pub state mem)).program)
        j.fuel (some (v.initial.eval pub state mem)) mem _ = _
      rw [args,start]; exact native.run
    · change Progress (v.stop.eval pub state mem) (v.initial.eval pub state mem) logs
      rw [limit,start]; exact native.progress
    · intro a y hv
      rcases native.write a y hv with hit | hit
      · exact lowArena.trans hit.1
      · exact lowHeader.trans ((Nat.le_add_right ..).trans hit.1)
  · have widen : ∀ x, keep x → region x := fun _ hx => hx.1
    exact ⟨v.initial.reads_transport support.initial same widen,v.stop.reads_transport support.stop same widen,
      fun j => (v.params j).reads_transport (support.params j) same widen⟩

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
variable (base : Word w) (positions blocks t : ℕ)
local notation "A" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "H" => levelStart L 0
local notation "W" => window B i
local notation "pt" => Workspace.ports (Schedule.arity (BlockPlanner.Script.catalog (BlockProgram.script B))) base
local notation "pub" => Schedule.Ports.data pt
local notation "blockFirst" => BlockPlanner.Script.levelsPerBlock (BlockProgram.script B)*t
local notation "st" => (levelStart L blockFirst : Word w)
local notation "stepLevel" => blockFirst+i.val
local notation "oldHead" => levelStart L stepLevel
local notation "first" => tableBase L stepLevel (5 : Fin 6)
local notation "P" => plan B i

/-- The physical read bank survives the publications at offsets 30–35 and
all resident-array writes. Only the genuine selected score is loaded from
an address outside the immutable header words. -/
theorem root_reads (m : Memory w) (absolute role : Word w) (side : Bool)
    (entry : LevelFields.Entry L blockFirst pub st m) (levelFit : oldHead+66 ≤ 2^w)
    (pitchLow : ((pt).directory-1).val < H)
    (scoreLo : oldHead+36 ≤ ((SelectedPlan.layoutCell (P).chosen).eval pub st m).val)
    (scoreHi : ((SelectedPlan.layoutCell (P).chosen).eval pub st m).val < first) :
    OperandReads P (fun x => Window.operandRegion A L base x ∧ ¬ Mutable (values P X first oldHead absolute role side) x)
      pub st m := by
  let D := values P X first oldHead absolute role side
  let R := fun x => Window.operandRegion A L base x ∧ ¬ Mutable D x
  have oldLow : H ≤ oldHead := levelStart_mono L (Nat.zero_le stepLevel)
  have dataAfter : oldHead+66 ≤ first := by
    change oldHead+66 ≤ ((oldHead+66)+6*slotCapacity L)+5*tableWords L
    omega
  have outside (x : ℕ) (below : x<first) (header : x<oldHead+30 ∨ oldHead+36≤x) : ¬ Mutable D x := by
    rintro (h|h)
    · exact (not_le_of_gt below) h.1
    · change oldHead+30 ≤ x ∧ x < oldHead+36 at h; omega
  have pitch : R (pub 1-1).val := ⟨Or.inr (Or.inl rfl),outside _ (by change ((pt).directory-1).val < first; omega)
      (Or.inl (by change ((pt).directory-1).val < oldHead+30; omega))⟩
  have scalar (j : Fin 4) : R (oldHead+j.val) :=
    ⟨.inr (.inr (oldLow.trans (Nat.le_add_right ..))),outside _ (by have := j.isLt; omega) (.inl (by have := j.isLt; omega))⟩
  have table (j : Fin 6) : R (oldHead+(60+j.val)) :=
    ⟨.inr (.inr (oldLow.trans (Nat.le_add_right ..))),outside _ (by have := j.isLt; omega) (.inr (by omega))⟩
  have score : R ((SelectedPlan.layoutCell (P).chosen).eval pub st m).val :=
    ⟨.inr (.inr (oldLow.trans ((Nat.le_add_right ..).trans scoreLo))),outside _ scoreHi (.inr scoreLo)⟩
  obtain ⟨sites,motifs,arena,role,layout,abs,level⟩ :=
    BlockHeadReads.resident_operands_of B i R entry levelFit pitch scalar table score
  exact ⟨sites,motifs,arena,role,layout,abs,level⟩

/-- Assemble the native worker bank from the selected score and the original
ranked bundle's absolute-CD directory. Table five contains the resident arena. -/
theorem operand_values (m : Memory w) (term : Word w) (pre : Fin 14 → Word w) (inc : IncidenceDirectory w)
    (start : ℕ) (side : Bool)
    (entry : LevelFields.Entry L blockFirst pub st m) (room : oldHead+66 ≤ 2^w)
    (head : m (tableHead L stepLevel (5 : Fin 6)) = (first : Word w))
    (selected : SelectedPlan.Reads (P).chosen X pre inc term pub st m)
    (bundle : ShrinkBundlePlan.HeadValues X i.val (BlockProgram.arena B i.val 0) pub st m start)
    (chosen : m (((SelectedPlan.layoutCell (P).chosen).eval pub st m).val) = (side.toNat : Word w)) :
    let Z := ShrinkInput.plan X start
    let absolute : Word w := ((Z.gathered + Z.B*Z.Q : ℕ) : Word w)
    let role : Word w := SelectedArena.roleBase X term ((P).chosen.termStride : Word w)
    OperandValues P (values P X first oldHead absolute role side) pub st m := by
  intro Z absolute role
  have table : (BlockProgram.arena B i.val 5).eval pub st m = (first : Word w) :=
    (LevelFields.eval_table entry i.val (5 : Fin 6) (by change oldHead+54+6+5 < 2^w; omega)).trans head
  refine ⟨⟨selected.nextSites,selected.motifs,table⟩,LevelFields.eval_atLevel entry i.val,?_,
    SelectedPlan.roles_head (P).chosen X pre inc term pub st m selected,chosen⟩
  exact bundle.absoluteCD

/-- The selected and ranked operands come from the existing physical level
header and its term layout. -/
theorem header_values (m : Memory w) (inc : IncidenceDirectory w) (start : ℕ) (side : Bool)
    (entry : LevelFields.Entry L blockFirst pub st m) (room : oldHead+66 ≤ 2^w)
    (fields : ShrinkHeaderReads.Header i X inc start L blockFirst m)
    (termFit : ShrinkInput.termEnd X start 10 < 2^w) (wordFit : 10 < 2^w)
    (head : m (tableHead L stepLevel (5 : Fin 6)) = (first : Word w))
    (chosen : m (((SelectedPlan.layoutCell (P).chosen).eval pub st m).val) = (side.toNat : Word w)) :
    let Z := ShrinkInput.plan X start
    let absolute : Word w := ((Z.gathered + Z.B*Z.Q : ℕ) : Word w)
    let role : Word w := SelectedArena.roleBase X (ShrinkInput.termHead (w := w) X start) (10 : Word w)
    OperandValues P (values P X first oldHead absolute role side) pub st m := by
  intro Z absolute role
  have selected := (SelectedTailPackets.header_values B i X inc start pub st m fields entry termFit wordFit
    (fun _ => True) trivial (fun _ _ => trivial)).1
  have bundle := ShrinkBundlePlan.head_values X (fields.reads B entry)
  exact operand_values B i X base positions blocks t m _ _ inc start side entry room head selected bundle chosen

/-- Native, consecutive checked and prepared rows from the actual header
and selected role data. The width and the prior choice enter through RAM. -/
theorem group (m : Memory w) (absolute role : Word w) (side : Bool)
    (space : Areas X first absolute role) (dir : ShrinkResidentDirectory.Absolute X absolute m)
    (roles : DemandRAM.RoleColumns X side role.val m) (absLow : H ≤ absolute.val) (roleLow : H ≤ role.val)
    (vals : OperandValues P (values P X first oldHead absolute role side) pub st m)
    (scoreLo : oldHead+36 ≤ ((SelectedPlan.layoutCell (P).chosen).eval pub st m).val)
    (scoreHi : ((SelectedPlan.layoutCell (P).chosen).eval pub st m).val < first)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (ht : t < blocks) (cap : ℕ) (clockFits : clock B ≤ cap) :
    ∃ h r : Passes w, ∃ ps : List (SourceOnline.Packet A w),
      Built X first absolute role side false m h ∧ Built X first absolute role side true (h.final m) r ∧
      Group A L base cap ((A).initial.length+t*(A).block.length+(BlockIndex.earlier B i).length+36)
        (directoryRows L) m ps ∧ ps.map (fun p => p.stage.phase) = (W).indices ∧
      ps.flatMap SourceWalk.Packet.reports = (h.all++r.all)++List.ofFn (ShrinkResidentsPlan.headerReport oldHead (layout X first) w) ∧
      (∀ j : Fin 6, post m ps (oldHead+(30+j.val)) = (ShrinkResidentsPlan.headValues (layout X first) j : Word w)) ∧
      (∀ x, x < oldHead+30 ∨ oldHead+36 ≤ x → post m ps x = r.final (h.final m) x) ∧
      (∀ maps : Bool, ShrinkHistoryRows.Directory (ShrinkResidentDirectory.oldOrder X maps) (ShrinkHistoryRows.packedOrder X)
        (ShrinkResidentDirectory.place X maps side) (outputBank X first maps) (post m ps)) ∧
      RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) = (layout X first).charge := by
  let D := values P X first oldHead absolute role side
  have headerLow := levelStart_mono L (Nat.zero_le stepLevel)
  have dataAfter : oldHead+66 ≤ first := by
    change oldHead+66 ≤ ((oldHead+66)+6*slotCapacity L)+5*tableWords L
    omega
  have arenaFit : first < 2^w := by
    have ranges := (layout X first).ranges false
    have bound := space.fit
    obtain ⟨a,b,c,d⟩ := ranges
    change first ≤ (layout X first).owner false at a
    omega
  have floor : H ≤ first := headerLow.trans ((Nat.le_add_right ..).trans dataAfter)
  have hfit := floor.trans_lt arenaFit
  have entry : LevelFields.Entry L blockFirst pub st m := ⟨rfl,pitch⟩
  have arity := (BlockProgram.layout_arity B base.val positions blocks).symm
  have low := Window.lowCells («A» := A) L base arity rfl hfit
  have roots := root_reads B i X base positions blocks t m absolute role side entry (by omega) low.2 scoreLo scoreHi
  obtain ⟨h,r,hh,hr,walk⟩ := native_walk P X first oldHead absolute role side space m dir roles H floor
    absLow roleLow (by omega)
  have raw := raw_walk D L base t m _ vals roots floor headerLow walk
  have live (j : Fin (P).visits.length) : Window.ordinal («A» := A) t ((W).index j) < directoryRows L := by
    rw [(W).ordinal_index,BlockProgram.directory_rows,(A).calendar_total]
    have pos := ((W).position j).isLt
    have before := Nat.mul_le_mul_right (A).block.length ht
    rw [Nat.succ_mul] at before
    omega
  let recTime (j : Fin (A).size) := ((A).plan.recipes j).2.code.length+1+2*Schedule.Online.N (A).size (A).size+5
  have rc (j : Fin (A).size) (_ : j ∈ (W).indices) : recTime j ≤ cap :=
    (Finset.le_sup (f := recTime) (Finset.mem_univ j)).trans ((le_max_left ..).trans clockFits)
  have dc (j : Fin (A).size) (_ : j ∈ (W).indices) :
      40+3+4*(((A).catalog j).params+1)+2*Schedule.Online.N (A).size (A).size+5 ≤ cap := by
    have h := Schedule.params_le_arity (A).catalog j
    have bound : 40+3+4*(Schedule.arity (A).catalog+1)+2*Schedule.Online.N (A).size (A).size+5 ≤ cap :=
      (le_max_right ..).trans clockFits
    omega
  obtain ⟨ps,cert,stages,logs⟩ := (W).group L base t arity rfl hfit cap 40 m _ raw rows pitch live rc dc
  rw [window_offset] at cert
  have effect : post m ps = after (r.final (h.final m)) (eventLog (List.ofFn (ShrinkResidentsPlan.headerReport oldHead (layout X first) w))) := by
    unfold post
    rw [logs,SourceWalk.after_append,SourceWalk.after_append,h.after_all,r.after_all]
    rfl
  have headerData := ShrinkResidentsPlan.published oldHead (layout X first) (w := w) (by omega) (r.final (h.final m))
  have finalHeads := effect.symm ▸ headerData
  refine ⟨h,r,ps,hh,hr,by simpa only [Nat.add_assoc] using cert,stages,logs,finalHeads.1,finalHeads.2,?_,?_⟩
  · intro maps
    apply transfer X first side maps (m := r.final (h.final m)) _ space.fit
      (fun x hx _ => finalHeads.2 x (.inr (by omega)))
    cases maps
    · exact retained_hidden X first absolute role side hh hr space.fit
    · exact hr.directory
  · rw [logs,RAMBuckets.cost_append,RAMBuckets.cost_append,hh.charge,hr.charge]
    change 9*((layout X first).motifs*4)+2*(layout X first).sites+
      (9*((layout X first).motifs*6)+2*(layout X first).sites)+12 =
      90*(layout X first).motifs+4*(layout X first).sites+12
    omega

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorResidentPhysicalGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resident rows at an actual selected shrinking level

A fitted descriptor allocation and the published old header are sufficient
to locate both input tables, the selected score, and the six output heads.
The next phase receives the same old graph and selected term data outside
these two resident rectangles.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkResidentPackets

open Compression BurstRAM BlockPlanner PhaseRecipe SourceTransport SourceOnline DescriptorSpace
open ShrinkResidentRun ShrinkResidentLayout
open scoped Classical Fin.CommRing


private theorem pass_bits {a g w : ℕ} {Y : State a (packingLaneBits a g)} {arena : ℕ} {abs role : Word w}
    {side maps : Bool} {m : Memory w} {r : Passes w} (h : Built Y arena abs role side maps m r) :
    branchPaths r.all = List.replicate (2*(layout Y arena).size maps+(layout Y arena).sites) [] := by
  have x := ((runSegment_iff ..).mp h.owners.native).2.2
  have y := ((runSegment_iff ..).mp h.clear).2.2
  have z := ((runSegment_iff ..).mp h.collect).2.2
  change branchPaths r.owners = List.replicate ((layout Y arena).size maps) [] at x
  change branchPaths ((r.owners++r.clear)++r.collect) = _
  rw [show branchPaths ((r.owners++r.clear)++r.collect) =
    (branchPaths r.owners++branchPaths r.clear)++branchPaths r.collect by simp only [branchPaths,List.map_append]]
  rw [x,y,z,← List.replicate_add,← List.replicate_add]
  congr 1
  omega

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
variable (base : Word w) (positions blocks t : ℕ)
local notation "A" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "W" => window B i
local notation "pt" => Workspace.ports (Schedule.arity (BlockPlanner.Script.catalog A)) base
local notation "pub" => Schedule.Ports.data pt
local notation "blockFirst" => BlockPlanner.Script.levelsPerBlock A*t
local notation "st" => (levelStart L blockFirst : Word w)
local notation "stepLevel" => blockFirst+i.val
local notation "oldHead" => levelStart L stepLevel
local notation "first" => tableBase L stepLevel (5 : Fin 6)
local notation "start" => tableBase L stepLevel (0 : Fin 6)
local notation "P" => plan B i
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "D" => values P X first oldHead (absoluteWord (w := w) X start) (roleWord (w := w) X start)

theorem physical_group_oai (m : Memory w) (inc : IncidenceDirectory w) (side : Bool)
    (fields : ShrinkHeaderReads.Header i X inc start L blockFirst m)
    (head : m (tableHead L stepLevel (5 : Fin 6)) = (first : Word w))
    (chosen : m (scoreAddr (w := w) X start) = (side.toNat : Word w))
    (dir : ShrinkResidentDirectory.Absolute X (absoluteWord X start) m)
    (roles : DemandRAM.RoleColumns X side (SelectedArena.roleBase X term (10 : Word w)) m)
    (size : X.positions ≤ positions) (fits : endAddress L < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w)) (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (ht : t < blocks) (cap : ℕ) (hc : clock B ≤ cap) :
    ∃ ps : List (SourceOnline.Packet A w),
      Group A L base cap ((A).initial.length+t*(A).block.length+(BlockIndex.earlier B i).length+36)
        (directoryRows L) m ps ∧ ps.map (fun p => p.stage.phase) = (W).indices ∧
      (∀ j : Fin 6, post m ps (oldHead+(30+j.val)) = (ShrinkResidentsPlan.headValues (layout X first) j : Word w)) ∧
      (∀ x, ¬ Mutable (D side) x → post m ps x = m x) ∧
      (∀ maps : Bool, ShrinkHistoryRows.Directory (ShrinkResidentDirectory.oldOrder X maps) (ShrinkHistoryRows.packedOrder X)
        (ShrinkResidentDirectory.place X maps side) (outputBank X first maps) (post m ps)) ∧
      RAMBuckets.cost Report.probes (ps.flatMap SourceWalk.Packet.reports) = (layout X first).charge ∧
      ps.length=12 ∧ ps.flatMap (fun p => p.stage.choices) = List.replicate (layout X first).calls [] := by
  have within : stepLevel < (L).levels := by
    change (S.steps+1)*t+i.val < 1+(S.steps+1)*blocks
    have h := Nat.mul_le_mul_left (S.steps+1) ht
    rw [Nat.mul_succ] at h
    have := i.isLt
    omega
  let old : Fin (L).levels := ⟨stepLevel,within⟩
  obtain ⟨space,absLow,roleLow,scoreLow,scoreHigh,termFit,ten,headerFit,roleValue⟩ :=
    geometry B i X base positions blocks old size fits
  have entry : LevelFields.Entry L blockFirst pub st m := ⟨rfl,pitch⟩
  have selected := (SelectedTailPackets.header_values B i X inc start pub st m fields entry termFit ten
    (fun _ => True) trivial (fun _ _ => trivial)).1
  have score := SelectedPlan.score_head (P).chosen X (ShrinkInput.placementBank X inc start) inc term pub st m selected
  have arenaFit : first < 2^w := by
    have bound := (layout X first).ranges false
    obtain ⟨o,c,r,stop⟩ := bound
    change first ≤ (layout X first).owner false at o
    have top : (layout X first).endAddr < 2^w := space.fit
    omega
  have cell : ((SelectedPlan.layoutCell (P).chosen).eval pub st m).val = scoreAddr (w := w) X start := by
    have eq : (SelectedPlan.layoutCell (P).chosen).eval pub st m = (scoreAddr (w := w) X start : Word w) := by
      change (SelectedPlan.scoreBase (P).chosen).eval pub st m+2 =
        ((SelectedArena.origin X term (10 : Word w)+2 : ℕ) : Word w)
      rw [score,Nat.cast_add]
      rfl
    exact (congrArg Fin.val eq).trans (Nat.mod_eq_of_lt (scoreHigh.trans arenaFit))
  have values := header_values B i X base positions blocks t m inc start side entry headerFit fields termFit ten
    head (by rw [cell]; exact chosen)
  obtain ⟨h,r,ps,hh,hr,checked,stages,logs,heads,keep,dirs,cost⟩ := group B i X base positions blocks t m
    (absoluteWord (w := w) X start) (roleWord (w := w) X start) side space dir (roleValue.symm ▸ roles)
    absLow roleLow values (by rw [cell]; exact scoreLow) (by rw [cell]; exact scoreHigh) rows pitch ht cap hc
  have num : ps.length = 12 := by
    have len := congrArg List.length stages
    simp only [Window.indices,List.length_map,List.length_ofFn] at len
    exact len.trans (ShrinkResidentsPlan.visits_length ..)
  have quiet : ps.flatMap (fun p => p.stage.choices) = List.replicate (layout X first).calls [] := by
    rw [PublishedHeads.chronological_tapes m ps checked.chronological,logs]
    have headBits : branchPaths (List.ofFn (ShrinkResidentsPlan.headerReport oldHead (layout X first) w)) =
        List.replicate 6 [] := rfl
    rw [show branchPaths (h.all++r.all++List.ofFn (ShrinkResidentsPlan.headerReport oldHead (layout X first) w)) =
      (branchPaths h.all++branchPaths r.all)++branchPaths (List.ofFn (ShrinkResidentsPlan.headerReport oldHead (layout X first) w))
      by simp only [branchPaths,List.map_append]]
    rw [pass_bits hh,pass_bits hr,headBits,← List.replicate_add,← List.replicate_add]
    congr 1
    change 2*((layout X first).motifs*4)+(layout X first).sites+(2*((layout X first).motifs*6)+(layout X first).sites)+6 =
      20*(layout X first).motifs+2*(layout X first).sites+6
    omega
  refine ⟨ps,checked,stages,heads,?_,dirs,cost,num,quiet⟩
  intro x outside
  have apart (maps : Bool) : x < (layout X first).owner maps ∨
      (layout X first).rows maps+(layout X first).size maps ≤ x := by
    obtain ⟨lo,_,_,hi⟩ := (layout X first).ranges maps
    by_cases h : x < (layout X first).owner maps
    · exact .inl h
    · exact .inr (le_of_not_gt fun hx => outside (.inl ⟨lo.trans (Nat.le_of_not_gt h),hx.trans_le hi⟩))
  have header : x<oldHead+30 ∨ oldHead+36≤x := by
    by_cases before : x<oldHead+30
    · exact .inl before
    · exact .inr (le_of_not_gt fun h => outside (.inr ⟨Nat.le_of_not_gt before,h⟩))
  exact (keep x header).trans ((hr.frame x (apart true)).trans (hh.frame x (apart false)))

end CompressorRecords.ShrinkResidentPackets

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.physical_group_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkResidentPackets.physical_group_oai.{u_1}
