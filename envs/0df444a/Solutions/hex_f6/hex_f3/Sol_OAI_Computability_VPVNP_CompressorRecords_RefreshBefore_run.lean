-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.RefreshBefore.run
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:36.958209+00:00
-- url     : https://prove2.me/submissions/1fa5bc63-dab5-4527-8d16-5737d9630630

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
import Definitions.hex_e2.hex_fa.Def_OAIQ684E037
import Theorems.hex_b0.hex_65.Thm_OAI_Computability_VPVNP_CompressorRecords_BlockProgram_directory_rows
import Theorems.hex_00.hex_11.Thm_OAI_Computability_VPVNP_CompressorRecords_SourceOnline_Group_append

section
-- module Solutions.OAIQ684.VPVNP_BitSlotXor
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.PackingData.assigned_atBundle _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Binary tag arithmetic on the private RAM

Appendix C's greedy tag assignment uses the additive group of binary vectors.
With the slot numbering of `BitSlotIndex`, vector addition is one native XOR
instruction, including when the tag occupies only the low bits of a RAM word.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace Compression

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem xor_head_tail {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (i j : ℕ) :
    (a + 2 ^ n * i) ^^^ (b + 2 ^ n * j) = (a ^^^ b) + 2 ^ n * (i ^^^ j) := by
  rw [← Nat.mod_add_div ((a + 2 ^ n * i) ^^^ (b + 2 ^ n * j)) (2 ^ n)]
  simp only [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, zero_add]

private theorem binary_digit_add (a b : ZMod 2) : (a + b).val = a.val ^^^ b.val := by
  decide +revert

/-- The binary numbering takes coordinatewise addition to XOR of the numbers. -/
theorem bitWordFinEquiv_add_val {j : ℕ} (x y : BitWord j) :
    (bitWordFinEquiv j (x + y)).val = (bitWordFinEquiv j x).val ^^^ (bitWordFinEquiv j y).val := by
  induction j with
  | zero =>
    change 0 = (0 : ℕ) ^^^ 0
    simp
  | succ j ih =>
    rw [bitWordFinEquiv_val, bitWordFinEquiv_val j x, bitWordFinEquiv_val j y,
      xor_head_tail (bitWordFinEquiv j (Fin.tail x)).isLt (bitWordFinEquiv j (Fin.tail y)).isLt]
    change (bitWordFinEquiv j (Fin.tail x + Fin.tail y)).val + 2 ^ j * (x 0 + y 0).val = _
    rw [ih, binary_digit_add]

variable {j w : ℕ}

@[simp] theorem tagWord_zero (hw : j ≤ w) : tagWord hw 0 = 0 := by
  apply Fin.ext
  simpa using bitWordFinEquiv_add_val (0 : BitWord j) 0

/-- Evaluating the native bitwise instruction computes tag addition exactly. -/
@[simp] theorem tagWord_xor (hw : j ≤ w) (x y : BitWord j) :
    BinaryOp.bitXor.eval (tagWord hw x) (tagWord hw y) = tagWord hw (x + y) := by
  apply Fin.ext
  simp only [BinaryOp.eval, Fin.val_ofNat, tagWord_val, bitWordFinEquiv_add_val]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (tagWord hw x).isLt (tagWord hw y).isLt)

end Compression

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshRAM
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Writing external segment records during a degree refresh

Appendix E visits the source ports of each bundle consecutively. The directory stores the
translated destination bundle and the port displacement for each source bundle. Each visit
reads the old width and the running total. It writes the offset at both ends, the incoming
width at the translated port, and the new total. The outgoing width remains directly
available in the old-width array. All addresses below are word addresses.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem events_work (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = 32 ∧ countProbes (events p m i) = 8 := ⟨rfl, rfl⟩

theorem events_after (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    after m (events p m i) = update p m i := rfl

set_option maxRecDepth 4096 in
private theorem visit_trace (p : Fin 8 → Word w) (m : Memory w) (i : Word w) (r : Regs w 12) :
    ∃ rs, trace p i visit r m = some (events p m i, rs, update p m i) ∧ rs 0 = i + 1 := by
  simp (config := {decide := true}) [visit, events, update, bundle, destination, trace, Op.effect,
    BinaryOp.eval, Function.update]
  rfl

/-- From zeroed call-local memory the fixed table returns the next source identifier.
Its eight probes cover both ends even for a zero-width wire. -/
theorem visit_native (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 33 (M.program.start i) m [] = some ⟨events p m i, some (i + 1)⟩ := by
  obtain ⟨rs, ht, hr⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate w p
  change execute M.program (1 + visit.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hr]

end CompressorRecords.RefreshRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval records for the compressor

Appendix E scans the widths in each of two ordered concatenations, then
intersects their fields in absolute coordinates. The output records name a
source and a target field and give their respective offsets and common length.
These computations never enumerate the individual bits of a payload.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open Compression.PackingData

/-- The field at a list position stores its width and the sum of all previous widths. -/
theorem fieldsFrom_get (ws : List ℕ) (index start i : ℕ) (hi : i < ws.length) :
    (fieldsFrom index start ws)[i]'(by simpa using hi) =
      ⟨index + i, start + (ws.take i).sum, ws[i]⟩ := by
  induction ws generalizing index start i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => simp [fieldsFrom]
    | succ i =>
      have h : i < ws.length := by simpa using hi
      simp [fieldsFrom, ih (index + 1) (start + w) i h, Nat.add_assoc, Nat.add_comm 1]

/-- All indices and interval endpoints stay inside the two running totals. -/
theorem fieldsFrom_bounds {ws : List ℕ} {index start : ℕ} {f : Field}
    (h : f ∈ fieldsFrom index start ws) :
    index ≤ f.index ∧ f.index < index + ws.length ∧
      start ≤ f.start ∧ f.start + f.width ≤ start + ws.sum := by
  induction ws generalizing index start with
  | nil => simp [fieldsFrom] at h
  | cons w ws ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.length_cons, List.sum_cons]
      omega

/-- The list scan agrees with the abstract concatenation offset in the shrinking kernel. -/
theorem orderedField_mem {A : Type*} {n : ℕ} (order : A ≃ Fin n) (w : A → ℕ) (a : A) :
    (⟨(order a).val, fieldStart order w a, w a⟩ : Field) ∈
      fieldsFrom 0 0 (List.ofFn fun i => w (order.symm i)) := by
  let ws := List.ofFn fun i => w (order.symm i)
  have hi : (order a).val < ws.length := by simp [ws]
  have h := List.getElem_mem (l := fieldsFrom 0 0 ws) (n := (order a).val) (by simpa using hi)
  rw [fieldsFrom_get ws 0 0 _ hi] at h
  simpa [ws, fieldStart, ← Fin.ofFn_take_eq_take_ofFn (order a).isLt.le, List.sum_ofFn,
    Fin.take] using h

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefresh
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Directly indexed records of the degree-restoring step

A source bundle specifies the old base arc and the remaining lane. Its numbered segments
are in source-port order. At the destination the incoming slot and translated port index
the same segment. We relate the emitted offset and width records to the bit indices of the
actual refresh kernel, including local diagonal checks and the two copies of the off-diagonal
demand. We also give the endpoint and width tables for the external, expander and dummy slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh

variable {V H L : Type} {D dH d₀ : ℕ} [AddCommGroup H] [AddCommGroup L]
variable (G : LiftedSlots V D (H × L)) (port : H ≃ Fin D) (w : (V × Fin D) × (H × L) → ℕ)

/-- The prefix scan of the widths writes the exact record, also when its interval is empty. -/
theorem segment_in_scan (a : Arc (V × L) D) :
    let r := outgoingRecord G port w a
    (⟨a.2.val, r.offset, r.width⟩ : Field) ∈ fieldsFrom 0 0 (List.ofFn (bundleWidths port w a.1)) :=
  orderedField_mem (Equiv.refl _) (bundleWidths port w a.1) a.2

theorem segment_fits (a : Arc (V × L) D) :
    let r := outgoingRecord G port w a
    r.offset + r.width ≤ ∑ k, bundleWidths port w a.1 k := by
  simpa [List.sum_ofFn] using (fieldsFrom_bounds (segment_in_scan G port w a)).2.2.2

variable (P : SlotGraph (Fin D) dH) (hD : 1 < D) (hd : dH + 1 ≤ d₀)

section Numbered

open BurstRAM BurstRAM.PrivateRAM

theorem numbered_val {B : Type*} {n D : ℕ} (order : B × Fin D ≃ Fin n) (b : B × Fin D) (j : Fin D) :
    (numbered order (b,j)).val = (order b).val * D + j.val := by
  change j.val + D * (order b).val = _
  rw [Nat.mul_comm, Nat.add_comm]

variable {a n bits : ℕ} (X : LiftedSlots V (2 ^ a) (BitWord a × L))
  (order : (V × L) × Fin (2 ^ a) ≃ Fin n)

/-- The numerical destination of a segment uses the bundle number, degree and translated port. -/
theorem translated_index (degree target shift : BurstRAM.Word bits)
    (b : (V × L) × Fin (2 ^ a)) (j : Fin (2 ^ a)) (i : BurstRAM.Word bits)
    (hi : i.val = (numbered order (b,j)).val) (hd : degree.val = 2 ^ a)
    (ht : target.val = (order (bundleTarget X b)).val)
    (hs : shift.val =
      (bitWordFinEquiv a (X.displacement (b.1.1,b.2)).1).val) (hfit : n * 2 ^ a ≤ 2 ^ bits) :
    (target * degree + BinaryOp.bitXor.eval (BinaryOp.mod.eval i degree) shift).val =
      (numbered order (oldPortMatching X (bitWordFinEquiv a) (b,j))).val := by
  have hport : i.val % degree.val = j.val := by
    rw [hi, hd, numbered_val, Nat.mul_add_mod_of_lt j.isLt]
  have hport' : (BinaryOp.mod.eval i degree).val = j.val := by
    change (i.val % degree.val) % _ = _
    rw [hport, Nat.mod_eq_of_lt (j.isLt.trans (hd ▸ degree.isLt))]
  have hxor : (bundlePort X (bitWordFinEquiv a) b j).val =
      j.val ^^^ (bitWordFinEquiv a (X.displacement (b.1.1,b.2)).1).val := by
    rw [bundlePort_apply, bitWordFinEquiv_add_val, Equiv.apply_symm_apply]
  have hrow : (order (bundleTarget X b)).val * 2 ^ a + (bundlePort X (bitWordFinEquiv a) b j).val < 2 ^ bits :=
    (numbered_val order (bundleTarget X b) (bundlePort X (bitWordFinEquiv a) b j) ▸
      (numbered order (bundleTarget X b, bundlePort X (bitWordFinEquiv a) b j)).isLt).trans_le hfit
  have hb (x y : BurstRAM.Word bits) : (BinaryOp.bitXor.eval x y).val = x.val ^^^ y.val :=
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow x.isLt y.isLt)
  rw [oldPortMatching_apply, numbered_val, Fin.val_add, Fin.val_mul,
    hb, hport', hs, ht, hd, ← hxor, Nat.mod_add_mod, Nat.mod_eq_of_lt hrow]

end Numbered

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Complete external-bundle pass of Appendix E

The segment scan visits all old actual arc numbers in increasing order. Each bundle's
accumulator is independent. Both endpoint arrays receive the prefix in source order and
the incoming array receives the source's width, including at an empty segment. The scan
runs from zeroed bundle totals and preserves the read-only directory and old widths.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshRAM

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

private theorem LiveBundle.lt {p : Fin 8 → Word w} {n : ℕ} {b : Word w} (h : LiveBundle p n b) : b.val < n := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ((Nat.mod_le _ _).trans (Nat.div_le_self ..)).trans_lt hi

/-- At cursor zero only the old tables and zeroed bundle totals need initialization. -/
theorem AtCursor.start {p : Fin 8 → Word w} {n : ℕ} {A : Input w} {m : Memory w}
    (old : ∀ i : Word w, i.val < n → cell p m 1 i = A.width i)
    (target : ∀ b : Word w, LiveBundle p n b → cell p m 2 b = A.target b)
    (shift : ∀ b : Word w, LiveBundle p n b → cell p m 3 b = A.shift b)
    (totals : ∀ b : Word w, LiveBundle p n b → cell p m 4 b = 0) : AtCursor p n A m 0 :=
  ⟨old, target, shift, totals, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

/-- Under the one-word width bound the two offset cells carry the exact natural prefix. -/
theorem AtCursor.exact {p : Fin 8 → Word w} {n k : ℕ} {A : Input w} {m : Memory w}
    (h : AtCursor p n A m k) (legal : Legal p n A) (hk : k ≤ n) (i : Word w) (hi : i.val < k) :
    (cell p m 5 i).val = prefixTotal p A i.val (bundle p i) ∧
      (cell p m 6 (A.dest p i)).val = prefixTotal p A i.val (bundle p i) ∧
      cell p m 7 (A.dest p i) = A.width i := by
  obtain ⟨out,inc,len⟩ := h.done i hi
  have fit := (Nat.le_add_right _ _).trans_lt (legal.total_lt i (hi.trans_le hk))
  exact ⟨(congrArg Fin.val out).trans (Nat.mod_eq_of_lt fit),
    (congrArg Fin.val inc).trans (Nat.mod_eq_of_lt fit), len⟩

private theorem bundle_le (p : Fin 8 → Word w) (i : Word w) : (bundle p i).val ≤ i.val :=
  (Nat.mod_le _ _).trans (Nat.div_le_self ..)

private theorem destination_at {p : Fin 8 → Word w} {A : Input w} {n k : ℕ} {m : Memory w}
    (h : AtCursor p n A m k) (i : Word w) (hi : i.val < n) : destination p m i = A.dest p i := by
  have hb : LiveBundle p n (bundle p i) := ⟨i,hi,rfl⟩
  change cell p m 2 (bundle p i) * _ + BinaryOp.bitXor.eval _ (cell p m 3 (bundle p i)) = _
  rw [h.target _ hb, h.shift _ hb]
  rfl

private theorem cell_update {p : Fin 8 → Word w} {A : Input w} {n : ℕ} {m : Memory w}
    (reg : Regions p n) (legal : Legal p n A) (i : Word w) (hi : i.val < n)
    (h : AtCursor p n A m i.val) (t : Fin 8) (ht : t ≠ 0) (x : Word w) (hx : x.val < n) :
    let b := bundle p i
    let off : Word w := Fin.ofNat _ (prefixTotal p A i.val b)
    cell p (update p m i) t x =
      if t = 4 ∧ x = b then off + A.width i
      else if t = 7 ∧ x = A.dest p i then A.width i
      else if t = 6 ∧ x = A.dest p i then off
      else if t = 5 ∧ x = i then off else cell p m t x := by
  have hb := (bundle_le p i).trans_lt hi
  have hd := legal.dst_lt i hi
  have hd' := destination_at h i hi
  have h₁ := h.old i hi
  have h₄ := h.totals _ ⟨i,hi,rfl⟩
  dsimp only [cell] at h₁ h₄ ⊢
  simp only [update, hd', h₁, h₄, writeMemory, reg.apart t 4 ht (by decide) x _ hx hb,
    reg.apart t 7 ht (by decide) x _ hx hd, reg.apart t 6 ht (by decide) x _ hx hd,
    reg.apart t 5 ht (by decide) x i hx hi]

/-- A native segment visit preserves the scan invariant. -/
theorem cursor_step {p : Fin 8 → Word w} {A : Input w} {n : ℕ} {m : Memory w}
    (reg : Regions p n) (legal : Legal p n A) (i : Word w) (hi : i.val < n)
    (h : AtCursor p n A m i.val) : AtCursor p n A (update p m i) (i.val+1) := by
  have step := cell_update reg legal i hi h
  have castI : Fin.ofNat (2^w) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  constructor
  · intro j hj; simpa using (step 1 (by decide) j hj).trans (by simpa using h.old j hj)
  · intro j hj; simpa using (step 2 (by decide) j hj.lt).trans (by simpa using h.target j hj)
  · intro j hj; simpa using (step 3 (by decide) j hj.lt).trans (by simpa using h.shift j hj)
  · intro b hb
    rw [step 4 (by decide) b hb.lt]
    by_cases he : b = bundle p i
    · subst b
      simp only [prefixTotal, castI, true_and, ite_true, if_true]
      apply Fin.ext
      simp [Fin.val_add, Fin.ofNat, Nat.mod_add_mod]
    · simpa [prefixTotal, castI, he, Ne.symm he] using h.totals b hb
  · intro j hj
    have hjn : j.val < n := by omega
    have hd := legal.dst_lt j hjn
    rw [step 5 (by decide) j hjn, step 6 (by decide) (A.dest p j) hd, step 7 (by decide) (A.dest p j) hd]
    by_cases he : j = i
    · subst j; simp
    · have hn : A.dest p j ≠ A.dest p i := fun hh => he (legal.dst_inj j i hjn hi hh)
      have hlt : j.val < i.val := by have := Fin.val_ne_of_ne he; omega
      simpa [he, hn] using h.done j hlt

/-- All native calls of the external scan and all records through the resulting cursor. -/
theorem scan_run {p : Fin 8 → Word w} {A : Input w} {n k : ℕ} {m : Memory w}
    (reg : Regions p n) (legal : Legal p n A) (h : AtCursor p n A m k)
    (steps : ℕ) (hb : k + steps ≤ n) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 33 (some (Fin.ofNat (2^w) k)) m (List.replicate steps []) = some rs ∧
      AtCursor p n A (after m (eventLog rs)) (k + steps) ∧
      (∀ addr, outsideScan p n addr → after m (eventLog rs) addr = m addr) ∧ rs.length = steps ∧
      ∀ r ∈ rs, r.events.length = 32 ∧ countProbes r.events = 8 := by
  let M := (template visit 0).instantiate w p
  induction steps generalizing k m with
  | zero => exact ⟨[], rfl, h, fun _ _ => rfl, rfl, by simp⟩
  | succ s ih =>
    let i := Fin.ofNat (2^w) k
    have hv : i.val = k := Nat.mod_eq_of_lt (by have := reg.fits; omega)
    have hi : i.val < n := by omega
    have hn := cursor_step reg legal i hi (hv ▸ h)
    have hn' : i + 1 = Fin.ofNat (2^w) (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', hv, Nat.add_mod_mod]
      rfl
    let r : Report w := ⟨events p m i, some (i+1)⟩
    obtain ⟨rs,hr,hc,frame,hlen,hw⟩ := ih (k := k+1) (hv ▸ hn) (by omega)
    have hm : after m (eventLog (r :: rs)) = after (update p m i) (eventLog rs) := by
      change List.foldl BurstRAM.update m (events p m i ++ eventLog rs) = _
      rw [List.foldl_append]; rfl
    refine ⟨r :: rs, ?_, ?_, ?_, by simp [hlen], ?_⟩
    · change runSegment M.program 33 (some i) m (List.replicate (s+1) []) = _
      rw [List.replicate_succ, runSegment, visit_native p m i]
      simp only [M, r, events_after, hn', hr, Option.map_some]
    · simpa [hm, Nat.add_assoc, Nat.add_comm 1 s] using hc
    · intro addr outside
      rw [hm, frame addr outside]
      have hd : (destination p m i).val < n := (destination_at (hv ▸ h) i hi) ▸ legal.dst_lt i hi
      simp only [update, writeMemory, ite_eq_right (outside 4 (by decide) _ ((bundle_le p i).trans_lt hi)),
        ite_eq_right (outside 7 (by decide) _ hd), ite_eq_right (outside 6 (by decide) _ hd),
        ite_eq_right (outside 5 (by decide) _ hi)]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact events_work p m i
      · exact hw q hq

/-- The exact call-plus-probe cost through all visited segments. -/
theorem scan_cost {rs : List (Report w)} (h : ∀ r ∈ rs, countProbes r.events = 8) :
    RAMBuckets.cost (fun r : Report w => countProbes r.events) rs = 9 * rs.length := by
  induction rs with
  | nil => simp [RAMBuckets.cost]
  | cons r rs ih =>
    rw [RAMBuckets.cost, h r (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      List.length_cons, Nat.mul_succ]
    omega

end CompressorRecords.RefreshRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshExternal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External segment arrays on the actual dyadic refresh graph

Starting with the old widths and the translated bundle directory in memory, the native
pass constructs both ends of every external segment. Its row count is the old degree times
the position count. Its offsets agree with the concatenation used by the kernel even when
widths vary arbitrarily between lanes of the same bundle.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh RefreshRAM
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {V L : Type} [AddCommGroup L] {a n bits : ℕ}
variable (X : LiftedSlots V (2 ^ a) (BitWord a × L))
  (ord : (V × L) × Fin (2 ^ a) ≃ Fin n)
  (w : (V × Fin (2 ^ a)) × (BitWord a × L) → ℕ)
  (p : Fin 8 → BurstRAM.Word bits) (A : Input bits)

variable {fit : n * 2 ^ a ≤ 2 ^ bits}

/-- The explicitly decoded table gives a valid directory with room for each concatenation. -/
theorem graphInput_directory (degree : (p 0).val = 2 ^ a)
    (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) w b j) < 2 ^ bits) :
    Directory X ord w p (graphInput X ord w) fit := by
  constructor
  · exact degree
  · intro e
    have hfit : groupedWidths (bitWordFinEquiv a) w e < 2 ^ bits :=
      (Finset.single_le_sum (s := Finset.univ) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ e.2) (f := bundleWidths (bitWordFinEquiv a) w e.1)).trans_lt (room e.1)
    simp [graphInput, idWord, Nat.mod_eq_of_lt hfit]
  · intro b
    have hlt : (ord (bundleTarget X b)).val < 2 ^ bits := (bundleWord ord fit (bundleTarget X b)).isLt
    simp [graphInput, bundleWord, Nat.mod_eq_of_lt hlt]
  · intro b
    have hlt := (bitWordFinEquiv a (X.displacement (b.1.1,b.2)).1).isLt.trans (degree ▸ (p 0).isLt)
    simp [graphInput, bundleWord, Nat.mod_eq_of_lt hlt]

omit [AddCommGroup L] in
private theorem idWord_surj (i : BurstRAM.Word bits) (hi : i.val < n * 2 ^ a) :
    ∃ e, i = idWord ord fit e := by
  refine ⟨(numbered ord).symm ⟨i.val,hi⟩, Fin.ext ?_⟩
  simp [idWord]

omit [AddCommGroup L] in
private theorem idWord_bundle (hd : (p 0).val = 2 ^ a) (e : DyadicArc V L a) :
    bundle p (idWord ord fit e) = bundleWord ord fit e.1 := by
  apply Fin.ext
  change ((numbered ord e).val / (p 0).val) % _ = _
  rcases e with ⟨b,j⟩
  rw [numbered_val, hd, Nat.mul_comm (ord b).val, Nat.mul_add_div (Nat.two_pow_pos a),
    Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  exact Nat.mod_eq_of_lt (bundleWord ord fit b).isLt

omit [AddCommGroup L] in
/-- Each bundle number names a reachable directory row. Its source segment at port zero
is an actual cursor value in the pass. -/
theorem bundleWord_live (hd : (p 0).val = 2^a) (b : (V × L) × Fin (2^a)) :
    LiveBundle p (n * 2^a) (bundleWord ord fit b) := by
  let j : Fin (2^a) := ⟨0,Nat.two_pow_pos a⟩
  exact ⟨idWord ord fit (b,j), (numbered ord (b,j)).isLt, idWord_bundle ord p hd (b,j)⟩

private theorem idWord_dest (T : Directory X ord w p A fit) (e : DyadicArc V L a) :
    A.dest p (idWord ord fit e) = idWord ord fit (oldPortMatching X (bitWordFinEquiv a) e) := by
  rcases e with ⟨b,j⟩
  apply Fin.ext
  unfold Input.dest
  rw [idWord_bundle ord p T.degree]
  exact translated_index X ord _ _ _ b j _ rfl T.degree (T.target b) (T.shift b) fit

/-- A bundle accumulator sums exactly its own previously visited source ports. -/
theorem prefixTotal_eq (T : Directory X ord w p A fit) (b : (V × L) × Fin (2 ^ a))
    (k : ℕ) (hk : k ≤ n * 2 ^ a) :
    prefixTotal p A k (bundleWord ord fit b) = ∑ j : Fin (2 ^ a),
      if (numbered ord (b,j)).val < k then groupedWidths (bitWordFinEquiv a) w (b,j) else 0 := by
  classical
  induction k with
  | zero => simp [prefixTotal]
  | succ k ih =>
    have hkn : k < n * 2 ^ a := hk
    let e := (numbered ord).symm ⟨k,hkn⟩
    have he : (numbered ord e).val = k := by simp [e]
    have hword : Fin.ofNat (2^bits) k = idWord ord fit e := by
      apply Fin.ext
      change k % 2 ^ bits = (numbered ord e).val
      rw [he, Nat.mod_eq_of_lt (hkn.trans_le fit)]
    have hbij (j : Fin (2^a)) : (numbered ord (b,j)).val = k ↔ (b,j) = e := by
      rw [← he, Fin.val_inj, Equiv.apply_eq_iff_eq]
    have hstep (j : Fin (2^a)) :
        (if (numbered ord (b,j)).val < k+1 then groupedWidths (bitWordFinEquiv a) w (b,j) else 0) =
        (if (numbered ord (b,j)).val < k then groupedWidths (bitWordFinEquiv a) w (b,j) else 0) +
        (if (b,j) = e then groupedWidths (bitWordFinEquiv a) w (b,j) else 0) := by
      simp only [← hbij j]; split_ifs <;> omega
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, prefixTotal, ih (by omega), hword, idWord_bundle ord p T.degree, T.old]
    congr 1
    have hb : bundleWord ord fit e.1 = bundleWord ord fit b ↔ e.1 = b := by
      change Fin.castLE _ (ord e.1) = Fin.castLE _ (ord b) ↔ _
      rw [(Fin.castLE_injective _).eq_iff, ord.injective.eq_iff]
    simp only [hb]
    rcases he' : e with ⟨u,i⟩
    by_cases h : u = b
    · subst u; simp
    · simp [h, Ne.symm h]

private theorem truncated_sum {D : ℕ} (f : Fin D → ℕ) (j : Fin D) :
    (∑ t : Fin D, if t.val < j.val then f t else 0) = ∑ t : Fin j, f (Fin.castLE j.isLt.le t) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_bij' (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin j))
    (fun t _ => Fin.castLE j.isLt.le t)
  all_goals first | intros; rfl | solve | simp | intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩

/-- The running total at the source segment number equals the exact kernel offset. -/
theorem prefixTotal_offset (T : Directory X ord w p A fit) (e : DyadicArc V L a) :
    prefixTotal p A (idWord ord fit e).val (bundle p (idWord ord fit e)) =
      (outgoingRecord X (bitWordFinEquiv a) w e).offset := by
  rw [idWord_bundle ord p T.degree]
  change prefixTotal p A (numbered ord e).val _ = _
  rw [prefixTotal_eq X ord w p A T _ _ (numbered ord e).isLt.le]
  rcases e with ⟨b,j⟩
  change (∑ t : Fin (2^a), if (numbered ord (b,t)).val < (numbered ord (b,j)).val then _ else 0) = _
  simp_rw [numbered_val, Nat.add_lt_add_iff_left]
  exact truncated_sum _ j

/-- For the actual graph the translated rows are injective. The only numerical width
requirement is that the full concatenation of each bundle fits in a word. -/
theorem directory_legal (T : Directory X ord w p A fit)
    (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) w b j) < 2 ^ bits) :
    Legal p (n * 2 ^ a) A := by
  constructor
  · intro i hi
    obtain ⟨e,rfl⟩ := idWord_surj ord (fit := fit) i hi
    rw [idWord_dest X ord w p A T]
    exact (numbered ord _).isLt
  · intro i j hi hj h
    obtain ⟨e,rfl⟩ := idWord_surj ord (fit := fit) i hi
    obtain ⟨f,rfl⟩ := idWord_surj ord (fit := fit) j hj
    rw [idWord_dest X ord w p A T, idWord_dest X ord w p A T] at h
    have h' := (numbered ord).injective (Fin.castLE_injective _ h)
    exact congrArg (idWord ord fit) ((oldPortMatching X (bitWordFinEquiv a)).injective h')
  · intro i hi
    obtain ⟨e,rfl⟩ := idWord_surj ord (fit := fit) i hi
    rw [T.old, prefixTotal_offset X ord w p A T]
    exact (segment_fits X (bitWordFinEquiv a) w e).trans_lt (room e.1)

/-- The complete native external pass writes the source and destination records of every
actual old arc, at cost nine per segment including call boundaries. -/
theorem external_pass (T : Directory X ord w p A fit) (regions : Regions p (n * 2 ^ a))
    (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) w b j) < 2 ^ bits)
    (m : Memory bits) (init : AtCursor p (n * 2 ^ a) A m 0) :
    let M := (template visit 0).instantiate bits p
    ∃ rs, runSegment M.program 33 (some 0) m (List.replicate (n * 2 ^ a) []) = some rs ∧
      RAMBuckets.cost (fun r : Report bits => countProbes r.events) rs = 9 * (n * 2 ^ a) ∧
      AtCursor p (n * 2^a) A (after m (eventLog rs)) (n * 2^a) ∧
      (∀ addr, outsideScan p (n * 2^a) addr → after m (eventLog rs) addr = m addr) ∧
      (∀ b, (cell p (after m (eventLog rs)) 4 (bundleWord ord fit b)).val =
        ∑ j, bundleWidths (bitWordFinEquiv a) w b j) ∧
      ∀ e : DyadicArc V L a,
        let m' := after m (eventLog rs)
        let i := idWord ord fit e
        let j := idWord ord fit (oldPortMatching X (bitWordFinEquiv a) e)
        let r := outgoingRecord X (bitWordFinEquiv a) w e
        (cell p m' 5 i).val = r.offset ∧ (cell p m' 6 j).val = r.offset ∧
          (cell p m' 7 j).val = r.width := by
  have legal := directory_legal X ord w p A T room
  obtain ⟨rs,hr,hc,frame,hl,hwork⟩ := scan_run regions legal init
    (n * 2 ^ a) (by simp)
  refine ⟨rs, hr, (scan_cost (fun r h => (hwork r h).2)).trans (by rw [hl]), by simpa only [Nat.zero_add] using hc, frame, ?_, ?_⟩
  · intro b
    have hbn := bundleWord_live ord p (fit := fit) T.degree b
    rw [hc.totals _ hbn, Nat.zero_add, prefixTotal_eq X ord w p A T _ _ le_rfl]
    simp only [Fin.is_lt, ite_true, if_true, Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (room b)
  intro e
  have h := hc.exact legal (by simp) (idWord ord fit e) (by simp [idWord])
  rw [idWord_dest X ord w p A T, prefixTotal_offset X ord w p A T] at h
  exact ⟨h.1, h.2.1, (congrArg Fin.val h.2.2).trans (T.old e)⟩

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshOldWidths
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gathering the old actual widths in source-port order

The old directory stores widths by site and outgoing slot. The degree refresh consumes
a port prefix of the old lane. A scan decodes the bundle, residual lane and port fields,
reads each old slot’s width directly and writes it in source-port order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshGather

open Compression BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem gather_work (p : Fin 4 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = 23 ∧ countProbes (events p m i) = 2 := ⟨rfl,rfl⟩

theorem gather_after (p : Fin 4 → Word w) (m : Memory w) (i : Word w) :
    after m (events p m i) = writeMemory m (p 3 + i) (readWidth p m i) := rfl

private theorem gather_trace (p : Fin 4 → Word w) (m : Memory w) (i : Word w) (regs : Regs w 9) :
    ∃ rs, trace p i gather regs m = some (events p m i, rs, writeMemory m (p 3+i) (readWidth p m i)) ∧
      rs 0 = i + 1 := by
  simp (config := {decide := true}) [gather, trace, Op.effect, BinaryOp.eval, Function.update, events,
    widthAddress, readWidth, oldIndex]
  rfl

/-- A complete native call fetches the named old width, writes the source-ordered width
and returns the next segment number. -/
theorem gather_native (p : Fin 4 → Word w) (m : Memory w) (i : Word w) :
    let M := (template gather 0).instantiate w p
    execute M.program 24 (M.program.start i) m [] = some ⟨events p m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hr⟩ := gather_trace p m i (fun _ => 0)
  let M := (template gather 0).instantiate w p
  change execute M.program (1 + gather.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]; simp [hr]

private theorem gather_step {p : Fin 4 → Word w} {n : ℕ} {old m : Memory w}
    (apart : SourcesDisjoint p n) (i : Word w) (hi : i.val < n) (h : Gathered p old m i.val) :
    Gathered p old (writeMemory m (p 3 + i) (readWidth p m i)) (i.val+1) := by
  have hr : readWidth p m i = readWidth p old i :=
    h.frame _ (fun j hj => apart i j hi (hj.trans hi))
  constructor
  · intro j hj
    by_cases he : i = j
    · subst j; simpa [writeMemory] using hr
    · have hne : (p 3 + j).val ≠ (p 3 + i).val := fun hv => he (add_left_cancel (Fin.ext hv)).symm
      rw [writeMemory, ite_eq_right hne]
      exact h.rows j (by have := Fin.val_ne_of_ne he; omega)
  · intro addr outside
    rw [writeMemory, ite_eq_right (outside i (Nat.lt_succ_self _))]
    exact h.frame addr (fun j hj => outside j (Nat.lt_succ_of_lt hj))

/-- The full native gather pass copies every width and changes only completed output rows. -/
theorem gather_run {p : Fin 4 → Word w} {n k : ℕ} {old m : Memory w}
    (fit : n ≤ 2^w) (apart : SourcesDisjoint p n) (h : Gathered p old m k)
    (steps : ℕ) (hk : k + steps ≤ n) :
    let M := (template gather 0).instantiate w p
    ∃ rs, runSegment M.program 24 (some (Fin.ofNat (2^w) k)) m (List.replicate steps []) = some rs ∧
      Gathered p old (after m (eventLog rs)) (k + steps) ∧ rs.length = steps ∧
      ∀ r ∈ rs, r.events.length = 23 ∧ countProbes r.events = 2 := by
  let M := (template gather 0).instantiate w p
  induction steps generalizing k m with
  | zero => exact ⟨[], rfl, h, rfl, by simp⟩
  | succ s ih =>
    let i := Fin.ofNat (2^w) k
    have hv : i.val = k := Nat.mod_eq_of_lt (by omega)
    have next := gather_step apart i (by omega) (hv ▸ h)
    have hn : i + 1 = Fin.ofNat (2^w) (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', hv, Nat.add_mod_mod]; rfl
    let r : Report w := ⟨events p m i, some (i+1)⟩
    obtain ⟨rs,hr,hc,hl,hw⟩ := ih (k := k+1) (hv ▸ next) (by omega)
    refine ⟨r :: rs, ?_, ?_, by simp [hl], ?_⟩
    · change runSegment M.program 24 (some i) m (List.replicate (s+1) []) = _
      rw [List.replicate_succ, runSegment, gather_native p m i]
      simp only [M, r, gather_after, hn, hr, Option.map_some]
    · have he : after m (eventLog (r :: rs)) =
          after (writeMemory m (p 3 + i) (readWidth p m i)) (eventLog rs) := by
        change List.foldl BurstRAM.update m (events p m i ++ eventLog rs) = _
        rw [List.foldl_append]; rfl
      simpa [he, Nat.add_assoc, Nat.add_comm 1 s] using hc
    · intro rep hrep
      rcases List.mem_cons.mp hrep with rfl | hr
      · exact gather_work p m i
      · exact hw rep hr

/-- A segment read reaches the exact old outgoing slot in the unsplit lane numbering. -/
theorem original_lane_index {a g : ℕ} (p : Fin 4 → Word w) (i : Word w) (arc : ℕ)
    (oldLane : BitWord (a+g)) (hd : (p 0).val = 2^a) (hg : (p 1).val = 2^g)
    (hi : i.val = (arc * 2^g + (bitWordFinEquiv g ((splitBitWord a g oldLane).2)).val) * 2^a +
      (bitWordFinEquiv a ((splitBitWord a g oldLane).1)).val)
    : oldIndex (p 0) (p 1) i = Fin.ofNat _
        ((arc / 2^a * 2^(a+g) + (bitWordFinEquiv (a+g) oldLane).val) * 2^a + arc % 2^a) := by
  apply Fin.ext
  rw [splitBitWord_number, pow_add]
  have key := oldIndex_val (p 0) (p 1) i (x := arc)
    (j := (bitWordFinEquiv a ((splitBitWord a g oldLane).1)).val)
    (g := (bitWordFinEquiv g ((splitBitWord a g oldLane).2)).val)
    (by rw [hd]; exact (bitWordFinEquiv a _).isLt) (by rw [hg]; exact (bitWordFinEquiv g _).isLt)
    (by simpa only [hd,hg] using hi)
  rw [key,hd,hg]
  congr 1
  ring

open Refresh (groupedWidths splitWidths)
open PortRefresh

/-- The physical width read by the gather call is precisely the source-port field of the
actual dyadic compression state in the common incidence-directory format. -/
theorem read_state_width {a g n : ℕ} (X : State a (a+g)) (base : X.Base × Fin (2^a) ≃ Fin n)
    (ord : (X.Base × BitWord g) × Fin (2^a) ≃ Fin (n*2^g))
    (ho : ∀ b, (ord b).val = (base (b.1.1,b.2)).val * 2^g + (bitWordFinEquiv g b.1.2).val)
    (p : Fin 4 → Word w) (m : Memory w) (old : HasOldWidths X base p m)
    (hd : (p 0).val = 2^a) (hg : (p 1).val = 2^g) (fit : n*2^g*2^a ≤ 2^w)
    (e : DyadicArc X.Base (BitWord g) a) :
    (readWidth p m (idWord ord fit e)).val = groupedWidths (bitWordFinEquiv a) (splitWidths X) e := by
  obtain ⟨⟨⟨v,g'⟩,s⟩,j⟩ := e
  let lane := (splitBitWord a g).symm ((bitWordFinEquiv a).symm j,g')
  let b := ((v,g'),s)
  let i := idWord ord fit (b,j)
  have hi : i.val = ((base (v,s)).val * 2^g + (bitWordFinEquiv g g').val) * 2^a + j.val := by
    change (numbered ord (b,j)).val = _
    rw [numbered_val, ho]
  have hold := original_lane_index p i (base (v,s)).val lane hd hg
    (by simpa [lane] using hi)
  change (m (p 2 + oldIndex (p 0) (p 1) i).val).val = X.width ((v,s),lane)
  rw [hold]
  exact old (v,s) lane

end CompressorRecords.RefreshGather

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsPhaseRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling current-level formulas to native row planners

Expressions can read the level pointer, the five controller ports, and memory
at computed addresses. The compiler allocates disjoint output registers and
reuses a bounded scratch interval between formulas. Natural literals are
synthesized from their binary digits using word additions. Every read finishes
before the row writer installs its first field.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe
open scoped Fin.CommRing

variable {w r g : ℕ}

private theorem readCount_append (a b : List (Assign r 5)) : readCount (a++b) = readCount a + readCount b := by
  simp [readCount]

private theorem digits_reads (dst one : Fin r) (n : ℕ) : readCount (digits dst one n) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [digits]
    by_cases hn : n = 0
    · simp [hn,readCount,RHS.reads]
    · have h := ih (n/2) (by omega)
      by_cases hb : n%2 = 0 <;> simp only [hn,hb,↓reduceIte,readCount_append,h] <;> rfl

theorem Expr.compile_reads (e : Expr) (slot : ℕ → Fin r) (start : ℕ) :
    ((e.compile slot start).map fun a ↦ a.rhs.reads).sum = e.loads := by
  change readCount _ = _
  induction e generalizing start with
  | lit n => rw [Expr.compile,readCount_append,digits_reads]; rfl
  | state | publicWord _ => rfl
  | load a ih => rw [Expr.compile,readCount_append,ih]; rfl
  | binary op a b ha hb => rw [Expr.compile,readCount_append,readCount_append,ha,hb]; rfl

end CompressorRecords.PhaseRecipe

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
-- module Solutions.OAIQ684.VPVNP_CompressorTermWorkerRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fixed planner operands for the motif worker

The four physical address formulas are supplied by the level planner. Every
remaining operand is the reduction of a fixed natural coefficient. The word
reader determines the width by doubling a one-bit mask until it vanishes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.TermWorker

open BurstRAM PhaseRecipe MotifGrid MotifBlocks MotifConversion MotifSelector

variable {k : Type*}
  [_root_.Field k]
  {J D S : Type}
  [Fintype J]
  [Fintype D]
  [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')
variable {d n t w : ℕ}

private theorem evalDemand (order : Fin d ≃ D) (p : D → ℚ) (scale : ℕ) (pub : Fin 5 → BurstRAM.Word w)
    (state : BurstRAM.Word w) (m : Memory w) (i : Fin (d+1)) :
    (demandLiterals order p scale i).eval pub state m = DemandPreparation.publicWords order p scale w i := by
  cases i using Fin.lastCases <;> simp [demandLiterals,DemandPreparation.publicWords,Expr.eval]

private theorem evalGrid (order : Fin d ≃ D) (p : D → ℚ) (rows : Fin t → D → ℚ)
    (pub : Fin 5 → BurstRAM.Word w) (state : BurstRAM.Word w) (m : Memory w) (i : Fin (t*d*3)) :
    (gridLiterals order p rows i).eval pub state m = GridRAM.coefficients order p rows i := by
  unfold gridLiterals GridRAM.coefficients
  dsimp only [Expr.eval]
  split <;> first | rfl | (split <;> rfl)

theorem eval_motifExprs (order : Fin d ≃ D) (supply : Fin n ≃ S) (head : Fin 4 → Expr)
    (pub : Fin 5 → BurstRAM.Word w) (state : BurstRAM.Word w) (m : Memory w) :
    (fun i => (motifExprs B order supply head i).eval pub state m) =
      motifData B order supply w (fun j => (head j).eval pub state m) := by
  funext i
  change ((Fin.append head (Fin.append (Fin.append (demandLiterals order p 1)
    (gridLiterals order p (DemandGridRAM.fixedRows B))) (Fin.append (demandLiterals order p B.scale)
      (fun i => Expr.lit (MotifAdmission.weight q (supply i) * B.radius.den^2))))) i).eval pub state m =
    (Fin.append (fun j => (head j).eval pub state m)
      (Fin.append (Fin.append (DemandPreparation.publicWords order p 1 w)
        (GridRAM.coefficients order p (DemandGridRAM.fixedRows B)))
        (Fin.append (DemandPreparation.publicWords order p B.scale w)
          (fun j => Fin.ofNat (2^w) (MotifAdmission.weight q (supply j) * B.radius.den^2))))) i
  cases i using Fin.addCases with
  | left i => simp
  | right i =>
    simp only [Fin.append_right]
    cases i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      cases i using Fin.addCases <;> simp [evalDemand,evalGrid]
    | right i =>
      simp only [Fin.append_right]
      cases i using Fin.addCases <;> simp [evalDemand,Expr.eval]

end CompressorRecords.TermWorker

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the degree-refresh bundle directory

The degree refresh in Appendix E enumerates bundles by base arc and residual lane.
The base slot table contains the destination arc and the old binary displacement.
One native call unpacks these words, translates the lane, and writes the destination
bundle number, the port shift and the initial concatenation offset.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {V : Type} {a g n bits : ℕ}

theorem bundleOrder_val (g : ℕ) (base : V × Fin (2^a) ≃ Fin n)
    (b : (V × BitWord g) × Fin (2^a)) :
    (bundleOrder g base b).val = (base (b.1.1,b.2)).val * 2^g + (bitWordFinEquiv g b.1.2).val := by
  change (bitWordFinEquiv g b.1.2).val + 2^g * (base (b.1.1,b.2)).val = _
  rw [Nat.mul_comm, Nat.add_comm]

namespace BundleDirectory

variable (X : LiftedSlots V (2^a) (BitWord a × BitWord g)) (base : V × Fin (2^a) ≃ Fin n)
  (p : Fin 8 → Word bits)

theorem events_work (m : Memory bits) (i : Word bits) :
    (events p m i).length = 27 ∧ countProbes (events p m i) = 5 := ⟨rfl,rfl⟩

theorem events_after (m : Memory bits) (i : Word bits) : after m (events p m i) = update p m i := rfl

set_option maxRecDepth 4096 in
private theorem visit_trace (m : Memory bits) (i : Word bits) (rs : Regs bits 9) :
    ∃ out, trace p i visit rs m = some (events p m i, out, update p m i) ∧ out 0 = i + 1 := by
  simp (config := {decide := true}) [visit, events, update, sourceArc, shiftWord, portShift,
    targetWord, cell, RefreshRAM.cell, trace, Op.effect, BinaryOp.eval, Function.update]
  rfl

/-- The actual table executes from its normal entry and advances the persistent bundle cursor. -/
theorem visit_native (m : Memory bits) (i : Word bits) :
    let M := (template visit 0).instantiate bits p
    execute M.program 28 (M.program.start i) m [] = some ⟨events p m i, some (i + 1)⟩ := by
  obtain ⟨out, ht, hret⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate bits p
  change execute M.program (1 + visit.length) ⟨M.entry, i, fun _ => 0, fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]
  simp [hret]

/-- The old graph's ordinary binary displacement cell supplies the packed displacement
required by the directory, after splitting the old lane into port and residual coordinates. -/
theorem BaseTables.ofOld (G : LiftedSlots V (2^a) (BitWord (a+g))) (m : Memory bits)
    (hl : (p 0).val = 2^g)
    (ht : ∀ e, (cell p m 1 (Fin.ofNat _ (base e).val)).val = (base (G.base.target e)).val)
    (hs : ∀ e, (cell p m 5 (Fin.ofNat _ (base e).val)).val =
      (bitWordFinEquiv (a+g) (G.displacement e)).val) :
    BaseTables (relane G (splitBitWord a g)) base p m :=
  ⟨hl, ht, fun e => (hs e).trans (splitBitWord_number a g (G.displacement e))⟩

private theorem unpack {x d : Word bits} {hi lo : ℕ} (h : x.val = hi * d.val + lo) (hl : lo < d.val) :
    (BinaryOp.div.eval x d).val = hi ∧ (BinaryOp.mod.eval x d).val = lo := by
  have hd : 0 < d.val := Nat.zero_lt_of_lt hl
  have hq : x.val / d.val = hi := by
    rw [h, Nat.mul_comm hi, Nat.mul_add_div hd, Nat.div_eq_of_lt hl, Nat.add_zero]
  have hr : x.val % d.val = lo := by rw [h, Nat.mul_add_mod_of_lt hl]
  exact ⟨(Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)).trans hq,
    (Nat.mod_eq_of_lt ((Nat.mod_lt _ hd).trans d.isLt)).trans hr⟩

/-- Decoding an actual source bundle yields precisely its translated target and port shift. -/
theorem translated_row (m : Memory bits) (rep : BaseTables X base p m) (fit : n * 2^g ≤ 2^bits)
    (b : (V × BitWord g) × Fin (2^a)) (i : Word bits) (hi : i.val = (bundleOrder g base b).val) :
    (targetWord p m i).val = (bundleOrder g base (bundleTarget X b)).val ∧
    (portShift p m i).val = (bitWordFinEquiv a (X.displacement (b.1.1,b.2)).1).val := by
  obtain ⟨⟨x,l⟩,j⟩ := b
  let e := (x,j)
  have hs := unpack (d := p 0) (x := i) (by simpa only [rep.lanes, bundleOrder_val] using hi)
    (by simpa only [rep.lanes] using (bitWordFinEquiv g l).isLt)
  have he : sourceArc p i = Fin.ofNat _ (base e).val := by
    apply Fin.ext
    exact hs.1.trans (Nat.mod_eq_of_lt (hs.1 ▸ (sourceArc p i).isLt)).symm
  have sh : (shiftWord p m i).val =
      (bitWordFinEquiv a (X.displacement e).1).val * (p 0).val +
        (bitWordFinEquiv g (X.displacement e).2).val := by
    rw [shiftWord, he, rep.displacement, rep.lanes]
  have ds := unpack sh (by simpa only [rep.lanes] using (bitWordFinEquiv g (X.displacement e).2).isLt)
  refine ⟨?_,ds.1⟩
  have hx (u v : Word bits) : (BinaryOp.bitXor.eval u v).val = u.val ^^^ v.val :=
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow u.isLt v.isLt)
  have ht := (bundleOrder g base (bundleTarget X ((x,l),j))).isLt.trans_le fit
  rw [bundleTarget_apply, bundleOrder_val, bitWordFinEquiv_add_val] at ht ⊢
  rw [targetWord, Fin.val_add, Fin.val_mul, he, rep.target, hx, hs.2, ds.2, rep.lanes,
    Nat.mod_add_mod, Nat.mod_eq_of_lt ht]

private theorem cell_update {lanes : ℕ} (layout : Layout p n lanes) (m : Memory bits)
    (i : Word bits) (hi : i.val < n * lanes) (t : Fin 8) (x : Word bits)
    (ht₁ : 1 ≤ t.val) (ht₅ : t.val ≤ 5) (hx : x.val < (if t = 1 ∨ t = 5 then n else n * lanes)) :
    cell p (update p m i) t x =
      if t = 4 ∧ x = i then 0 else if t = 3 ∧ x = i then portShift p m i
      else if t = 2 ∧ x = i then targetWord p m i else cell p m t x := by
  simp only [update, cell, RefreshRAM.cell, writeMemory,
    layout.apart t 4 x i ht₁ ht₅ (by decide) (by decide) hx hi,
    layout.apart t 3 x i ht₁ ht₅ (by decide) (by decide) hx hi,
    layout.apart t 2 x i ht₁ ht₅ (by decide) (by decide) hx hi]

private theorem step (layout : Layout p n (2^g)) (m : Memory bits) (i : Word bits)
    (hi : i.val < n * 2^g) (cur : Prefix X base p m i.val) :
    Prefix X base p (update p m i) (i.val+1) := by
  have cellEq := cell_update p layout m i hi
  have hbase (e : V × Fin (2^a)) : (Fin.ofNat (2^bits) (base e).val).val < n :=
    (Nat.mod_le ..).trans_lt (base e).isLt
  constructor
  · refine ⟨cur.inputs.lanes, fun e => ?_, fun e => ?_⟩
    · rw [cellEq 1 _ (by decide) (by decide) (by simpa using hbase e)]
      simpa using cur.inputs.target e
    · rw [cellEq 5 _ (by decide) (by decide) (by simpa using hbase e)]
      simpa using cur.inputs.displacement e
  · intro b hb
    let j := Fin.ofNat (2^bits) (bundleOrder g base b).val
    have hj : j.val = (bundleOrder g base b).val := Nat.mod_eq_of_lt ((bundleOrder g base b).isLt.trans_le layout.fits)
    have hjn : j.val < n * 2^g := hj ▸ (bundleOrder g base b).isLt
    change (cell p _ 2 j).val = _ ∧ (cell p _ 3 j).val = _ ∧ cell p _ 4 j = 0
    rw [cellEq 2 j (by decide) (by decide) (by simpa using hjn),
        cellEq 3 j (by decide) (by decide) (by simpa using hjn),
        cellEq 4 j (by decide) (by decide) (by simpa using hjn)]
    by_cases hji : j = i
    · have correct := translated_row X base p m cur.inputs layout.fits b i (hji ▸ hj)
      simpa [hji] using correct
    · have hne : j.val ≠ i.val := Fin.val_ne_of_ne hji
      simp [hji]; exact cur.rows b (by omega)

/-- The native scan from an arbitrary prefix extends that prefix by its call count.
Memory outside the output rows through the final cursor keeps its incoming value. -/
theorem scan_run (layout : Layout p n (2^g)) (m : Memory bits) (k calls : ℕ)
    (cur : Prefix X base p m k) (room : k + calls ≤ n * 2^g) :
    let M := (template visit 0).instantiate bits p
    ∃ rs, runSegment M.program 28 (some (Fin.ofNat (2^bits) k)) m (List.replicate calls []) = some rs ∧
      Prefix X base p (after m (eventLog rs)) (k + calls) ∧
      (∀ z, Outside p (k + calls) z → after m (eventLog rs) z = m z) ∧
      rs.length = calls ∧ ∀ r ∈ rs, r.events.length = 27 ∧ countProbes r.events = 5 := by
  let M := (template visit 0).instantiate bits p
  induction calls generalizing m k with
  | zero => exact ⟨[], rfl, cur, fun _ _ => rfl, rfl, by simp⟩
  | succ s ih =>
    let i := Fin.ofNat (2^bits) k
    have hv : i.val = k := Nat.mod_eq_of_lt (by have := layout.fits; omega)
    have hi : i.val < n * 2^g := by omega
    have next := step X base p layout m i hi (hv ▸ cur)
    have hnext : i + 1 = Fin.ofNat (2^bits) (k+1) := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', hv, Nat.add_mod_mod]
      rfl
    let r : Report bits := ⟨events p m i, some (i+1)⟩
    obtain ⟨rs,run,rows,frame,hl,hw⟩ := ih (update p m i) (k+1) (hv ▸ next) (by omega)
    have hm : after m (eventLog (r :: rs)) = after (update p m i) (eventLog rs) := by
      change List.foldl BurstRAM.update m (events p m i ++ eventLog rs) = _
      rw [List.foldl_append]; rfl
    refine ⟨r :: rs, ?_, ?_, ?_, by simp [hl], ?_⟩
    · change runSegment M.program 28 (some i) m (List.replicate (s+1) []) = _
      rw [List.replicate_succ, runSegment, visit_native p m i]
      simp only [M, r, events_after, hnext, run, Option.map_some]
    · simpa [hm, Nat.add_assoc, Nat.add_comm 1 s] using rows
    · intro z hz
      rw [hm, frame z (by simpa only [Nat.add_assoc, Nat.add_comm 1 s] using hz)]
      obtain ⟨h₂,h₃,h₄⟩ := hz i (by omega)
      simp [update, writeMemory, h₂, h₃, h₄]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact events_work p m i
      · exact hw q hq

private theorem pass_cost {rs : List (Report bits)} (hw : ∀ r ∈ rs, countProbes r.events = 5) :
    RAMBuckets.cost (fun r : Report bits => countProbes r.events) rs = 6 * rs.length := by
  induction rs with
  | nil => simp [RAMBuckets.cost]
  | cons r rs ih =>
    rw [RAMBuckets.cost, hw r (List.mem_cons_self ..), ih (fun q h => hw q (List.mem_cons_of_mem _ h)),
      List.length_cons, Nat.mul_succ]
    omega

/-- Complete directory initialization from the old base slot tables. It costs six calls
plus probes per bundle and writes only the target, shift and total arrays. -/
theorem directory_pass (layout : Layout p n (2^g)) (m : Memory bits) (old : BaseTables X base p m) :
    let M := (template visit 0).instantiate bits p
    ∃ rs, runSegment M.program 28 (some 0) m (List.replicate (n * 2^g) []) = some rs ∧
      Prefix X base p (after m (eventLog rs)) (n * 2^g) ∧
      (∀ z, Outside p (n * 2^g) z → after m (eventLog rs) z = m z) ∧
      RAMBuckets.cost (fun r : Report bits => countProbes r.events) rs = 6 * (n * 2^g) ∧
      rs.length = n * 2^g ∧ ∀ r ∈ rs, r.events.length = 27 ∧ countProbes r.events = 5 := by
  have init : Prefix X base p m 0 := ⟨old, fun b h => ((bundleOrder g base b).val.not_lt_zero h).elim⟩
  obtain ⟨rs,run,rows,frame,hl,hw⟩ := scan_run X base p layout m 0 (n * 2^g) init (by simp)
  exact ⟨rs,run,by simpa using rows,by simpa using frame,
    (pass_cost (fun r h => (hw r h).2)).trans (by rw [hl]),hl,hw⟩

/-- Every bundle read by a live source segment is inside the constructed directory. -/
theorem liveBundle_lt (q : Fin 8 → Word bits) (hd : (q 0).val = 2^a) {b : Word bits}
    (live : RefreshRAM.LiveBundle q (n * 2^g * 2^a) b) : b.val < n * 2^g := by
  obtain ⟨i,hi,rfl⟩ := live
  change (i.val / (q 0).val) % (2^bits) < n * 2^g
  exact (Nat.mod_le ..).trans_lt (hd ▸ (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos a)).mpr hi)

/-- The constructed directory and gathered widths give exactly the initial state of the
external segment scan. Only totals at live bundle numbers need initialization. -/
theorem Prefix.external_start (q : Fin 8 → Word bits) (m : Memory bits)
    (w : (V × Fin (2^a)) × (BitWord a × BitWord g) → ℕ)
    (done : Prefix X base p m (n * 2^g)) (hd : (q 0).val = 2^a)
    (targetBase : q 2 = p 2) (shiftBase : q 3 = p 3) (totalBase : q 4 = p 4)
    (old : ∀ i : Word bits, i.val < n * 2^g * 2^a →
      cell q m 1 i = (graphInput X (bundleOrder g base) w).width i) :
    RefreshRAM.AtCursor q (n * 2^g * 2^a) (graphInput X (bundleOrder g base) w) m 0 := by
  let ord := bundleOrder g base
  have rows (i : Word bits) (live : RefreshRAM.LiveBundle q (n * 2^g * 2^a) i) :
      cell q m 2 i = (graphInput X ord w).target i ∧
        cell q m 3 i = (graphInput X ord w).shift i ∧ cell q m 4 i = 0 := by
    have hi := liveBundle_lt q hd live
    let b := ord.symm ⟨i.val,hi⟩
    have hid : (ord b).val = i.val := congrArg Fin.val (ord.apply_symm_apply ⟨i.val,hi⟩)
    have hiw : Fin.ofNat (2^bits) (ord b).val = i := by rw [hid]; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    obtain ⟨target, shift, total⟩ := done.rows b (ord b).isLt
    change (cell p m 2 (Fin.ofNat _ (ord b).val)).val = (ord (bundleTarget X b)).val at target
    change (cell p m 3 (Fin.ofNat _ (ord b).val)).val = _ at shift
    change cell p m 4 (Fin.ofNat _ (ord b).val) = 0 at total
    rw [hiw] at target shift total
    change m (q 2+i).val = _ ∧ m (q 3+i).val = _ ∧ m (q 4+i).val = 0
    rw [targetBase, shiftBase, totalBase]
    simp only [graphInput, dite_eq_left hi]
    exact ⟨Fin.ext (target.trans ((Nat.mod_eq_of_lt (target ▸ (cell p m 2 i).isLt)).symm)),
      Fin.ext (shift.trans ((Nat.mod_eq_of_lt (shift ▸ (cell p m 3 i).isLt)).symm)), total⟩
  exact RefreshRAM.AtCursor.start old (fun i live => (rows i live).1) (fun i live => (rows i live).2.1)
    (fun i live => (rows i live).2.2)

end BundleDirectory
end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshNewSlots
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native writes of the refreshed endpoint and width tables

Each visit takes a bundle (new site) number as its persistent cursor. The bundle
order is old base vertex, port, residual lane. At a fixed local slot, one call
writes the translated incoming identifier, the inverse link and the actual
width. The expander's two fixed columns are indexed by port and expander slot.
The selected supply widths are indexed by the full site and expander slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.NewSlots

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.Refresh Compression.DegreeRefresh

variable {bits : ℕ}

section Graph

variable {V H L : Type} {n r D dH d₀ : ℕ}
variable (vertices : V ≃ Fin n) (lanes : L ≃ Fin r)

theorem sites_val (s : (V × L) × Fin D) :
    (sites vertices lanes s).val =
      ((vertices s.1.1).val * D + s.2.val) * r + (lanes s.1.2).val := by
  change (lanes s.1.2).val + r * (s.2.val + D * (vertices s.1.1).val) = _
  ring

open MotifGrid MotifBlocks MotifConversion SpectralGeometry

end Graph


end CompressorRecords.PortRefresh.NewSlots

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

theorem reports_after (L : Layout) (i j : ℕ) (m : Memory w) :
    after m (eventLog (reports v L i j m)) = finalMemory v L i j m := by
  simp [reports,eventLog,after,List.foldl_append,finalMemory,outputMemory,inputMemory]

private theorem raw_formula (row : FormulaRow 3) (src dest : Expr) (pub : Fin 5 → Word w)
    (state : Word w) (m : Memory w) (fuel : ℕ) :
    let M := (row.recipe.table.instantiate w (scalarPorts (dest.eval pub state m))).program
    rawCall (BlockHeaderPlan.formula row src dest) pub state m fuel =
      execute M fuel (M.start (src.eval pub state m)) m [] := by
  have bank : (fun j : Fin 5 ↦ ((BlockHeaderPlan.formula row src dest).params j).eval pub state m) =
      scalarPorts (dest.eval pub state m) := by
    funext j; fin_cases j <;> rfl
  exact congrArg (fun data : Fin 5 → Word w ↦
    let M := (row.recipe.table.instantiate w data).program
    execute M fuel (M.start (src.eval pub state m)) m []) bank

private theorem raw_heads (F : Shape) (dst : Expr) (pub : Fin 5 → Word w)
    (state : Word w) (m : Memory w) (fuel : ℕ) :
    let bank := headPorts (dst.eval pub state m) (BlockHeaderPlan.firstHeader.eval pub state m)
    let M := ((DescriptorHeads.publisher F).recipe.table.instantiate w bank).program
    rawCall (BlockHeaderPlan.heads F dst) pub state m fuel = execute M fuel (M.start 0) m [] := by
  have bank : (fun j : Fin 5 ↦ ((BlockHeaderPlan.heads F dst).params j).eval pub state m) =
      headPorts (dst.eval pub state m) (BlockHeaderPlan.firstHeader.eval pub state m) := by
    funext j; fin_cases j <;> rfl
  exact congrArg (fun data : Fin 5 → Word w ↦
    let M := ((DescriptorHeads.publisher F).recipe.table.instantiate w data).program
    execute M fuel (M.start 0) m []) bank

private theorem firstHeader_keep (pub : Fin 5 → Word w) (state : Word w) (m out : Memory w)
    (h : out (pub 3).val = m (pub 3).val) :
    BlockHeaderPlan.firstHeader.eval pub state out = BlockHeaderPlan.firstHeader.eval pub state m := by
  simp only [BlockHeaderPlan.firstHeader,Expr.add,Expr.sub,Expr.mul,Expr.eval,h]

/-- The three native executions use exactly the public operands and cursors of
the compiled block plan. The two directory control cells lie before the level
headers and survive the preceding raw visits. -/
theorem Substep.visits {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields} {m : Memory w}
    (run : Substep v L i j six m) (first step : ℕ) (old : first+step = i.val) (new : first+(step+1) = j.val)
    (pub : Fin 5 → Word w) (state : Word w) (entry : Entry L first pub state m)
    (hFirst : BlockHeaderPlan.firstHeader.eval pub state m = header w L 0)
    (pitch : (pub 1-1).val < levelStart L i) (count : (pub 3).val < levelStart L i) :
    let ls := BlockHeaderPlan.substep L.shape step (Scalars.ofOrigin v.origin)
    let src := header w L i
    let dst := header w L j
    let m₁ := inputMemory v L i m
    let m₂ := outputMemory v L i j m
    rawCall (ls[0]'(by simp [ls])) pub state m ((inputRow v).recipe.code.length+1) =
        some (scalarReport (inputRow v) src src m) ∧
      rawCall (ls[1]'(by simp [ls])) pub state m₁ ((outputRow v).recipe.code.length+1) =
        some (scalarReport (outputRow v) src dst m₁) ∧
      rawCall (ls[2]'(by simp [ls])) pub state m₂ ((DescriptorHeads.publisher L.shape).recipe.code.length+1) =
        some (headReport L j m₂) := by
  let m₁ := inputMemory v L i m
  let m₂ := outputMemory v L i j m
  have before := levelStart_mono L (show i.val ≤ j.val by omega)
  have eq₁ (x : ℕ) (hx : x < levelStart L i) : m₁ x = m x := run.relabel.2.2.2.2.1 x (.inl hx)
  have eq₂ (x : ℕ) (hx : x < levelStart L i) : m₂ x = m x :=
    (run.advance.2.2.2.2.1 x (.inl (by omega))).trans (eq₁ _ hx)
  have e₁ : Entry L first pub state m₁ := ⟨entry.pointer,(eq₁ _ pitch).trans entry.pitch⟩
  have e₂ : Entry L first pub state m₂ := ⟨entry.pointer,(eq₂ _ pitch).trans entry.pitch⟩
  have oldAt {mem : Memory w} (e : Entry L first pub state mem) :
      (atLevel step).eval pub state mem = header w L i := old ▸ eval_atLevel e step
  have newAt {mem : Memory w} (e : Entry L first pub state mem) :
      (atLevel (step+1)).eval pub state mem = header w L j := new ▸ eval_atLevel e (step+1)
  refine ⟨?_,?_,?_⟩
  · change rawCall (BlockHeaderPlan.formula (inputRow v) (atLevel step) (atLevel step)) _ _ _ _ = _
    rw [raw_formula,oldAt entry]; exact run.relabel.1
  · change rawCall (BlockHeaderPlan.formula (outputRow v) (atLevel step) (atLevel (step+1))) pub state m₁ _ = _
    rw [raw_formula,newAt e₁,oldAt e₁]; exact run.advance.1
  · change rawCall (BlockHeaderPlan.heads L.shape (atLevel (step+1))) pub state m₂ _ = _
    rw [raw_heads,newAt e₂,firstHeader_keep pub state m m₂ (eq₂ _ count),hFirst]
    exact run.heads.execute

end CompressorRecords.BlockHeaderRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorFormulaFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses accessed by a compiled formula row

A load first evaluates its address in entry memory. The compiler's scratch
register then contains exactly that address when the read executes. After
the destination and field expressions finish, the row writer stores one
word at each consecutive machine address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PhaseRecipe

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM RowRecipe SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (run)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (compile_value)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.formulas)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.scratch)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.slot)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (Phase.emit)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (room)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (slot_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (storeLog)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (eval_cost)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (FormulaRow.carrier)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PhaseRecipe (FormulaRow.paramIndex)

variable {w r k g : ℕ}

private theorem log_append (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (as bs : List (Assign r k)) (rs : Regs w r) :
    (evaluate pub s m (as++bs) rs).1 =
      (evaluate pub s m as rs).1 ++ (evaluate pub s m bs (evaluate pub s m as rs).2).1 := by
  induction as generalizing rs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append,evaluate,ih]

private theorem reads_append {data : ℕ → Prop} {es fs : List (Event w)}
    (h : Reads data es) (h' : Reads data fs) : Reads data (es++fs) :=
  fun a v ha => (List.mem_append.mp ha).elim (h a v) (h' a v)

private theorem compile_safe (data : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (e : Expr) (h : e.ReadsFrom data pub s m) (slot : ℕ → Fin r) (cap start : ℕ)
    (enough : start+e.slots ≤ cap) (inj : ∀ i < cap, ∀ j < cap, slot i = slot j → i = j)
    (rs : Regs w r) : Reads data (evaluate pub s m (e.compile slot start) rs).1 := by
  induction e generalizing start rs with
  | lit n =>
    apply (FlowFootprint.bounds_of_noProbes data data _).1
    rw [(eval_cost ..).2, Expr.compile_reads]; rfl
  | state | publicWord _ =>
    simp [Expr.compile,evaluate,RHS.event,Reads]
  | load a ih =>
    rw [Expr.compile,log_append]
    apply reads_append (ih h.1 start enough rs)
    intro addr v ha
    have atSlot := compile_value pub s m a slot cap start rs enough inj
    simp only [evaluate,RHS.event,List.mem_singleton,Event.read.injEq] at ha
    change addr = run pub s m (a.compile slot start) rs (slot start) ∧ _ at ha
    rw [ha.1,atSlot]
    exact h.2
  | binary op a b ha hb =>
    have bounds : start+max a.slots (1+b.slots) ≤ cap := enough
    rw [Expr.compile,log_append,log_append]
    apply reads_append (reads_append (ha h.1 start (by omega) rs) (hb h.2 (start+1) (by omega) _))
    simp [evaluate,RHS.event,Reads]

private theorem emitted_safe (data : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (P : Phase g) (js : List (Fin (g+4))) (ok : ∀ j ∈ js, (Phase.formulas P j).ReadsFrom data pub s m)
    (rs : Regs w P.registerCount) :
    Reads data (evaluate pub s m (js.flatMap (Phase.emit P)) rs).1 := by
  induction js generalizing rs with
  | nil => simp [evaluate,Reads]
  | cons j js ih =>
    rw [List.flatMap_cons,log_append]
    apply reads_append _ (ih (fun i hi => ok i (List.mem_cons_of_mem _ hi)) _)
    rw [Phase.emit,log_append]
    refine reads_append ?_ ?_
    · apply compile_safe data pub s m _ (ok j (List.mem_cons_self)) (Phase.slot P) (Phase.scratch P) 0
        (by simpa only [Nat.zero_add] using room P j)
      intro i hi j hj he
      have eqn := congrArg Fin.val he
      rw [slot_val P hi,slot_val P hj] at eqn
      omega
    · simp [evaluate,RHS.event,Reads]

private theorem store_no_reads (data : ℕ → Prop) (dest : Word w) (vs : List (Word w)) :
    Reads data (storeLog dest vs) := by
  induction vs generalizing dest with
  | nil => simp [storeLog,Reads]
  | cons v vs ih =>
    intro a x hx
    apply ih (dest+1) a x
    simpa [storeLog] using hx

private theorem eval_no_writes (data : ℕ → Prop) (pub : Fin k → Word w) (s : Word w) (m : Memory w)
    (ls : List (Assign r k)) (rs : Regs w r) : Writes data (evaluate pub s m ls rs).1 := by
  induction ls generalizing rs with
  | nil => simp [evaluate,Writes]
  | cons a ls ih =>
    intro addr v hv
    obtain ⟨dst,rhs⟩ := a
    apply ih (Function.update rs dst (rhs.value pub s m rs)) addr v
    cases rhs <;> simpa [evaluate,RHS.event] using hv

private theorem store_writes (data : ℕ → Prop) (dest : Word w) (vs : List (Word w))
    (cells : ∀ i : Fin vs.length, data (dest+(i.val : Word w)).val) : Writes data (storeLog dest vs) := by
  induction vs generalizing dest with
  | nil => simp [storeLog,Writes]
  | cons v vs ih =>
    intro a x hx
    simp only [storeLog,List.mem_cons,Event.write.injEq,reduceCtorEq,false_or] at hx
    rcases hx with ⟨rfl,rfl⟩ | hx
    · simpa only [Fin.val_zero,Nat.cast_zero,add_zero] using cells 0
    · apply ih (dest+1) _ a x hx
      intro i
      simpa only [Fin.val_succ,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1 : Word w)] using cells i.succ

namespace FormulaRow

variable (R : FormulaRow g) (data : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)

/-- Every external read of the actual formula-row report is justified by
a load in the destination expression or in one of the field expressions. -/
theorem report_reads (dest : R.dest.ReadsFrom data pub s m)
    (fields : ∀ i, (R.fields i).ReadsFrom data pub s m) :
    Reads data (R.recipe.report pub s m).events := by
  have safe : Reads data (evaluate pub s m R.recipe.lines (fun _ => 0)).1 := by
    apply emitted_safe data pub s m (FormulaRow.carrier R)
    intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    simp only [FormulaRow.carrier,Phase.formulas,FormulaRow.paramIndex,Fin.cons_succ]
    cases i using Fin.cases with
    | zero => exact dest
    | succ i => exact fields i
  intro a v h
  simp only [Recipe.report,List.mem_append,List.mem_cons,List.not_mem_nil,reduceCtorEq,
    or_false] at h
  exact h.elim (safe a v) (store_no_reads data _ _ a v)

/-- Stores use machine-word addition, even when a row wraps at the end of
the address space. -/
theorem report_writes (cells : ∀ i : Fin (g+3), data (R.dest.eval pub s m + (i.val : Word w)).val) :
    Writes data (R.recipe.report pub s m).events := by
  have safe : Writes data (storeLog (R.recipe.address pub s m) (R.recipe.words pub s m)) := by
    rw [recipe_address,recipe_words]
    apply store_writes
    intro i
    exact cells ⟨i.val,by simpa only [List.length_ofFn] using i.isLt⟩
  intro a v h
  simp only [Recipe.report,List.mem_append,List.mem_cons,List.not_mem_nil,reduceCtorEq,
    or_false] at h
  exact h.elim (eval_no_writes data pub s m _ _ a v) (safe a v)

end FormulaRow
end CompressorRecords.PhaseRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native external descriptor construction from an old compressor state

The old outgoing slots index the width column directly. The old base table supplies a target
and a binary lane displacement per arc. Three scans with shared external memory gather the
actual widths, translate the base table into a bundle directory and write the two endpoint
segment tables. The resulting totals and segment rows refer to the same old state and the
same kernel intervals. The resource count includes all three scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open Compression Compression.Refresh Compression.DegreeRefresh BurstRAM PrimedStackRAM RefreshRAM

variable {a g n bits : ℕ} (X : State a (a+g)) (base : X.Base × Fin (2^a) ≃ Fin n)

variable (p : Fin 8 → BurstRAM.Word bits) (lanes oldWidth target shift : BurstRAM.Word bits)

private theorem gather_cost {rs : List (Report bits)} (h : ∀ r ∈ rs, countProbes r.events = 2) :
    RAMBuckets.cost Report.probes rs = 3 * rs.length := by
  induction rs with
  | nil => simp [RAMBuckets.cost]
  | cons r rs ih =>
    rw [RAMBuckets.cost, Report.probes, h r (List.mem_cons_self ..), ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      List.length_cons, Nat.mul_succ]
    omega

include base in
/-- The source-bundle count is the physical position count of the input state. -/
theorem bundleCount_positions : n * 2^g = X.positions := by
  have hbase := Fintype.card_congr base
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hbase
  rw [State.positions, Fintype.card_prod, Fintype.card_congr (bitWordFinEquiv (a+g)), Fintype.card_fin, ← hbase, pow_add]
  exact Nat.mul_assoc ..

/-- Execute the three native phase tables in succession from the old physical slot records.
For `B` bundles and `S` segments the exact cost is `6B + 12S` calls plus external probes. -/
theorem external_phases_stages (degree : (p 0).val = 2^a) (residual : lanes.val = 2^g)
    (regions : Regions p (n*2^g*2^a))
    (dirLayout : BundleDirectory.Layout (directoryWords p lanes target shift) n (2^g))
    (m : Memory bits)
    (widths : RefreshGather.HasOldWidths X base (gatherWords p lanes oldWidth) m)
    (baseTable : BundleDirectory.BaseTables (splitSlots X) base (directoryWords p lanes target shift) m)
    (wireApart : RefreshGather.SourcesDisjoint (gatherWords p lanes oldWidth) (n*2^g*2^a))
    (baseApart : baseOutsideGather (g := g) X base p target shift)
    (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^bits) :
    ∃ rg rd re, ExternalReports X base p lanes oldWidth target shift m regions.fits rg rd re ∧
      BundleDirectory.BaseTables (splitSlots X) base (directoryWords p lanes target shift) (after m (eventLog rg)) ∧
      AtCursor p (n*2^g*2^a) (graphInput (splitSlots X) (bundleOrder g base) (splitWidths X))
        (after (after m (eventLog rg)) (eventLog rd)) 0 := by
  let B := n * 2^g
  let S := B * 2^a
  let q := gatherWords p lanes oldWidth
  let d := directoryWords p lanes target shift
  let ord := bundleOrder g base
  let data : Input bits := graphInput (splitSlots X) ord (splitWidths X)
  have T : Directory (splitSlots X) ord (splitWidths X) p data regions.fits :=
    graphInput_directory (splitSlots X) ord (splitWidths X) p degree room
  have start : RefreshGather.Gathered q m m 0 :=
    ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => rfl⟩
  obtain ⟨rg,hg,done,ng,wg⟩ := RefreshGather.gather_run regions.fits wireApart start S (by simp [S,B])
  let m₁ := after m (eventLog rg)
  have old : BundleDirectory.BaseTables (splitSlots X) base d m₁ := by
    refine ⟨baseTable.lanes, fun e => ?_, fun e => ?_⟩
    · have h := done.frame (target + Fin.ofNat (2^bits) (base e).val).val
        (fun j hj => (baseApart e j (by simpa only [Nat.zero_add] using hj)).1)
      exact (congrArg Fin.val h).trans (baseTable.target e)
    · have h := done.frame (shift + Fin.ofNat (2^bits) (base e).val).val
        (fun j hj => (baseApart e j (by simpa only [Nat.zero_add] using hj)).2)
      exact (congrArg Fin.val h).trans (baseTable.displacement e)
  obtain ⟨rd,hd,ready,frame,cd,_,_⟩ := BundleDirectory.directory_pass (splitSlots X) base d dirLayout m₁ old
  let m₂ := after m₁ (eventLog rd)
  have init := BundleDirectory.Prefix.external_start (splitSlots X) base d p m₂ (splitWidths X) ready degree rfl rfl rfl (by
    intro i hi
    let e := (numbered ord).symm ⟨i.val,hi⟩
    have he : idWord ord regions.fits e = i := by
      apply Fin.ext
      change (numbered ord e).val = i.val
      simp [e]
    have hframe := frame (p 1+i).val (by
      intro j hj
      have hs : j.val < S := hj.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a))
      exact ⟨fun h => (by decide : (1 : Fin 8) ≠ 2) ((regions.apart 1 2 (by decide) (by decide) i j hi hs).mp h).1,
        fun h => (by decide : (1 : Fin 8) ≠ 3) ((regions.apart 1 3 (by decide) (by decide) i j hi hs).mp h).1,
        fun h => (by decide : (1 : Fin 8) ≠ 4) ((regions.apart 1 4 (by decide) (by decide) i j hi hs).mp h).1⟩)
    change after m₁ (eventLog rd) (p 1+i).val = data.width i
    rw [hframe]
    have copy := done.rows i (by simpa only [Nat.zero_add] using hi)
    change m₁ (p 1+i).val = _ at copy
    rw [copy, ← he]
    apply Fin.ext
    exact (RefreshGather.read_state_width X base ord (bundleOrder_val g base) q m widths degree residual regions.fits e).trans
      (T.old e).symm)
  obtain ⟨re,he,ce,atEnd,frameEnd,total,rows⟩ := external_pass (splitSlots X) ord (splitWidths X) p data T regions room m₂ init
  have finalFrame (addr : ℕ) (outside : outsideLevel p S addr) :
      after m₂ (eventLog re) addr = m addr := by
    have he' := frameEnd addr (fun t ht => outside t (by rintro rfl; simp at ht))
    have hd' := frame addr (fun i hi =>
      let hs := hi.trans_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a))
      ⟨outside 2 (by decide) i hs, outside 3 (by decide) i hs, outside 4 (by decide) i hs⟩)
    have hg' := done.frame addr (fun i hi => outside 1 (by decide) i (by simpa only [Nat.zero_add] using hi))
    exact he'.trans (hd'.trans hg')
  refine ⟨rg,rd,re,⟨hg,hd,he,?_,atEnd,finalFrame,total,rows⟩,old,init⟩
  have cg := gather_cost (fun r h => (wg r h).2)
  rw [ng] at cg
  change RAMBuckets.cost Report.probes re = 9 * S at ce
  change RAMBuckets.cost Report.probes rd = 6 * B at cd
  simp only [RAMBuckets.cost_append, cg, cd, ce, S, B]
  ring

/-- A complete execution of the three native refresh prepasses. -/
theorem external_phases (degree : (p 0).val = 2^a) (residual : lanes.val = 2^g)
    (regions : Regions p (n*2^g*2^a))
    (dirLayout : BundleDirectory.Layout (directoryWords p lanes target shift) n (2^g))
    (m : Memory bits)
    (widths : RefreshGather.HasOldWidths X base (gatherWords p lanes oldWidth) m)
    (baseTable : BundleDirectory.BaseTables (splitSlots X) base (directoryWords p lanes target shift) m)
    (wireApart : RefreshGather.SourcesDisjoint (gatherWords p lanes oldWidth) (n*2^g*2^a))
    (baseApart : baseOutsideGather (g := g) X base p target shift)
    (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^bits) :
    ExternalExecution X base p lanes oldWidth target shift m regions.fits := by
  obtain ⟨rg,rd,re,h,_,_⟩ := external_phases_stages X base p lanes oldWidth target shift degree residual
    regions dirLayout m widths baseTable wireApart baseApart room
  exact ⟨rg,rd,re,h⟩

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the common incidence directory at a degree refresh

The external pass obtains its gathered width directly from the site's outgoing width column.
The outgoing base mate and the packed old displacement are the two base inputs of the bundle
pass. Both are already present in a represented cursor, shrink or refresh state.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IncidenceDirectory

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh PortRefresh

variable {bits a g : ℕ} (X : State a (a+g)) (T : IncidenceDirectory bits) (m : Memory bits)

private theorem base_parts (b : X.Base × Fin (2^a)) :
    (baseOrder X b).val / 2^a = (X.baseIndex b.1).val ∧ (baseOrder X b).val % 2^a = b.2.val := by
  rw [baseOrder_val]
  refine ⟨?_,Nat.mul_add_mod_of_lt b.2.isLt⟩
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos a), Nat.div_eq_of_lt b.2.isLt, Nat.add_zero]

/-- Read a natural width directly from the directory's actual width column. -/
theorem Represents.refresh_widths (rep : T.Represents X m) (q : Fin 4 → BurstRAM.Word bits)
    (old : q 2 = T.width) (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^bits) :
    RefreshGather.HasOldWidths X (baseOrder X) q m := by
  intro b l
  let parts := splitBitWord a g l
  let s := ((b.1,parts.2),b.2)
  let j := bitWordFinEquiv a parts.1
  have width : bundleWidths (bitWordFinEquiv a) (splitWidths X) s j = X.width (b,l) := by
    change X.width ((b.1,b.2),(splitBitWord a g).symm ((bitWordFinEquiv a).symm j,parts.2)) = _
    simp [j,parts]
  have bound := (Finset.single_le_sum (s := Finset.univ) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j) (f := bundleWidths (bitWordFinEquiv a) (splitWidths X) s)).trans_lt (room s)
  rw [width] at bound
  simp only [old, (base_parts X b).1, (base_parts X b).2]
  change (m (T.width + actualPort X ((b.1,l),b.2)).val).val = _
  rw [rep.width]
  exact Nat.mod_eq_of_lt bound

/-- The directory's outgoing base mate and old displacement supply the bundle initializer. -/
theorem Represents.refresh_base (rep : T.Represents X m) (q : Fin 8 → BurstRAM.Word bits)
    (lanes : (q 0).val = 2^g) (mate : q 1 = T.baseOut) (disp : q 5 = T.shift)
    (room : Fintype.card X.Base * 2^a ≤ 2^bits) (wide : 2^(a+g) ≤ 2^bits) :
    BundleDirectory.BaseTables (splitSlots X) (baseOrder X) q m := by
  apply BundleDirectory.BaseTables.ofOld (baseOrder X) q X.slots m lanes
  · intro b
    change (m (q 1 + CursorRAM.encode bits (baseOrder X b).val).val).val = _
    rw [mate, ← basePort_number, rep.baseOut, basePort_number]
    exact Nat.mod_eq_of_lt ((baseOrder X _).isLt.trans_le room)
  · intro b
    change (m (q 5 + CursorRAM.encode bits (baseOrder X b).val).val).val = _
    rw [disp, ← basePort_number, rep.shift]
    exact Nat.mod_eq_of_lt ((bitWordFinEquiv (a+g) _).isLt.trans_le wide)

/-- From an arbitrary represented old state, the native external construction produces
all refreshed bundle targets, widths and both endpoint segment tables in shared memory. -/
theorem Represents.external_execution (rep : T.Represents X m) (p : Fin 8 → BurstRAM.Word bits)
    (lanes : BurstRAM.Word bits) (degree : (p 0).val = 2^a) (residual : lanes.val = 2^g)
    (regions : RefreshRAM.Regions p (Fintype.card X.Base * 2^a * 2^g * 2^a))
    (dirLayout : BundleDirectory.Layout (directoryWords p lanes T.baseOut T.shift)
      (Fintype.card X.Base * 2^a) (2^g))
    (wireApart : RefreshGather.SourcesDisjoint (gatherWords p lanes T.width) (Fintype.card X.Base * 2^a * 2^g * 2^a))
    (baseApart : baseOutsideGather X (baseOrder X) p T.baseOut T.shift)
    (room : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^bits) :
    ExternalExecution X (baseOrder X) p lanes T.width T.baseOut T.shift m regions.fits := by
  have ha := Nat.two_pow_pos a
  have hg := Nat.two_pow_pos g
  let V := Fintype.card X.Base
  have hv : 0 < V := Fintype.card_pos
  have bound : V * 2^a * 2^g ≤ 2^bits := (Nat.le_mul_of_pos_right _ ha).trans regions.fits
  have hbase := (Nat.le_mul_of_pos_right (V * 2^a) hg).trans bound
  have hlanes : 2^(a+g) ≤ 2^bits := by
    rw [pow_add, Nat.mul_assoc] at *
    exact (Nat.le_mul_of_pos_left _ hv).trans bound
  apply external_phases X (baseOrder X) p lanes T.width T.baseOut T.shift degree residual regions dirLayout m
    (rep.refresh_widths X T m _ rfl room) _ wireApart baseApart room
  exact rep.refresh_base X T m _ residual rfl rfl hbase hlanes

end CompressorRecords.IncidenceDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshDemandScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense demand vectors for the degree-refresh term reader

For each ordered tie, one native pass visits the old base vertex and residual
lane of every block. The selected segment column supplies the outgoing or
incoming width at that tie's local half-slot. The resulting contiguous array
is the input used by the motif term verifier.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.DemandScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM NewSlots
open Compression Compression.Refresh Compression.DegreeRefresh

variable {w N t : ℕ}

theorem work (p : Params w) (m : Memory w) (i : W w) :
    (events p m i).length = 25 ∧ countProbes (events p m i) = 2 := by simp [events,countProbes]

theorem after_events (p : Params w) (m : Memory w) (i : W w) :
    after m (events p m i) = writeMemory m (outputAddr p i) (m (inputAddr p i).val) := rfl

set_option maxRecDepth 4096 in
private theorem visit_trace (p : Params w) (m : Memory w) (i : W w) (r : Regs w 9) :
    ∃ s, trace p i visit r m = some (events p m i, s, writeMemory m (outputAddr p i) (m (inputAddr p i).val)) ∧
      s 0 = i+1 := by
  simp (config := {decide := true}) [visit,events,inputAddr,outputAddr,trace,Op.effect,BinaryOp.eval,Function.update]
  rfl

theorem native (p : Params w) (m : Memory w) (i : W w) :
    let M := (template visit 0).instantiate w p
    execute M.program 26 (M.program.start i) m [] = some ⟨events p m i,some (i+1)⟩ := by
  obtain ⟨rs,ht,hr⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate w p
  change execute M.program (1+visit.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template,run_eq_trace,ht]
  simp [hr]

variable (p : Fin t → Params w) (ref : Memory w)

private theorem one_step (layout : Layout p N) (m : Memory w) {done : Fin t → Fin N → Prop}
    (prev : Saved p ref m done) (j : Fin t) (l : Fin N) :
    Saved p ref (after m (events (p j) m (word l.val))) (fun k i => done k i ∨ k = j ∧ i = l) := by
  rw [after_events]
  have live : m (src p j l).val = ref (src p j l).val :=
    prev.frame _ (fun k i _ he => layout.reads j k l i (Fin.ext he))
  constructor
  · intro k i hk
    change writeMemory m (dst p j l) (m (src p j l).val) (dst p k i).val = _
    by_cases he : dst p k i = dst p j l
    · obtain ⟨rfl,rfl⟩ := layout.writes k j i l he
      simpa [writeMemory] using live
    · have hn := Fin.val_ne_of_ne he
      simp only [writeMemory,ite_eq_right hn]
      exact prev.rows k i (hk.resolve_right (fun ⟨h,h'⟩ => he (h ▸ h' ▸ rfl)))
  · intro addr outside
    change writeMemory m (dst p j l) _ addr = _
    rw [writeMemory,ite_eq_right (outside j l (.inr ⟨rfl,rfl⟩))]
    exact prev.frame addr (fun k i h => outside k i (.inl h))

private theorem saved_congr {m : Memory w} {f g : Fin t → Fin N → Prop}
    (h : Saved p ref m f) (eq : ∀ k i, f k i ↔ g k i) : Saved p ref m g :=
  ⟨fun k i hi => h.rows k i ((eq k i).mpr hi), fun addr ha => h.frame addr (fun k i hi => ha k i ((eq k i).mp hi))⟩

/-- One tie's scan, retaining all earlier writes and every unvisited cell. -/
theorem scan_run (layout : Layout p N) (done : Fin t → Fin N → Prop) (j : Fin t)
    (m : Memory w) (k calls : ℕ) (room : k+calls ≤ N)
    (prev : Saved p ref m (fun u i => done u i ∨ u = j ∧ i.val < k)) :
    let M := (template visit 0).instantiate w (p j)
    ∃ rs, runSegment M.program 26 (some (word k)) m (List.replicate calls []) = some rs ∧
      Saved p ref (after m (eventLog rs)) (fun u i => done u i ∨ u = j ∧ i.val < k+calls) ∧
      RAMBuckets.cost Report.probes rs = 3*calls := by
  let M := (template visit 0).instantiate w (p j)
  induction calls generalizing m k with
  | zero => exact ⟨[],rfl,prev,rfl⟩
  | succ n ih =>
    let l : Fin N := ⟨k,by omega⟩
    let b := word (bits := w) k
    let r : Report w := ⟨events (p j) m b,some (b+1)⟩
    let next := after m r.events
    have hprev : Saved p ref next (fun u i => done u i ∨ u=j ∧ i.val<k+1) := by
      apply saved_congr p ref (one_step p ref layout m prev j l)
      intro u i
      have hi : i=l ↔ i.val=k := Fin.ext_iff
      have lt : i.val<k+1 ↔ i.val<k ∨ i.val=k := by omega
      change _ ↔ done u i ∨ u=j ∧ i.val<k+1
      rw [hi,lt]; tauto
    obtain ⟨ts,hr,hs,hc⟩ := ih next (k+1) (by omega) hprev
    have inc : b+1 = word (bits := w) (k+1) := Fin.ext (by simp [b,word,Fin.val_add,Nat.add_mod_mod])
    have hm : after m (eventLog (r :: ts)) = after next (eventLog ts) := by
      change List.foldl BurstRAM.update m (r.events ++ eventLog ts) = _
      rw [List.foldl_append]; rfl
    refine ⟨r::ts,?_,?_,?_⟩
    · change runSegment M.program 26 (some b) m (List.replicate (n+1) []) = _
      rw [List.replicate_succ,runSegment,native]
      simp only [M,r,next,inc,hr,Option.map_some]
    · simpa only [hm,Nat.add_assoc,Nat.add_comm 1 n] using hs
    · have hp : r.probes = 2 := (work (p j) m b).2
      rw [RAMBuckets.cost,hp,hc]; omega

/-- All tie scans share the same memory and source tables. -/
theorem scans (layout : Layout p N) (ks : List (Fin t)) (m : Memory w) (done : Fin t → Fin N → Prop)
    (prev : Saved p ref m done) :
    ∃ rs, Runs p N ks m rs ∧ Saved p ref (after m (eventLog rs)) (fun k i => done k i ∨ k ∈ ks) ∧
      RAMBuckets.cost Report.probes rs = 3*N*ks.length := by
  induction ks generalizing m done with
  | nil => exact ⟨[],.nil _,saved_congr p ref prev (by simp),by simp [RAMBuckets.cost]⟩
  | cons j ks ih =>
    have start : Saved p ref m (fun u i => done u i ∨ u = j ∧ i.val < 0) :=
      saved_congr p ref prev (by simp)
    obtain ⟨rs,hr,hs,hc⟩ := scan_run p ref layout done j m 0 N (by simp) start
    let mid := after m (eventLog rs)
    have saved : Saved p ref mid (fun u i => done u i ∨ u=j) := saved_congr p ref hs (by simp)
    obtain ⟨ts,ht,hf,hw⟩ := ih mid _ saved
    have hm : after m (eventLog (rs++ts)) = after mid (eventLog ts) := by
      change List.foldl BurstRAM.update m ((rs++ts).flatMap Report.events) = _
      rw [List.flatMap_append,List.foldl_append]; rfl
    have zero : word (bits := w) 0 = 0 := Fin.ext (by simp [word])
    rw [zero] at hr
    refine ⟨rs++ts,.cons j hr ht,?_,?_⟩
    · rw [hm]; exact saved_congr p ref hf (by simp [or_assoc])
    · rw [RAMBuckets.cost_append,hc,hw,List.length_cons,Nat.mul_succ]; omega

private theorem pack_lt {q Q i d : ℕ} (hq : q<Q) (hi : i<d) : q*d+i < Q*d :=
  calc q*d+i < q*d+d := Nat.add_lt_add_left hi _
       _ = (q+1)*d := (Nat.succ_mul ..).symm
       _ ≤ Q*d := Nat.mul_le_mul_right d hq

private theorem add_word (a b : ℕ) : word a + word b = word (bits := w) (a+b) :=
  Fin.ext (Nat.add_mod a b _).symm

private theorem mul_word (a b : ℕ) : word a * word b = word (bits := w) (a*b) :=
  Fin.ext (Nat.mul_mod a b _).symm

section Graph

variable {a g : ℕ} (X : State a (a+g)) (ties : Fin t ≃ Tie (2^a))
  (q : Fin 8 → W w) (out : W w)

local notation "B" => (Fintype.card X.Base * 2^g)
local notation "S" => (Fintype.card X.Base * 2^a * 2^g * 2^a)
local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "P" => words (r := 2^g) ties q out

private theorem source_key (s : X.Base × BitWord g) (e : Tie (2^a)) :
    (numbered O (halfSlot X s e)).val =
      (((X.baseIndex s.1).val * 2^a + (tieTarget e).val) * 2^g +
        (bitWordFinEquiv g s.2).val) * 2^a + (tieSource e).val := by
  rw [halfSlot,numbered_val,sites_val]

private theorem src_eq (fit : S ≤ 2^w) (laneFit : 2^g < 2^w) (k : Fin t) (s : X.Base × BitWord g) :
    src P k (blocks X s) =
      (if (ties k).1 then q 1 else q 7) + idWord O fit (halfSlot X s (ties k)) := by
  have boundB : B ≤ S := by
    calc B ≤ B * (2^a * 2^a) := Nat.le_mul_of_pos_right _ (by positivity)
         _ = S := by ring
  have hval : (word (bits := w) (blocks X s).val).val =
      (X.baseIndex s.1).val * 2^g + (bitWordFinEquiv g s.2).val :=
    (Nat.mod_eq_of_lt ((blocks X s).isLt.trans_le (boundB.trans fit))).trans (blocks_val X s)
  have hr : (word (bits := w) (2^g)).val = 2^g := Nat.mod_eq_of_lt laneFit
  have hv : BinaryOp.div.eval (word (bits := w) (blocks X s).val) (word (2^g)) = word (X.baseIndex s.1).val := by
    apply Fin.ext
    change ((_ : W w).val / (_ : W w).val) % _ = _ % _
    rw [hval,hr,Nat.mul_comm (X.baseIndex s.1).val,Nat.mul_add_div (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (bitWordFinEquiv g s.2).isLt,Nat.add_zero]
  have hl : BinaryOp.mod.eval (word (bits := w) (blocks X s).val) (word (2^g)) = word (bitWordFinEquiv g s.2).val := by
    apply Fin.ext
    change ((_ : W w).val % (_ : W w).val) % _ = _ % _
    rw [hval,hr,Nat.mul_add_mod_of_lt (bitWordFinEquiv g s.2).isLt]
  change (if (ties k).1 then q 1 else q 7) + (((BinaryOp.div.eval _ (word (2^g)) * word (2^a) + word (tieTarget (ties k)).val) * word (2^g) +
    BinaryOp.mod.eval _ (word (2^g))) * word (2^a) + word (tieSource (ties k)).val) = _
  rw [hv,hl,mul_word,add_word,mul_word,add_word,mul_word,add_word,← source_key X s (ties k)]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt (idWord O fit (halfSlot X s (ties k))).isLt)

private theorem dst_eq (i : Fin B) (k : Fin t) : dst P k i = out + word (i.val*t+k.val) := by
  change out + (word i.val * word t + word k.val) = _
  rw [mul_word,add_word]

private theorem dst_val (room : out.val+B*t ≤ 2^w) (i : Fin B) (k : Fin t) :
    (dst P k i).val = out.val + i.val*t + k.val := by
  rw [dst_eq X ties q out i k,Fin.val_add]
  have h := pack_lt i.isLt k.isLt
  change (out.val + ((i.val*t+k.val) % (2^w))) % (2^w) = _
  rw [Nat.mod_eq_of_lt (by omega : i.val*t+k.val < 2^w),Nat.mod_eq_of_lt (by omega),Nat.add_assoc]

private theorem layout (fit : S ≤ 2^w) (laneFit : 2^g < 2^w)
    (room : out.val+B*t ≤ 2^w) (apart : Apart (t := t) X q out) : Layout P B := by
  constructor
  · intro k j i l he
    let s := (blocks X).symm i
    have hi : i = blocks X s := ((blocks X).apply_symm_apply i).symm
    have hsrc := src_eq X ties q out fit laneFit k s
    rw [← hi] at hsrc
    have hrange := dst_val X ties q out room l j
    let z := idWord O fit (halfSlot X s (ties k))
    have hz : z.val < S := (numbered O (halfSlot X s (ties k))).isLt
    have choose : (src P k i).val < out.val ∨ out.val+B*t ≤ (src P k i).val := by
      rw [hsrc]
      cases h : (ties k).1 with
      | false => exact apart 7 (.inr rfl) z hz
      | true => exact apart 1 (.inl rfl) z hz
    rw [he,hrange] at choose
    have := pack_lt l.isLt j.isLt
    omega
  · intro k j i l he
    have h := congrArg Fin.val he
    rw [dst_val X ties q out room i k,dst_val X ties q out room l j] at h
    have key : i.val*t+k.val = l.val*t+j.val := by omega
    have hkj : k=j := Fin.ext ((Nat.mul_add_mod_of_lt k.isLt).symm.trans
      ((congrArg (· % t) key).trans (Nat.mul_add_mod_of_lt j.isLt)))
    subst j
    exact ⟨rfl,Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt k.isLt) (Nat.add_right_cancel key))⟩

/-- Recover the exact tie width from the completed external segment pass. At an
incoming half-slot, its own destination identifier is the incoming-width key. -/
theorem read_demand (fit : S ≤ 2^w) (laneFit : 2^g < 2^w)
    (data : RefreshRAM.Input w) (dir : Directory (splitSlots X) O (splitWidths X) q data fit)
    (done : RefreshRAM.AtCursor q S data ref S)
    (inc : ∀ e : DyadicArc X.Base (BitWord g) a,
      (RefreshRAM.cell q ref 7 (idWord O fit (oldPortMatching (splitSlots X) (bitWordFinEquiv a) e))).val =
        (outgoingRecord (splitSlots X) (bitWordFinEquiv a) (splitWidths X) e).width)
    (k : Fin t) (s : X.Base × BitWord g) :
    (ref (src P k (blocks X s)).val).val =
      blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) s (ties k) := by
  rw [src_eq X ties q out fit laneFit k s]
  let e := halfSlot X s (ties k)
  let perm := oldPortMatching (splitSlots X) (bitWordFinEquiv a)
  change (ref ((if (ties k).1 then q 1 else q 7) + idWord O fit e).val).val =
    internalWidth perm (groupedWidths (bitWordFinEquiv a) (splitWidths X)) s (ties k)
  cases h : (ties k).1 with
  | true =>
    simp [h,internalWidth]
    exact (congrArg Fin.val (done.old (idWord O fit e) (numbered O e).isLt)).trans (dir.old e)
  | false =>
    have hr := inc (perm.symm e)
    change (RefreshRAM.cell q ref 7 (idWord O fit (perm (perm.symm e)))).val = _ at hr
    rw [Equiv.apply_symm_apply] at hr
    simp [h,internalWidth]
    exact hr

/-- Execute all fixed tie scans from the terminal segment directory. The
motif verifier reads exactly the graph's demand function at each row base.
The cost is three calls-plus-probes per pair of a block and a tie. -/
theorem demand_table (fit : S ≤ 2^w) (laneFit : 2^g < 2^w) (room : out.val+B*t ≤ 2^w)
    (apart : Apart (t := t) X q out)
    (data : RefreshRAM.Input w) (dir : Directory (splitSlots X) O (splitWidths X) q data fit)
    (done : RefreshRAM.AtCursor q S data ref S)
    (inc : ∀ e : DyadicArc X.Base (BitWord g) a,
      (RefreshRAM.cell q ref 7 (idWord O fit (oldPortMatching (splitSlots X) (bitWordFinEquiv a) e))).val =
        (outgoingRecord (splitSlots X) (bitWordFinEquiv a) (splitWidths X) e).width) :
    ∃ rs, Runs P B (List.finRange t) ref rs ∧
      (∀ s, DemandPreparation.demandAt ties (rowBase X t out s) (after ref (eventLog rs)) =
        blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) s) ∧
      (∀ addr, addr < out.val ∨ out.val+B*t ≤ addr → after ref (eventLog rs) addr = ref addr) ∧
      RAMBuckets.cost Report.probes rs = 3*B*t := by
  have lay := layout X ties q out fit laneFit room apart
  obtain ⟨rs,run,saved,cost⟩ := scans P ref lay (List.finRange t) ref (fun _ _ => False)
    ⟨fun _ _ h => h.elim, fun _ _ => rfl⟩
  refine ⟨rs,run,?_,?_,by simpa using cost⟩
  · intro s
    funext e
    obtain ⟨k,rfl⟩ := ties.surjective e
    have hrow := saved.rows k (blocks X s) (.inr (List.mem_finRange k))
    have val := (congrArg Fin.val hrow).trans (read_demand ref X ties q out fit laneFit data dir done inc k s)
    rw [dst_eq X ties q out (blocks X s) k] at val
    change ((after ref (eventLog rs)) ((out + word ((blocks X s).val*t)) +
      word (ties.symm (ties k)).val).val).val = _
    rw [Equiv.symm_apply_apply,add_assoc,add_word]
    exact val
  · intro addr outside
    apply saved.frame
    intro k i _
    rw [dst_val X ties q out room i k]
    have := pack_lt i.isLt k.isLt
    omega

end Graph

end CompressorRecords.PortRefresh.DemandScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshPrepare
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the external fields and internal demands of a refresh

The initial state is the shared six-column incidence directory. The three external passes
produce both ends of every segment. The fixed ordered ties then copy the appropriate
outgoing or incoming width into a contiguous demand record at each port block. No term
selection or payload assignment precedes this construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh RefreshRAM NewSlots

variable {a g bits t : ℕ} (X : State a (a+g)) (T : IncidenceDirectory bits)
  (q : Fin 8 → BurstRAM.Word bits) (out : BurstRAM.Word bits) (ties : Fin t ≃ Tie (2^a))

local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "V" => Fintype.card X.Base
local notation "B" => V * 2^g
local notation "N" => V * 2^a * 2^g
local notation "S" => N * 2^a

/-- From an existing incidence directory to all numerical inputs of the block term tests.
The same output memory also retains all external widths, endpoint offsets and bundle targets. -/
theorem prepare_demands (m : Memory bits) (rep : T.Represents X m) (lanes : BurstRAM.Word bits)
    (degree : (q 0).val = 2^a) (residual : lanes.val = 2^g) (regions : Regions q S)
    (dirLayout : BundleDirectory.Layout (directoryWords q lanes T.baseOut T.shift) (V*2^a) (2^g))
    (wireApart : RefreshGather.SourcesDisjoint (gatherWords q lanes T.width) S)
    (baseApart : baseOutsideGather X (IncidenceDirectory.baseOrder X) q T.baseOut T.shift)
    (widthRoom : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^bits)
    (demandRoom : out.val+B*t ≤ 2^bits) (apart : demandApart (t := t) X q out) :
    ∃ rs m', PrepareRun X T q out ties lanes regions.fits m m' rs ∧ SegmentFields X q regions.fits m' ∧
      (∀ s, DemandPreparation.demandAt ties (DemandScan.rowBase X t out s) m' =
        blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) s) ∧
      (∀ addr, outsideLevel q S addr → (addr < out.val ∨ out.val+B*t ≤ addr) → m' addr = m addr) ∧
      RAMBuckets.cost Report.probes rs = 6*N + 12*S + 3*B*t := by
  obtain ⟨rg,rd,re,extReports⟩ := IncidenceDirectory.Represents.external_execution X T m rep q lanes degree residual
    regions dirLayout wireApart baseApart widthRoom
  have ⟨_,_,_,cost,done,frame,totals,rows⟩ := extReports
  let ext := after (after (after m (eventLog rg)) (eventLog rd)) (eventLog re)
  let A := graphInput (bits := bits) (splitSlots X) O (splitWidths X)
  have T' : Directory (splitSlots X) O (splitWidths X) q A regions.fits :=
    graphInput_directory (splitSlots X) O (splitWidths X) q degree widthRoom
  have atEnd : AtCursor q S A ext S := done
  have extData : SegmentFields X q regions.fits ext := by
    refine ⟨fun b => ?_,totals,fun e => ?_⟩
    · exact (congrArg Fin.val (atEnd.target _ (bundleWord_live O q (fit := regions.fits) degree b))).trans (T'.target b)
    · exact ⟨(congrArg Fin.val (atEnd.old _ (numbered O e).isLt)).trans (T'.old e), rows e⟩
  have ap : DemandScan.Apart (t := t) X q out := fun c hc => apart c (by rcases hc with rfl | rfl <;> decide)
  obtain ⟨ds,runD,demand,frameD,costD⟩ := DemandScan.demand_table ext X ties q out regions.fits
    (residual ▸ lanes.isLt) demandRoom ap A T' atEnd (fun e => (rows e).2.2)
  let m' := after ext (eventLog ds)
  refine ⟨(rg ++ rd ++ re) ++ ds, m', ⟨rg,rd,re,ds,extReports,runD,rfl,rfl⟩,
    extData.transfer X q (fun c hc i hi => frameD _ (apart c hc i hi)), demand,
    fun addr he hd => (frameD addr hd).trans (frame addr he), ?_⟩
  exact (RAMBuckets.cost_append Report.probes _ _).trans (congrArg₂ (· + ·) cost costD)

end CompressorRecords.PortRefresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packed allocation of one degree-refresh level

Seven equal-capacity segment columns are followed by dense demands, strided terms,
selected expander supplies, the two fixed expander columns, and the next state's six
incidence columns. The one-past-the-end word count bounds the complete allocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Allocation

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry NewSlots

namespace Plan

variable (P : Plan)

theorem output_column (bits : ℕ) (c : Fin 6) :
    (P.output bits).column c = word (P.next+c.val*P.capacity) := by fin_cases c <;> rfl

end Plan

end CompressorRecords.PortRefresh.Allocation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshLevelRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online row planners for a complete degree refresh

The old base-vertex and residual-lane counts, allocation start, and three
input incidence pointers are expressions over the current level header. The
port degrees, motif strides, role order and expander are fixed for a block.
Every worker's stop cursor and public bank are computed in the planner
before dispatch, in the order used by the native refresh proofs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.LevelRecipe

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open SpectralGeometry PhaseRecipe NewSlots

variable (s : Shape) (I : Input)

variable {s} (tags : Tags) (hd : s.dH+1 ≤ s.degree)

variable {termPorts G : ℕ}
  (E : RegularArcGraph (Fin s.ports) s.dH) (tieOrder : Fin s.ties ≃ Tie s.ports)
  (termBank : (Fin 4 → Expr) → Fin termPorts → Expr)

variable {w g : ℕ} (C : Context w)

variable (X : State s.a (s.a+g)) (start : ℕ) (old : IncidenceDirectory w)
local notation "P" => Allocation.plan X s.a₀ s.dH s.ties s.stride start

private theorem eval_lit (n : ℕ) : C.eval (.lit n) = word n := rfl
private theorem eval_add (x y : Expr) : C.eval (x.add y) = C.eval x + C.eval y := rfl
private theorem eval_mul (x y : Expr) : C.eval (x.mul y) = C.eval x * C.eval y := rfl
private theorem word_add (x y : ℕ) : word x + word y = word (bits := w) (x+y) :=
  Fin.ext (Nat.add_mod x y _).symm
private theorem word_mul (x y : ℕ) : word x * word y = word (bits := w) (x*y) :=
  Fin.ext (Nat.mul_mod x y _).symm

theorem addresses (h : Describes I C X start old) : Addresses (s := s) I C P := by
  have hs : C.eval (sites s I) = word (P).sites := by
    simp only [sites,eval_mul,eval_lit,h.vertices_eq,h.lanes_eq,word_mul]; rfl
  have hb : C.eval (blocks I) = word (P).blocks := by
    simp only [blocks,eval_mul,h.vertices_eq,h.lanes_eq,word_mul]; rfl
  have seg : C.eval (segments s I) = word (P).segments := by
    simp only [segments,eval_mul,hs,eval_lit,word_mul]; rfl
  have cap : C.eval (capacity s I) = word (P).capacity := by
    simp only [capacity,eval_mul,hs,eval_lit,word_mul]; rfl
  have dem : C.eval (demandStart s I) = word (P).demand := by
    simp only [demandStart,eval_add,eval_mul,h.start_eq,eval_lit,seg,word_mul,word_add]; rfl
  have trm : C.eval (termStart s I) = word (P).term := by
    simp only [termStart,eval_add,eval_mul,dem,hb,eval_lit,word_mul,word_add]; rfl
  have sup : C.eval (supplyStart s I) = word (P).supply := by
    simp only [supplyStart,eval_add,eval_mul,trm,hb,eval_lit,word_mul,word_add]; rfl
  have tgt : C.eval (targetPort s I) = word (P).targetPort := by
    simp only [targetPort,eval_add,eval_mul,sup,hs,eval_lit,word_mul,word_add]; rfl
  have rev : C.eval (reverseSlot s I) = word (P).reverseSlot := by
    simp only [reverseSlot,eval_add,eval_mul,tgt,eval_lit,word_mul,word_add]; rfl
  have nxt : C.eval (outputStart s I) = word (P).next := by
    simp only [outputStart,eval_add,eval_mul,rev,eval_lit,word_mul,word_add]; rfl
  have stop : C.eval (allocationStop s I) = word (P).stop := by
    simp only [allocationStop,eval_add,eval_mul,nxt,eval_lit,cap,word_mul,word_add]; rfl
  refine ⟨hs,hb,seg,cap,dem,trm,sup,tgt,rev,nxt,stop,fun i => ?_,fun i => ?_⟩
  · by_cases hi : i=0 <;> simp only [scratch,Allocation.Plan.scratch,hi,↓reduceIte,eval_add,eval_mul,
      eval_lit,h.start_eq,seg,word_mul,word_add] <;> rfl
  · rw [Allocation.Plan.output_column]
    simp only [column,eval_add,eval_mul,nxt,eval_lit,cap,word_mul,word_add]

theorem counters (h : Describes I C X start old) (j : Stage s) :
    C.eval j.initial = word j.first ∧ C.eval (j.stop I) = word (j.limit X start) := by
  have ha := addresses I C X start old h
  cases j with
  | supply => exact ⟨rfl,by simp only [Stage.stop,Stage.limit,eval_mul,ha.sites_eq,eval_lit,word_mul]⟩
  | base => exact ⟨rfl,by simp only [Stage.stop,Stage.limit,eval_mul,eval_lit,h.vertices_eq,word_mul]⟩
  | gather | offsets => exact ⟨rfl,ha.segments_eq⟩
  | bundles | slot _ => exact ⟨rfl,ha.sites_eq⟩
  | demand _ | term => exact ⟨rfl,ha.blocks_eq⟩
  | rom _ => exact ⟨rfl,rfl⟩

theorem termHeads_eq (h : Describes I C X start old) :
    (fun i => C.eval (termHeads s I i)) = ![word (P).demand,word s.ties,word (P).term,word s.stride] := by
  have ha := addresses I C X start old h
  funext i
  fin_cases i <;> first | exact ha.demand_eq | exact ha.term_eq | rfl

variable (termWords : (Fin 4 → W w) → Fin termPorts → W w)

theorem banks (h : Describes I C X start old)
    (ht : (fun i => C.eval (termBank (termHeads s I) i)) = termWords (fun i => C.eval (termHeads s I i)))
    (j : Stage s) (i : Fin (j.arity termPorts)) :
    C.eval (j.bank I hd E tieOrder termBank i) = j.nativeBank hd E tieOrder X start old termWords i := by
  have ha := addresses I C X start old h
  cases j with
  | gather =>
    fin_cases i <;> first | exact ha.scratch_eq 0 | exact ha.scratch_eq 1 | exact h.lanes_eq | exact h.oldWidth_eq
  | bundles =>
    fin_cases i <;> first
      | exact ha.scratch_eq 2 | exact ha.scratch_eq 3 | exact ha.scratch_eq 4
      | exact h.lanes_eq | exact h.oldOut_eq | exact h.oldShift_eq | rfl
  | offsets => exact ha.scratch_eq i
  | demand k =>
    have choice :
        C.eval (if (tieOrder k).1 then scratch s I 1 else scratch s I 7) =
          (if (tieOrder k).1 then (P).scratch w 1 else (P).scratch w 7) := by
      cases (tieOrder k).1 <;> first | exact ha.scratch_eq 1 | exact ha.scratch_eq 7
    fin_cases i <;> first | exact h.lanes_eq | exact choice | exact ha.demand_eq | rfl
  | term => exact (congrFun ht i).trans (congrFun (congrArg termWords (termHeads_eq I C X start old h)) i)
  | supply =>
    fin_cases i <;> first | exact h.lanes_eq | exact ha.term_eq | exact ha.supply_eq | rfl
  | rom _ =>
    fin_cases i <;> first | exact ha.target_eq | exact ha.reverse_eq | rfl
  | slot k =>
    fin_cases i <;> first
      | exact h.lanes_eq | exact ha.target_eq | exact ha.reverse_eq | exact ha.supply_eq
      | exact ha.scratch_eq 2 | exact ha.scratch_eq 4 | exact ha.column_eq _ | rfl
  | base => fin_cases i <;> first | exact h.lanes_eq | exact ha.column_eq _ | rfl

include hd in
/-- Every stop cursor fits whenever the complete level allocation fits. The
proof includes the last expander ROM cursor and the lane-zero base pass. -/
theorem limit_fits (allocated : (P).stop ≤ 2^w) (j : Stage s) : j.limit X start < 2^w := by
  have capPos : 0 < (P).capacity := by
    change 0 < Fintype.card X.Base * 2^s.a * 2^g * 2^s.a₀
    positivity
  have capLt : (P).capacity < 2^w := by change (P).next+6*(P).capacity ≤ _ at allocated; omega
  have segLt : (P).segments < 2^w := by
    dsimp only [Allocation.Plan.stop,Allocation.Plan.next,Allocation.Plan.reverseSlot,
      Allocation.Plan.targetPort,Allocation.Plan.supply,Allocation.Plan.term,Allocation.Plan.demand] at allocated
    omega
  have siteLe : (P).sites ≤ (P).capacity := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have blockLe : (P).blocks ≤ (P).sites := by
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have supplyLe : (P).sites * s.dH ≤ (P).capacity := Nat.mul_le_mul_left _ (by omega : s.dH ≤ s.degree)
  have portLe : s.ports ≤ (P).sites := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos g))
  cases j with
  | gather | offsets => exact segLt
  | bundles | slot _ => exact siteLe.trans_lt capLt
  | demand _ | term => exact (blockLe.trans siteLe).trans_lt capLt
  | supply => exact supplyLe.trans_lt capLt
  | rom i =>
    exact ((Nat.succ_le_of_lt i.isLt).trans (Nat.mul_le_mul_right _ portLe)).trans_lt (supplyLe.trans_lt capLt)
  | base =>
    exact (Nat.mul_le_mul_right s.degree
      (Nat.le_mul_of_pos_right (Fintype.card X.Base * s.ports) (Nat.two_pow_pos g))).trans_lt capLt

open MotifConversion

variable {k : Type*} [_root_.Field k] {K K' : ℝ} (hdH : 0 < s.dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) s.degree K K')

/-- The occurrence-indexed registry may assign the tag after enumerating the
stages. Its public operands still agree pointwise with the native proof for
the fused motif worker or the selected deterministic worker. -/
theorem motif_workerBank_eq (h : Describes I C X start old) (j : Stage s) :
    let term := TermWorker.motifPass F tieOrder (s.ports*s.dH)
    let terms := TermWorker.motifExprs F tieOrder finProdFinEquiv.symm
    ∀ i : Fin (j.worker hd term).params, C.eval (j.workerBank I hd E tieOrder term terms i) =
      j.nativeBank hd E tieOrder X start old (TermWorker.motifData F tieOrder finProdFinEquiv.symm w)
        (Fin.cast (j.worker_params hd term) i) := by
  intro term terms i
  exact banks I hd E tieOrder terms C X start old _ h
    (TermWorker.eval_motifExprs F tieOrder finProdFinEquiv.symm (termHeads s I) C.pub C.state C.memory) j _

end CompressorRecords.PortRefresh.LevelRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockGroups
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Windows for source runs in the online descriptor script

Each native source trace occupies a contiguous range in the fixed block.
The windows identify the worker for each visit and its ordinal among all
the heterogeneous substeps. They can be applied to the source packets
without numbering the repeated instances of the same instruction table by hand.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.BlockGroups

open PhaseRecipe BlockPlanner Compression

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

theorem refresh_offset (j : Fin 7) :
    (refresh B j).before.length = ((List.finRange S.steps).flatMap (BlockProgram.shrink B)).length+
      ((refreshParts B).take j.val).flatten.length := List.length_append ..

end CompressorRecords.BlockGroups

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Read and write addresses of the compressor's header visits

All reads of the initial scalar publisher come from the immutable cursor
bank in level zero. The relabel and successor workers read the old header.
The head publisher reads the new level's dimensions and level zero's
capacity. Their report logs can therefore be replayed on memories agreeing
from the first level header onwards.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockHeaderFootprint

open BurstRAM Compression PhaseRecipe DescriptorSpace BlockHeaderRun SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.Scalars (fields)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorSpace.Scalars (nextVertices)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorHeads (loadAt)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorHeads (rowCount)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorHeads (capacity)
open _root_.OAI.Computability.VPVNP.CompressorRecords.DescriptorHeads (firstColumn)

variable {w a b c : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
  {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

private theorem room (L : Layout) (i : Fin L.levels) (fit : endAddress L < 2^w) :
    levelStart L i+levelHeaderWords L < 2^w := by
  have h := level_room L fit i
  have eqn : levelStart L (i.val+1) = levelStart L i + levelWords L := by
    simp [levelStart,Nat.succ_mul,Nat.add_assoc]
  rw [eqn] at h
  unfold levelWords at h
  omega

private theorem data_cell (L : Layout) (i : Fin L.levels) (fit : endAddress L < 2^w)
    {j : ℕ} (hj : j < levelHeaderWords L) : Data L (header w L i + (j : Word w)).val := by
  have h := room L i fit
  change levelStart L 0 ≤ (((levelStart L i : ℕ) : Word w)+(j : Word w)).val
  rw [← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  exact (levelStart_mono L (Nat.zero_le i.val)).trans (Nat.le_add_right ..)

private theorem header_from (L : Layout) (base : Word w) (pub : Fin 5 → Word w) (m : Memory w)
    (j : ℕ) (h : Data L (base+(j : Word w)).val) : (Expr.header j).ReadsFrom (Data L) pub base m :=
  ⟨⟨trivial,trivial⟩,h⟩

private theorem fields_from (p : Scalars.Pass a b) (x y z : Expr) (data : ℕ → Prop)
    (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (hx : x.ReadsFrom data pub s m) (hy : y.ReadsFrom data pub s m) (hz : z.ReadsFrom data pub s m)
    (j : Fin 6) : (fields p x y z j).ReadsFrom data pub s m := by
  fin_cases j <;> simp [fields,Expr.div,Expr.ReadsFrom,hx,hy,hz]

private theorem scalar_writes (L : Layout) (i : Fin L.levels) (fit : endAddress L < 2^w)
    (six : 6 ≤ L.shape.scalarFields) (src : Word w) (m : Memory w) (row : FormulaRow 3)
    (dest : row.dest = .publicWord 0) :
    Writes (Data L) (scalarReport row src (header w L i) m).events := by
  apply row.report_writes
  intro j
  rw [dest]
  change Data L (header w L i+(j.val : Word w)).val
  exact data_cell L i fit (by have := j.isLt; unfold levelHeaderWords; omega)

theorem advance_scalar (L : Layout) (i j : Fin L.levels) (six : 6 ≤ L.shape.scalarFields)
    (fit : endAddress L < 2^w) (p : Scalars.Pass a b) (q : Scalars.Pass b c) (m : Memory w) :
    let es := (scalarReport (Scalars.advanceRow p q) (header w L i) (header w L j) m).events
    Reads (Data L) es ∧ Writes (Data L) es := by
  let pub := scalarPorts (header w L j)
  let src := header w L i
  have load (x : ℕ) (hx : x < 6) : (Expr.header x).ReadsFrom (Data L) pub src m :=
    header_from L src pub m x (data_cell L i fit (by unfold levelHeaderWords; omega))
  have count : (nextVertices p).ReadsFrom (Data L) pub src m := by
    cases p with
    | shrink => exact ⟨load 0 (by decide),trivial⟩
    | refresh => exact ⟨load 0 (by decide),load 1 (by decide)⟩
    | terminal => exact load 0 (by decide)
  constructor
  · apply (Scalars.advanceRow p q).report_reads
    · trivial
    · exact fields_from q _ _ _ _ pub src m count (load 4 (by decide)) (load 3 (by decide))
  · exact scalar_writes L j fit six src m _ rfl

theorem heads (L : Layout) (i : Fin L.levels) (six : 6 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w)
    (m : Memory w) : Reads (Data L) (headReport L i m).events ∧ Writes (Data L) (headReport L i m).events := by
  let z : Fin L.levels := ⟨0, by have := i.isLt; omega⟩
  let pub := headPorts (header w L i) (header w L 0)
  have old (j : ℕ) (hj : j < 3) : (loadAt 0 j).ReadsFrom (Data L) pub 0 m :=
    ⟨⟨trivial,trivial⟩,data_cell L i fit (by unfold levelHeaderWords; omega)⟩
  have first (j : ℕ) (hj : j < 3) : (loadAt 1 j).ReadsFrom (Data L) pub 0 m :=
    ⟨⟨trivial,trivial⟩,data_cell L z fit (by unfold levelHeaderWords; omega)⟩
  have nr : rowCount.ReadsFrom (Data L) pub 0 m := ⟨⟨old 0 (by decide),old 2 (by decide)⟩,old 1 (by decide)⟩
  have nc : (capacity L.shape).ReadsFrom (Data L) pub 0 m := ⟨⟨first 0 (by decide),first 2 (by decide)⟩,trivial⟩
  have col : (firstColumn L.shape).ReadsFrom (Data L) pub 0 m := ⟨trivial,trivial⟩
  constructor
  · apply (DescriptorHeads.publisher L.shape).report_reads
    · exact ⟨trivial,trivial⟩
    · intro j
      change (if j.val < 6 then _ else _ : Expr).ReadsFrom (Data L) pub 0 m
      by_cases hj : j.val < 6
      · rw [ite_eq_left hj]; exact ⟨col,⟨trivial,nr⟩⟩
      · rw [ite_eq_right hj]; exact ⟨⟨col,⟨trivial,nc⟩⟩,⟨trivial,⟨nc,trivial⟩⟩⟩
  · apply (DescriptorHeads.publisher L.shape).report_writes
    intro j
    change Data L (header w L i+(L.shape.scalarFields : Word w)+(j.val : Word w)).val
    rw [show header w L i+(L.shape.scalarFields : Word w)+(j.val : Word w) =
      header w L i+((L.shape.scalarFields+j.val : ℕ) : Word w) by simp [add_assoc]]
    exact data_cell L i fit (by unfold levelHeaderWords; have := j.isLt; omega)

end CompressorRecords.BlockHeaderFootprint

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
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BlockMetadata.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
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

theorem singleton {L : Layout} {v : BlockPlanner.Visit} {pub : Fin 5 → Word w} {s : Word w}
    {m : Memory w} {r : Report w} {fuel : ℕ} (positive : 0 < fuel)
    (run : rawCall v pub s m fuel = some r)
    (step : v.initial.eval pub s m < v.stop.eval pub s m)
    (ret : r.result = some (v.stop.eval pub s m))
    (rd : Reads (levelStart L 0 ≤ ·) r.events) (wr : Writes (levelStart L 0 ≤ ·) r.events) :
    Run L pub s v m [r] fuel [[]] := by
  refine ⟨positive,?_,.next step ret (.done le_rfl),?_,?_⟩
  · dsimp only
    rw [runSegment]
    change (match rawCall v pub s m fuel with
      | none => none
      | some rep => (some ([] : List (Report w))).map (rep :: ·)) = _
    rw [run]; rfl
  · simpa only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil] using rd
  · simpa only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil] using wr

private theorem succ_active (src : Word w) (fit : src.val+1 < 2^w) : src < src+1 := by
  have hi : 1 < 2^w := by omega
  apply Fin.lt_def.mpr
  change src.val < (src.val + (1 % 2^w)) % 2^w
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt fit]
  omega

theorem formula (L : Layout) (row : FormulaRow 3) (source dest : PhaseRecipe.Expr)
    (pub : Fin 5 → Word w) (s src dst : Word w) (m : Memory w)
    (he : source.eval pub s m = src) (fit : src.val+1 < 2^w)
    (run : rawCall (BlockHeaderPlan.formula row source dest) pub s m (row.recipe.code.length+1) =
      some (scalarReport row src dst m))
    (read : Reads (levelStart L 0 ≤ ·) (scalarReport row src dst m).events)
    (write : Writes (levelStart L 0 ≤ ·) (scalarReport row src dst m).events) :
    Run L pub s (BlockHeaderPlan.formula row source dest) m [scalarReport row src dst m]
      (row.recipe.code.length+1) [[]] := by
  apply singleton (Nat.succ_pos _) run _ _ read write
  · change source.eval pub s m < source.eval pub s m + ((1 : ℕ) : Word w)
    rw [he,Nat.cast_one]; exact succ_active src fit
  · change some (src+1) = some (source.eval pub s m + ((1 : ℕ) : Word w))
    rw [he,Nat.cast_one]

theorem heads {L : Layout} {i : Fin L.levels} (six : 6 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w)
    (dest : PhaseRecipe.Expr) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)
    (run : rawCall (BlockHeaderPlan.heads L.shape dest) pub s m ((DescriptorHeads.publisher L.shape).recipe.code.length+1)
      = some (headReport L i m)) :
    Run L pub s (BlockHeaderPlan.heads L.shape dest) m [headReport L i m]
      ((DescriptorHeads.publisher L.shape).recipe.code.length+1) [[]] := by
  obtain ⟨rd,wr⟩ := BlockHeaderFootprint.heads L i six fit m
  have headRoom := DescriptorSpace.level_room L fit i
  have two : 1 < 2^w := by
    unfold levelStart levelsBase directoryBase plannerTag frameBase at headRoom
    omega
  apply singleton (Nat.succ_pos _) run _ _ rd wr
  · change 0 % 2^w < 1 % 2^w
    rw [Nat.zero_mod,Nat.mod_eq_of_lt two]; decide
  · change some ((0 : Word w)+1) = some ((1 : ℕ) : Word w)
    simp

open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (fit_fields)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (header_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (address_val)

open Compression LevelFields

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates} {R : Type*}
  [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

theorem substep (v : SelectedLevel B f hf) {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    {m : Memory w} (run : Substep v L i j six m) (fit : endAddress L < 2^w)
    (first step : ℕ) (old : first+step = i.val) (new : first+(step+1) = j.val)
    (pub : Fin 5 → Word w) (s : Word w) (entry : Entry L first pub s m)
    (head : BlockHeaderPlan.firstHeader.eval pub s m = header w L 0)
    (pitch : (pub 1-1).val < levelStart L i) (count : (pub 3).val < levelStart L i) :
    let ls := BlockHeaderPlan.substep L.shape step (Scalars.ofOrigin v.origin)
    let src := header w L i
    let dst := header w L j
    let mid := inputMemory v L i m
    let next := outputMemory v L i j m
    Run L pub s (ls[0]'(by simp [ls])) m [scalarReport (inputRow v) src src m] ((inputRow v).recipe.code.length+1) [[]] ∧
      Run L pub s (ls[1]'(by simp [ls])) mid [scalarReport (outputRow v) src dst mid] ((outputRow v).recipe.code.length+1) [[]] ∧
      Run L pub s (ls[2]'(by simp [ls])) next [headReport L j next] ((DescriptorHeads.publisher L.shape).recipe.code.length+1) [[]] := by
  obtain ⟨r₁,r₂,r₃⟩ := run.visits v first step old new pub s entry head pitch count
  let mid := inputMemory v L i m
  have e₁ : Entry L first pub s mid :=
    ⟨entry.pointer,(run.relabel.2.2.2.2.1 _ (.inl pitch)).trans entry.pitch⟩
  have src : ∀ {mem : Memory w}, Entry L first pub s mem → (atLevel step).eval pub s mem = header w L i :=
    fun e ↦ old ▸ eval_atLevel e step
  have room : (header w L i).val+1 < 2^w := by
    rw [header_val L i fit]
    have := fit_fields L i fit
    omega
  obtain ⟨rd₁,wr₁⟩ := BlockHeaderFootprint.advance_scalar L i i six fit (.terminal v.inputExponent)
    (Scalars.ofOrigin v.origin) m
  obtain ⟨rd₂,wr₂⟩ := BlockHeaderFootprint.advance_scalar L i j six fit (Scalars.ofOrigin v.origin)
    (.terminal v.outputExponent) mid
  exact ⟨formula L _ _ _ pub s _ _ m (src entry) room r₁ rd₁ wr₁,
    formula L _ _ _ pub s _ _ mid (src e₁) room r₂ rd₂ wr₂,heads (i := j) six fit _ pub s _ r₃⟩

end CompressorRecords.HeaderPacket

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native construction of a complete degree-refresh level

The sole data input is a represented old incidence directory. On each legal branch, the
program prepares both segment endpoints, reads the block demands, chooses admitted terms,
installs their supply widths and builds the next six incidence columns. All arrays use
the packed allocation, with a single end-address bound. The same final memory retains the
individual demands, selected grid rows, repetition counts and payload coordinates used by
the local history tests.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Build

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry MotifConversion
open NewSlots RefreshRAM Allocation

variable {bits a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (T : IncidenceDirectory bits) (start stride : ℕ)

local notation "N" => Fintype.card X.Base * 2^a * 2^g
local notation "S" => N*2^a

private theorem append_memory (m : Memory bits) (x y : List (Report bits)) :
    after m (eventLog (x++y)) = after (after m (eventLog x)) (eventLog y) := by
  change List.foldl BurstRAM.update m ((x++y).flatMap Report.events) = _
  rw [List.flatMap_append,List.foldl_append]; rfl

private theorem prepare_memory {q : Fin 8 → W bits} {base lanes : W bits} {fit : S ≤ 2^bits}
    {m m' : Memory bits} {rs : List (Report bits)} (run : PrepareRun X T q base ties lanes fit m m' rs) :
    m' = after m (eventLog rs) := by
  rcases run with ⟨rg,rd,re,ds,_,_,rfl,rfl⟩
  simp only [append_memory]

end CompressorRecords.PortRefresh.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshResult
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correctness of all native degree-refresh branches

Determinism transfers the verified memory contents and resource bound to every complete
execution. Starting from the old incidence directory, an arbitrary family of block tapes
passes the physical preparation and term checks exactly when it encodes a unique admitted
branch that extends to a complete native refresh.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Build

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open MotifConversion NewSlots RefreshRAM Allocation

variable {bits a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (choice : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (T : IncidenceDirectory bits) (start stride : ℕ)

/-- Each bundle contains one old width for every port, even when several widths vanish. -/
theorem bundle_total_le_max (b : (X.Base × BitWord g) × Fin (2^a)) :
    (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) ≤ 2^a*X.maxWireWidth := by
  calc
    _ ≤ ∑ _j : Fin (2^a), X.maxWireWidth := Finset.sum_le_sum fun _ _ => X.width_le_maxWireWidth _
    _ = _ := by simp

end CompressorRecords.PortRefresh.Build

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
theorem Current.publish {L : Layout} {n : ℕ} (v : SelectedLevel B f hf) (old new : Fin L.levels)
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

section
-- module Solutions.OAIQ684.VPVNP_CompressorDeterministicGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing a deterministic group of source packets

The scheduled interval uses the public pointer bank and starts in the
calendar state. Its private-clock reports come from the native scheduler.
They include the control calls surrounding each packet. At the return
boundary the live memory agrees with the source on every data address.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ScheduledTrace

open BurstRAM BlockPlanner DescriptorSpace Schedule SourceTransport
open scoped Fin.CommRing

variable {w small cap ordinal total : ℕ} {A : Script} {L : Layout}
    {pub : Fin 11 → Word w} {m raw : Memory w} {ps : List (SourceOnline.Packet A w)}

/-- A deterministic flattened tape witnesses determinism of each source visit. -/
theorem packet_quiet_of_flat {n : ℕ}
    (empty : ps.flatMap (fun p => p.stage.choices) = List.replicate n [])
    (p : SourceOnline.Packet A w) (hp : p ∈ ps) :
    p.stage.choices = List.replicate p.stage.choices.length [] := by
  apply List.eq_replicate_length.mpr
  intro b hb
  have mem : b ∈ ps.flatMap (fun p => p.stage.choices) := List.mem_flatMap.mpr ⟨p,hp,hb⟩
  rw [empty] at mem
  exact (List.mem_replicate.mp mem).2

end CompressorRecords.ScheduledTrace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorHeaderOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Planner reads for the initial and substep header visits

The first-header formula reads the row count. Level offsets read the pitch.
Only the cursor planner loads additional words, namely its six scalar inputs
in the permanent first-level frame. These facts apply to each reference
memory at which the corresponding visit is prepared.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.HeaderOperands

open BurstRAM PhaseRecipe BlockPlanner BlockHeaderRun DescriptorSpace
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (fit_fields)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (address_val)

variable {w : ℕ} (D : ℕ → Prop) (pub : Fin 5 → Word w) (s : Word w) (m : Memory w)

private theorem first (rows : D (pub 3).val) : BlockHeaderPlan.firstHeader.ReadsFrom D pub s m :=
  ⟨trivial,⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial,rows⟩⟩

private theorem atLevel (pitch : D (pub 1-1).val) (i : ℕ) : (LevelFields.atLevel i).ReadsFrom D pub s m :=
  ⟨trivial,trivial,⟨trivial,trivial⟩,pitch⟩

private theorem formula {g : ℕ} (r : FormulaRow g) (src dest : Expr) (hs : src.ReadsFrom D pub s m)
    (hd : dest.ReadsFrom D pub s m) : Supported D pub s m (BlockHeaderPlan.formula r src dest) := by
  refine ⟨hs,⟨hs,trivial⟩,?_⟩
  intro i
  fin_cases i <;> first | exact hd | trivial

private theorem heads (F : Shape) (dest : Expr) (hd : dest.ReadsFrom D pub s m)
    (rows : D (pub 3).val) : Supported D pub s m (BlockHeaderPlan.heads F dest) := by
  refine ⟨trivial,trivial,?_⟩
  intro i
  fin_cases i <;> first | exact hd | exact first D pub s m rows | trivial

/-- At any substep the two scalar publishers need only the runtime pitch.
The pointer publisher also reads the row count to locate the first level. -/
theorem substep (F : Shape) {a b : ℕ} (step : ℕ) (p : Scalars.Pass a b) (rows : D (pub 3).val)
    (pitch : D (pub 1-1).val) (v : Visit) (hv : v ∈ BlockHeaderPlan.substep F step p) :
    Supported D pub s m v := by
  rcases List.mem_cons.mp hv with rfl|hv
  · exact formula D pub s m _ _ _ (atLevel D pub s m pitch step) (atLevel D pub s m pitch step)
  rcases List.mem_cons.mp hv with rfl|hv
  · exact formula D pub s m _ _ _ (atLevel D pub s m pitch step) (atLevel D pub s m pitch (step+1))
  obtain rfl := List.mem_singleton.mp hv
  exact heads D pub s m _ _ (atLevel D pub s m pitch (step+1)) rows

end CompressorRecords.HeaderOperands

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
-- module Solutions.OAIQ684.VPVNP_CompressorSourceScanned
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Using ordinal scan certificates in online source packets

An ordinal trace gives the scheduler's strict cursor test until the exclusive
stop and its closed test at the stop. Each source scan's access intervals are
included in the persistent level region. A single instruction cap can account
for every finite recipe and the frame overhead of every worker in the script.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM SourceTransport BlockPlanner DescriptorSpace Schedule
open scoped Fin.CommRing

namespace SourceOnline

variable {w : ℕ} {A : Script} {L : Layout} {cap first N : ℕ}
variable {p : SourceWalk.Packet (SourceOnline.Visit A w) w}
local notation "dispatch" => Online.N A.size A.size

theorem scanCap_clocks (maxFuel : ℕ) (hp : p.stage.fuel ≤ maxFuel) (hc : scanCap A maxFuel ≤ cap) :
    (A.plan.recipes p.stage.phase).2.code.length+1+2*dispatch+5 ≤ cap ∧
    p.stage.fuel+3+4*((A.catalog p.stage.phase).params+1)+2*dispatch+5 ≤ cap := by
  have hr := Finset.le_sup (f := fun i ↦ (A.plan.recipes i).2.code.length+1+2*dispatch+5)
    (Finset.mem_univ p.stage.phase)
  have ar := params_le_arity A.catalog p.stage.phase
  exact ⟨hr.trans ((le_max_left _ _).trans hc),
    (show p.stage.fuel+3+4*((A.catalog p.stage.phase).params+1)+2*dispatch+5 ≤
      maxFuel+3+4*(Schedule.arity A.catalog+1)+2*dispatch+5 by omega).trans ((le_max_right _ _).trans hc)⟩

end SourceOnline
end CompressorRecords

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

variable {k : Type*} [_root_.Field k] {S : Compression.BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t step offset : ℕ) (rhs : Fin N → Expr)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock prog * t
local notation "head" => levelStart L (first+step)

theorem level_room (ltBlock : t < blocks) (substep : step ≤ S.steps) (fit : endAddress L < 2^w) :
    head+66 ≤ 2^w := by
  have idx : first+step < (L).levels := by
    have hb := Nat.mul_le_mul_left (S.steps+1) ltBlock
    change (S.steps+1)*t+step < 1+(S.steps+1)*blocks
    rw [Nat.mul_succ] at hb
    omega
  have h := DescriptorSpace.level_room L fit ⟨first+step,idx⟩
  change levelStart L (first+step+1) < 2^w at h
  have nh : levelHeaderWords L = 66 := rfl
  simp only [levelStart,Nat.succ_mul,levelWords,nh] at *
  omega

end CompressorRecords.PublishedHeads

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScheduledGreedyRates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshHeaderGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The three live refresh header publications

The current graph's terminal header becomes the input header of the refresh.
The following two native reports publish the successor dimensions and the
successor's canonical incidence and scratch pointers.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshHeaders

open BurstRAM Compression BlockPlanner DescriptorSpace BlockHeaderRun Schedule SourceOnline
open PortRefresh.TraversalHeaders
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
variable (f : B.Entry → R) (hf : B.IsSolution f) {w g : ℕ} (base : Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent + g))
variable (c : Compression.Refresh.DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh) (sel : List Bool)

local notation "v" => RefreshPlacement.selectedLevel B f hf X c sel
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Schedule.Ports.data pt
local notation "fl" => Script.levelsPerBlock scr * t
local notation "st" => (levelStart L fl : Word w)
local notation "oldIdx" => fl + S.steps
local notation "newIdx" => fl + (S.steps + 1)
local notation "role" => Scalars.Pass.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent
local notation "bound" => ScheduledRates.headerCap (BlockProgram.geometry B) role
local notation "ls" => BlockHeaderPlan.substep (BlockProgram.geometry B) S.steps role
local notation "win" => window B
local notation "fitSix" => (by change 6 ≤ 54; decide)

set_option maxHeartbeats 700000 in
-- The three publisher port banks use the scalar types of the selected refresh.
private theorem header_walk (old new : Fin (L).levels) (hOld : oldIdx = old.val)
    (hNew : newIdx = new.val)
    (m : Memory w) (run : Substep v L old new fitSix m) (fit : endAddress L < 2 ^ w)
    (entry : LevelFields.Entry L fl pub st m) (head : BlockHeaderPlan.firstHeader.eval pub st m =
      header w L 0)
    (pitch : (pub 1 - 1).val < levelStart L old) (count : (pub 3).val < levelStart L old) :
    SourceWalk (Window.Raw (A := scr) L base t bound) ls m (reports v L old new m) ∧
      branchPaths (reports v L old new m) = [[],[],[]] := by
  let mid := inputMemory v L old m
  let next := outputMemory v L old new m
  let r₀ := scalarReport (inputRow v) (header w L old) (header w L old) m
  let r₁ := scalarReport (outputRow v) (header w L old) (header w L new) mid
  let r₂ := headReport L new next
  let q := ls
  have qlen : q.length = 3 := rfl
  have hq₀ : 0 < q.length := by omega
  have hq₁ : 1 < q.length := by omega
  have hq₂ : 2 < q.length := by omega
  obtain ⟨h₀,h₁,h₂⟩ := HeaderPacket.substep v run fit fl S.steps hOld hNew pub st entry head pitch
    count
  have support (mem : Memory w) (j : Fin q.length) :
      HeaderOperands.Supported (Window.operandRegion scr L base) pub st mem q[j.val] :=
    HeaderOperands.substep _ _ _ _ _ _ _ (.inl rfl) (.inr (.inl rfl)) _ (List.getElem_mem ..)
  have c₀ : (inputRow v).recipe.code.length + 1 ≤ bound := le_max_left ..
  have c₁ : (outputRow v).recipe.code.length + 1 ≤ bound := (le_max_left ..).trans (le_max_right ..)
  have c₂ : (DescriptorHeads.publisher (L).shape).recipe.code.length + 1 ≤ bound :=
    (le_max_right ..).trans (le_max_right ..)
  constructor
  · change SourceWalk _ [q[0]'hq₀,q[1]'hq₁,q[2]'hq₂] m ([r₀] ++ ([r₁]++[r₂]))
    refine SourceWalk.next (rs := [r₀]) ⟨_,_,c₀,h₀,support m ⟨0,hq₀⟩⟩ ?_
    simp only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    refine SourceWalk.next (rs := [r₁]) ⟨_,_,c₁,h₁,support mid ⟨1,hq₁⟩⟩ ?_
    simp only [eventLog,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact SourceWalk.singleton ⟨_,_,c₂,h₂,support next ⟨2,hq₂⟩⟩
  · have a := ((runSegment_iff ..).mp h₀.execute).2.2
    have b := ((runSegment_iff ..).mp h₁.execute).2.2
    have d := ((runSegment_iff ..).mp h₂.execute).2.2
    exact congrArg₂ (· ++ ·) a (congrArg₂ (· ++ ·) b d)

set_option maxHeartbeats 800000 in
-- Publishing the header in the global script identifies both packed incidence directories.
/-- Native group zero of the installed refresh, including the post-memory
used by the input graph, the incidence copies and the DFS placement rows. -/
theorem install (m : Memory w) (n cap : ℕ) (ht : t < blocks) (size : X.positions ≤ positions)
    (fit : endAddress L < 2 ^ w) (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory - 1).val = (levelWords L : Word w)) (clock : scanCap scr bound ≤ cap)
    (current : CurrentGraph.Current L oldIdx X n m) (sites : X.positions < 2 ^ w)
      (degree : slotDegree S < 2 ^ w) :
    ∃ (old new : Fin (L).levels) (ps : List (Packet scr w)),
      old.val = oldIdx ∧ new.val = newIdx ∧
      SourceOnline.Group scr L base cap ((scr).initial.length + t * (scr).block.length +
        (win).before.length)
        (directoryRows L) m ps ∧ ps.map (fun p ↦ p.stage.phase) = (win).indices ∧
      ps.flatMap SourceWalk.Packet.reports = reports v L old new m ∧
      branchPaths (reports v L old new m) = [[],[],[]] ∧
      Substep v L old new fitSix m ∧
      (packedIncidence L w old (v).oldSlots).Represents X (post m ps) ∧
      HeadBank L old (v).oldSlots (post m ps) ∧ HeadBank L new (v).outputSlots (post m ps) := by
  have hNext : newIdx < (L).levels := by
    have h := Nat.mul_le_mul_left (S.steps + 1) ht
    rw [Nat.mul_succ] at h
    change (S.steps + 1) * t + (S.steps + 1) < 1 + (S.steps + 1) * blocks
    omega
  let old : Fin (L).levels := ⟨oldIdx,by omega⟩
  let new : Fin (L).levels := ⟨newIdx,hNext⟩
  have slot : IncidenceDirectory.slotCount X = (v).oldSlots := by
    change Fintype.card X.Base * 2 ^ (S.portExponent + g) * 2 ^ S.portExponent = X.positions * 2 ^
      S.portExponent
    rw [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv
      (S.portExponent + g)),Fintype.card_fin]
  have capacity : IncidenceDirectory.slotCount X ≤ slotCapacity L := slot ▸ Nat.mul_le_mul size
    (le_max_left ..)
  have adj : old.val + 1 = new.val := by
    change fl + S.steps + 1 = fl + (S.steps + 1)
    omega
  obtain ⟨run,rep,oldBank,newBank⟩ := current.publish v old new adj fitSix fit capacity sites degree
  have Hfit := (levelStart_mono L (Nat.zero_le _)).trans_lt fit
  have low := Window.lowCells (A := scr) L base rfl rfl Hfit
  have hold := levelStart_mono L (Nat.zero_le old.val)
  have entry : LevelFields.Entry L fl pub st m := ⟨rfl,pitch⟩
  have head := BlockHeaderPlan.firstHeader_eval L base m st (Fin.ofNat_val_eq_self base).symm rows
  obtain ⟨raw,quiet⟩ := header_walk B f hf base positions blocks t X c sel old new rfl rfl m run
    fit entry head
    (low.2.trans_le hold) (low.1.trans_le hold)
  have clocks (j : Fin (scr).size) := scanCap_clocks
    (p := ⟨HeaderPacket.attach scr j pub st m bound [],m,[]⟩) _ le_rfl clock
  have live (j : Fin (ls).length) : Window.ordinal (A := scr) t ((win).index j) < directoryRows
    L := by
    rw [(win).ordinal_index,BlockProgram.directory_rows,(scr).calendar_total]
    have pos := ((win).position j).isLt
    have mul := Nat.mul_le_mul_right (scr).block.length ht
    rw [Nat.succ_mul] at mul
    omega
  obtain ⟨ps,grp,phases,logs⟩ := (win).group L base t rfl rfl Hfit cap bound m
    (reports v L old new m) raw
    rows pitch live (fun j _ ↦ (clocks j).1) (fun j _ ↦ (clocks j).2)
  have same : post m ps = finalMemory v L old new m := by rw [post,logs,reports_after]
  refine ⟨old,new,ps,rfl,rfl,grp,phases,logs,quiet,run,?_,?_,?_⟩
  all_goals rw [same]
  · simpa only [← slot] using rep
  · simpa only [← slot] using oldBank
  · exact newBank

end CompressorRecords.RefreshHeaders

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshFrontFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Guarded refresh gather, directory and segment scans

The first two scans read only the old incidence columns. The offset scan reads the new
scratch columns, using the translated destination stored by the bundle scan. All three
write inside the selected level's allocation and return consecutive ordinal cursors.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.FrontFrame

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh
open SourceTransport StageFrame Allocation NewSlots
open scoped Fin.CommRing

open _root_.OAI.Computability.VPVNP.CompressorRecords.RefreshGather (gather_step)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.BundleDirectory (step)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RefreshRAM (bundle_le)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RefreshRAM (destination_at)

variable {w a g : ℕ}

private theorem demand_le (P : Plan) : P.demand ≤ P.stop := by
  dsimp only [Plan.stop, Plan.next, Plan.reverseSlot, Plan.targetPort, Plan.supply, Plan.term]
  omega

private theorem segments_lt (P : Plan) (room : P.stop < 2^w) : P.segments < 2^w := by
  have := demand_le P
  dsimp only [Plan.demand] at this
  omega

private theorem old_cell (P : Plan) (T : IncidenceDirectory w) (room : P.stop < 2^w)
    (before : ∀ c, (T.column c).val+P.segments ≤ P.start) (c : Fin 6) (i : BurstRAM.Word w) (hi : i.val < P.segments) :
    OldCell T P.segments (T.column c+i).val := by
  have hd := demand_le P
  dsimp only [Plan.demand] at hd
  have := before c
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨c,by omega,by omega⟩

private theorem scratch_cell (P : Plan) (room : P.stop < 2^w) (c : Fin 8) (hc : c ≠ 0) (i : BurstRAM.Word w)
    (hi : i.val < P.segments) : LevelCell P (P.scratch w c+i).val := by
  have hd := demand_le P
  obtain ⟨low,high⟩ := P.scratch_interval (hd.trans room.le) c hc i hi
  exact ⟨low,high.trans_le hd⟩

variable (X : State a (a+g)) (T : IncidenceDirectory w) (a₀ dH t stride start : ℕ)
local notation "P" => plan X a₀ dH t stride start
local notation "Q" => Plan.scratch P w
local notation "S" => Plan.segments P
local notation "N" => Plan.sites P
local notation "L" => (word (bits := w) (2^g))
local notation "G" => gatherWords Q L T.width
local notation "B" => directoryWords Q L T.baseOut T.shift
local notation "O" => IncidenceDirectory.baseOrder X

/-- The entire gather reads the old width permutation and writes only inside the selected level. -/
theorem gather_scan (before : ∀ c, (T.column c).val+S ≤ start) (room : (P).stop < 2^w)
    (m : Memory w) (rs : List (Report w))
    (run : runSegment ((template RefreshGather.gather 0).instantiate w G).program 24
      (some 0) m (List.replicate S []) = some rs) :
    Scanned 0 S rs ∧ RefreshGather.Gathered G m (after m (eventLog rs)) S ∧
      Reads (OldCell T S) (eventLog rs) ∧ Writes (LevelCell P) (eventLog rs) := by
  let data := G
  have alloc := prepare_layout X T a₀ dH t stride start before room
  have fit := segments_lt (P) room
  apply scan _ 24 0 S (fun j n ↦ RefreshGather.Gathered G m n j) (RefreshGather.events data)
    (OldCell T S) (LevelCell P) (fun j _ _ m ↦ RefreshGather.gather_native data m j) _ (Nat.zero_le _) m rs
    ⟨fun _ h ↦ (Nat.not_lt_zero _ h).elim,fun _ _ ↦ rfl⟩ (by simpa only [Nat.sub_zero,Nat.cast_zero] using run)
  intro j _ hj m' h
  let i : BurstRAM.Word w := j
  have hv : i.val = j := Nat.mod_eq_of_lt (hj.trans fit)
  have hi : i.val < S := hv ▸ hj
  have hold := gather_index_lt (Q 0) L i (Fintype.card X.Base)
    (by rw [alloc.degree]; exact Nat.two_pow_pos _) (by rw [alloc.lanes]; exact Nat.two_pow_pos _)
    (by rw [alloc.degree,alloc.lanes]; exact hi)
  rw [alloc.degree,alloc.lanes] at hold
  have old : OldCell T S (RefreshGather.widthAddress data i).val := old_cell (P) T room before 5 _ hold
  have fresh : LevelCell P (data 3+i).val := scratch_cell (P) room 1 (by decide) i hi
  refine ⟨?_,?_,?_⟩
  · simpa only [RefreshGather.gather_after,hv] using gather_step alloc.gather i hi (hv ▸ h)
  · intro addr v mem
    simp [RefreshGather.events] at mem
    exact mem.1 ▸ old
  · intro addr v mem
    simp [RefreshGather.events] at mem
    exact mem.1 ▸ fresh

/-- Every bundle reads an old target and displacement, initializes three scratch cells,
and advances the ordinal and the genuine partial-directory invariant. -/
theorem bundles_scan (before : ∀ c, (T.column c).val+S ≤ start) (room : (P).stop < 2^w)
    (m : Memory w) (source : BundleDirectory.BaseTables (splitSlots X) O B m) (rs : List (Report w))
    (run : runSegment ((template BundleDirectory.visit 0).instantiate w B).program 28
      (some 0) m (List.replicate N []) = some rs) :
    Scanned 0 N rs ∧ BundleDirectory.Prefix (splitSlots X) O B (after m (eventLog rs)) N ∧
      Reads (OldCell T S) (eventLog rs) ∧ Writes (LevelCell P) (eventLog rs) := by
  let data := B
  have alloc := prepare_layout X T a₀ dH t stride start before room
  have ns : N ≤ S := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)
  have fit := ns.trans_lt (segments_lt (P) room)
  apply scan _ 28 0 N (fun j m ↦ BundleDirectory.Prefix (splitSlots X) O B m j) (BundleDirectory.events data)
    (OldCell T S) (LevelCell P) (fun j _ _ m ↦ BundleDirectory.visit_native data m j) _ (Nat.zero_le _) m rs
    ⟨source,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩ (by simpa only [Nat.sub_zero,Nat.cast_zero] using run)
  intro j _ hj m' h
  let i : BurstRAM.Word w := j
  have hv : i.val = j := Nat.mod_eq_of_lt (hj.trans fit)
  have hi : i.val < N := hv ▸ hj
  have arc : (BundleDirectory.sourceArc data i).val < S :=
    ((Nat.mod_le ..).trans (Nat.div_le_self ..)).trans_lt (hi.trans_le ns)
  have a₁ : OldCell T S (data 1+BundleDirectory.sourceArc data i).val := old_cell (P) T room before 0 _ arc
  have a₅ : OldCell T S (data 5+BundleDirectory.sourceArc data i).val := old_cell (P) T room before 2 _ arc
  have a₂ : LevelCell P (data 2+i).val := scratch_cell (P) room 2 (by decide) i (hi.trans_le ns)
  have a₃ : LevelCell P (data 3+i).val := scratch_cell (P) room 3 (by decide) i (hi.trans_le ns)
  have a₄ : LevelCell P (data 4+i).val := scratch_cell (P) room 4 (by decide) i (hi.trans_le ns)
  refine ⟨?_,?_,?_⟩
  · simpa only [BundleDirectory.events_after,hv] using step (splitSlots X) O B alloc.directory m' i hi (hv ▸ h)
  · intro addr v mem
    simp [BundleDirectory.events] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  · intro addr v mem
    simp [BundleDirectory.events] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption

/-- The selected segment permutation stays inside the scratch arrays in every prefix. -/
theorem offsets_scan (room : (P).stop < 2^w) (reg : RefreshRAM.Regions Q S)
    (A : RefreshRAM.Input w) (legal : RefreshRAM.Legal Q S A) (m : Memory w)
    (init : RefreshRAM.AtCursor Q S A m 0) (rs : List (Report w))
    (run : runSegment ((template RefreshRAM.visit 0).instantiate w Q).program 33
      (some 0) m (List.replicate S []) = some rs) :
    Scanned 0 S rs ∧ RefreshRAM.AtCursor Q S A (after m (eventLog rs)) S ∧
      Reads (LevelCell P) (eventLog rs) ∧ Writes (LevelCell P) (eventLog rs) := by
  have fit := segments_lt (P) room
  apply scan _ 33 0 S (fun j m ↦ RefreshRAM.AtCursor Q S A m j) (RefreshRAM.events Q)
    (LevelCell P) (LevelCell P) (fun j _ _ m ↦ RefreshRAM.visit_native Q m j) _ (Nat.zero_le _) m rs init
    (by simpa only [Nat.sub_zero,Nat.cast_zero] using run)
  intro j _ hj m' h
  let i : BurstRAM.Word w := j
  have hv : i.val = j := Nat.mod_eq_of_lt (hj.trans fit)
  have hi : i.val < S := hv ▸ hj
  have hb := (bundle_le Q i).trans_lt hi
  have hd : (RefreshRAM.destination Q m' i).val < S := destination_at h i hi ▸ legal.dst_lt i hi
  have out (c : Fin 8) (hc : c ≠ 0) := scratch_cell (P) room c hc i hi
  have bnd (c : Fin 8) (hc : c ≠ 0) := scratch_cell (P) room c hc (RefreshRAM.bundle Q i) hb
  have dst (c : Fin 8) (hc : c ≠ 0) := scratch_cell (P) room c hc (RefreshRAM.destination Q m' i) hd
  refine ⟨?_,?_,?_⟩
  · simpa only [RefreshRAM.events_after,hv] using RefreshRAM.cursor_step reg legal i hi (hv ▸ h)
  · intro addr v mem
    simp [RefreshRAM.events] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    exacts [bnd 2 (by decide),bnd 3 (by decide),out 1 (by decide),bnd 4 (by decide)]
  · intro addr v mem
    simp [RefreshRAM.events] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    exacts [out 5 (by decide),dst 6 (by decide),dst 7 (by decide),bnd 4 (by decide)]

end CompressorRecords.PortRefresh.FrontFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshExternalReplay
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Replaying the three ordered external refresh scans

The prepared old incidence data determine the intermediate bundle table and the
initial segment cursor. Uniqueness of each deterministic run identifies these states
in the particular raw reports selected by the complete degree-refresh execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.FrontFrame
open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh StageFrame SourceTransport Allocation NewSlots
open RefreshRAM (AtCursor)

variable {w a g : ℕ} (X : State a (a+g)) (T : IncidenceDirectory w) (a₀ dH t stride start : ℕ)
local notation "P" => plan X a₀ dH t stride start
local notation "Q" => Plan.scratch P w
local notation "S" => Plan.segments P
local notation "N" => Plan.sites P
local notation "L" => (word (bits := w) (2^g))
local notation "O" => IncidenceDirectory.baseOrder X

/-- Each stage of the actual physical prepass returns consecutive ordinals and
accesses only its proven footprint, before a scheduler installs its own frame. -/
theorem external_scans (before : ∀ c, (T.column c).val+S ≤ start) (room : (P).stop < 2^w)
    (widths : ∀ b, (∑ j, bundleWidths (bitWordFinEquiv a) (splitWidths X) b j) < 2^w)
    (m : Memory w) (rep : T.Represents X m) (rg rd re : List (Report w))
    (fit : S ≤ 2^w) (raw : ExternalReports X O Q L T.width T.baseOut T.shift m fit rg rd re) :
    (Scanned 0 S rg ∧ Reads (OldCell T S) (eventLog rg) ∧ Writes (LevelCell P) (eventLog rg)) ∧
    (Scanned 0 N rd ∧ Reads (OldCell T S) (eventLog rd) ∧ Writes (LevelCell P) (eventLog rd)) ∧
    (Scanned 0 S re ∧ Reads (LevelCell P) (eventLog re) ∧ Writes (LevelCell P) (eventLog re)) := by
  have layout := prepare_layout X T a₀ dH t stride start before room
  have ns : N ≤ S := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)
  have nb := (Nat.le_mul_of_pos_right (Fintype.card X.Base*2^a) (Nat.two_pow_pos g)).trans (ns.trans fit)
  have nl : 2^(a+g) ≤ 2^w := by
    rw [pow_add]
    have lim : Fintype.card X.Base * (2^a * 2^g) ≤ 2^w := by rw [← Nat.mul_assoc]; exact ns.trans fit
    exact (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans lim
  let gw := gatherWords Q L T.width
  let dw := directoryWords Q L T.baseOut T.shift
  have base := rep.refresh_base X T m dw layout.lanes rfl rfl nb nl
  obtain ⟨rg',rd',re',raw',mid,init⟩ := external_phases_stages X O Q L T.width T.baseOut T.shift
    layout.degree layout.lanes layout.regions layout.directory m (rep.refresh_widths X T m gw rfl widths)
    base layout.gather layout.baseApart widths
  obtain ⟨hg,hd,he,_⟩ := raw
  obtain ⟨hg',hd',_,_⟩ := raw'
  have eg : rg' = rg := Option.some.inj (hg'.symm.trans hg)
  subst rg'
  have ed : rd' = rd := Option.some.inj (hd'.symm.trans hd)
  subst rd'
  let ord := bundleOrder g O
  let A : RefreshRAM.Input w := graphInput (splitSlots X) ord (splitWidths X)
  have dir : Directory (splitSlots X) ord (splitWidths X) Q A fit :=
    graphInput_directory (splitSlots X) ord (splitWidths X) Q layout.degree widths
  have leg := directory_legal (splitSlots X) ord (splitWidths X) Q A dir widths
  obtain ⟨vg,_,gg⟩ := gather_scan X T a₀ dH t stride start before room m rg hg
  obtain ⟨vd,_,gd⟩ := bundles_scan X T a₀ dH t stride start before room _ mid rd hd
  obtain ⟨ve,_,ge⟩ := offsets_scan X a₀ dH t stride start room layout.regions A leg _ init re he
  exact ⟨⟨vg,gg⟩,⟨vd,gd⟩,ve,ge⟩

end CompressorRecords.PortRefresh.FrontFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshTermDataFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scheduler frames for the refresh demand, supply and expander-ROM workers

These three passes read and write inside the packed refresh allocation.
A single tie pass preserves every previously completed demand cell. Supply
visits preserve the term records and advance the supply prefix. Each fixed
ROM row starts at its own edge ordinal and fills the two reverse-edge cells.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.TermDataFrame

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.Refresh
open Compression.DegreeRefresh SpectralGeometry SourceTransport NewSlots Allocation
open scoped Fin.CommRing

open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (src_eq)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (dst_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (halfSlot)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (layout)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (one_step)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (saved_congr)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.DemandScan (pack_lt)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.ExpanderROM (address)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.ExpanderROM (value)

theorem Scan.run {w fuel first N : ℕ} {Q : Type*} {P : Plan} {program : BurstRAM.Program w Q}
    {inv : ℕ → Memory w → Prop} {events : Memory w → W w → List (Event w)}
    (scan : Scan P program fuel first N inv events) (first_le : first ≤ N) (m : Memory w)
    (rs : List (Report w)) (initial : inv first m)
    (run : runSegment program fuel (some (first : W w)) m (List.replicate (N-first) []) = some rs) :
    StageFrame.Scanned first N rs ∧ inv N (after m (eventLog rs)) ∧
      Reads (InArena P) (eventLog rs) ∧ Writes (InArena P) (eventLog rs) :=
  StageFrame.scan program fuel first N inv events _ _ scan.native scan.step first_le m rs initial run

private theorem ranges (P : Plan) : P.start ≤ P.demand ∧ P.demand ≤ P.term ∧ P.term ≤ P.supply ∧
    P.supply ≤ P.targetPort ∧ P.targetPort ≤ P.reverseSlot ∧ P.reverseSlot ≤ P.next ∧ P.next ≤ P.stop :=
  ⟨Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right ..,
    Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right ..⟩

variable {a g t w : ℕ} (X : State a (a+g)) (a₀ dH stride start : ℕ)
local notation "P" => plan X a₀ dH t stride start
local notation "B" => Fintype.card X.Base * 2^g
local notation "sitesN" => Fintype.card X.Base * 2^a * 2^g
local notation "Q" => Plan.scratch P w

section Demand

variable (ties : Fin t ≃ Tie (2^a))
local notation "dBank" => DemandScan.words (r := 2^g) ties Q (word (Plan.demand P))

private theorem demand_ranges (room : (P).stop < 2^w) (k : Fin t) (j : Fin B) :
    start ≤ (DemandScan.src dBank k j).val ∧ (DemandScan.src dBank k j).val < (P).demand ∧
    (P).demand ≤ (DemandScan.dst dBank k j).val ∧ (DemandScan.dst dBank k j).val < (P).term := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ranges P
  have segments : (P).segments ≤ (P).demand := by dsimp only [Plan.demand]; omega
  have fit : sitesN*2^a ≤ 2^w := by change (P).segments ≤ _; omega
  have lanes : 2^g < 2^w := by
    have h₁ : 2^g ≤ sitesN := Nat.le_mul_of_pos_left _ (Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos _))
    have h₂ : sitesN ≤ (P).segments := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega
  let s := (DemandScan.blocks X).symm j
  have hs := src_eq X ties Q (word (P).demand) fit lanes k s
  rw [(DemandScan.blocks X).apply_symm_apply j] at hs
  let z := idWord (sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)) fit (halfSlot X s (ties k))
  have hz : z.val < (P).segments := (numbered (sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)) _).isLt
  have src : start ≤ (DemandScan.src dBank k j).val ∧ (DemandScan.src dBank k j).val < (P).demand := by
    rw [hs]
    split <;> first | exact (P).scratch_interval (by omega) 1 (by decide) z hz |
      exact (P).scratch_interval (by omega) 7 (by decide) z hz
  have hv : (word (bits := w) (P).demand).val = (P).demand := Nat.mod_eq_of_lt (by omega)
  have hterm : (P).term = (P).demand+B*t := rfl
  have dst := dst_val X ties Q (word (P).demand) (by rw [hv]; omega) j k
  rw [hv] at dst
  have hkey := pack_lt j.isLt k.isLt
  exact ⟨src.1,src.2,by omega,by omega⟩

/-- One tie's native scan and the exact prefix invariant for all earlier
ties and blocks. Its only read is from a segment column and its only store
lies in the dense demand array. -/
theorem demandScan (room : (P).stop < 2^w) (k : Fin t) (ref : Memory w)
    (done : Fin t → Fin B → Prop) :
    Scan P ((template DemandScan.visit 0).instantiate w (dBank k)).program 26 0 B
      (fun j m ↦ DemandScan.Saved dBank ref m (fun u i ↦ done u i ∨ u=k ∧ i.val<j))
      (DemandScan.events (dBank k)) := by
  have valid : DemandScan.Layout dBank B := by
    constructor
    · intro u v i j he
      have h := demand_ranges X a₀ dH stride start ties room u i
      have h' := demand_ranges X a₀ dH stride start ties room v j
      have eq := congrArg Fin.val he
      omega
    · intro u v i j he
      have hterm : (P).demand+B*t ≤ 2^w := by
        have h := ranges P; change (P).term ≤ _; omega
      have hv : (word (bits := w) (P).demand).val = (P).demand := Nat.mod_eq_of_lt (by have h := ranges P; omega)
      have h := congrArg Fin.val he
      rw [dst_val X ties Q (word (P).demand) (by rw [hv]; exact hterm) i u,
        dst_val X ties Q (word (P).demand) (by rw [hv]; exact hterm) j v] at h
      have hpair : i.val*t+u.val = j.val*t+v.val := by omega
      have eq := finProdFinEquiv.injective (show finProdFinEquiv (i,u) = finProdFinEquiv (j,v) from
        Fin.ext (by change u.val+t*i.val=v.val+t*j.val; simpa only [Nat.add_comm, Nat.mul_comm] using hpair))
      exact ⟨congrArg Prod.snd eq,congrArg Prod.fst eq⟩
  refine ⟨fun j _ _ m ↦ DemandScan.native (dBank k) m (j : W w), ?_⟩
  intro j _ hj m current
  let i : Fin B := ⟨j,hj⟩
  obtain ⟨hs,hs',ht,ht'⟩ := demand_ranges X a₀ dH stride start ties room k i
  have h := ranges P
  have r : InArena P (DemandScan.src dBank k i).val := ⟨hs,by omega⟩
  have v : InArena P (DemandScan.dst dBank k i).val := ⟨h.1.trans ht,by omega⟩
  refine ⟨saved_congr dBank ref (one_step dBank ref valid m current k i) ?_, ?_, ?_⟩
  · intro u l
    have hi : l=i ↔ l.val=j := Fin.ext_iff
    change (done u l ∨ u=k ∧ l.val<j) ∨ u=k ∧ l=i ↔ _
    rw [hi, show l.val<j+1 ↔ l.val<j ∨ l.val=j by omega]
    tauto
  · intro addr val read
    simp [DemandScan.events] at read
    exact read.1 ▸ r
  · intro addr val write
    simp [DemandScan.events] at write
    exact write.1 ▸ v

/-- Replay evidence for an actual tie stage, without any prepared scheduler
frame. Its input memory may contain the results of any earlier stages. -/
theorem demand_trace (room : (P).stop < 2^w) (k : Fin t) (m : Memory w) (rs : List (Report w))
    (run : runSegment ((template DemandScan.visit 0).instantiate w (dBank k)).program 26
      (some 0) m (List.replicate B []) = some rs) :
    StageFrame.Scanned 0 B rs ∧ Reads (InArena P) (eventLog rs) ∧ Writes (InArena P) (eventLog rs) := by
  let done : Fin t → Fin B → Prop := fun _ _ ↦ False
  have h := demandScan X a₀ dH stride start ties room k m done
  have initial : DemandScan.Saved dBank m m (fun u i ↦ done u i ∨ u=k ∧ i.val<0) :=
    ⟨fun _ _ h ↦ False.elim (by simp [done] at h),fun _ _ ↦ rfl⟩
  obtain ⟨shape,_,rd,wr⟩ := h.run (Nat.zero_le _) m rs initial (by simpa only [Nat.sub_zero,Nat.cast_zero] using run)
  exact ⟨shape,rd,wr⟩

end Demand

end CompressorRecords.PortRefresh.TermDataFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshVerifiedStages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cursor and address checks for the complete native refresh schedule

The certified walk follows the actual selected term tape through the external
scans, demands, term row, supplies, fixed expander, slot scans and final base rows.
Old columns supply the first two scans. Every remaining access stays inside the
packed level. The resulting checks can be attached to the global online calendar.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.PortRefresh.Scheduled

open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open LevelRecipe NewSlots Allocation StageFrame SourceTransport
open scoped Fin.CommRing

variable {w a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K')
  (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀) (c : DyadicRefreshChoice X E hdH conn F)
  (ties : Fin t ≃ Tie (2^a)) (old : IncidenceDirectory w) (start stride : ℕ)

private theorem lift_bounds {first N low : ℕ} {rs : List (Report w)} {r s write : ℕ → Prop}
    (x : Scanned first N rs ∧ Reads r (eventLog rs) ∧ Writes s (eventLog rs))
    (rd : ∀ a, r a → low ≤ a) (wr : ∀ a, s a → write a) :
    Scanned first N rs ∧ Reads (low ≤ ·) (eventLog rs) ∧ Writes write (eventLog rs) :=
  ⟨x.1,fun a v h ↦ rd _ (x.2.1 a v h),fun a v h ↦ wr _ (x.2.2 a v h)⟩

end CompressorRecords.PortRefresh.Scheduled

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshBeforeSelector
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Choice-independent native refresh preparation

Before the motif selector runs, the gather, bundle and offset workers and all
ordered demand workers already determine their report sequences. Their only
numerical width requirement is that the sum of the old port widths fits a word.
The post-memory contains the exact demand at every block of the current graph.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.PortRefresh.Scheduled
open BurstRAM PrimedStackRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open LevelRecipe NewSlots Allocation SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.Scheduled (lift_bounds)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.Build (prepare_memory)

variable {w a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH)
  (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K') (hd : dH+1 ≤ 2^a₀)
  (ties : Fin t ≃ Tie (2^a)) (old : IncidenceDirectory w) (start stride : ℕ)
local notation "P" => plan X a₀ dH t stride start
local notation "Q" => Plan.scratch P w
local notation "D" => word (bits := w) (Plan.demand P)
local notation "Lₙ" => word (bits := w) (2^g)
local notation "checks" => StageBounds (t := t) X E hdH conn F start stride

local notation "src" => PreSource X E hdH conn F hd ties old start stride

private theorem pre_demands (low cap : ℕ) (lo : low ≤ start) (room : (P).stop < 2^w)
    {js : List (Fin t)} {m : Memory w} {rs : List (Report w)}
    (h : DemandScan.Runs (DemandScan.words (r := 2^g) ties Q D) (P).blocks js m rs) :
    SourceWalk (fun j mem logs ↦ src cap j mem logs ∧ checks low j mem logs) (js.map Stage.demand) m rs := by
  induction h with
  | nil => exact .done _
  | cons i run _ ih =>
    have s := TermDataFrame.demand_trace X a₀ dH stride start ties room i _ _ run
    exact .next ⟨run,lift_bounds s (fun _ h ↦ lo.trans h.1) (fun _ h ↦ h)⟩ ih

/-- Prepare the actual numerical selector input without a selected term. Each raw
worker comes with its physical bank, ordinal guard, reads above `low`, and writes
only within this level. The report list and demand post-memory are the same ones
used by `Build.Run` and its reverse enumeration. -/
theorem prepare_verified (low cap : ℕ) (L : PrepareLayout X old a₀ dH t stride start)
    (m : Memory w) (rep : old.Represents X m) (above : ∀ j, low ≤ (old.column j).val)
    (before : ∀ j, (old.column j).val+(P).segments ≤ start) (room : (P).stop < 2^w)
    (totalFit : 2^a*X.maxWireWidth < 2^w) :
    ∃ pre : List (Report w), let post := after m (eventLog pre)
      SourceWalk (fun j mem logs ↦ src cap j mem logs ∧ checks low j mem logs)
        ([.gather,.bundles,.offsets] ++ (List.finRange t).map Stage.demand) m pre ∧
      PrepareRun X old Q D ties Lₙ L.regions.fits m post pre ∧ SegmentFields X Q L.regions.fits post ∧
      (∀ s, DemandPreparation.demandAt ties (DemandScan.rowBase X t D s) post =
        blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X) s) ∧
      (∀ x, outsideLevel Q (P).segments x → (x < (D).val ∨ (D).val+(P).blocks*t ≤ x) → post x = m x) ∧
      RAMBuckets.cost Report.probes pre = 6*(P).sites+12*(P).segments+3*(P).blocks*t := by
  have widths b := (Build.bundle_total_le_max X b).trans_lt totalFit
  obtain ⟨pre,post,pr,sg,dem,frame,cost⟩ := prepare_demands X old Q D ties m rep Lₙ L.degree L.lanes
    L.regions L.directory L.gather L.baseApart widths L.demandRoom L.demandApart
  have hp := prepare_memory X ties old pr
  subst post
  refine ⟨pre,?_,pr,sg,dem,frame,cost⟩
  obtain ⟨rg,rd,re,ds,ext,runs,_,rfl⟩ := pr
  have h := FrontFrame.external_scans X old a₀ dH t stride start before room widths m rep rg rd re L.regions.fits ext
  have lo := (above 0).trans ((Nat.le_add_right ..).trans (before 0))
  have oldRead (x) (cell : FrontFrame.OldCell old (P).segments x) : low ≤ x := by
    obtain ⟨j,hj,_⟩ := cell
    exact (above j).trans hj
  have arenaRead (x) (cell : TermDataFrame.InArena P x) := lo.trans cell.1
  have ⟨hg,hb,he,_⟩ := ext
  have first : SourceWalk (fun j mem logs ↦ src cap j mem logs ∧ checks low j mem logs) [.gather,.bundles,.offsets]
      m (rg++rd++re) := by
    rw [List.append_assoc]
    exact .next ⟨hg,lift_bounds h.1 oldRead (fun _ h ↦ h)⟩ (.next ⟨hb,lift_bounds h.2.1 oldRead (fun _ h ↦ h)⟩
      (.singleton ⟨he,lift_bounds h.2.2 arenaRead (fun _ h ↦ h)⟩))
  have demandWalk := pre_demands X E hdH conn F hd ties old start stride low cap lo room runs
  exact first.append (by simpa only [SourceWalk.after_append] using demandWalk)

end CompressorRecords.PortRefresh.Scheduled

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshStageSupport
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.GreedyLevelPlan.visits_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Memory operands of the installed expander-refresh workers

The worker recipes only read the six inputs from the current level. The
admission grid and supply weights in the selected motif are fixed literals.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open BurstRAM PhaseRecipe

namespace TermWorker

open MotifGrid MotifBlocks MotifConversion MotifSelector
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (demandLiterals)
open _root_.OAI.Computability.VPVNP.CompressorRecords.TermWorker (gridLiterals)

variable {k : Type*} [_root_.Field k] {J D S : Type} [Fintype J] [Fintype D] [Fintype S]
variable {a b : D → J} {P : Supply J S} {p : D → ℚ} {q : S → ℚ} {H H' : ℝ}
variable (B : FixedBlock k a b P (realWidths p) (realWidths q) H H')

theorem motifExprs_reads {d n w : ℕ} (order : Fin d ≃ D) (supply : Fin n ≃ S)
    (head : Fin 4 → Expr) (region : ℕ → Prop) (pub : Fin 5 → BurstRAM.Word w)
    (s : BurstRAM.Word w) (m : Memory w) (ok : ∀ i, (head i).ReadsFrom region pub s m)
    (i : Fin (motifPass B order n).params) :
    (motifExprs B order supply head i).ReadsFrom region pub s m := by
  have demand (scale : ℕ) (j : Fin (d+1)) :
      (demandLiterals order p scale j).ReadsFrom region pub s m := by
    cases j using Fin.lastCases <;> simp [demandLiterals,Expr.ReadsFrom]
  unfold motifExprs
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using ok i
  | right i =>
    rw [Fin.append_right]
    cases i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;>
        first | exact demand _ _ | trivial
    | right i =>
      rw [Fin.append_right]
      cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;>
        first | exact demand _ _ | trivial

end TermWorker

namespace PortRefresh.LevelRecipe

variable {w : ℕ} (D : ℕ → Prop) (pub : Fin 5 → BurstRAM.Word w) (state : Word w) (m : Memory w)

open Compression
variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {I : Input} (h : InputReads D pub state m I)
local notation "R" => Expr.ReadsFrom D pub state m
local notation "s" => RefreshBlockPlan.shape B

include h in
theorem stage_supported (j : Stage s) :
    HeaderOperands.Supported D pub state m (RefreshBlockPlan.stage B I j) := by
  have ps : R (sites s I) := ⟨⟨h.vertices,trivial⟩,h.lanes⟩
  have bl : R (blocks I) := ⟨h.vertices,h.lanes⟩
  have sg : R (segments s I) := ⟨ps,trivial⟩
  have ca : R (capacity s I) := ⟨ps,trivial⟩
  have dm : R (demandStart s I) := ⟨h.start,trivial,sg⟩
  have tm : R (termStart s I) := ⟨dm,bl,trivial⟩
  have sp : R (supplyStart s I) := ⟨tm,bl,trivial⟩
  have tg : R (targetPort s I) := ⟨sp,ps,trivial⟩
  have rv : R (reverseSlot s I) := ⟨tg,trivial,trivial⟩
  have out : R (outputStart s I) := ⟨rv,trivial,trivial⟩
  have col (i : Fin 6) : R (column s I i) := ⟨out,trivial,ca⟩
  have sc (i : Fin 8) : R (scratch s I i) := by
    unfold scratch
    split
    · trivial
    · exact ⟨h.start,trivial,sg⟩
  have initial : R j.initial := by cases j <;> trivial
  have stop : R (j.stop I) := by
    cases j <;> first | exact sg | exact ps | exact bl | exact ⟨ps,trivial⟩
                        | exact ⟨⟨h.vertices,trivial⟩,trivial⟩ | trivial
  let bank := TermWorker.motifExprs B.refresh (RefreshBlockPlan.order B) finProdFinEquiv.symm
  have banks (k : Stage s) (z : Fin (k.arity (RefreshBlockPlan.term B).params)) :
      R (k.bank I S.degree_bounds.2 S.graph (RefreshBlockPlan.order B) bank z) := by
    cases k with
    | gather => fin_cases z; exacts [sc 0,h.lanes,h.oldWidth,sc 1]
    | bundles =>
      fin_cases z
      exacts [h.lanes,h.oldOut,sc 2,sc 3,sc 4,h.oldShift,True.intro,True.intro]
    | offsets => exact sc _
    | demand k =>
      have choose : R (if (RefreshBlockPlan.order B k).1 then scratch s I 1
          else scratch s I 7) := by
        split <;> exact sc _
      fin_cases z <;> first | exact h.lanes | exact choose | exact dm | trivial
    | term =>
      apply TermWorker.motifExprs_reads
      intro n
      fin_cases n <;> first | exact dm | exact tm | trivial
    | supply => fin_cases z <;> first | exact h.lanes | exact tm | exact sp | trivial
    | rom k => fin_cases z <;> first | exact tg | exact rv | trivial
    | slot k =>
      fin_cases z
      exacts [True.intro,True.intro,True.intro,h.lanes,True.intro,sc 2,sc 4,
        tg,rv,sp,col 3,col 4,col 5]
    | base => fin_cases z <;> first | exact h.lanes | exact col _ | trivial
  exact ⟨initial,stop,fun i ↦
    banks j (Fin.cast (j.worker_params S.degree_bounds.2 (RefreshBlockPlan.term B)) i)⟩

end PortRefresh.LevelRecipe
end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCoreHeader
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotPlan.visits_length _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Current header readback for the native refresh

The scalar publisher supplies the old vertex and residual lane counts. The
pointer publisher supplies the old incidence columns and the scratch origin.
These cells precede the first refresh array, so all stages of the native
refresh continue to read them at their original values.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshCore

open BurstRAM Compression PhaseRecipe DescriptorSpace LevelFields PortRefresh NewSlots LevelRecipe
open scoped Fin.CommRing

variable {w : ℕ}

theorem Header.keep {V g head start : ℕ} {old : IncidenceDirectory w} {m m' : Memory w}
    (h : Header V g head start old m) (keep : ∀ n ≤ 60, m' (head + n) = m (head + n)) :
    Header V g head start old m' := by
  refine ⟨h.room,(keep 0 (by decide)).trans h.vertices_eq,(keep 3 (by decide)).trans h.residual,
    fun c ↦ ?_,(keep 60 le_rfl).trans h.scratch⟩
  rw [Nat.add_assoc,keep _ (by have := c.isLt; omega),← Nat.add_assoc]
  exact h.incidence c

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

/-- The live scalar and pointer publications produce the exact header used
by the refresh, including the packed old - slot incidence table. -/
theorem Header.ofPublished {L : Layout} {i dH : ℕ} {m : Memory w} {v : SelectedLevel B f hf}
    (h : Published L i v dH m) (bank : TraversalHeaders.HeadBank L i v.oldSlots m)
    (fields : L.shape.scalarFields = 54) (tables : 0 < L.shape.tables)
    (room : levelStart L i + 60 < 2 ^ w) :
    Header (Fintype.card v.input.Base) v.outputLanes (levelStart L i) (arrayBase L i)
      (packedIncidence L w i v.oldSlots) m := by
  refine ⟨room,h.vertices,h.residual,fun c ↦ ?_,?_⟩
  · rw [packed_column]
    simpa only [incidenceHead,fields] using bank.incidence c
  · simpa [tableHead,tableBase,fields,Nat.add_assoc] using bank.tables ⟨0,tables⟩

variable {L : Layout} {first step start g : ℕ} {C : Context w}
variable {s : LevelRecipe.Shape} {X : State s.a (s.a + g)} {old : IncidenceDirectory w}
variable {F : DescriptorSpace.Shape} (field : F.scalarFields = 54) (j : Fin F.tables)
    (zero : j.val = 0)

include field zero in
theorem Header.describes (e : Entry L first C.pub C.state C.memory)
    (h : Header (Fintype.card X.Base) g (levelStart L (first + step)) start old C.memory) :
    Describes (s := s) (RefreshBlockPlan.input F step j) C X start old := by
  let head := levelStart L (first + step)
  have read (n : ℕ) (hn : n ≤ 60) : C.eval (scalar step n) = C.memory (head + n) :=
    eval_scalar e step n ((Nat.add_le_add_left hn _).trans_lt h.room)
  have arr : C.eval (table F step j) = C.memory (head + 60) := by
    simpa only [table,field,zero,Nat.reduceAdd,Nat.add_zero] using read 60 le_rfl
  have inc (c : Fin 6) : C.eval (LevelFields.incidence F step c) = old.column c := by
    unfold LevelFields.incidence
    rw [field,read _ (by have := c.isLt; omega),← Nat.add_assoc]
    exact h.incidence c
  exact ⟨arr.trans h.scratch,(read 0 (by decide)).trans h.vertices_eq,
    (read 3 (by decide)).trans h.residual,inc 0,inc 2,inc 5⟩

include field zero in
/-- Operand support of the six physical level-header loads. -/
theorem Header.reads (e : Entry L first C.pub C.state C.memory) {D : ℕ → Prop}
    {V lanes : ℕ} (h : Header V lanes (levelStart L (first + step)) start old C.memory)
    (pitch : D (C.pub 1 - 1).val) (region : ∀ n ≤ 60, D (levelStart L (first + step) + n)) :
    InputReads D C.pub C.state C.memory (RefreshBlockPlan.input F step j) := by
  have read (n : ℕ) (hn : n ≤ 60) : (scalar step n).ReadsFrom D C.pub C.state C.memory :=
    GreedyVisit.scalar_support D L first step n e pitch (region n hn)
      ((Nat.add_le_add_left hn _).trans_lt h.room)
  refine ⟨?_,read 0 (by decide),read 3 (by decide),?_,?_,?_⟩
  all_goals
    simp only [RefreshBlockPlan.input,table,LevelFields.incidence,field,zero,Fin.val_zero,
      Nat.reduceAdd,Nat.add_zero]
    exact read _ (by decide)

end CompressorRecords.RefreshCore

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshWindowRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected native reports for the full expander-refresh window

At each chronological worker, the six input formulas read the previously
published counts and pointer bank. Its source program uses the same words
as the expander - refresh construction. Its stores are confined to the new
arrays, retaining the header for the next worker in the window.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM Compression Compression.DegreeRefresh Compression.Refresh
open PortRefresh PortRefresh.LevelRecipe PhaseRecipe BlockPlanner Schedule
open DescriptorSpace SourceTransport NewSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (X : State S.portExponent (S.portExponent + g))
local notation "hd" => S.degree_bounds.2
local notation "hc" => portConnected (S := S)
local notation "sh" => RefreshBlockPlan.shape B
local notation "ties" => RefreshBlockPlan.order B
local notation "I" => RefreshBlockPlan.input (BlockProgram.geometry B) S.steps (0 : Fin 6)
local notation "scr" => BlockProgram.script B

private theorem fuel_bounds {s : LevelRecipe.Shape} (d : s.dH + 1 ≤ s.degree) {cap : ℕ}
    (pos : 0 < cap)
    (j : Stage s) : 0 < Scheduled.fuel d cap j ∧ Scheduled.fuel d cap j ≤ max 64 cap := by
  cases j with
  | term => exact ⟨pos,Nat.le_max_right ..⟩
  | slot k =>
    change 0 < 1 + (code (kindOf ((refreshSlots d).symm k))).length ∧
      1 + (code (kindOf ((refreshSlots d).symm k))).length ≤ max 64 cap
    exact ⟨by omega,(by cases kindOf ((refreshSlots d).symm k) <;> decide :
      1 + (code (kindOf ((refreshSlots d).symm k))).length ≤ 64).trans (Nat.le_max_left ..)⟩
  | _ => simp only [Scheduled.fuel]; omega

variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _)
  (S.port_bound.connected_and_pos S.port_order).1 B.refresh)
variable (old : IncidenceDirectory w) (start cap : ℕ)
local notation "p" => Allocation.plan X (sh).a₀ (sh).dH (sh).ties (sh).stride start
local notation "region" => TermDataFrame.InArena p
local notation "bounds" => Scheduled.StageBounds (t := (sh).ties) X S.graph
  (Nat.two_pow_pos _) hc B.refresh start (sh).stride

variable (base : BurstRAM.Word w) (positions blocks t : ℕ)
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Schedule.Ports.data pt
local notation "firstLevel" => Script.levelsPerBlock scr * t
local notation "st" => (levelStart L firstLevel : BurstRAM.Word w)
local notation "head" => levelStart L (firstLevel + S.steps)
local notation "H" => levelStart L 0
local notation "D" => Window.operandRegion scr L base
local notation "R" => Window.Raw (A := scr) L base t (max 64 cap)

set_option maxHeartbeats 800000 in
-- The native bank and compiled bank have dependent arities in each of the nine cases.
private theorem stage_raw (bits : List (List Bool)) (m : Memory w) (rs : List (Report w))
    (j : Stage sh)
    (h : Header (Fintype.card X.Base) g head start old m)
    (pitch : m ((pt).directory - 1).val = (levelWords L : BurstRAM.Word w))
    (pos : 0 < cap) (room : (p).stop < 2 ^ w) (low : H ≤ start)
    (r : StageRun B X old start cap j bits m rs) (b : bounds H j m rs) : R
      (RefreshBlockPlan.stage B I j) m rs := by
  let C : Context w := ⟨pub,st,m⟩
  have entry : LevelFields.Entry L firstLevel C.pub C.state C.memory := ⟨rfl,pitch⟩
  have describes : Describes (s := sh) I C X start old := Header.describes
    (F := BlockProgram.geometry B) (s := sh) (X := X) (step := S.steps) rfl (0 : Fin 6) rfl entry h
  have support : InputReads D C.pub C.state C.memory I := Header.reads (F := BlockProgram.geometry
    B) (step := S.steps) rfl (0 : Fin 6) rfl entry h
    (.inr (.inl rfl)) (fun n _ ↦ .inr (.inr ((levelStart_mono L (Nat.zero_le _)).trans
      (Nat.le_add_right ..))))
  have ec := counters I C X start old describes j
  have eb := motif_workerBank_eq I hd S.graph ties C X start old (Nat.two_pow_pos _) hc B.refresh
    describes j
  let data := fun i ↦ j.nativeBank hd S.graph ties X start old
    (TermWorker.motifData B.refresh ties finProdFinEquiv.symm w) (Fin.cast (j.worker_params hd
      (RefreshBlockPlan.term B)) i)
  have bank : (fun i ↦ C.eval ((RefreshBlockPlan.stage B I j).params i)) = data := funext eb
  have fuel := fuel_bounds hd pos j
  refine ⟨Scheduled.fuel hd cap j,bits,fuel.2,⟨fuel.1,?_,?_,b.2.1,?_⟩,stage_supported D pub st m B
    support j⟩
  · change runSegment (((RefreshBlockPlan.stage B I j).worker.table.instantiate w
      (fun i ↦ C.eval ((RefreshBlockPlan.stage B I j).params i))).program) _ (some
        (C.eval j.initial)) m bits = some rs
    rw [bank,ec.1]
    exact r
  · change SourceOnline.Progress (C.eval (j.stop I)) (C.eval j.initial) rs
    rw [ec.1,ec.2]
    have fit := limit_fits (s := sh) (w := w) (g := g) hd X start room.le j
    exact b.1.toProgress fit
  · exact fun a v ha ↦ low.trans (b.2.2 a v ha).1

set_option maxHeartbeats 800000 in
-- The induction threads the full typed layout and the worker index through each stage.
/-- Transform the verified chronological native execution into the actual
worker recipes. The entire interval writes only the allocated refresh arena. -/
theorem raw_stages (bits : Stage sh → List (List Bool)) (js : List (Stage sh)) (m : Memory w)
    (rs : List (Report w))
    (header : Header (Fintype.card X.Base) g head start old m)
    (pitch : m ((pt).directory - 1).val = (levelWords L : BurstRAM.Word w)) (pos : 0 < cap)
    (room : (p).stop < 2 ^ w) (before : head + 60 < start) (fit : H < 2 ^ w)
    (run : SourceWalk (fun j mem logs ↦ StageRun B X old start cap j (bits j) mem logs
      ∧ bounds H j mem logs) js m rs) :
    SourceWalk R (js.map (RefreshBlockPlan.stage B I)) m rs ∧ Writes region (eventLog rs) := by
  have below := Window.lowCells (A := scr) L base rfl rfl fit
  have hhead := levelStart_mono L (show 0 ≤ firstLevel + S.steps from Nat.zero_le _)
  have low : H ≤ start := by omega
  have loop (js : List (Stage sh)) (mem : Memory w) (logs : List (Report w))
      (walk : SourceWalk (fun j u ls ↦ StageRun B X old start cap j (bits j) u ls
        ∧ bounds H j u ls) js mem logs)
      (hh : Header (Fintype.card X.Base) g head start old mem)
      (hp : mem ((pt).directory - 1).val = (levelWords L : BurstRAM.Word w)) :
      SourceWalk R (js.map (RefreshBlockPlan.stage B I)) mem logs ∧ Writes region
        (eventLog logs) := by
    induction walk with
    | done => exact ⟨.done _,fun _ _ h ↦ by cases h⟩
    | @next j js u xs ys h _ ih =>
      have w₀ := h.2.2.2
      have keep (addr : ℕ) (lt : addr < start) : after u (eventLog xs) addr = u addr :=
        after_outside u w₀ (fun inside ↦ (Nat.not_le_of_lt lt) inside.1)
      have next := ih (hh.keep (fun i hi ↦ keep _ (by omega))) ((keep _
        (below.2.trans_le low)).trans hp)
      refine ⟨.next (stage_raw B X old start cap base positions blocks t
        (bits j) u xs j hh hp pos room low h.1 h.2) next.1,?_⟩
      intro a v h
      simp only [eventLog,List.flatMap_append,List.mem_append] at h
      exact h.elim (w₀ a v) (next.2 a v)
  exact loop _ _ _ run header pitch

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshCoreBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Online realization of the selected refresh's descriptor arrays

The graph at the old canonical incidence columns is the only graph read by
the source. Its size controls the packed allocation. The resulting packets
occupy exactly group one of the refresh calendar and retain both the
successor incidence and the chosen local motif records.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

set_option quotPrecheck false

namespace CompressorRecords.RefreshCore

open BurstRAM BlockPlanner Schedule DescriptorSpace Compression Compression.DegreeRefresh
open Compression.Refresh
open PortRefresh PortRefresh.Allocation PortRefresh.LevelRecipe SourceTransport SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent + g))
variable (c : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (S.port_bound.connected_and_pos
    S.port_order).1 B.refresh)
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "cur" => Script.levelsPerBlock scr * t + S.steps
local notation "start" => arrayBase L cur
local notation "s₀" => RefreshBlockPlan.shape B
local notation "P" => plan X (S.degreeExponent 0) (s₀).dH (s₀).ties (s₀).stride start
local notation "N" => X.positions * 2 ^ S.portExponent
local notation "old" => packedIncidence L w cur N

/-- The upper bound and origin of every old source column, with room for all
physical slots of the incoming graph before the first scratch cell. -/
theorem source_region (current : Fin (L).levels) (idx : current.val = cur)
    (size : X.positions ≤ positions) (fit : endAddress L < 2 ^ w) (j : Fin 6) :
    levelStart L 0 ≤ ((old).column j).val ∧ ((old).column j).val + (P).segments ≤ start := by
  have degree : 2 ^ S.portExponent ≤ slotDegree S := le_max_left ..
  have capacity : N ≤ slotCapacity L := Nat.mul_le_mul size degree
  have room := packed_incidence_room L fit current capacity
  rw [idx] at room
  have hj := Nat.mul_le_mul_right (N) j.isLt
  rw [Nat.succ_mul] at hj
  have head : ((old).column j).val = incidenceStart L cur + j.val * (N) := by
    rw [packed_column]
    exact Nat.mod_eq_of_lt (by change incidenceStart L cur + j.val * (N) < 2 ^ w; omega)
  have seg : (P).segments = N := congrArg (· * 2 ^ S.portExponent)
    (bundleCount_positions X (IncidenceDirectory.baseOrder X))
  rw [head,seg]
  refine ⟨(levelStart_mono L (Nat.zero_le _)).trans ((Nat.le_add_right ..).trans
    (Nat.le_add_right ..)),?_⟩
  change incidenceStart L cur + j.val * (N) + (N) ≤ incidenceStart L cur + 6 * slotCapacity L
  exact (by omega : incidenceStart L cur + j.val * (N) + (N) ≤ incidenceStart L cur + 6 * (N)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 6 capacity) _)

end CompressorRecords.RefreshCore

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshPrepareGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native refresh prefix before reading the selected term

The gather, bundle, offset and demand scans execute from the current graph
with empty choice tapes. They produce the numerical input to the motif
worker even when the caller has not selected a term.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshPrepare

open BurstRAM BlockPlanner Schedule DescriptorSpace Compression Compression.DegreeRefresh
open Compression.Refresh
open PortRefresh PortRefresh.Allocation PortRefresh.LevelRecipe SourceTransport SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {w g : ℕ} (base : BurstRAM.Word w) (positions blocks t : ℕ)
variable (X : State S.portExponent (S.portExponent + g))

local notation "s₀" => RefreshBlockPlan.shape B
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "cur" => Script.levelsPerBlock scr * t + S.steps
local notation "start" => arrayBase L cur
local notation "ties" => RefreshBlockPlan.order B
local notation "hC" => (S.port_bound.connected_and_pos S.port_order).1
local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "N" => X.positions * 2 ^ S.portExponent
local notation "old" => packedIncidence L w cur N
local notation "I" => RefreshBlockPlan.input (BlockProgram.geometry B) S.steps (0 : Fin 6)

private theorem quiet {js : List (Stage s₀)} {m : Memory w} {rs : List (Report w)} {cap : ℕ}
    (walk : SourceWalk (fun j mem logs ↦
      Scheduled.PreSource X S.graph hE hC B.refresh S.degree_bounds.2 ties old start
        (s₀).stride cap j mem logs ∧
      Scheduled.StageBounds (t := (s₀).ties) X S.graph hE hC B.refresh start (s₀).stride
        (levelStart L 0) j mem logs) js m rs) : branchPaths rs = List.replicate rs.length [] := by
  have empty {logs : List (Report w)} {n : ℕ} (h : branchPaths logs = List.replicate n []) :
      branchPaths logs = List.replicate logs.length [] := by
    have hn : logs.length = n := by
      simpa only [branchPaths,List.length_map,List.length_replicate] using congrArg List.length h
    rwa [hn]
  induction walk with
  | done => rfl
  | @next j js u xs ys h _ ih =>
    have head := empty (((runSegment_iff ..).mp h.1).2.2)
    simpa only [branchPaths,List.map_append,List.length_append,List.replicate_add] using congrArg₂
      (· ++ ·) head ih

set_option maxHeartbeats 900000 in
-- The demand walk is attached at dependent global indices of the actual script.
/-- Execute the complete deterministic refresh prefix without receiving a
choice. The compiled program sees the block's dense demand coordinates at
the post - memory of these exact packets. -/
theorem install (termCap cap : ℕ) (m : Memory w) (ht : t < blocks) (size : X.positions ≤ positions)
    (fit : endAddress L < 2 ^ w) (rows : m (pt).rows.val = (directoryRows L : BurstRAM.Word w))
    (pitch : m ((pt).directory - 1).val = (levelWords L : BurstRAM.Word w))
    (clock : scanCap scr (max 64 termCap) ≤ cap)
    (header : RefreshCore.Header (Fintype.card X.Base) g (levelStart L cur) start old m)
    (represented : (old).Represents X m) (width : 2 ^ S.portExponent * X.maxWireWidth < 2 ^ w)
    (positive : 0 < termCap) :
    let win := window B
    ∃ ps : List (Packet scr w), SourceOnline.Group scr L base cap
      ((scr).initial.length + t * (scr).block.length + win.before.length) (directoryRows L) m ps ∧
      ps.map (fun p ↦ p.stage.phase) = win.indices ∧ Prepared B base positions blocks t X m
        (ps.flatMap SourceWalk.Packet.reports) := by
  intro win
  have idx : cur < (L).levels := by
    have bound := Nat.mul_le_mul_left (S.steps + 1) ht
    rw [Nat.mul_succ] at bound
    change (S.steps + 1) * t + S.steps < 1 + (S.steps + 1) * blocks
    omega
  let current : Fin (L).levels := ⟨cur,idx⟩
  have source := RefreshCore.source_region B base positions blocks t X current rfl size fit
  have room := (BlockLevelFit.refresh B base.val positions blocks current rfl X size fit).1.word
  change (plan X (S.degreeExponent 0) (s₀).dH (s₀).ties (s₀).stride (start + 0 * tableWords
    L)).stop <
    2 ^ w at room
  simp only [Nat.zero_mul,Nat.add_zero] at room
  let alloc := prepare_layout X old (S.degreeExponent 0) (s₀).dH (s₀).ties (s₀).stride start
    (fun j ↦ (source j).2) room
  obtain ⟨rs,run,pr,seg,dem,_,cost⟩ := Scheduled.prepare_verified X S.graph hE hC B.refresh
    S.degree_bounds.2
    ties old start (s₀).stride (levelStart L 0) termCap alloc m represented (fun j ↦ (source j).1)
    (fun j ↦ (source j).2) room width
  have before : levelStart L cur + 60 < start := by
    change levelStart L cur + 60 < levelStart L cur + 66 + 6 * slotCapacity L
    omega
  have Hfit := (levelStart_mono L (Nat.zero_le _)).trans_lt fit
  obtain ⟨raw,wr⟩ := RefreshCore.raw_stages B X old start termCap base positions blocks t
    (fun j ↦ List.replicate (j.limit X start - j.first) []) (stages B) m rs header pitch
    positive room before Hfit run
  have clocks (j : Fin (scr).size) := scanCap_clocks
    (p := ⟨HeaderPacket.attach scr j (pt).data 0 m (max 64 termCap) [],m,[]⟩) _ le_rfl clock
  have live (j : Fin ((stages B).map (RefreshBlockPlan.stage B I)).length) :
      Window.ordinal (A := scr) t (win.index j) < directoryRows L := by
    rw [win.ordinal_index,BlockProgram.directory_rows,(scr).calendar_total]
    have pos := (win.position j).isLt
    have mul := Nat.mul_le_mul_right (scr).block.length ht
    rw [Nat.succ_mul] at mul
    omega
  obtain ⟨ps,grp,phases,logs⟩ := win.group L base t rfl rfl Hfit cap (max 64 termCap) m rs raw
    rows pitch live (fun j _ ↦ (clocks j).1) (fun j _ ↦ (clocks j).2)
  refine ⟨ps,grp,phases,?_⟩
  rw [logs]
  exact ⟨alloc.regions.fits,pr,seg,dem,wr,quiet B base positions blocks t X run,cost⟩

end CompressorRecords.RefreshPrepare

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshBeforeGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From a current graph boundary to the native refresh selector

The three header publishers and the full demand preparation are one quiet
interval. The header reports are independent of the mathematical term.
At its final memory the physical selector sees the original block demands.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
set_option quotPrecheck false

namespace CompressorRecords.RefreshBefore

open BurstRAM BlockPlanner Schedule DescriptorSpace Compression
open BlockHeaderRun SourceOnline SourceTransport PairSimulation.LocalHistory
open PortRefresh PortRefresh.LevelRecipe
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ScheduledRates (publisherCounts)

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)
variable {w g : ℕ} (base : Word w) (positions blocks t : ℕ) (X : State S.portExponent
    (S.portExponent + g))
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "fl" => Script.levelsPerBlock scr * t
local notation "cur" => fl + S.steps
local notation "nxt" => fl + (S.steps + 1)
local notation "start" => arrayBase L cur
local notation "T" => packedIncidence L w cur (X.positions * 2 ^ S.portExponent)
local notation "role" => Scalars.Pass.refresh S.portExponent (S.degreeExponent 0) S.expanderExponent
local notation "origin" => PassOrigin.refresh (B := B) (f := f) (hf := hf) X
local notation "c₀" => defaultSelection origin
local notation "v" => RefreshPlacement.selectedLevel B f hf X c₀ []
local notation "hwin" => RefreshHeaders.window B
local notation "pwin" => RefreshPrepare.window B
local notation "offset" => (scr).initial.length + t * (scr).block.length + (hwin).before.length
local notation "log" => (fun xs : List (Packet scr w) ↦ xs.flatMap SourceWalk.Packet.reports)
local notation "P" => PortRefresh.Allocation.plan X (S.degreeExponent 0)
  (RefreshBlockPlan.shape B).dH
  (RefreshBlockPlan.shape B).ties (RefreshBlockPlan.shape B).stride start

private theorem reports_charge (V : SelectedLevel B f hf) (K : Layout) (m : Memory w) (a b : ℕ) :
    RAMBuckets.cost Report.probes (reports V K a b m) = ScheduledRates.headerRate K.shape
      (Scalars.ofOrigin V.origin) := by
  have x := publisherCounts (inputRow V) (scalarPorts (header w K a)) (header w K a) m
  have y := publisherCounts (outputRow V) (scalarPorts (header w K b)) (header w K a)
    (inputMemory V K a m)
  have z := publisherCounts (DescriptorHeads.publisher K.shape)
    (headPorts (header w K b) (header w K 0)) 0 (outputMemory V K a b m)
  change (1 + _) + ((1 + _) + ((1 + _) + 0)) = _
  simp only [scalarReport,headReport]
  rw [x.2.1,y.2.1,z.2.1]
  exact (by simp only [ScheduledRates.headerRate,inputRow,outputRow,Nat.add_assoc,Nat.add_zero])

theorem header_charge (m : Memory w) (a b : ℕ) :
    RAMBuckets.cost Report.probes (reports v L a b m) = ScheduledRates.headerRate
      (BlockProgram.geometry B) role :=
  reports_charge B f hf v L m a b

private theorem next_window :
    (hwin).before.length + 3 = (pwin).before.length := by
  change (BlockGroups.refresh B 0).before.length + 3 = (BlockGroups.refresh B 1).before.length
  rw [BlockGroups.refresh_offset,BlockGroups.refresh_offset]
  rfl

set_option maxHeartbeats 900000 in
-- The two packet groups share dependent representations of the old and successor headers.
theorem run_oai (termCap cap : ℕ) (m : Memory w) (n : ℕ) (ht : t < blocks) (size : X.positions ≤
    positions)
    (fit : endAddress L < 2 ^ w) (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory - 1).val = (levelWords L : Word w))
    (headerClock : scanCap scr (ScheduledRates.headerCap (BlockProgram.geometry B) role) ≤ cap)
    (termClock : scanCap scr (max 64 termCap) ≤ cap) (current : CurrentGraph.Current L cur X n m)
    (sites : X.positions < 2 ^ w) (degree : slotDegree S < 2 ^ w)
    (width : 2 ^ S.portExponent * X.maxWireWidth < 2 ^ w) (pos : 0 < termCap) :
    ∃ hs ds, Before B f hf base positions blocks t X cap m hs ds := by
  obtain ⟨oi,ni,hs,old,new,hgroup,hlabels,hl,quiet,hsub,rep,oldBank,newBank⟩ :=
    RefreshHeaders.install B f hf base positions blocks t X c₀ [] m n cap ht size fit rows pitch
      headerClock
      current sites degree
  let mid := post m hs
  have hm : mid = finalMemory v L oi ni m := by
    change after m (eventLog (hs.flatMap SourceWalk.Packet.reports)) = _
    rw [hl,reports_after]
  have Hfit := (levelStart_mono L (Nat.zero_le _)).trans_lt fit
  have low := Window.lowCells (A := scr) L base rfl rfl Hfit
  have oLe := levelStart_mono L (Nat.zero_le oi.val)
  have nLe := levelStart_mono L (Nat.zero_le ni.val)
  have lowEq (a : ℕ) (ha : a < levelStart L 0) : mid a = m a := by
    rw [hm]
    exact hsub.outside a (.inl (ha.trans_le oLe)) (.inl (ha.trans_le nLe)) (.inl (by omega))
  have mr := (lowEq _ low.1).trans rows
  have mp := (lowEq _ low.2).trans pitch
  have curr : LevelFields.Published L cur v (Scalars.ofOrigin (v).origin).expanderDegree mid := by
    rw [← old,hm]; exact hsub.input
  rw [old] at rep oldBank
  rw [new] at newBank
  have hr := PublishedHeads.level_room B base positions blocks t S.steps ht le_rfl fit
  have head : RefreshCore.Header (Fintype.card X.Base) g (levelStart L cur) start T mid :=
    RefreshCore.Header.ofPublished curr oldBank rfl (by change 0 < 6; decide) (by omega)
  obtain ⟨ds,dgroup,dlabels,prep⟩ := RefreshPrepare.install B base positions blocks t X termCap
    cap mid
    ht size fit mr mp termClock head rep width pos
  have hlen : hs.length = 3 := by
    have card : (hwin).indices.length = 3 := by
      rw [Window.indices,List.length_ofFn]
      exact BlockHeaderPlan.substep_length ..
    exact (List.length_map _).symm.trans ((congrArg List.length hlabels).trans card)
  have offsetEq : offset + hs.length = (scr).initial.length + t * (scr).block.length +
    (pwin).before.length := by
    rw [hlen,Nat.add_assoc,next_window]
  have both := hgroup.append (offsetEq.symm ▸ dgroup)
  have dataMem : post m (hs ++ ds) = after mid (eventLog (log ds)) := post_append ..
  have span : levelStart L cur + 66 ≤ start := by
    change _ ≤ levelStart L cur + 66 + 6 * slotCapacity L; omega
  have endOf := (BlockLevelFit.refresh B base.val positions blocks oi rfl X size fit).1.next
  rw [old] at endOf
  change (PortRefresh.Allocation.plan X (S.degreeExponent 0) (RefreshBlockPlan.shape B).dH
    (RefreshBlockPlan.shape B).ties (RefreshBlockPlan.shape B).stride (start + 0 * tableWords
      L)).stop ≤
    levelStart L (cur + 1) at endOf
  simp only [Nat.zero_mul,Nat.add_zero,show cur + 1 = nxt by omega] at endOf
  have keep (a : ℕ) (away : a < start ∨ levelStart L nxt ≤ a) : post m (hs ++ ds) a = mid a := by
    rw [dataMem]
    exact after_outside mid prep.writes (by
      intro hit
      change start ≤ a ∧ a < (P).stop at hit
      omega)
  have lower := levelStart_mono L (Nat.zero_le (cur))
  have hhead := head.keep (fun i hi ↦ keep _ (.inl (by omega)))
  have ho := oldBank.keep (m' := post m (hs ++ ds)) (fun i hi ↦ keep _ (.inl
    (by change i < 66 at hi; omega)))
  have hn := newBank.keep (m' := post m (hs ++ ds)) (fun i _ ↦ keep _ (.inr (Nat.le_add_right ..)))
  have paths : (hs ++ ds).flatMap (fun p ↦ p.stage.choices) = List.replicate (3 +
    (log ds).length) [] := by
    rw [PublishedHeads.chronological_tapes m _ both.chronological,List.flatMap_append,hl,
      branchPaths,
      List.map_append,← branchPaths,← branchPaths,quiet,prep.quiet,List.replicate_add]
    rfl
  have ol : cur < (L).levels := old ▸ oi.isLt
  have nl : nxt < (L).levels := new ▸ ni.isLt
  have so : oi = (⟨cur,ol⟩ : Fin (L).levels) := Fin.ext old
  have sn : ni = (⟨nxt,nl⟩ : Fin (L).levels) := Fin.ext new
  refine ⟨hs,ds,both,by rw [List.map_append,hlabels,dlabels],old ▸ new ▸ hl,ol,nl,so ▸ sn ▸ hsub,
    curr,head,rep,oldBank,newBank,mp,mr,prep,hhead,ho,hn,
    (keep _ (.inl (by omega))).trans mp,(keep _ (.inl (by omega))).trans mr,
    ScheduledTrace.packet_quiet_of_flat paths,?_⟩
  change RAMBuckets.cost Report.probes ((hs ++ ds).flatMap SourceWalk.Packet.reports) = _
  rw [List.flatMap_append,hl,RAMBuckets.cost_append,header_charge,prep.charge]

end CompressorRecords.RefreshBefore

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.RefreshBefore.run_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.RefreshBefore.run_oai.{u_1, u_2}
