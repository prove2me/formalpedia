-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.Build.core_access
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:51.850096+00:00
-- url     : https://prove2.me/submissions/e97a8d45-e98e-4a6e-b170-04bce78ba587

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
import Definitions.hex_e2.hex_fa.Def_OAIQ684E037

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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
-- module Solutions.OAIQ684.VPVNP_CompressorLogAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Read and write bounds for native report lists

The bounds compose when report lists are concatenated. A scan that writes
one cell at each ordinal accesses exactly its addressed column.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM SourceTransport
open scoped Fin.CommRing

variable {w : ℕ}

theorem LogAccess.mono {rd wr rd' wr' : ℕ → Prop} {rs : List (Report w)}
    (r : LogAccess rd wr rs) (reads : ∀ x, rd x → rd' x) (writes : ∀ x, wr x → wr' x) :
    LogAccess rd' wr' rs := ⟨fun a v h ↦ reads _ (r.1 a v h), fun a v h ↦ writes _ (r.2 a v h)⟩

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordPreimages
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBlockPlanner
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

end CompressorRecords.BlockPlanner

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlicePreparation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

/-- In particular every cell in a previous or subsequent level's disjoint interval
keeps its value through this pass. -/
theorem collectPreimages_frame {pub : Fin 6 → Word w} (regions : RowRegions pub)
    {mem : Memory w} {k steps : ℕ} {rs : List (Report w)}
    (hrun : runSegment ((template collectPreimage 3).instantiate w pub).program 23
      (some (Fin.ofNat (2^w) k)) mem (List.replicate steps []) = some rs) :
    endState (some (Fin.ofNat (2^w) k)) rs = some (Fin.ofNat (2^w) (k+steps)) ∧
      ∀ addr, addr < (pub 3).val ∨ (pub 5).val + (pub 2).val * (pub 4).val ≤ addr →
        after mem (eventLog rs) addr = mem addr := by
  obtain ⟨hs, hf⟩ := collectPreimages_cursor_frame regions hrun
  refine ⟨hs, fun addr h => hf addr ?_⟩
  have hc := regions.countsBeforeRows
  unfold OutsidePreimageWrites
  omega

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inverting a rectangular endpoint table in external RAM

The input is indexed by ordered incidence and gives the absolute endpoint field of
that incidence. One burst call reads this field and stores the incidence index at
that field in the inverse table. An injective input can leave holes in the inverse
table. The pass preserves every hole as well as all memory outside the table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotScatter

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w n capacity : ℕ}

theorem visit_native (pub : Fin 2 → Word w) (mem : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w pub
    execute M.program 10 (M.program.start i) mem [] =
      some ⟨events pub i (mem (pub 0 + i).val), some (i + 1)⟩ := by
  change execute ((template visit 0).instantiate w pub).program (1 + visit.length)
    ⟨_, i, fun _ => 0, fun _ => 0⟩ mem [] = _
  rw [execute_template, run_eq_trace]
  rfl

private theorem address_val (base : Word w) {limit : ℕ} (fit : base.val + limit ≤ 2^w)
    (i : Fin limit) : (base + Fin.ofNat (2^w) i.val).val = base.val + i.val := by
  have hi := i.isLt
  rw [Fin.val_add, Fin.val_ofNat, Nat.mod_eq_of_lt (show i.val < 2^w by omega), Nat.mod_eq_of_lt (by omega)]

private theorem word_succ (k : ℕ) : Fin.ofNat (2^w) k + 1 = Fin.ofNat (2^w) (k+1) := by
  apply Fin.ext
  simp [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem prefix_step {pub : Fin 2 → Word w} (regions : Regions pub n capacity)
    (field : Fin n ↪ Fin capacity) {initial mem : Memory w} (i : Fin n)
    (stored : ∀ j : Fin n, initial ((pub 0).val + j.val) = Fin.ofNat _ (field j).val)
    (prior : Prefix (pub 1).val field initial mem i.val) :
    let idx := Fin.ofNat (2^w) i.val
    let v := Fin.ofNat (2^w) (field i).val
    mem (pub 0 + idx).val = v ∧
      Prefix (pub 1).val field initial (after mem (events pub idx v)) (i.val+1) := by
  intro idx v
  have ha := address_val (pub 0) regions.fieldsFit i
  have hd : (pub 1 + v).val = (pub 1).val + (field i).val :=
    address_val (pub 1) regions.inverseFit (field i)
  have hm : after mem (events pub idx v) = writeMemory mem (pub 1 + v) idx := rfl
  refine ⟨?_, ?_⟩
  · rw [ha, prior.frame, stored]
    intro j _
    have hi := i.isLt
    have hj := (field j).isLt
    rcases regions.disjoint with h | h <;> omega
  · rw [hm]
    constructor
    · intro j hj
      by_cases he : j = i
      · subst j; rw [writeMemory, hd, ite_eq_left rfl]
      · have hne : (field j).val ≠ (field i).val := fun h => he (field.injective (Fin.ext h))
        have hv : j.val ≠ i.val := fun h => he (Fin.ext h)
        simpa only [writeMemory, hd, Nat.add_left_cancel_iff, ite_eq_right hne] using prior.inverse j (by omega)
    · intro addr h
      have hhead := h i (Nat.lt_succ_self _)
      simpa only [writeMemory, hd, ite_eq_right hhead] using prior.frame addr (fun j hj => h j (by omega))

private theorem run_from {pub : Fin 2 → Word w} (regions : Regions pub n capacity)
    (field : Fin n ↪ Fin capacity) {initial : Memory w}
    (stored : ∀ i : Fin n, initial ((pub 0).val + i.val) = Fin.ofNat _ (field i).val)
    (k steps : ℕ) (mem : Memory w) (prior : Prefix (pub 1).val field initial mem k)
    (bound : k + steps ≤ n) :
    let M := (template visit 0).instantiate w pub
    let state := some (Fin.ofNat (2^w) k)
    ∃ rs, runSegment M.program 10 state mem (List.replicate steps []) = some rs ∧
      endState state rs = some (Fin.ofNat _ (k+steps)) ∧
      Prefix (pub 1).val field initial (after mem (eventLog rs)) (k+steps) ∧
      rs.length = steps ∧ (∀ r ∈ rs, r.events.length = 9 ∧ r.probes = 2) ∧
      RAMBuckets.cost Report.probes rs = 3 * steps := by
  induction steps generalizing k mem with
  | zero => exact ⟨[], rfl, rfl, prior, rfl, by simp, rfl⟩
  | succ steps ih =>
    let i : Fin n := ⟨k, by omega⟩
    let idx := Fin.ofNat (2^w) k
    let v := Fin.ofNat (2^w) (field i).val
    let es := events pub idx v
    let r : Report w := ⟨es, some (idx+1)⟩
    obtain ⟨hread, hnext⟩ := prefix_step regions field i stored prior
    obtain ⟨rs, hrun, hstate, hmem, hlen, hwork, hcost⟩ :=
      ih (k+1) (after mem es) hnext (by omega)
    have hstart : idx + 1 = Fin.ofNat _ (k+1) := word_succ k
    have harr : k + 1 + steps = k + (steps + 1) := by omega
    refine ⟨r :: rs, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
    · rw [List.replicate_succ, runSegment, visit_native, hread]
      simpa only [hstart, Option.map_some, idx, v, r, es] using
        congrArg (Option.map (r :: ·)) hrun
    · change endState (some (idx+1)) rs = _
      rwa [hstart, ← harr]
    · change Prefix _ field initial ((es ++ eventLog rs).foldl update mem) _
      rw [List.foldl_append, ← harr]
      exact hmem
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact ⟨rfl, rfl⟩
      · exact hwork t h
    · rw [RAMBuckets.cost, show r.probes = 2 from rfl, hcost, Nat.mul_succ]
      omega

/-- The complete scatter pass constructs the inverse at every occupied endpoint
field, returns the end cursor, and preserves all other cells. It spends exactly
three calls-plus-probes units per incidence, with ten instructions of fuel per call. -/
theorem run {pub : Fin 2 → Word w} (regions : Regions pub n capacity)
    (field : Fin n ↪ Fin capacity) (mem : Memory w)
    (stored : ∀ i : Fin n, mem ((pub 0).val + i.val) = Fin.ofNat _ (field i).val) :
    let M := (template visit 0).instantiate w pub
    ∃ rs, runSegment M.program 10 (some 0) mem (List.replicate n []) = some rs ∧
      endState (some 0) rs = some (Fin.ofNat (2^w) n) ∧
      (∀ i : Fin n, after mem (eventLog rs) ((pub 1).val + (field i).val) = Fin.ofNat _ i.val) ∧
      (∀ addr, (∀ i : Fin n, addr ≠ (pub 1).val + (field i).val) →
        after mem (eventLog rs) addr = mem addr) ∧
      rs.length = n ∧ (∀ r ∈ rs, r.events.length = 9 ∧ r.probes = 2) ∧
      RAMBuckets.cost Report.probes rs = 3 * n := by
  have h0 : Prefix (pub 1).val field mem mem 0 := ⟨by simp, fun _ _ => rfl⟩
  obtain ⟨rs, hrun, hstate, hmem, hlen, hwork, hcost⟩ := run_from regions field stored 0 n mem h0 (by simp)
  rw [Nat.zero_add] at hstate hmem
  exact ⟨rs, hrun, hstate, fun i => hmem.inverse i i.isLt,
    fun addr h => hmem.frame addr (fun i _ => h i), hlen, hwork, hcost⟩

end CompressorRecords.SlotScatter

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filling the local slot arrays in address order

A scan over absolute endpoint fields visits each genuine arc in relative-key
order, followed by the padding arcs. Nonexistent mixed-radix IDs are each
sent to a separate unused row, so the scan requires no preliminary compacting
pass. Each real row then contains the absolute field addresses in slot order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotSchedule

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {E : Type*} {A B w : ℕ} (D : Directory E A B)

private theorem Directory.real (e : E) : D.destination (D.address e) = (D.owner e).castAdd A := by
  rw [Directory.destination, (D.decode_eq_some _ _).mpr rfl]
  rfl

private theorem Directory.real_iff (a : Fin A) (b : Fin B) :
    D.destination a = b.castAdd A ↔ ∃ e, D.address e = a ∧ D.owner e = b := by
  change finSumFinEquiv _ = finSumFinEquiv (.inl b) ↔ _
  rw [finSumFinEquiv.injective.eq_iff]
  cases h : D.decode a with
  | none =>
    constructor
    · simp
    · rintro ⟨e, he, _⟩; simpa [h] using (D.decode_eq_some a e).mpr he
  | some e =>
    constructor
    · intro he; exact ⟨e, (D.decode_eq_some a e).mp h, Sum.inl.inj he⟩
    · rintro ⟨x, hx, hx'⟩
      obtain rfl := Option.some.inj (h.symm.trans ((D.decode_eq_some a x).mpr hx))
      exact congrArg Sum.inl hx'

private theorem Directory.hole_eq (a h : Fin A) (ha : D.destination a = h.natAdd B) : a = h := by
  change finSumFinEquiv _ = finSumFinEquiv (.inr h) at ha
  have he := finSumFinEquiv.injective ha
  cases hd : D.decode a <;> simp [hd] at he
  exact he

private theorem owner_eq (hA : A ≤ 2 ^ w) (hB : B+A ≤ 2^w) (i : Fin A) :
    (D.wordOwner (Fin.ofNat (2^w) i.val)).val = (D.destination i).val :=
  encodedPlacement_eq _ _ _ hA hB i

/-- Among the fields scanned before cursor `k`, the real entries of row `b`
are exactly the identified endpoints in that row with address below `k`. -/
theorem real_prefix_length [Fintype E] (hA : A ≤ 2^w) (hB : B+A ≤ 2^w) (b : Fin B)
    (k : ℕ) (hk : k ≤ A) :
    (preimagePrefix D.wordOwner (Fin.ofNat (2^w) b.val) k).length =
      Fintype.card {e // D.owner e = b ∧ (D.address e).val < k} := by
  rw [preimagePrefix_card]
  let I := {i : Fin k // D.wordOwner (Fin.ofNat (2^w) i.val) = Fin.ofNat (2^w) b.val}
  let J := {e // D.owner e = b ∧ (D.address e).val < k}
  have iffOwner (i : Fin k) : D.wordOwner (Fin.ofNat (2^w) i.val) = Fin.ofNat (2^w) b.val ↔
      D.destination (i.castLE hk) = b.castAdd A := by
    have hn := owner_eq D hA hB (i.castLE hk)
    change (D.wordOwner (Fin.ofNat (2^w) i.val)).val = _ at hn
    rw [Fin.ext_iff, Fin.ext_iff, hn]
    change _ = b.val % (2^w) ↔ _ = b.val
    rw [Nat.mod_eq_of_lt (b.isLt.trans_le (by omega))]
  let f (e : J) : I := ⟨⟨(D.address e.val).val, e.prop.2⟩, (iffOwner _).mpr
    (by simpa [e.prop.1] using D.real e.val)⟩
  refine (Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · intro x y he; exact Subtype.ext (D.address.injective (Fin.ext (congrArg (fun i : I ↦ i.val.val) he)))
  · intro i
    obtain ⟨e, ha, ho⟩ := (D.real_iff _ b).mp ((iffOwner i.val).mp i.prop)
    have ha' : (D.address e).val = i.val.val := congrArg Fin.val ha
    exact ⟨⟨e, ho, ha' ▸ i.val.isLt⟩, Subtype.ext (Fin.ext ha')⟩

private theorem capacity [Fintype E] {deg : ℕ} (hdeg : 0 < deg)
    (hcount : ∀ b, Fintype.card {e // D.owner e = b} ≤ deg) (hA : A ≤ 2^w) (hB : B+A ≤ 2^w)
    (u : Word w) (hu : u.val < B+A) : (preimagePrefix D.wordOwner u A).length ≤ deg := by
  let b : Fin (B+A) := ⟨u.val, hu⟩
  have he : Fin.ofNat (2^w) b.val = u := Fin.ext (Nat.mod_eq_of_lt u.isLt)
  have hlen := encodedPlacement_rowLength (Equiv.refl (Fin A)) (Equiv.refl (Fin (B+A))) D.destination hA hB b
  change (preimagePrefix D.wordOwner (Fin.ofNat (2^w) b.val) A).length = _ at hlen
  rw [← he, hlen]
  obtain ⟨v | a, hb⟩ := (@finSumFinEquiv B A).surjective b
  · rw [← hb]
    have bij : {e // D.owner e = v} ≃ {i // D.destination i = v.castAdd A} :=
      Equiv.ofBijective (fun e ↦ ⟨D.address e.val, (D.real e.val).trans (congrArg (Fin.castAdd A) e.prop)⟩)
        ⟨fun _ _ h ↦ Subtype.ext (D.address.injective (congrArg Subtype.val h)),
          fun i ↦ by
            obtain ⟨e, ha, ho⟩ := (D.real_iff i.val v).mp i.prop
            exact ⟨⟨e,ho⟩, Subtype.ext ha⟩⟩
    exact (Fintype.card_congr bij).symm.le.trans (hcount v)
  · rw [← hb]
    apply le_trans _ hdeg
    apply Fintype.card_le_one_iff_subsingleton.mpr
    exact ⟨fun x y ↦ Subtype.ext ((D.hole_eq x.val a x.prop).trans (D.hole_eq y.val a y.prop).symm)⟩

private theorem parameter_values {base deg : ℕ} (hfit : base+A+(B+A)+(B+A)*deg < 2^w)
    (hdeg : deg < 2^w) :
    let p := parameters w base A B deg
    (p 0).val = A ∧ (p 1).val = base ∧ (p 2).val = B+A ∧ (p 3).val = base+A ∧
      (p 4).val = deg ∧ (p 5).val = base+A+(B+A) := by
  dsimp [parameters, Fin.ofNat]
  repeat' apply And.intro
  all_goals apply Nat.mod_eq_of_lt; omega

/-- A complete sequence of native append calls fills all rows. Empty row
counters are the only initialization needed beyond the selected owner stream. -/
theorem fill_run [Fintype E] {base deg : ℕ} (hdeg : 0 < deg) (hdw : deg < 2^w)
    (hcount : ∀ b, Fintype.card {e // D.owner e = b} ≤ deg)
    (hfit : base+A+(B+A)+(B+A)*deg < 2^w) (mem : Memory w)
    (howners : ∀ i : Word w, i.val < A → mem (base + i.val) = D.wordOwner i)
    (hzero : ∀ u : Word w, u.val < B+A → mem (base+A+u.val) = 0) :
    let p := parameters w base A B deg
    let M := (template collectPreimage 3).instantiate w p
    ∃ rs, runSegment M.program 23 (some 0) mem (List.replicate A []) = some rs ∧
      PreimagesAt p D.wordOwner (after mem (eventLog rs)) A ∧ rs.length = A ∧
      RAMBuckets.cost (fun r : Report w ↦ countProbes r.events) rs = 5 * A ∧
      ∀ r ∈ rs, r.events.length = 22 := by
  intro p M
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := parameter_values (A := A) (B := B) hfit hdw
  change (p 0).val = A at h0
  change (p 1).val = base at h1
  change (p 2).val = B+A at h2
  change (p 3).val = base+A at h3
  change (p 4).val = deg at h4
  change (p 5).val = base+A+(B+A) at h5
  have reg : RowRegions p := ⟨by rw [h1,h0,h3], by rw [h3,h2,h5], by rw [h5,h2,h4]; omega⟩
  have start : PreimagesAt p D.wordOwner mem 0 := by
    constructor
    · intro i hi
      change i.val < (p 0).val at hi
      rw [h0] at hi
      simpa [ownerAt, Fin.val_add, h1, Nat.mod_eq_of_lt (by omega : base + i.val < 2^w)] using howners i hi
    · intro u hu
      change u.val < (p 2).val at hu
      rw [h2] at hu
      simp [rowRepresents, countAt, Fin.val_add, h3, Nat.mod_eq_of_lt (by omega : base+A+u.val < 2^w),
        hzero u hu, preimagePrefix]
      exact fun i => i.elim0
  have legal (i : Word w) (hi : i < p 0) : D.wordOwner i < p 2 := by
    change i.val < (p 0).val at hi
    let j : Fin A := ⟨i.val, h0 ▸ hi⟩
    have he : Fin.ofNat (2^w) j.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    change (D.wordOwner i).val < (p 2).val
    rw [← he, owner_eq D (by omega) (by omega) j, h2]; exact (D.destination j).isLt
  have cap (v : Word w) (hv : v < p 2) : (preimagePrefix D.wordOwner v (p 0).val).length ≤ (p 4).val := by
    rw [h0,h4]; exact capacity D hdeg hcount (by omega) (by omega) v (h2 ▸ hv)
  obtain ⟨rs, hr, ha, hl, hw⟩ := collectPreimages_run reg legal cap start A (by rw [h0]; omega)
  exact ⟨rs, hr, by simpa only [Nat.zero_add] using ha, hl, (preimagePass_cost (fun q hq ↦ (hw q hq).2)).trans (by rw [hl]),
    fun q hq ↦ (hw q hq).1⟩

/-- The entry indexed by the number of earlier incident fields is exactly
this field. This read uses a single directly addressed cell in the filled array. -/
theorem stored_at_rank [Fintype E] (p : Fin 6 → Word w) (mem : Memory w)
    (hA : A ≤ 2^w) (hB : (p 2).val = B+A) (h : PreimagesAt p D.wordOwner mem A) (e : E) :
    let owner := Fin.ofNat (2^w) (D.owner e).val
    let rank := Fintype.card {x // D.owner x = D.owner e ∧ D.address x < D.address e}
    mem ((rowAt p owner).val + rank) = Fin.ofNat (2^w) (D.address e).val := by
  intro owner rank
  have hsum : B+A < 2^w := hB ▸ (p 2).isLt
  have ho : owner.val = (D.owner e).val := Nat.mod_eq_of_lt ((D.owner e).isLt.trans_le (by omega))
  have hb : owner < p 2 := by change owner.val < (p 2).val; rw [ho,hB]; have := (D.owner e).isLt; omega
  let j := (D.address e).val
  let id := Fin.ofNat (2^w) j
  have howner : D.wordOwner id = owner := Fin.ext (by rw [owner_eq D hA hsum.le (D.address e), D.real, ho]; rfl)
  have hlen : (preimagePrefix D.wordOwner owner j).length = rank :=
    real_prefix_length D hA hsum.le (D.owner e) j (D.address e).isLt.le
  have hstep : preimagePrefix D.wordOwner owner (j+1) = preimagePrefix D.wordOwner owner j ++ [id] := by
    simp only [preimagePrefix, List.range_succ, List.map_append, List.map_singleton, List.filter_append,
      List.filter_cons, List.filter_nil, beq_iff_eq]
    rw [ite_eq_left howner]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ A from (D.address e).isLt)
  have pref : preimagePrefix D.wordOwner owner (j+1) <+: preimagePrefix D.wordOwner owner A := by
    conv_rhs => arg 3; rw [hn]
    conv_rhs => rw [preimagePrefix, List.range_add, List.map_append, List.filter_append]
    exact List.prefix_append _ _
  rw [hstep] at pref
  have hi : rank < (preimagePrefix D.wordOwner owner j ++ [id]).length := by simp [hlen]
  have hg := pref.getElem hi
  rw [List.getElem_append_right hlen.le] at hg
  simp only [hlen, Nat.sub_self, List.getElem_cons_zero] at hg
  exact (h.rows owner hb).2 ⟨rank, hi.trans_le pref.length_le⟩ |>.trans hg.symm

/-- Every cell of the real rectangular array holds its designated absolute
endpoint field. The spare rows for holes follow the entire real array. -/
theorem rectangular_rows [Fintype E] (base deg : ℕ) (hc : ∀ b, Fintype.card {e // D.owner e = b} = deg)
    (hfit : base+A+(B+A)+(B+A)*deg < 2^w) (hdw : deg < 2^w) (m : Memory w)
    (h : PreimagesAt (parameters w base A B deg) D.wordOwner m A) (j : Fin (B*deg)) :
    m (base+A+(B+A) + j.val) = Fin.ofNat _ (D.address ((sortedFields D deg hc).symm j)).val := by
  let p := parameters w base A B deg
  obtain ⟨_,_,h2,_,h4,h5⟩ := parameter_values (A := A) (B := B) hfit hdw
  obtain ⟨e, rfl⟩ := (sortedFields D deg hc).surjective j
  rw [Equiv.symm_apply_apply]
  let u := Fin.ofNat (2^w) (D.owner e).val
  have hu : u.val = (D.owner e).val := Nat.mod_eq_of_lt ((D.owner e).isLt.trans_le (by omega))
  have hl := Nat.mul_le_mul_right deg ((D.owner e).isLt.le.trans (Nat.le_add_right B A))
  have hrow : (rowAt p u).val = base+A+(B+A) + (D.owner e).val * deg := by
    rw [rowAt, Fin.val_add, Fin.val_mul, hu, show (p 4).val = deg from h4,
      show (p 5).val = _ from h5, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hs := stored_at_rank D p m (by omega) h2 h e
  change m ((rowAt p u).val + _) = _ at hs
  rw [hrow] at hs
  rw [sortedFields_val, Nat.mul_comm deg, Nat.add_comm (Fintype.card _), ← Nat.add_assoc]
  exact hs

/-- First fill the rectangular rows, then invert only the real rows. The
scatter pass starts with the physical post-memory of the population pass.
The two final tables agree on every occupied field. -/
theorem build_tables [Fintype E] {base deg : ℕ} (hdeg : 0 < deg) (hdw : deg < 2^w)
    (hc : ∀ b, Fintype.card {e // D.owner e = b} = deg)
    (hfit : base+A+(B+A)+(B+A)*deg+A < 2^w) (mem : Memory w)
    (howners : ∀ i : Word w, i.val < A → mem (base + i.val) = D.wordOwner i)
    (hzero : ∀ u : Word w, u.val < B+A → mem (base+A+u.val) = 0) :
    let p := parameters w base A B deg
    let q := scatterParameters w base A B deg
    let M := (template collectPreimage 3).instantiate w p
    let S := (template SlotScatter.visit 0).instantiate w q
    let rows := base+A+(B+A)
    let inverse := rows+(B+A)*deg
    ∃ rs ss, runSegment M.program 23 (some 0) mem (List.replicate A []) = some rs ∧
      runSegment S.program 10 (some 0) (after mem (eventLog rs)) (List.replicate (B*deg) []) = some ss ∧
      Tables D deg rows inverse hc (after (after mem (eventLog rs)) (eventLog ss)) ∧
      endState (some 0) rs = some (Fin.ofNat (2^w) A) ∧ endState (some 0) ss = some (Fin.ofNat _ (B*deg)) ∧
      (∀ a, a < base+A ∨ inverse+A ≤ a → after (after mem (eventLog rs)) (eventLog ss) a = mem a) ∧
      rs.length = A ∧ ss.length = B*deg ∧
      RAMBuckets.cost Report.probes rs + RAMBuckets.cost Report.probes ss = 5*A + 3*(B*deg) ∧
      (∀ r ∈ rs, r.events.length = 22) ∧ ∀ r ∈ ss, r.events.length = 9 := by
  intro p q M S rows inverse
  obtain ⟨rs, hrun, hrows, hlen, hcost, hwork⟩ := fill_run D hdeg hdw (fun b ↦ (hc b).le)
    (base := base) (by omega) mem howners hzero
  let m := after mem (eventLog rs)
  let f := (sortedFields D deg hc).symm.toEmbedding.trans D.address
  have hr : (q 0).val = rows := Nat.mod_eq_of_lt (by omega)
  have hi : (q 1).val = inverse := Nat.mod_eq_of_lt (by omega)
  have hrect : rows+B*deg ≤ inverse := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right B A)) rows
  have reg : SlotScatter.Regions q (B*deg) A := by
    refine ⟨?_, ?_, Or.inl ?_⟩
    · rw [hr]; exact hrect.trans (hi ▸ (q 1).isLt.le)
    · rw [hi]; exact hfit.le
    · rw [hr,hi]; exact hrect
  have stored (j : Fin (B*deg)) : m ((q 0).val + j.val) = Fin.ofNat _ (f j).val := by
    rw [hr]
    exact rectangular_rows D base deg hc (by omega) hdw m hrows j
  obtain ⟨ss, hscatter, hcursor, hbyField, hframe, hlen', hwork', hcost'⟩ := SlotScatter.run reg f m stored
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := parameter_values (A := A) (B := B) (base := base) (deg := deg)
    (by omega : base+A+(B+A)+(B+A)*deg < 2^w) hdw
  have rowReg : RowRegions p := ⟨by rw [h1,h0,h3], by rw [h3,h2,h5], by rw [h5,h2,h4]; omega⟩
  obtain ⟨hfillCursor, hfillFrame⟩ := collectPreimages_frame (k := 0) rowReg hrun
  change endState (some 0) rs = some (Fin.ofNat (2^w) (0+A)) at hfillCursor
  refine ⟨rs, ss, hrun, hscatter, ⟨?_, ?_⟩, by simpa only [Nat.zero_add] using hfillCursor, hcursor, ?_, hlen, hlen', by rw [hcost', ← hcost]; rfl, hwork,
    fun r hr ↦ (hwork' r hr).1⟩
  · intro e
    let j := sortedFields D deg hc e
    have hj : f j = D.address e := congrArg D.address ((sortedFields D deg hc).symm_apply_apply e)
    have hpres := hframe (rows+j.val) (fun x ↦ by rw [hi]; have := j.isLt; omega)
    exact hpres.trans (by simpa only [hr,hj] using stored j)
  · intro e
    let j := sortedFields D deg hc e
    have hj : f j = D.address e := congrArg D.address ((sortedFields D deg hc).symm_apply_apply e)
    simpa only [hi,hj] using hbyField j
  · intro a ha
    have hs := hframe a (fun j ↦ by rw [hi]; have := (f j).isLt; omega)
    exact hs.trans (hfillFrame a (by rw [h3,h5,h2,h4]; omega))

end CompressorRecords.SlotSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBaseLookup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extracting the base target and lane displacement from the endpoint arrays

The packed graph is a lift. At source lane zero the destination lane is the
base arc displacement. Unpacking the destination rectangular slot therefore
recovers both base-table words needed by the next substep, for real and dummy
arcs alike.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotSchedule

open Compression Compression.PackingData Compression.SurvivingSlots Slots BurstRAM

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

theorem baseId_atLane (layout : Bool) (z : PaddedId (V × Tag) (Id P.BaseMotif subdiv) pad) (g : L) :
    paddedBaseId P subdiv (atLane P subdiv layout z g) = z := by
  cases z with
  | inl a =>
    let e := P.survivingLaneEquiv layout subdiv
    have hb (i : Id P.Motif subdiv) : (e i).1 = baseId P subdiv i := by cases i; rfl
    change Sum.inl (baseId P subdiv (e.symm (a,g))) = _
    rw [← hb, e.apply_symm_apply]
  | inr p => rfl

theorem endpoints_atLane (layout : Bool) (z : PaddedId (V × Tag) (Id P.BaseMotif subdiv) pad) (g : L) :
    let i := atLane P subdiv layout z g
    let src := paddedSource (endpoint (P.roleBase layout) (sourceRole layout)) z
    let dst := paddedTarget (endpoint (P.roleBase layout) (targetRole layout)) (cycleTags tags) z
    let shift := paddedShift (P.roleDisplacement layout (sourceRole layout) (targetRole layout)) z
    actualEnd P subdiv tags layout false i = (src.1,src.2,g) ∧
      actualEnd P subdiv tags layout true i = (dst.1,dst.2,g+shift) := by
  cases z with
  | inl a => exact P.survivingLane_endpoints layout subdiv a g
  | inr p => exact ⟨rfl, by change (_, _, g) = (_, _, g+0); rw [add_zero]; rfl⟩

private theorem divLow {n : ℕ} (x : Fin n) (h : ℕ) : (x.val+n*h)/n = h := by
  rw [Nat.add_mul_div_left _ _ ((Nat.zero_le x.val).trans_lt x.isLt), Nat.div_eq_of_lt x.isLt, Nat.zero_add]

private theorem modLow {n : ℕ} (x : Fin n) (h : ℕ) : (x.val+n*h)%n = x.val := by
  simp [Nat.mod_eq_of_lt x.isLt]

omit [AddCommGroup Tag] [AddCommGroup L] in
theorem site_val (b : V × Tag) (g : L) : (siteIndex vertices tags lanes (b.1,b.2,g)).val =
    (lanes g).val + nL*(packedCode vertices tags b).val := by
  change (lanes g).val + nL*(tags b.2).val + (J*nL)*(vertices b.1).val =
    (lanes g).val + nL*((tags b.2).val + J*(vertices b.1).val)
  ring

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L] [Module (ZMod 2) Tag]

/-- On each lane-zero source row, the adjacent inverse field supplies the
actual graph's target base-arc index and displacement. -/
theorem base_lookup {w rows inverse : ℕ} (hc : 2 ≤ c) (hφ : P.slots.ValidTagOffsets P.tagShift P.offset)
    (layout : Bool) {degree : ℕ} (hd : survivingDegree d c subdiv ≤ degree) (hJ : 1 < J)
    (hzero : (lanes 0).val = 0) (m : Memory w) (p : (V × Tag) × Fin degree)
    (hfields : RecordCount N J nL d c (degree-survivingDegree d c subdiv) subdiv * 2 ≤ 2^w)
    (hrect : (N*(J*nL)*2)*degree ≤ 2^w) :
    let := P.slotIdentifierOrder vertices tags subdiv
    let I := P.regularizedSlotIndexing hc hφ layout subdiv hd tags hJ
    let D := slotDirectory P subdiv vertices tags lanes layout (pad := degree-survivingDegree d c subdiv)
    let hD := fun b ↦ (slotDirectory_degree P subdiv vertices tags lanes hc layout b).trans (Nat.add_sub_of_le hd)
    let source := laneZeroRow degree nL (baseIndex vertices tags p).val
    let field := m (rows+source)
    let target := m (inverse+(field.val+1))
    Tables D degree rows inverse hD m → source < (N*(J*nL)*2)*degree ∧
      field.val+1 < RecordCount N J nL d c (degree-survivingDegree d c subdiv) subdiv * 2 ∧
      unpackBaseTarget degree nL target.val =
      ((baseIndex vertices tags (I.graph.base.target p)).val, (lanes (I.graph.displacement p)).val) := by
  intro order I D hD source field target tab
  let z := I.outgoing.symm p
  let i := atLane P subdiv layout z 0
  have hz : paddedBaseId P subdiv i = z := baseId_atLane P subdiv layout z 0
  have hsrc : I.outgoing z = p := I.outgoing.apply_symm_apply p
  have hdst : I.incoming z = I.graph.base.target p := (I.match_eq z).symm.trans (congrArg I.graph.base.target hsrc)
  have hshift := (I.displacement_eq z).symm.trans (congrArg I.graph.displacement hsrc)
  have hends := endpoints_atLane P subdiv tags layout z 0
  have hs : actualEnd P subdiv tags layout false i = (p.1.1,p.1.2,0) := by
    have h := (I.src_eq z).symm.trans (congrArg Prod.fst hsrc)
    exact hends.1.trans (congrArg (fun b : V×Tag ↦ (b.1,b.2,(0:L))) h)
  let t := I.graph.base.target p
  let g := I.graph.displacement p
  have ht : actualEnd P subdiv tags layout true i = (t.1.1,t.1.2,g) := by
    have h := (I.dst_eq z).symm.trans (congrArg Prod.fst hdst)
    rw [← h]; exact hends.2.trans (congrArg (fun l : L ↦ (_,_,l)) ((zero_add _).trans hshift))
  let q := siteIndex vertices tags lanes (t.1.1,t.1.2,g)
  have hout : (sortedFields D degree hD (i,0)).val = source := by
    have h := rectangular_slot P subdiv vertices tags lanes hc hφ layout hd hJ i 0
    change (sortedFields D degree hD (i,0)).val = (I.outgoing (paddedBaseId P subdiv i)).2.val +
      degree*(D.owner (i,0)).val at h
    rw [hz,hsrc] at h
    change (sortedFields D degree hD (i,0)).val = p.2.val + degree*(0+2*(siteIndex vertices tags lanes
      (actualEnd P subdiv tags layout false i)).val) at h
    rw [hs, site_val, hzero] at h
    change _ = laneZeroRow degree nL (p.2.val+degree*(packedCode vertices tags p.1).val)
    rw [h,laneZeroRow,divLow,modLow]; ring
  have hinc : (sortedFields D degree hD (i,1)).val = t.2.val+degree*(1+2*q.val) := by
    have h := rectangular_slot P subdiv vertices tags lanes hc hφ layout hd hJ i 1
    change (sortedFields D degree hD (i,1)).val = (I.incoming (paddedBaseId P subdiv i)).2.val +
      degree*(D.owner (i,1)).val at h
    rw [hz,hdst] at h
    change (sortedFields D degree hD (i,1)).val = t.2.val + degree*(1+2*(siteIndex vertices tags lanes
      (actualEnd P subdiv tags layout true i)).val) at h
    simpa only [ht] using h
  have hf : field.val = (D.address (i,0)).val := by
    change (m (rows+source)).val = _
    rw [← hout, tab.bySlot, Fin.val_ofNat, Nat.mod_eq_of_lt ((D.address (i,0)).isLt.trans_le hfields)]
  have hother : (D.address (i,0)).val+1 = (D.address (i,1)).val := by
    change 0 + 2*(arcAddress P subdiv vertices tags lanes _ i).val + 1 =
      1+2*(arcAddress P subdiv vertices tags lanes _ i).val
    omega
  have htarget : target.val = t.2.val+degree*(1+2*q.val) := by
    change (m (inverse+(field.val+1))).val = _
    rw [hf, hother, tab.byField, Fin.val_ofNat, Nat.mod_eq_of_lt ((sortedFields D degree hD (i,1)).isLt.trans_le hrect), hinc]
  have hq : q.val = (lanes g).val+nL*(packedCode vertices tags t.1).val := site_val vertices tags lanes t.1 g
  refine ⟨hout ▸ (sortedFields D degree hD (i,0)).isLt, by rw [hf,hother]; exact (D.address (i,1)).isLt, ?_⟩
  rw [htarget, unpackBaseTarget, divLow, modLow, show (1+2*q.val)/2=q.val from divLow (1 : Fin 2) q.val,
    hq, divLow, modLow]
  change ((packedCode vertices tags t.1).val * degree + t.2.val, _) =
    (t.2.val + degree*(packedCode vertices tags t.1).val, _)
  congr 1; ring

end CompressorRecords.SlotSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBasePass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scanning two output tables of the compressed base graph

The worker at cursor `i` writes the destination base arc and lane displacement
into separate tables. Outside their completed prefixes, all input words retain
their initial values. This lets one lift a single native call to a full scan
with an exact calls-plus-probes count.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotBasePass

open BurstRAM

variable {w : ℕ} {C : Type*}

/-- Successive calls fill both disjoint output intervals in cursor order. -/
theorem run (P : Program w C) (fuel probes ticks base₁ base₂ count : ℕ)
    (value₁ value₂ : ℕ → Word w) (initial : Memory w)
    (fit₁ : base₁ + count ≤ 2 ^ w) (fit₂ : base₂ + count ≤ 2 ^ w)
    (disjoint : base₁ + count ≤ base₂ ∨ base₂ + count ≤ base₁)
    (visit : Visit P fuel probes ticks base₁ base₂ count value₁ value₂ initial) :
    ∃ rs, FilledRun P fuel probes ticks base₁ base₂ count value₁ value₂ initial rs := by
  induction count with
  | zero =>
    exact ⟨[], rfl, rfl, by omega, by omega, fun _ _ _ => rfl, rfl, by simp, by simp [RAMBuckets.cost]⟩
  | succ count ih =>
    obtain ⟨rs, prev⟩ := ih (by omega) (by omega) (by omega)
      (fun i hi => visit i (by omega))
    let mem := after initial (eventLog rs)
    obtain ⟨es, he, hw, hp, ht⟩ := visit count (Nat.lt_succ_self _) mem prev.frame
    let r : Report w := ⟨es, some (Fin.ofNat _ (count + 1))⟩
    have h₁ : (Fin.ofNat (2 ^ w) (base₁ + count)).val = base₁ + count :=
      Nat.mod_eq_of_lt (by omega)
    have h₂ : (Fin.ofNat (2 ^ w) (base₂ + count)).val = base₂ + count :=
      Nat.mod_eq_of_lt (by omega)
    have hm (a : ℕ) : after initial (eventLog (rs ++ [r])) a =
        if a = base₂ + count then value₂ count
        else if a = base₁ + count then value₁ count else mem a := by
      simpa only [eventLog, List.flatMap_append, List.flatMap_singleton, after, List.foldl_append,
        r, mem, writeMemory, h₁, h₂] using congrFun hw a
    refine ⟨rs ++ [r], ?_, ?_, ?_, ?_, ?_, by simp [prev.length], ?_, ?_⟩
    · rw [List.replicate_succ', PrimedSchedule.runSegment_append, prev.executed]
      simp only [Option.bind_some, prev.cursor, runSegment, Option.map_some]
      change (match execute P fuel (P.start (Fin.ofNat _ count)) mem [] with
        | none => none | some t => some [t]).map (rs ++ ·) = some (rs ++ [r])
      rw [he]
      rfl
    · rw [endState_append]
      rfl
    · intro i hi
      rw [hm, ite_eq_right (by omega)]
      by_cases eq : i = count
      · simp [eq]
      · rw [ite_eq_right (by omega)]
        exact prev.first i (by omega)
    · intro i hi
      rw [hm]
      by_cases eq : i = count
      · simp [eq]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        exact prev.second i (by omega)
    · intro a ha hb
      rw [hm, ite_eq_right (by omega), ite_eq_right (by omega)]
      exact prev.frame a (by omega) (by omega)
    · intro t h
      rcases List.mem_append.mp h with h | h
      · exact prev.calls t h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨hp, ht⟩
    · have hprobes : r.probes = probes := hp
      rw [RAMBuckets.cost_append, prev.cost, RAMBuckets.cost, hprobes, RAMBuckets.cost, Nat.mul_succ]
      omega

end CompressorRecords.SlotBasePass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.put_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.Config.store_same _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sequential generation of the endpoint owner table

The genuine-field and padding-field workers each scan a consecutive interval of
endpoint IDs. This pass lifts a single worker's native RAM execution to the
whole interval. The single-call proof may read any cell outside the completed
prefix, since all those cells still contain their initial words.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwnerPass

open BurstRAM

variable {w : ℕ} {C : Type*}

/-- Running the worker with successive persistent cursors fills exactly the
specified interval of the table. Both the probe count and the instruction
trace length per call are exact. -/
theorem run (P : Program w C) (fuel probes ticks base start count : ℕ)
    (value : ℕ → Word w) (initial : Memory w) (fit : base + start + count ≤ 2 ^ w)
    (visit : Visit P fuel probes ticks base start count value initial) :
    ∃ rs, runSegment P fuel (some (Fin.ofNat _ start)) initial (List.replicate count []) = some rs ∧
      endState (some (Fin.ofNat _ start)) rs = some (Fin.ofNat _ (start + count)) ∧
      (∀ i, start ≤ i → i < start + count → after initial (eventLog rs) (base + i) = value i) ∧
      (∀ a, a < base + start ∨ base + start + count ≤ a → after initial (eventLog rs) a = initial a) ∧
      rs.length = count ∧ (∀ r ∈ rs, r.probes = probes ∧ r.events.length = ticks) ∧
      RAMBuckets.cost Report.probes rs = (1 + probes) * count := by
  induction count with
  | zero =>
    exact ⟨[], rfl, rfl, by omega, fun _ _ => rfl, rfl, by simp, by simp [RAMBuckets.cost]⟩
  | succ count ih =>
    obtain ⟨rs, hr, hs, hfilled, hframe, hlen, hwork, hcost⟩ :=
      ih (by omega) (fun i lo hi mem frame => visit i lo (by omega) mem frame)
    let k := start + count
    let mem := after initial (eventLog rs)
    obtain ⟨es, he, hw, hp, ht⟩ :=
      visit k (by dsimp [k]; omega) (by dsimp [k]; omega) mem
        (fun a ha => hframe a (by simpa only [k, Nat.add_assoc] using ha))
    let r : Report w := ⟨es, some (Fin.ofNat _ (k + 1))⟩
    have haddr : (Fin.ofNat (2 ^ w) (base + k)).val = base + k :=
      Nat.mod_eq_of_lt (by dsimp [k]; omega)
    have hm : after initial (eventLog (rs ++ [r])) =
        writeMemory mem (Fin.ofNat _ (base + k)) (value k) := by
      simpa only [eventLog, List.flatMap_append, List.flatMap_singleton, after, List.foldl_append, r,
        mem] using hw
    have hprobes : r.probes = probes := hp
    refine ⟨rs ++ [r], ?_, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
    · rw [List.replicate_succ', PrimedSchedule.runSegment_append, hr]
      simp only [Option.bind_some, hs, runSegment, Option.map_some]
      change (match execute P fuel (P.start (Fin.ofNat _ k)) mem [] with
        | none => none | some t => some [t]).map (rs ++ ·) = some (rs ++ [r])
      rw [he]
      rfl
    · rw [endState_append]
      change some (Fin.ofNat _ (k + 1)) = _
      rw [show k + 1 = start + (count + 1) by dsimp [k]; omega]
    · intro i lo hi
      rw [hm, writeMemory, haddr]
      by_cases eq : i = k
      · simp [eq]
      · rw [ite_eq_right (fun h => eq (Nat.add_left_cancel h))]
        exact hfilled i lo (by dsimp [k] at eq; omega)
    · intro a ha
      rw [hm, writeMemory, haddr, ite_eq_right (by dsimp [k]; omega)]
      exact hframe a (by omega)
    · intro t h
      rcases List.mem_append.mp h with h | h
      · exact hwork t h
      · obtain rfl := List.mem_singleton.mp h
        exact ⟨hp, ht⟩
    · rw [RAMBuckets.cost_append, hcost, RAMBuckets.cost, hprobes, RAMBuckets.cost, Nat.mul_succ]
      omega

end CompressorRecords.SlotOwnerPass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwners
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Computing endpoint owners in absolute field order

A genuine candidate has an edge type, an original base arc, a subdivision index,
an absolute source lane, and an endpoint side. The scan reads one selected role
from the layout table and follows it to the packed site in the original arc
record. Each missing candidate receives its own auxiliary owner. A separate
scan handles the contiguous dummy fields and uses the cyclic next-site table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem genuine_after (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    after m (genuineEvents p m i) = writeMemory m (p 7+i) (genuineOwner p m i) := rfl

theorem genuine_work (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    (genuineEvents p m i).length = 48 ∧ countProbes (genuineEvents p m i) = 5 := ⟨rfl,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem genuine_trace (p : Fin 8 → Word w) (m : Memory w) (i : Word w) (rs : Regs w 16) :
    ∃ rs', trace p i genuine rs m = some (genuineEvents p m i, rs', after m (genuineEvents p m i)) ∧
      rs' 0 = i+1 := by
  simp (config := {decide := true}) [genuine, trace, Op.effect, Function.update, BinaryOp.eval,
    genuineEvents, genuineOwner, roleAddress, oldAddress, subdivAddress, digits, below, select,
    divWord, modWord]
  repeat' apply And.intro
  all_goals rfl

/-- Four table reads and one write compute the next genuine field. -/
theorem genuine_native (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    let M := (template genuine 0).instantiate w p
    execute M.program 49 (M.program.start i) m [] = some ⟨genuineEvents p m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hr⟩ := genuine_trace p m i (fun _ => 0)
  let M := (template genuine 0).instantiate w p
  change execute M.program (1 + genuine.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace, ht]; simp [hr]

theorem dummy_after (p : Fin 3 → Word w) (m : Memory w) (i : Word w) :
    after m (dummyEvents p m i) = writeMemory m (p 2+i) (dummyOwner p m i) := rfl

theorem dummy_work (p : Fin 3 → Word w) (m : Memory w) (i : Word w) :
    (dummyEvents p m i).length = 19 ∧ countProbes (dummyEvents p m i) = 2 := ⟨rfl,rfl⟩

/-- One next-site read and one write compute the dummy field. -/
theorem dummy_native (p : Fin 3 → Word w) (m : Memory w) (i : Word w) :
    let M := (template dummy 0).instantiate w p
    execute M.program 20 (M.program.start i) m [] = some ⟨dummyEvents p m i, some (i+1)⟩ := by
  let M := (template dummy 0).instantiate w p
  change execute M.program (1 + dummy.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace]
  rfl

private theorem div_val (x y : Word w) : (divWord x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)

private theorem mod_val (x y : Word w) : (modWord x y).val = x.val % y.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)

private theorem two_val (hw : 2 < 2^w) : (2 : Word w).val = 2 :=
  Nat.mod_eq_of_lt hw

private theorem below_eq (j n : Word w) (hj : j.val + 1 < 2^w) :
    below j n = if j.val < n.val then 1 else 0 := by
  have hs : (j+1).val = j.val + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2^w), Nat.mod_eq_of_lt hj]
  apply Fin.ext
  simp only [below, div_val, hs]
  by_cases h : j.val < n.val
  · rw [ite_eq_left h, Nat.div_self (Nat.div_pos h (Nat.zero_lt_succ _)),
      Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h, Nat.div_eq_of_lt (by omega : n.val < j.val+1)]; rfl

open scoped Fin.CommRing in
/-- With fitting addresses the native word implements the numerical decoder,
including both reasons a genuine candidate can be absent. -/
theorem genuineOwner_eq (p : Fin 8 → Word w) (m : Memory w) (i : Word w)
    (h : GenuineInput p m i) : genuineOwner p m i = Fin.ofNat _ (natGenuineOwner p m i.val) := by
  let f := natDigits (p 0).val (p 1).val (p 2).val i.val
  let g := digits p i
  let base := (p 3).val + 4*f.oldArc
  let r := (p 4).val + (2*f.edgeType + f.side)
  let n := (p 5).val + f.edgeType
  have hbase : base + 3 < 2^w := h.oldFits
  have hr : r < 2^w := h.roleFits
  have hn : n < 2^w := h.subdivFits
  have hrole : (m r).val < 3 := h.roleValid
  have hbit : (m (base+3)).val ≤ 1 := h.cdBit
  have hw := two_val h.twoFits
  have hd : g.side.val = f.side ∧ g.edgeType.val = f.edgeType ∧
      g.subdivision.val = f.subdivision ∧ g.oldArc.val = f.oldArc := by
    have hOld : f.oldArc < 2^w := by dsimp only [base] at hbase; omega
    simp only [g, digits, mod_val, div_val, hw, Fin.val_add, Fin.val_mul, Nat.mod_add_mod]
    exact ⟨rfl, rfl, rfl, Nat.mod_eq_of_lt hOld⟩
  obtain ⟨hs,ht,hj,ho⟩ := hd
  have haddr : (oldAddress p g).val = base := by
    simp only [oldAddress, Fin.val_add, Fin.val_mul, hw, ho, Nat.mod_mul_mod, Nat.add_mod_mod]
    exact Nat.mod_eq_of_lt (by omega : base < 2^w)
  have hraddr : (roleAddress p g).val = r := by
    simp only [roleAddress, Fin.val_add, Fin.val_mul, hw, hs, ht, Nat.mod_add_mod, Nat.add_mod_mod]
    exact Nat.mod_eq_of_lt hr
  have hnaddr : (subdivAddress p g).val = n := by
    rw [subdivAddress, Fin.val_add, ht, Nat.mod_eq_of_lt hn]
  have hcaddr : (oldAddress p g+3).val = base+3 := by
    have hthree : (3 : Word w).val = 3 := Nat.mod_eq_of_lt (by omega : 3 < 2^w)
    rw [Fin.val_add, haddr, hthree, Nat.mod_eq_of_lt hbase]
  have hsaddr : (oldAddress p g + m r).val = base + (m r).val := by
    rw [Fin.val_add, haddr, Nat.mod_eq_of_lt (by omega)]
  have hsub : f.subdivision < (p 1).val := Nat.mod_lt _ h.subdivPositive
  have hjfit : g.subdivision.val + 1 < 2^w := by rw [hj]; have := (p 1).isLt; omega
  change select (m (oldAddress p g+3).val * below g.subdivision (m (subdivAddress p g).val))
    (p 6+i) (2*m (oldAddress p g+m (roleAddress p g).val).val+g.side) = _
  rw [hcaddr, hnaddr, below_eq _ _ hjfit, hj, hraddr, hsaddr]
  change _ = Fin.ofNat _ (if (m (base+3)).val = 1 ∧ f.subdivision < (m n).val
    then 2*(m (base+(m r).val)).val+f.side else (p 6).val+i.val)
  have hole : p 6+i = Fin.ofNat _ ((p 6).val + i.val) := rfl
  have real : 2*m (base+(m r).val)+g.side = Fin.ofNat _ (2*(m (base+(m r).val)).val+f.side) := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_mul, hw, hs, Nat.mod_add_mod]; rfl
  by_cases hc : (m (base+3)).val = 1
  · have hc' : m (base+3) = 1 := Fin.ext (hc.trans (Nat.mod_eq_of_lt (by omega)).symm)
    by_cases hj' : f.subdivision < (m n).val
    · rw [ite_eq_left hj', ite_eq_left (c := (m (base+3)).val = 1 ∧ f.subdivision < (m n).val) ⟨hc,hj'⟩, hc', one_mul]
      simpa only [select, one_mul, add_sub_cancel] using real
    · rw [ite_eq_right hj', ite_eq_right (c := (m (base+3)).val = 1 ∧ f.subdivision < (m n).val) (fun a => hj' a.2), hc', mul_zero]
      simpa only [select, zero_mul, add_zero] using hole
  · have hc' : m (base+3) = 0 := Fin.ext (by change _ = 0; omega)
    rw [ite_eq_right (c := (m (base+3)).val = 1 ∧ f.subdivision < (m n).val) (fun a => hc a.1), hc', zero_mul]
    simpa only [select, zero_mul, add_zero] using hole

open scoped Fin.CommRing in
theorem dummyOwner_eq (p : Fin 3 → Word w) (m : Memory w) (i : Word w)
    (hw : 2 < 2^w) (hfit : (p 1).val + i.val / 2 / (p 0).val < 2^w) :
    dummyOwner p m i = Fin.ofNat _ (natDummyOwner p m i.val) := by
  let s := i.val / 2 / (p 0).val
  have htwo := two_val hw
  have hs : (dummySource p i).val = s := by rw [dummySource, div_val, div_val, htwo]
  have ha : (p 1+dummySource p i).val = (p 1).val+s := by rw [Fin.val_add, hs, Nat.mod_eq_of_lt hfit]
  have hside : (modWord i 2).val = i.val % 2 := by rw [mod_val, htwo]
  have he : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases he with h | h
  · have hz : modWord i 2 = 0 := Fin.ext (hside.trans h)
    simp only [dummyOwner, hz, select, zero_mul, add_zero, natDummyOwner, h, ite_true, if_true]
    apply Fin.ext
    rw [Fin.val_mul, htwo, hs]; rfl
  · have hu : modWord i 2 = 1 := Fin.ext ((hside.trans h).trans (Nat.mod_eq_of_lt (by omega)).symm)
    simp only [dummyOwner, hu, select, one_mul, add_sub_cancel, ha, natDummyOwner, h, Nat.one_ne_zero,
      ite_false, if_false]
    apply Fin.ext
    rw [Fin.val_add, Fin.val_mul, htwo, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2^w),
      Nat.mod_add_mod]; rfl

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerRuns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two native endpoint-owner scans

The genuine scan reads the role, the chosen site, the CD indicator, and the
subdivision count. The padding scan reads the cyclic successor of a site.
Disjointness of those inputs from the output interval suffices to compute
both scans from the original descriptor memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ} {C : Type*}

private theorem genuine_congr (p : Fin 8 → Word w) (i : Word w) {mem ref : Memory w}
    (reads : ∀ a ∈ genuineInputs p ref i, mem a.val = ref a.val) :
    genuineOwner p mem i = genuineOwner p ref i := by
  let f := digits p i
  let role := roleAddress p f
  let old := oldAddress p f
  have hrole := reads role (by simp [genuineInputs, role, f])
  have hsite := reads (old + ref role.val) (by simp [genuineInputs, old, role, f])
  have hcd := reads (old + 3) (by simp [genuineInputs, old, f])
  have hsub := reads (subdivAddress p f) (by simp [genuineInputs, f])
  dsimp only [f, old, role] at hrole hsite hcd hsub
  simp only [genuineOwner, hrole, hsite, hcd, hsub]

private theorem dummy_congr (p : Fin 3 → Word w) (i : Word w) {mem ref : Memory w}
    (read : mem (p 1 + dummySource p i).val = ref (p 1 + dummySource p i).val) :
    dummyOwner p mem i = dummyOwner p ref i := by
  simp only [dummyOwner, read]

private theorem word_add (base : Word w) (i : ℕ) : base + word i = word (base.val+i) := by
  apply Fin.ext
  simp only [word, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]

private theorem word_succ (i : ℕ) : word (w := w) i + 1 = word (i+1) := by
  apply Fin.ext
  simp [word, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]

/-- Start a sequential output worker at zero and package its interval and frame. -/
theorem filled_run (P : Program w C) (fuel probes ticks count : ℕ)
    (base : Word w) (value : ℕ → Word w) (initial : Memory w) (fit : base.val+count ≤ 2^w)
    (visit : SlotOwnerPass.Visit P fuel probes ticks base.val 0 count value initial) :
    ∃ rs, FilledRun P fuel probes ticks count base value initial rs := by
  obtain ⟨rs,hr,hs,hf,ho,hl,hc,hcost⟩ :=
    SlotOwnerPass.run P fuel probes ticks base.val 0 count value initial (by simpa using fit) visit
  exact ⟨rs, hr, by simpa using hs, fun i hi => hf i (Nat.zero_le i) (by simpa using hi),
    fun a ha => ho a (by simpa using ha), hl, hc, hcost⟩

/-- Read four input words and write one genuine-field owner at each cursor. -/
theorem genuine_run (p : Fin 8 → Word w) (initial : Memory w) (count : ℕ)
    (fit : (p 7).val+count ≤ 2^w)
    (reads : ∀ i < count, ∀ a ∈ genuineInputs p initial (word i),
      a.val < (p 7).val ∨ (p 7).val+count ≤ a.val) :
    let P := ((template genuine 0).instantiate w p).program
    ∃ rs, FilledRun P 49 5 48 count (p 7) (fun i => genuineOwner p initial (word i)) initial rs := by
  intro P
  apply filled_run P 49 5 48 count (p 7) _ initial fit
  intro i _ hi mem frame
  have lt : i < count := by simpa using hi
  have eq := genuine_congr p (word i) (mem := mem) (ref := initial) (fun a ha => by
    have h := reads i lt a ha
    exact frame a.val (by omega))
  refine ⟨genuineEvents p mem (word i), ?_, ?_, (genuine_work ..).2, (genuine_work ..).1⟩
  · rw [genuine_native, word_succ]
  · rw [genuine_after, eq, word_add]

/-- Read one cyclic successor and write one dummy-field owner at each cursor. -/
theorem dummy_run (p : Fin 3 → Word w) (initial : Memory w) (count : ℕ)
    (fit : (p 2).val+count ≤ 2^w)
    (reads : ∀ i < count, let a := p 1 + dummySource p (word i)
      a.val < (p 2).val ∨ (p 2).val+count ≤ a.val) :
    let P := ((template dummy 0).instantiate w p).program
    ∃ rs, FilledRun P 20 2 19 count (p 2) (fun i => dummyOwner p initial (word i)) initial rs := by
  intro P
  apply filled_run P 20 2 19 count (p 2) _ initial fit
  intro i _ hi mem frame
  have lt : i < count := by simpa using hi
  let a := p 1 + dummySource p (word i)
  have h : a.val < (p 2).val ∨ (p 2).val+count ≤ a.val := reads i lt
  have eq : mem a.val = initial a.val := frame a.val (by omega)
  refine ⟨dummyEvents p mem (word i), ?_, ?_, (dummy_work ..).2, (dummy_work ..).1⟩
  · rw [dummy_native, word_succ]
  · rw [dummy_after, word_add]
    rw [dummy_congr p (word i) eq]

/-- Execute the genuine and dummy workers in sequence, resetting the cursor
between phases. The final table gives each endpoint the owner computed from
the original descriptor memory. The two calls-plus-probes costs add exactly. -/
theorem owner_runs (g : Fin 8 → Word w) (d : Fin 3 → Word w) (initial : Memory w)
    (ng nd : ℕ) (adjacent : (d 2).val = (g 7).val + ng) (fit : (d 2).val+nd ≤ 2^w)
    (greads : ∀ i < ng, ∀ a ∈ genuineInputs g initial (word i),
      a.val < (g 7).val ∨ (d 2).val+nd ≤ a.val)
    (dreads : ∀ i < nd, let a := d 1 + dummySource d (word i)
      a.val < (g 7).val ∨ (d 2).val+nd ≤ a.val) :
    let Pg := ((template genuine 0).instantiate w g).program
    let Pd := ((template dummy 0).instantiate w d).program
    ∃ gr dr, let mid := after initial (eventLog gr)
             let final := after mid (eventLog dr)
             FilledRun Pg 49 5 48 ng (g 7) (fun i => genuineOwner g initial (word i)) initial gr ∧
             FilledRun Pd 20 2 19 nd (d 2) (fun i => dummyOwner d initial (word i)) mid dr ∧
             (∀ i < ng, final ((g 7).val+i) = genuineOwner g initial (word i)) ∧
             (∀ a, a < (g 7).val ∨ (d 2).val+nd ≤ a → final a = initial a) ∧
             RAMBuckets.cost Report.probes (gr ++ dr) = 6*ng + 3*nd := by
  intro Pg Pd
  obtain ⟨gr, gh⟩ := genuine_run g initial ng (by omega) (fun i hi a ha => by
    have := greads i hi a ha
    omega)
  let mid := after initial (eventLog gr)
  obtain ⟨dr, dh⟩ := dummy_run d mid nd fit (fun i hi => by
    have h := dreads i hi
    dsimp only at h ⊢
    omega)
  have same (i : ℕ) (hi : i < nd) : dummyOwner d mid (word i) = dummyOwner d initial (word i) := by
    apply dummy_congr
    apply gh.frame
    have h := dreads i hi
    dsimp only at h
    omega
  refine ⟨gr, dr, gh, {dh with filled := fun i hi => (dh.filled i hi).trans (same i hi)}, ?_, ?_, ?_⟩
  · intro i hi
    exact (dh.frame _ (.inl (by omega))).trans (gh.filled i hi)
  · intro a ha
    exact (dh.frame a (by omega)).trans (gh.frame a (by omega))
  · rw [RAMBuckets.cost_append, gh.cost, dh.cost]

private theorem div_value (x y : Word w) : (BinaryOp.div.eval x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)

private theorem mod_value (x y : Word w) : (BinaryOp.mod.eval x y).val = x.val % y.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)

/-- The four read addresses stay in the original-arc records, the eight role
entries, and the four subdivision counts, respectively. -/
theorem genuine_inputs_ranges (p : Fin 8 → Word w) (m : Memory w) (i : Word w)
    (arcsFit : (p 3).val + 4 * ((p 2).val * (p 0).val) ≤ 2^w)
    (rolesFit : (p 4).val + 8 ≤ 2^w) (subdivFit : (p 5).val + 4 ≤ 2^w)
    (roles : ∀ j < 8, (m ((p 4).val+j)).val < 3)
    (hi : i.val < 4*(p 2).val*(p 1).val*(p 0).val*2) :
    ∀ a ∈ genuineInputs p m i,
      ((p 3).val ≤ a.val ∧ a.val < (p 3).val+4*((p 2).val*(p 0).val)) ∨
      ((p 4).val ≤ a.val ∧ a.val < (p 4).val+8) ∨
      ((p 5).val ≤ a.val ∧ a.val < (p 5).val+4) := by
  let f := digits p i
  have htwo : (2 : Word w).val = 2 := Nat.mod_eq_of_lt (by omega : 2 < 2^w)
  have oldPos : 0 < (p 2).val := by by_contra! h; simp [show (p 2).val = 0 by omega] at hi
  have subPos : 0 < (p 1).val := by by_contra! h; simp [show (p 1).val = 0 by omega] at hi
  have lanePos : 0 < (p 0).val := by by_contra! h; simp [show (p 0).val = 0 by omega] at hi
  have ht : f.edgeType.val < 4 := by
    change ((BinaryOp.div.eval _ (p 2)).val < 4)
    simp only [div_value, htwo, Nat.div_lt_iff_lt_mul oldPos, Nat.div_lt_iff_lt_mul subPos,
      Nat.div_lt_iff_lt_mul lanePos, Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
    exact hi
  have hs : f.side.val < 2 := by
    change (BinaryOp.mod.eval i 2).val < 2
    rw [mod_value, htwo]
    exact Nat.mod_lt _ (by decide)
  have hb : f.oldArc.val < (p 2).val*(p 0).val := by
    let arc := BinaryOp.div.eval i 2
    let b := BinaryOp.div.eval (BinaryOp.div.eval arc (p 0)) (p 1)
    have hbase := Nat.mod_lt b.val oldPos
    have hlane := Nat.mod_lt arc.val lanePos
    have bound := Nat.mul_le_mul_right (p 0).val (Nat.succ_le_of_lt hbase)
    rw [Nat.succ_mul] at bound
    change ((BinaryOp.mod.eval b (p 2)) * p 0 + BinaryOp.mod.eval arc (p 0)).val < _
    rw [Fin.val_add, Fin.val_mul, mod_value, mod_value, Nat.mod_add_mod]
    exact (Nat.mod_le ..).trans_lt (by omega)
  let r := roleAddress p f
  let old := oldAddress p f
  have hr : r.val = (p 4).val + (2*f.edgeType.val + f.side.val) := by
    simp only [r, roleAddress, Fin.val_add, Fin.val_mul, htwo, Nat.mod_add_mod, Nat.add_mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hrole : (m r.val).val < 3 := by rw [hr]; exact roles _ (by omega)
  have hold : old.val = (p 3).val + 4*f.oldArc.val := by
    simp only [old, oldAddress, Fin.val_add, Fin.val_mul, htwo, Nat.mod_mul_mod, Nat.add_mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hc : (old + 3).val = old.val+3 := by
    rw [Fin.val_add, show (3 : Word w).val = 3 from Nat.mod_eq_of_lt (by omega : 3 < 2^w),
      Nat.mod_eq_of_lt (by omega)]
  have hsite : (old + m r.val).val = old.val+(m r.val).val := by
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  have hsub : (subdivAddress p f).val = (p 5).val+f.edgeType.val := by
    rw [subdivAddress, Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  intro a ha
  change a ∈ [r, old + m r.val, old + 3, subdivAddress p f] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inr (by omega))

/-- Placing the three input arrays below the output suffices for every genuine
read. The role words are offsets in the three-site part of each four-word record. -/
theorem genuine_inputs_before (p : Fin 8 → Word w) (m : Memory w) (i stop : Word w)
    (arcsEnd : (p 3).val + 4 * ((p 2).val * (p 0).val) ≤ stop.val)
    (rolesEnd : (p 4).val + 8 ≤ stop.val) (subdivEnd : (p 5).val + 4 ≤ stop.val)
    (roles : ∀ j < 8, (m ((p 4).val+j)).val < 3)
    (hi : i.val < 4*(p 2).val*(p 1).val*(p 0).val*2) :
    ∀ a ∈ genuineInputs p m i, a.val < stop.val := by
  intro a ha
  rcases genuine_inputs_ranges p m i (arcsEnd.trans stop.isLt.le) (rolesEnd.trans stop.isLt.le)
      (subdivEnd.trans stop.isLt.le) roles hi a ha with h | h | h <;> omega

/-- Both endpoints of a dummy arc probe its original site in the cyclic successor array. -/
theorem dummy_input_range (p : Fin 3 → Word w) (i : Word w) (sites : ℕ)
    (fit : (p 1).val+sites ≤ 2^w) (hw : 2 < 2^w)
    (hi : i.val < sites*(p 0).val*2) :
    (p 1).val ≤ (p 1+dummySource p i).val ∧ (p 1+dummySource p i).val < (p 1).val+sites := by
  have hp : 0 < (p 0).val := by by_contra! h; simp [show (p 0).val = 0 by omega] at hi
  have hs : (dummySource p i).val < sites := by
    change (BinaryOp.div.eval (BinaryOp.div.eval i 2) (p 0)).val < _
    rw [div_value, div_value, show (2 : Word w).val = 2 from Nat.mod_eq_of_lt hw,
      Nat.div_lt_iff_lt_mul hp, Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
    exact hi
  rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A cyclic-successor array of one word per site suffices for both sides of
each dummy arc, including all copies of a padding slot. -/
theorem dummy_input_before (p : Fin 3 → Word w) (i stop : Word w) (sites : ℕ)
    (endOfTable : (p 1).val+sites ≤ stop.val) (hw : 2 < 2^w)
    (hi : i.val < sites*(p 0).val*2) : (p 1+dummySource p i).val < stop.val :=
  (dummy_input_range p i sites (endOfTable.trans stop.isLt.le) hw hi).2.trans_le endOfTable

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBaseScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scan of packed base arcs

Each call starts at one packed base and outgoing slot. Two reads follow the
lane-zero source row to its adjacent incoming field in the inverse table.
The worker strips the incoming side and lane digits, writes the base target
and lane displacement to separate arrays, and advances its persistent cursor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotBaseScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem events_after (p : Fin 6 → Word w) (m : Memory w) (i : Word w) :
    after m (events p m i) =
      writeMemory (writeMemory m (p 4+i) (target p m i)) (p 5+i) (displacement p m i) := rfl

theorem events_work (p : Fin 6 → Word w) (m : Memory w) (i : Word w) :
    countProbes (events p m i) = 4 ∧ (events p m i).length = 32 := ⟨rfl, rfl⟩

set_option maxRecDepth 8192 in
/-- The two lookups precede both writes, so the words in the trace are computed
from the memory at the start of the call, even if some addresses coincide. -/
theorem native (p : Fin 6 → Word w) (m : Memory w) (i : Word w) :
    let M := (template code 0).instantiate w p
    execute M.program 33 (M.program.start i) m [] = some ⟨events p m i, some (i+1)⟩ := by
  change execute ((template code 0).instantiate w p).program (1+code.length)
    ⟨_, i, fun _ => 0, fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace]
  rfl

private theorem word_add (base : Word w) (i : ℕ) :
    base + Fin.ofNat _ i = Fin.ofNat _ (base.val+i) := by
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]

private theorem word_succ (i : ℕ) :
    (Fin.ofNat (2^w) i : Word w) + 1 = Fin.ofNat _ (i+1) := by
  apply Fin.ext
  simp [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]

/-- Fill both base-graph tables using two reads and two writes per arc.
The two output arrays may be placed in either order. -/
theorem run (p : Fin 6 → Word w) (initial : Memory w) (count : ℕ)
    (fit₁ : (p 4).val+count ≤ 2^w) (fit₂ : (p 5).val+count ≤ 2^w)
    (disjoint : (p 4).val+count ≤ (p 5).val ∨ (p 5).val+count ≤ (p 4).val)
    (reads : ReadsOutside p initial count) :
    let P := ((template code 0).instantiate w p).program
    ∃ rs, SlotBasePass.FilledRun P 33 4 32 (p 4).val (p 5).val count
      (fun i => target p initial (Fin.ofNat _ i)) (fun i => displacement p initial (Fin.ofNat _ i))
      initial rs := by
  intro P
  apply SlotBasePass.run P 33 4 32 (p 4).val (p 5).val count _ _ initial fit₁ fit₂ disjoint
  intro i hi mem frame
  let j : Word w := Fin.ofNat _ i
  have eq (a : Word w) (ha : a ∈ [rowAddr p j, invAddr p initial j]) :
      mem a.val = initial a.val := by
    obtain ⟨h₁, h₂⟩ := reads i hi a ha
    exact frame a.val (by omega) (by omega)
  have row := eq (rowAddr p j) (by simp)
  have sameInv : invAddr p mem j = invAddr p initial j := by simp only [invAddr, row]
  have dst : dstRect p mem j = dstRect p initial j := by
    simpa only [dstRect, sameInv] using eq (invAddr p initial j) (by simp)
  refine ⟨events p mem j, ?_, ?_, (events_work ..).1, (events_work ..).2⟩
  · rw [native, word_succ]
  · rw [events_after]
    simp only [target, displacement, dstSite, dst, j, word_add]

private theorem div_val (x y : Word w) : (divWord x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)

private theorem mod_val (x y : Word w) : (modWord x y).val = x.val % y.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)

/-- The native mixed-radix address equals the lane-zero row when it fits. -/
theorem srcRect_val (p : Fin 6 → Word w) (i : Word w) (hw : 2 < 2^w)
    (fit : SlotSchedule.laneZeroRow (p 0).val (p 1).val i.val < 2^w) :
    (srcRect p i).val = SlotSchedule.laneZeroRow (p 0).val (p 1).val i.val := by
  have two : (2 : Word w).val = 2 := Nat.mod_eq_of_lt hw
  simp only [srcRect, Fin.val_add, Fin.val_mul, div_val, mod_val, two,
    Nat.mod_mul_mod, Nat.mod_add_mod]
  exact Nat.mod_eq_of_lt fit

/-- Both word addresses denote the ordinary natural-number table lookups. -/
theorem read_addresses (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (hw : 2 < 2^w)
    (rowFit : (p 2).val + SlotSchedule.laneZeroRow (p 0).val (p 1).val i.val < 2^w)
    (invFit : let source := SlotSchedule.laneZeroRow (p 0).val (p 1).val i.val
              (p 3).val + ((m ((p 2).val+source)).val+1) < 2^w) :
    let source := SlotSchedule.laneZeroRow (p 0).val (p 1).val i.val
    let field := m ((p 2).val+source)
    (rowAddr p i).val = (p 2).val+source ∧ (invAddr p m i).val = (p 3).val+(field.val+1) := by
  intro source field
  have hr : (rowAddr p i).val = (p 2).val+source := by
    rw [rowAddr, Fin.val_add, srcRect_val _ _ hw (by omega), Nat.mod_eq_of_lt rowFit]
  have hi : (p 3).val + (field.val+1) < 2^w := invFit
  have hI : (invAddr p m i).val = (p 3).val + (field.val+1) := by
    change (p 3 + (m (rowAddr p i).val+1)).val = _
    rw [hr]
    change (p 3 + (field+1)).val = _
    rw [Fin.val_add, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2^w),
      Nat.mod_eq_of_lt (by omega : field.val+1 < 2^w), Nat.mod_eq_of_lt hi]
  exact ⟨hr, hI⟩

/-- With fitting input addresses the words computed by the worker agree with
the numerical lane-zero lookup and incoming-slot decoder. -/
theorem outputs_eq (p : Fin 6 → Word w) (m : Memory w) (i : Word w) (hw : 2 < 2^w)
    (rowFit : (p 2).val + SlotSchedule.laneZeroRow (p 0).val (p 1).val i.val < 2^w)
    (invFit : let source := SlotSchedule.laneZeroRow (p 0).val (p 1).val i.val
              (p 3).val + ((m ((p 2).val+source)).val+1) < 2^w) :
    let source := SlotSchedule.laneZeroRow (p 0).val (p 1).val i.val
    let field := m ((p 2).val+source)
    let result := SlotSchedule.unpackBaseTarget (p 0).val (p 1).val (m ((p 3).val+(field.val+1))).val
    target p m i = Fin.ofNat _ result.1 ∧ displacement p m i = Fin.ofNat _ result.2 := by
  intro source field result
  have hI : (invAddr p m i).val = (p 3).val+(field.val+1) :=
    (read_addresses p m i hw rowFit invFit).2
  have two : (2 : Word w).val = 2 := Nat.mod_eq_of_lt hw
  constructor <;> apply Fin.ext <;>
    simp only [result, SlotSchedule.unpackBaseTarget, target, displacement, dstSite, dstRect, hI,
      div_val, mod_val, two, Fin.val_mul, Fin.val_add, Fin.val_ofNat, Nat.mod_add_mod]
  exact (Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt ((Nat.div_le_self ..).trans_lt
    ((Nat.div_le_self ..).trans_lt (m ((p 3).val+(field.val+1))).isLt)))).symm

end CompressorRecords.SlotBaseScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerDecode
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numeric decoding of shrinking endpoint owners

The old CD arc, role-edge type, subdivision and absolute lane are recovered
by quotient and remainder before any endpoint lookup. This identifies which
entries of the two rectangular owner tables are real and which are holes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Slots

open Compression Compression.PackingData Compression.SurvivingSlots

variable {V H Tag L : Type*} {d c N J nL pad : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

omit [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L] in
theorem digitArc_index (x : GenuineDigits N J nL d c subdiv) :
    (oldArcIndex P vertices tags lanes (digitArc P subdiv vertices tags lanes x)).val =
      x.1.1.2.val * nL + x.2.val := by
  rw [digitArc, Equiv.apply_symm_apply]
  change x.2.val + nL * x.1.1.2.val = _
  ring

private theorem encode_address (i : Id P.Motif subdiv) :
    arcAddress P subdiv vertices tags lanes pad (.inl i) =
      (genuineIndex subdiv (encodeIdDigits P subdiv vertices tags lanes i)).castAdd _ := by
  let f := digitPair vertices (digitPair tags (digitPair (Equiv.refl (Fin d))
    (digitPair (bitWordFinEquiv c) P.slotLabel)))
  let a := i.2.1.val
  let b := f (a.1.1.1, a.1.1.2.1, a.1.2, a.2)
  let l := lanes a.1.1.2.2
  have hp : finProdFinEquiv.symm (oldArcIndex P vertices tags lanes a) = (b,l) :=
    finProdFinEquiv.symm_apply_apply (b,l)
  change finProdFinEquiv.symm (oldArcIndex P vertices tags lanes i.2.1.val) = (b,l) at hp
  apply Fin.ext
  simp only [encodeIdDigits]
  rw [hp]
  change l.val + nL * (i.2.2.val + (∑ t, subdiv t) * b.val +
    (oldBaseArcCount N J d c * (∑ t, subdiv t)) * i.1.val) =
    l.val + nL * (i.2.2.val + (∑ t, subdiv t) * (b.val + oldBaseArcCount N J d c * i.1.val))
  ring

private theorem digitId_encode (i : Id P.Motif subdiv) :
    digitId P subdiv vertices tags lanes (encodeIdDigits P subdiv vertices tags lanes i) = some i := by
  have ha : digitArc P subdiv vertices tags lanes (encodeIdDigits P subdiv vertices tags lanes i) = i.2.1.1 := by
    change (oldArcIndex P vertices tags lanes).symm (finProdFinEquiv (finProdFinEquiv.symm _)) = _
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  dsimp only [digitId]
  rw [ha]
  change (if hj : i.2.2.val < subdiv i.1 then if hm : isCD P i.2.1.1 then
    some ⟨i.1, ⟨i.2.1.1,hm⟩, ⟨i.2.2.val,hj⟩⟩ else none else none) = some i
  rw [dite_eq_left i.2.2.isLt, dite_eq_left i.2.1.prop]

private theorem encode_digitId (x : GenuineDigits N J nL d c subdiv) (i : Id P.Motif subdiv)
    (hi : digitId P subdiv vertices tags lanes x = some i) :
    encodeIdDigits P subdiv vertices tags lanes i = x := by
  dsimp only [digitId] at hi
  split at hi <;> try contradiction
  split at hi <;> try contradiction
  obtain rfl := Option.some.inj hi
  simp only [encodeIdDigits, digitArc, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rfl

/-- Quotient/remainder decoding of a genuine-region candidate, including the
two reasons for an unoccupied address. -/
theorem decodeArc_genuine (a : Fin (keyCount N J d c subdiv * nL)) :
    let x := genuineDigits subdiv a
    let old := digitArc P subdiv vertices tags lanes x
    decodeArc P subdiv vertices tags lanes pad (a.castAdd _) =
      if hj : x.1.2.val < subdiv x.1.1.1 then
        if hm : isCD P old then some (.inl ⟨x.1.1.1, ⟨old,hm⟩, ⟨x.1.2.val,hj⟩⟩) else none
      else none := by
  intro x old
  have eqn : decodeArc P subdiv vertices tags lanes pad (a.castAdd _) =
      (digitId P subdiv vertices tags lanes x).map Sum.inl := by
    apply Option.ext
    intro i
    rw [decodeArc_eq_some, Option.map_eq_some_iff]
    rcases i with i | p
    · simp only [Sum.inl.injEq, exists_eq_right]
      rw [encode_address, Fin.ext_iff]
      change (genuineIndex subdiv (encodeIdDigits P subdiv vertices tags lanes i)).val = a.val ↔ _
      rw [← Fin.ext_iff, ← Equiv.eq_symm_apply]
      change encodeIdDigits P subdiv vertices tags lanes i = x ↔ _
      exact ⟨fun h ↦ h ▸ digitId_encode P subdiv vertices tags lanes i,
        fun h ↦ encode_digitId P subdiv vertices tags lanes x i h⟩
    · simp only [Sum.inl_ne_inr, and_false, exists_false, iff_false]
      intro h
      have hn := congrArg Fin.val h
      change keyCount N J d c subdiv * nL + _ = a.val at hn
      have := a.isLt
      omega
  rw [eqn]
  dsimp only [digitId]
  rw [show digitArc P subdiv vertices tags lanes x = old from rfl]
  by_cases hj : x.1.2.val < subdiv x.1.1.1
  · rw [dite_eq_left hj, dite_eq_left hj]
    by_cases hm : isCD P old
    · rw [dite_eq_left hm, dite_eq_left hm]; rfl
    · rw [dite_eq_right hm, dite_eq_right hm]; rfl
  · rw [dite_eq_right hj, dite_eq_right hj]; rfl

theorem decodeArc_dummy (a : Fin ((N * (J * nL)) * pad)) :
    decodeArc P subdiv vertices tags lanes pad (a.natAdd (keyCount N J d c subdiv * nL)) =
      some (.inr (dummySourceSite vertices tags lanes a, a.modNat)) := by
  rw [decodeArc_eq_some]
  let site := SlotSchedule.siteIndex vertices tags lanes
  change finSumFinEquiv (.inr (finProdFinEquiv (site (site.symm a.divNat), a.modNat))) = _
  rw [site.apply_symm_apply, ← show finProdFinEquiv.symm a = (a.divNat,a.modNat) from rfl,
    finProdFinEquiv.apply_symm_apply, finSumFinEquiv_apply_right]

open SlotSchedule

/-- The field's two least-significant operations split off its orientation bit. -/
theorem endpoint_field_digits {n : ℕ} (a : Fin n) (s : Fin 2) :
    (finProdFinEquiv (a,s)).val / 2 = a.val ∧ (finProdFinEquiv (a,s)).val % 2 = s.val :=
  ⟨congrArg (fun z : Fin n × Fin 2 ↦ z.1.val) (finProdFinEquiv.symm_apply_apply (a,s)),
   congrArg (fun z : Fin n × Fin 2 ↦ z.2.val) (finProdFinEquiv.symm_apply_apply (a,s))⟩

/-- Numerical directory destination on the entire genuine-field interval.
Invalid addresses occupy distinct rows past all real endpoint owners. -/
theorem directory_genuine_destination (layout : Bool) (a : Fin (keyCount N J d c subdiv * nL)) (s : Fin 2) :
    let field := finProdFinEquiv (a.castAdd ((N * (J * nL)) * pad), s)
    let x := genuineDigits subdiv a
    let old := digitArc P subdiv vertices tags lanes x
    let hole := (N * (J * nL)) * 2 + field.val
    ((slotDirectory P subdiv vertices tags lanes layout).destination field).val =
      if x.1.2.val < subdiv x.1.1.1 then
        if hm : isCD P old then 2 * (siteIndex vertices tags lanes
          (P.survivingRole layout (endRole layout (decide (s=1)) x.1.1.1) ⟨old,hm⟩)).val + s.val
        else hole
      else hole := by
  intro field x old hole
  let D := slotDirectory P subdiv vertices tags lanes layout (pad := pad)
  have hd : D.decode field = (decodeArc P subdiv vertices tags lanes pad (a.castAdd _)).map (fun i ↦ (i,s)) := by
    simp only [D, field, slotDirectory, Equiv.symm_apply_apply]
  change (D.destination field).val = _
  rw [Directory.destination, hd, decodeArc_genuine]
  rw [show genuineDigits subdiv a = x from rfl, show digitArc P subdiv vertices tags lanes x = old from rfl]
  by_cases hj : x.1.2.val < subdiv x.1.1.1
  · rw [dite_eq_left hj, ite_eq_left hj]
    by_cases hm : isCD P old
    · rw [dite_eq_left hm, dite_eq_left hm]
      change s.val + 2 * _ = 2 * _ + s.val
      exact Nat.add_comm _ _
    · rw [dite_eq_right hm, dite_eq_right hm]; rfl
  · rw [dite_eq_right hj, ite_eq_right hj]; rfl

/-- Numerical destination of a dummy field in the second scan. The dummy
source index is the local field divided by two and then by the padding degree. -/
theorem directory_dummy_destination (layout : Bool) (a : Fin ((N * (J * nL)) * pad)) (s : Fin 2) :
    let field := finProdFinEquiv (a.natAdd (keyCount N J d c subdiv * nL), s)
    let localField := finProdFinEquiv (a,s)
    let site := siteIndex vertices tags lanes
    ((slotDirectory P subdiv vertices tags lanes layout).destination field).val =
      2 * (if s.val = 0 then localField.val / 2 / pad
        else (site (dummyEnd tags true (site.symm a.divNat))).val) + s.val := by
  intro field localField site
  let D := slotDirectory P subdiv vertices tags lanes layout (pad := pad)
  have hd : D.decode field = (decodeArc P subdiv vertices tags lanes pad (a.natAdd _)).map (fun i ↦ (i,s)) := by
    simp only [D, field, slotDirectory, Equiv.symm_apply_apply]
  change (D.destination field).val = _
  rw [Directory.destination, hd, decodeArc_dummy]
  change s.val + 2 * (site (dummyEnd tags (decide (s = 1)) (site.symm a.divNat))).val = _
  rw [Nat.add_comm s.val, (endpoint_field_digits a s).1]
  fin_cases s
  · change 2 * (site (site.symm a.divNat)).val + 0 = 2 * a.divNat.val + 0
    rw [site.apply_symm_apply]
  · rfl

end CompressorRecords.Slots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerAgreement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The physical endpoint owner stream for a selected layout

A dense original arc record stores the selected layout's three packed sites and
its CD indicator. With these input records and the four subdivision counts, the
native genuine and dummy workers compute the exact owner of every absolute
field in the shrinking directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners

open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule BurstRAM

variable {V H Tag L : Type*} {d c N J nL pad w : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

private theorem role_lt (r : PackedRole) : roleOffset r < 3 := by cases r <;> decide

private theorem wordOwner_at {E : Type*} {A B : ℕ} (D : Directory E A B) (j : Fin A) (u : Word w) (h : u.val = j.val) :
    D.wordOwner u = Fin.ofNat _ (D.destination j).val := by
  have hj : u.val < A := h ▸ j.isLt
  simp only [Directory.wordOwner, encodedPlacement, dite_eq_left hj, Equiv.refl_symm,
    Equiv.refl_apply]
  rw [show (⟨u.val,hj⟩ : Fin A) = j from Fin.ext h]

/-- Every genuine worker output equals the directory word at this absolute ID,
including IDs whose subdivision is too large or whose old arc is thick–thick. -/
theorem genuine_directory (layout : Bool) (p : Fin 8 → Word w) (m : Memory w)
    (tables : GenuineTables P subdiv vertices tags lanes layout p m) (i : Word w)
    (hi : i.val < (keyCount N J d c subdiv * nL)*2) :
    genuineOwner p m i = (slotDirectory P subdiv vertices tags lanes layout (pad := pad)).wordOwner i := by
  let a : Fin (keyCount N J d c subdiv * nL) := ⟨i.val/2, by omega⟩
  let s : Fin 2 := ⟨i.val%2, by omega⟩
  let field := finProdFinEquiv (a.castAdd ((N*(J*nL))*pad),s)
  have hfield : field.val = i.val := by change i.val%2+2*(i.val/2)=i.val; omega
  let x := genuineDigits subdiv a
  let old := digitArc P subdiv vertices tags lanes x
  let t := x.1.1.1
  let j := x.1.2.val
  let f := natDigits (p 0).val (p 1).val (p 2).val i.val
  let id := (oldArcIndex P vertices tags lanes old).val
  let role := endRole layout (decide (s=1)) t
  have ht : f.edgeType = t.val := by
    dsimp only [f,natDigits]; rw [tables.laneCount, tables.subdivCount, tables.baseCount]; rfl
  have hj : f.subdivision = j := by
    dsimp only [f,natDigits]; rw [tables.laneCount, tables.subdivCount]; rfl
  have hid : f.oldArc = id := by
    dsimp only [f,natDigits]; rw [tables.laneCount, tables.subdivCount, tables.baseCount]
    exact (digitArc_index P subdiv vertices tags lanes x).symm
  have hs : f.side = s.val := rfl
  have hrole := tables.role t s
  have hc := tables.cd old
  have hinput : GenuineInput p m i := by
    have hold : id < oldBaseArcCount N J d c * nL := (oldArcIndex P vertices tags lanes old).isLt
    have htype : t.val < 4 := t.isLt
    have hside : s.val < 2 := s.isLt
    have hf := tables.arcFits
    have hr := tables.rolesFit
    have hsd := tables.subdivFits
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tables.subdivCount]; have := x.1.2.isLt; omega
    · change (p 3).val + 4*f.oldArc + 3 < 2^w; rw [hid]; omega
    · change (p 4).val + (2*f.edgeType+f.side) < 2^w; rw [ht,hs]; omega
    · change (p 5).val + f.edgeType < 2^w; rw [ht]; omega
    · change (m ((p 4).val+(2*f.edgeType+f.side))).val < 3
      rw [ht,hs,hrole]; exact role_lt _
    · change (m ((p 3).val + 4*f.oldArc+3)).val ≤ 1
      rw [hid,hc]; split <;> decide
  rw [genuineOwner_eq _ _ _ hinput, wordOwner_at _ field i hfield.symm]
  congr 1
  have hdest := directory_genuine_destination P subdiv vertices tags lanes layout (pad := pad) a s
  change (natGenuineOwner p m i.val) = _; rw [hdest]
  change (if (m ((p 3).val+4*f.oldArc+3)).val = 1 ∧ f.subdivision < (m ((p 5).val+f.edgeType)).val
    then 2*(m ((p 3).val+4*f.oldArc + (m ((p 4).val+(2*f.edgeType+f.side))).val)).val + f.side
    else (p 6).val+i.val) = if j < subdiv t then if h : isCD P old then
      2*(siteIndex vertices tags lanes (P.survivingRole layout role ⟨old,h⟩)).val+s.val
    else (N*(J*nL))*2+field.val else (N*(J*nL))*2+field.val
  rw [ht,hj,hid,hs,hrole,hc,tables.count,tables.realCount,hfield]
  by_cases hv : j < subdiv t
  · by_cases hcd : isCD P old
    · rw [ite_eq_left hcd, ite_eq_left ⟨rfl,hv⟩, ite_eq_left hv, dite_eq_left hcd]
      exact congrArg (fun n => 2*n+s.val) (tables.packed ⟨old,hcd⟩ role)
    · rw [ite_eq_right hcd, ite_eq_right (fun h => Nat.zero_ne_one h.1), ite_eq_left hv, dite_eq_right hcd]
  · rw [ite_eq_right (fun h => hv h.2), ite_eq_right hv]

/-- The dummy worker uses a local cursor while its physical directory field
has an offset equal to the whole genuine interval. -/
theorem dummy_directory (layout : Bool) (p : Fin 3 → Word w) (m : Memory w)
    (tables : DummyTables vertices tags lanes pad p m) (i : Word w)
    (hi : i.val < ((N*(J*nL))*pad)*2)
    (fit : RecordCount N J nL d c pad subdiv * 2 ≤ 2^w) :
    dummyOwner p m i = (slotDirectory P subdiv vertices tags lanes layout (pad := pad)).wordOwner
      (Fin.ofNat _ ((keyCount N J d c subdiv * nL)*2+i.val)) := by
  let a : Fin ((N*(J*nL))*pad) := ⟨i.val/2, by omega⟩
  let s : Fin 2 := ⟨i.val%2, by omega⟩
  let field := finProdFinEquiv (a.natAdd (keyCount N J d c subdiv * nL),s)
  let localField := finProdFinEquiv (a,s)
  have hl : localField.val = i.val := by change i.val%2+2*(i.val/2)=i.val; omega
  have hg : field.val = (keyCount N J d c subdiv * nL)*2+i.val := by
    change i.val%2+2*((keyCount N J d c subdiv * nL)+i.val/2) = _; omega
  have hb : (Fin.ofNat (2^w) ((keyCount N J d c subdiv * nL)*2+i.val)).val = field.val := by
    rw [← hg]; exact Nat.mod_eq_of_lt (field.isLt.trans_le fit)
  have hs : a.divNat.val = i.val/2/pad := rfl
  have hf : (p 1).val + i.val/2/(p 0).val < 2^w := by
    rw [tables.padCount, ← hs]; have := a.divNat.isLt; have := tables.nextFits; omega
  rw [dummyOwner_eq _ _ _ tables.twoFits hf, wordOwner_at _ field _ hb]
  congr 1
  rw [directory_dummy_destination P subdiv vertices tags lanes layout a s]
  change (2*(if i.val%2 = 0 then i.val/2/(p 0).val else (m ((p 1).val+i.val/2/(p 0).val)).val)+i.val%2) =
    2*(if s.val=0 then localField.val/2/pad else _) + s.val
  rw [hl, tables.padCount, ← hs, tables.nextSite]

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical input bounds for the shrinking slot directory

The mixed-radix scan reads only the three descriptor arrays and the cyclic
successor array. Their lengths follow from the packed graph parameters. Placing
them below a common scratch base gives the source bounds for both owner passes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners

open Compression Compression.PackingData Compression.SurvivingSlots Slots BurstRAM

variable {V H Tag L : Type*} {d c N J nL pad w : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- The role, old arc and subdivision arrays end below the scratch base.
Every decoded read is therefore stable throughout the two owner scans. -/
theorem genuineInputs_before {layout : Bool} {g : Fin 8 → Word w} {mem : Memory w}
    (tables : GenuineTables P subdiv vertices tags lanes layout g mem) (base : Word w)
    (oldEnd : (g 3).val + 4*(oldBaseArcCount N J d c*nL) ≤ base.val)
    (roleEnd : (g 4).val+8 ≤ base.val) (subdivEnd : (g 5).val+4 ≤ base.val) :
    ∀ i < (keyCount N J d c subdiv*nL)*2, ∀ a ∈ genuineInputs g mem (Fin.ofNat _ i),
      a.val < base.val := by
  intro i hi
  have roles (j : ℕ) (hj : j < 8) : (mem ((g 4).val+j)).val < 3 := by
    let t : Fin 4 := ⟨j/2, by omega⟩
    let s : Fin 2 := ⟨j%2, by omega⟩
    have idx : 2*t.val+s.val = j := by dsimp only [t,s]; omega
    have h := tables.role t s
    rw [idx] at h
    rw [h]
    cases endRole layout (decide (s=1)) t <;> decide
  apply genuine_inputs_before g mem (Fin.ofNat _ i) base _ roleEnd subdivEnd roles
  · rw [tables.baseCount, tables.subdivCount, tables.laneCount]
    apply (Nat.mod_le i (2^w)).trans_lt
    simpa only [keyCount, oldBaseArcCount, Nat.mul_assoc] using hi
  · simpa only [tables.baseCount, tables.laneCount] using oldEnd

omit [AddCommGroup Tag] [AddCommGroup L] in
/-- Both sides of every dummy field read below the scratch base when the
packed-site successor array ends there. -/
theorem dummyInput_before {p : Fin 3 → Word w} {mem : Memory w}
    (tables : DummyTables vertices tags lanes pad p mem) (base : Word w)
    (nextEnd : (p 1).val + N*(J*nL) ≤ base.val) :
    ∀ i < ((N*(J*nL))*pad)*2, (p 1+dummySource p (Fin.ofNat _ i)).val < base.val := by
  intro i hi
  apply dummy_input_before p (Fin.ofNat _ i) base (N*(J*nL)) nextEnd tables.twoFits
  rw [tables.padCount]
  exact (Nat.mod_le i (2^w)).trans_lt hi

end CompressorRecords.SlotOwners

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotPipeline
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The four physical passes that construct the next slot matching

Generate the genuine and dummy owner fields in two contiguous portions of
one directory. Feed that directory to the bounded append pass, then invert
the real incidence rows. Each pass reads the actual post-memory of its
predecessor. All four cursor ranges and both address bounds are explicit.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotSchedule

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SlotOwners

variable {E : Type*} [Fintype E] {A B w : ℕ} (D : Directory E A B)

omit [Fintype E] in
/-- The genuine and dummy worker scans produce the complete selected owner table
and preserve every address outside that contiguous table. The execution reports
also give the two end cursors and exact cost for the enclosing schedule. -/
theorem owner_table_run {base ng nd : ℕ} (g : Fin 8 → Word w) (p : Fin 3 → Word w)
    (mem : Memory w) (input : OwnerInput D g p mem base ng nd) (fit : base+A ≤ 2^w) :
    ∃ gs ds,
      let mid := after mem (eventLog gs)
      let final := after mid (eventLog ds)
      FilledRun ((template genuine 0).instantiate w g).program 49 5 48 ng (g 7)
        (fun i => genuineOwner g mem (Fin.ofNat _ i)) mem gs ∧
      FilledRun ((template dummy 0).instantiate w p).program 20 2 19 nd (p 2)
        (fun i => dummyOwner p mem (Fin.ofNat _ i)) mid ds ∧
      (∀ i : Word w, i.val < A → final (base+i.val) = D.wordOwner i) ∧
      (∀ addr, addr < base ∨ base+A ≤ addr → final addr = mem addr) ∧
      RAMBuckets.cost Report.probes (gs++ds) = 6*ng+3*nd := by
  obtain ⟨total, hgbase, hdbase, hgsrc, hdsrc, hgval, hdval⟩ := input
  obtain ⟨gs, ds, hg, hdm, hG, hFrame, hGenCost⟩ := owner_runs g p mem ng nd
    (by omega) (by omega) (fun i hi a ha ↦ Or.inl (hgbase ▸ hgsrc i hi a ha))
    (fun i hi ↦ Or.inl (hgbase ▸ hdsrc i hi))
  let m₂ := after (after mem (eventLog gs)) (eventLog ds)
  have init (i : Word w) (hi : i.val < A) : m₂ (base+i.val) = D.wordOwner i := by
    have he : Fin.ofNat (2^w) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    by_cases h : i.val < ng
    · have h₁ := hG i.val h
      rw [hgbase] at h₁
      exact h₁.trans ((hgval i.val h).trans (congrArg D.wordOwner he))
    · let k := i.val-ng
      have hk : k < nd := by dsimp [k]; omega
      have hj : ng+k = i.val := Nat.add_sub_of_le (by omega)
      have h₂ := hdm.filled k hk
      rw [hdbase, Nat.add_assoc, hj] at h₂
      exact h₂.trans (by simpa only [hj,he] using hdval k hk)
  have genFrame (a : ℕ) (ha : a < base ∨ base+A ≤ a) : m₂ a = mem a :=
    hFrame a (by omega)
  exact ⟨gs,ds,hg,hdm,init,genFrame,hGenCost⟩

/-- Full native scan on the selected role, subdivision and successor records.
The final tables are usable by the two-read endpoint query. Their allocation
and all auxiliary singleton rows leave addresses outside the scratch region
unchanged. -/
theorem run {base deg genuineCount dummyCount : ℕ} (g : Fin 8 → Word w) (p : Fin 3 → Word w)
    (mem : Memory w) (input : OwnerInput D g p mem base genuineCount dummyCount)
    (hdeg : 0 < deg) (hdw : deg < 2^w) (hc : ∀ b, Fintype.card {e // D.owner e = b} = deg)
    (hfit : base+A+(B+A)+(B+A)*deg+A < 2^w) (hzero : ∀ u : Word w, u.val < B+A → mem (base+A+u.val) = 0) :
    let ownerM := ((template genuine 0).instantiate w g).program
    let dummyM := ((template dummy 0).instantiate w p).program
    let fill := parameters w base A B deg
    let scatter := scatterParameters w base A B deg
    let fillM := ((template collectPreimage 3).instantiate w fill).program
    let scatterM := ((template SlotScatter.visit 0).instantiate w scatter).program
    let rows := base+A+(B+A)
    let inverse := rows+(B+A)*deg
    ∃ gs ds fs ss,
      let m₁ := after mem (eventLog gs)
      let m₂ := after m₁ (eventLog ds)
      let m₃ := after m₂ (eventLog fs)
      let m₄ := after m₃ (eventLog ss)
      runSegment ownerM 49 (some 0) mem (List.replicate genuineCount []) = some gs ∧
      runSegment dummyM 20 (some 0) m₁ (List.replicate dummyCount []) = some ds ∧
      runSegment fillM 23 (some 0) m₂ (List.replicate A []) = some fs ∧
      runSegment scatterM 10 (some 0) m₃ (List.replicate (B*deg) []) = some ss ∧
      Tables D deg rows inverse hc m₄ ∧
      endState (some 0) gs = some (Fin.ofNat _ genuineCount) ∧
      endState (some 0) ds = some (Fin.ofNat _ dummyCount) ∧
      endState (some 0) fs = some (Fin.ofNat _ A) ∧ endState (some 0) ss = some (Fin.ofNat _ (B*deg)) ∧
      (∀ a, a < base ∨ inverse+A ≤ a → m₄ a = mem a) ∧
      RAMBuckets.cost Report.probes (gs++ds++fs++ss) = 6*genuineCount+3*dummyCount+5*A+3*(B*deg) ∧
      (∀ r ∈ gs, r.events.length=48) ∧ (∀ r ∈ ds, r.events.length=19) ∧
      (∀ r ∈ fs, r.events.length=22) ∧ ∀ r ∈ ss, r.events.length=9 := by
  intro ownerM dummyM fill scatter fillM scatterM rows inverse
  obtain ⟨gs,ds,hg,hdm,init,genFrame,hGenCost⟩ := owner_table_run D g p mem input (by omega)
  let m₂ := after (after mem (eventLog gs)) (eventLog ds)
  have zero (u : Word w) (hu : u.val < B+A) : m₂ (base+A+u.val) = 0 :=
    (genFrame _ (.inr (Nat.le_add_right _ _))).trans (hzero _ hu)
  obtain ⟨fs, ss, hr, hs, ht, hfc, hsc, hsFrame, _, _, cost, hfwork, hswork⟩ :=
    build_tables D hdeg hdw hc hfit m₂ init zero
  refine ⟨gs,ds,fs,ss,hg.executed,hdm.executed,hr,hs,ht,hg.cursor,hdm.cursor,hfc,hsc,?_,?_,
    fun r h ↦ (hg.calls r h).2,fun r h ↦ (hdm.calls r h).2,hfwork,hswork⟩
  · intro a ha
    exact (hsFrame a (by omega)).trans (genFrame a (by omega))
  · rw [RAMBuckets.cost_append,RAMBuckets.cost_append,hGenCost]; omega

end CompressorRecords.SlotSchedule

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotLevel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The shrinking level's slot directory

The current level supplies the old-arc records, the chosen layout's role
table, the fixed subdivision counts and the cyclic tag-successor table.
From the current level counts one computes all five native pass frames.
The last two arrays are the next graph's base-slot matching and displacement.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotLevel

open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule SlotOwners
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable (s : Shape) (h : Heads)

variable {V H Tag L : Type*} {d c N J nL degree w : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- Assemble the array-scan input from the paper's actual selected role and
original-arc words, using only the four numerical input-region bounds. -/
theorem input_of_tables (layout : Bool) (mem : Memory w) (h : Heads) :
    let s : Shape := ⟨N,J,nL,d,c,subdiv,degree⟩
    let g := bank s h w .genuineOwners
    let p := bank s h w .dummyOwners
    let D := slotDirectory P subdiv vertices tags lanes layout (pad := pad s)
    GenuineTables P subdiv vertices tags lanes layout g mem → DummyTables vertices tags lanes (pad s) p mem →
    h.oldArc+4*(oldBaseArcCount N J d c*nL) ≤ h.scratch → h.role+8 ≤ h.scratch →
    h.subdivisions+4 ≤ h.scratch → h.nextSite+sites s ≤ h.scratch → stopAddress s h < 2^w →
    OwnerInput D g p mem h.scratch (genuineCount s) (dummyCount s) := by
  intro s g p D hg hp hold hrole hsub hnext fit
  have hstop : h.scratch+fields s ≤ stopAddress s h := by
    unfold stopAddress shiftsHead targetsHead inverseHead rowsHead; omega
  have hf : h.scratch+fields s < 2^w := hstop.trans_lt fit
  have counts := counts_add s
  have start : (g 7).val = h.scratch := Nat.mod_eq_of_lt (by omega : h.scratch < 2^w)
  have startD : (p 2).val = h.scratch+genuineCount s := Nat.mod_eq_of_lt (by omega : h.scratch+genuineCount s < 2^w)
  have old : (g 3).val = h.oldArc := Nat.mod_eq_of_lt (by omega : h.oldArc < 2^w)
  have role : (g 4).val = h.role := Nat.mod_eq_of_lt (by omega : h.role < 2^w)
  have sub : (g 5).val = h.subdivisions := Nat.mod_eq_of_lt (by omega : h.subdivisions < 2^w)
  have next : (p 1).val = h.nextSite := Nat.mod_eq_of_lt (by omega : h.nextSite < 2^w)
  refine ⟨counts,start,startD,?_,?_,?_,?_⟩
  · intro i hi a ha; rw [← start]
    exact genuineInputs_before P subdiv vertices tags lanes hg (g 7)
      (by rw [old,start]; exact hold) (by rw [role,start]; exact hrole) (by rw [sub,start]; exact hsub) i hi a ha
  · intro i hi; rw [← start]
    exact dummyInput_before vertices tags lanes hp (g 7) (by rw [next,start]; exact hnext) i hi
  · intro i hi
    exact genuine_directory P subdiv vertices tags lanes layout g mem hg (Fin.ofNat _ i) ((Nat.mod_le ..).trans_lt hi)
  · intro i hi
    have hv : (Fin.ofNat (2^w) i).val = i := Nat.mod_eq_of_lt (by omega)
    have h := dummy_directory P subdiv vertices tags lanes (pad := pad s) layout p mem hp (Fin.ofNat _ i)
      ((Nat.mod_le ..).trans_lt hi) (by change fields s ≤ _; omega)
    rw [hv] at h
    exact h

end CompressorRecords.SlotLevel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotLevelRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The physical base matching produced by a shrinking level

The first four passes construct the absolute endpoint tables. The fifth
visits each base slot at lane zero and writes its matching base slot and
its lane displacement. These are exactly the words that serve as the old
base tables of the following compression level.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotLevel

open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule SlotOwners
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {V H Tag L : Type*} {d c N J nL degree w : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L] [Module (ZMod 2) Tag]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- The fifth native pass, including the range checks for both of its data-dependent reads. -/
theorem materialize (layout : Bool) (h : Heads) (hc : 2 ≤ c) (hφ : P.slots.ValidTagOffsets P.tagShift P.offset)
    (hd : survivingDegree d c subdiv ≤ degree) (hJ : 1 < J) (hzero : (lanes 0).val = 0)
    (hw : 2 < 2^w) (hdw : degree < 2^w) (hlw : nL < 2^w) (m : Memory w) :
    let s : Shape := ⟨N,J,nL,d,c,subdiv,degree⟩
    let D := slotDirectory P subdiv vertices tags lanes layout (pad := pad s)
    let hD := fun b ↦ (slotDirectory_degree P subdiv vertices tags lanes hc layout b).trans (Nat.add_sub_of_le hd)
    let := P.slotIdentifierOrder vertices tags subdiv
    let I := P.regularizedSlotIndexing hc hφ layout subdiv hd tags hJ
    let q := bank s h w .baseMatching
    let worker := ((template SlotBaseScan.code 0).instantiate w q).program
    stopAddress s h < 2^w → Tables D degree (rowsHead s h) (inverseHead s h) hD m →
      ∃ rs, runSegment worker 33 (some 0) m (List.replicate (baseArcs s) []) = some rs ∧
        endState (some 0) rs = some (Fin.ofNat _ (baseArcs s)) ∧
        BaseMatching vertices tags lanes I.graph (targetsHead s h) (shiftsHead s h) (after m (eventLog rs)) ∧
        (∀ a, a < targetsHead s h ∨ stopAddress s h ≤ a → after m (eventLog rs) a = m a) ∧
        RAMBuckets.cost Report.probes rs = 5*(baseArcs s) ∧ ∀ r ∈ rs, r.events.length=32 := by
  intro s D hD order I q worker hfit tab
  have hrowCap : rowsHead s h + owners s * degree ≤ inverseHead s h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right degree (Nat.le_add_right (owners s) (fields s))) _
  have hfld : inverseHead s h+fields s=targetsHead s h := rfl
  have htgt : targetsHead s h+baseArcs s=shiftsHead s h := rfl
  have hsh : shiftsHead s h+baseArcs s=stopAddress s h := rfl
  have q0 : (q 0).val = degree := Nat.mod_eq_of_lt hdw
  have q1 : (q 1).val = nL := Nat.mod_eq_of_lt hlw
  have q2 : (q 2).val = rowsHead s h := Nat.mod_eq_of_lt (by omega : rowsHead s h < 2^w)
  have q3 : (q 3).val = inverseHead s h := Nat.mod_eq_of_lt (by omega : inverseHead s h < 2^w)
  have q4 : (q 4).val = targetsHead s h := Nat.mod_eq_of_lt (by omega : targetsHead s h < 2^w)
  have q5 : (q 5).val = shiftsHead s h := Nat.mod_eq_of_lt (by omega : shiftsHead s h < 2^w)
  have step (e : (V×Tag)×Fin degree) :
      let i := Fin.ofNat (2^w) (baseIndex vertices tags e).val
      (SlotBaseScan.rowAddr q i).val < targetsHead s h ∧ (SlotBaseScan.invAddr q m i).val < targetsHead s h ∧
        SlotBaseScan.target q m i = Fin.ofNat _ (baseIndex vertices tags (I.graph.base.target e)).val ∧
        SlotBaseScan.displacement q m i = Fin.ofNat _ (lanes (I.graph.displacement e)).val := by
    intro i
    have hE : (baseIndex vertices tags e).val < baseArcs s := (baseIndex vertices tags e).isLt
    have hi : i.val = (baseIndex vertices tags e).val := Nat.mod_eq_of_lt (by omega)
    let source := laneZeroRow degree nL (baseIndex vertices tags e).val
    let field := m (rowsHead s h + source)
    have exactRead := base_lookup P subdiv vertices tags lanes hc hφ layout hd hJ hzero m e
      (by change fields s ≤ 2^w; omega) (by change owners s*degree ≤ 2^w; omega) tab
    obtain ⟨hsource, hfield, htarget⟩ := exactRead
    change source < owners s*degree at hsource
    change field.val+1 < fields s at hfield
    have rf : (q 2).val + laneZeroRow (q 0).val (q 1).val i.val < 2^w := by
      rw [q2,q0,q1,hi]; change rowsHead s h+source < 2^w; omega
    have iv : (q 3).val+((m ((q 2).val+laneZeroRow (q 0).val (q 1).val i.val)).val+1) < 2^w := by
      rw [q3,q2,q0,q1,hi]; change inverseHead s h+(field.val+1) < 2^w; omega
    have read := SlotBaseScan.read_addresses q m i hw rf iv
    have out := SlotBaseScan.outputs_eq q m i hw rf iv
    dsimp only at read out
    rw [q0,q1,q2,q3,hi] at read out
    change (SlotBaseScan.rowAddr q i).val = rowsHead s h+source ∧
      (SlotBaseScan.invAddr q m i).val = inverseHead s h+(field.val+1) at read
    rw [htarget] at out
    exact ⟨by rw [read.1]; omega, by rw [read.2]; omega, out⟩
  have outside : SlotBaseScan.ReadsOutside q m (baseArcs s) := by
    intro i hi a ha
    let e := (baseIndex vertices tags (degree := degree)).symm ⟨i,hi⟩
    have he : (baseIndex vertices tags e).val = i := congrArg Fin.val ((baseIndex vertices tags).apply_symm_apply ⟨i,hi⟩)
    obtain ⟨hr, hv, _⟩ := step e
    rw [he] at hr hv
    have ha' : a.val < targetsHead s h := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl|rfl
      · exact hr
      · exact hv
    exact ⟨Or.inl (q4 ▸ ha'), Or.inl (by rw [q5]; omega)⟩
  obtain ⟨rs, run⟩ := SlotBaseScan.run q m (baseArcs s) (by omega) (by omega) (Or.inl (by omega)) outside
  refine ⟨rs,run.executed,run.cursor,⟨?_,?_⟩,?_,run.cost,fun r hr ↦ (run.calls r hr).2⟩
  · intro e
    have hj : (baseIndex vertices tags e).val < baseArcs s := (baseIndex vertices tags e).isLt
    have he := run.first _ hj
    rw [q4,(step e).2.2.1] at he
    rw [he,Fin.val_ofNat, Nat.mod_eq_of_lt (by have ht : (baseIndex vertices tags (I.graph.base.target e)).val < baseArcs s := (baseIndex vertices tags (I.graph.base.target e)).isLt; omega)]
  · intro e
    have hj : (baseIndex vertices tags e).val < baseArcs s := (baseIndex vertices tags e).isLt
    have he := run.second _ hj
    rw [q5,(step e).2.2.2] at he
    rw [he,Fin.val_ofNat,Nat.mod_eq_of_lt ((lanes (I.graph.displacement e)).isLt.trans hlw)]
  · intro a ha
    exact run.frame a (by rw [q4]; omega) (by rw [q5]; omega)

/-- Starting from the selected records and fresh counters, construct the
absolute endpoint arrays and the next base graph in physical RAM. No rank
oracle or sorted input rows are required. -/
theorem run_selected (layout : Bool) (h : Heads) (hc : 2 ≤ c) (hφ : P.slots.ValidTagOffsets P.tagShift P.offset)
    (hd : survivingDegree d c subdiv ≤ degree) (hJ : 1 < J) (hlane : (lanes 0).val = 0)
    (hdeg : 0 < degree) (hdw : degree < 2^w) (mem : Memory w) :
    let s : Shape := ⟨N,J,nL,d,c,subdiv,degree⟩
    let g := bank s h w .genuineOwners
    let p := bank s h w .dummyOwners
    let D := slotDirectory P subdiv vertices tags lanes layout (pad := pad s)
    let hD := fun b ↦ (slotDirectory_degree P subdiv vertices tags lanes hc layout b).trans (Nat.add_sub_of_le hd)
    let := P.slotIdentifierOrder vertices tags subdiv
    let I := P.regularizedSlotIndexing hc hφ layout subdiv hd tags hJ
    GenuineTables P subdiv vertices tags lanes layout g mem → DummyTables vertices tags lanes (pad s) p mem →
    h.oldArc+4*(oldBaseArcCount N J d c*nL) ≤ h.scratch → h.role+8 ≤ h.scratch →
    h.subdivisions+4 ≤ h.scratch → h.nextSite+sites s ≤ h.scratch → stopAddress s h < 2^w →
    (∀ u : Word w, u.val < owners s+fields s → mem (h.scratch+fields s+u.val)=0) →
    ∃ r : Reports w, r.Native s h mem ∧ r.Cursors s ∧
      Tables D degree (rowsHead s h) (inverseHead s h) hD (r.final mem) ∧
      BaseMatching vertices tags lanes I.graph (targetsHead s h) (shiftsHead s h) (r.final mem) ∧
      (∀ a, a < h.scratch ∨ stopAddress s h ≤ a → r.final mem a = mem a) ∧
      RAMBuckets.cost Report.probes r.all =
        6*genuineCount s+3*dummyCount s+5*fields s+3*(owners s*degree)+5*baseArcs s ∧
      ∀ rep ∈ r.all, rep.events.length ≤ 48 := by
  intro s g p D hD order I hg hp ho hrole hsub hn hfit hzero
  have input := input_of_tables (degree := degree) P subdiv vertices tags lanes layout mem h hg hp ho hrole hsub hn hfit
  have hrow : rowsHead s h+owners s*degree ≤ inverseHead s h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right degree (Nat.le_add_right (owners s) (fields s))) _
  have hfld : inverseHead s h+fields s=targetsHead s h := rfl
  have htgt : targetsHead s h+baseArcs s=shiftsHead s h := rfl
  have hsh : shiftsHead s h+baseArcs s=stopAddress s h := rfl
  have hbase : h.scratch ≤ rowsHead s h := by unfold rowsHead; omega
  obtain ⟨gs,ds,fs,ss,hgRun,hdRun,hfRun,hsRun,tab,cg,cd,cf,cs,frame,cost,wg,wd,wf,ws⟩ :=
    SlotSchedule.run D g p mem input hdeg hdw hD (by change targetsHead s h < 2^w; omega) hzero
  let m₄ := after (after (after (after mem (eventLog gs)) (eventLog ds)) (eventLog fs)) (eventLog ss)
  have ht : Tables D degree (rowsHead s h) (inverseHead s h) hD m₄ := tab
  obtain ⟨bs, hbRun, cb, matching, frameB, costB, wb⟩ := materialize P subdiv vertices tags lanes layout h hc hφ hd hJ
    hlane hp.twoFits hdw (hg.laneCount ▸ (g 0).isLt) m₄ hfit ht
  change ∀ a, a < targetsHead s h ∨ stopAddress s h ≤ a → after m₄ (eventLog bs) a = m₄ a at frameB
  let r : Reports w := ⟨gs,ds,fs,ss,bs⟩
  refine ⟨r, ⟨hgRun,hdRun,hfRun,hsRun,hbRun⟩, ⟨cg,cd,cf,cs,cb⟩, ⟨?_,?_⟩, matching, ?_, ?_, ?_⟩
  · intro e
    have he : (sortedFields D degree hD e).val < owners s*degree := (sortedFields D degree hD e).isLt
    exact (frameB _ (Or.inl (by omega))).trans (ht.bySlot e)
  · intro e
    have he : (D.address e).val < fields s := (D.address e).isLt
    exact (frameB _ (Or.inl (by omega))).trans (ht.byField e)
  · intro a ha
    have h₁ : a < h.scratch ∨ targetsHead s h ≤ a := by omega
    exact (frameB a (by omega)).trans (frame a h₁)
  · change RAMBuckets.cost Report.probes ((gs++ds++fs++ss)++bs) = _
    rw [RAMBuckets.cost_append,cost,costB]; rfl
  · intro rep hr
    change rep ∈ gs++ds++fs++ss++bs at hr
    simp only [List.mem_append] at hr
    rcases hr with (((hr|hr)|hr)|hr)|hr
    · exact (wg rep hr).le
    · rw [wd rep hr]; decide
    · rw [wf rep hr]; decide
    · rw [ws rep hr]; decide
    · rw [wb rep hr]; decide

end CompressorRecords.SlotLevel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBaseFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.Refresh.oldPortMatching_apply _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_val _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.CursorNetwork.paddedSlotGraph_target _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses of the lane-zero base matching scan

Each base arc uses the real outgoing row to locate the adjacent incoming
field in the inverse table. Both lookups precede the output columns, so
the same sorted endpoint tables remain valid on every visit. The native
reports read within the row and inverse tables and write within the target
and displacement columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotLevel

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotSchedule
open scoped Fin.CommRing

variable {w : ℕ}

private theorem write_row (s : Shape) (h : Heads) (fit : stopAddress s h < 2^w)
    (m : Memory w) {j : ℕ} (hj : j < baseArcs s) :
    Writes (BaseWriteRegion s h) (SlotBaseScan.events (bank s h w .baseMatching) m (j : Word w)) := by
  let q := bank s h w .baseMatching
  have htgt : targetsHead s h + baseArcs s = shiftsHead s h := rfl
  have hsh : shiftsHead s h + baseArcs s = stopAddress s h := rfl
  have q4 : (q 4).val = targetsHead s h := Nat.mod_eq_of_lt (by omega : targetsHead s h < 2^w)
  have q5 : (q 5).val = shiftsHead s h := Nat.mod_eq_of_lt (by omega : shiftsHead s h < 2^w)
  have hj' : (j : Word w).val = j := Nat.mod_eq_of_lt (by omega)
  intro a v ha
  change Event.write a v ∈ SlotBaseScan.events q m (j : Word w) at ha
  simp [SlotBaseScan.events] at ha
  rcases ha with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> unfold BaseWriteRegion
  · rw [Fin.val_add,q4,hj',Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Fin.val_add,q5,hj',Nat.mod_eq_of_lt (by omega)]
    omega

/-- Lift read bounds on a single visit to its full segment. All earlier
writes are above the two input tables. -/
private theorem scan_regions (s : Shape) (h : Heads) (m : Memory w) (rs : List (Report w))
    (fit : stopAddress s h < 2^w) (readable : ℕ → Prop)
    (rd : ∀ j < baseArcs s, ∀ curr : Memory w, Agree (BaseReadRegion s h) m curr →
      Reads readable (SlotBaseScan.events (bank s h w .baseMatching) curr (j : Word w)))
    (run : runSegment ((template SlotBaseScan.code 0).instantiate w (bank s h w .baseMatching)).program
      33 (some 0) m (List.replicate (baseArcs s) []) = some rs) :
    StageFrame.Scanned 0 (baseArcs s) rs ∧ Reads readable (eventLog rs) ∧
      Writes (BaseWriteRegion s h) (eventLog rs) := by
  let q := bank s h w .baseMatching
  let P := ((template SlotBaseScan.code 0).instantiate w q).program
  have step (j : ℕ) (_ : 0 ≤ j) (hj : j < baseArcs s) (curr : Memory w)
      (agree : Agree (BaseReadRegion s h) m curr) :
      Agree (BaseReadRegion s h) m (after curr (SlotBaseScan.events q curr (j : Word w))) ∧
      Reads readable (SlotBaseScan.events q curr (j : Word w)) ∧
      Writes (BaseWriteRegion s h) (SlotBaseScan.events q curr (j : Word w)) := by
    have wr := write_row s h fit curr hj
    refine ⟨fun x hx ↦ (agree x hx).trans (after_outside curr wr ?_).symm, rd j hj curr agree, wr⟩
    exact fun hw ↦ hx.2.not_ge hw.1
  have hs := StageFrame.scan P 33 0 (baseArcs s) (fun _ ↦ Agree (BaseReadRegion s h) m)
    (SlotBaseScan.events q) readable (BaseWriteRegion s h) (fun j _ _ curr ↦ SlotBaseScan.native q curr _)
    step (Nat.zero_le _) m rs (fun _ _ ↦ rfl) (by simpa using run)
  exact ⟨hs.1, hs.2.2⟩

variable {V H Tag L : Type*} {d c N J nL degree : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L] [Module (ZMod 2) Tag]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- In the memory left by scatter, the sorted source row contains the field of
the lane-zero outgoing end. Its successor is the incoming field of the same
arc. These two fitting addresses account for every external read of the pass. -/
theorem base_footprint (layout : Bool) (h : Heads) (hc : 2 ≤ c)
    (hφ : P.slots.ValidTagOffsets P.tagShift P.offset) (hd : survivingDegree d c subdiv ≤ degree)
    (hJ : 1 < J) (hlane : (lanes 0).val = 0) (hw : 2 < 2^w)
    (hdw : degree < 2^w) (hlw : nL < 2^w) (m : Memory w) (rs : List (Report w)) :
    let s : Shape := ⟨N,J,nL,d,c,subdiv,degree⟩
    let D := slotDirectory P subdiv vertices tags lanes layout (pad := pad s)
    let hD := fun b ↦ (slotDirectory_degree P subdiv vertices tags lanes hc layout b).trans (Nat.add_sub_of_le hd)
    let q := bank s h w .baseMatching
    stopAddress s h < 2^w → Tables D degree (rowsHead s h) (inverseHead s h) hD m →
    runSegment ((template SlotBaseScan.code 0).instantiate w q).program 33
      (some 0) m (List.replicate (baseArcs s) []) = some rs →
    StageFrame.Scanned 0 (baseArcs s) rs ∧ Reads (BaseReadRegion s h) (eventLog rs) ∧
      Writes (BaseWriteRegion s h) (eventLog rs) := by
  intro s D hD q fit tab run
  apply scan_regions s h m rs fit _ _ run
  intro j hj curr agree
  have rowCap : rowsHead s h + owners s * degree ≤ inverseHead s h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right degree (Nat.le_add_right (owners s) (fields s))) _
  have hf : inverseHead s h + fields s = targetsHead s h := rfl
  have ht : targetsHead s h + baseArcs s = shiftsHead s h := rfl
  have hs : shiftsHead s h + baseArcs s = stopAddress s h := rfl
  let e := (baseIndex vertices tags (degree := degree)).symm ⟨j,hj⟩
  have he : (baseIndex vertices tags e).val = j :=
    congrArg Fin.val ((baseIndex vertices tags).apply_symm_apply ⟨j,hj⟩)
  have hb := base_lookup P subdiv vertices tags lanes hc hφ layout hd hJ hlane m e
    (by change fields s ≤ 2^w; omega) (by change owners s * degree ≤ 2^w; omega) tab
  rw [he] at hb
  let source := laneZeroRow degree nL j
  have hsource : source < owners s * degree := hb.1
  have hread : BaseReadRegion s h (rowsHead s h + source) := by
    unfold BaseReadRegion; omega
  have hfield : (curr (rowsHead s h + source)).val + 1 < fields s := by
    rw [← agree _ hread]
    exact hb.2.1
  have q0 : (q 0).val = degree := Nat.mod_eq_of_lt hdw
  have q1 : (q 1).val = nL := Nat.mod_eq_of_lt hlw
  have q2 : (q 2).val = rowsHead s h := Nat.mod_eq_of_lt (by omega : rowsHead s h < 2^w)
  have q3 : (q 3).val = inverseHead s h := Nat.mod_eq_of_lt (by omega : inverseHead s h < 2^w)
  have ji : (j : Word w).val = j := Nat.mod_eq_of_lt (by omega)
  have addrs := SlotBaseScan.read_addresses q curr (j : Word w) hw
    (by rw [q0,q1,q2,ji]; change rowsHead s h + source < 2^w; omega)
    (by dsimp only; rw [q0,q1,q2,q3,ji]; change inverseHead s h + ((curr (rowsHead s h + source)).val+1) < 2^w; omega)
  dsimp only at addrs
  rw [q0,q1,q2,q3,ji] at addrs
  change (SlotBaseScan.rowAddr q (j : Word w)).val = rowsHead s h + source ∧
    (SlotBaseScan.invAddr q curr (j : Word w)).val =
      inverseHead s h + ((curr (rowsHead s h + source)).val+1) at addrs
  intro a v ha
  change Event.read a v ∈ SlotBaseScan.events q curr (j : Word w) at ha
  simp [SlotBaseScan.events] at ha
  rcases ha with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · rwa [addrs.1]
  · rw [addrs.2]
    unfold BaseReadRegion
    omega

/-- The native reports and final tables supplied by `run_selected` suffice:
the base pass writes only above the scatter tables, so the final table
readback also holds at entry to this pass. -/
theorem selected_base_footprint (layout : Bool) (h : Heads) (hc : 2 ≤ c)
    (hφ : P.slots.ValidTagOffsets P.tagShift P.offset) (hd : survivingDegree d c subdiv ≤ degree)
    (hJ : 1 < J) (hlane : (lanes 0).val = 0) (hw : 2 < 2^w)
    (hdw : degree < 2^w) (hlw : nL < 2^w) (mem : Memory w) (r : Reports w) :
    let s : Shape := ⟨N,J,nL,d,c,subdiv,degree⟩
    let D := slotDirectory P subdiv vertices tags lanes layout (pad := pad s)
    let hD := fun b ↦ (slotDirectory_degree P subdiv vertices tags lanes hc layout b).trans (Nat.add_sub_of_le hd)
    stopAddress s h < 2^w → r.Native s h mem →
    Tables D degree (rowsHead s h) (inverseHead s h) hD (r.final mem) →
    StageFrame.Scanned 0 (baseArcs s) r.bases ∧ Reads (BaseReadRegion s h) (eventLog r.bases) ∧
      Writes (BaseWriteRegion s h) (eventLog r.bases) := by
  intro s D hD fit native tab
  let m := after (after (after (after mem (eventLog r.genuine)) (eventLog r.dummy)) (eventLog r.append))
    (eventLog r.scatter)
  have run := native.2.2.2.2
  have wr := (scan_regions s h m r.bases fit (fun _ ↦ True) (fun _ _ _ _ _ _ _ ↦ trivial) run).2.2
  have same (x : ℕ) (hx : x < targetsHead s h) : r.final mem x = m x :=
    after_outside m wr (fun hw ↦ hx.not_ge hw.1)
  apply base_footprint P subdiv vertices tags lanes layout h hc hφ hd hJ hlane hw hdw hlw m r.bases fit _ run
  have rowCap : rowsHead s h + owners s * degree ≤ inverseHead s h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right degree (Nat.le_add_right (owners s) (fields s))) _
  have hf : inverseHead s h + fields s = targetsHead s h := rfl
  constructor
  · intro e
    have he : (sortedFields D degree hD e).val < owners s * degree := (sortedFields D degree hD e).isLt
    exact (same (rowsHead s h + (sortedFields D degree hD e).val) (by omega)).symm.trans (tab.bySlot e)
  · intro e
    have he : (D.address e).val < fields s := (D.address e).isLt
    exact (same (inverseHead s h + (D.address e).val) (by omega)).symm.trans (tab.byField e)

end CompressorRecords.SlotLevel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerAux
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native initialization of the auxiliary endpoint owner tables

One eight-cell scan writes the selected layout's A, B, and D column offsets.
Another scan rotates the tag digit of each site, keeping its vertex and lane.
Both tables are produced by fixed straight-line programs, using one write per
cell and no external reads.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwners.Aux

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open Compression Compression.SurvivingSlots Slots SlotSchedule

variable {w : ℕ}

private theorem val_wd {i : ℕ} (hi : i < 2^w) : (wd (w := w) i).val = i := Nat.mod_eq_of_lt hi

private theorem add_wd (a b : ℕ) : wd (w := w) a + wd b = wd (a+b) :=
  Fin.ext (Nat.add_mod a b (2^w)).symm

private theorem mul_wd (a b : ℕ) : wd (w := w) a * wd b = wd (a*b) :=
  Fin.ext (Nat.mul_mod a b (2^w)).symm

private theorem wd_val (b : Word w) : wd b.val = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)

private theorem div_wd {a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    div (wd (w := w) a) (wd b) = wd (a/b) := by
  change Fin.ofNat _ ((wd a : Word w).val/(wd b : Word w).val) = _
  rw [val_wd ha, val_wd hb]

private theorem mod_wd {a b : ℕ} (ha : a < 2^w) (hb : b < 2^w) :
    mod (wd (w := w) a) (wd b) = wd (a%b) := by
  change Fin.ofNat _ ((wd a : Word w).val%(wd b : Word w).val) = _
  rw [val_wd ha, val_wd hb]

private theorem oneWrite_after (n : ℕ) (a v : Word w) (m : Memory w) :
    after m (oneWrite n a v) = writeMemory m a v := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem oneWrite_work (n : ℕ) (a v : Word w) :
    countProbes (oneWrite n a v) = 1 ∧ (oneWrite n a v).length = n+2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [oneWrite, List.replicate_succ, List.cons_append, countProbes, List.length_cons]
    exact ⟨ih.1, by change (oneWrite n a v).length+1 = _; omega⟩

theorem role_native (p : Fin 2 → Word w) (m : Memory w) (i : Word w) :
    let M := (template roleCode 0).instantiate w p
    execute M.program 26 (M.program.start i) m [] = some
      ⟨oneWrite 23 (p 1+i) (roleValue (p 0) i), some (i+1)⟩ := by
  let M := (template roleCode 0).instantiate w p
  change execute M.program (1+roleCode.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace]; rfl

open scoped Fin.CommRing in
/-- The program implements the selected layout's outgoing and incoming roles
on all eight entries of the finite role table. -/
theorem roleValue_eq (layout : Bool) (t : Fin 4) (s : Fin 2) (hw : 8 ≤ 2^w) :
    roleValue (wd (w := w) layout.toNat) (wd (2*t.val+s.val)) =
      wd (roleOffset (endRole layout (decide (s=1)) t)) := by
  have h2 : 2 < 2^w := by omega
  have hs : s.val < 2 := s.isLt
  have ht : t.val < 4 := t.isLt
  have hfield : 2*t.val+s.val < 2^w := by omega
  have hlt : t.val < 2^w := by omega
  have modField : (2*t.val+s.val)%2 = s.val := by omega
  have divField : (2*t.val+s.val)/2 = t.val := by omega
  change choose (mod (wd _) (wd 2)) (choose (div (div (wd _) (wd 2)) (wd 2)) _
    (choose (mod (div (wd _) (wd 2)) (wd 2)) _ _))
    (choose (xor (mod (div (wd _) (wd 2)) (wd 2)) (div (div (wd _) (wd 2)) (wd 2))) _ _) = _
  rw [div_wd hfield h2, mod_wd hfield h2, modField, divField, div_wd hlt h2, mod_wd hlt h2]
  have hx : xor (wd (w := w) (t.val%2)) (wd (t.val/2)) = wd ((t.val%2) ^^^ (t.val/2)) := by
    change Fin.ofNat _ ((wd (t.val%2) : Word w).val ^^^ (wd (t.val/2) : Word w).val) = _
    rw [val_wd (by omega : t.val%2 < 2^w), val_wd (by omega : t.val/2 < 2^w)]
  rw [hx]
  fin_cases t <;> fin_cases s <;> cases layout <;>
    simp [endRole, sourceRole, targetRole, roleOffset, choose, wd]

theorem next_native (p : Fin 3 → Word w) (m : Memory w) (i : Word w) :
    let M := (template nextCode 0).instantiate w p
    execute M.program 19 (M.program.start i) m [] = some
      ⟨oneWrite 16 (p 2+i) (nextValue p i), some (i+1)⟩ := by
  let M := (template nextCode 0).instantiate w p
  change execute M.program (1+nextCode.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace]; rfl

variable {V Tag L : Type*} {N J nL : ℕ}
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- Numeric cycle with the same original vertex and lane even when the tag wraps. -/
theorem nextValue_eq (p : Fin 3 → Word w) (b : Fin (N*(J*nL)))
    (hl : (p 0).val = nL) (ht : (p 1).val = J) (fit : N*(J*nL) ≤ 2^w) :
    let site := siteIndex vertices tags lanes
    nextValue p (wd b.val) = wd (site (dummyEnd tags true (site.symm b))).val := by
  intro site
  obtain ⟨⟨v,t,l⟩,rfl⟩ := site.surjective b
  let vertex := (vertices v).val
  let tag := (tags t).val
  let lane := (lanes l).val
  have hi : (site (v,t,l)).val = (vertex*J+tag)*nL+lane := by
    change lane+nL*tag+(J*nL)*vertex = _; ring
  have htag : tag < J := (tags t).isLt
  have hlane : lane < nL := (lanes l).isLt
  have hcap := (site (v,t,l)).isLt.trans_le fit
  have hlw : nL < 2^w := hl ▸ (p 0).isLt
  have htw : J < 2^w := ht ▸ (p 1).isLt
  have hp0 : p 0 = wd nL := hl ▸ (wd_val (p 0)).symm
  have hp1 : p 1 = wd J := ht ▸ (wd_val (p 1)).symm
  have lower (b m u : ℕ) (hu : u < m) : (b*m+u)/m = b := by
    rw [Nat.mul_comm b m, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu, Nat.add_zero]
  have hb : vertex*J+tag < 2^w := by
    have := (Nat.div_le_self (site (v,t,l)).val nL).trans_lt hcap
    rwa [hi, lower _ _ _ hlane] at this
  rw [Equiv.symm_apply_apply]
  change nextValue p (wd (site (v,t,l)).val) = wd (site (v,tags.symm (finRotate J (tags t)),l)).val
  have he : (site (v,tags.symm (finRotate J (tags t)),l)).val =
      (vertex*J+(finRotate J (tags t)).val)*nL+lane := by
    change lane+nL*(tags (tags.symm _)).val+(J*nL)*vertex = _
    rw [tags.apply_symm_apply]; ring
  let := (tags t).neZero
  rw [he, finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  simp only [nextValue, hp0, hp1, hi]
  rw [div_wd (hi ▸ hcap) hlw, mod_wd (hi ▸ hcap) hlw, lower _ _ _ hlane, Nat.mul_add_mod_of_lt hlane,
    div_wd hb htw, mod_wd hb htw, lower _ _ _ htag, Nat.mul_add_mod_of_lt htag]
  change (wd vertex * wd J + mod (wd tag + wd 1) (wd J))*wd nL+wd lane = _
  rw [add_wd, mod_wd (by omega : tag+1 < 2^w) htw, mul_wd, add_wd, mul_wd, add_wd]

private theorem direct_run {C : Type*} (P : Program w C) (fuel n count : ℕ) (base : Word w)
    (value : Word w → Word w) (initial : Memory w) (fit : base.val+count ≤ 2^w)
    (visit : ∀ (m : Memory w) (i : Word w), execute P fuel (P.start i) m [] =
      some ⟨oneWrite n (base+i) (value i), some (i+1)⟩) :
    ∃ rs, FilledRun P fuel 1 (n+2) count base (fun i => value (wd i)) initial rs := by
  apply filled_run _ _ _ _ _ _ _ _ fit
  intro i _ _ m _
  have hnext : wd (w := w) i + 1 = wd (i+1) := add_wd i 1
  have hadd : base + wd i = wd (base.val+i) := by
    simpa only [wd_val] using add_wd (w := w) base.val i
  exact ⟨_, (visit m (wd i)).trans (by rw [hnext]), (oneWrite_after ..).trans (by rw [hadd]),
    (oneWrite_work ..).1, (oneWrite_work ..).2⟩

/-- Fill the finite role table. Its final cells are the role offsets needed
by the selected layout, with the outgoing cell first in each pair. -/
theorem roles_run (layout : Bool) (p : Fin 2 → Word w) (initial : Memory w)
    (hl : p 0 = wd layout.toNat) (fit : (p 1).val+8 ≤ 2^w) :
    let P := ((template roleCode 0).instantiate w p).program
    ∃ rs, FilledRun P 26 1 25 8 (p 1) (fun i => roleValue (p 0) (wd i)) initial rs ∧
      ∀ (t : Fin 4) (s : Fin 2), (after initial (eventLog rs) ((p 1).val+(2*t.val+s.val))).val =
        roleOffset (endRole layout (decide (s=1)) t) := by
  intro P
  obtain ⟨rs,hr⟩ := direct_run P 26 23 8 (p 1) (roleValue (p 0)) initial fit (role_native p)
  refine ⟨rs,hr,fun t s => ?_⟩
  have hi : 2*t.val+s.val < 8 := by have := t.isLt; have := s.isLt; omega
  rw [hr.filled _ hi, hl, roleValue_eq _ _ _ (by omega), val_wd (by have := role_lt' (endRole layout (decide (s=1)) t); omega)]
where
  role_lt' (r : PackedRole) : roleOffset r < 3 := by cases r <;> decide

/-- Build the entire cyclic successor table directly from the two radices.
The result satisfies the input predicate used by the native dummy worker. -/
theorem next_run (p q : Fin 3 → Word w) (initial : Memory w)
    (hl : (p 0).val = nL) (ht : (p 1).val = J) (pad : ℕ) (hp : (q 0).val = pad)
    (start : q 1 = p 2) (hw : 2 < 2^w) (fit : (p 2).val+N*(J*nL) ≤ 2^w) :
    let P := ((template nextCode 0).instantiate w p).program
    ∃ rs, FilledRun P 19 1 18 (N*(J*nL)) (p 2) (fun i => nextValue p (wd i)) initial rs ∧
      DummyTables vertices tags lanes pad q (after initial (eventLog rs)) := by
  intro P
  obtain ⟨rs,hr⟩ := direct_run P 19 16 _ (p 2) (nextValue p) initial fit (next_native p)
  refine ⟨rs,hr,hw,hp,start ▸ fit,fun b => ?_⟩
  rw [start, hr.filled _ b.isLt, nextValue_eq vertices tags lanes p b hl ht (by omega)]
  exact val_wd ((siteIndex vertices tags lanes _).isLt.trans_le (by omega))

end CompressorRecords.SlotOwners.Aux

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotState
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Passing the sorted shrinking graph to the next compressor state

The graph used by `State.shrinkNext` uses the same current base index, binary
tag index, subdivisions and common layout as the native slot builder. Its
base-arc numbers are exactly the ordinary port numbers in the shared
incidence directory. A scatter of the forward base table constructs the
inverse at the same numerical indices.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {a b g w : ℕ}
  {δ factor : ℝ}
  {k : Type*}
  [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.instDecidableEqBase_p0
/-- The kernel's actual branch and the native builder have identical topology. -/
theorem next_baseMatching (targets shifts : ℕ) (m : Memory w) :
    let l := selectedLayout X B sel
    let tags := bitWordFinEquiv (packingTagBits (2^a))
    let I := X.shrinkStateIndex ready l
    BaseMatching X.baseIndex tags (bitWordFinEquiv g) I.graph targets shifts m →
      BaseForward (X.shrinkNext B ready sel) targets shifts m := by
  intro l tags I h
  let Y := X.shrinkNext B ready sel
  have idx (e : Y.Base × Fin (2^b)) : (IncidenceDirectory.baseOrder Y e).val =
      (SlotSchedule.baseIndex X.baseIndex tags e).val := rfl
  constructor
  · intro e
    rw [idx,idx]
    exact Fin.ext ((h.targetAt e).trans (Nat.mod_eq_of_lt ((h.targetAt e) ▸ (m _).isLt)).symm)
  · intro e
    rw [idx]
    exact Fin.ext ((h.shiftAt e).trans (Nat.mod_eq_of_lt ((h.shiftAt e) ▸ (m _).isLt)).symm)

/-- Native slot construction directly on the same selected state as the
compression kernel, using the canonical next-level port addresses. -/
theorem next_run (h : Heads) (mem : Memory w) (hdw : 2^b < 2^w) :
    let s := levelShape (b := b) X
    let l := selectedLayout X B sel
    let p := X.packingData
    let tags := bitWordFinEquiv (packingTagBits (2^a))
    let lanes := bitWordFinEquiv g
    let g₀ := bank s h w .genuineOwners
    let d₀ := bank s h w .dummyOwners
    let D := slotDirectory p s.subdivisions X.baseIndex tags lanes l (pad := pad s)
    let hD := fun owner ↦ (slotDirectory_degree p s.subdivisions X.baseIndex tags lanes (two_le_packingColors a) l owner).trans
      (Nat.add_sub_of_le ready.degree_budget)
    GenuineTables p s.subdivisions X.baseIndex tags lanes l g₀ mem →
    DummyTables X.baseIndex tags lanes (pad s) d₀ mem →
    h.oldArc+4*(oldBaseArcCount s.bases s.tags s.oldDegree s.colors*s.lanes) ≤ h.scratch →
    h.role+8 ≤ h.scratch → h.subdivisions+4 ≤ h.scratch → h.nextSite+sites s ≤ h.scratch → stopAddress s h < 2^w →
    (∀ u : Word w, u.val < owners s+fields s → mem (h.scratch+fields s+u.val)=0) →
    ∃ r : Reports w, r.Native s h mem ∧ r.Cursors s ∧
      Tables D (2^b) (rowsHead s h) (inverseHead s h) hD (r.final mem) ∧
      BaseForward (X.shrinkNext B ready sel) (targetsHead s h) (shiftsHead s h) (r.final mem) ∧
      (∀ addr, addr < h.scratch ∨ stopAddress s h ≤ addr → r.final mem addr = mem addr) ∧
      RAMBuckets.cost Report.probes r.all =
        6*genuineCount s+3*dummyCount s+5*fields s+3*(owners s*2^b)+5*baseArcs s := by
  intro s l p tags lanes g₀ d₀ D hD hg hp ho hr hs hn fit hz
  have hJ : 1 < 2^packingTagBits (2^a) := Nat.one_lt_two_pow (Nat.succ_pos _).ne'
  have hlane : (lanes 0).val = 0 := by simpa using bitWordFinEquiv_add_val (0 : BitWord g) 0
  obtain ⟨r,hNative,hCursors,tab,hBase,hFrame,hCost,_⟩ := SlotLevel.run_selected p s.subdivisions X.baseIndex tags lanes l h
    (two_le_packingColors a) (orderedDyadicPacking_validTags X.slots X.baseIndex) ready.degree_budget hJ hlane
    (Nat.two_pow_pos b) hdw mem hg hp ho hr hs hn fit hz
  exact ⟨r,hNative,hCursors,tab,next_baseMatching X B ready sel _ _ _ hBase,hFrame,hCost⟩

end CompressorRecords.ShrinkSlots

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBuildInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Preparing the input tables for the selected slot directory

Four independent one-call phases publish the subdivision lengths. The following
scans write the selected roles, compute the cyclic site successor and clear every
append counter. The old arc and split-width rows precede the newly allocated
tables and survive all seven phases.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Preparation

open Compression Compression.PackingData SlotOwners SlotLevel Slots
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

/-- The four one-call phases restart their local cursor and publish one value each. -/
theorem publish_run (base : ℕ) (values : Fin 4 → ℕ) (mem : Memory w) (i : Fin 4) :
    let P := ((BlockPlanner.publish (.lit (base+i.val)) (.lit (values i))).worker.table.instantiate
      w (publishBank base values w i)).program
    runSegment P 7 (some 0) mem [[]] = some [published base values w i] := by
  intro P
  have he := (BlockPlanner.publish_native (.lit (base+i.val)) (.lit (values i))
    (publishBank base values w i) 0 mem).1
  change execute P 7 (P.start 0) mem [] = some ⟨_,some (0+1)⟩ at he
  simp only [runSegment,he,Option.map_some,List.cons.injEq,Option.some.injEq,and_true]
  simp only [zero_add]
  rfl

private theorem published_after (base : ℕ) (values : Fin 4 → ℕ) (mem : Memory w)
    (fit : base+4 ≤ 2^w) (addr : ℕ) :
    let final := after mem (eventLog (List.ofFn (published base values w)))
    (∀ i : Fin 4, addr = base+i.val → final addr = word (values i)) ∧
      (addr < base ∨ base+4 ≤ addr → final addr = mem addr) := by
  have val (i : Fin 4) : (word (w := w) (base+i.val)).val = base+i.val :=
    Nat.mod_eq_of_lt (by have := i.isLt; omega)
  let update (m : Memory w) (i : Fin 4) := writeMemory m (word (base+i.val)) (word (values i))
  change (∀ i : Fin 4, addr = base+i.val →
    update (update (update (update mem 0) 1) 2) 3 addr = _) ∧
    (addr < base ∨ base+4 ≤ addr → update (update (update (update mem 0) 1) 2) 3 addr = _)
  simp only [update,writeMemory]
  rw [val 3,val 2,val 1,val 0]
  simp only [Fin.val_zero, show (1 : Fin 4).val = 1 by rfl,
    show (2 : Fin 4).val = 2 by rfl, show (3 : Fin 4).val = 3 by rfl]
  constructor
  · rintro i rfl
    fin_cases i <;> simp +arith
  · intro ha
    repeat rw [ite_eq_right (by omega)]

private theorem cost_one (rs : List (Report w)) (hp : ∀ r ∈ rs, r.probes = 1) :
    RAMBuckets.cost Report.probes rs = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [RAMBuckets.cost,hp r (by simp),ih (fun q hq ↦ hp q (by simp [hq])),List.length_cons,Nat.mul_succ]
    omega

variable {a b g : ℕ} (X : State a (packingLaneBits a g))

/-- The prepared memory supplies both owner workers and all zero append counters.
Every external cell before the role table or beyond the counters retains its
initial value. The older split-width rows can therefore use the same frame. -/
theorem run (h : Heads) (layout : Bool) (mem : Memory w) :
    let s := levelShape (b := b) X
    let tags := bitWordFinEquiv (Shrink.J a)
    let lanes := bitWordFinEquiv g
    DemandRAM.RoleColumns X layout h.oldArc mem →
    h.oldArc+4*DemandRAM.absoluteCount X ≤ h.role → h.role+8 ≤ h.nextSite →
    h.nextSite+sites s ≤ h.subdivisions → h.subdivisions+4 ≤ h.scratch → rowsHead s h < 2^w →
    s.lanes < 2^w → s.tags < 2^w → (∑ t,s.subdivisions t) < 2^w → s.newDegree < 2^w →
    ∃ r : Reports w, r.Native s h layout mem ∧ r.Cursors s ∧
      GenuineTables X.packingData s.subdivisions X.baseIndex tags lanes layout (bank s h w .genuineOwners) (r.final mem) ∧
      DummyTables X.baseIndex tags lanes (pad s) (bank s h w .dummyOwners) (r.final mem) ∧
      (∀ u : Word w, u.val < owners s+fields s → r.final mem (h.scratch+fields s+u.val) = 0) ∧
      (∀ addr, addr < h.role ∨ rowsHead s h ≤ addr → r.final mem addr = mem addr) ∧
      RAMBuckets.cost Report.probes r.all = 24+2*sites s+2*(owners s+fields s) := by
  intro s tags lanes cols oldRoom roleRoom nextRoom subRoom fit laneFit tagFit sumFit degreeFit
  let cnt := owners s+fields s
  let start := h.scratch+fields s
  have room : start+cnt < 2^w := fit
  let p := published h.subdivisions s.subdivisions w
  let m₁ := after mem (eventLog (List.ofFn p))
  let rb := roleBank h layout w
  let cb := cyclicBank s h w
  let gb := bank s h w .genuineOwners
  let db := bank s h w .dummyOwners
  have oldSize : DemandRAM.absoluteCount X = oldBaseArcCount s.bases s.tags s.oldDegree s.colors * s.lanes := rfl
  have lanePos : 0 < s.lanes := Nat.two_pow_pos _
  have baseLe := Nat.le_mul_of_pos_right (oldBaseArcCount s.bases s.tags s.oldDegree s.colors) lanePos
  rw [← oldSize] at baseLe
  have scratchLe : h.scratch ≤ start := Nat.le_add_right ..
  have roleVal : (rb 1).val = h.role := Nat.mod_eq_of_lt (by omega : h.role < 2^w)
  have nextVal : (cb 2).val = h.nextSite := Nat.mod_eq_of_lt (by omega : h.nextSite < 2^w)
  have subVal : (gb 5).val = h.subdivisions := Nat.mod_eq_of_lt (by omega : h.subdivisions < 2^w)
  have oldVal : (gb 3).val = h.oldArc := Nat.mod_eq_of_lt (by omega : h.oldArc < 2^w)
  have clrVal : (word (w := w) start).val = start := Nat.mod_eq_of_lt (by omega)
  obtain ⟨rs,roleRun,roleData⟩ := Aux.roles_run layout rb m₁ rfl (by rw [roleVal]; omega)
  let m₂ := after m₁ (eventLog rs)
  have padFit : pad s < 2^w := (Nat.sub_le ..).trans_lt degreeFit
  obtain ⟨ns,nextRun,nextData⟩ := Aux.next_run X.baseIndex tags lanes cb db m₂
    (Nat.mod_eq_of_lt laneFit) (Nat.mod_eq_of_lt tagFit) (pad s) (Nat.mod_eq_of_lt padFit)
    rfl (by omega) (by rw [nextVal]; change h.nextSite+sites s ≤ _; omega)
  let m₃ := after m₂ (eventLog ns)
  obtain ⟨cs,clearRun,clearData,clearFrame,clearCursor,clearLength,clearWork⟩ :=
    SliceRAM.clearPass_run (word start) cnt (by rw [clrVal]; omega) (by omega) m₃
  rw [clrVal] at clearData clearFrame
  let r : Reports w := ⟨p,rs,ns,cs⟩
  have final : r.final mem = after m₃ (eventLog cs) := by
    simp only [r,Reports.final,Reports.all,eventLog,List.flatMap_append,after,List.foldl_append,m₃,m₂,m₁]
  have roleFrame (x : ℕ) (hx : x < h.role ∨ h.role+8 ≤ x) : m₂ x = m₁ x :=
    roleRun.frame x (roleVal ▸ hx)
  have nextFrame (x : ℕ) (hx : x < h.nextSite ∨ h.nextSite+sites s ≤ x) : m₃ x = m₂ x :=
    nextRun.frame x (nextVal ▸ hx)
  have finalFrame (x : ℕ) (hx : x < h.role ∨ rowsHead s h ≤ x) : r.final mem x = mem x := by
    change x < h.role ∨ start+cnt ≤ x at hx
    rw [final,clearFrame x (by omega),nextFrame x (by omega),roleFrame x (by omega)]
    exact (published_after _ _ mem (by omega) x).2 (by omega)
  have roles : (gb 4).val = h.role := roleVal
  have dummyHead : (db 1).val = h.nextSite := nextVal
  refine ⟨r, ⟨fun i ↦ publish_run _ _ _ i,roleRun.executed,nextRun.executed,clearRun⟩,
    ⟨fun _ ↦ rfl,roleRun.cursor,nextRun.cursor,clearCursor⟩, ?_, ?_, ?_, finalFrame, ?_⟩
  · refine ⟨Nat.mod_eq_of_lt laneFit,Nat.mod_eq_of_lt sumFit,
      Nat.mod_eq_of_lt (show oldBaseArcCount s.bases s.tags s.oldDegree s.colors < 2^w by omega),
      Nat.mod_eq_of_lt (show owners s < 2^w by dsimp only [cnt] at room; omega),
      by rw [oldVal,← oldSize]; omega, by rw [roles]; omega, by rw [subVal]; omega, ?_, ?_, ?_, ?_⟩
    · intro t u
      have idx : 2*t.val+u.val < 8 := by have := t.isLt; have := u.isLt; omega
      rw [roles,final,clearFrame _ (by omega),nextFrame _ (by omega),← roleVal]
      exact roleData t u
    · intro t
      have ht := t.isLt
      rw [subVal,final,clearFrame _ (by omega),nextFrame _ (by omega),roleFrame _ (by omega)]
      have cell : m₁ (h.subdivisions+t.val) = word (s.subdivisions t) :=
        (published_after h.subdivisions s.subdivisions mem (by omega) _).1 t rfl
      rw [cell]
      exact Nat.mod_eq_of_lt ((Finset.single_le_sum (fun i _ ↦ Nat.zero_le (s.subdivisions i))
        (Finset.mem_univ t)).trans_lt sumFit)
    · intro e
      have he : (DemandRAM.absoluteIndex X e).val < DemandRAM.absoluteCount X := (DemandRAM.absoluteIndex X e).isLt
      rw [oldVal]
      change (r.final mem (h.oldArc+4*(DemandRAM.absoluteIndex X e).val+3)).val = _
      rw [finalFrame _ (.inl (by omega))]
      exact cols.cd e
    · intro e u
      have he : (DemandRAM.absoluteIndex X e.val).val < DemandRAM.absoluteCount X := (DemandRAM.absoluteIndex X e.val).isLt
      have hu : roleOffset u < 3 := by cases u <;> decide
      rw [oldVal]
      change (r.final mem (h.oldArc+4*(DemandRAM.absoluteIndex X e.val).val+roleOffset u)).val = _
      rw [finalFrame _ (.inl (by omega))]
      exact cols.packed e u
  · refine ⟨nextData.twoFits,nextData.padCount,nextData.nextFits,?_⟩
    intro i
    have hi : i.val < sites s := i.isLt
    rw [final,clearFrame _ (.inl (by rw [dummyHead]; omega))]
    exact nextData.nextSite i
  · intro u hu
    rw [final]
    exact clearData _ (by omega) (by change u.val < cnt at hu; omega)
  · have pc : RAMBuckets.cost Report.probes (List.ofFn p) = 8 := by
      rw [cost_one _ (by intro rep hr; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr; rfl),List.length_ofFn]
    have cc := cost_one cs (fun rep hr ↦ (clearWork rep hr).1)
    rw [clearLength] at cc
    simp only [r,Reports.all,RAMBuckets.cost_append,pc,roleRun.cost,nextRun.cost,cc]
    rfl

end CompressorRecords.ShrinkSlots.Preparation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotFillFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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
open _root_.OAI.Computability.VPVNP.CompressorRecords.SlotSchedule (parameter_values)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SlotScatter (address_val)
open _root_.OAI.Computability.VPVNP.CompressorRecords.SlotScatter (word_succ)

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

/-- Bounds for the native inverse pass with a bounded forward column. The values
may repeat. Each write lies in the disjoint inverse interval, so all remaining
source reads see their initial values. -/
theorem scatter_run_bounded {n cap : ℕ} {p : Fin 2 → Word w} (regions : SlotScatter.Regions p n cap)
    {m : Memory w} (bounded : ∀ i : Fin n, (m ((p 0).val+i.val)).val < cap)
    {k steps : ℕ} (size : k + steps ≤ n) {rs : List (Report w)}
    (run : runSegment ((template SlotScatter.visit 0).instantiate w p).program 10
      (some (Fin.ofNat (2^w) k)) m (List.replicate steps []) = some rs) :
    Reads (InColumn (p 0).val n) (eventLog rs) ∧ Writes (InColumn (p 1).val cap) (eventLog rs) := by
  let M := (template SlotScatter.visit 0).instantiate w p
  let I := fun (_ : ℕ) (mem : Memory w) => ∀ i : Fin n, (mem ((p 0).val+i.val)).val < cap
  apply OrdinalRun.footprint M.program 10 (Fin.ofNat (2^w)) n I _ _ _ k (List.replicate steps [])
    m rs (by simpa only [List.length_replicate] using size) bounded run
  intro j hj mem hmem bits rep he
  let idx := Fin.ofNat (2^w) j
  let v := mem (p 0 + idx).val
  have hs : (p 0 + idx).val = (p 0).val + j := address_val (p 0) regions.fieldsFit ⟨j,hj⟩
  have hv : v.val < cap := by change (mem (p 0 + idx).val).val < cap; rw [hs]; exact hmem ⟨j,hj⟩
  have hf := regions.inverseFit
  have hd : (p 1 + v).val = (p 1).val + v.val := by rw [Fin.val_add,Nat.mod_eq_of_lt (by omega)]
  have hr := (execute_prefix_unique (suffix := bits) (SlotScatter.visit_native p mem idx) he).2
  subst rep
  refine ⟨congrArg some (word_succ j), ?_, ?_, ?_⟩
  · intro b
    have hb := b.isLt
    have sep := regions.disjoint
    have neq : (p 0).val+b.val ≠ (p 1 + v).val := by rw [hd]; omega
    change (writeMemory mem (p 1+v) idx ((p 0).val+b.val)).val < cap
    rw [writeMemory,ite_eq_right neq]; exact hmem b
  · intro a x h
    simp only [SlotScatter.events,List.mem_cons,List.not_mem_nil,or_false,false_or,reduceCtorEq,Event.read.injEq] at h
    obtain ⟨rfl,_⟩ := h
    change InColumn _ _ (p 0 + idx).val
    rw [InColumn,hs]; omega
  · intro a x h
    simp only [SlotScatter.events,List.mem_cons,List.not_mem_nil,or_false,false_or,reduceCtorEq,Event.write.injEq] at h
    obtain ⟨rfl,_⟩ := h
    change InColumn _ _ (p 1 + v).val
    rw [InColumn,hd]; omega

/-- Footprint of the reports returned by `SlotScatter.run`, for any occupied
endpoint embedding. -/
theorem scatter_run {n cap : ℕ} {p : Fin 2 → Word w} (regions : SlotScatter.Regions p n cap)
    (field : Fin n ↪ Fin cap) {m : Memory w}
    (stored : ∀ i : Fin n, m ((p 0).val+i.val) = Fin.ofNat _ (field i).val)
    {rs : List (Report w)} (run : runSegment ((template SlotScatter.visit 0).instantiate w p).program 10
      (some 0) m (List.replicate n []) = some rs) :
    Reads (InColumn (p 0).val n) (eventLog rs) ∧ Writes (InColumn (p 1).val cap) (eventLog rs) :=
  scatter_run_bounded regions (fun i => by rw [stored i]; exact (Nat.mod_le ..).trans_lt (field i).isLt)
    (k := 0) (by simp) run

/-- In the layout used by the slot builder, the append call's readable interval
ends at the row base, and its writable interval begins after the owner stream. -/
theorem appendFields {base A B deg : ℕ} (fit : base+A+(B+A)+(B+A)*deg < 2^w)
    (hdw : deg < 2^w) {m : Memory w} {rs : List (Report w)}
    (run : runSegment ((template collectPreimage 3).instantiate w (SlotSchedule.parameters w base A B deg)).program
      23 (some 0) m (List.replicate A []) = some rs) :
    Reads (InColumn base (A+(B+A))) (eventLog rs) ∧
      Writes (InColumn (base+A) ((B+A)+(B+A)*deg)) (eventLog rs) := by
  let p := SlotSchedule.parameters w base A B deg
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := parameter_values fit hdw
  have reg : RowRegions p := ⟨by rw [h1,h0,h3], by rw [h3,h2,h5], by rw [h5,h2,h4]; omega⟩
  obtain ⟨rd,wr⟩ := append_run reg run
  constructor <;> intro a v ha
  · have r := rd a v ha
    simp only [AppendReads,InColumn,p,h1,h0,h3,h2] at r
    unfold InColumn; omega
  · have r := wr a v ha
    simp only [AppendWrites,InColumn,p,h3,h2,h5,h4] at r
    unfold InColumn; omega

variable {E : Type*} [Fintype E] {A B : ℕ}

/-- Bounds for scattering a rectangular endpoint table with its mathematical
ordering. Only the forward part of the table is needed as input. -/
theorem invertFields {deg : ℕ} (D : SlotSchedule.Directory E A B)
    (hc : ∀ b, Fintype.card {e // D.owner e = b} = deg)
    {p : Fin 2 → Word w} (regions : SlotScatter.Regions p (B*deg) A) {m : Memory w}
    (bySlot : ∀ e, m ((p 0).val+(SlotSchedule.sortedFields D deg hc e).val) = Fin.ofNat _ (D.address e).val)
    {rs : List (Report w)} (run : runSegment ((template SlotScatter.visit 0).instantiate w p).program
      10 (some 0) m (List.replicate (B*deg) []) = some rs) :
    Reads (InColumn (p 0).val (B*deg)) (eventLog rs) ∧ Writes (InColumn (p 1).val A) (eventLog rs) := by
  let order := SlotSchedule.sortedFields D deg hc
  apply scatter_run regions (order.symm.toEmbedding.trans D.address) _ run
  intro i
  have he := bySlot (order.symm i)
  change m ((p 0).val+(order (order.symm i)).val) = _ at he
  rwa [order.apply_symm_apply] at he

/-- Scattering immediately after the actual append pass uses the bounded entries
that pass produced. Equality of the native reports identifies its physical output
with the `PreimagesAt` postcondition from `fill_run`. -/
theorem invertFields_after_append (D : SlotSchedule.Directory E A B) {base deg : ℕ}
    (hdeg : 0 < deg) (hdw : deg < 2^w) (hc : ∀ b, Fintype.card {e // D.owner e = b} = deg)
    (fit : base+A+(B+A)+(B+A)*deg+A < 2^w) {m : Memory w}
    (owners : ∀ i : Word w, i.val < A → m (base+i.val) = D.wordOwner i)
    (zero : ∀ u : Word w, u.val < B+A → m (base+A+u.val) = 0)
    {fs ss : List (Report w)}
    (fill : runSegment ((template collectPreimage 3).instantiate w (SlotSchedule.parameters w base A B deg)).program
      23 (some 0) m (List.replicate A []) = some fs)
    (scatter : runSegment ((template SlotScatter.visit 0).instantiate w (SlotSchedule.scatterParameters w base A B deg)).program
      10 (some 0) (after m (eventLog fs)) (List.replicate (B*deg) []) = some ss) :
    Reads (InColumn (base+A+(B+A)) (B*deg)) (eventLog ss) ∧
      Writes (InColumn (base+A+(B+A)+(B+A)*deg) A) (eventLog ss) := by
  obtain ⟨rs,hr,rows,_⟩ := SlotSchedule.fill_run D hdeg hdw (fun b => (hc b).le) (by omega) m owners zero
  obtain rfl := Option.some.inj (fill.symm.trans hr)
  let p := SlotSchedule.scatterParameters w base A B deg
  have h0 : (p 0).val = base+A+(B+A) := Nat.mod_eq_of_lt (by omega)
  have h1 : (p 1).val = base+A+(B+A)+(B+A)*deg := Nat.mod_eq_of_lt (by omega)
  have hmul := Nat.mul_le_mul_right deg (Nat.le_add_right B A)
  have reg : SlotScatter.Regions p (B*deg) A :=
    ⟨by rw [h0]; omega, by rw [h1]; omega, Or.inl (by rw [h0,h1]; omega)⟩
  rw [← h1,← h0]
  apply invertFields D hc reg _ scatter
  intro e
  rw [h0]
  simpa only [Equiv.symm_apply_apply] using SlotSchedule.rectangular_rows D base deg hc (by omega) hdw _ rows
    (SlotSchedule.sortedFields D deg hc e)

open SlotLevel

/-- Read and write bounds for the append and invert phases of an actual shrinking
level. The genuine and dummy reports determine the physical input to append,
including all still-zero counters. The append reports then determine the actual
source rows read by the inversion. -/
theorem selected (s : Shape) (h : Heads) (D : SlotSchedule.Directory E (fields s) (owners s))
    {mem : Memory w} (input : SlotSchedule.OwnerInput D (bank s h w .genuineOwners)
      (bank s h w .dummyOwners) mem h.scratch (genuineCount s) (dummyCount s))
    (hdeg : 0 < s.newDegree) (hdw : s.newDegree < 2^w)
    (hc : ∀ b, Fintype.card {e // D.owner e = b} = s.newDegree)
    (fit : stopAddress s h < 2^w)
    (zero : ∀ u : Word w, u.val < owners s+fields s → mem (h.scratch+fields s+u.val) = 0)
    {r : Reports w} (native : r.Native s h mem) :
    (Reads (fun x => h.scratch ≤ x ∧ x < rowsHead s h) (eventLog r.append) ∧
      Writes (fun x => h.scratch+fields s ≤ x ∧ x < inverseHead s h) (eventLog r.append)) ∧
    (Reads (fun x => rowsHead s h ≤ x ∧ x < rowsHead s h+owners s*s.newDegree) (eventLog r.scatter) ∧
      Writes (fun x => inverseHead s h ≤ x ∧ x < targetsHead s h) (eventLog r.scatter)) := by
  obtain ⟨gr,dr,fill,scatter,_⟩ := native
  have fit' : h.scratch+fields s+(owners s+fields s)+(owners s+fields s)*s.newDegree+fields s < 2^w := by
    change targetsHead s h < 2^w
    unfold stopAddress shiftsHead at fit; omega
  obtain ⟨gs,ds,hg,hd,stored,frame,_⟩ := SlotSchedule.owner_table_run D _ _ mem input (by omega)
  obtain rfl := Option.some.inj (gr.symm.trans hg.executed)
  obtain rfl := Option.some.inj (dr.symm.trans hd.executed)
  have counts (u : Word w) (hu : u.val < owners s+fields s) :
      after (after mem (eventLog r.genuine)) (eventLog r.dummy) (h.scratch+fields s+u.val) = 0 :=
    (frame _ (Or.inr (Nat.le_add_right _ _))).trans (zero u hu)
  have append := appendFields (A := fields s) (B := owners s) (base := h.scratch) (deg := s.newDegree)
    (by omega) hdw fill
  have inverse := invertFields_after_append D hdeg hdw hc fit' stored counts fill scatter
  simpa only [Reads,Writes,InColumn,rowsHead,inverseHead,targetsHead,Nat.add_assoc] using And.intro append inverse

end CompressorRecords.SlotFillFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.Compression.tagWord_xor _root_.OAI.Computability.VPVNP.Compression.tagWord_zero _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_motif _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses touched by the endpoint-owner scans

The genuine scan reads from the old arc, selected role and subdivision
tables, then writes the genuine prefix of the owner stream. The dummy scan
reads the cyclic successor table and writes the trailing dummy fields. The
bounds apply to the emitted probes of every call in the two native segments.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotOwnerFootprint

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport SlotLevel Slots
open Compression Compression.PackingData

variable {w : ℕ}

private theorem genuine_event_addresses (g : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    (∀ a v, Event.read a v ∈ SlotOwners.genuineEvents g m i → a ∈ SlotOwners.genuineInputs g m i) ∧
      (∀ a v, Event.write a v ∈ SlotOwners.genuineEvents g m i → a = g 7+i) := by
  constructor
  · intro a v hv
    simp [SlotOwners.genuineEvents] at hv
    simp only [SlotOwners.genuineInputs, List.mem_cons]
    rcases hv with h | h | h | h <;> tauto
  · intro a v hv
    simp [SlotOwners.genuineEvents] at hv
    exact hv.1

private theorem dummy_event_addresses (p : Fin 3 → Word w) (m : Memory w) (i : Word w) :
    (∀ a v, Event.read a v ∈ SlotOwners.dummyEvents p m i → a = p 1+SlotOwners.dummySource p i) ∧
      (∀ a v, Event.write a v ∈ SlotOwners.dummyEvents p m i → a = p 2+i) := by
  constructor <;> intro a v hv <;> simp [SlotOwners.dummyEvents] at hv <;> exact hv.1

private theorem word_inc (i : ℕ) :
    Fin.ofNat (2^w) i + 1 = Fin.ofNat _ (i+1) := by
  apply Fin.ext
  simp [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]

private theorem owner_end (s : Shape) (h : Heads) : h.scratch+fields s ≤ stopAddress s h := by
  dsimp [stopAddress, shiftsHead, targetsHead, inverseHead, rowsHead]; omega

/-- For the exact native genuine run, every emitted read and write lies in its
declared physical array. Its eight role offsets remain bounded across the scan. -/
theorem genuine (s : Shape) (h : Heads) (initial : Memory w) (rs : List (Report w))
    (arcEnd : h.oldArc+oldWords s ≤ h.scratch) (roleEnd : h.role+8 ≤ h.scratch)
    (subEnd : h.subdivisions+4 ≤ h.scratch) (fit : stopAddress s h < 2^w) :
    let g := bank s h w .genuineOwners
    let P := ((template SlotOwners.genuine 0).instantiate w g).program
    (g 0).val = s.lanes → (g 1).val = ∑ t, s.subdivisions t →
    (g 2).val = oldBaseArcCount s.bases s.tags s.oldDegree s.colors →
    (∀ j < 8, (initial (h.role+j)).val < 3) →
    runSegment P 49 (some 0) initial (List.replicate (genuineCount s) []) = some rs →
    Reads (genuineRead s h) (eventLog rs) ∧ Writes (genuineWrite s h) (eventLog rs) := by
  intro g P lanes sub bases roles run
  have room := (owner_end s h).trans_lt fit
  have both := counts_add s
  have g3 : (g 3).val = h.oldArc := Nat.mod_eq_of_lt (by omega : h.oldArc < 2^w)
  have g4 : (g 4).val = h.role := Nat.mod_eq_of_lt (by omega : h.role < 2^w)
  have g5 : (g 5).val = h.subdivisions := Nat.mod_eq_of_lt (by omega : h.subdivisions < 2^w)
  have g7 : (g 7).val = h.scratch := Nat.mod_eq_of_lt (by omega : h.scratch < 2^w)
  let cursor (j : ℕ) := Fin.ofNat (2^w) j
  let inv (_ : ℕ) (m : Memory w) := ∀ j < 8, (m (h.role+j)).val < 3
  apply OrdinalRun.footprint P 49 cursor (genuineCount s) inv _ _ _ 0 _ initial rs (by simp) roles run
  intro j hj m hm bits rep hex
  have eq := (execute_prefix_unique (SlotOwners.genuine_native g m (cursor j))
    (show execute P 49 (P.start (cursor j)) m ([]++bits) = some rep from hex)).2
  subst rep
  have hc : (cursor j).val = j := Nat.mod_eq_of_lt (by omega)
  have hi : (cursor j).val < 4*(g 2).val*(g 1).val*(g 0).val*2 := by
    rw [hc, bases, sub, lanes]
    simpa only [genuineCount, keyCount, oldBaseArcCount, Nat.mul_assoc] using hj
  have within := SlotOwners.genuine_inputs_ranges g m (cursor j)
    (by rw [g3,bases,lanes]; change h.oldArc+oldWords s ≤ _; omega)
    (by rw [g4]; omega) (by rw [g5]; omega) (by simpa only [g4] using hm) hi
  have ha : (g 7+cursor j).val = h.scratch+j := by
    rw [Fin.val_add,g7,hc,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨rd,wr⟩ := genuine_event_addresses g m (cursor j)
  have writes : Writes (genuineWrite s h) (SlotOwners.genuineEvents g m (cursor j)) := by
    intro a v hv
    change h.scratch ≤ a.val ∧ a.val < h.scratch+genuineCount s
    rw [wr a v hv,ha]; omega
  refine ⟨congrArg some (word_inc j), ?_, ?_, writes⟩
  · intro k hk
    rw [after_outside m writes (by change ¬ (h.scratch ≤ h.role+k ∧ _); omega)]
    exact hm k hk
  · intro a v hv
    simpa only [g3,g4,g5,bases,lanes,genuineRead,interval,oldWords] using within a (rd a v hv)

/-- Every dummy call reads its source site's cyclic successor, even when
the selected side is the outgoing end. Its write lies in the dummy suffix. -/
theorem dummy (s : Shape) (h : Heads) (initial : Memory w) (rs : List (Report w))
    (nextEnd : h.nextSite+sites s ≤ h.scratch) (fit : stopAddress s h < 2^w)
    (hw : 2 < 2^w) :
    let p := bank s h w .dummyOwners
    let P := ((template SlotOwners.dummy 0).instantiate w p).program
    (p 0).val = pad s →
    runSegment P 20 (some 0) initial (List.replicate (dummyCount s) []) = some rs →
    Reads (dummyRead s h) (eventLog rs) ∧ Writes (dummyWrite s h) (eventLog rs) := by
  intro p P padding run
  have room := (owner_end s h).trans_lt fit
  have both := counts_add s
  have p1 : (p 1).val = h.nextSite := Nat.mod_eq_of_lt (by omega : h.nextSite < 2^w)
  have p2 : (p 2).val = h.scratch+genuineCount s :=
    Nat.mod_eq_of_lt (by omega : h.scratch+genuineCount s < 2^w)
  let cursor (j : ℕ) := Fin.ofNat (2^w) j
  apply OrdinalRun.footprint P 20 cursor (dummyCount s) (fun _ _ => True) _ _ _ 0 _
    initial rs (by simp) trivial run
  intro j hj m _ bits rep hex
  have eq := (execute_prefix_unique (SlotOwners.dummy_native p m (cursor j))
    (show execute P 20 (P.start (cursor j)) m ([]++bits) = some rep from hex)).2
  subst rep
  have hc : (cursor j).val = j := Nat.mod_eq_of_lt (by omega)
  have within := SlotOwners.dummy_input_range p (cursor j) (sites s) (by rw [p1]; omega) hw
    (by rw [hc,padding]; exact hj)
  have ha : (p 2+cursor j).val = h.scratch+genuineCount s+j := by
    rw [Fin.val_add,p2,hc,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨rd,wr⟩ := dummy_event_addresses p m (cursor j)
  refine ⟨congrArg some (word_inc j), trivial, ?_, ?_⟩
  · intro a v hv
    rw [rd a v hv]; simpa only [p1,dummyRead,interval] using within
  · intro a v hv
    change _ ≤ a.val ∧ a.val < h.scratch+genuineCount s+dummyCount s
    rw [wr a v hv,ha]; omega

variable {V H Tag L : Type*} {d c N J nL degree : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (subdiv : Fin 4 → ℕ)
variable (vertices : V ≃ Fin N) (tags : Tag ≃ Fin J) (lanes : L ≃ Fin nL)

/-- Read and write footprints of the first two reports of a selected shrinking
level. They follow from the actual stored table representation at the level's
initial memory and the five native segments supplied by the level run. -/
theorem of_tables (layout : Bool) (h : Heads) (mem : Memory w) (rs : SlotLevel.Reports w) :
    let s : Shape := ⟨N,J,nL,d,c,subdiv,degree⟩
    SlotOwners.GenuineTables P subdiv vertices tags lanes layout (bank s h w .genuineOwners) mem →
    SlotOwners.DummyTables vertices tags lanes (pad s) (bank s h w .dummyOwners) mem →
    h.oldArc+oldWords s ≤ h.scratch → h.role+8 ≤ h.scratch → h.subdivisions+4 ≤ h.scratch →
    h.nextSite+sites s ≤ h.scratch → stopAddress s h < 2^w → rs.Native s h mem →
    (Reads (genuineRead s h) (eventLog rs.genuine) ∧ Writes (genuineWrite s h) (eventLog rs.genuine)) ∧
    (Reads (dummyRead s h) (eventLog rs.dummy) ∧ Writes (dummyWrite s h) (eventLog rs.dummy)) := by
  intro s hg hd ha hr hs hn fit run
  have rg : (bank s h w .genuineOwners 4).val = h.role :=
    Nat.mod_eq_of_lt (by have := (owner_end s h).trans_lt fit; omega : h.role < 2^w)
  have roles (j : ℕ) (hj : j < 8) : (mem (h.role+j)).val < 3 := by
    let t : Fin 4 := ⟨j/2, by omega⟩
    let side : Fin 2 := ⟨j%2, by omega⟩
    have ix : 2*t.val+side.val = j := by dsimp [t,side]; omega
    have hslot := hg.role t side
    rw [rg,ix] at hslot
    rw [hslot]; cases endRole layout (decide (side=1)) t <;> decide
  exact ⟨genuine s h mem rs.genuine ha hr hs fit hg.laneCount hg.subdivCount hg.baseCount roles run.1,
    dummy s h _ rs.dummy hn fit hd.twoFits hd.padCount run.2.1⟩

end CompressorRecords.SlotOwnerFootprint

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotRunUnique
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniqueness of reports from the deterministic slot workers

The slot program has empty choice tapes after its layout has been selected.
Its operand banks and initial memory determine the reports of every phase.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM SlotLevel

variable {w : ℕ} {s : Shape} {h : Heads} {m : Memory w}

theorem ShrinkSlots.Preparation.Reports.Native.unique {layout : Bool} {r t : ShrinkSlots.Preparation.Reports w}
    (hr : r.Native s h layout m) (ht : t.Native s h layout m) : r = t := by
  have fixed {r : ShrinkSlots.Preparation.Reports w} (run : r.Native s h layout m) :
      r.publish = ShrinkSlots.Preparation.published h.subdivisions s.subdivisions w := by
    funext i
    have hp := ShrinkSlots.Preparation.publish_run h.subdivisions s.subdivisions
      (after m (eventLog ((List.ofFn r.publish).take i.val))) i
    exact (List.cons.inj (Option.some.inj ((run.1 i).symm.trans hp))).1
  have eq := (fixed hr).trans (fixed ht).symm
  rcases r with ⟨p,r,c,z⟩
  rcases t with ⟨q,r',c',z'⟩
  change p=q at eq; subst q
  rcases hr with ⟨_,hr,hc,hz⟩
  rcases ht with ⟨_,hr',hc',hz'⟩
  have e : r=r' := Option.some.inj (hr.symm.trans hr'); subst r'
  have e : c=c' := Option.some.inj (hc.symm.trans hc'); subst c'
  have e : z=z' := Option.some.inj (hz.symm.trans hz'); subst z'
  rfl

theorem SlotLevel.Reports.Native.unique {r t : SlotLevel.Reports w}
    (hr : r.Native s h m) (ht : t.Native s h m) : r=t := by
  rcases r with ⟨g,d,a,i,b⟩
  rcases t with ⟨g',d',a',i',b'⟩
  obtain ⟨hg,hd,ha,hi,hb⟩ := hr
  obtain ⟨hg',hd',ha',hi',hb'⟩ := ht
  have e : g=g' := Option.some.inj (hg.symm.trans hg'); subst g'
  have e : d=d' := Option.some.inj (hd.symm.trans hd'); subst d'
  have e : a=a' := Option.some.inj (ha.symm.trans ha'); subst a'
  have e : i=i' := Option.some.inj (hi.symm.trans hi'); subst i'
  have e : b=b' := Option.some.inj (hb.symm.trans hb'); subst b'
  rfl

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotCoreAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Access bounds of the five sorted-slot workers on the selected branch

Recover the owner records, zero counters and sorted fields at their actual
phase boundaries. This gives the addresses of every emitted probe, including
the indirect row and inverse-field lookups.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Build

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel SlotOwners SlotSchedule
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {a b g w : ℕ} {δ factor : ℝ} {k : Type*} [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.Build.instDecidableEqBase_p2
set_option maxHeartbeats 1000000 in
/-- All five sorted-slot phases access the allocated data, and the exact
post-memory supplies the typed base matching for the subsequent mate scans. -/
theorem core_access_oai (h : Heads) (splitHead : ℕ) (mem : Memory w) (r : Construction w) :
    let s := levelShape (b := b) X
    let side := selectedLayout X B sel
    Space s h splitHead w → DemandRAM.RoleColumns X side h.oldArc mem →
    r.Native s h splitHead side mem →
      LogAccess (readRegion s h splitHead) (writeRegion s h) r.passes.slots.all ∧
      BaseForward (X.shrinkNext B ready sel) (targetsHead s h) (shiftsHead s h)
        (r.passes.slots.final (r.prepare.final mem)) ∧
      2 < 2^w ∧ oldBaseArcCount s.bases s.tags s.oldDegree s.colors < 2^w ∧
      OrderedTables X ready side h (r.passes.slots.final (r.prepare.final mem)) := by
  intro s side sp roles native
  let P := X.packingData
  let tags := bitWordFinEquiv (packingTagBits (2^a))
  let lanes := bitWordFinEquiv g
  let D := slotDirectory P s.subdivisions X.baseIndex tags lanes side (pad := pad s)
  let degree := fun v ↦ (slotDirectory_degree P s.subdivisions X.baseIndex tags lanes (two_le_packingColors a) side v).trans
    (Nat.add_sub_of_le ready.degree_budget)
  have h0 := sp.old
  have h1 := sp.roles
  have h2 := sp.next
  have h3 := sp.subdiv
  have f0 : h.scratch+fields s ≤ rowsHead s h := Nat.le_add_right _ _
  have f1 : rowsHead s h+owners s*s.newDegree ≤ inverseHead s h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
  have f2 : inverseHead s h ≤ targetsHead s h := Nat.le_add_right _ _
  have f3 : targetsHead s h ≤ stopAddress s h := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have f4 : stopAddress s h ≤ finish s h := by unfold finish widthHead inHead outHead inverseBaseHead; omega
  have fit := sp.fit
  have oldBound : h.oldArc + SlotOwnerFootprint.oldWords s ≤ h.scratch := by omega
  have roleBound : h.role+8 ≤ h.scratch := by omega
  have nextBound : h.nextSite+sites s ≤ h.scratch := by omega
  have cap : stopAddress s h < 2^w := f4.trans_lt fit
  have capRows : rowsHead s h < 2^w := by omega
  obtain ⟨prep,pn,_,genuine,dummy,zero,_,_⟩ := Preparation.run (b := b) X h side mem roles h0 h1 h2 h3
    capRows sp.lanes sp.tags sp.profile sp.degree
  obtain rfl := pn.unique native.1
  let mp := r.prepare.final mem
  let rs := r.passes.slots
  have rn : rs.Native s h mp := native.2.1
  obtain ⟨rs',rn',_,tables,forward,_,_⟩ := next_run X B ready sel h mp sp.degree genuine dummy
    oldBound roleBound h3 nextBound cap zero
  obtain rfl := rn'.unique rn
  obtain ⟨gr,dr⟩ := SlotOwnerFootprint.of_tables (degree := s.newDegree) P s.subdivisions X.baseIndex tags lanes
    side h mp rs genuine dummy oldBound roleBound h3 nextBound cap rn
  have input := input_of_tables (degree := s.newDegree) P s.subdivisions X.baseIndex tags lanes
    side mp h genuine dummy oldBound roleBound h3 nextBound cap
  obtain ⟨ar,ir⟩ := SlotFillFootprint.selected s h D input (Nat.two_pow_pos b) sp.degree degree cap zero rn
  have hJ : 1 < 2^packingTagBits (2^a) := Nat.one_lt_two_pow (Nat.succ_pos _).ne'
  have zeroLane : (lanes 0).val = 0 := by simpa using bitWordFinEquiv_add_val (0 : BitWord g) 0
  obtain ⟨_,br⟩ := selected_base_footprint P s.subdivisions X.baseIndex tags lanes side h (two_le_packingColors a)
    (orderedDyadicPacking_validTags X.slots X.baseIndex) ready.degree_budget hJ zeroLane dummy.twoFits
    sp.degree sp.lanes mp rs cap rn tables
  have lower := min_le_left h.oldArc splitHead
  have sizes := counts_add s
  let rd := readRegion s h splitHead
  let wr := writeRegion s h
  have g' : LogAccess rd wr rs.genuine := LogAccess.mono gr (fun x hx ↦ by
    change SlotOwnerFootprint.interval h.oldArc (SlotOwnerFootprint.oldWords s) x ∨
      SlotOwnerFootprint.interval h.role 8 x ∨ SlotOwnerFootprint.interval h.subdivisions 4 x at hx
    unfold SlotOwnerFootprint.interval at hx
    change min h.oldArc splitHead ≤ x ∧ x < finish s h; rcases hx with hx|hx|hx <;> omega)
    (fun x hx ↦ by change h.scratch≤x ∧ x<h.scratch+genuineCount s at hx; change h.role≤x ∧ x<finish s h; omega)
  have d' : LogAccess rd wr rs.dummy := LogAccess.mono dr
    (fun x hx ↦ by change h.nextSite≤x ∧ x<h.nextSite+sites s at hx; change min h.oldArc splitHead≤x ∧ x<finish s h; omega)
    (fun x hx ↦ by change h.scratch+genuineCount s≤x ∧ x<h.scratch+genuineCount s+dummyCount s at hx
                   change h.role≤x ∧ x<finish s h; omega)
  have a' : LogAccess rd wr rs.append := LogAccess.mono ar (fun x hx ↦ by change min h.oldArc splitHead≤x ∧ x<finish s h; omega)
    (fun x hx ↦ by change h.role≤x ∧ x<finish s h; omega)
  have i' : LogAccess rd wr rs.scatter := LogAccess.mono ir (fun x hx ↦ by change min h.oldArc splitHead≤x ∧ x<finish s h; omega)
    (fun x hx ↦ by change h.role≤x ∧ x<finish s h; omega)
  have b' : LogAccess rd wr rs.bases := LogAccess.mono br
    (fun x hx ↦ by change rowsHead s h≤x ∧ x<targetsHead s h at hx; change min h.oldArc splitHead≤x ∧ x<finish s h; omega)
    (fun x hx ↦ by change targetsHead s h≤x ∧ x < stopAddress s h at hx; change h.role≤x ∧ x<finish s h; omega)
  exact ⟨((((g'.append d').append a').append i').append b'),forward,dummy.twoFits,
    genuine.baseCount ▸ (bank s h w .genuineOwners 2).isLt,tables⟩

end CompressorRecords.ShrinkSlots.Build

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.Build.core_access_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.Build.core_access_oai.{u_1}
