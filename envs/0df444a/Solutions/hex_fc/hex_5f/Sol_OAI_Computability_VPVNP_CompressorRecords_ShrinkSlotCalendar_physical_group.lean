-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotCalendar.physical_group
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:50:49.475474+00:00
-- url     : https://prove2.me/submissions/d5a82aa3-4572-42ca-a41d-efa427eb1250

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
import Theorems.hex_ea.hex_78.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkSlotPackets_checked_source
import Theorems.hex_d8.hex_ad.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkSlots_Build_core_access
import Theorems.hex_16.hex_5c.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkSlots_mate_footprint
import Theorems.hex_00.hex_11.Thm_OAI_Computability_VPVNP_CompressorRecords_SourceOnline_Group_append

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
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

end CompressorRecords.SliceRAM

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOwnerAux
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem role_native (p : Fin 2 → Word w) (m : Memory w) (i : Word w) :
    let M := (template roleCode 0).instantiate w p
    execute M.program 26 (M.program.start i) m [] = some
      ⟨oneWrite 23 (p 1+i) (roleValue (p 0) i), some (i+1)⟩ := by
  let M := (template roleCode 0).instantiate w p
  change execute M.program (1+roleCode.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace]; rfl

theorem next_native (p : Fin 3 → Word w) (m : Memory w) (i : Word w) :
    let M := (template nextCode 0).instantiate w p
    execute M.program 19 (M.program.start i) m [] = some
      ⟨oneWrite 16 (p 2+i) (nextValue p i), some (i+1)⟩ := by
  let M := (template nextCode 0).instantiate w p
  change execute M.program (1+nextCode.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template, run_eq_trace]; rfl

end CompressorRecords.SlotOwners.Aux

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotLevelRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native row planners for the five shrinking slot passes

The template fixes the degree, consumed colors, tag count and subdivisions
for this substep. The planner reads the current base and residual lane counts,
the heads of the selected input tables, and the start of scratch space. It
computes each pass's exclusive stop and every address in its public bank.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotLevel.Recipe

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe
open scoped Fin.CommRing
open Compression Compression.PackingData Compression.SurvivingSlots Slots SlotOwners

variable {w : ℕ}

theorem eval_counts (T : Template) (I : Inputs) {pub : Fin 5 → Word w} {state : Word w} {m : Memory w}
    {bases lanes : ℕ} {h : Heads} (read : Reads I pub state m bases lanes h) :
    (counts T I).map (fun e ↦ e.eval pub state m) =
      (countValues (T.shape bases lanes) h).map (fun n : ℕ ↦ (n : Word w)) := by
  simp only [counts, Counts.map, countValues, Expr.mul, Expr.add, Expr.eval, BinaryOp.eval,
    read.bases_eq, read.lanes_eq, read.scratch_eq, ← Nat.cast_mul, ← Nat.cast_add]
  rfl

variable (tag : SlotLevel.Phase → ℕ) (T : Template) (I : Inputs) (p : SlotLevel.Phase)
variable {pub : Fin 5 → Word w} {state : Word w} {m : Memory w} {bases lanes : ℕ} {h : Heads}
variable (read : Reads I pub state m bases lanes h)

include read

theorem eval_stop :
    (stop T I p).eval pub state m = Fin.ofNat (2^w) (limit (T.shape bases lanes) p) := by
  have hc := eval_counts T I read
  cases p
  case genuineOwners => exact congrArg Counts.genuine hc
  case dummyOwners => exact congrArg Counts.dummy hc
  case appendFields => exact congrArg Counts.fields hc
  case invertFields =>
    change ((counts T I).owners.eval pub state m) * (T.newDegree : Word w) = _
    rw [show (counts T I).owners.eval pub state m = (owners (T.shape bases lanes) : Word w) from
      congrArg Counts.owners hc, ← Nat.cast_mul]
    rfl
  case baseMatching => exact congrArg Counts.baseArcs hc

theorem eval_params (i : Fin (arity p)) :
    (params T I p i).eval pub state m = bank (T.shape bases lanes) h w p i := by
  let s := T.shape bases lanes
  have hc := eval_counts T I read
  have c (f : Counts (Word w) → Word w) := congrArg f hc
  have old : (counts T I).oldBaseArcs.eval pub state m = (oldBaseArcCount s.bases s.tags s.oldDegree s.colors : Word w) := c Counts.oldBaseArcs
  have own : (counts T I).owners.eval pub state m = (owners s : Word w) := c Counts.owners
  have pad' : (counts T I).pad.eval pub state m = (pad s : Word w) := c Counts.pad
  have genuine : (counts T I).genuine.eval pub state m = (genuineCount s : Word w) := c Counts.genuine
  have fields' : (counts T I).fields.eval pub state m = (fields s : Word w) := c Counts.fields
  have rows : (counts T I).rows.eval pub state m = (rowsHead s h : Word w) := c Counts.rows
  have inv : (counts T I).inverse.eval pub state m = (inverseHead s h : Word w) := c Counts.inverse
  have targets : (counts T I).targets.eval pub state m = (targetsHead s h : Word w) := c Counts.targets
  have shifts : (counts T I).shifts.eval pub state m = (shiftsHead s h : Word w) := c Counts.shifts
  have plus {a b : Expr} {x y : ℕ} (hx : a.eval pub state m = (x : Word w))
      (hy : b.eval pub state m = (y : Word w)) : (a.add b).eval pub state m = ((x+y : ℕ) : Word w) := by
    change a.eval pub state m + b.eval pub state m = _
    rw [hx, hy, Nat.cast_add]
  cases p with
  | genuineOwners =>
    fin_cases i
    exacts [read.lanes_eq, rfl, old, read.oldArc_eq, read.role_eq, read.subdivisions_eq, own, read.scratch_eq]
  | dummyOwners =>
    fin_cases i
    exacts [pad', read.nextSite_eq, plus read.scratch_eq genuine]
  | appendFields =>
    fin_cases i
    exacts [fields', read.scratch_eq, plus own fields', plus read.scratch_eq fields', rfl, rows]
  | invertFields =>
    fin_cases i
    exacts [rows, inv]
  | baseMatching =>
    fin_cases i
    exacts [rfl, read.lanes_eq, rows, inv, targets, shifts]

end CompressorRecords.SlotLevel.Recipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotOutputRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Planning the shrinking output columns

The base inverse, two actual incidence permutations, and width column are
allocated immediately after the sorted slot directory. Their native planner
rows are computed from the selected level's counts and heads. Only the width
worker also reads the head of the already materialized split-width input.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Recipe

open SlotLevel.Recipe PhaseRecipe BurstRAM BurstRAM.PrivateRAM
open scoped Fin.CommRing

variable {w : ℕ} (T : SlotLevel.Recipe.Template) (I : Inputs) (split : Expr)
variable {pub : Fin 5 → Word w} {state : Word w} {m : Memory w} {bases lanes : ℕ} {h : SlotLevel.Heads}
variable (read : Reads I pub state m bases lanes h)

include read in
theorem eval_columns : ColumnValues (columns T I) pub state m (T.shape bases lanes) h := by
  let s := T.shape bases lanes
  let c := counts T I
  have hc := eval_counts T I read
  have sites : c.sites.eval pub state m = (SlotLevel.sites s : Word w) := congrArg Counts.sites hc
  have stop : c.stopAddress.eval pub state m = (inverseBaseHead s h : Word w) := congrArg Counts.stopAddress hc
  have arcs : c.baseArcs.eval pub state m = (SlotLevel.baseArcs s : Word w) := congrArg Counts.baseArcs hc
  have size : (columns T I).count.eval pub state m = (actualCount s : Word w) := by
    change c.sites.eval pub state m * (T.newDegree : Word w) = _
    rw [sites, ← Nat.cast_mul]
    rfl
  have plus {a b : Expr} {x y : ℕ} (hx : a.eval pub state m = (x : Word w))
      (hy : b.eval pub state m = (y : Word w)) : (a.add b).eval pub state m = ((x+y : ℕ) : Word w) := by
    change a.eval pub state m + b.eval pub state m = _
    rw [hx,hy,Nat.cast_add]
  have out : (columns T I).actualOut.eval pub state m = (outHead s h : Word w) := plus stop arcs
  have incoming : (columns T I).actualIn.eval pub state m = (inHead s h : Word w) := plus out size
  have width : (columns T I).width.eval pub state m = (widthHead s h : Word w) := plus incoming size
  exact ⟨size,stop,out,incoming,width,plus width size⟩

include read in
theorem eval_columnHeads (j : Fin 6) :
    (columnHeads T I j).eval pub state m = (directory (T.shape bases lanes) h w).column j := by
  have hc := eval_counts T I read
  have hs := eval_columns T I read
  fin_cases j
  exacts [congrArg Counts.targets hc, hs.baseInverse, congrArg Counts.shifts hc, hs.actualOut, hs.actualIn, hs.width]

variable (tag : Phase → ℕ) (p : Phase)
variable {splitHead : ℕ} (hsplit : split.eval pub state m = (splitHead : Word w))

include read in
theorem eval_stop :
    (stop T I p).eval pub state m = Fin.ofNat (2^w) (limit (T.shape bases lanes) p) := by
  cases p
  case baseInverse => exact congrArg Counts.baseArcs (eval_counts T I read)
  all_goals exact (eval_columns T I read).count

include read hsplit in
theorem eval_params (i : Fin (arity p)) :
    (params T I split p i).eval pub state m = bank (T.shape bases lanes) h splitHead w p i := by
  have hc := eval_counts T I read
  have hs := eval_columns T I read
  cases p with
  | baseInverse =>
    fin_cases i
    exacts [congrArg Counts.targets hc, hs.baseInverse]
  | actualOut =>
    fin_cases i
    exacts [rfl,read.lanes_eq,congrArg Counts.targets hc,congrArg Counts.shifts hc,hs.actualOut]
  | actualIn =>
    fin_cases i
    exacts [rfl,read.lanes_eq,hs.baseInverse,congrArg Counts.shifts hc,hs.actualIn]
  | widths =>
    fin_cases i
    exacts [rfl,read.lanes_eq,rfl,congrArg Counts.oldBaseArcs hc,congrArg Counts.genuineArcs hc,
      congrArg Counts.rows hc,hsplit,hs.width]

end CompressorRecords.ShrinkSlots.Recipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing widths in canonical outgoing-port order

Look up an outgoing slot's absolute field in the sorted incidence row. Its
numeric arc identifier identifies the old arc, role edge and subdivision.
Read the corresponding split-width cell. A dummy uses a masked zero offset
and writes zero independently of the value read there.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotWidthScan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w : ℕ}

theorem events_after (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    after m (events p m i) = writeMemory m (p 7+i) (width p m i) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem visit_trace (p : Fin 8 → Word w) (m : Memory w) (i : Word w) (regs : Regs w 12) :
    ∃ rs, trace p i visit regs m = some (events p m i, rs, after m (events p m i)) ∧ rs 0=i+1 := by
  rw [events_after]
  simp (config := {decide := true}) [visit,trace,Op.effect,Function.update,events,splitAddr,width,
    offset,keep,arc,row,divW,modW,BinaryOp.eval]
  repeat' apply And.intro
  all_goals rfl

theorem native (p : Fin 8 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 43 (M.program.start i) m [] = some ⟨events p m i, some (i+1)⟩ := by
  obtain ⟨rs, ht, hv⟩ := visit_trace p m i (fun _ => 0)
  let M := (template visit 0).instantiate w p
  change execute M.program (1+visit.length) ⟨M.entry,i,fun _ => 0,fun _ => 0⟩ m [] = _
  rw [execute_template,run_eq_trace,ht]; simp [hv]

private theorem div_val (x y : Word w) : (divW x y).val = x.val / y.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)
private theorem mod_val (x y : Word w) : (modW x y).val = x.val % y.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)

private theorem keep_eq (p : Fin 8 → Word w) (a : Word w) (fit : a.val+1 < 2^w) :
    keep p a = if a.val < (p 4).val then 1 else 0 := by
  have h1 : (1 : Word w).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
  have hs : (a+1).val=a.val+1 := by rw [Fin.val_add,h1,Nat.mod_eq_of_lt fit]
  change Fin.ofNat _ ((divW (p 4) (a+1)).val/(divW (p 4) (a+1)).val) = _
  rw [div_val,hs]
  by_cases h : a.val < (p 4).val
  · rw [ite_eq_left h,Nat.div_self (Nat.div_pos h (Nat.zero_lt_succ _))]; rfl
  · rw [ite_eq_right h,Nat.div_eq_of_lt (by omega : (p 4).val < a.val+1)]; rfl

theorem row_val (p : Fin 8 → Word w) (i : Word w) (hw : 2 < 2^w)
    (hr : (p 5).val+rowNumber (p 0).val i.val < 2^w) :
    (row p i).val = (p 5).val+rowNumber (p 0).val i.val := by
  have htwo : (2 : Word w).val=2 := Nat.mod_eq_of_lt hw
  simp only [row,Fin.val_add,Fin.val_mul,div_val,mod_val,htwo,Nat.mod_mul_mod,Nat.mod_add_mod,Nat.add_mod_mod]
  exact Nat.mod_eq_of_lt hr

/-- A genuine field reads its old arc's split-width word. A dummy reads a
safe fixed address and supplies zero irrespective of that word. -/
theorem width_eq (p : Fin 8 → Word w) (m : Memory w) (i : Word w) (hw : 2 < 2^w)
    (hr : (p 5).val+rowNumber (p 0).val i.val < 2^w) :
    let a := (m ((p 5).val+rowNumber (p 0).val i.val)).val/2
    let idx := splitNumber (p 1).val (p 2).val (p 3).val a
    (a < (p 4).val → (p 6).val+idx < 2^w) →
      (splitAddr p m i).val = (if a < (p 4).val then (p 6).val+idx else (p 6).val) ∧
      width p m i = if a < (p 4).val then m ((p 6).val+idx) else 0 := by
  intro a idx hf
  have htwo : (2 : Word w).val = 2 := Nat.mod_eq_of_lt hw
  have ha : (arc p m i).val = a := by rw [arc,div_val,htwo,row_val p i hw hr]
  have hab : a+1 < 2^w := by
    dsimp only [a]
    have := (m ((p 5).val+rowNumber (p 0).val i.val)).isLt
    omega
  have hk := keep_eq p (arc p m i) (ha ▸ hab)
  rw [ha] at hk
  by_cases h : a < (p 4).val
  · rw [ite_eq_left h] at hk
    have off : (offset p (arc p m i)).val = idx := by
      simp only [offset, Fin.val_add,Fin.val_mul,div_val,mod_val,htwo,Nat.mod_mul_mod,Nat.mul_mod_mod,
        Nat.mod_add_mod,ha]
      exact Nat.mod_eq_of_lt (by have := hf h; omega : idx < 2^w)
    have hs : (splitAddr p m i).val = (p 6).val+idx := by
      rw [splitAddr,hk,one_mul,Fin.val_add,off,Nat.mod_eq_of_lt (hf h)]
    simp [width,hk,hs,h]
  · rw [ite_eq_right h] at hk
    simp [splitAddr,width,hk,h]

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The chronological shrinking slot program

Four fixed writes install the subdivision counts. Two scans prepare the
selected role and cyclic successor tables, and one clears the append counters.
Five sorted-slot scans and four output scans fill the six incidence columns.
Finally the program copies these columns, at their own base or lane-slot
lengths, into the following level's canonical incidence arrays.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable {w : ℕ} {pub : Fin 5 → Word w} {state : Word w} {m : Memory w}
variable {bases lanes : ℕ} {h : SlotLevel.Heads} (T : Template) (I : Inputs)
variable (read : SlotLevel.Recipe.Reads I pub state m bases lanes h)

include read in
theorem core_words (p : SlotLevel.Phase) (tag : Word w) :
    words (core T I p) tag pub state m = SlotLevel.frame (T.shape bases lanes) h (fun _ ↦ tag) p := by
  have hs := SlotLevel.Recipe.eval_stop T I p read
  have hp := funext (SlotLevel.Recipe.eval_params T I p read)
  cases p <;> exact congrArg₂ (fun u v ↦ tag :: 0 :: u :: List.ofFn v) hs hp

include read in
theorem output_words (split : Expr) {splitHead : ℕ} (hsplit : split.eval pub state m = (splitHead : Word w))
    (p : ShrinkSlots.Recipe.Phase) (tag : Word w) :
    words (output T I split p) tag pub state m = ShrinkSlots.Recipe.frame (T.shape bases lanes) h splitHead
      (fun _ ↦ tag) p := by
  have hs := ShrinkSlots.Recipe.eval_stop T I read p
  have hp := funext (ShrinkSlots.Recipe.eval_params T I split read p hsplit)
  cases p <;> exact congrArg₂ (fun u v ↦ tag :: 0 :: u :: List.ofFn v) hs hp

include read in
theorem subdivision_words (tag : Word w) (i : Fin 4) :
    words (subdivision T I i) tag pub state m =
      [tag,0,1,((h.subdivisions+i.val : ℕ) : Word w),(T.subdivisions i : Word w)] := by
  change [tag,0,1,I.subdivisions.eval pub state m+(i.val : Word w),(T.subdivisions i : Word w)] = _
  rw [read.subdivisions_eq,Nat.cast_add]

include read in
theorem cyclic_words (tag : Word w) :
    words (cyclic T I) tag pub state m =
      [tag,0,(SlotLevel.sites (T.shape bases lanes) : Word w),(lanes : Word w),(T.tags : Word w),(h.nextSite : Word w)] := by
  have hc := SlotLevel.Recipe.eval_counts T I read
  change tag :: 0 :: (SlotLevel.Recipe.counts T I).sites.eval pub state m :: I.lanes.eval pub state m :: (T.tags : Word w) :: I.nextSite.eval pub state m :: [] = _
  rw [read.lanes_eq,read.nextSite_eq,show (SlotLevel.Recipe.counts T I).sites.eval pub state m =
    (SlotLevel.sites (T.shape bases lanes) : Word w) from congrArg SlotLevel.Recipe.Counts.sites hc]

include read in
theorem role_words (layout : Expr) (chosen : Bool) (hl : layout.eval pub state m = (chosen.toNat : Word w))
    (tag : Word w) :
    words (roles I layout) tag pub state m = [tag,0,8,(chosen.toNat : Word w),(h.role : Word w)] := by
  change [tag,0,8,layout.eval pub state m,I.role.eval pub state m] = _
  rw [hl,read.role_eq]

include read in
theorem clear_words (tag : Word w) :
    let s := T.shape bases lanes
    words (clear T I) tag pub state m =
      [tag,0,((SlotLevel.owners s + SlotLevel.fields s : ℕ) : Word w), ((h.scratch+SlotLevel.fields s : ℕ) : Word w)] := by
  intro s
  let c := SlotLevel.Recipe.counts T I
  have hc := SlotLevel.Recipe.eval_counts T I read
  have ho : c.owners.eval pub state m = (SlotLevel.owners s : Word w) := congrArg SlotLevel.Recipe.Counts.owners hc
  have hf : c.fields.eval pub state m = (SlotLevel.fields s : Word w) := congrArg SlotLevel.Recipe.Counts.fields hc
  change [tag,0,c.owners.eval pub state m + c.fields.eval pub state m,I.scratch.eval pub state m + c.fields.eval pub state m] = _
  rw [ho,hf,read.scratch_eq,Nat.cast_add,Nat.cast_add]

include read in
theorem copy_words (tag : Word w) (shape : DescriptorSpace.Shape) (step : ℕ) (c : Fin 6) :
    let s := T.shape bases lanes
    let n := if c.val < 3 then SlotLevel.baseArcs s else ShrinkSlots.actualCount s
    words (copyColumn T I shape step c) tag pub state m =
      [tag,0,(n : Word w),0,(ShrinkSlots.directory s h w).column c,(LevelFields.incidence shape (step+1) c).eval pub state m] := by
  intro s n
  have hc := SlotLevel.Recipe.eval_counts T I read
  have count : (columnCount T I c).eval pub state m = (n : Word w) := by
    by_cases hbase : c.val < 3
    · simp only [columnCount,n,hbase,↓reduceIte]
      exact congrArg SlotLevel.Recipe.Counts.baseArcs hc
    · simp only [columnCount,n,hbase,↓reduceIte]
      exact (ShrinkSlots.Recipe.eval_columns T I read).count
  change [tag,0,(columnCount T I c).eval pub state m,0,(sourceHeads T I c).eval pub state m,
    (LevelFields.incidence shape (step+1) c).eval pub state m] = _
  rw [count,show (sourceHeads T I c).eval pub state m = _ from ShrinkSlots.Recipe.eval_columnHeads T I read c]

end CompressorRecords.ShrinkSlotPlan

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

theorem slots_length (origin slotArena split : Expr) : (slots B F i origin slotArena split).length
    = 22 :=
  ShrinkSlotPlan.visits_length ..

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
-- module Solutions.OAIQ684.VPVNP_CompressorSlotBuildInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

end CompressorRecords.ShrinkSlots.Preparation

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputAllocation
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocation of a selected shrinking pass

Place the surviving width rectangle beyond the current role table, term
rows and retained directories. Dense interval records follow that rectangle.
The slot constructor then uses fresh consecutive heads for roles, cyclic
successors, subdivision counts and the ordered-slot workspace.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion SlotLevel ShrinkSlots
open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM ShrinkSliceSweep

variable {a b g w : ℕ} (X : State a (packingLaneBits a g))

variable {k : Type*} [_root_.Field k] {factor δ : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (sel : X.ShrinkSelection F) (term : Word w) (stride role retained : ℕ)

theorem role_room : role + 4*absoluteCount X ≤ widthBase X term.val stride role retained :=
  (le_max_left ..).trans (le_max_right ..)

end CompressorRecords.ShrinkOutput

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorScriptWindow
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Embedding a contiguous native substep in the fixed block program

A window identifies each occurrence by its ordinal inside the complete
static block. Equal worker tables can occur many times. An indexed map
of a chronological source walk retains this distinction while keeping
the original input memories, tapes and reports.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM Schedule

namespace SourceOnline.Visit

variable {A : BlockPlanner.Script} {w : ℕ}

theorem ofWorker_runs (j : Fin A.size) (W : Pass) (hw : A.catalog j = W) (fuel : ℕ) (start stop : Word w)
    (params : Fin W.params → Word w) (choices : List (List Bool)) (m : Memory w) (rs : List (Report w)) :
    (ofWorker j W hw fuel start stop params choices).Runs m rs ↔
      runSegment (W.table.instantiate w params).program fuel (some start) m choices = some rs := by
  subst W; rfl

end SourceOnline.Visit
end CompressorRecords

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

theorem shrink_offset (i : Fin S.steps) (j : Fin 12) :
    (shrink B i j).before.length = (BlockIndex.earlier B i).length+((parts B i).take
      j.val).flatten.length :=
  List.length_append ..

end CompressorRecords.BlockGroups

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLogAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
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

theorem direct_events (before ticks : ℕ) (a v : Word w) (wr : ℕ → Prop) (ha : wr a.val) :
    Reads (fun _ ↦ False) (directEvents before ticks a v) ∧ Writes wr (directEvents before ticks a v) := by
  constructor
  · intro q z hz; simp [directEvents] at hz
  · intro q z hz; simpa [directEvents] using (show wr q.val from by
      simp [directEvents] at hz
      exact hz.1 ▸ ha)

/-- One external write per ordinal, with a fixed number of ticks on each side. -/
theorem direct_scan {Q : Type*} (P : BurstRAM.Program w Q) (fuel before ticks base n : ℕ)
    (value : Word w → Word w) (fit : base+n ≤ 2^w)
    (native : ∀ (m : Memory w) (i : Word w), execute P fuel (P.start i) m [] =
      some ⟨directEvents before ticks ((base : Word w)+i) (value i),some (i+1)⟩)
    (m : Memory w) (rs : List (Report w)) (hr : runSegment P fuel (some 0) m (List.replicate n []) = some rs) :
    LogAccess (fun _ ↦ False) (fun x ↦ base ≤ x ∧ x < base+n) rs := by
  let ev := fun (_ : Memory w) i ↦ directEvents before ticks ((base : Word w)+i) (value i)
  refine (StageFrame.scan P fuel 0 n (fun _ _ ↦ True) ev _ _ (fun _ _ _ m ↦ native m _) ?_
    (Nat.zero_le _) m rs trivial (by simpa only [Nat.sub_zero,Nat.cast_zero] using hr)).2.2
  intro j _ hj _ _
  refine ⟨trivial, direct_events before ticks _ _ _ ?_⟩
  rw [addr_val base j (by omega)]
  omega

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsCopyIncidence
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Copying the six incidence columns into the next level

The worker copies one external word per call. Each column starts at cursor zero
and stops after its populated rows. The three base columns therefore copy only
base ports, even when the actual columns have many more lane positions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CopyIncidence

open BurstRAM BurstRAM.PrivateRAM Compression PrimedStackRAM PhaseRecipe
open scoped Fin.CommRing

variable {w a l : ℕ}

private theorem scan_after (src dst : Word w) (k n : ℕ) (m : Memory w) :
    after m (eventLog (scan src dst k (n+1) m)) =
      after (after m (row src dst k m).events)
        (eventLog (scan src dst (k+1) n (after m (row src dst k m).events))) :=
  List.foldl_append

theorem scan_outside (src dst : Word w) (k n : ℕ) (m : Memory w) (addr : ℕ)
    (away : ∀ j, k ≤ j → j < k+n → addr ≠ cell dst j) :
    after m (eventLog (scan src dst k n m)) addr = m addr := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih =>
    rw [scan_after, ih _ _ (fun j hj h ↦ away j (by omega) (by omega)), (row_spec ..).2.2.1]
    exact ite_eq_right (away k le_rfl (by omega))

private theorem cell_inj (base : Word w) {i j : ℕ} (hi : i < 2^w) (hj : j < 2^w)
    (eqn : cell base i = cell base j) : i = j := by
  have h : (i : Word w) = (j : Word w) := add_left_cancel (Fin.ext eqn : base+(i : Word w) = base+(j : Word w))
  have v : i % (2^w) = j % (2^w) := congrArg Fin.val h
  simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using v

theorem scan_read (src dst : Word w) (k n : ℕ) (m : Memory w) (fit : k+n ≤ 2^w)
    (apart : ∀ i j, k ≤ i → i < k+n → k ≤ j → j < k+n → cell src i ≠ cell dst j)
    (i : ℕ) (lo : k ≤ i) (hi : i < k+n) :
    after m (eventLog (scan src dst k n m)) (cell dst i) = m (cell src i) := by
  induction n generalizing k m with
  | zero => omega
  | succ n ih =>
    rw [scan_after]
    by_cases e : i = k
    · subst i
      rw [scan_outside _ _ _ _ _ _ (fun j hj h eqn ↦ by
        have := cell_inj dst (by omega) (by omega) eqn
        omega), (row_spec ..).2.2.1]
      exact ite_eq_left rfl
    · rw [ih _ _ (by omega) (fun i j hi hi' hj hj' ↦ apart i j (by omega) (by omega) (by omega) (by omega))
        (by omega) (by omega), (row_spec ..).2.2.1]
      exact ite_eq_right (apart i k lo hi le_rfl (by omega))


private theorem cell_val (base : Word w) {n j : ℕ} (room : base.val+n ≤ 2^w) (hj : j < n) :
    cell base j = base.val+j := by
  have hv : (j : Word w).val = j := Nat.mod_eq_of_lt (by omega)
  rw [cell,Fin.val_add,hv,Nat.mod_eq_of_lt (by omega)]

/-- Natural disjoint half-open intervals give the word-address conditions,
including at the largest address representable by a machine word. -/
theorem Regions.of_intervals (X : State a l) (T U : IncidenceDirectory w)
    (roomT : ∀ c, (T.column c).val + rows X c ≤ 2^w)
    (roomU : ∀ c, (U.column c).val + rows X c ≤ 2^w)
    (apart : ∀ c d, (T.column c).val + rows X c ≤ (U.column d).val ∨
      (U.column d).val + rows X d ≤ (T.column c).val)
    (distinct : ∀ c d, c ≠ d → (U.column c).val + rows X c ≤ (U.column d).val ∨
      (U.column d).val + rows X d ≤ (U.column c).val) : Regions X T U := by
  constructor
  · intro c; have := roomU c; omega
  · intro c d i j hi hj
    rw [cell_val _ (roomT c) hi,cell_val _ (roomU d) hj]
    have := apart c d
    omega
  · intro c d i j hcd hi hj
    rw [cell_val _ (roomU c) hi,cell_val _ (roomU d) hj]
    have := distinct c d hcd
    omega

variable (X : State a l) (T U : IncidenceDirectory w)

private theorem reports_after (c : Fin 6) (cs : List (Fin 6)) (m : Memory w) :
    let out := after m (eventLog (columnScan X T U c m))
    after m (eventLog (reports X T U (c::cs) m)) = after out (eventLog (reports X T U cs out)) := by
  simp only [reports,eventLog,List.flatMap_append,after,List.foldl_append]

theorem reports_outside (cs : List (Fin 6)) (m : Memory w) (v : ℕ)
    (away : ∀ c ∈ cs, ∀ j, j < rows X c → v ≠ cell (U.column c) j) :
    after m (eventLog (reports X T U cs m)) v = m v := by
  induction cs generalizing m with
  | nil => rfl
  | cons c cs ih =>
    rw [reports_after,ih _ (fun d hd ↦ away d (.tail _ hd))]
    exact scan_outside _ _ _ _ _ _ (fun j _ hj ↦ away c (.head _) j (by simpa using hj))

theorem reports_read (reg : Regions X T U) (cs : List (Fin 6)) (m : Memory w)
    (c : Fin 6) (hc : c ∈ cs) (j : ℕ) (hj : j < rows X c) :
    after m (eventLog (reports X T U cs m)) (cell (U.column c) j) = m (cell (T.column c) j) := by
  induction cs generalizing m with
  | nil => simp at hc
  | cons d ds ih =>
    rw [reports_after]
    by_cases h : c ∈ ds
    · rw [ih _ h]
      exact scan_outside _ _ _ _ _ _ (fun i _ hi ↦ reg.source c d j i hj (by simpa using hi))
    · have he : c = d := (List.mem_cons.mp hc).resolve_right h
      subst d
      rw [reports_outside X T U ds _ _ (fun d hd i hi ↦ reg.destination c d j i
        (fun e ↦ h (e ▸ hd)) hj hi)]
      exact scan_read _ _ _ _ _ (by simpa using reg.fits c)
        (fun i t _ hi _ ht ↦ reg.source c c i t (by simpa using hi) (by simpa using ht)) j
        (Nat.zero_le j) (by simpa using hj)

theorem reports_work (cs : List (Fin 6)) (m : Memory w) :
    let rs := reports X T U cs m
    rs.length = (cs.map (rows X)).sum ∧ RAMBuckets.cost Report.probes rs = 3*(cs.map (rows X)).sum ∧
    ∀ r ∈ rs, r.events.length = 11 ∧ r.probes = 2 ∧ choiceBits r.events = [] := by
  induction cs generalizing m with
  | nil => exact ⟨rfl,rfl,by simp [reports]⟩
  | cons c cs ih =>
    let rs := columnScan X T U c m
    obtain ⟨_,_,hl,hw,hcost⟩ := scan_native (T.column c) (U.column c) 0 (rows X c) m
    obtain ⟨ht,hct,hwt⟩ := ih (after m (eventLog rs))
    dsimp only
    simp only [reports,List.map_cons,List.sum_cons,List.length_append,RAMBuckets.cost_append,List.mem_append]
    exact ⟨congrArg₂ (·+·) hl ht, (congrArg₂ (·+·) hcost hct).trans (Nat.mul_add ..).symm,
      fun r h ↦ h.elim (hw r) (hwt r)⟩

private theorem mem_allColumns (c : Fin 6) : c ∈ allColumns := by fin_cases c <;> decide

private theorem full_count : (allColumns.map (rows X)).sum =
    3*(Fintype.card X.Base * 2^a) + 3*(X.positions * 2^a) := by
  change _ + (_ + (_ + (_ + (_ + (_ + 0))))) = _
  dsimp [allColumns,rows]
  omega

/-- The scratch incidence state is transferred in six actual native segments.
All populated destination cells represent the same graph, including inverse
ports, displacements and widths. The charge is three units per copied cell. -/
theorem copy_directory (m : Memory w) (reg : Regions X T U) (rep : T.Represents X m) :
    let rs := reports X T U allColumns m
    let out := after m (eventLog rs)
    let N := 3*(Fintype.card X.Base * 2^a) + 3*(X.positions * 2^a)
    Runs X T U allColumns m rs ∧ U.Represents X out ∧ rs.length = N ∧
    RAMBuckets.cost Report.probes rs = 3*N ∧
    (∀ r ∈ rs, r.events.length = 11 ∧ r.probes = 2 ∧ choiceBits r.events = []) ∧
    ∀ v, (∀ c j, j < rows X c → v ≠ cell (U.column c) j) → out v = m v := by
  intro rs out N
  have readback (c : Fin 6) (j : ℕ) (hj : j < rows X c) :=
    reports_read X T U reg allColumns m c (mem_allColumns c) j hj
  have base (c : Fin 6) (hc : c.val < 3) (e : X.Base × Fin (2^a)) :
      out (U.column c + IncidenceDirectory.basePort X e).val =
      m (T.column c + IncidenceDirectory.basePort X e).val := by
    rw [IncidenceDirectory.basePort_number]
    exact readback c _ (by simp only [rows,ite_eq_left hc]; exact (IncidenceDirectory.baseOrder X e).isLt)
  have actual (c : Fin 6) (hc : 3 ≤ c.val) (e : (X.Base × BitWord l) × Fin (2^a)) :
      out (U.column c + IncidenceDirectory.actualPort X e).val =
      m (T.column c + IncidenceDirectory.actualPort X e).val := by
    rw [IncidenceDirectory.actualPort_number]
    apply readback
    rw [rows,ite_eq_right (Nat.not_lt.mpr hc),State.positions,Fintype.card_prod,
      Fintype.card_congr (bitWordFinEquiv l),Fintype.card_fin]
    exact (IncidenceDirectory.actualOrder X e).isLt
  have hrep : U.Represents X out := ⟨fun e ↦ (base 0 (by decide) e).trans (rep.baseOut e),
    fun e ↦ (base 1 (by decide) e).trans (rep.baseIn e),
    fun e ↦ (base 2 (by decide) e).trans (rep.shift e),
    fun e ↦ (actual 3 (by decide) e).trans (rep.actualOut e),
    fun e ↦ (actual 4 (by decide) e).trans (rep.actualIn e),
    fun e ↦ (actual 5 (by decide) e).trans (rep.width e)⟩
  obtain ⟨hlen,hcost,hwork⟩ := reports_work X T U allColumns m
  rw [full_count] at hlen hcost
  exact ⟨reports_run ..,hrep,hlen,hcost,hwork,fun v hv ↦ reports_outside X T U allColumns m v (fun c _ ↦ hv c)⟩

end CompressorRecords.CopyIncidence

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotCopyLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Address bounds for copying the shrinking incidence directory

The three base columns occupy shorter intervals than the three lane columns.
The destination reserves one full lane column per field. A single interval
comparison therefore suffices to schedule the six canonical copy scans.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CopyIncidence

open Compression SlotLevel ShrinkSlots BurstRAM

variable {a l w : ℕ} (Y : State a l) (s : SlotLevel.Shape) (h : Heads)

/-- The selected shrinking directory can be copied to the next descriptor
level whether the canonical output is below or above the scratch allocation. -/
theorem Regions.shrink_to_level (L : DescriptorSpace.Layout) (level : Fin L.levels)
    (baseRows : Fintype.card Y.Base*2^a = baseArcs s)
    (laneRows : Fintype.card Y.Base*2^l*2^a = actualCount s)
    (scratchRoom : finish s h < 2^w) (levelRoom : DescriptorSpace.endAddress L < 2^w)
    (capacity : actualCount s ≤ DescriptorSpace.slotCapacity L)
    (apart : finish s h ≤ DescriptorSpace.incidenceStart L level ∨
      DescriptorSpace.incidenceStart L level + 6 * actualCount s ≤ targetsHead s h) :
    Regions Y (directory s h w) (DescriptorSpace.packedIncidence L w level (actualCount s)) := by
  let T := directory s h w
  let U := DescriptorSpace.packedIncidence L w level (actualCount s)
  let start := DescriptorSpace.incidenceStart L level
  let n := actualCount s
  have source := shrink_column_bounds Y s h baseRows laneRows scratchRoom
  have packed := packed_column_bounds Y s L level laneRows levelRoom capacity
  have destHead (c : Fin 6) : (U.column c).val = start+c.val*n := (packed c).1
  have dest (c : Fin 6) : (U.column c).val + rows Y c ≤ start + 6*n := (packed c).2
  have counts (c : Fin 6) : rows Y c ≤ n := by
    rw [shrink_rows Y s baseRows laneRows]
    split
    · rw [← baseRows,show n = Fintype.card Y.Base*2^l*2^a from laneRows.symm]
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l))
    · exact le_rfl
  have room : start+6*n < 2^w := DescriptorSpace.packed_incidence_room L levelRoom level capacity
  apply Regions.of_intervals Y T U
  · intro c; exact (source c).2.trans scratchRoom.le
  · intro c; exact (dest c).trans room.le
  · intro c d
    change finish s h ≤ start ∨ start+6*n ≤ targetsHead s h at apart
    rcases apart with hf|hf
    · left; rw [destHead]; exact (source c).2.trans (hf.trans (Nat.le_add_right _ _))
    · right; exact (dest d).trans (hf.trans (source c).1)
  · intro c d hcd
    have before (i j : Fin 6) (lt : i < j) : (U.column i).val + rows Y i ≤ (U.column j).val := by
      have ij := Nat.mul_le_mul_right n (show i.val+1 ≤ j.val from lt)
      rw [Nat.succ_mul] at ij
      rw [destHead,destHead]
      have := counts i; omega
    exact (lt_or_gt_of_ne hcd).imp (before c d) (before d c)

end CompressorRecords.CopyIncidence

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotScheduledRuns
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Source runs of the shrinking slot program

The slot builder's reports follow the same sequence of workers as the
descriptor planner. The first sixteen phases prepare and fill the physical
directory. The last six copy it into the next level's canonical arrays.
Each worker starts at zero in the actual memory left by the preceding phase.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan.Scheduled

open BurstRAM PhaseRecipe BlockPlanner ShrinkSlots SlotLevel
open scoped Fin.CommRing

variable {w : ℕ}

/-- Expression evaluation at the planner cursor supplies the exact bank and
exclusive stop used by the physical worker. -/
theorem Stage.words (P : Plan) (j : Stage) {pub : Fin 5 → Word w} {state : Word w} {m : Memory w}
    {bases lanes : ℕ} {h : Heads} {chosen : Bool} {splitHead : ℕ} {dest : IncidenceDirectory w}
    (read : SlotLevel.Recipe.Reads P.input pub state m bases lanes h)
    (layout : P.layout.eval pub state m = (chosen.toNat : Word w))
    (split : P.split.eval pub state m = (splitHead : Word w))
    (columns : ∀ c, (LevelFields.incidence P.space (P.step+1) c).eval pub state m = dest.column c)
    (tag : Word w) :
    let s := P.template.shape bases lanes
    ShrinkSlotPlan.words (j.visit P) tag pub state m =
      tag :: 0 :: (j.limit s : Word w) :: List.ofFn (j.bank s h chosen splitHead dest) := by
  intro s
  cases j with
  | subdivision i => exact subdivision_words P.template P.input read tag i
  | roles => exact role_words P.input read P.layout chosen layout tag
  | cyclic => exact cyclic_words P.template P.input read tag
  | clear => exact clear_words P.template P.input read tag
  | core p => exact core_words P.template P.input read p tag
  | output p => exact output_words P.template P.input read P.split split p tag
  | copy c =>
    have eqn := copy_words P.template P.input read tag P.space P.step c
    rw [columns] at eqn
    exact eqn

variable (P : Plan) (s : Shape) (h : Heads) (chosen : Bool) (splitHead : ℕ) (dest : IncidenceDirectory w)
local notation "src" => Source P s h chosen splitHead dest

private theorem preparation_sources (r : Preparation.Reports w) (m : Memory w)
    (hr : r.Native s h chosen m) : SourceWalk src preparationOrder m r.all := by
  obtain ⟨hp,hr,hn,hc⟩ := hr
  have put (i : Fin 4) : src (.subdivision i) (after m (eventLog ((List.ofFn r.publish).take i.val))) [r.publish i] :=
    hp i
  have p₀ : SourceWalk src [.subdivision 0] m [r.publish 0] := .singleton (put 0)
  have pubs : SourceWalk src (List.ofFn Stage.subdivision) m (List.ofFn r.publish) :=
    ((p₀.append (.singleton (put 1))).append (.singleton (put 2))).append (.singleton (put 3))
  let mp := after m (eventLog (List.ofFn r.publish))
  have rest : SourceWalk src [.roles,.cyclic,.clear] mp (r.roles++(r.cyclic++r.clear)) :=
    .next hr (.next hn (.singleton hc))
  simpa only [preparationOrder,Preparation.Reports.all,List.append_assoc] using pubs.append rest

private theorem directory_sources (r : Build.Passes w) (m : Memory w) (hr : r.Native s h splitHead m) :
    SourceWalk src directoryOrder m r.all := by
  obtain ⟨⟨hg,hd,ha,hi,hb⟩,⟨hbi,ho,hinc⟩,hw⟩ := hr
  simp only [Build.Passes.all,SlotLevel.Reports.all,MateReports.all,List.append_assoc]
  exact .next hg (.next hd (.next ha (.next hi (.next hb (.next hbi (.next ho (.next hinc (.singleton hw))))))))

/-- Extraction of the original reports of all sixteen construction phases,
with the physical banks and fresh cursors of their compiled workers. -/
theorem construction_sources (r : Build.Construction w) (m : Memory w) (hr : r.Native s h splitHead chosen m) :
    SourceWalk src constructionOrder m r.all :=
  (preparation_sources P s h chosen splitHead dest r.prepare m hr.1).append
    (directory_sources P s h chosen splitHead dest r.passes (r.prepare.final m) hr.2)

variable {a l : ℕ} (Y : Compression.State a l)

/-- Copy the completed columns using their actual base or lane-slot row count. -/
theorem copy_sources {cs : List (Fin 6)} {m : Memory w} {rs : List (Report w)}
    (lengths : ∀ c, CopyIncidence.rows Y c = (Stage.copy c).limit s)
    (hr : CopyIncidence.Runs Y (directory s h w) dest cs m rs) :
    SourceWalk src (cs.map Stage.copy) m rs := by
  induction hr with
  | nil => exact .done _
  | cons c hr _ ih =>
    rw [lengths] at hr
    exact .next hr ih

end CompressorRecords.ShrinkSlotPlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External accesses in the shrinking slot preparation and column copies

Every preparation call has one external write and no reads. Each copy call
reads one live source cell and writes the corresponding destination cell.
The resulting bounds apply to every individual source segment of the
twenty-two-visit program when the directory and output scans have their
respective event bounds.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords (addr_val)

variable {w : ℕ}

namespace ShrinkSlots.Preparation

open SlotLevel SlotOwners

/-- All seven preparation phases access only their output cells. The stronger
upper bound is the start of the sorted rows, immediately after the counters. -/
theorem Reports.Native.footprint {r : Reports w} {s : Shape} {h : Heads} {layout : Bool} {m : Memory w}
    (native : r.Native s h layout m) (roleRoom : h.role+8 ≤ h.nextSite)
    (nextRoom : h.nextSite+sites s ≤ h.subdivisions) (subRoom : h.subdivisions+4 ≤ h.scratch)
    (fit : rowsHead s h < 2^w) :
    LogAccess (fun _ ↦ False) (fun x ↦ h.role ≤ x ∧ x < rowsHead s h) r.all := by
  obtain ⟨hp,hr,hn,hc⟩ := native
  let cnt := owners s+fields s
  let clearHead := h.scratch+fields s
  have endEq : rowsHead s h = clearHead+cnt := rfl
  have low : h.scratch ≤ clearHead := Nat.le_add_right ..
  have pub : LogAccess (fun _ ↦ False) (fun x ↦ h.role ≤ x ∧ x < rowsHead s h) (List.ofFn r.publish) := by
    have same (i : Fin 4) := Option.some.inj ((hp i).symm.trans (publish_run h.subdivisions s.subdivisions
      (after m (eventLog ((List.ofFn r.publish).take i.val))) i))
    have one (i : Fin 4) : LogAccess (fun _ ↦ False) (fun x ↦ h.role ≤ x ∧ x < rowsHead s h) [r.publish i] := by
      rw [(List.cons.inj (same i)).1]
      change Reads _ (directEvents 3 2 _ _) ∧ Writes _ (directEvents 3 2 _ _)
      apply direct_events
      have ht := i.isLt
      change h.role ≤ (h.subdivisions+i.val) % (2^w) ∧ (h.subdivisions+i.val) % (2^w) < rowsHead s h
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    exact (((one 0).append (one 1)).append (one 2)).append (one 3)
  have roles := direct_scan _ 26 23 1 h.role 8 (Aux.roleValue ((roleBank h layout w) 0))
    (by omega) (Aux.role_native (roleBank h layout w)) _ _ hr
  have cyclic := direct_scan _ 19 16 1 h.nextSite (sites s) (Aux.nextValue (cyclicBank s h w))
    (by omega) (Aux.next_native (cyclicBank s h w)) _ _ hn
  have clear := direct_scan _ 8 4 2 clearHead cnt (fun _ ↦ (0 : Word w)) (by omega)
    (fun mem i ↦ SliceRAM.clearVisit_native (clearHead : Word w) i mem) _ _ hc
  exact ((pub.append (roles.mono (fun _ hx ↦ hx) (fun _ hx ↦ by obtain ⟨_,_⟩ := hx; omega))).append
    (cyclic.mono (fun _ hx ↦ hx) (fun _ hx ↦ by obtain ⟨_,_⟩ := hx; omega))).append
    (clear.mono (fun _ hx ↦ hx) (fun _ hx ↦ by obtain ⟨_,_⟩ := hx; omega))

end ShrinkSlots.Preparation

/-- An aggregate event bound on a chronological walk also holds at each
source stage in its own memory. -/
theorem SourceWalk.refine_footprints {J : Type*} {src : J → Memory w → List (Report w) → Prop}
    {stages : List J} {m : Memory w} {rs : List (Report w)} {rd wr : ℕ → Prop}
    (walk : SourceWalk src stages m rs) (bounds : LogAccess rd wr rs) :
    SourceWalk (fun j m rs ↦ src j m rs ∧ LogAccess rd wr rs) stages m rs := by
  induction walk with
  | done => exact .done _
  | next head _ ih =>
    simp only [LogAccess,eventLog,List.flatMap_append] at bounds
    exact .next ⟨head,fun a v h ↦ bounds.1 a v (List.mem_append_left _ h),
      fun a v h ↦ bounds.2 a v (List.mem_append_left _ h)⟩ (ih ⟨fun a v h ↦ bounds.1 a v (List.mem_append_right _ h),
      fun a v h ↦ bounds.2 a v (List.mem_append_right _ h)⟩)

namespace ShrinkSlotPlan.Scheduled

open ShrinkSlots SlotLevel Compression

/-- Combine the concrete preparation and copy accesses with the five directory
and four output scans. Each of the twenty-two stages retains its own source
execution and bounds on its own read and write events. -/
theorem sources_with_footprints {a l : ℕ} (P : Plan) (s : Shape) (h : Heads) (chosen : Bool)
    (splitHead : ℕ) (dest : IncidenceDirectory w) (Y : State a l)
    (r : Build.Construction w) (m : Memory w) (hr : r.Native s h splitHead chosen m)
    (lengths : ∀ c, CopyIncidence.rows Y c = (Stage.copy c).limit s)
    (roleRoom : h.role+8 ≤ h.nextSite) (nextRoom : h.nextSite+sites s ≤ h.subdivisions)
    (subRoom : h.subdivisions+4 ≤ h.scratch) (fit : rowsHead s h < 2^w)
    (roomT : ∀ c, ((directory s h w).column c).val+CopyIncidence.rows Y c ≤ 2^w)
    (roomU : ∀ c, (dest.column c).val+CopyIncidence.rows Y c ≤ 2^w)
    (rd wr : ℕ → Prop)
    (prepRegion : ∀ x, h.role ≤ x → x < rowsHead s h → wr x)
    (sourcesRead : ∀ x, CopyIncidence.ColumnCell Y (directory s h w) x → rd x)
    (destWrite : ∀ x, CopyIncidence.ColumnCell Y dest x → wr x)
    (core : LogAccess rd wr r.passes.slots.all)
    (out : LogAccess rd wr (r.passes.mates.all++r.passes.widths)) :
    let built := after m (eventLog r.all)
    let copies := CopyIncidence.reports Y (directory s h w) dest CopyIncidence.allColumns built
    SourceWalk (fun j m rs ↦ Source P s h chosen splitHead dest j m rs ∧ LogAccess rd wr rs)
      order m (r.all++copies) := by
  intro built copies
  have prep := hr.1.footprint roleRoom nextRoom subRoom fit
  have copied := CopyIncidence.reports_run Y (directory s h w) dest CopyIncidence.allColumns built
  have copy := copied.footprint roomT roomU
  have pass : LogAccess rd wr r.passes.all := by
    simpa only [Build.Passes.all,List.append_assoc] using core.append out
  exact ((construction_sources P s h chosen splitHead dest r m hr).append
    (copy_sources P s h chosen splitHead dest Y lengths copied)).refine_footprints
    (((prep.mono (fun _ ↦ False.elim) (fun x hx ↦ prepRegion x hx.1 hx.2)).append pass).append
      (copy.mono sourcesRead destWrite))

end ShrinkSlotPlan.Scheduled

end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotScanFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.BurstRAM.instFintypeEvent _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.BurstRAM.PrivateRAM.WriteLog.memory_nil _root_.OAI.Computability.VPVNP.BurstRAM.length_wordBits _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSerialization.WordRecord.ofRecord_record _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External events of a dense native slot scan

Each successful call advances the cursor by one. A memory invariant can
retain initialized input columns while the scan fills its output.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotEventBounds

open BurstRAM SourceTransport

variable {w : ℕ}

/-- Lift the address bounds of one empty-tape call to the entire ordinal scan. -/
theorem scan {Q : Type*} (P : Program w Q) (fuel n : ℕ)
    (events : Memory w → Word w → List (Event w)) (I : Memory w → Prop) (read write : ℕ → Prop)
    (native : ∀ m i, execute P fuel (P.start i) m [] = some ⟨events m i,some (i+1)⟩)
    (step : ∀ j < n, ∀ m, I m → let es := events m (Fin.ofNat (2^w) j)
      Reads read es ∧ Writes write es ∧ I (after m es))
    (m : Memory w) (rs : List (Report w)) (init : I m)
    (run : runSegment P fuel (some 0) m (List.replicate n []) = some rs) :
    Reads read (eventLog rs) ∧ Writes write (eventLog rs) := by
  apply OrdinalRun.footprint P fuel (Fin.ofNat (2^w)) n (fun _ ↦ I) read write _ 0 _ m rs (by simp) init run
  intro j hj m hm bits rep executed
  let i := Fin.ofNat (2^w) j
  have equal := (execute_prefix_unique (native m i)
    (show execute P fuel (P.start i) m ([]++bits) = some rep from executed)).2
  subst rep
  obtain ⟨rd,wr,inv⟩ := step j hj m hm
  refine ⟨congrArg some ?_,inv,rd,wr⟩
  apply Fin.ext; simp [i,Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod]

end CompressorRecords.SlotEventBounds

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotWidthFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# External addresses of the shrinking width scan

The mask on the sparse width lookup bounds its offset even on arbitrary
initial row words. A dummy reads the first input word. A genuine identifier
decodes to a cell in the old-arc, edge-type and subdivision rectangle.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SlotWidthScan

open Slots SlotLevel ShrinkSlots BurstRAM BurstRAM.PrivateRAM PrimedStackRAM SourceTransport

private theorem splitNumber_lt {lanes sub old a : ℕ} (bound : a < (4*(old*sub))*lanes) :
    splitNumber lanes sub old a < old*lanes*4*sub := by
  have hl : 0 < lanes := Nat.pos_of_ne_zero (by rintro rfl; simp at bound)
  have hs : 0 < sub := Nat.pos_of_ne_zero (by rintro rfl; simp at bound)
  have ho : 0 < old := Nat.pos_of_ne_zero (by rintro rfl; simp at bound)
  let key := a/lanes
  let pair := key/sub
  have ht : pair/old < 4 := by
    change a/lanes/sub/old < 4
    rw [Nat.div_lt_iff_lt_mul ho,Nat.div_lt_iff_lt_mul hs,Nat.div_lt_iff_lt_mul hl]
    simpa only [Nat.mul_assoc] using bound
  have hm := Nat.mul_le_mul_right lanes (Nat.succ_le_of_lt (Nat.mod_lt pair ho))
  rw [Nat.succ_mul] at hm
  have hx : pair%old*lanes+a%lanes < old*lanes := by have := Nat.mod_lt a hl; omega
  have hy := Nat.mul_le_mul_right 4 (Nat.succ_le_of_lt hx)
  rw [Nat.succ_mul] at hy
  have hz : (pair%old*lanes+a%lanes)*4+pair/old < old*lanes*4 := by omega
  have hu := Nat.mul_le_mul_right sub (Nat.succ_le_of_lt hz)
  rw [Nat.succ_mul] at hu
  change ((pair%old*lanes+a%lanes)*4+pair/old)*sub+key%sub < _
  have := Nat.mod_lt key hs; omega

private theorem rowNumber_lt {n d j : ℕ} (hj : j < n*d) : rowNumber d j < n*2*d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  have hq : j/d < n := (Nat.div_lt_iff_lt_mul hd).mpr hj
  have h := Nat.mul_le_mul_right d (show j/d*2+1 ≤ n*2 by omega)
  rw [Nat.succ_mul] at h
  have := Nat.mod_lt j hd
  unfold rowNumber; omega

/-- All reads lie in the initialized endpoint-row and split-width workspace.
The only writes are the canonical outgoing widths. -/
theorem run_footprint {w : ℕ} (s : SlotLevel.Shape) (h : Heads) (splitHead : ℕ) (m : Memory w)
    (rs : List (Report w)) (twoFits : 2 < 2^w) (degreeFits : s.newDegree < 2^w)
    (lanesFit : s.lanes < 2^w) (subFit : (∑ t, s.subdivisions t) < 2^w)
    (oldFit : oldBaseArcCount s.bases s.tags s.oldDegree s.colors < 2^w)
    (input : splitHead+(oldBaseArcCount s.bases s.tags s.oldDegree s.colors*s.lanes)*4*(∑ t,s.subdivisions t)
      ≤ h.scratch) (first : splitHead < widthHead s h) (fit : finish s h < 2^w) :
    let p := widthBank s h splitHead w
    let P := ((template visit 0).instantiate w p).program
    runSegment P 43 (some 0) m (List.replicate (actualCount s) []) = some rs →
      Reads (fun a ↦ min splitHead (rowsHead s h) ≤ a ∧ a < widthHead s h) (eventLog rs) ∧
      Writes (fun a ↦ widthHead s h ≤ a ∧ a < finish s h) (eventLog rs) := by
  intro p P run
  let old := oldBaseArcCount s.bases s.tags s.oldDegree s.colors
  let sub := ∑ t, s.subdivisions t
  have fend : h.scratch+fields s ≤ rowsHead s h := Nat.le_add_right _ _
  have rend : rowsHead s h+owners s*s.newDegree ≤ inverseHead s h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
  have iend : inverseHead s h ≤ widthHead s h := by
    dsimp only [widthHead,inHead,outHead,inverseBaseHead,stopAddress,shiftsHead,targetsHead]; omega
  have endWidth : widthHead s h+actualCount s=finish s h := rfl
  have sizes := counts_add s
  have p0 : (p 0).val = s.newDegree := Nat.mod_eq_of_lt degreeFits
  have p1 : (p 1).val = s.lanes := Nat.mod_eq_of_lt lanesFit
  have p2 : (p 2).val = sub := Nat.mod_eq_of_lt subFit
  have p3 : (p 3).val = old := Nat.mod_eq_of_lt oldFit
  have p4 : (p 4).val = (4*(old*sub))*s.lanes := by
    change ((4*(old*sub))*s.lanes)%(2^w) = _
    change ((4*(old*sub))*s.lanes)*2+dummyCount s=fields s at sizes
    exact Nat.mod_eq_of_lt (by omega)
  have p5 : (p 5).val = rowsHead s h := Nat.mod_eq_of_lt (by omega : rowsHead s h < 2^w)
  have p6 : (p 6).val = splitHead := Nat.mod_eq_of_lt (by omega : splitHead < 2^w)
  have p7 : (p 7).val = widthHead s h := Nat.mod_eq_of_lt (by omega : widthHead s h < 2^w)
  apply SlotEventBounds.scan P 43 (actualCount s) (events p) (fun _ ↦ True) _ _ (native p) _ m rs trivial run
  intro j hj mem _
  let i := Fin.ofNat (2^w) j
  have hi : i.val = j := Nat.mod_eq_of_lt (by omega)
  have rr : rowNumber (p 0).val i.val < owners s*s.newDegree := by
    rw [p0,hi]; exact rowNumber_lt hj
  have hf : (p 5).val+rowNumber (p 0).val i.val < widthHead s h := by rw [p5]; omega
  have ra := row_val p i twoFits (hf.trans (by omega))
  have sa := width_eq p mem i twoFits (hf.trans (by omega))
  let a := (mem ((p 5).val+rowNumber (p 0).val i.val)).val/2
  have sf (hg : a < (p 4).val) :
      (p 6).val+splitNumber (p 1).val (p 2).val (p 3).val a < widthHead s h := by
    rw [p4] at hg
    have hidx := splitNumber_lt hg
    rw [p1,p2,p3,p6]
    change splitHead+old*s.lanes*4*sub ≤ h.scratch at input
    omega
  have haddr := (sa (fun hg ↦ (sf hg).trans (by omega))).1
  change (splitAddr p mem i).val = if a < (p 4).val then
    (p 6).val+splitNumber (p 1).val (p 2).val (p 3).val a else (p 6).val at haddr
  have lower := min_le_left splitHead (rowsHead s h)
  have lower' := min_le_right splitHead (rowsHead s h)
  have readRow : min splitHead (rowsHead s h) ≤ (row p i).val ∧ (row p i).val < widthHead s h := by
    rw [ra,p5]; rw [p5] at hf; omega
  have readSplit : min splitHead (rowsHead s h) ≤ (splitAddr p mem i).val ∧
      (splitAddr p mem i).val < widthHead s h := by
    by_cases hg : a < (p 4).val
    · rw [haddr,ite_eq_left hg,p6]; have hc := sf hg; rw [p6] at hc; omega
    · rw [haddr,ite_eq_right hg,p6]; exact ⟨lower,first⟩
  refine ⟨?_,?_,trivial⟩
  · intro x v he
    simp only [events,List.mem_append,List.mem_cons,List.mem_nil_iff,List.mem_replicate,
      Event.read.injEq,reduceCtorEq,and_false,or_false,false_or] at he
    rcases he with h|h <;> rw [h.1] <;> first | exact readRow | exact readSplit
  · intro x v he
    simp [events] at he
    change x = p 7+i ∧ _ at he
    rw [he.1,Fin.val_add,p7,hi,Nat.mod_eq_of_lt (by omega)]
    omega

end CompressorRecords.SlotWidthScan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotPostAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retained endpoint identifiers after all shrinking output scans

The native mate and width passes write beyond the rectangular row and inverse
field arrays. Both lookup directions remain available to the selector after
the completed incidence directory has been produced.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlots.Build

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel ShrinkSlots BurstRAM

variable {a b g w : ℕ} {δ factor : ℝ} {k : Type*} [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkSlots.Build.instDecidableEqBase_p4
set_option maxHeartbeats 1000000 in
theorem post_access (h : Heads) (splitHead : ℕ) (m : Memory w) (r : Construction w) :
    let s := levelShape (b := b) X
    let side := selectedLayout X B sel
    Space s h splitHead w → DemandRAM.RoleColumns X side h.oldArc m → r.Native s h splitHead side m →
      LogAccess (readRegion s h splitHead) (writeRegion s h) r.passes.slots.all ∧
      LogAccess (readRegion s h splitHead) (writeRegion s h) (r.passes.mates.all++r.passes.widths) ∧
      OrderedTables X ready side h (r.final m) := by
  intro s side sp roles native
  let Y := X.shrinkNext B ready sel
  obtain ⟨core,forward,twoFits,oldFits,tables⟩ := Build.core_access X B ready sel h splitHead m r sp roles native
  have counts := next_counts X B ready sel
  change Fintype.card Y.Base*2^b=baseArcs s ∧ Fintype.card Y.Base*2^g*2^b=actualCount s at counts
  let m₁ := r.passes.slots.final (r.prepare.final m)
  let m₂ := r.passes.mates.final m₁
  have mate := mate_footprint Y s h m₁ r.passes.mates forward counts.1 counts.2 rfl rfl
    sp.degree sp.lanes sp.fit native.2.2.1
  have h0 := sp.old
  have h1 := sp.roles
  have h2 := sp.next
  have h3 := sp.subdiv
  have h4 := sp.split
  have hs : h.scratch ≤ rowsHead s h := by unfold rowsHead; omega
  have hr : rowsHead s h ≤ targetsHead s h := by unfold targetsHead inverseHead; omega
  have ht : targetsHead s h ≤ inverseBaseHead s h := by unfold inverseBaseHead stopAddress shiftsHead; omega
  have hb : inverseBaseHead s h ≤ widthHead s h := by unfold widthHead inHead outHead; omega
  have hw : widthHead s h ≤ finish s h := Nat.le_add_right _ _
  have ws := SlotWidthScan.run_footprint s h splitHead m₂ r.passes.widths twoFits sp.degree sp.lanes sp.profile
    oldFits (h4.trans (by omega)) (by omega) sp.fit native.2.2.2
  let rd := readRegion s h splitHead
  let wr := writeRegion s h
  have lower := min_le_left h.oldArc splitHead
  have other := min_le_right h.oldArc splitHead
  have mate' : LogAccess rd wr r.passes.mates.all := LogAccess.mono mate
    (fun x hx ↦ by change min h.oldArc splitHead ≤ x ∧ x < finish s h; omega)
    (fun x hx ↦ by change h.role ≤ x ∧ x < finish s h; omega)
  have width' : LogAccess rd wr r.passes.widths := LogAccess.mono ws
    (fun x hx ↦ by change min h.oldArc splitHead ≤ x ∧ x < finish s h; omega)
    (fun x hx ↦ by change h.role ≤ x ∧ x < finish s h; omega)
  have keep (x : ℕ) (hx : x < targetsHead s h) : r.final m x = m₁ x := by
    have cm : m₂ = after m₁ (eventLog r.passes.mates.all) := by
      simp only [m₂,MateReports.final,MateReports.all,eventLog,List.flatMap_append,after,List.foldl_append]
    have hw := SourceTransport.after_outside m₂ ws.2 (show ¬ (widthHead s h ≤ x ∧ x < finish s h) by omega)
    have hm := SourceTransport.after_outside m₁ mate.2 (show ¬ (inverseBaseHead s h ≤ x ∧ x < widthHead s h) by omega)
    change after m₂ (eventLog r.passes.widths) x = m₁ x
    exact hw.trans (by rw [cm]; exact hm)
  have rect : rowsHead s h+owners s*s.newDegree ≤ inverseHead s h :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
  have extent : inverseHead s h+fields s=targetsHead s h := rfl
  let tags := bitWordFinEquiv (packingTagBits (2^a))
  let lanes := bitWordFinEquiv g
  let D := SlotSchedule.slotDirectory X.packingData s.subdivisions X.baseIndex tags lanes side (pad := pad s)
  let hD := fun v ↦ (SlotSchedule.slotDirectory_degree X.packingData s.subdivisions X.baseIndex tags lanes
    (two_le_packingColors a) side v).trans (Nat.add_sub_of_le ready.degree_budget)
  refine ⟨core,mate'.append width',⟨?_,?_⟩⟩
  · intro e
    apply (keep _ ?_).trans (tables.bySlot e)
    change rowsHead s h+(SlotSchedule.sortedFields D (2^b) hD e).val < targetsHead s h
    have index : (SlotSchedule.sortedFields D (2^b) hD e).val < owners s*s.newDegree :=
      (SlotSchedule.sortedFields D (2^b) hD e).isLt
    omega
  · intro e
    apply (keep _ ?_).trans (tables.byField e)
    change inverseHead s h+(D.address e).val < targetsHead s h
    have hi : (D.address e).val < fields s := (D.address e).isLt
    omega

end CompressorRecords.ShrinkSlots.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSlotSelectedAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Eventwise memory bounds for the full selected shrinking slot program

The 22-stage source walk records each chronological worker execution together
with every actual external address it read or wrote. The final six scans copy
the resulting graph into the canonical descriptor directory of the next level.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan.Scheduled

open Compression Compression.State Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel ShrinkSlots BurstRAM

variable {a b g w : ℕ} {δ factor : ℝ} {k : Type*} [_root_.Field k]
variable (X : State a (packingLaneBits a g))
variable (B : FixedBlock k demandSource demandTarget supply (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection B)

set_option maxHeartbeats 1000000 in
/-- A fully bounded source execution of all 22 planner rows, with the exact
selected state's incidence directory in the destination after the last copy. -/
theorem selected_sources (P : Plan) (h : Heads) (splitHead : ℕ) (m : Memory w)
    (r : Build.Construction w) (L : DescriptorSpace.Layout) (level : Fin L.levels) :
    let s := levelShape (b := b) X
    let side := selectedLayout X B sel
    let Y := X.shrinkNext B ready sel
    let T := directory s h w
    let U := DescriptorSpace.packedIncidence L w level (actualCount s)
    let start := DescriptorSpace.incidenceStart L level
    let built := after m (eventLog r.all)
    let copies := CopyIncidence.reports Y T U CopyIncidence.allColumns built
    Build.Space s h splitHead w → DemandRAM.RoleColumns X side h.oldArc m →
    r.Native s h splitHead side m → T.Represents Y (r.final m) →
    DescriptorSpace.endAddress L < 2^w → actualCount s ≤ DescriptorSpace.slotCapacity L →
    (finish s h ≤ start ∨ start+6*actualCount s ≤ targetsHead s h) →
      SourceWalk (fun j mem rs ↦ Source P s h side splitHead U j mem rs ∧
        LogAccess (Build.readRegion s h splitHead) (writeData s h start) rs) order m (r.all++copies) ∧
      U.Represents Y (after m (eventLog (r.all++copies))) := by
  intro s side Y T U start built copies sp roles native rep room capacity apart
  obtain ⟨core,out,_⟩ := Build.post_access X B ready sel h splitHead m r sp roles native
  have counts := next_counts X B ready sel
  change Fintype.card Y.Base*2^b=baseArcs s ∧ Fintype.card Y.Base*2^g*2^b=actualCount s at counts
  have h0 := sp.old
  have h1 := sp.roles
  have h2 := sp.next
  have h3 := sp.subdiv
  have hs : h.scratch ≤ rowsHead s h := by unfold rowsHead; omega
  have hr : rowsHead s h ≤ targetsHead s h := by unfold targetsHead inverseHead; omega
  have ht : targetsHead s h ≤ finish s h := by
    unfold finish widthHead inHead outHead inverseBaseHead stopAddress shiftsHead; omega
  let rd := Build.readRegion s h splitHead
  let wr := writeData s h start
  have lower := min_le_left h.oldArc splitHead
  have core' : LogAccess rd wr r.passes.slots.all := LogAccess.mono core (fun _ ↦ id) (fun _ ↦ Or.inl)
  have out' : LogAccess rd wr (r.passes.mates.all++r.passes.widths) := LogAccess.mono out (fun _ ↦ id) (fun _ ↦ Or.inl)
  have srcBound := CopyIncidence.shrink_column_bounds Y s h counts.1 counts.2 sp.fit
  have dstBound := CopyIncidence.packed_column_bounds Y s L level counts.2 room capacity
  have endFit : start+6*actualCount s < 2^w := DescriptorSpace.packed_incidence_room L room level capacity
  have lengths (c : Fin 6) : CopyIncidence.rows Y c = (Stage.copy c).limit s :=
    CopyIncidence.shrink_rows Y s counts.1 counts.2 c
  have pre : ∀ x, h.role ≤ x → x < rowsHead s h → wr x := fun x hx hy ↦
    Or.inl (by change h.role ≤ x ∧ x < finish s h; omega)
  have src (x) (cell : CopyIncidence.ColumnCell Y T x) : rd x := by
    obtain ⟨c,hc⟩ := cell
    change (T.column c).val ≤ x ∧ x < (T.column c).val + CopyIncidence.rows Y c at hc
    have hs : targetsHead s h ≤ (T.column c).val ∧ (T.column c).val + CopyIncidence.rows Y c ≤ finish s h := srcBound c
    change min h.oldArc splitHead ≤ x ∧ x < finish s h; omega
  have dst (x) (cell : CopyIncidence.ColumnCell Y U x) : wr x := by
    obtain ⟨c,hc⟩ := cell
    have hd : (U.column c).val=start+c.val*actualCount s ∧
        (U.column c).val+CopyIncidence.rows Y c ≤ start+6*actualCount s := dstBound c
    exact Or.inr (by omega)
  have regs := CopyIncidence.Regions.shrink_to_level Y s h L level counts.1 counts.2 sp.fit room capacity apart
  have repBuilt : T.Represents Y built := by simpa only [built, ← r.final_eq m] using rep
  have copied := (CopyIncidence.copy_directory Y T U built regs repBuilt).2.1
  refine ⟨sources_with_footprints P s h side splitHead U Y r m native lengths h1 h2 h3
    ((by omega : rowsHead s h ≤ finish s h).trans_lt sp.fit) (fun c ↦ (srcBound c).2.trans sp.fit.le)
    (fun c ↦ (dstBound c).2.trans endFit.le) rd wr pre src dst core' out',?_⟩
  simpa only [eventLog,List.flatMap_append,after,List.foldl_append,built,copies] using copied

end CompressorRecords.ShrinkSlotPlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputAccess
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The bounded source walk on the actual shrinking allocation

The selected width sweep precedes the chronological slot workers. Its
constructor supplies the old-arc role words in their physical memory,
so all slot phases and the six canonical copies have explicit access
bounds in the concrete consecutive allocation.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkOutput

open Compression Compression.PackingData Compression.ShrinkMotif Compression.ShrinkEnergy
open MotifBlocks MotifGrid MotifConversion Slots SlotLevel ShrinkSlots BurstRAM

variable {a b g w : ℕ} {k : Type*} [_root_.Field k] {factor δ : ℝ}
variable (X : State a (packingLaneBits a g))
variable (F : FixedBlock k demandSource demandTarget Compression.ShrinkMotif.supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (ready : Ready (2^a) (2*2^a+1) (2^b) δ) (sel : X.ShrinkSelection F)
variable (term : Word w) (stride role retained : ℕ)

local notation "s" => levelShape (b := b) X
local notation "width" => widthBase X term.val stride role retained
local notation "side" => selectedLayout X F sel

/-- Each of the 22 physical stages reads within the current allocation and
writes only in the slot workspace or the next canonical incidence block. -/
theorem Constructed.sources_of_space (slotStart : ℕ) {initial out : Memory w} {r : Build.Construction w}
    (c : Constructed X F ready sel term stride role retained initial out r slotStart)
    (sp : Build.Space s (heads s role slotStart) width w)
    (P : ShrinkSlotPlan.Scheduled.Plan) (L : DescriptorSpace.Layout) (level : Fin L.levels) :
    let h₀ := heads s role slotStart
    let end₀ := finish s h₀
    let Y := X.shrinkNext F ready sel
    let start := DescriptorSpace.incidenceStart L level
    let U := DescriptorSpace.packedIncidence L w level (actualCount s)
    let copies := CopyIncidence.reports Y (directory s h₀ w) U CopyIncidence.allColumns (after out (eventLog r.all))
    DescriptorSpace.endAddress L < 2^w → actualCount s ≤ DescriptorSpace.slotCapacity L →
    (end₀ ≤ start ∨ start+6*actualCount s ≤ targetsHead s h₀) →
      SourceWalk (fun j m rs ↦ ShrinkSlotPlan.Scheduled.Source P s h₀ side width U j m rs ∧
        LogAccess (fun x ↦ role ≤ x ∧ x < end₀)
          (fun x ↦ (slotStart ≤ x ∧ x < end₀) ∨ start ≤ x ∧ x < start+6*actualCount s) rs)
        ShrinkSlotPlan.Scheduled.order out (r.all++copies) ∧ U.Represents Y (after out (eventLog (r.all++copies))) := by
  intro h₀ end₀ Y start U copies room cap apart
  have readHead : min h₀.oldArc width = role := min_eq_left (by
    change role ≤ width
    exact (Nat.le_add_right ..).trans (role_room X term stride role retained))
  have run := ShrinkSlotPlan.Scheduled.selected_sources X F ready sel P h₀ width out r L level
    sp c.inputRoles c.slots c.incidence room cap apart
  have rd : Build.readRegion s h₀ width = fun x ↦ role ≤ x ∧ x < end₀ := by
    funext x; simp only [Build.readRegion,readHead]; rfl
  rw [rd] at run
  exact run

end CompressorRecords.ShrinkOutput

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
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScoreOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Score operands in the actual shrinking block header -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ScorePackets

open BurstRAM Compression BlockPlanner ShrinkBlockInputs DescriptorSpace PhaseRecipe
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
local notation "term" => ShrinkInput.termHead (w := w) X start

theorem start_le_term (room : ShrinkInput.termEnd X start 10 < 2^w) : start ≤ (term).val := by
  let M := ShrinkTermRecipe.M X
  have earlier : start ≤ ShrinkInput.widthBase X start := by
    have greedy := GreedyArena.greedyStop_eq start (Fintype.card X.Base) (a i)
    change start ≤ (((((ShrinkInput.placementBase X start+_)+_)+_)+_)+_)+_
    change ShrinkInput.placementBase X start = start+_+_ at greedy
    omega
  change ShrinkInput.widthBase X start+_+_+2*M+M*10 < 2^w at room
  change start ≤ (ShrinkInput.widthBase X start+_+_+2*M)%(2^w)
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end CompressorRecords.ScorePackets

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotOperandFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reads of the twenty-two shrinking slot planners

All level-dependent counts and column heads are computed arithmetically
from the seven inputs to the sorted-slot passes. The remaining reads come
from the chosen layout, the split-width head, and the six destination heads.
These are footprints of the planner operands in their entry memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPlan.Scheduled

open BurstRAM PhaseRecipe

variable {w : ℕ}

variable (P : Plan) {data : ℕ → Prop} {pub : Fin 5 → Word w} {state : Word w} {m : Memory w}
local notation "R" => Expr.ReadsFrom data pub state m
local notation "cs" => SlotLevel.Recipe.counts P.template P.input
local notation "os" => ShrinkSlots.Recipe.columns P.template P.input

private theorem count_reads (h : Roots P data pub state m) : CountReads cs R := by
  have sites : R (cs).sites := ⟨h.bases,trivial,h.lanes⟩
  have old : R (cs).oldBaseArcs := ⟨h.bases,trivial⟩
  have gen : R (cs).genuineArcs := ⟨⟨trivial,old,trivial⟩,h.lanes⟩
  have fields : R (cs).fields := ⟨⟨gen,sites,trivial⟩,trivial⟩
  have owners : R (cs).owners := ⟨sites,trivial⟩
  have arcs : R (cs).baseArcs := ⟨⟨h.bases,trivial⟩,trivial⟩
  have rows : R (cs).rows := ⟨⟨h.scratch,fields⟩,owners,fields⟩
  have inv : R (cs).inverse := ⟨rows,⟨owners,fields⟩,trivial⟩
  have targets : R (cs).targets := ⟨inv,fields⟩
  have shifts : R (cs).shifts := ⟨targets,arcs⟩
  exact ⟨sites,trivial,old,gen,⟨gen,trivial⟩,⟨⟨sites,trivial⟩,trivial⟩,fields,owners,arcs,
    rows,inv,targets,shifts,⟨shifts,arcs⟩⟩

private theorem column_reads (h : CountReads cs R) : ColumnReads os R := by
  have count : R (os).count := ⟨h.sites,trivial⟩
  have out : R (os).actualOut := ⟨h.stopAddress,h.baseArcs⟩
  have incoming : R (os).actualIn := ⟨out,count⟩
  exact ⟨count,h.stopAddress,out,incoming,⟨incoming,count⟩⟩

private theorem core_reads (h : Roots P data pub state m) (c : CountReads cs R) (p : SlotLevel.Phase) :
    let v := (.core p : Stage).visit P
    R v.initial ∧ R v.stop ∧ ∀ j, R (v.params j) := by
  intro v
  cases p with
  | genuineOwners =>
    refine ⟨trivial,c.genuine,?_⟩
    intro j; change Fin 8 at j; fin_cases j
    exacts [h.lanes,trivial,c.oldBaseArcs,h.oldArc,h.role,h.subdivisions,c.owners,h.scratch]
  | dummyOwners =>
    refine ⟨trivial,c.dummy,?_⟩
    intro j; change Fin 3 at j; fin_cases j
    exacts [c.pad,h.nextSite,⟨h.scratch,c.genuine⟩]
  | appendFields =>
    refine ⟨trivial,c.fields,?_⟩
    intro j; change Fin 6 at j; fin_cases j
    exacts [c.fields,h.scratch,⟨c.owners,c.fields⟩,⟨h.scratch,c.fields⟩,trivial,c.rows]
  | invertFields =>
    refine ⟨trivial,⟨c.owners,trivial⟩,?_⟩
    intro j; change Fin 2 at j; fin_cases j
    exacts [c.rows,c.inverse]
  | baseMatching =>
    refine ⟨trivial,c.baseArcs,?_⟩
    intro j; change Fin 6 at j; fin_cases j
    exacts [trivial,h.lanes,c.rows,c.inverse,c.targets,c.shifts]

private theorem output_reads (h : Roots P data pub state m) (c : CountReads cs R) (o : ColumnReads os R)
    (p : ShrinkSlots.Recipe.Phase) : let v := (.output p : Stage).visit P
    R v.initial ∧ R v.stop ∧ ∀ j, R (v.params j) := by
  intro v
  cases p with
  | baseInverse =>
    refine ⟨trivial,c.baseArcs,?_⟩
    intro j; change Fin 2 at j; fin_cases j
    exacts [c.targets,o.baseInverse]
  | actualOut =>
    refine ⟨trivial,o.count,?_⟩
    intro j; change Fin 5 at j; fin_cases j
    exacts [trivial,h.lanes,c.targets,c.shifts,o.actualOut]
  | actualIn =>
    refine ⟨trivial,o.count,?_⟩
    intro j; change Fin 5 at j; fin_cases j
    exacts [trivial,h.lanes,o.baseInverse,c.shifts,o.actualIn]
  | widths =>
    refine ⟨trivial,o.count,?_⟩
    intro j; change Fin 8 at j; fin_cases j
    exacts [trivial,h.lanes,trivial,c.oldBaseArcs,c.genuineArcs,c.rows,h.split,o.width]

/-- Every expression in the active worker's chronological operand row reads
only the supplied region. -/
theorem Stage.reads (stage : Stage) (h : Roots P data pub state m) :
    R (stage.visit P).initial ∧ R (stage.visit P).stop ∧ ∀ j, R ((stage.visit P).params j) := by
  have c := count_reads P h
  have o := column_reads P c
  cases stage with
  | subdivision i =>
    refine ⟨trivial,trivial,?_⟩
    intro j; change Fin 2 at j; fin_cases j
    exacts [⟨h.subdivisions,trivial⟩,trivial]
  | roles =>
    refine ⟨trivial,trivial,?_⟩
    intro j; change Fin 2 at j; fin_cases j
    exacts [h.chosen,h.role]
  | cyclic =>
    refine ⟨trivial,c.sites,?_⟩
    intro j; change Fin 3 at j; fin_cases j
    exacts [h.lanes,trivial,h.nextSite]
  | clear => exact ⟨trivial,⟨c.owners,c.fields⟩,fun _ ↦ ⟨h.scratch,c.fields⟩⟩
  | core p => exact core_reads P h c p
  | output p => exact output_reads P h c o p
  | copy i =>
    have num : R (columnCount P.template P.input i) := by
      unfold columnCount; split
      · exact c.baseArcs
      · exact o.count
    have src : R (sourceHeads P.template P.input i) := by
      fin_cases i
      exacts [c.targets,o.baseInverse,c.shifts,o.actualOut,o.actualIn,o.width]
    refine ⟨trivial,num,?_⟩
    intro j; change Fin 3 at j; fin_cases j
    exacts [trivial,src,h.columns i]

end CompressorRecords.ShrinkSlotPlan.Scheduled

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotFixedOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical read addresses of the shrinking slot planners

The fixed block computes its slot operands from the pitch word, the two
level headers and the stored layout bit. The arithmetic locating that bit
includes the two greedy directories, the ranked bundles and the motif terms.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM Compression DescriptorSpace PhaseRecipe ShrinkSlotPlan.Scheduled
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {w : ℕ} {L : DescriptorSpace.Layout} {first : ℕ} {pub : Fin 5 → Word w} {state : Word w}
  {m : Memory w}

/-- Every external load in the inputs of the actual 22-stage program uses
one of the two headers, the pitch word or the selected layout cell. -/
theorem plan_roots (entry : LevelFields.Entry L first pub state m)
    (oldFit : levelStart L (first+i.val)+66 ≤ 2^w)
    (nextFit : levelStart L (first+(i.val+1))+66 ≤ 2^w) :
    Roots (plan B i) (RootCell (pub 1-1).val (levelStart L (first+i.val))
      (levelStart L (first+(i.val+1))) ((SelectedPlan.layoutCell (selected B i)).eval pub state m).val)
      pub state m := by
  let data := RootCell (pub 1-1).val (levelStart L (first+i.val)) (levelStart L (first+(i.val+1)))
    ((SelectedPlan.layoutCell (selected B i)).eval pub state m).val
  let R := Expr.ReadsFrom data pub state m
  have pitch : R LevelFields.stride := ⟨⟨trivial,trivial⟩,Or.inl rfl⟩
  have addr (j offset : ℕ) : R (LevelFields.address j offset) := ⟨⟨trivial,trivial,pitch⟩,trivial⟩
  have old (offset : ℕ) (ho : offset < 66) : R (LevelFields.scalar i.val offset) := by
    refine ⟨addr _ _,?_⟩
    rw [LevelFields.eval_address entry,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact Or.inr (Or.inl ⟨Nat.le_add_right ..,by omega⟩)
  have next (offset : ℕ) (ho : offset < 66) : R (LevelFields.scalar (i.val+1) offset) := by
    refine ⟨addr _ _,?_⟩
    rw [LevelFields.eval_address entry,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact Or.inr (Or.inr (Or.inl ⟨Nat.le_add_right ..,by omega⟩))
  have vertices := old 0 (by decide)
  have degree := old 1 (by decide)
  have lanes := old 2 (by decide)
  have residual := old 3 (by decide)
  have originRead : R (origin B i) := old 60 (by decide)
  have split : R (BlockProgram.arena B i.val 2) := old 62 (by decide)
  have role : R (BlockProgram.arena B i.val 3) := old 63 (by decide)
  have sites : R (LevelFields.sites i.val) := ⟨vertices,lanes⟩
  have slots : R (LevelFields.slots i.val) := ⟨sites,degree⟩
  have newSites : R (ShrinkBlockInputs.newSites i) := ⟨vertices,trivial,residual⟩
  let a := ShrinkBlockInputs.a i
  let org := origin B i
  have offset : R (GreedyLevelPlan.offsetBase i.val a org) :=
    ⟨⟨originRead,vertices⟩,vertices,trivial⟩
  have shift : R (GreedyLevelPlan.shiftBase i.val a org) :=
    ⟨⟨offset,vertices⟩,vertices,trivial⟩
  have greedy : R (GreedyLevelPlan.greedyStop i.val a org) := ⟨⟨shift,vertices,degree⟩,trivial⟩
  have bundles : R (ShrinkBundlePlan.bundles i.val a) := ⟨newSites,degree⟩
  have owner : R (ShrinkBundlePlan.owner i.val a org) := ⟨greedy,trivial,sites⟩
  have counts : R (ShrinkBundlePlan.counts i.val a org) := ⟨owner,trivial,slots⟩
  have buckets : R (ShrinkBundlePlan.bucketCount i.val a) := ⟨trivial,bundles⟩
  have ids : R (ShrinkBundlePlan.ids i.val a org) := ⟨counts,buckets⟩
  have rectangle : R (ShrinkBundlePlan.rectangle i.val a) := ⟨buckets,trivial⟩
  have sorted : R (ShrinkBundlePlan.sorted i.val a org) := ⟨⟨⟨ids,rectangle⟩,rectangle⟩,slots⟩
  have block : R (ShrinkBundlePlan.blockSize i.val a) := ⟨bundles,trivial⟩
  have ab : R (ShrinkBundlePlan.abStart i.val a org) :=
    ⟨⟨⟨sorted,trivial,block⟩,trivial,block⟩,buckets⟩
  have motifs : R (selected B i).motifs := ⟨bundles,trivial⟩
  have term : R (selected B i).termBase := ⟨⟨ab,trivial,motifs⟩,trivial,motifs⟩
  have score : R (SelectedPlan.scoreBase (selected B i)) := ⟨term,motifs,trivial⟩
  have oldArc : R (plan B i).input.oldArc := ⟨⟨score,trivial⟩,trivial,sites⟩
  have chosen : R (plan B i).layout := ⟨⟨score,trivial⟩,Or.inr (Or.inr (Or.inr rfl))⟩
  have cyclic : R (plan B i).input.nextSite := ⟨role,trivial⟩
  have subdiv : R (plan B i).input.subdivisions := ⟨cyclic,newSites⟩
  refine ⟨vertices,residual,oldArc,role,subdiv,cyclic,⟨subdiv,trivial⟩,chosen,split,?_⟩
  intro c
  exact next (54+c.val) (by have := c.isLt; omega)

end CompressorRecords.ShrinkSlotCalendar

end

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
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotBoundary
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Control and header addresses protected during a shrinking slot window -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM BlockPlanner DescriptorSpace Schedule
open scoped Fin.CommRing

variable {w : ℕ} (A : Script) (L : DescriptorSpace.Layout) (base : Word w)
local notation "pt" => Workspace.ports (Schedule.arity A.catalog) base
local notation "pitchCell" => Fin.val (Schedule.Ports.directory pt-1)

variable {A L base} {t step role slotStart slotEnd copyStart score : ℕ}
variable (bound : Boundary A L base t step role slotStart slotEnd copyStart score)
local notation "old" => levelStart L (A.levelsPerBlock*t+step)
local notation "new" => levelStart L (A.levelsPerBlock*t+(step+1))
local notation "roots" => RootCell pitchCell old new score

include bound in
/-- Actual slot writes and canonical copies preserve every planner root
and the row-total cell. -/
theorem Boundary.untouched {x count : ℕ} (live : slotStart ≤ slotEnd)
    (written : (slotStart ≤ x ∧ x < slotEnd) ∨ (copyStart ≤ x ∧ x < copyStart+count)) :
    ¬ (roots x ∨ x=(pt).rows.val) := by
  have h₀ := bound.roleHigh
  have h₁ := bound.roleBefore
  have h₂ := bound.oldBefore
  have h₃ := bound.slotBefore
  have h₄ := bound.headerBefore
  have h₅ := bound.scoreBefore
  have hp := bound.pitchBefore
  have hr := bound.rowsBefore
  rintro ((p|o|n|s)|r) <;> omega

end CompressorRecords.ShrinkSlotCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the fixed shrinking block's live slot operands

The cyclic successor table follows the eight role words. The four
subdivision words follow the cyclic table. These expressions agree with the
allocation supplied to the native preparation and ordered-slot workers.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBlockInputs

open BurstRAM PhaseRecipe Compression SlotLevel ShrinkSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (F : DescriptorSpace.Shape) (i : Fin S.steps)
variable {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (origin slotArena : Expr) (pub : Fin 5 → Word w) (state : Word w) (m : Memory w)

local notation "ev" => Expr.eval pub state m
local notation "s" => levelShape (b := b i) X

/-- Every compiled slot head agrees with the native head used on the current selected branch. -/
theorem slotInputs_reads (role start : ℕ)
    (bases : ev (LevelFields.vertices i.val) = (Fintype.card X.Base : Word w))
    (lanes : ev (LevelFields.residualLanes i.val) = (2^g : ℕ))
    (oldArc : ev (SelectedPlan.roleBase (selectedInputs B F i origin)) = (role : Word w))
    (arena : ev slotArena = (start : Word w)) :
    SlotLevel.Recipe.Reads (slotInputs B F i origin slotArena) pub state m (Fintype.card X.Base) (2^g)
      (ShrinkOutput.heads s role start) := by
  have count : ev (newSites i) = (sites s : Word w) := by
    change ev (LevelFields.vertices i.val) * ((2^(Shrink.J (a i)) : ℕ) * ev (LevelFields.residualLanes i.val)) = _
    rw [bases,lanes,← Nat.cast_mul,← Nat.cast_mul]; rfl
  have cyclic : ev (slotArena.add (.lit 8)) = ((start+8 : ℕ) : Word w) := by
    change ev slotArena+8 = _; rw [arena,Nat.cast_add]; rfl
  have subdiv : ev ((slotArena.add (.lit 8)).add (newSites i)) = ((start+8+sites s : ℕ) : Word w) := by
    change ev (slotArena.add (.lit 8)) + ev (newSites i) = _
    rw [cyclic,count,← Nat.cast_add]
  refine ⟨bases,lanes,oldArc,arena,subdiv,cyclic,?_⟩
  change ev ((slotArena.add (.lit 8)).add (newSites i)) + 4 = ((start+8+sites s+4 : ℕ) : Word w)
  rw [subdiv]
  exact (Nat.cast_add (start+8+sites s) 4).symm

end CompressorRecords.ShrinkBlockInputs

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSourceGroups
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joining contiguous groups of online descriptor packets

Each group retains the actual execution on the raw memory, the event footprint and
clock bounds, and the recipe evaluation at the packet's live ordinal. Groups are
joined at the exact post-memory of their predecessors, shifting the ordinal by the
number of preceding visits.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SourceOnline

open BurstRAM BlockPlanner DescriptorSpace

variable {w : ℕ}

namespace Group

variable {A : Script} {L : Layout} {base : Word w} {cap ordinal total : ℕ}
variable {m : Memory w} {ps qs : List (Packet A w)}

theorem nil : Group A L base cap ordinal total m [] :=
  ⟨trivial,by simp,fun i => Fin.elim0 i⟩

theorem singleton (p : Packet A w) (hin : p.input=m) (run : p.stage.Runs p.input p.reports)
    (checked : Checked A L cap p) (prepared : Prepared A L base ordinal total p) :
    Group A L base cap ordinal total m [p] := by
  refine ⟨⟨hin,run,trivial⟩,by simpa using checked,?_⟩
  intro i
  fin_cases i
  simpa using prepared

end Group
end CompressorRecords.SourceOnline

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPacketGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

namespace SourceOnline.Group

open BlockPlanner DescriptorSpace

/-- Assemble a complete window from its actual runs. The certificate is
indexed by the label occurrence, so it can use that occurrence's physical
calendar ordinal directly. -/
theorem of_window_walk {J : Type*} {w : ℕ} {A : Script} {L : Layout} {base : Word w} {cap ordinal total : ℕ}
    {src : J → Memory w → List (Report w) → Prop} {stages : List J}
    (labels : Fin stages.length → Visit A w)
    {m : Memory w} {rs : List (Report w)} (walk : SourceWalk src stages m rs)
    (cert : ∀ i mem logs, src stages[i.val] mem logs →
      (labels i).Runs mem logs ∧ Checked A L cap ⟨labels i,mem,logs⟩ ∧
      Prepared A L base (ordinal+i.val) total ⟨labels i,mem,logs⟩) :
    ∃ ps : List (Packet A w), ps.map SourceWalk.Packet.stage = List.ofFn labels ∧
      ps.flatMap SourceWalk.Packet.reports = rs ∧ Group A L base cap ordinal total m ps := by
  induction walk generalizing ordinal with
  | done =>
    exact ⟨[],List.ofFn_zero.symm,rfl,nil⟩
  | @next j js m xs ys head _ ih =>
    rw [@List.ofFn_succ _ js.length labels]
    let first : Packet A w := ⟨labels 0,m,xs⟩
    obtain ⟨run,check,prepare⟩ := cert 0 m xs head
    have firstGroup : Group A L base cap ordinal total m [first] :=
      singleton first rfl run check (by simpa only [Fin.val_zero,Nat.add_zero] using prepare)
    have later (i : Fin js.length) mem logs (hs : src js[i.val] mem logs) :
        (labels i.succ).Runs mem logs ∧ Checked A L cap ⟨labels i.succ,mem,logs⟩ ∧
        Prepared A L base ((ordinal+1)+i.val) total ⟨labels i.succ,mem,logs⟩ := by
      rw [show (ordinal+1)+i.val = ordinal+i.succ.val by simp only [Fin.val_succ]; omega]
      exact cert i.succ mem logs hs
    obtain ⟨ps,stages,reports,group⟩ := ih (fun i ↦ labels i.succ) later
    refine ⟨first::ps, congrArg (labels 0 :: ·) stages, congrArg (xs ++ ·) reports, firstGroup.append ?_⟩
    simpa only [post,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil,first] using group

end SourceOnline.Group
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotGroupFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Memory outside the installed shrinking slot group

The selected construction writes in its slot workspace, then copies six
incidence columns to the next level. The same frame holds for the global
packet list whenever its concatenated worker reports are those two runs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM BlockPlanner DescriptorSpace SourceTransport Compression ShrinkSlots SlotLevel

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
variable (sel : X.ShrinkSelection B.shrink) (term : Word w) (stride role retained slotStart : ℕ)
variable (L : Layout) (level : Fin L.levels)
local notation "sh" => levelShape (b := ShrinkBlockInputs.b i) X
local notation "heads" => ShrinkOutput.heads sh role slotStart
local notation "slotEnd" => finish sh heads
local notation "count" => actualCount sh
local notation "copyBase" => incidenceStart L level

/-- Every cell outside both physical write intervals retains its value from
the input memory of the slot group. -/
theorem packet_group_frame_of_space {initial raw : Memory w} {r : Build.Construction w}
    (c : ShrinkOutput.Constructed X B.shrink (S.shrink i) sel term stride role retained initial raw r slotStart)
    (sp : Build.Space sh heads (ShrinkOutput.widthBase X term.val stride role retained) w)
    (room : endAddress L < 2^w) (capacity : count ≤ slotCapacity L)
    (apart : slotEnd ≤ copyBase ∨ copyBase+6*count ≤ targetsHead sh heads)
    (ps : List (SourceOnline.Packet (BlockProgram.script B) w)) :
    let Y := X.shrinkNext B.shrink (S.shrink i) sel
    let copies := CopyIncidence.reports Y (directory sh heads w) (packedIncidence L w level count)
      CopyIncidence.allColumns (after raw (eventLog r.all))
    ps.flatMap SourceWalk.Packet.reports = r.all++copies →
    ∀ x, (x < slotStart ∨ slotEnd ≤ x) → (x < copyBase ∨ copyBase+6*count ≤ x) →
      SourceOnline.post raw ps x = raw x := by
  intro Y copies reports x outsideSlot outsideCopy
  have walk := (c.sources_of_space X B.shrink (S.shrink i) sel term stride role retained slotStart sp
    (plan B i) L level room capacity apart).1
  rw [SourceOnline.post,reports]
  apply (walk.with_invariant (I := fun m ↦ m x = raw x) rfl ?_).2
  intro j mem logs hs input
  refine (after_outside mem hs.2.2 ?_).trans input
  rintro (slot | copy) <;> omega

end CompressorRecords.ShrinkSlotCalendar

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Checked online packets for a shrinking slot window

The twenty-two source scans retain their global catalog indices, public
banks, tapes and reports. Each report advances its cursor to the next
ordinal and all exclusive stops fit the allocated word. The fixed worker
instruction bound is 49 before adding the online dispatch overhead.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPackets

open BurstRAM BlockPlanner DescriptorSpace Schedule SlotLevel ShrinkSlots ShrinkSlotPlan.Scheduled
open scoped Fin.CommRing

variable {A : Script} (P : Plan) (W : Window A (order.map (Stage.visit P)))

variable {w : ℕ} (s : SlotLevel.Shape) (h : Heads) (chosen : Bool) (splitHead : ℕ) (dest : IncidenceDirectory w)

local notation "pkt" => packetVisit P W s h chosen splitHead dest

/-- The embedded catalog visit executes the original source program. -/
theorem runs (i : Fin order.length) (m : Memory w) (rs : List (Report w)) :
    (pkt i).Runs m rs ↔ Source P s h chosen splitHead dest order[i.val] m rs :=
  SourceOnline.Visit.ofWorker_runs _ _ (index_worker P W i) _ _ _ _ _ _ _

end CompressorRecords.ShrinkSlotPackets

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotGroupIndices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Calendar indices of the 22 selected shrinking slot passes -/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM BlockPlanner Compression ShrinkSlotPlan.Scheduled
variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
local notation "W" => window B i
local notation "groupW" => BlockGroups.shrink B i 8

theorem part_eight_before : (W).before.length = (groupW).before.length := by
  rw [BlockGroups.shrink_offset, show (8 : Fin 12).val = 8 from rfl]
  simp only [window,List.length_append,BlockGroups.parts,ShrinkBlockInputs.beforeSlices,
    BlockSlices.visits,space,origin,selected,List.take_succ_cons,List.take_zero,
    List.flatten_cons,List.flatten_nil,List.length_nil,Nat.add_zero]
  omega

/-- Embedding the repeated slot workers in the full block yields precisely
the eighth shrinking part's ordered catalog indices. -/
theorem part_eight_indices {w : ℕ} (s : SlotLevel.Shape) (h : SlotLevel.Heads)
    (side : Bool) (width : ℕ) (dest : IncidenceDirectory w) :
    (List.ofFn (ShrinkSlotPackets.packetVisit (plan B i) W s h side width dest)).map
      (fun v => v.phase) = (groupW).indices := by
  rw [List.map_ofFn,Window.indices]
  have len : order.length = ((BlockGroups.parts B i)[8]'(by rw [BlockGroups.parts_length]; decide)).length := by
    change order.length = (ShrinkBlockInputs.slots B (space B) i (origin B i)
      (BlockProgram.arena B i.val 3) (BlockProgram.arena B i.val 2)).length
    rw [ShrinkBlockInputs.slots_length]
    rfl
  rw [List.ofFn_congr len]
  congr 1
  funext n
  apply Fin.ext
  change (BlockProgram.script B).initial.length+((W).before.length+n.val) =
    (BlockProgram.script B).initial.length+((groupW).before.length+n.val)
  rw [part_eight_before]

end CompressorRecords.ShrinkSlotCalendar

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotLaunch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The runtime operand bank of a globally indexed shrinking slot visit -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSlotPackets

open BurstRAM BlockPlanner DescriptorSpace PhaseRecipe SourceTransport Schedule
open SlotLevel ShrinkSlotPlan.Scheduled
open scoped Fin.CommRing

variable {A : Script} {w : ℕ} (P : Plan) (W : Window A (order.map (Stage.visit P)))
variable {bases lanes : ℕ} {h : Heads} {chosen : Bool} {splitHead : ℕ} {dest : IncidenceDirectory w}
variable {pub : Fin 5 → Word w} {state : Word w} {m : Memory w}

theorem Values.transport {P : Plan} {data : ℕ → Prop} {m' : Memory w}
    (v : Values P bases lanes h chosen splitHead dest pub state m)
    (roots : Roots P data pub state m) (same : Agree data m m') :
    Values P bases lanes h chosen splitHead dest pub state m' := by
  have eq (e : Expr) (r : e.ReadsFrom data pub state m) : e.eval pub state m' = e.eval pub state m :=
    (e.eval_eq_of_reads r same).symm
  exact ⟨⟨(eq _ roots.bases).trans v.input.bases_eq,(eq _ roots.lanes).trans v.input.lanes_eq,
    (eq _ roots.oldArc).trans v.input.oldArc_eq,(eq _ roots.role).trans v.input.role_eq,
    (eq _ roots.subdivisions).trans v.input.subdivisions_eq,(eq _ roots.nextSite).trans v.input.nextSite_eq,
    (eq _ roots.scratch).trans v.input.scratch_eq⟩,(eq _ roots.chosen).trans v.layout,
    (eq _ roots.split).trans v.split,fun c ↦ (eq _ (roots.columns c)).trans (v.columns c)⟩

private theorem Frame.cast {u v : BlockPlanner.Visit} (eq : u=v) {data : ℕ → Prop} {stop : Word w}
    {bank : Fin v.worker.params → Word w} (frame : Frame v data pub state m stop bank) :
    Frame u data pub state m stop (bank ∘ Fin.cast (congrArg (fun e : BlockPlanner.Visit ↦ e.worker.params) eq)) := by
  subst v; exact frame

private theorem local_frame (j : Stage) {data : ℕ → Prop}
    (values : Values P bases lanes h chosen splitHead dest pub state m)
    (roots : Roots P data pub state m) :
    let s := P.template.shape bases lanes
    let bank := j.bank s h chosen splitHead dest
    Frame (j.visit P) data pub state m (j.limit s : Word w) (bank ∘ Fin.cast (j.params P)) := by
  intro s bank
  have words := j.words P values.input values.layout values.split values.columns (0 : Word w)
  simp only [ShrinkSlotPlan.words,List.cons.injEq,true_and] at words
  obtain ⟨first,limit,params⟩ := words
  have pd := params.trans (List.ofFn_congr (j.params P).symm bank)
  obtain ⟨ri,rs,rp⟩ := j.reads P roots
  exact ⟨first,limit,fun i ↦ congrFun (List.ofFn_injective pd) i,ri,rs,rp⟩

variable (L : DescriptorSpace.Layout) (base : Word w) (t : ℕ)
local notation "pt" => Workspace.ports (arity A.catalog) base
local notation "first" => (levelStart L (A.levelsPerBlock*t) : Word w)
local notation "region" => Window.operandRegion A L base

/-- The complete global recipe evaluates to this source visit's own bank.
The global worker occurrence fixes both the return clock and the register arity. -/
theorem evaluated (i : Fin order.length) (m : Memory w)
    (values : Values P bases lanes h chosen splitHead dest (pt).data first m)
    (roots : Roots P region (pt).data first m) :
    let s := P.template.shape bases lanes
    W.Evaluated L base (Fin.cast (List.length_map (f := Stage.visit P) (as := order)).symm i) t m (packetVisit P W s h chosen splitHead dest i) := by
  intro s
  let j := order[i.val]
  have f := (local_frame P j values roots).cast (index_visit P W i)
  exact ⟨rfl,f.initial,f.limit,f.param,f.initialReads,f.limitReads,f.paramReads⟩

end CompressorRecords.ShrinkSlotPackets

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

/-- The pitch belongs to the online operand region. Both header intervals
lie in the data suffix, as does the chosen score cell when its address is
at or above the first header. -/
theorem ShrinkSlotCalendar.rootCell_operandRegion (A : BlockPlanner.Script) (L : DescriptorSpace.Layout)
    (base : Word w) (old next score : ℕ) (scoreLow : DescriptorSpace.levelStart L 0 ≤ score) :
    ∀ x, ShrinkSlotCalendar.RootCell ((Workspace.ports (Schedule.arity A.catalog) base).directory-1).val
      (DescriptorSpace.levelStart L old) (DescriptorSpace.levelStart L next) score x →
      BlockPlanner.Window.operandRegion A L base x := by
  intro x hx
  rcases hx with pitch | ⟨lo,_⟩ | ⟨lo,_⟩ | rfl
  · exact Or.inr (Or.inl pitch)
  · exact Or.inr (Or.inr ((DescriptorSpace.levelStart_mono L (Nat.zero_le old)).trans lo))
  · exact Or.inr (Or.inr ((DescriptorSpace.levelStart_mono L (Nat.zero_le next)).trans lo))
  · exact Or.inr (Or.inr scoreLow)

namespace ShrinkSlotPlan.Scheduled

theorem Roots.transport {P : Plan} (roots : Roots P small pub state m)
    (same : Agree small m m') (widen : ∀ x, small x → data x) : Roots P data pub state m' := by
  have keep (e : Expr) (read : e.ReadsFrom small pub state m) : e.ReadsFrom data pub state m' :=
    e.reads_transport read same widen
  exact ⟨keep _ roots.bases,keep _ roots.lanes,keep _ roots.oldArc,keep _ roots.role,
    keep _ roots.subdivisions,keep _ roots.nextSite,keep _ roots.scratch,keep _ roots.chosen,
    keep _ roots.split,fun c ↦ keep _ (roots.columns c)⟩

end ShrinkSlotPlan.Scheduled
end CompressorRecords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotOnlineGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The selected shrinking slot group in the complete online script

Starting with the score and header words in the source memory, each
actual source visit preserves its planner's inputs. At that visit's
global calendar ordinal the recipe evaluates to its native worker bank,
including in every scheduler memory that agrees on the live data.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM BlockPlanner DescriptorSpace PhaseRecipe SourceTransport Schedule Compression
open ShrinkSlots SlotLevel ShrinkSlotPlan.Scheduled
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g))
local notation "b₀" => ShrinkBlockInputs.b i
variable (sel : X.ShrinkSelection B.shrink)
variable (term : Word w) (stride role retained slotStart : ℕ)
local notation "s" => levelShape (b := b₀) X
local notation "h" => ShrinkOutput.heads s role slotStart
local notation "end₀" => finish s h
local notation "width" => ShrinkOutput.widthBase X term.val stride role retained
local notation "side" => selectedLayout X B.shrink sel
local notation "A" => BlockProgram.script B
local notation "P" => plan B i
local notation "W" => window B i

variable (L : DescriptorSpace.Layout) (base : Word w) (t : ℕ) (level : Fin L.levels)
local notation "pt" => Workspace.ports (arity (Script.catalog A)) base
local notation "first" => Script.levelsPerBlock A*t
local notation "state" => (levelStart L first : Word w)
local notation "pub" => Schedule.Ports.data pt
local notation "H" => levelStart L 0
local notation "dst" => packedIncidence L w level (actualCount s)
local notation "copyBase" => incidenceStart L level
local notation "pitchCell" => Fin.val (Schedule.Ports.directory pt-1)
local notation "labels" => ShrinkSlotPackets.packetVisit P W s h side width dst

set_option maxHeartbeats 1400000 in
/-- The twenty-two global rows are checked and prepared at their exact
ordinals. Their choices and report memories are those of the physical
construction and its six canonical copies. -/
theorem packet_group {initial raw : Memory w} {r : Build.Construction w}
    (c : ShrinkOutput.Constructed X B.shrink (S.shrink i) sel term stride role retained initial raw r slotStart)
    (sp : Build.Space s h width w) (room : endAddress L < 2^w) (capacity : actualCount s ≤ slotCapacity L)
    (total : raw (pt).rows.val = (directoryRows L : Word w))
    (pitch : raw pitchCell = (levelWords L : Word w))
    (values : ShrinkSlotPackets.Values P (Fintype.card X.Base) (2^g) h side width dst pub state raw)
    (bound : Boundary A L base t i.val role slotStart end₀ copyBase
      ((SelectedPlan.layoutCell (selected B i)).eval pub state raw).val)
    (cap : ℕ) (capFits : SourceOnline.scanCap A 49 ≤ cap) :
    let Y := X.shrinkNext B.shrink (S.shrink i) sel
    let copies := CopyIncidence.reports Y (directory s h w) dst CopyIncidence.allColumns (after raw (eventLog r.all))
    let ordinal := (A).initial.length+t*(A).block.length+(W).before.length
    ∃ ps : List (SourceOnline.Packet A w),
      ps.map SourceWalk.Packet.stage = List.ofFn labels ∧ ps.flatMap SourceWalk.Packet.reports = r.all++copies ∧
      SourceOnline.Group A L base cap ordinal (directoryRows L) raw ps ∧
      (dst).Represents Y (SourceOnline.post raw ps) := by
  intro Y copies ordinal
  let score := ((SelectedPlan.layoutCell (selected B i)).eval pub state raw).val
  let root := RootCell pitchCell (levelStart L (first+i.val)) (levelStart L (first+(i.val+1))) score
  let stable := fun x ↦ root x ∨ x=(pt).rows.val
  have entry : LevelFields.Entry L first pub state raw := ⟨rfl,pitch⟩
  have roots : Roots P root pub state raw := plan_roots B i entry bound.oldFits bound.nextFits
  have apart := bound.slotBefore.trans ((Nat.le_add_right _ 66).trans bound.headerBefore)
  obtain ⟨walk,rep⟩ := c.sources_of_space X B.shrink (S.shrink i) sel term stride role retained slotStart sp P L level
    room capacity (Or.inl apart)
  have startLe : slotStart ≤ end₀ := by
    simp only [finish,widthHead,inHead,outHead,inverseBaseHead,stopAddress,shiftsHead,targetsHead,inverseHead,
      rowsHead,ShrinkOutput.heads]; omega
  have live := (walk.with_invariant (I := fun mem ↦ Agree stable raw mem) (fun _ _ ↦ rfl) (by
    intro j mem logs hs agree x hx
    apply (agree x hx).trans
    symm
    apply after_outside mem hs.2.2
    intro inside
    exact bound.untouched startLe inside hx)).1
  have cert (n : Fin order.length) (mem : Memory w) (logs : List (Report w))
      (hs : Source P s h side width dst order[n.val] mem logs)
      (access : LogAccess (fun x ↦ role≤x ∧ x<end₀)
        (fun x ↦ (slotStart≤x ∧ x<end₀) ∨ copyBase≤x ∧ x < copyBase+6*actualCount s) logs)
      (agree : Agree stable raw mem) :
      (labels n).Runs mem logs ∧ SourceOnline.Checked A L cap ⟨labels n,mem,logs⟩ ∧
        SourceOnline.Prepared A L base (ordinal+n.val) (directoryRows L) ⟨labels n,mem,logs⟩ := by
    have rootAgree : Agree root raw mem := fun x hx ↦ agree x (Or.inl hx)
    have input := values.transport roots rootAgree
    have used := roots.transport rootAgree (rootCell_operandRegion A L base _ _ score bound.scoreHigh)
    have ev := ShrinkSlotPackets.evaluated P W L base t n mem input used
    let pos := (W).position (Fin.cast (List.length_map (f := Stage.visit P) (as := order)).symm n)
    have size : (A).initial.length+t*(A).block.length+pos.val < directoryRows L := by
      have end_ := bound.blockRoom
      rw [Nat.succ_mul] at end_
      have indexBound := pos.isLt
      omega
    have sameOrdinal : ordinal+n.val = (A).initial.length+t*(A).block.length+pos.val := by
      change ((A).initial.length+t*(A).block.length+(W).before.length)+n.val =
        (A).initial.length+t*(A).block.length+((W).before.length+n.val)
      omega
    have count : mem (pt).rows.val = (directoryRows L : Word w) :=
      (agree _ (Or.inr rfl)).symm.trans total
    have strideWord : mem pitchCell = (levelWords L : Word w) :=
      (rootAgree _ (Or.inl rfl)).symm.trans pitch
    have checked : LogAccess (H≤·) (H≤·) logs :=
      LogAccess.mono access (fun _ hx ↦ bound.roleHigh.trans hx.1) (fun _ hx ↦ hx.elim
        (fun h₁ ↦ (bound.roleHigh.trans bound.roleBefore).trans h₁.1)
        (fun h₁ ↦ (((bound.roleHigh.trans bound.roleBefore).trans startLe).trans apart).trans h₁.1))
    refine ⟨(ShrinkSlotPackets.runs P W s h side width dst n mem logs).2 hs,
      ShrinkSlotPackets.checked_source P W s h side width dst n L cap sp capFits mem logs hs checked,?_⟩
    rw [sameOrdinal]
    exact (W).prepared L base bound.arity bound.baseValue bound.fits _ t ⟨labels n,mem,logs⟩ mem
      (fun _ _ ↦ rfl) count strideWord size ev
  obtain ⟨ps,stages,reports,group⟩ := SourceOnline.Group.of_window_walk labels live
    (fun n mem logs hs ↦ cert n mem logs hs.1.1 hs.1.2 hs.2)
  exact ⟨ps,stages,reports,group,by simpa only [SourceOnline.post,reports] using rep⟩

end CompressorRecords.ShrinkSlotCalendar

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPacketSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical address and calendar bounds for shrinking slot packets

At each repetition, the selected score and old role rows lie in table zero
and the complete slot construction fits in table three. Its exclusive end
precedes the next level header, whose incidence block receives the six copied
columns. The directory has room for every visit of the repeated block.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM BlockPlanner Compression DescriptorSpace Schedule ShrinkSlots
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (S.degreeExponent i.castSucc) (packingLaneBits (S.degreeExponent i.castSucc) g))
variable (base : Word w) (positions blocks t : ℕ)

local notation "prog" => BlockProgram.script B
local notation "arenaL" => BlockProgram.layout B base.val positions blocks

/-- The geometry of the actual compiled allocation proves every boundary
required to preserve the planner's roots throughout a slot window. -/
theorem physical_boundary (live : t < blocks) (sites : X.positions ≤ positions)
    (room : endAddress arenaL < 2^w) :
    let old := (prog).levelsPerBlock*t+i.val
    let next := (prog).levelsPerBlock*t+(i.val+1)
    let start := tableBase arenaL old (0 : Fin 6)
    let term := ShrinkInput.termHead (w := w) X start
    let stride := (10 : Word w)
    let role := SelectedArena.roleBase X term stride
    let score := SelectedArena.origin X term stride+2
    let s := levelShape (b := S.degreeExponent i.succ) X
    let slotStart := tableBase arenaL old (3 : Fin 6)
    let slotEnd := finish s (ShrinkOutput.heads s role slotStart)
    Boundary prog arenaL base t i.val role slotStart slotEnd (incidenceStart arenaL next) score := by
  intro old next start term stride role score s slotStart slotEnd
  have nextEq : old+1 = next := by dsimp only [old,next]; omega
  have nextLive : next < (arenaL).levels := by
    have h := Nat.mul_le_mul_left (S.steps+1) live
    rw [Nat.mul_succ] at h
    have hi := i.isLt
    change (S.steps+1)*t+(i.val+1) < 1+(S.steps+1)*blocks
    omega
  have arityEq : arity (prog).catalog = (arenaL).shape.arity := rfl
  have levelFit : levelStart arenaL 0 < 2^w :=
    (levelStart_mono arenaL (Nat.zero_le (arenaL).levels)).trans_lt room
  obtain ⟨rows,pitch⟩ := Window.lowCells (A := prog) arenaL base arityEq rfl levelFit
  have rowRoom : (prog).initial.length+(t+1)*(prog).block.length ≤ directoryRows arenaL := by
    rw [BlockProgram.directory_rows,(prog).calendar_total]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ live) _
  have slotPos : 0 < slotDegree S := (Nat.two_pow_pos _).trans_le (show 2^S.degreeExponent i.castSucc ≤ slotDegree S from
    (Finset.le_sup (f := fun j : Fin (S.steps+1) ↦ 2^S.degreeExponent j) (Finset.mem_univ i.castSucc)).trans
      (le_max_right ..))
  have fieldBound : ShrinkLevelSpace.tableFactor S ≤ BlockProgram.fieldCount B := by
    unfold BlockProgram.fieldCount; omega
  have size : X.positions*ShrinkLevelSpace.tableFactor S ≤ tableWords arenaL := by
    change _ ≤ positions*slotDegree S*BlockProgram.fieldCount B
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul sites (fieldBound.trans (Nat.le_mul_of_pos_left _ slotPos))
  have ends := ShrinkLevelSpace.packed_ends S i X start start start slotStart w
  have termBound : ShrinkInput.termEnd X start 10 ≤ start+X.positions*ShrinkLevelSpace.tableFactor S := ends.2.1
  have retainedBound : SelectedFinish.stop X term stride ≤ start+X.positions*ShrinkLevelSpace.tableFactor S := ends.2.2.1
  have slotBound : slotEnd ≤ slotStart+X.positions*ShrinkLevelSpace.tableFactor S := ends.2.2.2.2.2.2
  have slotBefore : slotEnd ≤ levelStart arenaL next :=
    slotBound.trans ((Nat.add_le_add_left size _).trans (nextEq ▸ tableEnd_le_nextLevel arenaL old (3 : Fin 6)))
  have header (n : ℕ) : incidenceStart arenaL n = levelStart arenaL n+66 := rfl
  have headerBeforeTable (n : ℕ) (u : Fin 6) : incidenceStart arenaL n ≤ tableBase arenaL n u :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have nextRoom : incidenceStart arenaL next < 2^w :=
    (headerBeforeTable next 0).trans_lt (((Nat.le_add_right _ _).trans
      ((tableEnd_le_nextLevel arenaL next (0 : Fin 6)).trans (levelStart_mono arenaL nextLive))).trans_lt room)
  have oldRoom : incidenceStart arenaL old < 2^w := by
    rw [header]
    have nextFits : levelStart arenaL next+66 < 2^w := (header next) ▸ nextRoom
    have h := levelStart_mono arenaL (show old ≤ next by omega)
    omega
  have startToSlot : start+tableWords arenaL ≤ slotStart :=
    tableEnd_le_tableBase arenaL old (show (0 : Fin 6) < 3 by decide)
  have slotStartFit : slotStart < 2^w := ((Nat.le_add_right _ _).trans
    ((tableEnd_le_nextLevel arenaL old (3 : Fin 6)).trans (levelStart_mono arenaL (by omega : old+1 ≤ (arenaL).levels)))).trans_lt room
  have tr : ShrinkInput.termEnd X start 10 < 2^w :=
    termBound.trans_lt (((Nat.add_le_add_left size start).trans startToSlot).trans_lt slotStartFit)
  let N := ShrinkTermSelection.bundles X*ShrinkTermSelection.ranks (S.degreeExponent i.castSucc)
  change ShrinkInput.stop X start+2*N+N*10 < 2^w at tr
  have termAt : term.val = ShrinkInput.stop X start+2*N := Nat.mod_eq_of_lt (by omega)
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ShrinkInput.range_bounds X start
  have headLow : levelStart arenaL 0 ≤ start := (levelStart_mono arenaL (Nat.zero_le old)).trans
    ((Nat.le_add_right _ _).trans (headerBeforeTable old 0))
  have scoreLow : levelStart arenaL 0 ≤ score := by
    dsimp only [score,SelectedArena.origin]
    omega
  have scoreRole : score < role := by
    dsimp only [score,role,SelectedArena.roleBase,SelectedArena.placementBase]; omega
  have roleEnd : role ≤ SelectedFinish.stop X term stride := by
    unfold SelectedFinish.stop SelectedFinish.rowStart SelectedFinish.countStart SelectedArena.endAddr; omega
  have roleBefore : role ≤ slotStart :=
    roleEnd.trans (retainedBound.trans ((Nat.add_le_add_left size start).trans startToSlot))
  exact ⟨arityEq,rfl,levelFit,rowRoom,rows,pitch,scoreLow.trans scoreRole.le,roleBefore,
    (header old) ▸ headerBeforeTable old 3,slotBefore,(header next).ge,scoreLow,scoreRole.trans_le roleBefore,
    (header old) ▸ oldRoom.le,(header next) ▸ nextRoom.le⟩

end CompressorRecords.ShrinkSlotCalendar

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSurvivingPass
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native scans of surviving wire subdivisions

Each role has a rectangular pass indexed by the dense motif and the subdivision.
A call writes the cells of one subdivision, including shared fields of its row.
Shared cells receive the same value on every write. The terminal memory therefore
contains every slice of every motif, even for widths smaller than the number of
subdivisions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep.SurvivingPass

open BurstRAM Allocation

variable {w : ℕ} {C : Type*}

variable {n A : ℕ}

variable {E : Fin 4 → Type*}

variable {T : Allocation w n A} {width : Id n → ℕ} {P : ∀ t, Program w (E t)}
variable {fuel : Fin 4 → ℕ} {site : Fin 4 → Report w → Prop} {ts : List (Fin 4)}
variable {m out : Memory w} {batches : List (List (Report w))}

theorem Roles.frame (h : Roles T width P fuel site ts m out batches) {x : ℕ}
    (outside : ∀ t ∈ ts, ∀ i, (T.row (i,t)).Outside x) : out x = m x := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    exact (ih fun _ ht => outside _ (List.mem_cons_of_mem _ ht)).trans (head.frame x (outside _ List.mem_cons_self))

end CompressorRecords.ShrinkSliceSweep.SurvivingPass

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotReference
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical entry values of the selected slot calendar

The planner reads the old level's header and its computed score bit, the two
separate width and slot table heads, and the next level's six canonical
incidence heads. The address of the score is inside the selected prefix.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM Compression DescriptorSpace PhaseRecipe ShrinkBlockInputs
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w)
variable (start : ℕ) (L : Layout) (first : ℕ) (pub : Fin 5 → Word w) (st : Word w)
variable (m : Memory w)

local notation "ev" => Expr.eval pub st m
local notation "old" => levelStart L (first + i.val)
local notation "new" => levelStart L (first + (i.val + 1))
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "step" => (10 : Word w)
local notation "score" => SelectedArena.origin X (ShrinkInput.termHead (w := w) X start) step + 2
local notation "role" => SelectedArena.roleBase X (ShrinkInput.termHead (w := w) X start) step
local notation "sh" => ShrinkSlots.levelShape (b := b i) X

/-- The layout cell read by the online planner has its natural address in the
input arena and strictly precedes the selected role columns. -/
theorem reference_heads (header : ShrinkHeaderReads.Header i X T start L first m)
    (entry : LevelFields.Entry L first pub st m) (termRoom : ShrinkInput.termEnd X start 10 < 2 ^ w)
    (room : SelectedFinish.stop X term step ≤ 2 ^ w) :
    ev (plan B i).input.oldArc = (role : Word w) ∧
      (ev (SelectedPlan.layoutCell (selected B i))).val = score ∧
      start ≤ score ∧ score < role := by
  have width : 10 < 2 ^ w := by have := header.room; omega
  have read := (SelectedTailPackets.header_values B i X T start pub st m header entry termRoom
    width (fun _ => True) trivial (fun _ _ => trivial)).1
  have roles := SelectedPlan.roles_head _ X _ T term pub st m read
  have scored := SelectedPlan.score_head _ X _ T term pub st m read
  have endScore := (ShrinkOutput.old_bounds i X term step).2.2
  have hword : score < 2 ^ w := endScore.trans_le room
  have cell : (ev (SelectedPlan.layoutCell (selected B i))).val = score := by
    change (ev (SelectedPlan.scoreBase (selected B i)) + 2).val = _
    rw [scored,← (Nat.cast_ofNat (R := Word w) (n := 2)),← Nat.cast_add,
      Fin.val_natCast]
    exact Nat.mod_eq_of_lt hword
  have le := ScorePackets.start_le_term i X start termRoom
  refine ⟨roles,cell,?_,?_⟩
  · unfold SelectedArena.origin; omega
  · unfold SelectedArena.roleBase SelectedArena.placementBase; omega

/-- The shared values needed for all twenty-two native packets, in their reference
memory. The slot and width tables have the addresses published for this level. -/
theorem values (sel : SelectedScore.Selection B X) (width slots : ℕ) (dest : IncidenceDirectory w)
    (header : ShrinkHeaderReads.Header i X T start L first m)
    (entry : LevelFields.Entry L first pub st m) (termRoom : ShrinkInput.termEnd X start 10 < 2 ^ w)
    (room : SelectedFinish.stop X term step ≤ 2 ^ w)
    (chosen : m score = ((SelectedFinish.chosen B X sel).toNat : Word w))
    (widthCell : m (old + 62) = (width : Word w)) (slotCell : m (old + 63) = (slots : Word w))
    (destCells : ∀ c : Fin 6, m (new + (54 + c.val)) = dest.column c)
    (oldRoom : old + 66 ≤ 2 ^ w) (newRoom : new + 66 ≤ 2 ^ w) :
    ShrinkSlotPackets.Values (plan B i) (Fintype.card X.Base) (2 ^ g)
      (ShrinkOutput.heads sh role slots) (SelectedFinish.chosen B X sel) width dest pub st m := by
  have r := header.reads B entry
  obtain ⟨roleAt,layoutAt,_,_⟩ :=
    reference_heads B i X T start L first pub st m header entry termRoom room
  have slotHead : ev (BlockProgram.arena B i.val 3) = (slots : Word w) :=
    (LevelFields.eval_scalar entry i.val 63 (by omega)).trans slotCell
  refine ⟨slotInputs_reads B (space B) i X (origin B i) (BlockProgram.arena B i.val 3)
    pub st m role slots r.vertices r.residual roleAt slotHead,?_,?_,?_⟩
  · change m (ev (SelectedPlan.layoutCell (selected B i))).val = _
    rw [layoutAt]; exact chosen
  · exact (LevelFields.eval_scalar entry i.val 62 (by omega)).trans widthCell
  · intro c
    exact (LevelFields.eval_scalar entry (i.val + 1) (54 + c.val) (by have := c.isLt; omega)).trans
      (destCells c)

/-- Both saved pointer banks determine the two arena heads and the packed
destination columns. `HeadBank.ofNative` supplies these banks at publication. -/
theorem values_of_headBanks (sel : SelectedScore.Selection B X)
    (current next : Fin L.levels) (atCurrent : current.val = first + i.val)
    (atNext : next.val = first + (i.val + 1)) (oldRows : ℕ)
    (scalars : L.shape.scalarFields = 54) (tables : L.shape.tables = 6)
    (fit : endAddress L < 2 ^ w)
    (header : ShrinkHeaderReads.Header i X T start L first m)
    (entry : LevelFields.Entry L first pub st m)
    (termRoom : ShrinkInput.termEnd X start 10 < 2 ^ w)
    (room : SelectedFinish.stop X term step ≤ 2 ^ w)
    (chosen : m score = ((SelectedFinish.chosen B X sel).toNat : Word w))
    (currentHeads : PortRefresh.TraversalHeaders.HeadBank L current oldRows m)
    (nextHeads : PortRefresh.TraversalHeaders.HeadBank L next (ShrinkSlots.actualCount sh) m) :
    let width := arrayBase L current + 2 * tableWords L
    let slots := arrayBase L current + 3 * tableWords L
    let dest := packedIncidence L w next (ShrinkSlots.actualCount sh)
    ShrinkSlotPackets.Values (plan B i) (Fintype.card X.Base) (2 ^ g)
      (ShrinkOutput.heads sh role slots) (SelectedFinish.chosen B X sel) width dest pub st m := by
  intro width slots dest
  have extent (j : Fin L.levels) : levelStart L j + 66 < 2 ^ w := by
    apply lt_of_le_of_lt _ (level_room L fit j)
    have h : 66 ≤ levelWords L := by unfold levelWords levelHeaderWords; omega
    change levelsBase L + j.val * levelWords L + 66 ≤ levelsBase L + (j.val + 1) * levelWords L
    rw [Nat.succ_mul]; omega
  have oldFit := extent current
  have newFit := extent next
  rw [atCurrent] at oldFit; rw [atNext] at newFit
  apply values B i X T start L first pub st m sel width slots dest header entry termRoom room
    chosen _ _ _ oldFit.le newFit.le
  · let col : Fin L.shape.tables := ⟨2,by omega⟩
    have h := currentHeads.tables col
    change m (levelStart L current + L.shape.scalarFields + 6 + 2) =
      ((arrayBase L current + 2 * tableWords L : ℕ) : Word w) at h
    simpa only [scalars,atCurrent,Nat.add_assoc,width,slots] using h
  · let col : Fin L.shape.tables := ⟨3,by omega⟩
    have h := currentHeads.tables col
    change m (levelStart L current + L.shape.scalarFields + 6 + 3) =
      ((arrayBase L current + 3 * tableWords L : ℕ) : Word w) at h
    simpa only [scalars,atCurrent,Nat.add_assoc,width,slots] using h
  · intro c
    have h := nextHeads.incidence c
    rw [show dest = packedIncidence L w next (ShrinkSlots.actualCount sh) from rfl,packed_column]
    simpa only [incidenceHead,scalars,atNext,Nat.add_assoc] using h

section Widths

open ShrinkSliceSweep

variable (sel : SelectedScore.Selection B X)
variable {δ : ℝ} (ready : ShrinkMotif.Ready (2 ^ (a i)) (Shrink.colors (a i)) (2 ^ (b i)) δ)
variable (abs : Word w)
variable (I : ShrinkABSliceRecipe.Inputs) (ref : Memory w) (ab width slots cap : ℕ)
variable (r : ShrinkOutput.TablesRun w)
local notation "alloc" =>
  ShrinkOutput.splitBank (b := b i) X B.shrink sel term (Fin.val (10 : Word w)) role width
local notation "post" => r.remainder.postWidths

/-- Exact reference-memory frame from the beginning of the AB calendar up to
the first native slot packet. It applies to the selected bit and to both headers. -/
theorem before_slots_frame
    (run : ShrinkOutput.CompleteTables B i X ready sel term step abs start
      I pub st ref ab width slots cap m r)
    (fits : (alloc).Fits) {x : ℕ}
    (outsideAB : x < ab ∨ ab + (ShrinkInput.plan X start).B *
      IndexedStarts.capacity (ShrinkBundlePlan.thickCount (a i)) (ShrinkBundlePlan.cap (a i)) ≤ x)
    (outsideSupply : x < (alloc).widthBase ∨ (alloc).last ≤ x) : post x = m x := by
  have frame := run.remainder.sweep.frame
    (fun t _ j => (alloc).rowOutside fits (j,t) x outsideSupply)
  exact frame.trans (run.abFrame x outsideAB)

/-- Recover the chosen bit in the precise post-width memory passed to the
slot program, from the resident chosen readback preceding both slice passes. -/
theorem post_width_chosen
    (resident : ShrinkOutput.Resident B i X sel term step abs T start width m)
    (run : ShrinkOutput.CompleteTables B i X ready sel term step abs start
      I pub st ref ab width slots cap m r)
    (fits : (alloc).Fits) (early : SelectedFinish.stop X term step ≤ ab)
    (widthAfter : SelectedFinish.stop X term step ≤ width) :
    post score = ((SelectedFinish.chosen B X sel).toNat : Word w) := by
  have low := (ShrinkOutput.old_bounds i X term step).2.2
  have wa : width ≤ (alloc).widthBase := ShrinkOutput.retained_room X term (step).val role width
  exact (before_slots_frame B i X start pub st m sel ready abs I ref ab width slots cap r
    run fits (.inl (low.trans_le early)) (.inl (low.trans_le (widthAfter.trans wa)))).trans
      resident.chosen

/-- Read the actual slot operands in the memory reached by the AB calendar and
the four role sweeps. The bound on the number of table words is the uniform
per-position bound from the block layout. -/
theorem values_at_slots_framed
    (current next : Fin L.levels) (atCurrent : current.val = first + i.val)
    (atNext : next.val = first + (i.val + 1)) (oldRows : ℕ)
    (scalars : L.shape.scalarFields = 54) (tables : L.shape.tables = 6)
    (head : start = arrayBase L current) (firstTable : ab = start + tableWords L)
    (widthTable : width = start + 2 * tableWords L)
    (slotTable : slots = start + 3 * tableWords L)
    (size : X.positions * ShrinkLevelSpace.tableFactor S ≤ tableWords L)
    (fit : endAddress L < 2 ^ w) (pitch : (pub 1 - 1).val < start)
    (header : ShrinkHeaderReads.Header i X T start L first m)
    (entry : LevelFields.Entry L first pub st m)
    (currentHeads : PortRefresh.TraversalHeaders.HeadBank L current oldRows m)
    (nextHeads : PortRefresh.TraversalHeaders.HeadBank L next (ShrinkSlots.actualCount sh) m)
    (resident : ShrinkOutput.Resident B i X sel term step abs T start width m)
    (run : ShrinkOutput.CompleteTables B i X ready sel term step abs start
      I pub st ref ab width slots cap m r) :
    ShrinkSlotPackets.Values (plan B i) (Fintype.card X.Base) (2 ^ g)
      (ShrinkOutput.heads sh role slots) (SelectedFinish.chosen B X sel) width
      (packedIncidence L w next (ShrinkSlots.actualCount sh)) pub st post ∧
      (∀ x < start, post x = m x) ∧ (∀ x, new ≤ x → post x = m x) := by
  have ends := ShrinkLevelSpace.packed_ends S i X start ab width slots w
  have nextRoom : new < 2 ^ w :=
    (levelStart_mono L (atNext ▸ next.isLt.le)).trans_lt fit
  have afterTable : width + tableWords L ≤ new := by
    let col : Fin L.shape.tables := ⟨2, by omega⟩
    have h := tableEnd_le_nextLevel L current col
    change arrayBase L current + 2 * tableWords L + tableWords L ≤
      levelStart L (current.val + 1) at h
    rw [← head, ← widthTable, atCurrent, Nat.add_assoc] at h
    exact h
  have abBound := ends.2.2.2.2.1
  have keep : SelectedFinish.stop X term step ≤ ab :=
    ends.2.2.1.trans (firstTable ▸ Nat.add_le_add_left size _)
  have tr : ShrinkInput.termEnd X start 10 < 2 ^ w :=
    ends.2.1.trans_lt (by omega)
  have wa := ShrinkOutput.width_at_eq i X term step width (by omega)
  have last : (alloc).last ≤ new := by
    change ShrinkOutput.slotsBase X
      (ShrinkOutput.widthBase X (term).val (step).val role width) sh ≤ _
    rw [wa]
    exact ends.2.2.2.2.2.1.trans ((Nat.add_le_add_left size _).trans afterTable)
  have small : 10 < 2 ^ w := by have := header.room; omega
  have fits : (alloc).Fits :=
    ⟨(Nat.mod_eq_of_lt small).ge, le_max_left .., ready.count_pos, last.trans_lt nextRoom,
      by omega⟩
  have abLast : ab + (ShrinkInput.plan X start).B *
      IndexedStarts.capacity (ShrinkBundlePlan.thickCount (a i)) (ShrinkBundlePlan.cap (a i))
      ≤ new := by
    apply abBound.trans
    omega
  have left (x : ℕ) (hx : x < start) : post x = m x := by
    apply before_slots_frame B i X start pub st m sel ready abs I ref ab width slots cap r run fits
    · exact .inl (by omega)
    · apply Or.inl
      change x < ShrinkOutput.widthBase X (term).val (step).val role width
      rw [wa]; omega
  have right (x : ℕ) (hx : new ≤ x) : post x = m x :=
    before_slots_frame B i X start pub st m sel ready abs I ref ab width slots cap r
      run fits (.inr (abLast.trans hx)) (.inr (last.trans hx))
  have oldSpan : levelStart L current + levelHeaderWords L ≤ start := by
    rw [head]; exact Nat.le_add_right ..
  have hLen : levelHeaderWords L = 66 := by simp [levelHeaderWords, scalars, tables]
  have oldBefore : old + 60 < start := by rw [atCurrent, hLen] at oldSpan; omega
  have postHeader := header.keep_below oldBefore left
  have postEntry : LevelFields.Entry L first pub st post :=
    ⟨entry.pointer, (left _ pitch).trans entry.pitch⟩
  have postOld := currentHeads.keep (fun n hn => left _ (by omega))
  have postNext := nextHeads.keep (fun n _ => right _ (by rw [atNext]; omega))
  have chosen := post_width_chosen B i X T start pub st m sel ready abs I ref ab width slots cap r
    resident run fits keep (by omega)
  have h := values_of_headBanks B i X T start L first pub st post sel current next atCurrent
    atNext oldRows scalars tables fit postHeader postEntry tr (by omega) chosen postOld postNext
  refine ⟨?_, left, right⟩
  simpa only [slotTable, widthTable, head] using h

end Widths

end CompressorRecords.ShrinkSlotCalendar

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSlotPhysicalGroup
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Executing the slot group of an allocated shrinking block

The preceding width reports fix the input memory for these 22 packets.
The selected score, level headers and published column addresses determine
each launch. The six final copies populate the next level's incidence rows.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkSlotCalendar

open BurstRAM BlockPlanner Compression DescriptorSpace PhaseRecipe Schedule ShrinkBlockInputs
open ShrinkSlots SlotLevel
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (base : Word w) (positions blocks t : ℕ)
local notation "A" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog A)) base
local notation "pub" => Schedule.Ports.data pt
local notation "first" => Script.levelsPerBlock A*t
local notation "old" => first+i.val
local notation "next" => first+(i.val+1)
local notation "st" => (levelStart L first : Word w)
local notation "head" => (fun j : Fin 6 => tableBase L old j)
local notation "term" => ShrinkInput.termHead (w := w) X (head 0)
local notation "step" => (10 : Word w)
local notation "role" => SelectedArena.roleBase X term step
local notation "s" => levelShape (b := b i) X
local notation "h" => ShrinkOutput.heads s role (head 3)
local notation "dst" => packedIncidence L w next (actualCount s)
local notation "W" => BlockGroups.shrink B i 8

set_option maxHeartbeats 1500000 in
/-- The selected slots and canonical copies occupy the actual eighth
shrinking part. The reports agree with the output of the preceding
construction, including its post-width memory. -/
theorem physical_group_oai (T : IncidenceDirectory w) (sel : SelectedScore.Selection B X)
    (abs : Word w) (I : ShrinkABSliceRecipe.Inputs) (ref m : Memory w) (fuel : ℕ) (r : ShrinkOutput.TablesRun w)
    (live : t < blocks) (sitesFit : X.positions ≤ positions) (room : endAddress L < 2^w)
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (pitch : m ((pt).directory-1).val = (levelWords L : Word w))
    (header : ShrinkHeaderReads.Header i X T (head 0) L first m) (oldRows : ℕ)
    (currentHeads : PortRefresh.TraversalHeaders.HeadBank L old oldRows m)
    (nextHeads : PortRefresh.TraversalHeaders.HeadBank L next (actualCount s) m)
    (resident : ShrinkOutput.Resident B i X sel term step abs T (head 0) (head 2) m)
    (run : ShrinkOutput.CompleteTables B i X (S.shrink i) sel term step abs (head 0)
      I pub st ref (head 1) (head 2) (head 3) fuel m r)
    (cap : ℕ) (clock : SourceOnline.scanCap A 49 ≤ cap) :
    let Y := X.shrinkNext B.shrink (S.shrink i) sel
    let raw := r.remainder.postWidths
    let native := r.remainder.slots
    let copies := CopyIncidence.reports Y (directory s h w) dst CopyIncidence.allColumns
      (after raw (eventLog native.all))
    ∃ ps : List (SourceOnline.Packet A w),
      SourceOnline.Group A L base cap ((A).initial.length+t*(A).block.length+(W).before.length)
        (directoryRows L) raw ps ∧
      ps.map (fun p => p.stage.phase) = (W).indices ∧
      ps.flatMap SourceWalk.Packet.reports = native.all++copies ∧
      (dst).Represents Y (SourceOnline.post raw ps) ∧
      ∀ x, (x < head 3 ∨ finish s h ≤ x) →
        (x < incidenceStart L next ∨ incidenceStart L next+6*actualCount s ≤ x) →
        SourceOnline.post raw ps x = raw x := by
  intro Y raw native copies
  have currentLive : old < (L).levels := by
    have many := Nat.mul_le_mul_left (S.steps+1) live
    rw [Nat.mul_succ] at many
    have hi := i.isLt
    change (S.steps+1)*t+i.val < 1+(S.steps+1)*blocks
    omega
  have nextLive : next < (L).levels := by
    have many := Nat.mul_le_mul_left (S.steps+1) live
    rw [Nat.mul_succ] at many
    have hi := i.isLt
    change (S.steps+1)*t+(i.val+1) < 1+(S.steps+1)*blocks
    omega
  let cur : Fin (L).levels := ⟨old,currentLive⟩
  let nxt : Fin (L).levels := ⟨next,nextLive⟩
  have geometry : Boundary A L base t i.val role (head 3) (finish s h) (incidenceStart L next)
      (SelectedArena.origin X term step+2) := physical_boundary B i X base positions blocks t live sitesFit room
  obtain ⟨sp,count,_,width⟩ := physical_space B i X base.val positions blocks cur rfl sitesFit room
  have size : X.positions*ShrinkLevelSpace.tableFactor S ≤ tableWords L := by
    change _ ≤ positions*(L).shape.slots*(L).shape.fields
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul sitesFit (BlockProgram.field_rates B base.val positions blocks).1
  have bank0 : head 0 = arrayBase L old := by
    change arrayBase L old+0*tableWords L = _
    rw [Nat.zero_mul,Nat.add_zero]
  have bank1 : head 1 = head 0+tableWords L := by
    change arrayBase L old+1*tableWords L = head 0+tableWords L
    rw [bank0,one_mul]
  have bank2 : head 2 = head 0+2*tableWords L := by rw [bank0]; rfl
  have bank3 : head 3 = head 0+3*tableWords L := by rw [bank0]; rfl
  have headerLow : levelStart L old+66 ≤ head 0 := by rw [bank0]; exact Nat.le_add_right ..
  have dataLow := (levelStart_mono L (Nat.zero_le old)).trans ((Nat.le_add_right _ 66).trans headerLow)
  have lowPitch := geometry.pitchBefore.trans_le dataLow
  have lowRows := geometry.rowsBefore.trans_le dataLow
  have entry : LevelFields.Entry L first pub st m := ⟨rfl,pitch⟩
  obtain ⟨values,low,_⟩ := values_at_slots_framed B i X T (head 0) L first pub st m sel (S.shrink i)
    abs I ref (head 1) (head 2) (head 3) fuel r cur nxt rfl rfl oldRows rfl rfl bank0 bank1 bank2
    bank3 size room lowPitch header entry currentHeads nextHeads resident run
  have ends := ShrinkLevelSpace.packed_ends S i X (head 0) (head 1) (head 2) (head 3) w
  have limit := tableStop_lt L cur (0 : Fin 6) size room
  have postHeader := header.keep_below (by omega : levelStart L old+60 < head 0) low
  have postPitch := (low _ lowPitch).trans pitch
  have postEntry : LevelFields.Entry L first pub st raw := ⟨rfl,postPitch⟩
  have score := (reference_heads B i X T (head 0) L first pub st raw postHeader postEntry
    (ends.2.1.trans_lt limit) (ends.2.2.1.trans limit.le)).2.1
  rw [← score] at geometry
  change Build.Space s h (head 2) w at sp
  change ShrinkOutput.widthBase X (term).val (step).val role (head 2) = head 2 at width
  rw [← width] at sp values
  obtain ⟨ps,labels,reports,group,rep⟩ := packet_group B i X sel term (step).val role (head 2)
    (head 3) L base t nxt run.remainder.construction sp room count ((low _ lowRows).trans rows)
    postPitch values geometry cap clock
  rw [part_eight_before] at group
  refine ⟨ps,group,?_,reports,rep,?_⟩
  · have phases := congrArg (List.map (fun (v : SourceOnline.Visit A w) => v.phase)) labels
    simpa only [List.map_map,Function.comp_def] using phases.trans (part_eight_indices B i _ _ _ _ _)
  · apply packet_group_frame_of_space B i X sel term (step).val role (head 2) (head 3) L nxt
      run.remainder.construction sp room count _ ps reports
    exact .inl (geometry.slotBefore.trans ((Nat.le_add_right _ 66).trans geometry.headerBefore))

end CompressorRecords.ShrinkSlotCalendar

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotCalendar.physical_group_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkSlotCalendar.physical_group_oai.{u_1}
