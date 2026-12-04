-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledFinish.Finish.advance
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T20:19:37.700534+00:00
-- url     : https://prove2.me/submissions/f908d17f-7cfb-4e90-8355-eeceb6d9fe16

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
import Mathlib.Data.Nat.Choose.Bounds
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
import Definitions.hex_f4.hex_e9.Def_OAIQ684E025
import Theorems.hex_8b.hex_83.Thm_OAI_Computability_VPVNP_PairSimulation_ShrinkResidentHeaders_Words_of_tail

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordIncidenceLayout
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared incidence columns between compressor levels

The same slot numbering serves cursor, shrink and refresh states. This module records the
three actual columns independently of the three base columns. A packed six-column layout
assigns each cell a distinct address for the entire state, including at every parallel slot.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.IncidenceDirectory

open BurstRAM Compression CursorRAM

variable {w a l : ℕ}

theorem Represents.actual {T : IncidenceDirectory w} {X : State a l} {m : Memory w}
    (h : T.Represents X m) : T.ActualColumns X m := ⟨h.actualOut,h.actualIn,h.width⟩

end CompressorRecords.IncidenceDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleKeyTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Materializing keys for every thick-wire and motif bundle

The preimage table has two consecutive sets of bundle rows. Each set has
a fixed number of live entries per row. The key table uses the same stride
as the ID table, so the rank scan reads its row and offset directly.
Successive runs of the three-probe worker share their external memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleKeys

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression

variable {w : ℕ}

/-- In each bundle, the thick-wire row and the motif row account for every
color-mask and slot-label combination exactly once. -/
theorem bundle_row_lengths_add {d c : ℕ} (hc : 2 ≤ c) :
    2 ^ c * d / 4 + PackingData.pieceCount d c = 2 ^ c * d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  have h : 2 ^ (2 + k) * d = 4 * (2 ^ k * d) := by rw [pow_add]; ring
  simp only [PackingData.pieceCount, h]
  omega

/-- Both gather scans together read exactly the old physical arc count. -/
theorem bundle_rows_total (n a g : ℕ) :
    numBundles n a g * (2 ^ Shrink.colors a * 2 ^ a / 4) +
        numBundles n a g * PackingData.pieceCount (2 ^ a) (Shrink.colors a) =
      (n * 2 ^ (packingLaneBits a g)) * 2 ^ a := by
  have hc : 2 ≤ Shrink.colors a := by
    have hp := Nat.two_pow_pos a
    unfold Shrink.colors
    omega
  rw [← Nat.mul_add, bundle_row_lengths_add hc]
  simp only [numBundles, packingLaneBits, Shrink.J, Shrink.colors, pow_add]
  ring

namespace KeyTable

variable (t : KeyTable w)

theorem size_le_stride (reg : t.Layout) (b : ℕ) : t.rowSize b ≤ t.stride := by
  unfold rowSize
  split <;> first | exact reg.thickFits | exact reg.motifFits

private theorem rowBounds (reg : t.Layout) (b : ℕ) (hb : b < 2 * t.bundles) :
    t.idStart b + t.rowSize b ≤ t.idStart (2 * t.bundles) ∧
    t.outStart b + t.rowSize b ≤ t.outStart (2 * t.bundles) := by
  have h := Nat.mul_le_mul_right t.stride (Nat.succ_le_of_lt hb)
  rw [Nat.succ_mul] at h
  have hs := t.size_le_stride reg b
  dsimp [idStart, outStart]
  omega

theorem Completed.outside {initial final : Memory w} {k : ℕ}
    (done : t.Completed initial final k) (reg : t.Layout) (hk : k ≤ 2 * t.bundles)
    (addr : ℕ) (h : addr < t.outputBase.val ∨ t.outStart (2 * t.bundles) ≤ addr) :
    final addr = initial addr := by
  apply done.frame
  intro b hb
  have ob := (t.rowBounds reg b (hb.trans_le hk)).2
  have os : t.outputBase.val ≤ t.outStart b := Nat.le_add_right ..
  omega

end KeyTable

end CompressorRecords.BundleKeys

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleFixedGather
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A fixed-bank worker for gathering the complete pair of bundle key tables

The cursor visits a packed port's thick-wire entries followed by its motif
entries. The physical rectangular arrays keep all thick rows first and all
motif rows second. Integer division and a single bit computed from the
within-port position give the correct physical row without changing the
public parameter bank between calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM
open ShrinkRAM (div mod)

variable {w : ℕ}

theorem native (p : Fin 7 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 29 (M.program.start i) m [] = some ⟨events p m i,some (i+1)⟩ := by
  change execute ((template visit 0).instantiate w p).program (1+visit.length) ⟨_,i,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template,run_eq_trace]
  rfl

theorem after_events (p : Fin 7 → Word w) (m : Memory w) (i : Word w) :
    after m (events p m i) =
      writeMemory m (p 6+offset p i) (m (p 5 + m (p 4+offset p i).val).val) := rfl

theorem work (p : Fin 7 → Word w) (m : Memory w) (i : Word w) :
    (events p m i).length = 28 ∧ countProbes (events p m i) = 3 := ⟨rfl,rfl⟩

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleFixedGatherScan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A complete fixed-program scan of the two bundle key tables

A cursor visits the live positions of the uniform-stride rectangle. At each
position the program reads the stored arc ID, follows it to the original key,
and writes the key at the same physical slot in the output. The slot embedding
determines every live address and lets the frame include all padding.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM

variable {w N S A : ℕ}

private theorem filled_step {p : Fin 7 → Word w} {initial m : Memory w} {slot : Fin N ↪ Fin S}
    (reg : ScanLayout p S A) (decode : ∀ j : Fin N, (offset p (word j.val)).val = (slot j).val)
    (legal : ∀ j : Fin N, (initial ((p 4).val + (slot j).val)).val < A)
    {k : ℕ} (hk : k < N) (prior : Filled p initial m slot k) :
    Filled p initial (after m (events p m (word k))) slot (k+1) := by
  let j : Fin N := ⟨k,hk⟩
  let off := offset p (word k)
  have hOff : off.val = (slot j).val := decode j
  have hs := (slot j).isLt
  have src : (p 4 + off).val = (p 4).val + (slot j).val := by
    have fit := reg.idsFit
    rw [Fin.val_add, hOff, Nat.mod_eq_of_lt (by omega)]
  have dst : (p 6 + off).val = (p 6).val + (slot j).val := by
    have fit := reg.outputFits
    rw [Fin.val_add, hOff, Nat.mod_eq_of_lt (by omega)]
  have sameId : m (p 4 + off).val = initial ((p 4).val + (slot j).val) := by
    rw [src]
    apply prior.frame
    intro l _
    have := (slot l).isLt
    have := reg.idsApart
    omega
  let id := initial ((p 4).val + (slot j).val)
  have hi : id.val < A := legal j
  have key : (p 5 + id).val = (p 5).val + id.val := by
    have fit := reg.keysFit
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega)]
  have sameKey : m (p 5 + id).val = initial ((p 5).val + id.val) := by
    rw [key]
    apply prior.frame
    intro l _
    have := (slot l).isLt
    have := reg.keysApart
    omega
  rw [after_events]
  change Filled p initial (writeMemory m (p 6 + off) (m (p 5 + m (p 4 + off).val).val)) slot (k+1)
  rw [sameId, sameKey]
  constructor
  · intro l hl
    by_cases eq : l = j
    · subst l
      simp only [writeMemory, dst, ite_true, if_true, id]
    · have hne : (slot l).val ≠ (slot j).val := fun h => eq (slot.injective (Fin.ext h))
      have hn : l.val ≠ k := fun h => eq (Fin.ext h)
      rw [writeMemory, dst, ite_eq_right (fun h => hne (Nat.add_left_cancel h))]
      exact prior.readback l (by omega)
  · intro a h
    rw [writeMemory, dst, ite_eq_right (h j (Nat.lt_succ_self k))]
    exact prior.frame a fun l hl => h l (Nat.lt_succ_of_lt hl)

private theorem run_aux {p : Fin 7 → Word w} {initial m : Memory w} {slot : Fin N ↪ Fin S}
    (reg : ScanLayout p S A) (decode : ∀ j : Fin N, (offset p (word j.val)).val = (slot j).val)
    (legal : ∀ j : Fin N, (initial ((p 4).val + (slot j).val)).val < A)
    {k : ℕ} (prior : Filled p initial m slot k) (count : ℕ) (fit : k + count ≤ N) :
    let P := ((template visit 0).instantiate w p).program
    ∃ rs, runSegment P 29 (some (word k)) m (List.replicate count []) = some rs ∧
      endState (some (word k)) rs = some (word (k+count)) ∧
      Filled p initial (after m (eventLog rs)) slot (k+count) ∧
      rs.length = count ∧ (∀ r ∈ rs, r.events.length = 28 ∧ r.probes = 3) ∧
      RAMBuckets.cost Report.probes rs = 4*count := by
  induction count generalizing k m with
  | zero => exact ⟨[],rfl,rfl,prior,rfl,by simp,rfl⟩
  | succ n ih =>
    let r : Report w := ⟨events p m (word k), some (word k+1)⟩
    have inc : word (w := w) k + 1 = word (k+1) := by
      apply Fin.ext
      simp [word, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
    have shift : (k+1)+n = k+(n+1) := by omega
    obtain ⟨rs,hr,hs,hf,hl,hw,hc⟩ := ih (filled_step reg decode legal (by omega) prior) (by omega)
    refine ⟨r::rs, ?_, ?_, ?_, by simp [hl], ?_, ?_⟩
    · rw [List.replicate_succ, runSegment, native, inc]
      simpa only [r, inc, Option.map_some] using congrArg (Option.map (r :: ·)) hr
    · change endState (some (word k+1)) rs = _
      rw [inc, hs, shift]
    · change Filled p initial ((events p m (word k) ++ eventLog rs).foldl BurstRAM.update m) slot _
      rw [List.foldl_append, ← shift]
      exact hf
    · intro s h
      rcases List.mem_cons.mp h with rfl | h
      · exact work p m (word k)
      · exact hw s h
    · rw [RAMBuckets.cost, show r.probes = 3 from (work ..).2, hc, Nat.mul_succ]
      omega

/-- Run the whole native gather through its actual cursor in increasing order. -/
theorem full_run (p : Fin 7 → Word w) (initial : Memory w) (slot : Fin N ↪ Fin S)
    (reg : ScanLayout p S A) (decode : ∀ j : Fin N, (offset p (word j.val)).val = (slot j).val)
    (legal : ∀ j : Fin N, (initial ((p 4).val + (slot j).val)).val < A) :
    ∃ rs, FullRun p initial slot rs := by
  have empty : Filled p initial initial slot 0 := ⟨by simp, fun _ _ => rfl⟩
  obtain ⟨rs,hr,hs,hf,hl,hw,hc⟩ := run_aux reg decode legal empty N (by simp)
  rw [Nat.zero_add] at hs hf
  exact ⟨rs, hr, hs, fun j => hf.readback j j.isLt, fun a h => hf.frame a (fun j _ => h j), hl, hw, hc⟩

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleGatherCoordinates
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense cursor order and physical addresses for the fixed-bank key gather

Each cursor decodes to a packed port and an element of the disjoint sum of
its thick and motif entries. The physical address embeds this sum into two
separate sets of equal-stride rows. Both maps work with empty classes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BundleKeys
open ShrinkRAM (div mod)
open scoped Fin.CommRing

variable {w : ℕ} (t : KeyTable w)

private theorem word_add (a b : ℕ) : word (w := w) a + word b = word (a+b) :=
  Fin.ext (Nat.add_mod ..).symm

private theorem word_mul (a b : ℕ) : word (w := w) a * word b = word (a*b) :=
  Fin.ext (Nat.mul_mod ..).symm

private theorem div_val (a b : Word w) : (div a b).val = a.val/b.val :=
  Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt a.isLt)

private theorem mod_val (a b : Word w) : (mod a b).val = a.val%b.val :=
  Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt a.isLt)

private theorem word_ext {i : Word w} {k : ℕ} (h : i.val = k) : i = word k := by
  subst k; exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm

private theorem mark (z k : Word w) (hz : z.val+1 < 2^w) :
    let q := div k (z+1)
    1-div q q = if z.val < k.val then 0 else 1 := by
  intro q
  have hs : (z+1).val = z.val+1 := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < 2^w by omega),Nat.mod_eq_of_lt hz]
  have hq : q.val = k.val/(z.val+1) := (div_val _ _).trans (by rw [hs])
  by_cases h : z.val < k.val
  · have hp := Nat.div_pos (Nat.succ_le_of_lt h) (Nat.zero_lt_succ z.val)
    have he : div q q = 1 := by
      apply Fin.ext
      rw [div_val,Nat.div_self (hq ▸ hp),Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp [he,h]
  · have he : q.val = 0 := hq.trans (Nat.div_eq_of_lt (by omega))
    have eqn : div q q = 0 := Fin.ext (by rw [div_val,he,Nat.div_zero,Fin.val_zero])
    simp [eqn,h]

/-- The native decoder gives the exact embedded slot. The stop word of the
absolute-port scan represents its full entry count. -/
theorem offset_eq (reg : t.Layout) (hsize : entryCount t < 2^w) (j : Fin (entryCount t)) :
    (offset (parameters t) (word j.val)).val = (slot t reg j).val := by
  obtain ⟨z,rfl⟩ := (entryIndex t).surjective j
  let b := z.1
  let u := finSumFinEquiv z.2
  let m := t.thickCount+t.motifCount
  let i := word (w := w) (entryIndex t z).val
  have hb : 0 < t.bundles := b.isLt.pos
  have hm : 0 < m := u.isLt.pos
  have hmf : m < 2^w := (Nat.le_mul_of_pos_left m hb).trans_lt hsize
  have hcf : t.thickCount < 2^w := (Nat.le_add_right ..).trans_lt hmf
  have hi : i.val = (entryIndex t z).val := Nat.mod_eq_of_lt ((entryIndex t z).isLt.trans hsize)
  have he : (entryIndex t z).val = m*b.val + u.val := by change u.val + m*b.val = _; omega
  have hmword : ((parameters t) 0).val = m := Nat.mod_eq_of_lt hmf
  have hd : (div i ((parameters t) 0)).val = b.val := by
    rw [div_val,hi,he,hmword,Nat.mul_add_div hm,Nat.div_eq_of_lt u.isLt,Nat.add_zero]
  have hu : (mod i ((parameters t) 0)).val = u.val := by
    rw [mod_val,hi,he,hmword,Nat.mul_comm m b.val,Nat.mul_add_mod_of_lt u.isLt]
  have hmkr := mark (mod i ((parameters t) 0)) ((parameters t) 1)
    (show (mod i ((parameters t) 0)).val+1 < 2^w by rw [hu]; exact (Nat.succ_le_of_lt u.isLt).trans_lt hmf)
  rw [hu, show ((parameters t) 1).val = t.thickCount from Nat.mod_eq_of_lt hcf] at hmkr
  change (offset (parameters t) i).val = _
  rw [offset,hmkr,word_ext hd,word_ext hu]
  have hslot : slot t reg (entryIndex t z) = finProdFinEquiv (physical t reg z) := by
    simp [slot]
  rw [hslot]
  obtain ⟨b', v | v⟩ := z
  · have hlt : u.val < t.thickCount := v.isLt
    rw [ite_eq_left hlt,zero_mul,add_zero,zero_mul,sub_zero]
    change (word b'.val * word t.stride + word v.val).val = _
    rw [word_mul,word_add,Fin.val_ofNat]
    change (b'.val*t.stride+v.val) % (2^w) = v.val + t.stride * b'.val
    have bound := Nat.mul_le_mul_right t.stride (b'.isLt.trans_le (Nat.le_mul_of_pos_left t.bundles (by decide : 0<2)))
    rw [Nat.succ_mul] at bound
    have fit := reg.outputFits
    change t.outputBase.val+(2*t.bundles)*t.stride ≤ 2^w at fit
    rw [Nat.mod_eq_of_lt (by have := v.isLt.trans_le reg.thickFits; omega)]
    ac_rfl
  · have uval : u.val = t.thickCount+v.val := rfl
    rw [ite_eq_right (by rw [uval]; omega : ¬ u.val < t.thickCount),one_mul,one_mul,uval]
    change ((word b'.val + word t.bundles) * word t.stride +
      (word (t.thickCount+v.val)-word t.thickCount)).val = _
    rw [← word_add,add_sub_cancel_left,word_add,word_mul,word_add,Fin.val_ofNat]
    change ((b'.val+t.bundles)*t.stride+v.val) % (2^w) = v.val + t.stride * (t.bundles+b'.val)
    have bound := Nat.mul_le_mul_right t.stride (show b'.val+t.bundles+1 ≤ 2*t.bundles by have := b'.isLt; omega)
    rw [Nat.succ_mul] at bound
    have fit := reg.outputFits
    change t.outputBase.val+(2*t.bundles)*t.stride ≤ 2^w at fit
    rw [Nat.mod_eq_of_lt (by have := v.isLt.trans_le reg.motifFits; omega)]
    ac_rfl

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleFixedGatherTable
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The complete key rectangle built by a single fixed native scan

The dense traversal visits the live prefixes of both row classes exactly
once and preserves all padding. The resulting key table has the same
readback and external frame as the bounded row-wise construction.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather.Fixed

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM BundleKeys

variable {w : ℕ} (t : KeyTable w) (reg : t.Layout)

private theorem slot_at (b : Fin t.bundles) (i : Fin t.thickCount ⊕ Fin t.motifCount) :
    (slot t reg (entryIndex t (b,i))).val = i.elim
      (fun z ↦ b.val*t.stride+z.val) (fun z ↦ (t.bundles+b.val)*t.stride+z.val) := by
  cases i <;> simp [slot,physical,finProdFinEquiv, Nat.mul_comm,Nat.add_comm]

private theorem live (j : Fin (entryCount t)) :
    ∃ b i, b < 2*t.bundles ∧ i < t.rowSize b ∧ (slot t reg j).val = b*t.stride+i := by
  obtain ⟨⟨b,i | i⟩,rfl⟩ := (entryIndex t).surjective j
  · exact ⟨b.val,i.val,by have := b.isLt; omega,by simp [KeyTable.rowSize,b.isLt],slot_at t reg b (.inl i)⟩
  · exact ⟨t.bundles+b.val,i.val,by have := b.isLt; omega,by simp [KeyTable.rowSize],slot_at t reg b (.inr i)⟩

private theorem cover (b : ℕ) (hb : b < 2*t.bundles) (i : ℕ) (hi : i < t.rowSize b) :
    ∃ j, (slot t reg j).val = b*t.stride+i := by
  by_cases h : b < t.bundles
  · let z : Fin t.thickCount := ⟨i, by simpa [KeyTable.rowSize,h] using hi⟩
    exact ⟨entryIndex t (⟨b,h⟩,.inl z),slot_at t reg _ _⟩
  · let z : Fin t.motifCount := ⟨i, by simpa [KeyTable.rowSize,h] using hi⟩
    let r : Fin t.bundles := ⟨b-t.bundles,by omega⟩
    refine ⟨entryIndex t (r,.inr z), ?_⟩
    rw [slot_at]
    change (t.bundles + (b-t.bundles))*t.stride+i = _
    rw [Nat.add_sub_of_le (by omega)]

/-- Single native table and one public parameter bank for all old IDs.
The total call count is the sum of the exact two fiber sizes over all ports. -/
theorem table_run (hsize : entryCount t < 2^w) (m : Memory w)
    (legal : ∀ b < 2*t.bundles, ∀ i < t.rowSize b, (m (t.idStart b+i)).val < t.arcCount) :
    ∃ rs, FullRun (parameters t) m (slot t reg) rs ∧
      t.Completed m (after m (eventLog rs)) (2*t.bundles) := by
  have eqn : slots t = 2*t.bundles*t.stride := by rw [slots,two_mul]
  have regions : ScanLayout (parameters t) (slots t) t.arcCount := by
    rw [eqn]; exact ⟨reg.idsFit,reg.keysFit,reg.outputFits,reg.idsApart,reg.keysApart⟩
  obtain ⟨rs,run⟩ := full_run (parameters t) m (slot t reg) regions (offset_eq t reg hsize) (fun j ↦ by
    obtain ⟨b,i,hb,hi,he⟩ := live t reg j
    change (m (t.idsBase.val+(slot t reg j).val)).val < _
    rw [he,← Nat.add_assoc]; exact legal b hb i hi)
  refine ⟨rs,run,⟨fun b hb i hi ↦ ?_,fun addr outside ↦ ?_⟩⟩
  · obtain ⟨j,he⟩ := cover t reg b hb i hi
    simpa only [KeyTable.lookup,KeyTable.idStart,KeyTable.outStart,he,Nat.add_assoc,show parameters t 4 = t.idsBase from rfl,show parameters t 5 = t.keyBase from rfl,show parameters t 6 = t.outputBase from rfl] using run.readback j
  · apply run.frame
    intro j
    obtain ⟨b,i,hb,hi,he⟩ := live t reg j
    change addr ≠ t.outputBase.val+(slot t reg j).val
    have bound := outside b hb
    dsimp [KeyTable.outStart] at bound
    rw [he]; omega

end CompressorRecords.BundleGather.Fixed

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBundleTableReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Typed readback of the complete rectangular bundle key table

The ID rows in the post-memory of the native append pass supply the addresses
for the complete key-gathering schedule. Every live cell of the resulting
rectangle contains the key of the corresponding thick wire or motif. The
whole schedule costs four calls-plus-probes per original arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleGather

open Compression Compression.PackingData BurstRAM BundleLists BundleRank BundleKeys

variable {V H Tag L : Type} {n d c A w N J : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c)
variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

omit [AddCommGroup Tag] [AddCommGroup L] in
private theorem size_index (p : Fin 6 → Word w) (keys out widths : Word w) (b : Bucket V Tag L d) :
    (table A n d c p keys out widths).rowSize (bucketIndex site b).val = rowLength (c := c) b := by
  cases b with
  | inl b =>
    change (if (portIndex site b).val < n*d then _ else _) = _
    rw [ite_eq_left (portIndex site b).isLt]; rfl
  | inr b =>
    change (if n*d+(portIndex site b).val < n*d then _ else _) = _
    rw [ite_eq_right (by omega)]; rfl

variable (p : Fin 6 → Word w) (keys out widths : Word w)
local notation "T" => table A n d c p keys out widths

omit [AddCommGroup Tag] [AddCommGroup L] in
private theorem idStart_eq (reg : (T).Layout) (hn : n*d+n*d ≤ 2^w) (b : Bucket V Tag L d) :
    (T).idStart (bucketIndex site b).val = (rowAt p (Fin.ofNat _ (bucketIndex site b).val)).val := by
  let i := (bucketIndex site b).val
  have hi : i < n*d+n*d := (bucketIndex site b).isLt
  have fit := reg.idsFit
  change (p 5).val + (2*(n*d))*(p 4).val ≤ 2^w at fit
  change (p 5).val + i*(p 4).val = (p 5+Fin.ofNat (2^w) i * p 4).val
  rw [Fin.val_add, Fin.val_mul, Fin.val_ofNat, Nat.mod_eq_of_lt (hi.trans_le hn), Nat.add_mod_mod]
  by_cases hs : (p 4).val = 0
  · simp [hs, Nat.mod_eq_of_lt (p 5).isLt]
  · have h := Nat.mul_le_mul_right (p 4).val (show i+1 ≤ 2*(n*d) by omega)
    rw [Nat.succ_mul] at h
    exact (Nat.mod_eq_of_lt (by omega)).symm

private theorem id_at (reg : (T).Layout) (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w)
    (b : Bucket V Tag L d) (mem : Memory w) (stored : Stored P arcs site p mem)
    (i : Fin (arcList (w := w) P arcs site b).length) :
    (mem ((T).idStart (bucketIndex site b).val+i.val)).val = (arcs (ordinalEquiv P arcs site hA hn b i).val).val := by
  rw [idStart_eq site p keys out widths reg hn b, (stored b).2 i]
  change ((arcList P arcs site b).get i).val = _
  rw [ordinalEquiv_id P arcs site hA hn, Fin.val_ofNat, Nat.mod_eq_of_lt ((arcs _).isLt.trans_le hA)]

include P arcs site in
omit [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L] in
private theorem total_arcs (hc : 2 ≤ c) : (n*d)*(2^c*d/4 + pieceCount d c) = A := by
  let f : Arc V H Tag L d c ≃ Fin ((n*d)*(2^c*d)) :=
    ((portIndex site).prodCongr (((bitWordFinEquiv c).prodCongr P.slotLabel).trans finProdFinEquiv)).trans finProdFinEquiv
  have e : (n*d)*(2^c*d) = A := by simpa using Fintype.card_congr (f.symm.trans arcs)
  rw [← e]
  congr 1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hc
  unfold pieceCount
  rw [pow_add, show 2^2 = 4 by decide, Nat.mul_assoc]
  omega

variable [Fintype V] [Fintype H] [Fintype Tag] [Fintype L]
variable [DecidableEq V] [DecidableEq Tag] [DecidableEq L]

private theorem size_arcList (hc : 2 ≤ c) (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w)
    (b : Bucket V Tag L d) :
    (T).rowSize (bucketIndex site b).val = (arcList (w := w) P arcs site b).length :=
  (size_index site p keys out widths b).trans (arcList_length P arcs site hc hA hn b).symm

private theorem table_legal (hc : 2 ≤ c) (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w) (reg : (T).Layout)
    (initial : Memory w) (stored : Stored P arcs site p initial) (j : ℕ) (hj : j < 2*(T).bundles)
    (i : ℕ) (hi : i < (T).rowSize j) :
    (initial ((T).idStart j+i)).val < (T).arcCount := by
  have size := size_arcList P arcs site p keys out widths hc hA hn
  change j < 2*(n*d) at hj
  obtain ⟨b,hb⟩ := (bucketIndex site (d := d)).surjective ⟨j,by omega⟩
  have he : (bucketIndex site b).val = j := congrArg Fin.val hb
  let k : Fin (arcList (w := w) P arcs site b).length := ⟨i, by rwa [← size b, he]⟩
  exact he ▸ (id_at P arcs site p keys out widths reg hA hn b initial stored k).trans_lt (arcs _).isLt

private theorem keyRows_completed (hc : 2 ≤ c) (hA : A ≤ 2^w) (hn : n*d+n*d ≤ 2^w) (reg : (T).Layout)
    (initial final : Memory w) (stored : Stored P arcs site p initial)
    (done : (T).Completed initial final (2*(T).bundles)) :
    KeyRows P arcs site p keys out widths hA hn initial final := by
  intro b i
  have size := size_arcList P arcs site p keys out widths hc hA hn
  have hb := (bucketIndex site b).isLt
  have h := done.filled (bucketIndex site b).val (show _ < 2*(n*d) by omega) i.val ((size b).symm ▸ i.isLt)
  rw [KeyTable.lookup, id_at P arcs site p keys out widths reg hA hn b initial stored i] at h
  exact h

/-- A single public bank supplies the cursor decoder and all three bases
for the entire gather. Its report sequence has the exact same physical
readback and cost as the row-wise schedule. -/
theorem fixed_gather_table (hc : 2 ≤ c) (hA : A < 2^w) (hn : n*d+n*d ≤ 2^w) (reg : (T).Layout)
    (initial : Memory w) (stored : Stored P arcs site p initial) :
    ∃ rs, Fixed.FullRun (Fixed.parameters T) initial (Fixed.slot T reg) rs ∧
      (T).Completed initial (after initial (eventLog rs)) (2*(T).bundles) ∧
      KeyRows P arcs site p keys out widths hA.le hn initial (after initial (eventLog rs)) ∧
      RAMBuckets.cost Report.probes rs = 4*A := by
  have count : Fixed.entryCount T = A := total_arcs P arcs site hc
  obtain ⟨rs,run,done⟩ := Fixed.table_run T reg (count ▸ hA) initial
    (table_legal P arcs site p keys out widths hc hA.le hn reg initial stored)
  exact ⟨rs,run,done,keyRows_completed P arcs site p keys out widths hc hA.le hn reg initial _ stored done,
    run.cost.trans (congrArg (4*·) count)⟩

end CompressorRecords.BundleGather

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkRankSpace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The rectangular work area for ranking old arcs

Starting at a fresh address, reserve absolute owner and key columns, a count
per bucket, two bounded ID and key rectangles, and the final absolute rank
column. The two classes of bundles share the larger CD stride.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkRankSpace

open BurstRAM Compression Compression.PackingData BundleKeys BundleGather

namespace Shape

variable (s : Shape)

variable {w : ℕ}

/-- All count/row, gather, and rank layout conditions follow from the final
address bound and the position of the old width array. -/
theorem regions (T : IncidenceDirectory w) (shr : Fin 14 → Word w) (hv : 0 < s.vertices)
    (before : T.width.val+s.A ≤ s.origin) (room : s.stop<2^w) :
    RowRegions (s.collectBank w) ∧ (s.gatheredTable w T).Layout ∧
      RankLayout (s.collectBank w) (Fin.ofNat _ s.key) (Fin.ofNat _ s.gathered) (Fin.ofNat _ s.ranks) s.A (2*s.B) := by
  have v := s.values T shr hv room
  let q := s.collectBank w
  have own : (q 1).val = s.owner := v.owner
  have hkey : (Fin.ofNat (2^w) s.key).val = s.key := v.key
  have big : 2^(Shrink.colors s.degreeBits)*2^s.degreeBits/4 ≤ s.Q := by unfold Q cap pieceCount; omega
  have arith : s.origin+s.A ≤ s.key ∧ s.key+s.A ≤ s.counts ∧ s.counts+2*s.B = s.ids ∧
      s.ids+2*s.B*s.Q = s.gathered ∧ s.gathered+2*s.B*s.Q = s.ranks ∧ s.ranks+s.A = s.stop := by
    exact ⟨le_rfl, by change s.origin+s.A+s.A ≤ s.origin+2*s.A; omega,rfl,rfl,rfl,rfl⟩
  obtain ⟨hok,hkc,hci,hig,hgr,hrs⟩ := arith
  have hreg : RowRegions q := by
    constructor
    · rw [own,v.count,v.counts]; change s.origin+s.A ≤ _; omega
    · rw [v.counts,v.buckets,v.ids]; omega
    · rw [v.ids,v.buckets,v.stride]; omega
  let K := s.gatheredTable w T
  have idsEnd : K.idStart (2*K.bundles) = s.gathered := by
    change ((s.collectBank w) 5).val+2*s.B*((s.collectBank w) 4).val = _
    rw [v.ids,v.stride,hig]
  have outEnd : K.outStart (2*K.bundles) = s.ranks := by
    change (Fin.ofNat (2^w) s.gathered).val+2*s.B*((s.collectBank w) 4).val = _
    rw [v.gathered,v.stride,hgr]
  have kg : K.Layout := by
    constructor
    · change 2^(Shrink.colors s.degreeBits)*2^s.degreeBits/4 ≤ ((s.collectBank w) 4).val
      rw [v.stride]; exact big
    · exact v.stride.ge
    · rw [idsEnd]; omega
    · rw [outEnd]; omega
    · change (Fin.ofNat (2^w) s.key).val+s.A ≤ _; rw [hkey]; omega
    · left; rw [idsEnd]; exact v.gathered.ge
    · left; change (Fin.ofNat (2^w) s.key).val+s.A ≤ (Fin.ofNat (2^w) s.gathered).val; rw [hkey,v.gathered]; omega
    · left; change T.width.val+s.A ≤ (Fin.ofNat (2^w) s.gathered).val; rw [v.gathered]; omega
  refine ⟨hreg,kg,?_⟩
  have own' : ((s.collectBank w) 1).val = s.origin := v.owner
  constructor
  · left; rw [own',v.gathered]; omega
  · left; rw [v.counts,v.gathered]; omega
  · rw [v.ranks]; omega
  · left; rw [own',v.ranks]; omega
  · left; rw [v.counts,v.ranks]; omega
  · left; rw [hkey,v.ranks]; omega
  · left; rw [v.gathered,v.stride,v.ranks,hgr]

end Shape

end CompressorRecords.ShrinkRankSpace

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundlePlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dense shrinking visits between greedy preparation and term selection

The preliminary placement uses layout zero. Classification, append, gather
and rank work in the dyadic rank arena. After ranking, its gathered-key
rectangle becomes the absolute motif ID rectangle. Sorted widths, the two
prefixes and AB pieces occupy the consecutive width arena. The resulting
heads are the inputs to the motif demand and term planners.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan

open BurstRAM BurstRAM.PrivateRAM Compression Compression.PackingData PhaseRecipe BlockPlanner
open scoped Fin.CommRing

variable (step a : ℕ) (origin : Expr)

variable (shape : DescriptorSpace.Shape)


section Readback

variable {step a shape origin} {g w : ℕ} (X : State a (packingLaneBits a g))
variable {pub : Fin 5 → Word w} {state : Word w} {m : Memory w} {T : IncidenceDirectory w} {start : ℕ}

local notation "N" => Fintype.card X.Base
local notation "Z" => ShrinkInput.plan X start

variable (h : Reads X shape step origin pub state m start T)

/-- The old gather rectangle ends at the rank column. The other two inputs
(owner and key) end before that rectangle. This establishes the scatter's
frame without allocating another pair of rectangles. -/
theorem absolute_layout (fit : (Z).stop < 2^w) :
    BundleWidthScatter.Layout (MotifAbsolute.columns (absoluteBank Z w)) (Z).A
      (N*(2^(Shrink.J a)*2^g)) (2^a) (Shrink.colors a) := by
  have scalar := (Z).scalarFits Fintype.card_pos fit
  have stride : (MotifAbsolute.columns (absoluteBank Z w) 3).val = (Z).Q := Nat.mod_eq_of_lt scalar.2.2.1
  have bound : (Z).ranks+(Z).A < 2^w := fit
  have rect : (Z).gathered+((Z).B+(Z).B)*(Z).Q = (Z).ranks := by
    change (Z).gathered+((Z).B+(Z).B)*(Z).Q = (Z).gathered+(2*(Z).B)*(Z).Q
    rw [two_mul]
  have ho : (Z).owner+(Z).A ≤ (Z).gathered := by
    simp only [ShrinkRankSpace.Shape.owner,ShrinkRankSpace.Shape.gathered,ShrinkRankSpace.Shape.ids,
      ShrinkRankSpace.Shape.counts]
    omega
  have hk : (Z).key+(Z).A ≤ (Z).gathered := by
    simp only [ShrinkRankSpace.Shape.key,ShrinkRankSpace.Shape.gathered,ShrinkRankSpace.Shape.ids,
      ShrinkRankSpace.Shape.counts]
    omega
  have buckets := scalar.2.1
  have out : (MotifAbsolute.columns (absoluteBank Z w) 4).val = (Z).gathered := Nat.mod_eq_of_lt (by omega)
  have ownVal : (Fin.ofNat (2^w) (Z).owner).val = (Z).owner := Nat.mod_eq_of_lt (by omega)
  have keyVal : (Fin.ofNat (2^w) (Z).key).val = (Z).key := Nat.mod_eq_of_lt (by omega)
  have rankVal : (Fin.ofNat (2^w) (Z).ranks).val = (Z).ranks := Nat.mod_eq_of_lt (by omega)
  refine ⟨stride.ge,?_,?_,?_,?_⟩
  · change (Z).B+(Z).B ≤ 2^w; omega
  · intro i; fin_cases i
    · change (Fin.ofNat (2^w) (Z).owner).val+(Z).A ≤ _; rw [ownVal]; omega
    · change (Fin.ofNat (2^w) (Z).ranks).val+(Z).A ≤ _; rw [rankVal]; omega
    · change (Fin.ofNat (2^w) (Z).key).val+(Z).A ≤ _; rw [keyVal]; omega
  · rw [stride,out]; change (Z).gathered+((Z).B+(Z).B)*(Z).Q ≤ _; omega
  · intro i; rw [stride,out]; fin_cases i
    · left; change (Fin.ofNat (2^w) (Z).owner).val+_ ≤ _; rwa [ownVal]
    · right
      change (Z).gathered+((Z).B+(Z).B)*(Z).Q ≤ (Fin.ofNat (2^w) (Z).ranks).val
      rw [rankVal,rect]
    · left; change (Fin.ofNat (2^w) (Z).key).val+_ ≤ _; rwa [keyVal]

end Readback

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairTraversalStageSize
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Descriptor storage along the compression schedule

The descriptor arena begins with the cursor input sites, followed by one row
for every output site of every selected elementary pass. The selected pass
origins identify those counts with the actual shrink and refresh outputs.
Neither pass increases the number of sites.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.TraversalRows

open NetworkKernel LocalHistory Compression CompressorRecords

variable {A : Type*} [CommRing A] {Label : Type} [Fintype Label] {κ : Label → A}

open _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory (castOrders)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

variable {k : Type*} [Field k] {S : BlockSchedule k} (B : S.Templates)
variable (f : B.Entry → A) (hf : B.IsSolution f)

theorem levelLayer_count (v : SelectedLevel B f hf) :
    (levelLayer B f hf v).count = v.outputSites := by
  change ((v.pass.output_eq v.term).symm ▸ siteOrder (v.pass.next v.term) :
    Order (v.pass.step.term v.term).output.Site).length = v.outputSites
  have h {N M : Network} (e : N = M) (s : Order M.Site) :
      (e.symm ▸ s : Order N.Site).length = s.length := by cases e; rfl
  rw [h (v.pass.output_eq v.term)]
  change (siteOrder (v.pass.next v.term)).length = Fintype.card (v.pass.next v.term).network.Site
  simpa only [Fintype.card_fin] using Fintype.card_congr (siteOrder (v.pass.next v.term)).entries

end PairSimulation.TraversalRows

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkDemandFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining the sorted width and field-start rectangles

The dense demand array and term records can be allocated beyond the old
width tables. Any scan that preserves the preceding addresses then keeps
the six width and field-start columns required by the interval kernels.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkDemandFrame

open Compression Compression.PackingData BurstRAM

variable {w B k q : ℕ}

private theorem cell_lt {base head stride : ℕ} (b : Fin B) (i : Fin k) (hs : k ≤ stride)
    (h : base+B*stride ≤ head) : base+b.val*stride+i.val < head := by
  have row := Nat.mul_le_mul_right stride b.isLt
  rw [Nat.succ_mul] at row
  have := i.isLt
  omega

variable {V H T L : Type} {d c n : ℕ} [AddCommGroup H] [AddCommGroup T] [AddCommGroup L]
variable [Fintype V] [Fintype H] [Fintype T] [Fintype L]
variable [DecidableEq V] [DecidableEq T] [DecidableEq L]
variable {P : PackingData V H T L d c} {site : Site V T L ≃ Fin n} {old : Arc V H T L d c → ℕ}
variable {dd : P.ThickNumbering} {cd : P.BundleNumbering} {thick cdRows ab : Fin 5 → BurstRAM.Word w}

/-- The six source columns still represent the same old widths and starts
after the dense demand and term phases. -/
theorem retain {mem out : Memory w} {head : ℕ}
    (stored : DemandWidths.Stored P site old dd cd thick cdRows ab mem)
    (earlier : Before (n*d) (2^c*d/4) (pieceCount d c) thick cdRows ab head)
    (keep : ∀ a < head, out a = mem a) :
    DemandWidths.Stored P site old dd cd thick cdRows ab out := by
  let idx := BundleLists.portIndex (d := d) site
  refine ⟨fun b i => ?_,fun b i => ?_,fun b x => ?_,fun b x => ?_,⟨fun b i => ?_,fun b i => ?_⟩⟩
  · rw [keep _ (cell_lt (idx b) i earlier.thickRanks earlier.thickWidths)]; exact stored.thickWidths b i
  · rw [keep _ (cell_lt (idx b) i earlier.cdRanks earlier.cdWidths)]; exact stored.cdWidths b i
  · rw [keep _ (cell_lt (idx b) (dd b x) earlier.thickRanks earlier.thickStarts)]; exact stored.thickStarts b x
  · rw [keep _ (cell_lt (idx b) (cd b x) earlier.cdRanks earlier.cdStarts)]; exact stored.cdStarts b x
  · rw [keep _ (cell_lt (idx b) i earlier.abRanks earlier.abWidths)]; exact stored.ab.widths b i
  · rw [keep _ (cell_lt (idx b) i earlier.abRanks earlier.abStarts)]; exact stored.ab.starts b i

end CompressorRecords.ShrinkDemandFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockABSliceFootprint
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Physical footprint of the AB interval calendar inside a block

The fixed graph input begins at its own scratch-table head. The four read
columns lie between that head and the slice table, and the latter has one
bank for each bundle. Thus the typed chronological walk supplies the progress
and external address evidence of all AB stages inside the allocated interval.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockSlices

open BurstRAM Compression Compression.PackingData PhaseRecipe ShrinkBlockInputs ShrinkSliceArrays
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g))
variable (T : IncidenceDirectory w) (start : ℕ)

local notation "Z" => ShrinkInput.plan X start
local notation "t" => ShrinkInput.thickBank X T start
local notation "p" => ShrinkInput.piecesBank X T start

private theorem before_width : start ≤ ShrinkInput.widthBase X start := by
  let V := Fintype.card X.Base
  let d := 2^(a i)
  have greedy : ShrinkInput.placementBase X start =
      start+V*(6+3*d+4*Greedy.WalkLayout.tagCount d)+1 := GreedyArena.greedyStop_eq ..
  change start ≤ (((((ShrinkInput.placementBase X start+_)+_)+_)+_)+_)+_
  omega

private theorem columns_after {stride : ℕ} (room : ShrinkInput.termEnd X start stride < 2^w) :
    start ≤ (t 2).val ∧ start ≤ (t 3).val ∧ start ≤ (p 3).val ∧ start ≤ (p 4).val := by
  let W := ShrinkInput.widthBase X start
  let q := ShrinkRankSpace.Shape.collectBank Z w
  let B := (Z).B
  let Q := (Z).Q
  have lower : start ≤ W := before_width i X start
  have cap : W+6*(B*Q)+2*B < 2^w := by
    change (W+6*(B*Q)+2*B)+_+_ < _ at room; omega
  have rankFit : (Z).stop < 2^w := by change W < _; omega
  have hv : (q 4).val = Q := ((Z).values T (ShrinkInput.placementBank X T start) Fintype.card_pos rankFit).stride
  have hW : W < 2^w := rankFit
  have tc : (t 2).val = W := by change ((W%(2^w))%(2^w))=W; rw [Nat.mod_mod,Nat.mod_eq_of_lt hW]
  have ts : (t 3).val = W+2*(B*Q) := by
    change (W+2*(B*(q 4).val))%(2^w) = _
    rw [hv,Nat.mod_eq_of_lt (by omega)]
  have pc : (p 3).val = W+2*(B*Q)+2*(B*Q)+2*B := by
    change ((W+2*(B*(q 4).val))+2*(B*(q 4).val)+2*B)%(2^w) = _
    rw [hv,Nat.mod_eq_of_lt (by omega)]
  have ps : (p 4).val = W+2*(B*Q)+2*(B*Q)+2*B+B*Q := by
    change ((W+2*(B*(q 4).val))+2*(B*(q 4).val)+2*B+B*Q)%(2^w) = _
    rw [hv,Nat.mod_eq_of_lt (by omega)]
  rw [tc,ts,pc,ps]; omega

end CompressorRecords.BlockSlices

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockHeaderRun
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

private theorem keep_counts {base : Word w} {m out : Memory w} {V D lanes : ℕ}
    (h : DescriptorHeads.CountsAt base m V D lanes)
    (keep : ∀ i : Fin 3, out (base+(i.val : Word w)).val = m (base+(i.val : Word w)).val) :
    DescriptorHeads.CountsAt base out V D lanes := by
  have h₀ : out base.val = m base.val := by simpa using keep 0
  have h₁ : out (base+1).val = m (base+1).val := by simpa using keep 1
  have h₂ : out (base+2).val = m (base+2).val := by simpa using keep 2
  exact ⟨h₀.trans h.vertices,h₁.trans h.degree,h₂.trans h.replicas⟩

private theorem keep_present {p : Scalars.Pass a b} {V l : ℕ} {base : Word w} {m out : Memory w}
    (input : Scalars.Present p V l base m)
    (keep : ∀ j : Fin 6, out (base+(j.val : Word w)).val = m (base+(j.val : Word w)).val) :
    Scalars.Present p V l base out := by
  intro j
  change (out (base+(j.val : Word w)).val).val = _
  rw [keep]
  exact input j

variable (v : SelectedLevel B f hf)

/-- All completed earlier levels and the schedule directory keep their exact
word values throughout this three-visit substep. -/
theorem Substep.before {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    {m : Memory w} (run : Substep v L i j six m) (next : i.val+1 = j.val) (x : ℕ)
    (hx : x < levelStart L i) : finalMemory v L i j m x = m x := by
  have le := levelStart_mono L (show i.val ≤ j.val by omega)
  exact run.outside x (.inl hx) (.inl (by omega)) (.inl (by omega))

/-- Immutable scalar cells beyond the six mutable fields survive all three
visits. These include the saved parameter bank and the arena-base word. -/
theorem Substep.firstScalarTail {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    {m : Memory w} (run : Substep v L i j six m) (next : i.val+1 = j.val) (x : ℕ)
    (lo : 6 ≤ x) (hi : x < L.shape.scalarFields) :
    finalMemory v L i j m (levelStart L 0+x) = m (levelStart L 0+x) := by
  have sep : levelStart L 0+L.shape.scalarFields ≤ levelStart L 1 := span L 0
  have nj := levelStart_mono L (show 1 ≤ j.val by omega)
  apply run.outside
  · by_cases eqn : i.val = 0
    · exact .inr (by rw [eqn]; omega)
    · have oi := levelStart_mono L (show 1 ≤ i.val by omega)
      exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)

/-- The original eight cursor parameters stay available at the first header
even when the current substep relabels level zero itself. -/
theorem Substep.cursorFrame {L : Layout} {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    {m : Memory w} (run : Substep v L i j six m) (next : i.val+1 = j.val)
    (fourteen : 14 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w) :
    (Frame.data (header w L 0+6) (finalMemory v L i j m) : Fin 8 → Word w) =
      Frame.data (header w L 0+6) m := by
  funext t
  let z : Fin L.levels := ⟨0,by have := i.isLt; omega⟩
  have hroom : levelStart L 0+L.shape.scalarFields < 2^w := fit_fields L z fit
  have addr : (header w L 0+6+(t.val : Word w)).val = levelStart L 0+(6+t.val) := by
    rw [show header w L 0+6+(t.val : Word w) = header w L 0+((6+t.val : ℕ) : Word w) by
      simp [add_assoc]]
    exact address_val L 0 _ (by have := t.isLt; omega)
  change finalMemory v L i j m (header w L 0+6+(t.val : Word w)).val = _
  change _ = m (header w L 0+6+(t.val : Word w)).val
  rw [addr]
  exact run.firstScalarTail v next (6+t.val) (by omega) (by have := t.isLt; omega)

end CompressorRecords.BlockHeaderRun

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadata
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Publishing the DFS descriptor and prefix of a compressor substep

The planner emits three one-call rows. The first worker copies twelve
computed operands into the input graph header. The other two workers set
the next graph's DFS layer base and producing role. The native writer
reads its public operand bank before its first external store.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockMetadata

open BurstRAM BurstRAM.PrivateRAM PhaseRecipe RowRecipe DescriptorSpace BlockPlanner LevelFields
open scoped Fin.CommRing

variable {w : ℕ}

open SourceTransport
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (storeLog)
open _root_.OAI.Computability.VPVNP.CompressorRecords.RowRecipe (eval_cost)

open PairSimulation.TraversalRoles PairSimulation.TraversalRows

/-- The prefix word advanced by the metadata worker is precisely the
ordinary DFS address of the next layer in the selected traversal. -/
theorem next_layerBase (cap start : ℕ) (layers : List TaggedLayer) (i : Fin layers.length) :
    ((layerBase cap start layers i.val : ℕ) : Word w) +
        ((cap+2 : ℕ) : Word w)*(layers[i].layer.count : Word w) =
      ((layerBase cap start layers (i.val+1) : ℕ) : Word w) := by
  have h : layerBase cap start layers (i.val+1) = layerBase cap start layers i.val +
      (cap+2)*layers[i].layer.count := by
    simp only [layerBase,words,List.take_succ_eq_append_getElem i.isLt,List.map_append,List.map_cons,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.mul_add,Nat.add_assoc]
    rfl
  simp only [h,Nat.cast_add,Nat.cast_mul]

theorem producingRole_code {k : Type*} [_root_.Field k] {S : Compression.BlockSchedule k} {B : S.Templates}
    {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}
    (v : SelectedLevel B f hf) : (producingRole v.origin).code = (tagLevel B f hf v).code := by
  obtain ⟨a,l,b,g,X,p,o,z,bits⟩ := v
  cases o <;> rfl

end CompressorRecords.BlockMetadata

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkSelectedSlices
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interval tables of an admitted shrinking branch

The surviving sweep reads the physical term rows emitted by the fused term
verifier in precisely its dense bundle order. The source bits and rounded
pieces needed for AB slicing come from the other columns of that same
post-memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkSliceSweep

open BurstRAM Compression MotifGrid MotifBlocks MotifConversion ShrinkMotif
open scoped Classical

variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "M" => ((Fintype.card X.Base*(2^(Shrink.J a)*2^g))*2^a)*PackingData.pieceCount (2^a) (Shrink.colors a)

/-- Extra calls between term selection and slicing may update the chosen-layout
cell and scores. Equality at the ten term words suffices for the width sweep. -/
theorem terms_after (term : Word w) (stride widthBase : ℕ) (subdiv : Fin 4 → ℕ)
    (s : X.ShrinkSelection F) (prior next : Memory w)
    (ht : Terms X.packingData X.shrinkNumber sites (selectedAllocation F X s term stride widthBase subdiv)
      F X.packingWidth s prior)
    (frame : ∀ i : Fin M, ∀ j < 10, let base := Fin.ofNat (2^w) (term.val+i.val*stride)
      next (base.val+j) = prior (base.val+j)) :
    Terms X.packingData X.shrinkNumber sites (selectedAllocation F X s term stride widthBase subdiv)
      F X.packingWidth s next := by
  intro i
  obtain ⟨grid,rep,payload⟩ := ht i
  let b := Fin.ofNat (2^w) (term.val+i.val*stride)
  have read (j : ℕ) (h : j < 10) : next (b.val+j) = prior (b.val+j) := frame i j h
  exact ⟨(read 0 (by decide)) ▸ grid,(read 1 (by decide)) ▸ rep,
    fun j => (show next (b.val+2+j.val) = prior (b.val+2+j.val) by
      simpa only [Nat.add_assoc] using read (2+j.val) (by have := j.isLt; omega)) ▸ payload j⟩

end CompressorRecords.ShrinkSliceSweep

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
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

private theorem cell_val (L : Layout) {i j : ℕ} (h : levelStart L i+j < 2^w) :
    (header w L i + (j : Word w)).val=levelStart L i+j := by
  change (((levelStart L i : ℕ) : Word w)+(j : Word w)).val = _
  rw [← Nat.cast_add,Fin.val_natCast,Nat.mod_eq_of_lt h]

theorem Startup.keep {L : Layout} {n : ℕ} {m out : Memory w} (s : Startup L n m)
    (room : levelStart L 0+2 < 2^w)
    (keep : ∀ x, startupCell L x → out x=m x) : Startup L n out := by
  obtain ⟨V,D,lanes,old,number⟩ := s.counts
  refine ⟨⟨V,D,lanes,keep_counts old ?_,number⟩,
    (congrArg Fin.val (keep _ ⟨14,by decide,rfl⟩)).trans s.arena,(congrArg Fin.val (keep _ ⟨28,by decide,rfl⟩)).trans s.levels,
    (congrArg Fin.val (keep _ ⟨29,by decide,rfl⟩)).trans s.length⟩
  intro j
  rw [cell_val L (by have := j.isLt; omega)]
  apply keep _ ⟨j.val,?_,rfl⟩
  fin_cases j <;> decide

private theorem graph_keep {L : Layout} (i : Fin L.levels) {X : State a g} {m out : Memory w}
    (scalars : Scalars.Present (.terminal a) (Fintype.card X.Base) g (header w L i) m)
    (heads : HeadBank L i (IncidenceDirectory.slotCount X) m)
    (six : 6 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w)
    (keep : ∀ x, graphCell L i x → out x=m x) :
    Scalars.Present (.terminal a) (Fintype.card X.Base) g (header w L i) out ∧
      HeadBank L i (IncidenceDirectory.slotCount X) out := by
  have room := level_room L fit i
  have span : levelStart L i+6 ≤ levelStart L (i.val+1) := by
    simp only [levelStart,Nat.succ_mul,levelWords,levelHeaderWords]; omega
  refine ⟨keep_present scalars (fun j => ?_),⟨fun c => ?_,fun c => ?_⟩⟩
  · rw [cell_val L (by have := j.isLt; omega)]
    exact keep _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left j.isLt _⟩)
  · apply (keep _ (.inr ⟨Nat.le_add_right ..,?_⟩)).trans (heads.incidence c)
    unfold incidenceStart levelHeaderWords
    have := c.isLt; omega
  · apply (keep _ (.inr ⟨?_,?_⟩)).trans (heads.tables c)
    · unfold tableHead; omega
    · unfold tableHead incidenceStart levelHeaderWords
      have := c.isLt; omega

/-- Replaying the post-header kernels may install the next graph's incidence
columns and traversal metadata. Only its scalar words, pointers and six
startup words are needed to reconstruct the full current boundary. -/
theorem Current.successor {L : Layout} {n : ℕ} (v : SelectedLevel B f hf) (old new : Fin L.levels)
    {m out : Memory w} (cur : Current L old v.input n m) (next : old.val+1=new.val)
    (fields : 30 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w)
    (sub : Substep v L old new (by omega) m)
    (rep : (packedIncidence L w new (IncidenceDirectory.slotCount (v.pass.next v.term))).Represents (v.pass.next v.term) out)
    (frame : ∀ x, graphCell L new x ∨ startupCell L x → out x=finalMemory v L old new m x) :
    Current L new (v.pass.next v.term) n out := by
  have bank := (headBanks_of_substep sub (by omega) cur.heads).2
  have slots : v.outputSlots=IncidenceDirectory.slotCount (v.pass.next v.term) := by
    rw [SelectedLevel.outputSlots,SelectedLevel.outputSites,State.positions,Fintype.card_prod,
      Fintype.card_congr (bitWordFinEquiv _),Fintype.card_fin]
  obtain ⟨term,heads⟩ := graph_keep new sub.output (slots ▸ bank) (by omega) fit (fun x h => frame x (.inl h))
  obtain ⟨V,D,lanes,cnt,hpos⟩ := cur.startup.counts
  have afterStartup : Startup L n (finalMemory v L old new m) :=
    ⟨⟨V,D,lanes,keep_counts cnt sub.firstCounts,hpos⟩,
      (congrArg Fin.val (sub.firstScalarTail v next 14 (by decide) (by omega))).trans cur.startup.arena,
      (congrArg Fin.val (sub.firstScalarTail v next 28 (by decide) (by omega))).trans cur.startup.levels,
      (congrArg Fin.val (sub.firstScalarTail v next 29 (by decide) (by omega))).trans cur.startup.length⟩
  have hspan : levelStart L 0+2 ≤ levelStart L 1 := by
    simp only [levelStart,Nat.zero_mul,Nat.add_zero,Nat.one_mul,levelWords,levelHeaderWords]; omega
  have hi : 1 ≤ L.levels := by have := old.isLt; omega
  exact ⟨term,heads,rep,afterStartup.keep (hspan.trans_lt ((levelStart_mono L hi).trans_lt fit)) (fun x h => frame x (.inr h))⟩

end CompressorRecords.CurrentGraph

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCurrentGraphFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the original cursor frame at all selected boundaries -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CurrentGraph

open BurstRAM Compression DescriptorSpace BlockHeaderRun SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {L : Layout} {m out : Memory w}

theorem frame_keep (room : levelStart L 0+13 < 2^w) (same : ∀ x, frameCell L x → out x=m x) :
    (Frame.data (header w L 0+6) out : Fin 8 → Word w)=Frame.data (header w L 0+6) m := by
  funext j
  change out (header w L 0+6+(j.val : Word w)).val = m (header w L 0+6+(j.val : Word w)).val
  apply same
  have addr : (header w L 0+6+(j.val : Word w)).val=levelStart L 0+(6+j.val) := by
    rw [show header w L 0+6+(j.val : Word w)=((levelStart L 0+(6+j.val) : ℕ) : Word w) by
      simp [header,add_assoc]]
    exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
  rw [addr]
  unfold frameCell
  have := j.isLt; omega

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {f : B.Entry → R} {hf : B.IsSolution f}

theorem frame_publish (v : SelectedLevel B f hf) {old new : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    (run : Substep v L old new six m) (next : old.val+1=new.val)
    (fields : 14 ≤ L.shape.scalarFields) (fit : endAddress L < 2^w) :
    (Frame.data (header w L 0+6) (finalMemory v L old new m) : Fin 8 → Word w)=Frame.data (header w L 0+6) m :=
  run.cursorFrame v next fields fit

end CompressorRecords.CurrentGraph

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorBlockMetadataGraphFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Current-graph and startup cells preserved by the DFS metadata -/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BlockMetadata

open BurstRAM Compression DescriptorSpace CurrentGraph

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {w : ℕ} {base : Word w} {positions blocks t step : ℕ} {role : Role} {fields : Fields}
variable {m : Memory w} {oldSites : ℕ} {rs : List (Report w)}
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "i" => BlockPlanner.Script.levelsPerBlock (BlockProgram.script B)*t+step
local notation "old" => levelStart L i
local notation "new" => levelStart L (i+1)

theorem Published.graphFrame (P : Published B base positions blocks t step role fields m oldSites rs)
    (x : ℕ) (hx : graphCell L i x ∨ graphCell L (i+1) x ∨ startupCell L x) :
    after m (eventLog rs) x = m x := by
  have adv (j : ℕ) : levelStart L (j+1) = levelStart L j+levelWords L := by
    simp only [levelStart,Nat.succ_mul,Nat.add_assoc]
  have width : 66 ≤ levelWords L := by
    have sz : levelHeaderWords L=66 := rfl
    simp only [levelWords,sz]
    omega
  have next := adv i
  have tail : levelStart L (BlockPlanner.Script.levelsPerBlock (BlockProgram.script B)*t+(step+1))=new := by
    rw [← Nat.add_assoc]
  have ptr (l : ℕ) : incidenceStart L l = levelStart L l+66 := rfl
  have fields : (L).shape.scalarFields=54 := rfl
  rcases hx with h|h|⟨j,hj,rfl⟩
  · rcases h with h|h
    · apply P.outside <;> omega
    · rw [fields,ptr] at h
      apply P.outside <;> omega
  · rcases h with h|h
    · apply P.outside <;> omega
    · rw [fields,ptr] at h
      apply P.outside <;> omega
  · have floor := levelStart_mono L (Nat.zero_le i)
    by_cases zero : i=0
    · have here : old=levelStart L 0 := congrArg _ zero
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      apply P.outside <;> omega
    · have one : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr zero
      have top := levelStart_mono L one
      have first := adv 0
      change levelStart L 1 = levelStart L 0 + levelWords L at first
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      apply P.outside <;> omega

/-- The eight original cursor words survive every metadata publication,
including the first substep, whose input header is the first level. -/
theorem Published.cursorFrame (P : Published B base positions blocks t step role fields m oldSites rs)
    (x : ℕ) (hx : frameCell L x) : after m (eventLog rs) x = m x := by
  have floor := levelStart_mono L (Nat.zero_le i)
  have successor := levelStart_mono L (show i ≤ BlockPlanner.Script.levelsPerBlock (BlockProgram.script B)*t+(step+1) by omega)
  unfold frameCell at hx
  apply P.outside <;> omega

end CompressorRecords.BlockMetadata

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedDirectoryHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placement directories in the final memory of a selected branch

A pass publishes its preimage arrays and input-header fields in its own
level and advances the successor's DFS base and role. Replaying subsequent
passes preserves the completed levels, including the occurrence-specific
directory of each selected term.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedDirectoryHistory

open BurstRAM Compression DescriptorSpace PairSimulation.LocalHistory
open PairSimulation.TraversalRows PairSimulation.TraversalRoles
open scoped Fin.CommRing

variable {w : ℕ} {k A : Type*} [_root_.Field k] [CommRing A] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → A) (hf : B.IsSolution f)

variable {B f hf} {L : Layout} {base : ℕ} {raw raw' : Memory w}

variable {initial : TaggedLayer} {past : List (SelectedLevel B f hf)} {v : SelectedLevel B f hf}

private theorem layers_append (v : SelectedLevel B f hf) :
    layers B f hf initial (past++[v]) = layers B f hf initial past ++ [⟨levelLayer B f hf v,tagLevel B f hf v⟩] := by
  simp [layers]

/-- Extend the selected history by its actual pass. The new level can also
write the scheduler and the successor state. The proof only uses equality
on strictly earlier levels and the two carried words of its input header. -/
theorem Prefix.append (h : Prefix B f hf initial L base past v.input raw)
    (p : Emission L past.length v raw raw') (wide : 28 ≤ levelWords L)
    (room : levelStart L (past.length+1) ≤ base)
    (agree : ∀ x, levelsBase L ≤ x → x < levelStart L past.length → raw' x = raw x) :
    Prefix B f hf initial L base (past++[v]) (v.pass.next v.term) raw' := by
  obtain ⟨⟨P⟩,count⟩ := h
  let ls := layers B f hf initial past
  let newTag : TaggedLayer := ⟨levelLayer B f hf v,tagLevel B f hf v⟩
  have length : ls.length = past.length+1 := by simp [ls,layers]
  have here (j o : ℕ) (hj : j < past.length) (ho : o < 28) :
      raw' (levelStart L j+o) = raw (levelStart L j+o) := by
    have next := levelStart_mono L (show j+1 ≤ past.length from hj)
    have span : levelStart L j+levelWords L = levelStart L (j+1) := by
      simp only [levelStart,Nat.succ_mul,Nat.add_assoc]
    exact agree _ (by unfold levelStart; omega) (by omega)
  have oldStored (j : Fin past.length) : Stored L base j.val past[j] raw' := by
    let d := (P.dirs j).transport (m' := raw') (by
      intro x hx
      have ⟨hc,hr,_⟩ := (P.dirs j).regions
      have lower := P.lower j
      have upper := (P.within j).trans (levelStart_mono L j.isLt)
      rcases hx with hx|hx|hx <;> exact (agree x (by omega) (by omega)).symm)
    obtain ⟨hn,hc,hr,hk⟩ := P.directory j
    exact ⟨d,P.within j,P.lower j,(here j.val 21 j.isLt (by decide)).trans (P.old j),
      (here j.val 22 j.isLt (by decide)).trans hn,(here j.val 24 j.isLt (by decide)).trans hc,
      (here j.val 25 j.isLt (by decide)).trans hr,(here j.val 26 j.isLt (by decide)).trans hk⟩
  let ds (j : Fin (past++[v]).length) : Stored L base j.val (past++[v])[j] raw' := by
    by_cases old : j.val < past.length
    · simp only [Fin.getElem_fin,List.getElem_append_left old]
      exact oldStored ⟨j.val,old⟩
    · have hi : j.val < past.length+1 := by simpa using j.isLt
      have eqn : j.val = past.length := by omega
      simp only [Fin.getElem_fin]
      rw [List.getElem_concat_length eqn j.isLt,eqn]
      exact ⟨{ p.dir with inputEnd := p.dir.inputEnd.trans room },p.dir.inputEnd,p.lower,p.old,p.directory⟩
  refine ⟨⟨⟨fun j => (ds j).dir,fun j => (ds j).within,fun j => (ds j).lower,?_,?_,
    fun j => (ds j).old,fun j => (ds j).directory⟩⟩,?_⟩
  · intro j hj
    have bound : j ≤ ls.length := by simpa only [length,List.length_append,List.length_singleton] using hj
    rw [layers_append]
    change _ = (layerBase B.recordLimit base (ls++[newTag]) j : Word w)
    rw [layerBase,List.take_append_of_le_length bound]
    change _ = (layerBase B.recordLimit base ls j : Word w)
    rcases lt_trichotomy j past.length with hj|rfl|hj
    · exact (here j 14 hj (by decide)).trans (P.current j hj.le)
    · exact p.keepBase.trans (P.current _ le_rfl)
    · have hj' : j = past.length+1 := by omega
      subst j
      let i : Fin ls.length := ⟨past.length,by omega⟩
      change ls[i].layer.count = v.input.positions at count
      exact p.nextBase.trans (by rw [P.current _ le_rfl,← count]; exact BlockMetadata.next_layerBase _ _ ls i)
  · intro j
    have jfit : j.val < (ls++[newTag]).length := by simpa only [layers_append] using j.isLt
    have index : (layers B f hf initial (past++[v]))[j] = (ls++[newTag])[j.val]'jfit :=
      by simp only [Fin.getElem_fin,layers_append]; rfl
    rw [index]
    by_cases old : j.val < ls.length
    · rw [List.getElem_append_left old]
      let i : Fin ls.length := ⟨j.val,old⟩
      rcases lt_or_eq_of_le (show j.val ≤ past.length by omega) with hj|hj
      · exact (here j.val 27 hj (by decide)).trans (P.role i)
      · exact (hj ▸ p.keepRole : raw' (levelStart L j.val+27) = raw (levelStart L j.val+27)).trans (P.role i)
    · have jle : j.val < ls.length+1 := by simpa using jfit
      have jeq : j.val = ls.length := by omega
      rw [List.getElem_concat_length jeq jfit,jeq,length,p.nextRole,BlockMetadata.producingRole_code]
  · simp only [currentCount,layers_append,List.length_append,List.length_singleton]
    rw [List.getElem_concat_length (by simp [layers])]
    exact levelLayer_count B f hf v

open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)

end CompressorRecords.SelectedDirectoryHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorCurrentResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The graph and selected directory history at a calendar boundary

At each selected pass, the resident memory contains both the earlier
placement directories and the six incidence columns of the current graph.
Publishing the pass adds its occurrence to the history and installs the next
graph. Agreement on the data region carries both records to the memory of
the scheduled online worker.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.CurrentResident

open BurstRAM Compression DescriptorSpace PairSimulation.LocalHistory PairSimulation.TraversalRows
open PairSimulation.TraversalRoles BlockHeaderRun
open scoped Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockHeaderRun (fit_fields)

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) {w : ℕ}

variable {B f hf} {initial : TaggedLayer} {L : Layout} {base n a g : ℕ}
variable {initialFrame : Fin 8 → Word w} {past : List (SelectedLevel B f hf)}
variable {X : State a g} {m out : Memory w}

/-- Append one selected occurrence. Its output incidence data and its
history directory are read at the same post-memory. -/
theorem append {v : SelectedLevel B f hf}
    (h : resident B f hf initial L base n initialFrame past v.input m)
    (emission : SelectedDirectoryHistory.Emission L past.length v m out)
    (wide : 28 ≤ levelWords L) (room : levelStart L (past.length + 1) ≤ base)
    (previous : ∀ x, levelsBase L ≤ x → x < levelStart L past.length → out x = m x)
    (next : CurrentGraph.Current L (past.length + 1) (v.pass.next v.term) n out)
    (frame : Frame.data (header w L 0 + 6) out = initialFrame) :
    resident B f hf initial L base n initialFrame (past ++ [v]) (v.pass.next v.term) out := by
  exact ⟨h.1.append emission wide room previous,
    by simpa only [List.length_append, List.length_singleton] using next, frame⟩

/-- Recover the next resident graph from the concrete scalar substep, six
new incidence columns, the emitted traversal directory, and the physical
memory frame of this pass. -/
theorem append_substep {v : SelectedLevel B f hf} (old new : Fin L.levels)
    (oldAt : past.length = old.val) (newAt : old.val + 1 = new.val)
    (h : resident B f hf initial L (endAddress L) n initialFrame past v.input m)
    (fields : 30 ≤ L.shape.scalarFields) (fit : endAddress L < 2 ^ w)
    (sub : Substep v L old new (by omega) m)
    (emission : SelectedDirectoryHistory.Emission L past.length v m out)
    (columns : (packedIncidence L w new
      (IncidenceDirectory.slotCount (v.pass.next v.term))).Represents
      (v.pass.next v.term) out)
    (graph : ∀ x, CurrentGraph.graphCell L new x ∨ CurrentGraph.startupCell L x
      ∨ CurrentGraph.frameCell L x →
      out x = finalMemory v L old new m x)
    (previous : ∀ x, levelsBase L ≤ x → x < levelStart L past.length → out x = m x) :
    resident B f hf initial L (endAddress L) n initialFrame (past ++ [v])
      (v.pass.next v.term) out := by
  have current : CurrentGraph.Current L old v.input n m := by rw [← oldAt]; exact h.2.1
  have successor := current.successor v old new newAt fields fit sub columns
    (fun x hx => graph x (hx.imp_right Or.inl))
  have index : past.length + 1 = new.val := by omega
  have wide : 28 ≤ levelWords L := by unfold levelWords levelHeaderWords; omega
  have room := levelStart_mono L
    (show past.length + 1 ≤ L.levels from by rw [index]; exact new.isLt.le)
  have pos : 0 < L.levels := (Nat.zero_le _).trans_lt old.isLt
  have span := fit_fields L ⟨0, pos⟩ fit
  change levelStart L 0 + L.shape.scalarFields < 2 ^ w at span
  apply append h emission wide room previous (by rw [index]; exact successor)
  exact (CurrentGraph.frame_keep (by omega) (fun x hx => graph x (.inr (.inr hx)))).trans
    ((CurrentGraph.frame_publish v sub newAt (by omega) fit).trans h.2.2)

end CompressorRecords.CurrentResident

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedPayloadHistory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Retaining the data of each selected pass for native site reads

The completed pass owns all the tables of its input level. Its selected
output graph lives in the successor incidence bank. Later passes can
replace the successor scalars and scratch tables while preserving that
bank. Each stored occurrence keeps the memory image in which its physical
parser data was produced and an agreement on both regions.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPayloadHistory

open BurstRAM Compression DescriptorSpace SourceTransport
variable {w : ℕ} {k A : Type*} [_root_.Field k] [CommRing A] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → A) (hf : B.IsSolution f)

private theorem array_mono (L : Layout) : Monotone (arrayBase L) := by
  intro i j h
  exact Nat.add_le_add_right (Nat.add_le_add_right (levelStart_mono L h) _) _

private theorem array_before (L : Layout) (i : ℕ) : arrayBase L i ≤ levelStart L (i+1) := by
  simp only [arrayBase,incidenceStart,levelStart,levelWords,Nat.succ_mul,Nat.add_assoc]
  omega

/-- Earlier payloads occupy addresses below the final state's first scratch
table, including the last producing pass's successor incidence. -/
theorem cells_interval {L : Layout} {i n x : ℕ} (hi : i < n) (hx : Cells L i x) :
    levelsBase L ≤ x ∧ x < arrayBase L n := by
  have low (j : ℕ) : levelsBase L ≤ levelStart L j := Nat.le_add_right ..
  have high : levelStart L n ≤ arrayBase L n := by unfold arrayBase incidenceStart; omega
  have edge := levelStart_mono L (show i+1 ≤ n from hi)
  rcases hx with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨(low i).trans a,b.trans_le (edge.trans high)⟩
  · exact ⟨(low _).trans ((Nat.le_add_right ..).trans a),b.trans_le (array_mono L hi)⟩

/-- At the very next pass only its input pointer and incidence bank can
overlap a previous payload. Every older successor already precedes it. -/
theorem cells_before_or_input {L : Layout} {i n x : ℕ} (hi : i < n) (hx : Cells L i x) :
    (levelsBase L ≤ x ∧ x < levelStart L n) ∨ GraphCells L n x := by
  have low := (cells_interval hi hx).1
  rcases hx with ⟨_,b⟩|h
  · exact Or.inl ⟨low,b.trans_le (levelStart_mono L hi)⟩
  · rcases eq_or_lt_of_le (show i+1 ≤ n from hi) with e|e
    · exact Or.inr (e ▸ h)
    · exact Or.inl ⟨low,h.2.trans_le ((array_before L _).trans (levelStart_mono L e))⟩

variable {B f hf} {L : Layout} {data : Data (w := w) B f hf} {past : List (SelectedLevel B f hf)}
variable {m m' : Memory w} {v : SelectedLevel B f hf}

/-- Capture the completed level and retain the selected parser data for
every older occurrence, including the immediately preceding output graph. -/
theorem Past.append (h : Past B f hf L data past m)
    (emitted : data past.length v m')
    (older : ∀ x, levelsBase L ≤ x → x < levelStart L past.length → m' x = m x)
    (input : Agree (GraphCells L past.length) m m') :
    Past B f hf L data (past++[v]) m' := by
  intro j
  by_cases old : j.val < past.length
  · obtain ⟨source,p,same⟩ := h ⟨j.val,old⟩
    simp only [Fin.getElem_fin,List.getElem_append_left old]
    refine ⟨source,p,fun x hx => (same x hx).trans ?_⟩
    rcases cells_before_or_input old hx with ⟨lo,hi⟩|live
    · exact (older x lo hi).symm
    · exact input x live
  · have bound : j.val < past.length+1 := by simpa using j.isLt
    have eqn : j.val = past.length := by omega
    simp only [Fin.getElem_fin]
    rw [List.getElem_concat_length eqn j.isLt,eqn]
    exact ⟨m',emitted,fun _ _ => rfl⟩

end CompressorRecords.SelectedPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorDetailedResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected payloads at a compressor boundary

The current incidence graph and placement directories share their memory
with the parser data produced by earlier passes. Appending a selected pass
retains its post-memory as the new snapshot. For older snapshots, only the
completed levels and the current graph's pointer and incidence bank need
to agree with the previous boundary.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.DetailedResident

open BurstRAM Compression DescriptorSpace PairSimulation.LocalHistory PairSimulation.TraversalRows
open PairSimulation.TraversalRoles
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) {w : ℕ}

variable {B f hf} {initial : TaggedLayer} {L : Layout} {base n a g : ℕ}
variable {initialFrame : Fin 8 → Word w} {data : SelectedPayloadHistory.Data (w := w) B f hf}
variable {past : List (SelectedLevel B f hf)} {X : State a g} {m out : Memory w}

/-- Both the newly published graph and its parser data are read from the
same post-memory. The predecessor frame keeps the last pass's output graph
as well as the full data of strictly earlier levels. -/
theorem append {v : SelectedLevel B f hf}
    (h : resident B f hf initial L base n initialFrame data past v.input m)
    (next : CurrentResident.resident B f hf initial L base n initialFrame
      (past ++ [v]) (v.pass.next v.term) out)
    (emitted : data past.length v out)
    (previous : ∀ x, levelsBase L ≤ x → x < levelStart L past.length → out x = m x)
    (input : SourceTransport.Agree (SelectedPayloadHistory.GraphCells L past.length) m out) :
    resident B f hf initial L base n initialFrame data (past ++ [v]) (v.pass.next v.term) out :=
  ⟨next, h.2.append emitted previous input⟩

end CompressorRecords.DetailedResident

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleAbsolute
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Installing absolute motif identifiers after the width and AB scans

The old gathered-key rectangle is available after ranking. The final scan
reads the retained classifier keys, owners and ranks, and replaces the two
halves of this rectangle with the thick auxiliary words and dense CD arc IDs.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBundlePlan

open BurstRAM PrimedStackRAM Compression Compression.PackingData BundleKeys BundleWidthScatter
open scoped Classical Fin.CommRing

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : ShrinkInput.Run X T start m)

local notation "Z" => ShrinkInput.plan X start
local notation "A" => ShrinkRankSpace.Shape.A (ShrinkInput.plan X start)
local notation "p" => absoluteBank Z w
local notation "cols" => MotifAbsolute.columns (absoluteBank Z w)
local notation "arcOrder" => BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex

/-- The old classifier and rank cells still contain the data for each original
outgoing port. The width and AB stages all ran above these addresses. -/
theorem absolute_inputs (fit : (Z).stop < 2^w) :
    MotifAbsolute.Inputs X.slots X.baseIndex p r.post X.shrinkNumber X.shrinkOrder := by
  have val := (Z).values T (ShrinkInput.placementBank X T start) Fintype.card_pos fit
  have space := absolute_layout X (start := start) fit
  have endBefore (t : Fin 3) : (cols (t.castAdd 2)).val+A ≤ ShrinkInput.widthBase X start := by
    change _ ≤ (Z).ranks+A
    fin_cases t
    · change (Fin.ofNat (2^w) (Z).owner).val+A ≤ _
      rw [show (Fin.ofNat (2^w) (Z).owner).val = _ from val.owner]
      apply Nat.add_le_add_right
      unfold ShrinkRankSpace.Shape.owner ShrinkRankSpace.Shape.ranks ShrinkRankSpace.Shape.gathered
        ShrinkRankSpace.Shape.ids ShrinkRankSpace.Shape.counts
      omega
    · change (Fin.ofNat (2^w) (Z).ranks).val+A ≤ _
      rw [val.ranks]
    · change (Fin.ofNat (2^w) (Z).key).val+A ≤ _
      rw [show (Fin.ofNat (2^w) (Z).key).val = _ from val.key]
      apply Nat.add_le_add_right
      unfold ShrinkRankSpace.Shape.key ShrinkRankSpace.Shape.ranks ShrinkRankSpace.Shape.gathered
        ShrinkRankSpace.Shape.ids ShrinkRankSpace.Shape.counts
      omega
  have read (t : Fin 3) (e : OldArc X.Base a g) :
      r.post (source cols t (arcWord arcOrder e)).val =
        r.rankPost ((cols (t.castAdd 2)).val + (arcOrder e).val) := by
    have hi : (arcOrder e).val < A := (arcOrder e).isLt
    have hb := endBefore t
    have hr := space.sourceFits t
    rw [source,arcWord,Fin.val_add,Fin.val_ofNat,Nat.add_mod_mod,Nat.mod_eq_of_lt (by omega)]
    exact r.afterRank _ (by omega)
  constructor
  · intro e; rw [read]
    exact r.ranking.owners e
  · intro e; rw [read]
    by_cases h : X.packingData.thick (sourcePosition e) ∧ X.packingData.thick (sourcePosition (X.packingData.actual e))
    · let x : X.packingData.ThickFiber e.1 := ⟨⟨e,h⟩,rfl⟩
      rw [show rankOf X.packingData X.shrinkNumber X.shrinkOrder e = (X.shrinkOrder e.1 x).val from
        rank_thick X.packingData X.shrinkNumber X.shrinkOrder x]
      exact r.ranking.thick _ x
    · let y : X.packingData.Motif := ⟨e,h⟩
      let x : X.packingData.MotifFiber (X.packingData.bundle y) := ⟨y,rfl⟩
      rw [show rankOf X.packingData X.shrinkNumber X.shrinkOrder e = (X.shrinkNumber _ x).val from
        rank_motif X.packingData X.shrinkNumber X.shrinkOrder x]
      exact r.ranking.motifs _ x
  · intro e; rw [read]
    have hk := r.ranking.ranked.keys e.val
    rw [show BundleRAM.bothThick X.slots X.baseIndex e.val = false from decide_eq_false e.property] at hk
    exact hk

end CompressorRecords.ShrinkBundlePlan

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkBundleFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reusing the gathered-key rectangle

After ranking, the sorted widths and their starts are above the gathered-key
rectangle. The old incidence, greedy assignments and preliminary placements
are below it. All these tables survive when the absolute motif directory
replaces the gathered keys.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression ShrinkRankSpace
open scoped Classical

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
local notation "Z" => plan X start

namespace Run

variable {m : Memory w} (r : Run X T start m)

/-- An absolute-ID pass can be followed by a demand or term pass which
writes into higher addresses. All the input readbacks still hold. -/
theorem keepAbsoluteThenTerms {abs out : Memory w}
    (frameAbs : ∀ z, z < (Z).gathered ∨ (Z).ranks ≤ z → abs z = r.post z)
    (stride : ℕ) (room : termEnd X start stride < 2^w)
    (frameTerms : ∀ z < stop X start, out z = abs z) : Retained X T start out := by
  have endRoom : stop X start < 2^w := by unfold termEnd at room; omega
  have lo : (Z).gathered ≤ stop X start := by
    change (Z).gathered ≤ (Z).gathered+(Z).rectangleSize+(Z).A+6*((Z).B*(Z).Q)+2*(Z).B
    omega
  obtain ⟨inc,place,dir⟩ := r.keepGeometry endRoom fun z hz ↦
    (frameTerms z (hz.trans_le lo)).trans (frameAbs z (.inl hz))
  have absRows := (r.keepAbsoluteFrame endRoom frameAbs).stored
  have earlier := (termLayout X T start stride room).2.1
  have hd : (demandHead (w := w) X start).val = stop X start := Nat.mod_eq_of_lt endRoom
  rw [hd] at earlier
  exact ⟨inc,place,dir,ShrinkDemandFrame.retain absRows earlier frameTerms⟩

end Run

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOutputRetained
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Retaining the selected preimages below the output workspace

Each packed site's child ordinal is strictly below the common capacity
of a preimage row. Preserving memory through the end of the contiguous
count and row tables therefore preserves the full preimage directory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkOutput

open Compression BurstRAM
open scoped Classical

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (term stride : Word w)

theorem preimages_retained {layout : Bool} {before after : Memory w}
    (h : ShrinkPreimages.Directory X layout (SelectedFinish.counts X term stride) (SelectedFinish.rows X term stride) before)
    (frame : ∀ j < SelectedFinish.stop X term stride, after j = before j) :
    ShrinkPreimages.Directory X layout (SelectedFinish.counts X term stride) (SelectedFinish.rows X term stride) after := by
  have length (v : Shrink.Packed X.Base a g) : (ShrinkPreimages.children X layout v).length = ShrinkPreimages.capacity a := by
    change Fintype.card {x : Shrink.Old X.Base a g // v = X.packingData.placement layout x} = _
    exact (Fintype.card_congr (Equiv.subtypeEquivRight (fun _ => eq_comm))).trans
      (X.packingData.card_placement (by omega) layout v)
  have hcount : (SelectedFinish.counts X term stride).val ≤ SelectedFinish.countStart X term stride := Nat.mod_le ..
  have hrow : (SelectedFinish.rows X term stride).val ≤ SelectedFinish.rowStart X term stride := Nat.mod_le ..
  constructor
  · intro v
    have idx : (Shrink.packedIndex X.baseIndex v).val < ShrinkPreimages.newCount X := (Shrink.packedIndex X.baseIndex v).isLt
    rw [frame]; exact h.count v
    unfold SelectedFinish.stop SelectedFinish.rowStart; omega
  · intro v j
    have hj := j.isLt.trans_le (length v).le
    have hi := Nat.mul_le_mul_right (ShrinkPreimages.capacity a) (Shrink.packedIndex X.baseIndex v).isLt
    rw [Nat.succ_mul] at hi
    change _ ≤ ShrinkPreimages.newCount X * ShrinkPreimages.capacity a at hi
    rw [← ShrinkPreimages.oldCount_eq X] at hi
    rw [frame]; exact h.child v j
    unfold SelectedFinish.stop; omega

end CompressorRecords.ShrinkOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A shrinking pass on the represented RAM wire graph

The deterministic prefix ends at the actual term-chooser entry. Every admissible
term stream induces one chosen layout, its role and child lists, and a subsequent
width and slot construction. The last memory represents the precise next
compression state on the same branch. The computation retains the immediate
old-site preimages used by the backward history evaluator.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBranch

open Compression BurstRAM ShrinkMotif
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a b g w : ℕ} {δ : ℝ} (X : State a (packingLaneBits a g))
variable (ready : ShrinkMotif.Ready (2^a) (Shrink.colors a) (2^b) δ)
variable (T : IncidenceDirectory w) (start : ℕ) (stride selectors : Word w) (cap : ℕ)

local notation "Z" => ShrinkInput.plan X start
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "ids" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X start) w
local notation "keepEnd" => SelectedFinish.stop X (ShrinkInput.termHead (w := w) X start) stride

private theorem absolute_room (room : ShrinkInput.termEnd X start stride.val < 2^w) :
    (ids).val + ShrinkOutput.motifCount X ≤ keepEnd := by
  have h₀ : (ids).val ≤ (Z).gathered+(Z).B*(Z).Q := Nat.mod_le ..
  have hr : (Z).gathered + (Z).B*(Z).Q + (Z).B*(Z).Q = (Z).ranks := by
    change _ = (Z).gathered+(2*(Z).B)*(Z).Q
    ring
  have hc : ShrinkOutput.motifCount X = (Z).B*(Z).Q := rfl
  have h₁ : (Z).ranks ≤ ShrinkInput.stop X start := by
    change (Z).ranks ≤ (Z).ranks+(Z).A + _ + _
    omega
  have h₂ : ShrinkInput.stop X start ≤ (term).val := by
    unfold ShrinkInput.termEnd at room
    change _ ≤ (_+_ : ℕ) % 2^w
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h₃ : (term).val ≤ keepEnd := by
    unfold SelectedFinish.stop SelectedFinish.rowStart SelectedFinish.countStart SelectedArena.endAddr
      SelectedArena.roleBase SelectedArena.placementBase SelectedArena.origin
    omega
  rw [hc]
  omega

end CompressorRecords.ShrinkBranch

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
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkScheduledTail
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The three terminal DFS publication windows of a shrink

Starting at the actual memory after the slot construction, the metadata
writer emits its twelve old-header operands and two successor words. The
term and data writers then fill eighteen old-header words. Each report is
from the installed phase at its chronological ordinal.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledTail

open BurstRAM DescriptorSpace BlockPlanner PhaseRecipe Schedule Compression SourceOnline SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (base : Word w) (positions blocks t cap : ℕ) (i : Fin S.steps)
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "first" => Script.levelsPerBlock prog * t
local notation "oldHead" => levelStart L (first+i.val)
local notation "newHead" => levelStart L (first+(i.val+1))
local notation "Packet₀" => SourceOnline.Packet prog w

variable {g : ℕ} (X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g)) (m : Memory w)

private theorem header_gap : oldHead+66 ≤ newHead := by
  have size : levelHeaderWords L = 66 := rfl
  rw [show first+(i.val+1)=(first+i.val)+1 by omega]
  simp only [levelStart,Nat.succ_mul,levelWords,size]
  omega

variable {B base positions blocks t cap i X m}

theorem Result.outside {ms ps : List Packet₀} (r : Result B base positions blocks t cap i X m ms ps) (x : ℕ)
    (metaOutside : x < oldHead+15 ∨ oldHead+27 ≤ x) (headOutside : x < oldHead+36 ∨ oldHead+54 ≤ x)
    (baseOutside : x ≠ newHead+14) (roleOutside : x ≠ newHead+27) :
    post m ps x = m x := by
  rw [r.image]
  have d := r.published.dataGroup.source.outside x (by unfold PublishedHeads.Outside; omega)
  have h := r.published.termGroup.source.outside x (by unfold PublishedHeads.Outside; omega)
  exact d.trans (h.trans (r.baseFields.outside x metaOutside baseOutside roleOutside))

theorem Result.earlier {ms ps : List Packet₀} (r : Result B base positions blocks t cap i X m ms ps)
    (x : ℕ) (hx : x < oldHead) : post m ps x = m x := by
  have := header_gap B base positions blocks t i
  apply r.outside <;> omega

/-- Both this level's packed tables and the successor's canonical packed
incidence region lie outside the two scalar publication blocks. -/
theorem Result.old_data {ms ps : List Packet₀} (r : Result B base positions blocks t cap i X m ms ps)
    (x : ℕ) (lo : oldHead+54 ≤ x) (hi : x < newHead) : post m ps x = m x := by
  apply r.outside <;> omega

theorem Result.next_data {ms ps : List Packet₀} (r : Result B base positions blocks t cap i X m ms ps)
    (x : ℕ) (lo : newHead+28 ≤ x) : post m ps x = m x := by
  have := header_gap B base positions blocks t i
  apply r.outside <;> omega

end CompressorRecords.ShrinkScheduledTail

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairNodeChildPublishedDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The child decoder's directory in the published DFS level

The retained row base occupies scalar 14. The metadata writer publishes the
row stride, old degree, argument arena and stride, inverse-incidence pointer
and width pointer in scalars 15 through 20. These seven consecutive words
are the operand bank read by the native child header.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.NodeArguments.ChildScan

open BurstRAM CompressorRecords BlockMetadata
open scoped Fin.CommRing

variable {w : ℕ}

/-- The first six metadata operands after the retained row pointer are the
six remaining words consumed by the child decoder. -/
theorem directory_of_payload (m : Memory w) (a older cap slots n oldSites head : ℕ)
    (T : IncidenceDirectory w) (placement : Placement) (fit : head + 20 < 2 ^ w)
    (start : m (head + 14) = (older : Word w))
    (published : ∀ j : Fin 12, m (head + 15 + j.val) =
      (payload cap slots (2 ^ a) n T.actualIn.val T.width.val oldSites placement j : Word w)) :
    (directory a older cap ⟨n, frameStride slots n⟩ T).Stored m ((head : Word w) + 14) := by
  intro j
  rw [field_address head fit j]
  cases j using Fin.cases with
  | zero => exact start
  | succ j =>
    have h := published (j.castAdd 6)
    change m (head + 15 + j.val) = _ at h
    rw [show head + 14 + j.succ.val = head + 15 + j.val by simp only [Fin.val_succ]; omega, h]
    fin_cases j <;> simp [payload, directory, ChildHeader.Fields.words]

open DescriptorSpace TraversalRoles

end PairSimulation.NodeArguments.ChildScan

namespace CompressorRecords.BlockMetadata

open BurstRAM Compression DescriptorSpace BlockPlanner Schedule ShrinkBlockInputs
open PairSimulation.NodeArguments PairSimulation.NodeArguments.ChildScan
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
  {w g : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (T : IncidenceDirectory w) (start : ℕ)
  (base : Word w) (positions blocks t : ℕ)

local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog scr)) base
local notation "pub" => Ports.data pt
local notation "first" => Script.levelsPerBlock scr * t
local notation "st" => (levelStart L first : Word w)
local notation "head" => levelStart L (first + i.val)

private theorem Published.keeps_row_base {step oldSites : ℕ} {role : Role} {fields : Fields}
    {m : Memory w} {rs : List (Report w)}
    (P : Published B base positions blocks t step role fields m oldSites rs) :
    after m (eventLog rs) (levelStart L (first + step) + 14) =
      m (levelStart L (first + step) + 14) := by
  have next : levelStart L (first + (step + 1)) = levelStart L (first + step) + levelWords L := by
    unfold levelStart
    ring
  have wide : 66 ≤ levelWords L := by
    have h : levelHeaderWords L = 66 := rfl
    simp only [levelWords, h]
    omega
  exact P.outside _ (Or.inl (by omega)) (by rw [next]; omega) (by rw [next]; omega)

/-- The actual three selected metadata publications give the child directory
in their post-memory. Scalar 14 is inherited from the preceding publication. -/
theorem Published.shrink_child_directory {m : Memory w} {rs : List (Report w)}
    (P : Published B base positions blocks t i.val .shrink (shrinkFields B i) m
      (ShrinkPreimages.oldCount X) rs)
    (header : ShrinkHeaderReads.Header i X T start L first m)
    (entry : LevelFields.Entry L first pub st m) (termFits : ShrinkInput.termEnd X start 10 < 2 ^ w)
    (rows : m (pt).rows.val = (directoryRows L : Word w))
    (n older : ℕ) (nCell : m (levelStart L 0 + 29) = (n : Word w))
    (rowBase : m (head + 14) = (older : Word w)) :
    (directory (a i) older B.recordLimit ⟨n, frameStride (slotDegree S) n⟩ T).Stored
      (after m (eventLog rs)) ((head : Word w) + 14) := by
  apply directory_of_payload _ _ _ _ _ _ (ShrinkPreimages.oldCount X) _ _
    (shrinkPlacement i X start) (by have := header.room; omega)
  · exact (P.keeps_row_base B base positions blocks t).trans rowBase
  · exact P.shrink_payload B i X T start base positions blocks t header entry termFits rows n nCell

end CompressorRecords.BlockMetadata

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedChildDirectory
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The seven child-scan operands at a selected level

The child decoder reads its old-level directory in one contiguous block
at scalar 14. The following six scalar words come from the pass metadata
packet. Its first word is the carried DFS base, supplied at traversal by
the chronological directory history.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedChildDirectory

open BurstRAM Compression DescriptorSpace PairSimulation.NodeArguments PairSimulation.NodeArguments.ChildScan
open BlockPlanner Schedule
open scoped Fin.CommRing

variable {w a g : ℕ} {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable (L : Layout) (i n : ℕ) (X : State a g) (m : Memory w)

variable {B L i n X m} {out : Memory w}

open _root_.OAI.Computability.VPVNP.PairSimulation.NodeArguments.ChildScan (field_address)

variable {workspace : Word w} {positions blocks t : ℕ}
local notation "prog" => BlockProgram.script B
local notation "layout" => BlockProgram.layout B workspace.val positions blocks
local notation "pt" => Workspace.ports (arity (Script.catalog prog)) workspace
local notation "pub" => Ports.data pt
local notation "first" => Script.levelsPerBlock prog*t
local notation "st" => (levelStart layout first : Word w)

private theorem layout_width : 20 < levelWords layout := by
  change 20 < 66+_+_
  omega

open _root_.OAI.Computability.VPVNP.CompressorRecords (BlockMetadata.Published.keeps_row_base)

section Shrink

variable {j : Fin S.steps} {r : ℕ} {Y : State (ShrinkBlockInputs.a j) (packingLaneBits (ShrinkBlockInputs.a j) r)}
local notation "cur" => first+j.val
local notation "old" => packedIncidence layout w cur (Y.positions*2^(ShrinkBlockInputs.a j))

/-- The actual shrinking metadata writer publishes the old child directory. -/
theorem Stored.of_shrink {start : ℕ} {rs : List (Report w)}
    (p : BlockMetadata.Published B workspace positions blocks t j.val .shrink (BlockMetadata.shrinkFields B j)
      m (ShrinkPreimages.oldCount Y) rs)
    (header : ShrinkHeaderReads.Header j Y old start layout first m)
    (entry : LevelFields.Entry layout first pub st m) (termFits : ShrinkInput.termEnd Y start 10 < 2^w)
    (rows : m (pt).rows.val = (directoryRows layout : Word w))
    (nCell : m (levelStart layout 0+29) = (n : Word w)) :
    Stored B layout cur n Y (after m (eventLog rs)) := by
  refine ⟨by have := header.room; omega,layout_width,fun older rowBase => ?_⟩
  apply p.shrink_child_directory B j Y old start workspace positions blocks t header entry termFits rows n older nCell
  exact (BlockMetadata.Published.keeps_row_base B workspace positions blocks t p).symm.trans rowBase

/-- The shrinking term and data publishers follow the metadata writer in
the same pass and preserve all seven child-scan operands. -/
theorem Stored.of_shrink_tail {cap start : ℕ} {ms ps : List (SourceOnline.Packet prog w)}
    (tail : ShrinkScheduledTail.Result B workspace positions blocks t cap j Y m ms ps)
    (header : ShrinkHeaderReads.Header j Y (packedIncidence layout w cur (DemandRAM.oldCount Y)) start layout first m)
    (pitch : m (pub 1-1).val = (levelWords layout : Word w)) (termFits : ShrinkInput.termEnd Y start 10 < 2^w)
    (rows : m (pt).rows.val = (directoryRows layout : Word w))
    (nCell : m (levelStart layout 0+29) = (n : Word w)) :
    Stored B layout cur n Y (SourceOnline.post m ps) := by
  have count : DemandRAM.oldCount Y = Y.positions*2^(ShrinkBlockInputs.a j) := by
    rw [State.positions,Fintype.card_prod,Fintype.card_congr (bitWordFinEquiv _),Fintype.card_fin]
  have metadata := Stored.of_shrink tail.baseFields (count ▸ header) ⟨rfl,pitch⟩ termFits rows nCell
  exact metadata.keep (fun x _ hi => tail.metaCell x (Or.inl (by omega)))

end Shrink

end CompressorRecords.SelectedChildDirectory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorSelectedPayloadFrames
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frames of the native groups used by the selected payload history

The old incidence bank remains readable during scalar publication,
scratch-array scans, and the final term/data header writes. Consecutive
group frames compose in the actual intermediate memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.SelectedPayloadHistory

open BurstRAM Compression DescriptorSpace SourceTransport
open scoped Fin.CommRing

variable {w : ℕ} {L : Layout} {i : ℕ} {m n out : Memory w}

theorem InputFrame.trans (h : InputFrame L i m n) (h' : InputFrame L i n out) :
    InputFrame L i m out :=
  ⟨fun x lo hi => (h'.earlier x lo hi).trans (h.earlier x lo hi),
    fun x hx => (h.graph x hx).trans (h'.graph x hx)⟩

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
variable {f : B.Entry → R} {hf : B.IsSolution f} {v : SelectedLevel B f hf}

open _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedPayloadHistory (array_before)

theorem InputFrame.substep {i j : Fin L.levels} {six : 6 ≤ L.shape.scalarFields}
    (p : BlockHeaderRun.Substep v L i j six m) (next : i.val+1 = j.val) :
    InputFrame L i.val m (BlockHeaderRun.finalMemory v L i j m) := by
  refine ⟨fun x _ hi => p.before v next x hi,?_⟩
  have bound := array_before L i
  rw [next] at bound
  intro x hx
  obtain ⟨lo,hi⟩ := hx
  exact (p.outside x (.inr (by omega)) (.inl (by omega)) (.inl (by omega))).symm

variable {base : Word w} {positions blocks t step : ℕ}
local notation "plan" => BlockProgram.script B
local notation "layout" => BlockProgram.layout B base.val positions blocks
local notation "first" => BlockPlanner.Script.levelsPerBlock plan*t

theorem InputFrame.shrinkTail {j : Fin S.steps} {g cap : ℕ}
    {X : State (ShrinkBlockInputs.a j) (packingLaneBits (ShrinkBlockInputs.a j) g)} {ms ps}
    (r : ShrinkScheduledTail.Result B base positions blocks t cap j X m ms ps) :
    InputFrame layout (first+j.val) m (SourceOnline.post m ps) := by
  have bound := array_before layout (first+j.val)
  rw [Nat.add_assoc] at bound
  exact ⟨fun x _ hx => r.earlier x hx,fun x hx => (r.old_data x hx.1 (hx.2.trans_le bound)).symm⟩

end CompressorRecords.SelectedPayloadHistory

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkCurrentResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The resident boundary after a shrinking pass

The three final publication groups install the old-level directory operands
and successor DFS fields. Their writes leave the canonical successor
incidence columns, previously recorded levels and original cursor frame
available to the next calendar interval.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledTail

open BurstRAM Compression DescriptorSpace BlockPlanner SourceOnline BlockHeaderRun
open SelectedDirectoryHistory PairSimulation.TraversalRows PairSimulation.TraversalRoles
open PairSimulation.LocalHistory
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
variable {f : B.Entry → R} {hf : B.IsSolution f} {i : Fin S.steps} {w g : ℕ}
variable {X : State (ShrinkBlockInputs.a i) (packingLaneBits (ShrinkBlockInputs.a i) g)}
variable {sel : SelectedScore.Selection B X} {tape : List Bool}
variable {workspace : Word w} {positions blocks t cap n : ℕ} {m : Memory w}
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B workspace.val positions blocks
local notation "first" => Script.levelsPerBlock scr * t
local notation "cur" => first + i.val
local notation "head" => levelStart L cur
local notation "nxt" => levelStart L (cur + 1)
local notation "v" => shrinkLevel B f hf i X sel tape
variable {ms ps : List (Packet (BlockProgram.script B) w)}
variable (r : Result (g := g) B workspace positions blocks t cap i X m ms ps)

include r

/-- The final 21 packets retain the scalar and pointer fields of the new
graph together with the first-level counts and original eight inputs. -/
theorem Result.graph_frame (x : ℕ)
    (hx : CurrentGraph.graphCell L (cur + 1) x ∨ CurrentGraph.startupCell L x
      ∨ CurrentGraph.frameCell L x) :
    post m ps x = m x := by
  have floor := levelStart_mono L (Nat.zero_le cur)
  have gap : head + 66 ≤ nxt := room_between
  have tail : x < head + 36 ∨ head + 54 ≤ x := by
    rcases hx with g | s | h
    · rcases g with h | h <;> exact .inr (by omega)
    · obtain ⟨j, hj, rfl⟩ := s
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      exact .inl (by omega)
    · unfold CurrentGraph.frameCell at h
      exact .inl (by omega)
  apply (r.metaCell x tail).trans
  rcases hx with h|h|h
  · exact r.baseFields.graphFrame x (.inr (.inl h))
  · exact r.baseFields.graphFrame x (.inr (.inr h))
  · exact r.baseFields.cursorFrame x h

/-- Extend the selected history in the native post-memory. The pre-tail
frame permits writes to the six old-level resident heads at offsets 30–35
and to the new incidence columns installed by the slot stage. -/
theorem Result.advance {initial : TaggedLayer} {initialFrame : Fin 8 → Word w}
    {past : List (SelectedLevel B f hf)}
    {before : Memory w} (old new : Fin (L).levels) (atOld : old.val = cur)
    (next : old.val + 1 = new.val)
    (index : past.length = old.val)
    (stored : CurrentResident.resident B f hf initial L (endAddress L) n initialFrame past X before)
    (sub : Substep v L old new (by change 6 ≤ 54; decide) before)
    (fit : endAddress L < 2 ^ w)
    (slots : IncidenceDirectory.slotCount ((v).pass.next (v).term) ≤ slotCapacity L)
    (columns : (packedIncidence L w new
      (IncidenceDirectory.slotCount ((v).pass.next (v).term))).Represents
      ((v).pass.next (v).term) m)
    (emitted : Emission L cur v m (post m ps))
    (throughSlots : ∀ x, levelStart L 0 ≤ x → x < head + 30 ∨ CurrentGraph.graphCell L (cur + 1) x →
      m x = finalMemory v L old new before x) :
    CurrentResident.resident B f hf initial L (endAddress L) n initialFrame (past ++ [v])
      ((v).pass.next (v).term) (post m ps) := by
  have newAt : new.val = cur + 1 := by omega
  have ix : past.length = cur := index.trans atOld
  have gap : head + 66 ≤ nxt := room_between
  have floor := levelStart_mono L (Nat.zero_le cur)
  have nextEq : levelStart L (first + (i.val + 1)) = nxt := by rw [Nat.add_assoc]
  have headEq : levelStart L old = head := congrArg _ atOld
  have newEq : levelStart L new = nxt := congrArg _ newAt
  have keepOld (j : ℕ) (hj : j = 14 ∨ j = 27) : m (head + j) = before (head + j) := by
    apply (throughSlots _ (by omega) (.inl (by omega))).trans
    apply sub.outside <;> first | exact .inr (by omega) | exact .inl (by omega)
  apply CurrentResident.append_substep old new index next stored (by change 30 ≤ 54; decide) fit sub
  · rw [ix]
    exact emitted.prepend (keepOld 14 (.inl rfl)) (keepOld 27 (.inr rfl))
  · apply CurrentGraph.incidence_keep L new _ fit slots columns
    intro x lo _
    have h : incidenceStart L new = nxt + 66 := by rw [newAt]; rfl
    exact r.next_data x (by omega)
  · intro x hx
    rw [newAt] at hx
    apply (r.graph_frame x hx).trans
    rcases hx with h|⟨j, hj, rfl⟩|h
    · have ge : nxt ≤ x := by rcases h with h|h <;> omega
      exact throughSlots x (by omega) (.inr h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      exact throughSlots _ (by omega) (.inl (by omega))
    · unfold CurrentGraph.frameCell at h
      exact throughSlots _ (by omega) (.inl (by omega))
  · intro x lo hi
    rw [ix] at hi
    have floor' : levelStart L 0 ≤ x := by
      simpa only [levelStart, Nat.zero_mul, Nat.add_zero] using lo
    exact (r.earlier x hi).trans
      ((throughSlots x floor' (.inl (by omega))).trans (sub.before v next x (by omega)))

end CompressorRecords.ShrinkScheduledTail

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkResidentInterval
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Inputs retained in table zero across the hidden and map publications

Publishing six resident-directory heads changes cells in the old level header.
Every input of the two interval calendars is nevertheless in table zero,
from the sorted demand columns through the selected child-directory rows.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkOutput

open Compression BurstRAM ShrinkBlockInputs ShrinkSliceSweep TermScores SlotLevel ShrinkSlots
open scoped Classical Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockSlices (columns_after)
open _root_.OAI.Computability.VPVNP.CompressorRecords.BlockSlices (before_width)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (T : IncidenceDirectory w) (start : ℕ)
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "ids" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X start) w
local notation "keepEnd" => SelectedFinish.stop X term (10 : Word w)
local notation "role" => SelectedArena.roleBase X term (10 : Word w)
local notation "wb" => ShrinkInput.widthBase X start
local notation "z" => ShrinkInput.plan X start
local notation "cd" => ShrinkInput.cdBank X T start

set_option maxHeartbeats 1400000 in
theorem Resident.above {width : ℕ} {mem out : Memory w}
    (h : Resident B i X sel term 10 ids T start width mem)
    (room : ShrinkInput.termEnd X start 10 < 2^w) (selected : keepEnd ≤ 2^w)
    (same : ∀ x, start ≤ x → out x = mem x) :
    Resident B i X sel term 10 ids T start width out := by
  have termLow := ScorePackets.start_le_term i X start room
  have hwidth := before_width i X start
  have col := columns_after i X T start room
  have q := (z).values T (ShrinkInput.placementBank X T start) Fintype.card_pos
    (show (z).stop < 2^w by change wb < 2^w; change wb+_+_+_+_ < 2^w at room; omega)
  let block := (z).B*(ShrinkRankSpace.Shape.collectBank z w 4).val
  have blockEq : block = (z).B*(z).Q := by dsimp [block]; rw [q.stride]
  have inputFit : wb+6*((z).B*(z).Q)+2*(z).B < 2^w := by
    change wb+6*((z).B*(z).Q)+2*(z).B+_+_ < 2^w at room; omega
  have cd₂ : (cd 2).val = wb+block := by
    change (wb%(2^w)+block)%(2^w) = _
    rw [Nat.mod_eq_of_lt (show wb<2^w by omega),Nat.mod_eq_of_lt (by omega)]
  have cd₃ : (cd 3).val = wb+2*block+block := by
    change (wb+2*block+block)%(2^w) = _
    exact Nat.mod_eq_of_lt (by omega)
  have keep (p i j : ℕ) (hp : start ≤ p) : (out (p+i+j)).val = (mem (p+i+j)).val :=
    congrArg Fin.val (same _ (by omega))
  have rb := ShrinkInput.range_bounds X start
  have gathered : ShrinkInput.rankBase X start ≤ (z).gathered := by
    change ShrinkInput.rankBase X start ≤ ShrinkInput.rankBase X start+_+_+_; omega
  have aEnd : (z).gathered+(z).B*(z).Q ≤ wb := by
    change (z).gathered+(z).B*(z).Q ≤ (z).gathered+((2*(z).B)*(z).Q)+(z).A
    rw [Nat.mul_assoc,two_mul]; omega
  have absRoom : (z).gathered+(z).B*(z).Q < 2^w := by omega
  have absLow : start ≤ (ids).val := by change start ≤ (_:ℕ)%(2^w); rw [Nat.mod_eq_of_lt absRoom]; omega
  have hrole : start ≤ role := by unfold SelectedArena.roleBase SelectedArena.placementBase SelectedArena.origin; omega
  have hcell : start ≤ SelectedArena.origin X term (10 : Word w)+2 := by unfold SelectedArena.origin; omega
  refine ⟨⟨fun b j => (keep _ _ _ col.1).trans (h.demand.thickWidths b j),
    fun b j => (keep _ _ _ (by omega : start ≤ (cd 2).val)).trans (h.demand.cdWidths b j),
    fun b j => (keep _ _ _ col.2.1).trans (h.demand.thickStarts b j),
    fun b j => (keep _ _ _ (by omega : start ≤ (cd 3).val)).trans (h.demand.cdStarts b j),
    ⟨fun b j => (keep _ _ _ col.2.2.1).trans (h.demand.ab.widths b j),
    fun b j => (keep _ _ _ col.2.2.2).trans (h.demand.ab.starts b j)⟩⟩,
    fun j => (congrArg Fin.val (same _ (by omega))).trans (h.directory j),?_,
    ⟨fun arc => (congrArg Fin.val (same _ (by omega))).trans (h.roles.cd arc),
     fun arc r => (congrArg Fin.val (same _ (by omega))).trans (h.roles.packed arc r)⟩,
    (same _ hcell).trans h.chosen,?_⟩
  · apply terms_after B.shrink X term (10 : Word w).val _ (levelShape (b := b i) X).subdivisions sel mem out h.terms
    intro j k _ head
    have rowFit := (ShrinkInput.termLayout X T start 10 room).2.2.2
    have hj : j.val ≤ ShrinkTermInputs.motifCount X := by
      rw [← ShrinkTermRecipe.count_card X]; exact j.isLt.le
    have le : j.val*(10 : Word w).val ≤ ShrinkTermInputs.motifCount X*10 :=
      Nat.mul_le_mul hj (Nat.mod_le 10 (2^w))
    have exactHead : head.val = (term).val+j.val*(10 : Word w).val := Nat.mod_eq_of_lt (by omega)
    exact same _ (by omega)
  · have hl : start ≤ SelectedFinish.countStart X term 10 := by
      unfold SelectedFinish.countStart SelectedArena.endAddr; omega
    have hc : (SelectedFinish.counts X term 10).val = SelectedFinish.countStart X term 10 := by
      apply Nat.mod_eq_of_lt
      have positive : 0 < ShrinkPreimages.newCount X := Nat.mul_pos Fintype.card_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
      unfold SelectedFinish.stop SelectedFinish.rowStart at selected; omega
    have hr : (SelectedFinish.rows X term 10).val = SelectedFinish.rowStart X term 10 := by
      apply Nat.mod_eq_of_lt
      have positive : 0 < ShrinkPreimages.oldCount X := Nat.mul_pos Fintype.card_pos (Nat.two_pow_pos _)
      unfold SelectedFinish.stop at selected; omega
    have rowLow : start ≤ (SelectedFinish.rows X term 10).val := by rw [hr]; unfold SelectedFinish.rowStart; omega
    exact ⟨fun v => (congrArg Fin.val (same _ (by omega))).trans (h.preimages.count v),
      fun v j => (congrArg Fin.val (same _ (by omega))).trans (h.preimages.child v j)⟩

end CompressorRecords.ShrinkOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkOldFieldTransfer
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading the old shrinking tables after later writes

The demand columns, motif IDs, ten term words, placement roles, selected bit
and preimage lists all lie in the interval from table zero's base through the
end of the preimage rows.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkOutput

open Compression BurstRAM ShrinkBlockInputs ShrinkSliceSweep ShrinkSlots
open scoped Classical Fin.CommRing
open _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch (absolute_room)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) (i : Fin S.steps)
variable {g w : ℕ} (X : State (a i) (packingLaneBits (a i) g)) (sel : SelectedScore.Selection B X)
variable (T : IncidenceDirectory w) (start : ℕ)
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "step" => (10 : Word w)
local notation "ids" => ShrinkBundlePlan.absoluteHead (ShrinkInput.plan X start) w
local notation "keepEnd" => SelectedFinish.stop X term step
local notation "role" => SelectedArena.roleBase X term step

set_option maxHeartbeats 1200000 in
theorem Resident.below {width : ℕ} {m out : Memory w} (r : Resident B i X sel term step ids T start width m)
    (room : ShrinkInput.termEnd X start 10 < 2^w) (ten : 10 < 2^w)
    (same : ∀ x < keepEnd, out x = m x) : Resident B i X sel term step ids T start width out := by
  have stepVal : (step).val = 10 := Nat.mod_eq_of_lt ten
  have stepRoom : ShrinkInput.termEnd X start (step).val < 2^w := stepVal ▸ room
  have lim := old_bounds i X term step
  have prior := ShrinkInput.termLayout X T start 10 room
  have termEarly : (term).val ≤ keepEnd := (Nat.le_add_right ..).trans lim.1
  have demandEarly : (ShrinkInput.demandHead (w := w) X start).val ≤ keepEnd :=
    ((Nat.le_add_right ..).trans prior.2.2.1).trans termEarly
  have idEnd := absolute_room X start step stepRoom
  have cell (arc) (j : ℕ) (hj : j<4) : out (role+4*(DemandRAM.absoluteIndex X arc).val+j) = m (role+4*(DemandRAM.absoluteIndex X arc).val+j) := by
    have hi : (DemandRAM.absoluteIndex X arc).val < absoluteCount X := (DemandRAM.absoluteIndex X arc).isLt
    exact same _ (by omega)
  refine ⟨ShrinkDemandFrame.retain r.demand prior.2.1 (fun x hx => same x (hx.trans_le demandEarly)),
    fun j => (congrArg Fin.val (same _ ((Nat.add_lt_add_left j.isLt _).trans_le idEnd))).trans (r.directory j),
    ?_,⟨fun arc => (congrArg Fin.val (cell arc 3 (by decide))).trans (r.roles.cd arc),
      fun arc e => (congrArg Fin.val (cell arc.val (SlotOwners.roleOffset e) (by cases e <;> decide))).trans (r.roles.packed arc e)⟩,
    (same _ lim.2.2).trans r.chosen,preimages_retained X term step r.preimages same⟩
  apply terms_after B.shrink X term (step).val _ (levelShape (b := b i) X).subdivisions sel m out r.terms
  intro j l hl ptr
  have baseBound : ptr.val ≤ (term).val+j.val*(step).val := Nat.mod_le ..
  have endBound := Nat.mul_le_mul_right (step).val j.isLt
  rw [Nat.succ_mul] at endBound
  change j.val*(step).val+(step).val ≤ motifCount X*(step).val at endBound
  exact same _ (by omega)

/-- A frame restricted to the allocated table suffices even when later
publications change cells in the old level header. -/
theorem Resident.interval {width : ℕ} {m out : Memory w} (r : Resident B i X sel term step ids T start width m)
    (room : ShrinkInput.termEnd X start 10 < 2^w) (ten : 10 < 2^w) (fit : keepEnd ≤ 2^w)
    (same : ∀ x, start ≤ x → x < keepEnd → out x = m x) : Resident B i X sel term step ids T start width out := by
  let staged : Memory w := fun x => if x < start then m x else out x
  have keep (x : ℕ) (hx : x < keepEnd) : staged x = m x := by
    by_cases early : x < start
    · exact ite_eq_left early
    · exact (ite_eq_right early).trans (same x (Nat.le_of_not_gt early) hx)
  exact (r.below B i X sel T start room ten keep).above B i X sel T start room fit
    (fun x hx => (ite_eq_right (Nat.not_lt.mpr hx)).symm)

end CompressorRecords.ShrinkOutput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkInputRetention
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading original arc lists and ranks during a shrinking simulation

The append pass lists old outgoing identifiers in scan order. The gather pass
writes its keys above these lists, and the rank pass writes above the keys.
The absolute-identifier scatter reuses the gathered-key rectangle. The list
rows, counters and owners lie below that rectangle, and the ranks lie above
it. Consequently the simulation can combine the original scan-order lists
with the ranks in the selected ordering in the same memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput.Run

open BurstRAM Compression Compression.PackingData BundleLists BundleKeys
open ShrinkRankSpace BundleGather
open _root_.OAI.Computability.VPVNP.CompressorRecords (rowAt_val)

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w}
variable {start : ℕ} {m : Memory w} (r : Run X T start m)

local notation "Z" => plan X start
local notation "A" => Shape.A (plan X start)
local notation "B" => Shape.B (plan X start)
local notation "P" => X.packingData
local notation "arcs" => oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex
local notation "q" => Shape.collectBank (plan X start) w
local notation "rankHead" => Fin.ofNat (2 ^ w) (Shape.ranks (plan X start))
local notation "s" => ShrinkWidthArena.scatterBank T q rankHead (widthBase X start)
local notation "ms" => after r.greedy.post (eventLog r.sites)
local notation "ml" => after (after (after ms (eventLog r.clear)) (eventLog r.classify))
  (eventLog r.append)
local notation "mg" => after ml (eventLog r.gather)

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkInput.Run.instDecidableEqBase
/-- Below the gathered-key rectangle the width, rank, and gather scans all
preserve the memory left by the original list builder. -/
theorem post_eq_append (room : stop X start < 2 ^ w) {z : ℕ} (hz : z < (Z).gathered) :
    r.post z = ml z := by
  have ranges := range_bounds X start
  have fit := ranges.2.2.2.trans_lt room
  have v := (Z).values T (placementBank X T start) Fintype.card_pos fit
  have layout := ((Z).regions T (placementBank X T start) Fintype.card_pos
    ((r.greedy.old 5).trans (ranges.1.trans ranges.2.1)) fit).2.1
  have hn : B + B ≤ 2 ^ w := by rw [← two_mul, ← v.buckets]; exact (q 2).isLt.le
  have stored : BundleGather.Stored P arcs sites q ml := by
    intro b
    apply r.ranking.ranked.lists.rows
    change (bucketIndex sites b).val % (2 ^ w) < (q 2).val
    rw [Nat.mod_eq_of_lt ((bucketIndex sites b).isLt.trans_le hn), v.buckets, two_mul]
    exact (bucketIndex sites b).isLt
  have ha : A < 2 ^ w := (Z).scalarFits Fintype.card_pos fit |>.1
  let K := (Z).gatheredTable w T
  obtain ⟨rs, run, done, _, _⟩ := fixed_gather_table P arcs sites q
    (Fin.ofNat _ (Z).key) (Fin.ofNat _ (Z).gathered) T.width
    (State.two_le_packingColors a) ha hn layout ml stored
  have count : Fixed.entryCount K = A := by
    change B * (2 ^ (Shrink.colors a) * 2 ^ a / 4 + (Z).Q) = A
    rw [Nat.mul_add]; exact bundle_rows_total ..
  have execute := run.executed
  change runSegment _ _ _ _ (List.replicate (Fixed.entryCount K) []) = some rs at execute
  rw [count] at execute
  have eqn : rs = r.gather := Option.some.inj (execute.symm.trans r.ranking.ranked.gather)
  subst rs
  have gather : mg z = ml z := done.outside K layout le_rfl z (.inl (v.gathered ▸ hz))
  have hr := hz.trans_le (Nat.le_add_right (Z).gathered (Z).rectangleSize)
  have zrank : z < (rankHead).val := by rw [v.ranks]; exact hr
  have ranks : r.rankPost z = mg z := r.ranking.ranked.rank.frame z (.inl zrank)
  exact (r.afterRank z (hr.trans_le (Nat.le_add_right (Z).ranks A))).trans (ranks.trans gather)

/-- The complete old-port lists in any later snapshot that preserves the
part of the shrinking directory preceding the gathered keys. -/
theorem original_preimages {out : Memory w} (room : stop X start < 2 ^ w)
    (low : ∀ z < (Z).gathered, out z = r.post z) :
    PreimagesAt q (wordOwner P arcs sites) out A := by
  let place := wordOwner (w := w) P arcs sites
  have before := range_bounds X start
  have fit := before.2.2.2.trans_lt room
  have v := (Z).values T (placementBank X T start) Fintype.card_pos fit
  have reg := ((Z).regions T (placementBank X T start) Fintype.card_pos
    ((r.greedy.old 5).trans (before.1.trans before.2.1)) fit).1
  have read (z : ℕ) (hz : z < (Z).gathered) : out z = ml z :=
    (low z hz).trans (r.post_eq_append room hz)
  have top : (q 5).val + (q 2).val * (q 4).val = (Z).gathered := by
    rw [v.ids, v.buckets, v.stride]; rfl
  have scalars := (Z).scalarFits Fintype.card_pos fit
  have bucketCount : (q 2).val = B + B := v.buckets.trans (two_mul _)
  have capacity (u : Word w) (hu : u < q 2) : (preimagePrefix place u A).length ≤ (q 4).val := by
    let j : Fin (B + B) := ⟨u.val, bucketCount ▸ hu⟩
    let b := (bucketIndex sites (d := 2 ^ a)).symm j
    have idx : (bucketIndex sites b).val = u.val :=
      congrArg Fin.val ((bucketIndex sites).apply_symm_apply j)
    have idWord : Fin.ofNat (2 ^ w) (bucketIndex sites b).val = u := by
      rw [idx]; exact Fin.ext (Nat.mod_eq_of_lt u.isLt)
    rw [← idWord]
    change (arcList P arcs sites b).length ≤ _
    rw [arcList_length P arcs sites (State.two_le_packingColors a)
      scalars.1.le (by rw [← two_mul]; exact scalars.2.1.le), v.stride]
    cases b with
    | inl b => exact Nat.div_le_div_right (by omega : 2 ^ (Shrink.colors a) * 2 ^ a ≤
          3 * (2 ^ (Shrink.colors a) * 2 ^ a))
    | inr b => exact le_rfl
  have filled : PreimagesAt q place ml A := r.ranking.ranked.lists
  constructor
  · intro i hi
    have hi' : i.val < (q 0).val := hi
    have bound := ((Nat.add_lt_add_left hi' (q 1).val).trans_le reg.ownersBeforeCounts).trans_le
      ((Nat.le_add_right ..).trans reg.countsBeforeRows)
    unfold ownerAt
    rw [read _ (by rw [Fin.val_add]; exact (Nat.mod_le ..).trans_lt (by omega))]
    exact filled.owners i hi
  · intro u hu
    have cap := capacity u hu
    have hcount := (Nat.add_lt_add_left (show u.val < (q 2).val from hu) (q 3).val).trans_le
      reg.countsBeforeRows
    have hlen := Nat.mul_le_mul_right (q 4).val (show u.val + 1 ≤ (q 2).val from hu)
    rw [Nat.succ_mul] at hlen
    obtain ⟨length, data⟩ := filled.rows u hu
    constructor
    · rw [read _ (by rw [countAt, Fin.val_add]; exact (Nat.mod_le ..).trans_lt (by omega))]
      exact length
    · intro i
      have hi := i.isLt.trans_le cap
      rw [read _ (by rw [rowAt_val reg hu]; omega)]
      exact data i

include r in
private theorem packing_width_fits (e : OldArc X.Base a g) : X.packingWidth e < 2 ^ w := by
  by_cases h : (P).thick (sourcePosition e) ∧ (P).thick (sourcePosition ((P).actual e))
  · let x : (P).ThickFiber e.1 := ⟨⟨e, h⟩, rfl⟩
    have width := r.stored.thickWidths e.1 (X.shrinkOrder e.1 x)
    rw [Equiv.symm_apply_apply] at width
    change _ = X.packingWidth e at width
    rw [← width]
    exact Fin.isLt _
  · let y : (P).Motif := ⟨e, h⟩
    let x : (P).MotifFiber ((P).bundle y) := ⟨y, rfl⟩
    have width := r.stored.cdWidths ((P).bundle y) (X.shrinkNumber ((P).bundle y) x)
    rw [Equiv.symm_apply_apply] at width
    change _ = X.packingWidth e at width
    rw [← width]
    exact Fin.isLt _

/-- Original ranks, owners and exact widths. The later snapshot need only
agree on the lower directory and the rank column. The gathered keys may
have already been reused for absolute motif IDs. -/
theorem original_ranked {out : Memory w} (room : stop X start < 2 ^ w)
    (low : ∀ z < (Z).gathered, out z = r.post z)
    (rank : ∀ z, (Z).ranks ≤ z → z < widthBase X start → out z = r.post z) :
    BundleWidthScatter.RankedInput P X.shrinkNumber X.shrinkOrder arcs sites s out
      X.packingWidth := by
  have before := range_bounds X start
  have fit := before.2.2.2.trans_lt room
  have v := (Z).values T (placementBank X T start) Fintype.card_pos fit
  have ai := ShrinkBundlePlan.absolute_inputs r fit
  have old : T.width.val + A ≤ start := r.greedy.old 5
  have owner : (q 1).val = (Z).owner := v.owner
  have og : (Z).owner + A ≤ (Z).gathered := by
    change (Z).owner + A ≤ (Z).owner + 2 * A + 2 * B + (Z).rectangleSize
    omega
  have wg : T.width.val + A ≤ (Z).gathered := old.trans ((before.1.trans before.2.1).trans
    ((Nat.le_add_right (Z).owner A).trans og))
  constructor
  · intro e
    have he := (arcs e).isLt
    change out (q 1 + Fin.ofNat _ (arcs e).val).val = _
    rw [low _ (by
      rw [Fin.val_add, Fin.val_ofNat, owner]
      exact (Nat.mod_le ..).trans_lt
        ((Nat.add_lt_add_left ((Nat.mod_le ..).trans_lt he) _).trans_le og))]
    exact ai.owners e
  · intro e
    have he : (arcs e).val < A := (arcs e).isLt
    have top : (Z).ranks + A < 2 ^ w := fit
    have addr : (rankHead + Fin.ofNat _ (arcs e).val).val = (Z).ranks + (arcs e).val := by
      rw [Fin.val_add, v.ranks, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    change out (rankHead + Fin.ofNat _ (arcs e).val).val = _
    rw [rank _ (addr ▸ Nat.le_add_right ..)
      (addr ▸ Nat.add_lt_add_left he (Z).ranks)]
    exact ai.ranks e
  · intro e
    have he : (arcs e).val < A := (arcs e).isLt
    have hz := (Nat.add_lt_add_left he T.width.val).trans_le wg
    have hbelow : (Z).gathered ≤ widthBase X start :=
      (Nat.le_add_right (Z).gathered _).trans (Nat.le_add_right (Z).ranks A)
    change (out (T.width + Fin.ofNat _ (arcs e).val).val).val = _
    rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (hz.trans_le
      (hbelow.trans fit.le)), low _ hz, r.afterRank _ (hz.trans_le hbelow)]
    exact (congrArg Fin.val (r.ranking.widths e)).trans (Nat.mod_eq_of_lt (r.packing_width_fits e))

/-- Read both tables after the native absolute scatter and subsequent stages
which preserve the shrinking input area. -/
theorem original_after_absolute {rs : List (Report w)}
    (last : ShrinkBundlePlan.AbsoluteRun r rs) {out : Memory w} (room : stop X start < 2 ^ w)
    (keep : ∀ z < widthBase X start, out z = after r.post (eventLog rs) z) :
    PreimagesAt q (wordOwner P arcs sites) out A ∧
      BundleWidthScatter.RankedInput P X.shrinkNumber X.shrinkOrder arcs sites s out
        X.packingWidth := by
  have bound : (Z).gathered ≤ widthBase X start :=
    (Nat.le_add_right (Z).gathered _).trans (Nat.le_add_right (Z).ranks A)
  have low (z) (hz : z < (Z).gathered) :=
    (keep z (hz.trans_le bound)).trans (last.frame z (.inl hz))
  exact ⟨r.original_preimages room low, r.original_ranked room low
    (fun z hr hw ↦ (keep z hw).trans (last.frame z (.inr hr)))⟩

end CompressorRecords.ShrinkInput.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkResidentTermCapture
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selected demand pairs and term rows in the final shrinking memory

The paired gather writes one AB and one CD width per motif. The term worker
writes each admitted term at the same motif ordinal in a second table. The
selected geometry, resident directories and subsequent slice tables preserve
both sets of cells for the six local map calls.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBranch

open BurstRAM Compression Compression.ShrinkMotif

variable {w a g start cap : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w}
variable {m : Memory w} (p : Prefix X T start cap m)

local notation "dense" => ShrinkInput.demandHead (w := w) X start
local notation "term" => ShrinkInput.termHead (w := w) X start

attribute [local instance] OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.captureBaseDecidable
/-- The reports in this prefix gather the two widths for each actual CD motif. -/
theorem Prefix.statePairs_beforeTerm (room : ShrinkInput.stop X start < 2 ^ w) :
    ShrinkTermInputs.statePairs X dense p.beforeTerm := by
  have stored := (p.input.keepAbsoluteFrame room p.absoluteRun.frame).stored
  intro u
  let b := X.packingData.bundle u
  let x : X.packingData.MotifFiber b := ⟨u, rfl⟩
  let r := X.shrinkNumber b x
  let j := BundleLists.portIndex (Shrink.packedIndex X.baseIndex) b
  have ab := (congrArg Fin.val (p.gatherRun.readAB j.val j.isLt r.val r.isLt)).trans
    (stored.ab.widths b r)
  have cd := (congrArg Fin.val (p.gatherRun.readCD j.val j.isLt r.val r.isLt)).trans
    (stored.cdWidths b r)
  rw [show (X.shrinkNumber b).symm r = x from (X.shrinkNumber b).symm_apply_apply x] at ab cd
  change (p.beforeTerm ((dense).val + 2 * (ShrinkMotifOrder.stateNumber X u).val)).val = _ ∧
    (p.beforeTerm ((dense).val + 2 * (ShrinkMotifOrder.stateNumber X u).val + 1)).val = _
  rw [ShrinkMotifOrder.number_val]
  exact ⟨ab, cd⟩

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {stride selectors : Word w} {sel : SelectedScore.Selection B X} {p}
variable (v : Selected B X T start stride selectors cap m p sel)
local notation "origin" => SelectedArena.origin X term stride

/-- The selected geometry and a later interval frame retain the two gathered
widths, the grid index, the repetitions and the eight chosen payload widths. -/
theorem Selected.term_capture {out : Memory w}
    (room : ShrinkInput.termEnd X start stride.val < 2 ^ w) (wide : 10 ≤ stride.val)
    (keep : ∀ x, (dense).val ≤ x → x < origin → out x = v.beforeOutput x) :
    ShrinkTermInputs.statePairs X dense out ∧ ∀ u, TermRecordScan.Fields B.shrink
      ShrinkSliceArrays.supplyRoles demandMass_pos
      (X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth u) (sel u).val
      (ShrinkTermSelection.rowBase X term stride.val u) out := by
  have stopRoom : ShrinkInput.stop X start < 2 ^ w := by
    unfold ShrinkInput.termEnd at room
    omega
  let afterTerm := after p.beforeTerm (eventLog v.terms)
  have pairs : ShrinkTermInputs.statePairs X dense afterTerm :=
    ShrinkTermInputs.pairs_transfer X start stride.val room (p.statePairs_beforeTerm stopRoom)
      (fun x _ hi ↦ v.termRun.frame x (.inl hi))
  have endTerms : origin = ShrinkInput.termEnd X start stride.val :=
    (ShrinkTermInputs.capture_ends X start stride.val room).2
  exact ShrinkTermInputs.capture_transfer B X start stride.val room wide pairs v.termRun.fields
    (fun x lo hi ↦ (keep x lo (hi.trans_eq endTerms.symm)).trans
      (v.postTerm.geometry.frame x (.inl (hi.trans_eq endTerms.symm))))

end CompressorRecords.ShrinkBranch

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTailRetention
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical shrinking readbacks after the terminal publication rows

Parts nine through eleven publish the DFS metadata and all term and slice
pointers. The six header words for the resident directories and every old
data table retain their values. The successor incidence arrays begin after
its header and also retain their six packed columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledTail

open BurstRAM Compression BlockPlanner DescriptorSpace Schedule ShrinkBlockInputs
open ShrinkSlots SlotLevel SourceOnline ShrinkOutput
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {w g : ℕ} {i : Fin S.steps} {X : State (a i) (packingLaneBits (a i) g)}
variable {base : Word w} {positions blocks t cap : ℕ} {m : Memory w}
local notation "prog" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "firstLevel" => Script.levelsPerBlock prog*t
local notation "old" => firstLevel+i.val
local notation "nxt" => firstLevel+(i.val+1)
local notation "oldHead" => levelStart L old
local notation "nextHead" => levelStart L nxt
local notation "tab" => (fun j : Fin 6 => tableBase L old j)
local notation "step" => (10 : Word w)
variable {ms ps : List (SourceOnline.Packet (BlockProgram.script B) w)}

private theorem table_after (j : Fin 6) : oldHead+66 ≤ tab j := by
  change oldHead+66 ≤ oldHead+66+6*slotCapacity L+j.val*tableWords L
  omega

private theorem table_before (j : Fin 6) : tab j+tableWords L ≤ nextHead := by
  have next : old+1=nxt := by omega
  rw [← next]
  exact tableEnd_le_nextLevel L old j

theorem Result.table_data (tail : ShrinkScheduledTail.Result B base positions blocks t cap i X m ms ps) (j : Fin 6) (x : ℕ) (lo : tab j ≤ x) (hi : x < tab j+tableWords L) : post m ps x=m x := by
  have floor : oldHead+66 ≤ tab j := table_after j
  have top : tab j+tableWords L ≤ nextHead := table_before j
  exact tail.old_data x (by omega) (hi.trans_le top)

/-- The old resident head words occupy the gap between the metadata and
the term-pointer publication ranges. -/
theorem Result.residentHeads (tail : ShrinkScheduledTail.Result B base positions blocks t cap i X m ms ps) (j : Fin 6) : post m ps (oldHead+(30+j.val)) = m (oldHead+(30+j.val)) := by
  have sep : oldHead+66 ≤ nextHead :=
    (table_after (B := B) (base := base) (positions := positions) (blocks := blocks) (t := t) (i := i) 0).trans
      ((Nat.le_add_right ..).trans (table_before 0))
  have := j.isLt
  apply tail.outside <;> omega

private theorem levels (live : t < blocks) : old < (L).levels ∧ nxt < (L).levels := by
  have h := Nat.mul_le_mul_left (S.steps+1) live
  rw [Nat.mul_succ] at h
  have hi := i.isLt
  change (S.steps+1)*t+i.val < 1+(S.steps+1)*blocks ∧ (S.steps+1)*t+(i.val+1) < 1+(S.steps+1)*blocks
  omega

/-- Every selected and computed table used by the history reader survives
on the actual post-memory. The word and allocation bounds are derived from
the same fitted block as the native construction. -/
theorem Result.readbacks (tail : ShrinkScheduledTail.Result B base positions blocks t cap i X m ms ps) (sel : SelectedScore.Selection B X) (T : IncidenceDirectory w)
    (before : ScheduledReadbacks B i X sel base positions blocks t T m)
    (live : t < blocks) (size : X.positions ≤ positions) (room : endAddress L < 2^w) :
    ScheduledReadbacks B i X sel base positions blocks t T (post m ps) := by
  obtain ⟨liveOld,liveNext⟩ := levels (B := B) (base := base) (positions := positions) (i := i) live
  let level : Fin (L).levels := ⟨old,liveOld⟩
  let next : Fin (L).levels := ⟨nxt,liveNext⟩
  have space := table_space B i X base positions blocks t live size room
  obtain ⟨_,endTerm,endSelected,_,_,_,endSlots,_,endResidents⟩ :=
    BlockLevelFit.shrink (w := w) B base.val positions blocks level rfl i X size room
  have lo : oldHead+66 ≤ tab 0 := table_after 0
  have ten : 10 < 2^w := by
    have h : tab 0 < 2^w := tableStop_lt L level (0 : Fin 6) (Nat.zero_le _) room
    omega
  have wide : (step).val=10 := Nat.mod_eq_of_lt ten
  have sliced := before.slices.transfer_interval (T := T) (start := tab 0) (S.shrink i)
    (show ShrinkInput.termEnd X (tab 0) (step).val < 2^w by rw [wide]; exact endTerm.word)
    space.fresh space.widthAfter space.slotAfter (tableStop_lt L level (3 : Fin 6) (Nat.zero_le _) room)
    wide.ge space.packedRoom (post := post m ps) (fun x low high => tail.old_data x
      ((show oldHead+54 ≤ tab 1 by have h : oldHead+66 ≤ tab 1 := table_after 1; omega).trans low)
      (high.trans_le ((Nat.le_add_right ..).trans (table_before 3))))
  have ordered := before.ordered.transfer_interval (post := post m ps)
    (fun x low high => tail.table_data 3 x low (high.trans_le endSlots.within))
  refine ⟨before.resident.interval B i X sel T (tab 0) endTerm.word ten endSelected.word.le
    (fun x low high => tail.table_data 0 x low (high.trans_le endSelected.within)),
    sliced,ordered,⟨fun j => (tail.residentHeads j).trans (before.hidden.heads j),?_⟩,?_⟩
  · intro maps
    exact ShrinkResidentRun.transfer X (tab 5) (SelectedFinish.chosen B X sel) maps
      (before.hidden.directories maps) endResidents.word
      (fun x low high => tail.table_data 5 x low (high.trans_le endResidents.within))
  · let Y := X.shrinkNext B.shrink (S.shrink i) sel
    have count := (ShrinkSlotCalendar.physical_space B i X base.val positions blocks level rfl size room).2.1
    have exactCount := (next_counts X B.shrink (S.shrink i) sel).2
    have input := before.incidence
    rw [← exactCount] at input ⊢
    apply CurrentGraph.incidence_keep L next Y room (exactCount.le.trans count) input
    intro x low _
    apply tail.next_data
    change nextHead+66 ≤ x at low
    omega

end CompressorRecords.ShrinkScheduledTail

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairShrinkResidentSourceCapture
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Capturing the resident sources from the selected shrink execution

Parts 5 through 11 preserve the old incidence words and table zero. The
resident publications lie in the old header or table five, the three scans
begin at table one, and the incidence copy writes at the successor. Thus the
old ports, ranks, dense demand pairs and selected term rows can be read in
the same snapshot as the computed slices and ordered endpoint rectangles.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace PairSimulation.ShrinkResidentSources

open BurstRAM Compression CompressorRecords CompressorRecords.DescriptorSpace
open CompressorRecords.ShrinkBlockInputs BlockPlanner SourceOnline
open scoped Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates} {i : Fin S.steps}
variable {g w : ℕ} {X : State (a i) (packingLaneBits (a i) g)}
variable {sel : SelectedScore.Selection B X} {base : Word w} {positions blocks t fuel cap : ℕ}

local notation "prog" => BlockProgram.script B
local notation "lay" => BlockProgram.layout B base.val positions blocks
local notation "cur" => Script.levelsPerBlock prog * t + i.val
local notation "nxt" => Script.levelsPerBlock prog * t + (i.val + 1)
local notation "tab" => (fun j : Fin 6 => tableBase lay cur j)
local notation "T" => packedIncidence lay w cur (DemandRAM.oldCount X)
local notation "term" => ShrinkInput.termHead (w := w) X (tab 0)
local notation "dense" => ShrinkInput.demandHead (w := w) X (tab 0)
local notation "step" => (10 : Word w)
local notation "origin" => SelectedArena.origin X term step
local notation "args" => BlockSlices.abInputs i (BlockProgram.arena B i.val 0)
  (BlockProgram.arena B i.val 1)

variable {ps₅ ps₆ ps₇ ps₈ ms ps : List (SourceOnline.Packet (BlockProgram.script B) w)}
variable {r : ShrinkOutput.TablesRun w}
local notation "allParts" => (((ps₅ ++ ps₆) ++ ps₇) ++ ps₈)

set_option maxHeartbeats 1600000 in
-- Comparing the four physical windows expands their layouts at the current and successor levels.
/-- The old incidence area and all of table zero survive the resident passes,
three output scans, successor copy, and terminal header publications. -/
theorem source_frame {m : Memory w}
    (run : ScheduledShrink.Output B i X sel base positions blocks t cap m ps₅ ps₆ ps₇ ps₈ r)
    (tail : ShrinkScheduledTail.Result B base positions blocks t cap i X (post m allParts) ms ps)
    (live : t < blocks) (size : X.positions ≤ positions) (room : endAddress lay < 2 ^ w)
    (x : ℕ) (lo : incidenceStart lay cur ≤ x) (hi : x < tab 1) :
    post (post m allParts) ps x = m x := by
  have headLo : levelStart lay cur + 66 ≤ x := lo
  have beforeNext : tab 1 ≤ levelStart lay nxt := by
    rw [show nxt = cur + 1 by omega]
    exact (Nat.le_add_right ..).trans (tableEnd_le_nextLevel lay cur (1 : Fin 6))
  have earlier := hi.trans_le beforeNext
  have firstResident : tab 1 ≤ tab 5 := (Nat.le_add_right ..).trans
    (tableEnd_le_tableBase lay cur (show (1 : Fin 6) < 5 by decide))
  have residents := run.residents.preserved x (by
    rintro (data | header)
    · exact (hi.trans_le firstResident).not_ge data.1
    · change _ ∧ x < levelStart lay cur + 36 at header
      omega)
  have scan := ShrinkOutput.scheduled_frame B i X sel base positions blocks t args
    (post m ps₅) (post m ps₅) cap r ps₈ live size room run.tables
    run.slotReports x (.inl hi) (.inl (earlier.trans_le (Nat.le_add_right ..)))
  apply (tail.old_data x (by omega) earlier).trans
  rw [post_append, run.postWidth]
  exact scan.trans residents

set_option maxHeartbeats 1600000 in
-- The dependent row types include the selected degree, numbering, and physical table heads.
/-- The actual completed shrink pass and its terminal publications establish
all resident operands in one chronological snapshot. -/
theorem Data.capture {initial : Memory w}
    {p : ShrinkBranch.Prefix X T (tab 0) fuel initial}
    (v : ShrinkBranch.Selected B X T (tab 0) step (B.shrink.selectorBits : Word w)
      fuel initial p sel)
    (run : ScheduledShrink.Output B i X sel base positions blocks t cap
      v.beforeOutput ps₅ ps₆ ps₇ ps₈ r)
    (tail : ShrinkScheduledTail.Result B base positions blocks t cap i X
      (post v.beforeOutput allParts) ms ps)
    (live : t < blocks) (size : X.positions ≤ positions) (room : endAddress lay < 2 ^ w) :
    Data B i X (S.shrink i) sel base positions blocks cur
      (post (post v.beforeOutput allParts) ps) := by
  have fits := bounds B i X base positions blocks t live size room
  have wide : (step).val = 10 := by
    have startRoom := ScorePackets.start_le_term i X (tab 0) fits.termRoom
    have lo : levelStart lay cur + 66 ≤ tab 0 := by
      change levelStart lay cur + 66 ≤ levelStart lay cur + 66 + 6 * slotCapacity lay + 0 * _
      omega
    exact Nat.mod_eq_of_lt (show 10 < 2 ^ w from by have := (term).isLt; omega)
  have termRoom : ShrinkInput.termEnd X (tab 0) (step).val < 2 ^ w := wide ▸ fits.termRoom
  have stopRoom : ShrinkInput.stop X (tab 0) < 2 ^ w := by
    unfold ShrinkInput.termEnd at termRoom
    omega
  obtain ⟨preimages, ranked⟩ := p.input.original_after_absolute p.absoluteRun stopRoom
    (fun x hx => v.lowerFrame x (hx.trans_le (ShrinkInput.range_bounds X (tab 0)).2.2.2))
  have geometry := p.input.keepAbsoluteThenTerms p.absoluteRun.frame (step).val termRoom
    v.lowerFrame
  have old : ShrinkCallHeader.OldTables X v.beforeOutput T (tab 0) :=
    ⟨preimages, ranked, geometry.incidence.actual, geometry.placement⟩
  have frame := source_frame run tail live size room
  have startLo : incidenceStart lay cur ≤ tab 0 :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have ranges := ShrinkInput.range_bounds X (tab 0)
  have denseAddr : (dense).val = ShrinkInput.stop X (tab 0) := Nat.mod_eq_of_lt stopRoom
  have sourceLo : incidenceStart lay cur ≤ (dense).val := denseAddr ▸
    startLo.trans (ranges.1.trans (ranges.2.1.trans (ranges.2.2.1.trans ranges.2.2.2)))
  have originEnd : origin ≤ tab 1 := by
    have selected := (ShrinkOutput.old_bounds i X term step).2.2
    exact (Nat.le_add_right ..).trans (selected.le.trans
      (ShrinkOutput.table_space B i X base positions blocks t live size room).abAfter)
  obtain ⟨pairs, fields⟩ := v.term_capture termRoom wide.ge
    (fun x low high => frame x (sourceLo.trans low) (high.trans_le originEnd))
  have read := tail.readbacks sel T run.readbacks live size room
  refine ⟨fits.oldTables old frame, pairs, ?_, read.hidden.directories, read.resident.directory,
    read.slices, read.ordered, ?_⟩
  · simpa only [wide] using fields
  · rw [show cur + 1 = nxt by omega]
    exact read.incidence.actual

end PairSimulation.ShrinkResidentSources

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkFinishedResident
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete retained state of a scheduled shrinking pass

The selected geometry produces the ordered preimages. The next four groups
retain that table and install the successor incidence. The final three
publications record the placement operands and the parser data of this
selected occurrence in the same memory.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section
namespace CompressorRecords.ShrinkScheduledFinish

open BurstRAM Compression DescriptorSpace BlockPlanner SourceOnline BlockHeaderRun
open ShrinkBlockInputs SelectedDirectoryHistory PairSimulation.TraversalRows
open PairSimulation.TraversalRoles
open PairSimulation.LocalHistory PairSimulation SelectedPayloadHistory
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
variable {f : B.Entry → R} {hf : B.IsSolution f} {i : Fin S.steps} {w g : ℕ}
variable {X : State (a i) (packingLaneBits (a i) g)} {sel : SelectedScore.Selection B X}
variable {bits : List Bool}
variable {base : Word w} {positions blocks round fuel cap n : ℕ}
local notation "scr" => BlockProgram.script B
local notation "L" => BlockProgram.layout B base.val positions blocks
local notation "fst" => Script.levelsPerBlock scr * round
local notation "cur" => fst + i.val
local notation "head" => levelStart L cur
local notation "nextHead" => levelStart L (cur + 1)
local notation "tab" => (fun j : Fin 6 => tableBase L cur j)
local notation "v" => shrinkLevel B f hf i X sel bits

variable {raw : Memory w}
variable {p : ShrinkBranch.Prefix X
  (packedIncidence (BlockProgram.layout B base.val positions blocks) w
    ((S.steps + 1) * round + i.val) (DemandRAM.oldCount X))
  (tableBase (BlockProgram.layout B base.val positions blocks)
    ((S.steps + 1) * round + i.val) (0 : Fin 6)) fuel raw}
variable (branch : ShrinkBranch.Selected B X
  (packedIncidence (BlockProgram.layout B base.val positions blocks) w
    ((S.steps + 1) * round + i.val) (DemandRAM.oldCount X))
  (tableBase (BlockProgram.layout B base.val positions blocks)
    ((S.steps + 1) * round + i.val) (0 : Fin 6))
  10 (B.shrink.selectorBits : Word w) fuel raw p sel)
variable {ps₅ ps₆ ps₇ ps₈ metadata tail : List (Packet (BlockProgram.script B) w)}
variable {r : ShrinkOutput.TablesRun w}
variable (z : Finish B i X sel base positions blocks round cap
  branch.beforeOutput ps₅ ps₆ ps₇ ps₈ metadata tail r)
variable (live : round < blocks) (size : X.positions ≤ positions)
  (fit : endAddress (BlockProgram.layout B base.val positions blocks) < 2 ^ w)
local notation "mid" => post branch.beforeOutput (((ps₅ ++ ps₆) ++ ps₇) ++ ps₈)
local notation "out" => post mid tail

include z live size fit in
/-- Starting at the actual substep, append one occurrence to both the DFS
history and the retained parser snapshots. The geometry frame is the one
returned by the first 36 calendar visits. -/
theorem Finish.advance_oai {initial : TaggedLayer} {initialFrame : Fin 8 → Word w}
    {past : List (SelectedLevel B f hf)} {before : Memory w}
    (old new : Fin (L).levels) (oldAt : old.val = cur) (next : old.val + 1 = new.val)
      (index : past.length = old.val)
    (stored : CompiledResident.resident B f hf base positions blocks n initial initialFrame
      past X before)
    (sub : Substep v L old new (by change 6 ≤ 54; decide) before)
    (geometry : ∀ x, x < tab 0 ∨ nextHead ≤ x
      → branch.beforeOutput x = finalMemory v L old new before x) :
    CompiledResident.resident B f hf base positions blocks n initial initialFrame
      (past ++ [v]) ((v).pass.next (v).term) out := by
  have newAt : new.val = cur + 1 := by omega
  have ix := index.trans oldAt
  have floor := levelStart_mono L (Nat.zero_le cur)
  have cut : head + 66 ≤ tab 0 := by
    change head + 66 ≤ head + 66 + 6 * slotCapacity L + 0 * tableWords L
    omega
  have order : tab 0 ≤ tab 1 := (Nat.le_add_right ..).trans
    (tableEnd_le_tableBase L cur (show (0 : Fin 6) < 1 by decide))
  have nextBound : levelStart L (cur + 1) ≤ incidenceStart L (cur + 1) := Nat.le_add_right ..
  have through (x : ℕ) (hx : x < head + 30 ∨ CurrentGraph.graphCell L (cur + 1) x) :
      mid x = finalMemory v L old new before x := by
    rcases hx with low | h
    · exact (z.before_tail branch live size fit x (.inl ⟨by omega, .inl low⟩)).trans
        (geometry x (.inl (by omega)))
    · have a : nextHead ≤ x ∧ x < incidenceStart L (cur + 1) := by
        rcases h with h|h
        · change _ ∧ x < nextHead + 66; omega
        · exact ⟨(Nat.le_add_right ..).trans h.1, h.2⟩
      exact (z.before_tail branch live size fit x (.inr a)).trans (geometry x (.inr a.1))
  have earlier : InputFrame L cur before (finalMemory v L old new before) :=
    oldAt ▸ InputFrame.substep sub next
  have post8Frame : InputFrame L cur (finalMemory v L old new before) mid := by
    refine ⟨fun x _ hi => through x (.inl (by omega)), ?_⟩
    intro x hx
    obtain ⟨lo, hi⟩ := hx
    change head + 54 ≤ x at lo
    have cutEq : arrayBase L cur = tab 0 := by change _ = _ + 0 * _; omega
    rw [cutEq] at hi
    exact ((z.before_tail branch live size fit x (.inl ⟨hi.trans_le order, .inr (by omega)⟩)).trans
      (geometry x (.inl hi))).symm
  have stable := (earlier.trans post8Frame).trans (InputFrame.shrinkTail z.published)
  have length : mid (levelStart L 0 + 29) = (n : Word w) := by
    apply (through _ (.inl (by omega))).trans
    apply (sub.firstScalarTail v next 29 (by decide) (by change 29 < 54; decide)).trans
    exact (Fin.cast_val_eq_self _).symm.trans
      (congrArg (fun x : ℕ => (x : Word w)) stored.1.2.1.startup.length)
  have bnd := ShrinkResidentSources.bounds B i X base positions blocks round live size fit
  have ins := z.output.tail_inputs live size fit
  have counts := (ShrinkSlots.next_counts X B.shrink (S.shrink i) sel).2
  have countEq : IncidenceDirectory.slotCount ((v).pass.next (v).term) =
      ShrinkSlots.actualCount (ShrinkSlots.levelShape (b := b i) X) := counts
  have current := z.published.advance old new oldAt next index stored.1 sub fit
    (countEq.symm ▸ bnd.nextCapacity) (by
      rw [newAt, countEq]
      exact z.output.readbacks.incidence)
    (z.selectedEmission branch live size fit length) (fun x _ h => through x h)
  apply DetailedResident.append stored current
  · rw [ix]
    change CompiledResident.ShrinkPayload B base positions blocks n cur i X sel out
    refine ⟨bnd, ShrinkResidentSources.Data.capture branch z.output z.published live size fit,
      ShrinkResidentHeaders.Words.of_tail z.published ins.header ins.oldHeads ins.nextHeads
        z.output.readbacks ins.rows ins.pitch length live size fit,
      SelectedChildDirectory.Stored.of_shrink_tail z.published ins.header ins.pitch
        bnd.termRoom ins.rows length,
      ⟨ShrinkInput.demandHead (w := w) X (tab 0), fuel, p.beforeTerm, branch.terms, ?_⟩⟩
    have ten : (10 : Word w).val = 10 :=
      Nat.mod_eq_of_lt (show (10 : ℕ) < 2 ^ w by have := ins.header.room; omega)
    have tr := branch.termRun
    rw [ten] at tr
    exact tr
  · simpa only [ix] using stable.earlier
  · simpa only [ix] using stable.graph

end CompressorRecords.ShrinkScheduledFinish

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledFinish.Finish.advance_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledFinish.Finish.advance_oai.{u_1, u_2}
