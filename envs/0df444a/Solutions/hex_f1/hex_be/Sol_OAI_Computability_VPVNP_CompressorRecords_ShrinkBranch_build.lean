-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.build
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:52:28.643603+00:00
-- url     : https://prove2.me/submissions/ece8bd85-12bc-438c-bc6e-e2605e112fef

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
import Definitions.hex_4c.hex_98.Def_OAIQ684E020
import Theorems.hex_53.hex_b4.Thm_OAI_Computability_VPVNP_CompressorRecords_ChosenGeometry_build
import Theorems.hex_35.hex_fe.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkInput_build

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrink
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numeric addresses in the shrinking placement pass

An old position is scanned in base, color-mask, slot-label, tag, residual-lane order.
The four directory reads are the base color, base offset, base slot mate, and its
displacement. The low tag and lane fields are kept together when the offset and the
base displacement are applied. This computes both possible layout owners even when
the two endpoints are thin.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.Shrink

open Compression

private theorem join_div (g x : ℕ) {y : ℕ} (hy : y < 2 ^ g) : join g x y / 2 ^ g = x := by
  rw [join, Nat.mul_comm x, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hy, Nat.add_zero]

private theorem join_mod (g x : ℕ) {y : ℕ} (hy : y < 2 ^ g) : join g x y % 2 ^ g = y :=
  Nat.mul_add_mod_of_lt hy

private theorem join_lt {g j x y : ℕ} (hx : x < 2^j) (hy : y < 2^g) :
    join g x y < 2 ^ (j+g) := by
  rw [join, pow_add]
  calc
    x * 2^g + y < x * 2^g + 2^g := by omega
    _ = (x+1)*2^g := by ring
    _ ≤ 2^j*2^g := Nat.mul_le_mul_right _ hx

theorem decode_join (a c l b u h low : ℕ) (hu : u < 2^c) (hh : h < 2^a) (hl : low < 2^l) :
    decode a c l (join l (join a (join c b u) h) low) = ⟨b,u,h,low⟩ := by
  simp [decode, join_div _ _ hu, join_div _ _ hh, join_div _ _ hl,
    join_mod _ _ hu, join_mod _ _ hh, join_mod _ _ hl]

variable {V : Type} {n a g : ℕ}

theorem decode_oldNumber (order : V ≃ Fin n) (x : Old V a g) :
    decode a (colors a) (J a+g) (oldNumber order x) =
      ⟨(order x.1.1).val, (bitWordFinEquiv (colors a) x.2.1).val,
       (bitWordFinEquiv a x.2.2).val, lowNumber x.1.2⟩ :=
  decode_join _ _ _ _ _ _ _ (Fin.isLt _) (Fin.isLt _) (join_lt (Fin.isLt _) (Fin.isLt _))

end CompressorRecords.Shrink

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleRoleIndex
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Converting the old source-port order to the role-record order

The shrink role table keeps the residual lane as its last digit. Its preceding
digits are the same normalized source-port key used to sort CD records.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleKeys

open Compression

variable {V : Type} {n a g : ℕ}
variable (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin n)

/-- Reindex every old actual wire, including thick wires and parallel padding. -/
theorem oldArcIndex_eq_key_lane (e : OldArc V a g) :
    (Slots.oldArcIndex (orderedDyadicPacking G order) order (bitWordFinEquiv (Shrink.J a))
      (bitWordFinEquiv g) e).val =
      keyAt order false e * 2^g + (bitWordFinEquiv g e.1.1.2.2).val := by
  rw [keyAt, Shrink.decode_oldNumber, numericKey]
  dsimp only
  have ht : Shrink.lowNumber (sourcePosition e).1.2 / 2^g =
      (bitWordFinEquiv (Shrink.J a) e.1.1.2.1).val := by
    unfold Shrink.lowNumber Shrink.join
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero]
    rfl
  rw [ht]
  let x := (order e.1.1.1).val
  let t := (bitWordFinEquiv (Shrink.J a) e.1.1.2.1).val
  let s := e.1.2.val
  let u := (bitWordFinEquiv (Shrink.colors a) e.2.1).val
  let h := (bitWordFinEquiv a e.2.2).val
  let v := (bitWordFinEquiv g e.1.1.2.2).val
  let d := 2^a
  let C := 2^(Shrink.colors a)
  let J := 2^(Shrink.J a)
  change v + 2^g * ((h+d*u)+C*d*s+d*(C*d)*t+J*(d*(C*d))*x) =
    ((((x*J+t)*d+s)*C+u)*d+h)*2^g+v
  ring

end CompressorRecords.BundleKeys

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsBundleWidthScatter
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.Compression.tagWord_neg _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_after _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_choiceBits _root_.OAI.Computability.VPVNP.LiveHeaderBounded.activeReport_probes _root_.OAI.Computability.VPVNP.LiveHeaderBounded.closedReport_probes _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.length_events _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sorting the old widths by absolute bundle and rank

One burst call per old outgoing port reads its bucket, its rank, and its width.
It copies the width directly into that rank of the corresponding bundle row.
Each row is visited in old-port scan order but is stored in sorted key order.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.BundleWidthScatter

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData BundleLists

variable {w : ℕ}

private theorem filled_step {p : Fin 5 → Word w} {initial m : Memory w} {k A : ℕ}
    {payload : Word w → Word w → Word w} (reg : Regions p initial A)
    (prior : Filled p initial m k payload) (hk : k < A) :
    Filled p initial (writeMemory m (outAddress p m (word k))
      (payload (word k) (width p m (word k)))) (k+1) payload := by
  have read (t : Fin 3) : m (source p t (word k)).val = initial (source p t (word k)).val :=
    prior.frame _ (fun j hj ↦ reg.apart t k hk j (hj.trans hk))
  have ha : outAddress p m (word k) = outAddress p initial (word k) := by simp only [outAddress, read]
  have hw : width p m (word k) = width p initial (word k) := read 2
  rw [ha,hw]
  constructor
  · intro j hj
    by_cases he : j = k
    · simp [he,writeMemory]
    · have hne : (outAddress p initial (word j)).val ≠ (outAddress p initial (word k)).val :=
        fun h ↦ he (reg.unique j (by omega) k hk (Fin.ext h))
      simpa only [writeMemory, ite_eq_right hne] using prior.readback j (by omega)
  · intro a outside
    rw [writeMemory, ite_eq_right (outside k (by omega))]
    exact prior.frame _ (fun j hj ↦ outside j (by omega))

/-- Scatter a word computed from the port index and the third input column.
All workers using this layout share the same address, frame and cost proof. -/
theorem scatter_values {C : Type*} (program : Program w C) (fuel ticks : ℕ)
    (p : Fin 5 → Word w) (initial : Memory w) (A : ℕ) (reg : Regions p initial A)
    (payload : Word w → Word w → Word w)
    (worker : ∀ (mem : Memory w) (i : Word w), ∃ es,
      execute program fuel (program.start i) mem [] = some ⟨es,some (i+1)⟩ ∧
      after mem es = writeMemory mem (outAddress p mem i) (payload i (width p mem i)) ∧
      es.length = ticks ∧ countProbes es = 4) :
    ∃ rs, runSegment program fuel (some 0) initial (List.replicate A []) = some rs ∧
      endState (some 0) rs = some (word A) ∧ Filled p initial (after initial (eventLog rs)) A payload ∧
      rs.length = A ∧ (∀ r ∈ rs, r.events.length = ticks ∧ r.probes = 4) ∧ RAMBuckets.cost Report.probes rs = 5*A := by
  have aux (n k : ℕ) (m : Memory w) (prior : Filled p initial m k payload) (hk : k+n ≤ A) :
      ∃ rs, runSegment program fuel (some (word k)) m (List.replicate n []) = some rs ∧
        endState (some (word k)) rs = some (word (k+n)) ∧ Filled p initial (after m (eventLog rs)) (k+n) payload ∧
        rs.length = n ∧ (∀ r ∈ rs, r.events.length = ticks ∧ r.probes = 4) ∧ RAMBuckets.cost Report.probes rs = 5*n := by
    induction n generalizing k m with
    | zero => exact ⟨[],rfl,rfl,prior,rfl,by simp,rfl⟩
    | succ n ih =>
      obtain ⟨es,he,hm,hl,hp⟩ := worker m (word k)
      let r : Report w := ⟨es,some (word k+1)⟩
      have hn : word (w := w) k+1 = word (k+1) := by
        apply Fin.ext
        simp [word, Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod]
      have eqn : (k+1)+n = k+(n+1) := by omega
      have next : Filled p initial (after m es) (k+1) payload := hm ▸ filled_step reg prior (by omega)
      obtain ⟨rs,hr,hs,hf,hlen,hw,hc⟩ := ih (k+1) (after m es) next (by omega)
      refine ⟨r::rs, ?_, ?_, ?_, by simp [hlen], ?_, ?_⟩
      · rw [List.replicate_succ, runSegment, he, hn]
        simpa only [r, hn, Option.map_some] using congrArg (Option.map (r :: ·)) hr
      · change endState (some (word k+1)) rs = _
        rw [hn,hs,eqn]
      · change Filled p initial ((es ++ eventLog rs).foldl BurstRAM.update m) _ payload
        rw [List.foldl_append, ← eqn]; exact hf
      · intro s h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨hl,hp⟩
        · exact hw s h
      · rw [RAMBuckets.cost, show r.probes = 4 from hp, hc, Nat.mul_succ]; omega
  simpa only [word, Fin.ofNat_zero, Nat.zero_add] using aux A 0 initial ⟨by simp, fun _ _ ↦ rfl⟩ (by omega)

variable {V H Tag L : Type} {d c n A : ℕ}
variable [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]
variable (P : PackingData V H Tag L d c) (cd : P.BundleNumbering) (dd : P.ThickNumbering)

private theorem arc_eq_of_rank {a a' : Arc V H Tag L d c}
    (h : bucketOf P a = bucketOf P a') (r : rankOf P cd dd a = rankOf P cd dd a') : a = a' := by
  rw [rank_at P cd dd h, rank_at P cd dd (a := a') rfl] at r
  exact congrArg Subtype.val ((fiberNumber P cd dd _).injective (Fin.ext r))

variable (arcs : Arc V H Tag L d c ≃ Fin A) (site : Site V Tag L ≃ Fin n)

private theorem slot_lt {p : Fin 5 → Word w} (layout : Layout p A n d c)
    (a : Arc V H Tag L d c) : rankOf P cd dd a < (p 3).val := by
  apply (fiberNumber P cd dd _ ⟨a,rfl⟩).isLt.trans_le
  apply le_trans _ layout.slots
  cases bucketOf P a with
  | inl b => change 2^c*d/4 ≤ 3*(2^c*d)/4; omega
  | inr b => rfl

private theorem offset_lt {p : Fin 5 → Word w} (layout : Layout p A n d c)
    (a : Arc V H Tag L d c) : offset P cd dd site (p 3).val a < (n*d+n*d)*(p 3).val := by
  have hb := Nat.mul_le_mul_right (p 3).val (bucketIndex site (bucketOf P a)).isLt
  rw [Nat.succ_mul] at hb
  have hs := slot_lt P cd dd layout a
  dsimp [offset]
  omega

theorem output_eq {p : Fin 5 → Word w} {initial : Memory w} {old : Arc V H Tag L d c → ℕ}
    (layout : Layout p A n d c) (h : RankedInput P cd dd arcs site p initial old)
    (a : Arc V H Tag L d c) : (outAddress p initial (arcWord arcs a)).val =
      (p 4).val + offset P cd dd site (p 3).val a := by
  rw [outAddress,h.owners,h.ranks]
  have hs := slot_lt P cd dd layout a
  have fit := layout.rectangle
  have bound := offset_lt P cd dd site layout a
  dsimp [offset] at bound ⊢
  rw [Fin.val_add, Fin.val_add, Fin.val_mul, Fin.val_natCast, Fin.val_natCast,
    Nat.mod_eq_of_lt ((bucketIndex site _).isLt.trans_le layout.bucketsFit),
    Nat.mod_eq_of_lt (hs.trans (p 3).isLt), Nat.mod_add_mod, Nat.mod_eq_of_lt (show (bucketIndex site (bucketOf P a)).val * (p 3).val < 2^w by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem offset_inj {p : Fin 5 → Word w} (layout : Layout p A n d c) :
    Function.Injective (offset P cd dd site (p 3).val) := by
  intro a a' he
  have h := slot_lt P cd dd layout a
  have h' := slot_lt P cd dd layout a'
  unfold offset at he
  have hr := congrArg (· % (p 3).val) he
  rw [Nat.mul_add_mod_of_lt h,Nat.mul_add_mod_of_lt h'] at hr
  rw [hr, Nat.add_right_cancel_iff] at he
  have hq := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt h) he
  exact arc_eq_of_rank P cd dd ((bucketIndex site).injective (Fin.ext hq)) hr

theorem regions_of_layout {p : Fin 5 → Word w} {initial : Memory w} {old : Arc V H Tag L d c → ℕ}
    (layout : Layout p A n d c) (h : RankedInput P cd dd arcs site p initial old) : Regions p initial A := by
  have eqv (j : ℕ) (hj : j < A) :
      (outAddress p initial (word j)).val = (p 4).val + offset P cd dd site (p 3).val (arcs.symm ⟨j,hj⟩) := by
    simpa [arcWord] using output_eq P cd dd arcs site layout h (arcs.symm ⟨j,hj⟩)
  constructor
  · intro t j hj l hl
    have ht := layout.sourceFits t
    have hr := offset_lt P cd dd site layout (arcs.symm ⟨l,hl⟩)
    rw [eqv l hl, source, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
    rcases layout.apart t with hs | hs <;> omega
  · intro j hj l hl e
    have he := congrArg Fin.val e
    rw [eqv j hj, eqv l hl, Nat.add_left_cancel_iff] at he
    have ha := offset_inj P cd dd site layout he
    exact congrArg Fin.val (arcs.symm.injective ha)

end CompressorRecords.BundleWidthScatter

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
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermSelection
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.refreshProcedure_error _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shrinking choices from the physical balanced and original wire widths

The gather and the fused term verifier run on successive memory states.
Their successful streams biject with the actual six-party terms at the
packed CD motifs. Grid, repetition and payload words remain available at
the same dense ordinal for scoring and interval subdivision.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermSelection

open Compression Compression.PackingData MotifGrid MotifBlocks MotifConversion ShrinkMotif BurstRAM
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable {a g w : ℕ} (X : State a (packingLaneBits a g))

local notation "N" => ShrinkTermInputs.motifCount X
local notation "roles" => ShrinkSliceArrays.supplyRoles
local notation "demand" => ShrinkTermInputs.demand X

set_option maxHeartbeats 1600000 in
theorem native (dense term : BurstRAM.Word w) (stride : ℕ) (wide : 10 ≤ stride)
    (sep : dense.val+N*2 ≤ term.val) (room : term.val+N*stride < 2^w)
    (mem : Memory w) (pairs : ShrinkTermInputs.statePairs X dense mem)
    (fit : fitConstant F+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (cap : ℕ) (hcap : TermWorker.budget F 2 8 w X.maxWireWidth ≤ cap) :
    (∀ bs : Fin N → List Bool, (runSegment (termProgram F dense term stride) cap (some 0) mem (List.ofFn bs)).isSome ↔
      ∃! s : X.ShrinkSelection F, bs = tapes F X s w) ∧
    ∀ s : X.ShrinkSelection F, ∃ rs, Written F X dense term stride cap s mem rs := by
  let L := ShrinkTermInputs.termRows X dense term stride wide sep room
  have hin := ShrinkTermInputs.inputs X dense term stride wide sep room mem pairs
  have hw (j : Fin N) (e : Bool) : demand j e ≤ X.maxWireWidth :=
    X.packingData.shrinkDemandWidths_le (State.two_le_packingColors _) (Nat.two_pow_pos _)
      X.shrinkNumber X.packingWidth (fun _ => X.width_le_maxWireWidth _) _ e
  have haddr : TermWorker.Addresses L (addr dense term stride) :=
    TermWorker.addresses_strided (n := 8) _ _ _ _ le_rfl wide sep room
  obtain ⟨legal,chosen⟩ := (TermWorker.scan_native F finTwoEquiv roles demandMass_pos supplyMass_pos).choose_spec
    N X.maxWireWidth w fit L (addr dense term stride) haddr demand hw mem hin cap hcap
  constructor
  · intro bs
    rw [legal]
    let P := fun v : TermRecordScan.Choices F demand =>
      bs = fun j => TermRecordScan.tape F roles (demand j) w (v j).val
    let E := reindex F X
    change (∃! v, P v) ↔ ∃! s, P (E s)
    constructor
    · rintro ⟨v,hv,uniq⟩
      exact ⟨E.symm v,by simpa using hv,fun s hs => E.injective (by simpa using uniq _ hs)⟩
    · rintro ⟨s,hs,uniq⟩
      refine ⟨E s,hs,fun v hv => ?_⟩
      have h := uniq (E.symm v) (by simpa using hv)
      simpa using congrArg E h
  · intro s
    obtain ⟨rs,hr,fields,frame,cursor,count,bs,probes,steps⟩ := chosen (reindex F X s)
    refine ⟨rs,hr,fun m => ?_,fun x h => frame x (fun i => ?_),cursor,count,bs,probes,steps⟩
    · let j := (ShrinkMotifOrder.entries X).symm m
      have h := fields j
      have eqn : ShrinkMotifOrder.entries X j = m := (ShrinkMotifOrder.entries X).apply_symm_apply m
      have hb : L.base j = rowBase X term stride m := by
        change Fin.ofNat _ (term.val+j.val*stride) = Fin.ofNat _ (term.val+_*stride)
        rw [ShrinkMotifOrder.entries_ordinal]
      rw [hb] at h
      change TermRecordScan.Fields F roles demandMass_pos
        (X.packingData.shrinkDemandWidths X.shrinkNumber X.packingWidth (ShrinkMotifOrder.entries X j))
        (s (ShrinkMotifOrder.entries X j)).val _ _ at h
      rwa [eqn] at h
    · have endRow := Nat.mul_le_mul_right stride i.isLt
      rw [Nat.succ_mul] at endRow
      have hb : (L.base i).val = term.val+i.val*stride := Nat.mod_eq_of_lt (by omega)
      change x < (L.base i).val ∨ (L.base i).val + 2+8 ≤ x
      rw [hb]; omega

end CompressorRecords.ShrinkTermSelection

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkTermPhases
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The consecutive demand-gather and term-selection segments

The first segment reads the balanced AB table and old CD table. Its final
memory is the initial memory of the second segment. The second segment
admits precisely the paper's term choices. Its final memory contains
both the selected term rows and the original widths and starts needed
by the shrinking kernel.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkTermSelection

open Compression Compression.PackingData MotifGrid MotifBlocks ShrinkMotif BurstRAM
open scoped Classical

variable {a g w : ℕ} {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)
variable (X : State a (packingLaneBits a g))

local notation "N" => ShrinkTermInputs.motifCount X

set_option maxHeartbeats 1000000 in
theorem gather_select (thick cdRows ab : Fin 5 → BurstRAM.Word w) (dense term : BurstRAM.Word w)
    (stride : ℕ) (wide : 10 ≤ stride) (sep : dense.val+N*2 ≤ term.val)
    (room : term.val+N*stride < 2^w) (ref : Memory w) (stored : oldRows X thick cdRows ab ref)
    (layout : ShrinkDemandGather.Layout (bundles X) (ranks a) (ShrinkTermInputs.operands cdRows ab dense))
    (earlier : ShrinkDemandFrame.Before (bundles X) (2^(2*2^a+1)*2^a/4) (ranks a) thick cdRows ab dense.val)
    (fit : fitConstant F+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (cap : ℕ) (gatherCap : ShrinkDemandGather.cost < cap) (termCap : TermWorker.budget F 2 8 w X.maxWireWidth ≤ cap) :
    ∃ gs, ShrinkDemandGather.Gathered (bundles X) (ranks a) (ShrinkTermInputs.operands cdRows ab dense) cap ref gs ∧
      let mem := after ref (eventLog gs)
      (∀ bs : Fin N → List Bool, (runSegment (termProgram F dense term stride) cap (some 0) mem (List.ofFn bs)).isSome ↔
        ∃! s : X.ShrinkSelection F, bs = tapes F X s w) ∧
      ∀ s : X.ShrinkSelection F, ∃ ts, Written F X dense term stride cap s mem ts ∧
        oldRows X thick cdRows ab (after mem (eventLog ts)) := by
  obtain ⟨gs,hgs,hpair⟩ := ShrinkTermInputs.gather X.packingData (Shrink.packedIndex X.baseIndex) X.packingWidth
    X.shrinkNumber X.shrinkOrder thick cdRows ab dense ref stored layout gatherCap
  let mid := after ref (eventLog gs)
  obtain ⟨legal,full⟩ := native F X dense term stride wide sep room mid hpair fit cap termCap
  refine ⟨gs,hgs,legal,fun s => ?_⟩
  obtain ⟨ts,hw⟩ := full s
  refine ⟨ts,hw,ShrinkDemandFrame.retain stored earlier (fun x hx => ?_)⟩
  exact (hw.frame x (.inl (by omega))).trans (hgs.frame x (.inl hx))

end CompressorRecords.ShrinkTermSelection

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkPlacement
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Four consecutive placement columns for a shrinking pass

The two short greedy columns are indexed by old base vertex. The mate and
shift columns are indexed by old base port. The output rectangles are
indexed by all old sites. These separate extents allow the four rectangles
to begin immediately after the old directories.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkPlacement

open BurstRAM Compression PrimedStackRAM ShrinkRAM

variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w)
local notation "N" => Fintype.card X.Base
local notation "S" => N*2^(packingLaneBits a g)
local notation "C" => Shrink.colors a
local notation "J" => Shrink.J a

variable (color offset : Word w) (base : ℕ) (layout : Bool)
local notation "p" => bank X T color offset base layout

theorem params (room : stop X base < 2^w) : Params p a C J g layout := by
  have hsite : S < 2^w := by change base+4*S < _ at room; omega
  have hp : 2^(packingLaneBits a g) < 2^w := (Nat.le_mul_of_pos_left _ (Fintype.card_pos : 0 < N)).trans_lt hsite
  have fit (j : ℕ) (hj : j ≤ packingLaneBits a g) : 2^j < 2^w :=
    (Nat.pow_le_pow_right Nat.zero_lt_two hj).trans_lt hp
  have hg := fit g (by simp only [packingLaneBits]; omega)
  have hj := fit J (by simp only [packingLaneBits,Shrink.J]; omega)
  have hd := fit a (by simp only [packingLaneBits]; omega)
  have hc := fit C (by simp only [packingLaneBits,Shrink.colors]; omega)
  have hlow := fit (J+g) (by simp only [packingLaneBits,Shrink.J]; omega)
  have hc' := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hc
  have he : C-1 < 2^w := (Nat.sub_le ..).trans_lt (hc'.trans Nat.lt_two_pow_self)
  have h2 : 2 < 2^w := (Nat.pow_le_pow_right Nat.zero_lt_two (show 1 ≤ C by unfold Shrink.colors; omega)).trans_lt hc
  exact ⟨Nat.mod_eq_of_lt hg,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hd,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt he,
    rfl,hlow,by omega,h2⟩

end CompressorRecords.ShrinkPlacement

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
local notation "sh" => placementBank X T start

namespace Run

variable {X T start} {m : Memory w} (r : Run X T start m)

/-- Public parameters of the deterministic preliminary placement scan. -/
theorem bankParams (_r : Run X T start m) (room : stop X start < 2^w) :
    ShrinkRAM.Params sh a (Shrink.colors a) (Shrink.J a) g false := by
  have h := range_bounds X start
  exact ShrinkPlacement.params X T _ _ _ false (h.2.2.1.trans_lt (h.2.2.2.trans_lt room))

end Run

end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkInputTerms
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selecting shrinking terms from a completed graph-input pass

The first free cell of the input construction is the dense demand head.
The next two cells per motif hold the AB/CD pair, followed by one strided
term descriptor per motif. The reports consume exactly the original
shrinking choices. Every cell of the completed graph-input arena survives
both scans, including its incidence directory, colors, offsets and old
field starts.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput

open BurstRAM Compression Compression.PackingData ShrinkRankSpace MotifGrid MotifBlocks ShrinkMotif
open scoped Classical

variable {w a g : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w) (start : ℕ)

local notation "B" => ShrinkTermSelection.bundles X
local notation "Q" => ShrinkTermSelection.ranks a
local notation "N" => B*Q

variable {k : Type*} [_root_.Field k] {factor : ℝ}
variable (F : FixedBlock k demandSource demandTarget supply
  (realWidths demandMass) (realWidths supplyMass) (31/16) factor)


set_option maxHeartbeats 900000 in
theorem gather_select_from (before : Memory w)
    (stored : ShrinkTermSelection.oldRows X (thickBank X T start) (cdBank X T start) (piecesBank X T start) before)
    (stride : ℕ) (wide : 10 ≤ stride) (room : termEnd X start stride < 2^w)
    (fit : ShrinkTermSelection.fitConstant F+4*Nat.clog 2 (X.maxWireWidth+1) ≤ w)
    (cap : ℕ) (gatherCap : ShrinkDemandGather.cost < cap) (termCap : TermWorker.budget F 2 8 w X.maxWireWidth ≤ cap) :
    ∃ gs, ShrinkDemandGather.Gathered B Q (pairBank X T start) cap before gs ∧
      let mid := after before (eventLog gs)
      (∀ bs : Fin (ShrinkTermInputs.motifCount X) → List Bool,
        (runSegment (ShrinkTermSelection.termProgram F (demandHead X start) (termHead X start) stride)
          cap (some 0) mid (List.ofFn bs)).isSome ↔
          ∃! s : X.ShrinkSelection F, bs = ShrinkTermSelection.tapes F X s w) ∧
      ∀ s : X.ShrinkSelection F, ∃ ts,
        ShrinkTermSelection.Written F X (demandHead X start) (termHead X start) stride cap s mid ts ∧
        ShrinkTermSelection.oldRows X (thickBank X T start) (cdBank X T start) (piecesBank X T start)
          (after mid (eventLog ts)) ∧
        ∀ addr < stop X start, after mid (eventLog ts) addr = before addr := by
  obtain ⟨layout,earlier,sep,termRoom⟩ := termLayout X T start stride room
  obtain ⟨gs,scan,legal,full⟩ := ShrinkTermSelection.gather_select F X (thickBank X T start) (cdBank X T start)
    (piecesBank X T start) (demandHead X start) (termHead X start) stride wide sep termRoom before
    stored layout earlier fit cap gatherCap termCap
  refine ⟨gs,scan,legal,fun s => ?_⟩
  obtain ⟨ts,hs,hrows⟩ := full s
  refine ⟨ts,hs,hrows,fun addr h => ?_⟩
  have hd : (demandHead (w := w) X start).val = stop X start :=
    Nat.mod_eq_of_lt (by change stop X start+2*N+N*stride < 2^w at room; omega)
  exact (hs.frame addr (.inl (by omega))).trans (scan.frame addr (.inl (hd ▸ h)))


end CompressorRecords.ShrinkInput

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkSelectedInputs
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Old directories available when a shrinking layout has been selected

The term bank starts after the deterministic input arena. Therefore both
greedy columns and the actual incidence arrays fit below the selected
layout's fresh score, position and role tables.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkInput.Run

open BurstRAM Compression

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : Run X T start m)

private theorem origin_bounds : start ≤ placementBase X start ∧ placementBase X start ≤ stop X start := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := range_bounds X start
  exact ⟨h₀,h₁.trans (h₂.trans h₃)⟩

include r

theorem selectedInputs (termBase stride : Word w) (later : stop X start ≤ termBase.val) :
    SelectedArena.OldInputs X termBase stride (placementBank X T start) T := by
  obtain ⟨hc,ho,hm,hs⟩ := r.inputBounds
  obtain ⟨h₀,h₁⟩ := origin_bounds (X := X) (start := start)
  have h : placementBase X start ≤ SelectedArena.origin X termBase stride :=
    h₁.trans (later.trans (Nat.le_add_right ..))
  exact ⟨hc.trans h, ho.trans h, hm.trans h, hs.trans h, (r.greedy.old 3).trans (h₀.trans h)⟩

theorem selectedActualInputs (termBase stride : Word w) (later : stop X start ≤ termBase.val) :
    T.actualIn.val+DemandRAM.oldCount X ≤ SelectedArena.origin X termBase stride ∧
      T.width.val+DemandRAM.oldCount X ≤ SelectedArena.origin X termBase stride := by
  obtain ⟨h₀,h₁⟩ := origin_bounds (X := X) (start := start)
  have h := h₀.trans (h₁.trans (later.trans (Nat.le_add_right termBase.val (SelectedArena.motifs X*stride.val))))
  exact ⟨(r.greedy.old 4).trans h,(r.greedy.old 5).trans h⟩

/-- Specialization to the native term bank after the compact AB/CD pairs. -/
theorem termInputs (stride : Word w) (room : termEnd X start stride.val < 2^w) :
    SelectedArena.OldInputs X (termHead X start) stride (placementBank X T start) T ∧
    T.actualIn.val+DemandRAM.oldCount X ≤ SelectedArena.origin X (termHead X start) stride ∧
    T.width.val+DemandRAM.oldCount X ≤ SelectedArena.origin X (termHead X start) stride := by
  let M := ShrinkTermSelection.bundles X * ShrinkTermSelection.ranks a
  change stop X start+2*M+M*stride.val < _ at room
  have h : stop X start ≤ (termHead (w := w) X start).val := by
    change stop X start ≤ (stop X start+2*M) % (2^w)
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  exact ⟨r.selectedInputs _ stride h,r.selectedActualInputs _ stride h⟩

end CompressorRecords.ShrinkInput.Run

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkMotifAbsolute
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.Compression.BlockSchedule.Templates.shrinkProcedure_error _root_.OAI.Computability.VPVNP.Compression.PackingData.localAWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localBWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localCWord_eval _root_.OAI.Computability.VPVNP.Compression.PackingData.localDWord_eval _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_memory _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.Segment.append_state _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_ordinary _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_scratch _root_.OAI.Computability.VPVNP.CompressorRecords.FlatRows.registers_slot _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.initialMemory_label_offset _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.WalkLayout.prefixMemory_zero _root_.OAI.Computability.VPVNP.CompressorRecords.Greedy.readRows_length _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.Core.cost_append _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_memory _root_.OAI.Computability.VPVNP.CompressorRecords.OnlineWorkspace.framedSegment_state _root_.OAI.Computability.VPVNP.CompressorRecords.PayloadWrite.overlay_nil _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_one _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.select_zero _root_.OAI.Computability.VPVNP.LiveCountedStage.guardEvents_length _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_after _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_choices _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_probes _root_.OAI.Computability.VPVNP.LiveCountedStage.prefixReport_result _root_.OAI.Computability.VPVNP.LiveNominations.sweepEquiv_apply _root_.OAI.Computability.VPVNP.LiveStageLink.code_body _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_boot1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_compareTag _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff0 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff1 _root_.OAI.Computability.VPVNP.LiveStageLink.code_handoff2 _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan _root_.OAI.Computability.VPVNP.LiveStageLink.code_scan_end _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_addr _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_reg _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tag _root_.OAI.Computability.VPVNP.LiveStageLink.withExtras_tmp _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_memory _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_probes _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.bitReport_result _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.value_wordBits _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.after_report _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.probes_eq_probeCount _root_.OAI.Computability.VPVNP.PrimedInputRAM.Item.report_result _root_.OAI.Computability.VPVNP.PrimedInputRAM.PhysicalSchedule.pathEquiv_val _root_.OAI.Computability.VPVNP.PrimedInputRAM.encodeBit_eq_one _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_owner _root_.OAI.Computability.VPVNP.PrimedInputRAM.execute_cell_skip _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_halt _root_.OAI.Computability.VPVNP.PrimedInputRAM.start_item _root_.OAI.Computability.VPVNP.RAMSort.compareSlots_steps _root_.OAI.Computability.VPVNP.RAMTape.ISA.stagedBank_empty _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_extra _root_.OAI.Computability.VPVNP.RAMTape.ProcessorPublic.recordResult_site _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.div_val _root_.OAI.Computability.VPVNP.CompressorRecords.ShrinkRAM.mod_val _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_false _root_.OAI.Computability.VPVNP.PrimedCounter.GuessWord.digit_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute role-table identifiers in dense CD piece order

A source port gives its residual lane by division by the old degree and
reduction modulo the lane radix. Append this lane to its normalized CD key
and scatter the resulting word by classified owner and sorted rank. The
preceding rectangle receives the thick wires' auxiliary words. The CD
rectangle has one entry for every motif and no holes.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.MotifAbsolute

open BurstRAM BurstRAM.PrivateRAM PrimedStackRAM Compression Compression.PackingData
open BundleLists BundleKeys BundleWidthScatter

variable {w : ℕ}

theorem native (p : Fin 7 → Word w) (m : Memory w) (i : Word w) :
    let M := (template visit 0).instantiate w p
    execute M.program 25 (M.program.start i) m [] = some ⟨events p m i,some (i+1)⟩ := by
  change execute ((template visit 0).instantiate w p).program (1+visit.length)
    ⟨_,i,fun _ ↦ 0,fun _ ↦ 0⟩ m [] = _
  rw [execute_template, run_eq_trace]
  rfl

theorem run (p : Fin 7 → Word w) (initial : Memory w) (A : ℕ) (reg : Regions (columns p) initial A) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 25 (some 0) initial (List.replicate A []) = some rs ∧
      endState (some 0) rs = some (word A) ∧ Filled (columns p) initial (after initial (eventLog rs)) A (payload p) ∧
      rs.length = A ∧ (∀ r ∈ rs, r.events.length = 24 ∧ r.probes = 4) ∧ RAMBuckets.cost Report.probes rs = 5*A := by
  apply scatter_values _ _ _ (columns p) initial A reg (payload p)
  exact fun m i ↦ ⟨events p m i,native p m i,rfl,rfl,rfl⟩

variable {V H Tag L : Type} {d c n : ℕ} [AddCommGroup H] [AddCommGroup Tag] [AddCommGroup L]

theorem denseIndex_val (P : PackingData V H Tag L d c) (site : Site V Tag L ≃ Fin n)
    (cd : P.BundleNumbering) (b : _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.Port V Tag L d) (x : P.MotifFiber b) :
    (denseIndex P site cd x.1).val = (portIndex site b).val*pieceCount d c + (cd b x).val := by
  rcases x with ⟨x,hx⟩
  subst b
  change _ + _ * _ = _ * _ + _
  ac_rfl

variable {a g N : ℕ} (G : LiftedSlots V (2^a) (BitWord (packingLaneBits a g))) (order : V ≃ Fin N)

local notation "P" => orderedDyadicPacking G order
local notation "D" => 2^a
local notation "C" => Shrink.colors a
local notation "J" => Shrink.J a
local notation "A" => (N*2^(packingLaneBits a g))*D
local notation "B" => numBundles N a g
local notation "Q" => pieceCount D C
local notation "arcs" => oldArcOrder (a := a) (g := g) order
local notation "sites" => Shrink.packedIndex (a := a) (g := g) order

private theorem lane_value (e : OldArc V a g) :
    (arcs e).val / D % 2^g = (bitWordFinEquiv g e.1.1.2.2).val := by
  rw [oldArcOrder_val, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt e.1.2.isLt, Nat.add_zero]
  let high := Shrink.join a (Shrink.join C (order e.1.1.1).val (bitWordFinEquiv C e.2.1).val)
    (bitWordFinEquiv a e.2.2).val
  let tag := (bitWordFinEquiv J e.1.1.2.1).val
  let lane := (bitWordFinEquiv g e.1.1.2.2).val
  change (high*2^(J+g) + (tag*2^g+lane)) % 2^g = lane
  rw [pow_add, show high*(2^J*2^g)+(tag*2^g+lane) = (high*2^J+tag)*2^g+lane by ring,
    Nat.mul_add_mod_of_lt (Fin.isLt _)]

theorem payload_motif (p : Fin 7 → Word w) (hd : (p 5).val = D) (hl : (p 6).val = 2^g)
    (ha : A ≤ 2^w) (e : (P).Motif) :
    payload p (arcWord arcs e.1) (word (keyAt order false e.1)) = word ((absoluteIndex G order e.1).val) := by
  let i := arcWord (w := w) arcs e.1
  have hi : i.val = (arcs e.1).val := Nat.mod_eq_of_lt ((arcs e.1).isLt.trans_le ha)
  have divVal : (BinaryOp.div.eval i (p 5)).val = i.val/(p 5).val := Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt i.isLt)
  have hmod : BinaryOp.mod.eval (BinaryOp.div.eval i (p 5)) (p 6) =
      word (bitWordFinEquiv g e.1.1.1.2.2).val := by
    change Fin.ofNat _ ((BinaryOp.div.eval i (p 5)).val % (p 6).val) = _
    rw [divVal,hi,hd,hl,lane_value order e.1]
  have hr : p 6 = word (2^g) := Fin.ext (by rw [← hl]; exact (Nat.mod_eq_of_lt (p 6).isLt).symm)
  change word _ * p 6 + BinaryOp.mod.eval (BinaryOp.div.eval i (p 5)) (p 6) = _
  rw [hmod,hr]
  change _ = word (Slots.oldArcIndex P order (bitWordFinEquiv J) (bitWordFinEquiv g) e.1).val
  rw [oldArcIndex_eq_key_lane G order]
  apply Fin.ext
  simp [word, Fin.val_add, Fin.val_mul, Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod]

/-- A single physical scan emits every requested absolute motif identifier
into its dense rank cell. Its frame preserves every address outside occupied
CD and thick scratch cells. -/
theorem graph_run (p : Fin 7 → Word w) (initial : Memory w) (cd : (P).BundleNumbering) (dd : (P).ThickNumbering)
    (denseBase : Word w) (layout : BundleWidthScatter.Layout (columns p) A (N*(2^J*2^g)) D C)
    (hd : (p 5).val = D) (hl : (p 6).val = 2^g) (stride : ((columns p) 3).val = Q)
    (dense : denseBase.val = ((columns p) 4).val + B*Q) (read : Inputs G order p initial cd dd) :
    let M := (template visit 0).instantiate w p
    ∃ rs, runSegment M.program 25 (some 0) initial (List.replicate A []) = some rs ∧
      endState (some 0) rs = some (word A) ∧ Filled (columns p) initial (after initial (eventLog rs)) A (payload p) ∧
      rs.length = A ∧ (∀ r ∈ rs, r.events.length = 24 ∧ r.probes = 4) ∧ RAMBuckets.cost Report.probes rs = 5*A ∧
      Directory G order cd denseBase (after initial (eventLog rs)) := by
  let q := columns p
  let old := fun e ↦ (width q initial (arcWord arcs e)).val
  have hcols : RankedInput P cd dd arcs sites q initial old := ⟨read.owners,read.ranks,fun _ ↦ rfl⟩
  have ha : A ≤ 2^w := by have := layout.sourceFits 0; omega
  have hcard := Fintype.card_congr ((arcs).symm.trans (absoluteIndex G order))
  simp only [Fintype.card_fin] at hcard
  obtain ⟨rs,hr,he,hf,hln,hw,hc⟩ := run p initial A (regions_of_layout P cd dd arcs sites layout hcols)
  refine ⟨rs,hr,he,hf,hln,hw,hc,fun i ↦ ?_⟩
  let m := (denseIndex P sites cd).symm i
  let b := (P).bundle m
  let x : (P).MotifFiber b := ⟨m,rfl⟩
  have hx : (denseIndex P sites cd x.1).val = i.val := congrArg Fin.val ((denseIndex P sites cd).apply_symm_apply i)
  have hdense := (denseIndex_val P sites cd b x).symm.trans hx
  have dest := output_eq P cd dd arcs sites layout hcols x.1.1
  change (outAddress q initial (arcWord arcs x.1.1)).val = (q 4).val +
    ((bucketIndex sites (bucketOf P x.1.1)).val*(q 3).val + rankOf P cd dd x.1.1) at dest
  rw [bucketOf_motif P x.1, rank_motif P cd dd x, show (bucketIndex sites (.inr ((P).bundle x.1))).val = B+
    (portIndex sites b).val from rfl, stride, Nat.add_mul, Nat.add_assoc, hdense, ← Nat.add_assoc, ← dense] at dest
  have hs := hf.readback (arcs x.1.1).val (arcs x.1.1).isLt
  change after initial (eventLog rs) (outAddress q initial (arcWord arcs x.1.1)).val =
    payload p (arcWord arcs x.1.1) (initial (source q 2 (arcWord arcs x.1.1)).val) at hs
  rw [dest, read.keys x.1, payload_motif G order p hd hl ha x.1] at hs
  have fit := (absoluteIndex G order x.1.1).isLt.trans_le (hcard ▸ ha)
  exact (congrArg Fin.val hs).trans (Nat.mod_eq_of_lt fit)

end CompressorRecords.MotifAbsolute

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
open _root_.OAI.Computability.VPVNP.CompressorRecords.BundleWidthScatter (offset_lt)

variable {w a g : ℕ} {X : State a (packingLaneBits a g)} {T : IncidenceDirectory w} {start : ℕ}
variable {m : Memory w} (r : ShrinkInput.Run X T start m)

local notation "Z" => ShrinkInput.plan X start
local notation "A" => ShrinkRankSpace.Shape.A (ShrinkInput.plan X start)
local notation "B" => ShrinkRankSpace.Shape.B (ShrinkInput.plan X start)
local notation "Q" => ShrinkRankSpace.Shape.Q (ShrinkInput.plan X start)
local notation "p" => absoluteBank Z w
local notation "cols" => MotifAbsolute.columns (absoluteBank Z w)
local notation "arcOrder" => BundleKeys.oldArcOrder (a := a) (g := g) X.baseIndex
local notation "sites" => Shrink.packedIndex (a := a) (g := g) X.baseIndex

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

theorem run_absolute (fit : (Z).stop < 2^w) : ∃ rs, AbsoluteRun r rs := by
  have layout := absolute_layout X (start := start) fit
  have hinput := absolute_inputs r fit
  have hv := (Z).values T (ShrinkInput.placementBank X T start) Fintype.card_pos fit
  have scalars := (Z).scalarFits Fintype.card_pos fit
  have hd : (p 5).val = 2^a := Nat.mod_eq_of_lt scalars.2.2.2.1
  have hl : (p 6).val = 2^g := Nat.mod_eq_of_lt scalars.2.2.2.2.1
  have stride : (cols 3).val = Q := hv.stride
  have out : (cols 4).val = (Z).gathered := hv.gathered
  have rect : (Z).gathered+(B+B)*Q = (Z).ranks := by
    change (Z).gathered+(B+B)*Q = (Z).gathered+(2*B)*Q
    rw [two_mul]
  have room : (Z).ranks+A < 2^w := fit
  have hhead : (absoluteHead Z w).val = (cols 4).val+B*Q := by
    rw [out]
    have h := Nat.le_add_left (B*Q) (B*Q)
    rw [Nat.add_mul] at rect
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨rs,hn,he,hf,hc,hw,charge,dir⟩ := MotifAbsolute.graph_run X.slots X.baseIndex
    p r.post X.shrinkNumber X.shrinkOrder (absoluteHead Z w) layout hd hl stride hhead hinput
  refine ⟨rs,hn,he,hc,hw,charge,dir,?_⟩
  let old := fun e ↦ (BundleWidthScatter.width cols r.post (arcWord arcOrder e)).val
  have ranked : RankedInput X.packingData X.shrinkNumber X.shrinkOrder arcOrder sites cols r.post old :=
    ⟨hinput.owners,hinput.ranks,fun _ ↦ rfl⟩
  intro addr ha
  apply hf.frame
  intro i hi
  let e := (arcOrder).symm ⟨i,hi⟩
  have he : (arcOrder e).val = i := congrArg Fin.val ((arcOrder).apply_symm_apply _)
  have eqn := output_eq X.packingData X.shrinkNumber X.shrinkOrder arcOrder sites layout ranked e
  have bound := offset_lt X.packingData X.shrinkNumber X.shrinkOrder sites layout e
  unfold arcWord at eqn
  rw [he,out,stride] at eqn
  rw [stride] at bound
  change _ < (B+B)*Q at bound
  omega

/-- A later demand gather or term selector preserves the absolute IDs by
preserving memory below the shrinking input endpoint. -/
theorem AbsoluteRun.directory_after {rs : List (Report w)} (h : AbsoluteRun r rs) {out : Memory w}
    (frame : ∀ j < ShrinkInput.stop X start, out j = after r.post (eventLog rs) j) :
    MotifAbsolute.Directory X.slots X.baseIndex X.shrinkNumber (absoluteHead Z w) out := by
  intro i
  have hi : i.val < B*Q := i.isLt
  have head : (absoluteHead Z w).val ≤ (Z).gathered+B*Q := Nat.mod_le ..
  have top : (Z).gathered+B*Q+B*Q = (Z).ranks := by
    change (Z).gathered+B*Q+B*Q = (Z).gathered+(2*B)*Q
    rw [two_mul,Nat.add_mul,Nat.add_assoc]
  have last : (Z).ranks ≤ ShrinkInput.stop X start := by
    change (Z).ranks ≤ (Z).ranks+A+6*(B*Q)+2*B
    omega
  rw [frame _ (by omega)]
  exact h.directory i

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordsShrinkBranch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The ordered shrinking branch through the selected geometry

Starting from an old represented wire graph and unused workspace, generate the
greedy geometry, sort and split the demand bundles, and transpose their old arc IDs.
The deterministic prefix is independent of the forthcoming term stream. At the
following worker the legal tapes are in bijection with the original shrinking
choices. On each such choice, use its output words to build the selected role and
preimage directories while retaining the dense absolute-ID table.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.ShrinkBranch

open Compression BurstRAM ShrinkMotif
open scoped Classical Fin.CommRing

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
variable {a g w : ℕ} (X : State a (packingLaneBits a g)) (T : IncidenceDirectory w)
variable (start : ℕ) (stride selectors : Word w) (cap : ℕ)

local notation "Z" => ShrinkInput.plan X start
local notation "dense" => ShrinkInput.demandHead (w := w) X start
local notation "term" => ShrinkInput.termHead (w := w) X start
local notation "oldPub" => ShrinkInput.placementBank X T start

set_option maxHeartbeats 1200000 in
/-- The same deterministic prefix serves every later shrinking choice. Legal tapes
at its exit are exactly the admitted choices in compact motif order. -/
theorem build_oai (m : Memory w) (old : T.Represents X m)
    (hp : PrefixFits B X T start stride cap) (selectorsFit : selectors.val = B.shrink.selectorBits)
    (weightsFit : ∀ t, MotifAdmission.weight relativeMass t < 2^w)
    (geometryFit : SelectedFinish.stop X term stride ≤ 2^w) :
    ∃ p : Prefix X T start cap m,
      (∀ bs : Fin (ShrinkTermInputs.motifCount X) → List Bool,
        (runSegment (ShrinkTermSelection.termProgram B.shrink dense term stride.val) cap (some 0)
          p.beforeTerm (List.ofFn bs)).isSome ↔
          ∃! s : X.ShrinkSelection B.shrink, bs = ShrinkTermSelection.tapes B.shrink X s w) ∧
      ∀ s : SelectedScore.Selection B X,
        (∀ l, layoutScore relativeMass (X.packingData.termWidths B.shrink X.shrinkNumber X.packingWidth s) l < 2^w) →
        Nonempty (Selected B X T start stride selectors cap m p s) := by
  have hstop : ShrinkInput.stop X start < 2^w := by
    have h := hp.termRoom
    unfold ShrinkInput.termEnd at h
    omega
  have hrank : (Z).stop < 2^w := by
    change ShrinkInput.widthBase X start < 2^w
    unfold ShrinkInput.stop at hstop
    omega
  obtain ⟨r⟩ := ShrinkInput.build X T start m old hp.before hstop hp.widthRoom
  obtain ⟨ars,ha⟩ := ShrinkBundlePlan.run_absolute r hrank
  let absMem := after r.post (eventLog ars)
  have retained := r.keepAbsoluteFrame hstop ha.frame
  obtain ⟨gs,hg,legal,full⟩ := ShrinkInput.gather_select_from X T start B.shrink absMem retained.stored
    stride.val hp.wide hp.termRoom hp.termWords cap hp.gatherClock hp.termClock
  let p : Prefix X T start cap m := ⟨r,ars,gs,ha,hg⟩
  refine ⟨p,legal,?_⟩
  intro s score
  obtain ⟨ts,hw,_,frame⟩ := full s
  have ht := r.keepAbsoluteThenTerms ha.frame stride.val hp.termRoom frame
  obtain ⟨inputs,hI,hW⟩ := r.termInputs stride hp.termRoom
  obtain ⟨geom,hgeom⟩ := ChosenGeometry.build B X dense term stride selectors oldPub T cap s
    p.beforeTerm ts (r.bankParams hstop) hw ht.directory ht.incidence.actual inputs hI hW hp.wide geometryFit
    weightsFit selectorsFit score
  have hterm : ShrinkInput.stop X start ≤ (term).val := by
    have h := hp.termRoom
    unfold ShrinkInput.termEnd at h
    change _ ≤ (_ + _ : ℕ) % 2^w
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hlower (j : ℕ) (hj : j<ShrinkInput.stop X start) :
      geom.final (after p.beforeTerm (eventLog ts)) j = absMem j := by
    have hframe := hgeom.geometry.frame j (.inl (hj.trans_le (hterm.trans (Nat.le_add_right ..))))
    exact hframe.trans (frame j hj)
  exact ⟨⟨ts,geom,hw,hgeom,ShrinkBundlePlan.AbsoluteRun.directory_after r ha hlower,hlower⟩⟩

end CompressorRecords.ShrinkBranch

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.build_oai.{u_1} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkBranch.build_oai.{u_1}
