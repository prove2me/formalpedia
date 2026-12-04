-- Prove2me | solution 1 for OAI.Computability.MultitapeWeakETH.NativeGrid.history_kernels
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T21:03:41.210274+00:00
-- url     : https://prove2.me/submissions/93c449e5-733e-4227-9207-55f95a4d394b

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
import Definitions.hex_72.hex_60.Def_OAIQ684E028
import Theorems.hex_fd.hex_ad.Thm_OAI_Computability_MultitapeWeakETH_NativeGrid_refresh_level_spec

section
-- module Solutions.OAIQ684.VPVNP_DegreeRefreshKernel
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact external-wire contraction in the degree refresh

Section 7.3 of *VP and VNP differ over every field* consumes one port index
per lane and concatenates all port payloads on each old base arc in source
port order. At each block, outgoing and incoming half-wires are tied to their
segments of the appropriate external wires. Summing the external payloads
restores the old network coefficient for every assignment of its half-wires.
-/

namespace OAI
namespace Computability
namespace VPVNP

open scoped Classical

namespace Compression.Refresh

variable {B H L V : Type*} {d : ℕ}

/-- The bit offset of a segment is the sum of the preceding source-port widths. -/
theorem segment_offset (w : Arc B d → ℕ) (s : B × Fin d) (j : Fin d) (i : Fin (w (s,j))) :
    (finSigmaFinEquiv (n := fun k ↦ w (s,k)) ⟨j,i⟩ : ℕ) =
      (∑ k : Fin j, w (s, Fin.castLE j.isLt.le k)) + i := finSigmaFinEquiv_apply _

end Compression.Refresh

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CursorLanes
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Designating lane coordinates on the cursor graph

Number the bits of the site address in increasing order of significance. Any
partition of these coordinates supplies a base part and a binary vector of
lanes in the sense of Section 7. At a fixed cursor and slot, the displacement
in both parts is independent of the address. This also applies to the
zero-width parallel copies of the no-flip arc.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CursorNetwork

open CursorRouting
open Compression (BitWord SlotGraph LiftedSlots)

variable {D b l d : ℕ}

theorem addressWord_bit (x : Site D) (i : Fin D) :
    finTwoEquiv (addressWord D x i) = x.val.testBit i.val := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change (finFunctionFinEquiv.symm x i == 1) = decide (x.val / 2 ^ i.val % 2 = 1)
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, Fin.ext_iff,
    finFunctionFinEquiv_symm_apply_val]
  rfl

end CursorNetwork

end VPVNP
end Computability
end OAI
end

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefresh
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

theorem incomingRecord_matching (q : Arc (V × L) D) :
    incomingRecord G port w q = outgoingRecord G port w ((oldPortMatching G port).symm q) := by
  rcases q with ⟨b,j⟩
  rw [oldPortMatching_symm_apply]
  rfl

/-- For any chosen external payload the record's bit addresses recover the actual outgoing
and incoming segment arguments, as read by the local kernel. -/
theorem port_bit_reads (p : (V × L) × Fin D) (j : Fin D) (z : External (groupedWidths port w)) :
    let t := oldPortMatching G port
    let widths := groupedWidths port w
    let lists := incidentPortSegments t (bundleTarget G) (oldPortMatching_bundle G port) widths p
      (z p) (z ((bundleTarget G).symm p))
    (∀ i : Fin (widths (p,j)), ∃ k : Fin (∑ l, widths (p,l)),
      k.val = (outgoingRecord G port w (p,j)).offset + i.val ∧ lists.1 j i = z p k) ∧
    (∀ i : Fin (widths (t.symm (p,j))), ∃ k : Fin (∑ l, widths ((t.symm (p,j)).1,l)),
      k.val = (incomingRecord G port w (p,j)).offset + i.val ∧ lists.2 j i = z (t.symm (p,j)).1 k) := by
  dsimp only
  rw [incidentPortSegments_external, incomingRecord_matching]
  constructor
  · intro i
    exact ⟨_, segment_offset _ p j i, rfl⟩
  · intro i
    let a := (oldPortMatching G port).symm (p,j)
    exact ⟨_, segment_offset _ a.1 a.2 i, rfl⟩

/-- The same interval addresses work on arbitrary incident half-wires. The incoming and
outgoing external slots are distinct, so the two independently chosen words extend to a
single test assignment without imposing any extra equality. -/
theorem local_bit_reads (p : (V × L) × Fin D) (j : Fin D)
    (outWord : Word (∑ l, groupedWidths port w (p,l)))
    (inWord : Word (∑ l, groupedWidths port w ((bundleTarget G).symm p,l))) :
    let t := oldPortMatching G port
    let widths := groupedWidths port w
    let lists := incidentPortSegments t (bundleTarget G) (oldPortMatching_bundle G port) widths p outWord inWord
    (∀ i : Fin (widths (p,j)), ∃ k : Fin (∑ l, widths (p,l)),
      k.val = (outgoingRecord G port w (p,j)).offset + i.val ∧ lists.1 j i = outWord k) ∧
    (∀ i : Fin (widths (t.symm (p,j))), ∃ k : Fin (∑ l, widths ((bundleTarget G).symm p,l)),
      k.val = (incomingRecord G port w (p,j)).offset + i.val ∧ lists.2 j i = inWord k) := by
  classical
  dsimp only
  let q := (bundleTarget G).symm p
  have hne : p ≠ q := fun he => G.base.ends_ne (p.1.1,p.2)
    (congrArg (fun z : (V × L) × Fin D => z.1.1) ((bundleTarget G).eq_symm_apply.mp he))
  let z : External (groupedWidths port w) := Function.update
    (Function.update (fun _ _ => false) p outWord) q inWord
  have ho : z p = outWord := (Function.update_of_ne hne _ _).trans (Function.update_self ..)
  have hi : z ((bundleTarget G).symm p) = inWord := Function.update_self ..
  have reads := port_bit_reads G port w p j z
  dsimp only at reads
  simp only [ho, hi] at reads
  refine ⟨reads.1, fun i => ?_⟩
  obtain ⟨k,hk,hval⟩ := reads.2 i
  have transport (b : (V × L) × Fin D) (hb : b = q) (r : Fin (∑ l, groupedWidths port w (b,l))) :
      ∃ r' : Fin (∑ l, groupedWidths port w (q,l)), r'.val = r.val ∧ z b r = inWord r' := by
    subst b
    exact ⟨r, rfl, congrFun hi r⟩
  obtain ⟨k',he,hz⟩ := transport _ (congrArg Prod.fst (oldPortMatching_symm_apply G port p j)) k
  exact ⟨k', he.trans hk, hval.trans hz⟩

variable (P : SlotGraph (Fin D) dH) (hD : 1 < D) (hd : dH + 1 ≤ d₀)

section Numbered

open BurstRAM BurstRAM.PrivateRAM

theorem numbered_val {B : Type*} {n D : ℕ} (order : B × Fin D ≃ Fin n) (b : B × Fin D) (j : Fin D) :
    (numbered order (b,j)).val = (order b).val * D + j.val := by
  change j.val + D * (order b).val = _
  rw [Nat.mul_comm, Nat.add_comm]

end Numbered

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
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshBuild
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv a) (splitWidths X)

private theorem demand_bound (s : X.Base × BitWord g) (e : Tie (2^a)) : demand s e ≤ X.maxWireWidth := by
  unfold blockDemandWidths internalWidth
  split <;> exact X.width_le_maxWireWidth _

end CompressorRecords.PortRefresh.Build

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshLevelRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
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

open MotifConversion

end CompressorRecords.PortRefresh.LevelRecipe

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshArgumentAddress
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiled addresses of a node's independent slot arguments

An argument buffer stores all outgoing fields followed by all incoming
fields. At an incoming port, the inverse incidence record identifies the
outgoing arc whose width must be counted. Static and runtime slot numbers
use the same ordering and the same width columns.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.ArgumentAddress

open BurstRAM BurstRAM.PrivateRAM Compression PhaseRecipe
open PairSimulation.NodeArguments

variable {a g w d : ℕ}

variable (pub : Fin 5 → Word w) (state : Word w) (mem : Memory w)
variable (I : Input) (X : State a g) (u : X.network.Site) (T : IncidenceDirectory w)
  (A : Arena) (node : ℕ)

variable {pub state mem I X u T A node}

theorem eval_fieldStatic (h : Represents pub state mem I X u T A node) (cols : T.ActualColumns X mem)
    (dir : Bool) (j : Fin (2^a)) :
    (fieldStatic I dir j).eval pub state mem = CursorRAM.encode w (A.fieldAddress X u node dir j) := by
  change I.nodeBase.eval pub state mem + ((outgoing (2^a) I dir).eval pub state mem +
    (sum (((List.finRange _).take j.val).map _)).eval pub state mem) = _
  rw [eval_nodeBase h,eval_outgoing h cols,eval_sum _ _ _ (eval_half h cols dir),encode_add,encode_add]
  unfold Arena.fieldAddress offset
  rw [List.map_take,← List.ofFn_id,List.map_ofFn]
  rfl

end CompressorRecords.PortRefresh.ArgumentAddress

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshMapOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BundleLists.bucketOf_thick _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.FinalBits.payloads_bit _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Operand slices of the degree-refresh map

The two old half-wires are stored independently at the child node. The
two external payloads and the internal expander halves belong to its parent
node. Both ends of an external segment use the prefix offset in the original
outgoing bundle, even when port translation permutes the incoming slots.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.RefreshMapOperands

open Compression Compression.Refresh Compression.DegreeRefresh NetworkKernel
open PairSimulation PairSimulation.NodeArguments PairSimulation.LocalHistory
open scoped Fin.CommRing

variable {a b l w : ℕ}

private theorem read_word {A : Arena} {node : ℕ} {X : State a l} {v : X.network.Site}
    {z : X.network.Half v} {mem : BurstRAM.Word w → BurstRAM.Word w}
    (rep : NodeFields A node X v z mem) (dir : Bool) (j : Fin (2^a)) {n : ℕ}
    (word : Word n) (same : List.ofFn (fieldBits X v z dir j) = List.ofFn word)
    (i : Fin n) : mem ((A.fieldAddress X v node dir j+i.val : ℕ) : BurstRAM.Word w) =
      PrimedInputRAM.encodeBit w (word i) := by
  have hlen : X.halfWidth v dir j = n := by simpa only [List.length_ofFn] using congrArg List.length same
  subst n
  have h : fieldBits X v z dir j = word := List.ofFn_injective same
  rw [← h]
  exact rep dir j i

private theorem incoming_congr {X : State a l} {u : X.network.Site} (z : X.network.Half u)
    {e e' : X.network.Edge} (he : e = e') (h : u = X.network.dst e) (h' : u = X.network.dst e') :
    List.ofFn (z.2 e h) = List.ofFn (z.2 e' h') := by cases he; rfl

variable (X : State a (a+l)) (p : (X.Base × BitWord l) × Fin (2^a))
local notation "G" => splitSlots X
local notation "port" => bitWordFinEquiv a
local notation "widths" => groupedWidths port (splitWidths X)
local notation "matchOld" => oldPortMatching G port

theorem old_out_read (A : Arena) (node : ℕ) (z : X.network.Half (oldSite X p))
    (mem : BurstRAM.Word w → BurstRAM.Word w) (rep : NodeFields A node X _ z mem)
    (j : Fin (2^a)) (i : Fin (widths ((p.1,j),p.2))) :
    mem ((A.fieldAddress X (oldSite X p) node false j+i.val : ℕ) : BurstRAM.Word w) =
      PrimedInputRAM.encodeBit w ((oldHalf X p z).1 ((p.1,j),p.2) rfl i) := by
  exact read_word rep false j _ rfl i

private theorem oldIncoming_edge (j : Fin (2^a)) :
    let e := (matchOld).symm ((p.1,j),p.2)
    let old := originalIso G port (splitWidths X)
    let split := relaneIso X.slots (splitBitWord a l) X.width
    ((incomingOrder X (oldSite X p)).entries j).val = split.edge (old.edge e) := by
  intro e old split
  change X.slots.actualGraph.target.symm (oldSite X p, j) = _
  apply X.slots.actualGraph.target.injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · have h := (congrArg source ((matchOld).apply_symm_apply ((p.1,j),p.2))).symm
    exact (congrArg split.site ((congrArg old.site h).trans (old.dst e))).trans (split.dst (old.edge e))
  · exact (congrArg (fun a : Arc (X.Base × BitWord l) (2^a) ↦ a.1.2)
      ((matchOld).apply_symm_apply ((p.1,j),p.2))).symm

theorem old_in_read (A : Arena) (node : ℕ) (z : X.network.Half (oldSite X p))
    (mem : BurstRAM.Word w → BurstRAM.Word w) (rep : NodeFields A node X _ z mem)
    (j : Fin (2^a)) (i : Fin (widths ((matchOld).symm ((p.1,j),p.2)))) :
    mem ((A.fieldAddress X (oldSite X p) node true j+i.val : ℕ) : BurstRAM.Word w) =
      PrimedInputRAM.encodeBit w (incomingHalf (R := ℤ) matchOld widths p.1 p.2 j (oldHalf X p z) i) := by
  apply read_word rep true j _ _ i
  exact incoming_congr z (oldIncoming_edge X p j) _ _

variable {dH : ℕ} (P : SlotGraph (Fin (2^a)) dH) (hD : 1 < 2^a) (hd : dH+1 ≤ 2^b)
  (internal : X.Base × BitWord l → Fin (2^a) × Fin dH → ℕ)

local notation "Y" => newState X P hD hd internal

private theorem cast_payload {A : Type} {m n : ℕ} (eqw : m = n) (f : A ≃ Word n)
    (h : (A ≃ Word m) = (A ≃ Word n)) (v : A) :
    List.ofFn ((h.mpr f) v) = List.ofFn (f v) := by subst m; rfl

private theorem external_payload (e : (X.Base × BitWord l) × Fin (2^a))
    (v : Word (∑ j, widths (e,j))) :
    List.ofFn ((newIso X P hD hd internal).payload (.inl e) v) = List.ofFn v := by
  simp only [newIso, promotedIso]
  apply cast_payload _ (Equiv.refl _)
  change DegreeRefresh.newWidths hd (bundleWidths port (splitWidths X)) internal e (refreshSlots hd (.inl 0)) = _
  simp [DegreeRefresh.newWidths]

private theorem incoming_external_edge :
    ((incomingOrder Y (promotedSites p)).entries (refreshSlots hd (.inl 0))).val =
      (newIso X P hD hd internal).edge (.inl ((bundleTarget G).symm p)) := by
  let I := newIso X P hD hd internal
  let e := (bundleTarget G).symm p
  change (degreeRefresh G P hD hd).actualGraph.target.symm (promotedSites p, _) =
    (promotedSites e,refreshSlots hd (.inl 0))
  apply (degreeRefresh G P hD hd).actualGraph.target.injective
  rw [Equiv.apply_symm_apply, degreeRefresh_external]
  exact Prod.ext (congrArg promotedSites ((bundleTarget G).apply_symm_apply p).symm) rfl

theorem external_out_read (A : Arena) (node : ℕ) (z : (Y).network.Half (promotedSites p))
    (mem : BurstRAM.Word w → BurstRAM.Word w) (rep : NodeFields A node Y _ z mem)
    (j : Fin (2^a)) (i : Fin (widths (p,j))) :
    mem ((A.fieldAddress Y (promotedSites p) node false (refreshSlots hd (.inl 0)) +
      (PortRefresh.outgoingRecord G port (splitWidths X) (p,j)).offset + i.val : ℕ) : BurstRAM.Word w) =
      PrimedInputRAM.encodeBit w ((segments X p P hD hd internal z).1 j i) := by
  let val := z.1 ((newIso X P hD hd internal).edge (.inl p)) rfl
  let arg := externalOut X p P hD hd internal z
  have e := external_payload X P hD hd internal p arg
  change List.ofFn ((newIso X P hD hd internal).payload (.inl p)
    (((newIso X P hD hd internal).payload (.inl p)).symm val)) = List.ofFn arg at e
  have ev : List.ofFn val = List.ofFn arg :=
    (congrArg List.ofFn (((newIso X P hD hd internal).payload (.inl p)).apply_symm_apply val)).symm.trans e
  obtain ⟨k,hk,hb⟩ := (PortRefresh.local_bit_reads G port (splitWidths X) p j arg
    (externalIn X p P hD hd internal z)).1 i
  rw [Nat.add_assoc, ← hk]
  exact (read_word rep false _ arg ev k).trans (congrArg _ hb.symm)

theorem external_in_read (A : Arena) (node : ℕ) (z : (Y).network.Half (promotedSites p))
    (mem : BurstRAM.Word w → BurstRAM.Word w) (rep : NodeFields A node Y _ z mem)
    (j : Fin (2^a)) (i : Fin (widths ((matchOld).symm (p,j)))) :
    mem ((A.fieldAddress Y (promotedSites p) node true (refreshSlots hd (.inl 0)) +
      (PortRefresh.incomingRecord G port (splitWidths X) (p,j)).offset + i.val : ℕ) : BurstRAM.Word w) =
      PrimedInputRAM.encodeBit w ((segments X p P hD hd internal z).2 j i) := by
  let I := newIso X P hD hd internal
  let edge : OutputEdge (X.Base × BitWord l) (Fin (2^a) × Fin dH) (2^a) (2^b-(dH+1)) := Sum.inl ((bundleTarget G).symm p)
  have he : promotedSites p = (Y).network.dst (I.edge edge) :=
    (congrArg I.site ((bundleTarget G).apply_symm_apply p).symm).trans (I.dst edge)
  let val := z.2 (I.edge edge) he
  let arg := externalIn X p P hD hd internal z
  have e := external_payload X P hD hd internal ((bundleTarget G).symm p) arg
  change List.ofFn (I.payload edge ((I.payload edge).symm val)) = List.ofFn arg at e
  have ev : List.ofFn val = List.ofFn arg :=
    (congrArg List.ofFn ((I.payload edge).apply_symm_apply val)).symm.trans e
  obtain ⟨k,hk,hb⟩ := (PortRefresh.local_bit_reads G port (splitWidths X) p j
    (externalOut X p P hD hd internal z) arg).2 i
  rw [Nat.add_assoc, ← hk]
  exact (read_word rep true _ arg ((incoming_congr z
    (incoming_external_edge X p P hD hd internal) _ he).trans ev) k).trans (congrArg _ hb.symm)

private theorem inputBits_eq {n : ℕ} (x : Fin (2^n)) :
    MotifEntry.inputBits x = (wordIndex n).symm x := by
  funext i
  exact (CursorNetwork.addressWord_bit x i).symm

theorem inputBits_wordIndex {n : ℕ} (x : Word n) :
    MotifEntry.inputBits (wordIndex n x) = x := (inputBits_eq _).trans (Equiv.symm_apply_apply ..)

private theorem internal_payload (s : X.Base × BitWord l) (e : Fin (2^a) × Fin dH)
    (x : Fin (2^internal s e)) :
    List.ofFn ((newIso X P hD hd internal).payload (.inr (.inl (s,e))) x) =
      List.ofFn (MotifEntry.inputBits x) := by
  rw [inputBits_eq]
  simp only [newIso, promotedIso]
  apply cast_payload _ (wordIndex _).symm
  change DegreeRefresh.newWidths hd (bundleWidths port (splitWidths X)) internal (s,e.1)
    (refreshSlots hd (.inr (.inl e.2))) = _
  simp [DegreeRefresh.newWidths]

theorem supply_out_read (A : Arena) (node : ℕ) (z : (Y).network.Half (promotedSites p))
    (mem : BurstRAM.Word w → BurstRAM.Word w) (rep : NodeFields A node Y _ z mem)
    (e : Fin (2^a) × Fin dH) (he : p.2 = e.1) (i : Fin (internal p.1 e)) :
    mem ((A.fieldAddress Y (promotedSites p) node false (refreshSlots hd (.inr (.inl e.2))) +
      i.val : ℕ) : BurstRAM.Word w) =
      PrimedInputRAM.encodeBit w (MotifEntry.inputBits ((supplyArg X p P hD hd internal z).1 e he) i) := by
  rcases p with ⟨s,j⟩
  rcases e with ⟨j',t⟩
  change j = j' at he
  subst j'
  let I := newIso X P hD hd internal
  let edge : OutputEdge (X.Base × BitWord l) (Fin (2^a) × Fin dH) (2^a) (2^b-(dH+1)) :=
    .inr (.inl (s,j,t))
  let val := z.1 (I.edge edge) rfl
  let arg := (supplyArg X (s,j) P hD hd internal z).1 (j,t) rfl
  have e := internal_payload X P hD hd internal s (j,t) arg
  exact read_word rep false _ _ ((congrArg List.ofFn ((I.payload edge).apply_symm_apply val)).symm.trans e) i

theorem supply_in_read (A : Arena) (node : ℕ) (z : (Y).network.Half (promotedSites p))
    (mem : BurstRAM.Word w → BurstRAM.Word w) (rep : NodeFields A node Y _ z mem)
    (e : Fin (2^a) × Fin dH) (he : p.2 = (P.target e).1) (i : Fin (internal p.1 e)) :
    mem ((A.fieldAddress Y (promotedSites p) node true (refreshSlots hd (.inr (.inl (P.target e).2))) +
      i.val : ℕ) : BurstRAM.Word w) =
      PrimedInputRAM.encodeBit w (MotifEntry.inputBits ((supplyArg X p P hD hd internal z).2 e he) i) := by
  let I := newIso X P hD hd internal
  let edge : OutputEdge (X.Base × BitWord l) (Fin (2^a) × Fin dH) (2^a) (2^b-(dH+1)) :=
    .inr (.inl (p.1,e))
  have hat : p = (p.1,(P.target e).1) := Prod.ext rfl he
  have hh : promotedSites p = (Y).network.dst (I.edge edge) :=
    (congrArg I.site hat).trans (I.dst edge)
  let val := z.2 (I.edge edge) hh
  let arg := (supplyArg X p P hD hd internal z).2 e he
  have hp := internal_payload X P hD hd internal p.1 e arg
  have ev : List.ofFn val = List.ofFn (MotifEntry.inputBits arg) :=
    (congrArg List.ofFn ((I.payload edge).apply_symm_apply val)).symm.trans hp
  let slot := refreshSlots hd (.inr (.inl (P.target e).2))
  have eqEdge : ((incomingOrder Y (promotedSites p)).entries slot).val = I.edge edge := by
    change (degreeRefresh G P hD hd).actualGraph.target.symm (promotedSites p,slot) = _
    apply (degreeRefresh G P hD hd).actualGraph.target.injective
    rw [Equiv.apply_symm_apply]
    change (promotedSites p,slot) = (degreeRefresh G P hD hd).actualGraph.target
      (((p.1.1,e.1),p.1.2),refreshSlots hd (.inr (.inl e.2)))
    rw [degreeRefresh_internal]
    exact Prod.ext (congrArg promotedSites hat) rfl
  exact read_word rep true slot _ ((incoming_congr z eqEdge _ hh).trans ev) i

variable (A : Arena) (oldNode newNode : ℕ)
  (old : X.network.Half (oldSite X p)) (new : (newState X P hD hd internal).network.Half (promotedSites p))
  (mem : BurstRAM.Word w → BurstRAM.Word w)
  (oldData : NodeFields A oldNode X (oldSite X p) old mem)
  (newData : NodeFields A newNode (newState X P hD hd internal) (promotedSites p) new mem)

local notation "dArg" => demandArg X p P hD hd internal old new
local notation "base" => operandBase X p P hD hd internal A oldNode newNode

private theorem encoded {n : ℕ} (x : Word n) (i : Fin n) :
    PrimedInputRAM.encodeBit w (x i) = PrimedInputRAM.encodeBit w (MotifEntry.inputBits (wordIndex n x) i) :=
  congrArg _ (congrFun (inputBits_wordIndex x).symm i)

include oldData in
theorem demand_out_read (e : Tie (2^a)) (he : p.2 = tieSource e)
    (i : Fin (internalWidth (matchOld) widths p.1 e)) :
    mem ((base (.inl (false,e))+i.val : ℕ) : BurstRAM.Word w) =
      PrimedInputRAM.encodeBit w (MotifEntry.inputBits ((dArg).1 e he) i) := by
  rcases p with ⟨s,j⟩
  rcases e with ⟨dir,⟨⟨source,target⟩,ne⟩⟩
  change j = source at he
  subst source
  cases dir
  · exact (old_in_read X (s,j) A oldNode old mem oldData target i).trans (encoded _ i)
  · exact (old_out_read X (s,j) A oldNode old mem oldData target i).trans (encoded _ i)

include newData in
theorem demand_in_read (e : Tie (2^a)) (he : p.2 = tieTarget e)
    (i : Fin (internalWidth (matchOld) widths p.1 e)) :
    mem ((base (.inl (true,e))+i.val : ℕ) : BurstRAM.Word w) =
      PrimedInputRAM.encodeBit w (MotifEntry.inputBits ((dArg).2 e he) i) := by
  rcases p with ⟨s,j⟩
  rcases e with ⟨dir,⟨⟨source,target⟩,ne⟩⟩
  change j = target at he
  subst target
  cases dir
  · exact (external_in_read X (s,j) P hD hd internal A newNode new mem newData source i).trans (encoded _ i)
  · exact (external_out_read X (s,j) P hD hd internal A newNode new mem newData source i).trans (encoded _ i)

end CompressorRecords.RefreshMapOperands

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshArgumentSite
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Word coordinates of a refresh argument site

The promoted site has coordinates `(base, port, residual lane)`. The old lane stores the
same port as its high field, so promotion preserves the numerical site ordinal. The old
and new first slots multiply that ordinal by their respective degrees. The external
segment directory instead uses the old port as the segment index within the bundle.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.ArgumentSite

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open PhaseRecipe NewSlots
open scoped Fin.CommRing

variable {a g a₀ dH bits : ℕ} (X : State a (a+g)) (p : (X.Base × BitWord g) × Fin (2^a))
  (pub : Fin 5 → W bits) (state : W bits) (m : Memory bits) (z lanes : Expr)

local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "S" => Fintype.card X.Base * 2^a * 2^g * 2^a

/-- Splitting the old binary word preserves the ordinal of the promoted physical site. -/
theorem oldSite_number :
    (X.baseIndex (RefreshMapOperands.oldSite X p).1).val * 2^(a+g) +
      (bitWordFinEquiv (a+g) (RefreshMapOperands.oldSite X p).2).val = (O p).val := by
  change (X.baseIndex p.1.1).val * 2^(a+g) +
    (bitWordFinEquiv (a+g) ((splitBitWord a g).symm ((bitWordFinEquiv a).symm p.2,p.1.2))).val = _
  rw [splitBitWord_number,AddEquiv.apply_symm_apply,Equiv.apply_symm_apply,pow_add,sites_val]
  ring

private theorem first_word (n : ℕ) (hz : (z.eval pub state m).val = (O p).val) :
    (z.mul (.lit n)).eval pub state m = word ((O p).val*n) := by
  apply Fin.ext
  change (z.eval pub state m * (n : W bits)).val = _ % _
  rw [Fin.val_mul,hz,Fin.val_natCast,Nat.mul_mod_mod]

private theorem unpack {x d : W bits} {hi lo : ℕ} (h : x.val = hi*d.val+lo) (hl : lo < d.val) :
    (BinaryOp.div.eval x d).val = hi ∧ (BinaryOp.mod.eval x d).val = lo := by
  have hd : 0 < d.val := Nat.zero_lt_of_lt hl
  have hq : x.val / d.val = hi := by rw [h,Nat.mul_comm hi,Nat.mul_add_div hd,Nat.div_eq_of_lt hl,Nat.add_zero]
  exact ⟨(Nat.mod_eq_of_lt ((Nat.div_le_self ..).trans_lt x.isLt)).trans hq,
    (Nat.mod_eq_of_lt ((Nat.mod_le ..).trans_lt x.isLt)).trans (h ▸ Nat.mul_add_mod_of_lt hl)⟩

variable (hz : (z.eval pub state m).val = (sites (D := 2^a) X.baseIndex (bitWordFinEquiv g) p).val) (hr : (lanes.eval pub state m).val = 2^g)
  (hDfit : 2^a < 2^bits)

include hz hr in
private theorem read_site :
    ((z.div lanes).eval pub state m).val = (X.baseIndex p.1.1).val*2^a+p.2.val ∧
    ((z.mod lanes).eval pub state m).val = (bitWordFinEquiv g p.1.2).val := by
  apply unpack (d := lanes.eval pub state m) (x := z.eval pub state m)
  · rw [hz,sites_val,hr]
  · rw [hr]; exact (bitWordFinEquiv g p.1.2).isLt

include hz hr hDfit in
private theorem read_base :
    (((z.div lanes).div (.lit (2^a))).eval pub state m).val = (X.baseIndex p.1.1).val ∧
    ((portIndex (2^a) z lanes).eval pub state m).val = p.2.val := by
  have hword : ((2^a : ℕ) : W bits).val = 2^a := Nat.mod_eq_of_lt hDfit
  apply unpack (d := ((2^a : ℕ) : W bits)) (x := (z.div lanes).eval pub state m)
  · rw [hword]; exact (read_site X p pub state m z lanes hz hr).1
  · rw [hword]; exact p.2.isLt

include hz hr hDfit in
theorem portIndex_eval : (portIndex (2^a) z lanes).eval pub state m = word p.2.val := by
  apply Fin.ext
  exact (read_base X p pub state m z lanes hz hr hDfit).2.trans
    (Nat.mod_eq_of_lt (p.2.isLt.trans hDfit)).symm

include hz hr hDfit in
theorem blockIndex_eval : (blockIndex (2^a) z lanes).eval pub state m = word (DemandScan.blocks X p.1).val := by
  apply Fin.ext
  change ((((z.div lanes).div (.lit (2^a))).eval pub state m)*(lanes.eval pub state m) +
    (z.mod lanes).eval pub state m).val = _ % _
  rw [Fin.val_add,Fin.val_mul,(read_base X p pub state m z lanes hz hr hDfit).1,hr,
    (read_site X p pub state m z lanes hz hr).2,Nat.mod_add_mod,DemandScan.blocks_val]

include hz in
theorem segment_eval (jArg : Expr) (j : Fin (2^a)) (hj : (jArg.eval pub state m).val = j.val)
    (fit : S ≤ 2^bits) : (segment (2^a) z jArg).eval pub state m = idWord O fit (p,j) := by
  apply Fin.ext
  change ((z.mul (.lit (2^a))).eval pub state m + jArg.eval pub state m).val = (numbered O (p,j)).val
  rw [first_word X p pub state m z _ hz,Fin.val_add,Fin.val_ofNat,hj,Nat.mod_add_mod]
  rw [← numbered_val]
  exact Nat.mod_eq_of_lt ((numbered O (p,j)).isLt.trans_le fit)

include hz hr hDfit in
theorem diagonal_eval (fit : S ≤ 2^bits) :
    (diagonal (2^a) z lanes).eval pub state m = idWord O fit (p,p.2) :=
  segment_eval X p pub state m z hz _ _ (read_base X p pub state m z lanes hz hr hDfit).2 fit

end CompressorRecords.PortRefresh.ArgumentSite

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRecordRefreshReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.Crossing.instFintypeBoundedState _root_.OAI.Computability.VPVNP.Crossing.instFintypeTerminalBasis _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reading the port-local coefficient from a constructed refresh

At the local port, both segment lookups use the same site/port index. The incoming table
already contains the source ordering's offset. Reading the two independent half-words at
these stored intervals supplies the diagonal tests and all external halves of the two
ordered families of ties. The dense demand and selected payload rows determine the
arguments of the scalar-index map for the actual kernel.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.Readback

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh SpectralGeometry
open NetworkKernel WireTensor MotifConversion NewSlots RefreshRAM

variable {bits a a₀ g dH t : ℕ} {k : Type*} [_root_.Field k] {K K' : ℝ}
variable (X : State a (a+g)) (q : Fin 8 → W bits) (m : Memory bits)

local notation "D" => 2^a
local notation "S" => Fintype.card X.Base * D * 2^g * D
local notation "G" => splitSlots X
local notation "port" => bitWordFinEquiv a
local notation "w₀" => splitWidths X
local notation "ws" => groupedWidths port w₀
local notation "perm" => oldPortMatching G port

/-- The width and offset in each physical half of the table describe the corresponding
source-ordered segment of the incident external word. -/
theorem interval_spec {fit : S ≤ 2^bits} (data : SegmentFields X q fit m) (e : DyadicArc X.Base (BitWord g) a) :
    interval X q m fit true e = (ws e,(outgoingRecord G port w₀ e).offset) ∧
    interval X q m fit false e = (ws ((perm).symm e),(incomingRecord G port w₀ e).offset) := by
  obtain ⟨width,offset,_⟩ := data.segments e
  have dest := (data.segments ((perm).symm e)).2.2
  simp only [Equiv.apply_symm_apply] at dest
  exact ⟨Prod.ext width offset,Prod.ext dest.2 (dest.1.trans (congrArg SegmentRecord.offset
    (incomingRecord_matching G port w₀ e).symm))⟩

variable (E : RegularArcGraph (Fin (2^a)) dH) (hdH : 0 < dH) (conn : (arcSupportGraph E.multiplicity).Connected)
  (F : RefreshBlock k (expanderSupply E hdH conn) (2^a₀) K K') (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀)
  (choice : DyadicRefreshChoice X E hdH conn F) (ties : Fin t ≃ Tie (2^a)) (start stride : ℕ)

local notation "P" => Allocation.plan X a₀ dH t stride start
local notation "outBase" => word (bits := bits) (Allocation.Plan.term P)

theorem payload_eq {fit : S ≤ 2^bits} (stored : Build.Stored X E hdH conn F choice ties start stride fit m)
    (s : X.Base × BitWord g) : payload X m stride outBase s = (choice s).val := by
  funext e
  simpa only [payload,Equiv.symm_apply_apply] using (stored.readback s).2.2 (finProdFinEquiv e)

end CompressorRecords.PortRefresh.Readback

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshArgumentPlan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Constructing the refresh argument bank from level and traversal addresses

The two node numbers, their common site ordinal, the private arena and the old inverse
column are traversal inputs. The segment and term heads and the next incidence columns
are evaluated from the same packed level plan used by the native refresh builder. Its
interval frame preserves the old incidence columns through the complete execution.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.OperandInputs

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh NewSlots PhaseRecipe SpectralGeometry
open PairSimulation.NodeArguments RefreshMapOperands

variable {w g : ℕ} (s : LevelRecipe.Shape) (L : LevelRecipe.Input) (J : Traversal) (C : LevelRecipe.Context w)
  (X : State s.a (s.a+g)) (p : (X.Base × BitWord g) × Fin (2^s.a))
  (P : SlotGraph (Fin (2^s.a)) s.dH) (hD : 1 < 2^s.a) (hd : s.dH+1 ≤ 2^s.a₀)
  (internal : X.Base × BitWord g → Fin (2^s.a) × Fin s.dH → ℕ)
  (A : Arena) (child parent start : ℕ) (T : IncidenceDirectory w)

local notation "O" => sites (D := 2^s.a) X.baseIndex (bitWordFinEquiv g)
local notation "plan" => Allocation.plan X s.a₀ s.dH s.ties s.stride start
local notation "Y" => newState X P hD hd internal

private theorem newSite_number : ArgumentAddress.siteOrdinal Y (promotedSites p) = (O p).val := by
  rw [sites_val]
  change (p.2.val + 2^s.a*(X.baseIndex p.1.1).val) * 2^g + (bitWordFinEquiv g p.1.2).val = _
  ring

/-- The packed allocation supplies every numerical operand of the endpoint setup. -/
theorem describes_fromLevel (level : LevelRecipe.Describes L C X start T)
    (base : C.eval J.arena = word A.start) (stride : C.eval J.stride = word A.stride)
    (oldNode : C.eval J.child = word child) (newNode : C.eval J.parent = word parent)
    (site : (C.eval J.site).val = (O p).val) (oldIn : C.eval J.oldIn = T.actualIn) (lanes : 2^g < 2^w) :
    Describes (fromLevel s L J) C.pub C.state C.memory X p P hD hd internal A child parent T ((plan).output w)
      ((plan).scratch w) (word (plan).demand) (word (plan).term) := by
  have heads := LevelRecipe.addresses L C X start T level
  have hs : C.eval J.site = word (O p).val := Fin.ext (site.trans (Nat.mod_eq_of_lt (site ▸ (C.eval J.site).isLt)).symm)
  have oldSite : ArgumentAddress.siteOrdinal X (oldSite X p) = (O p).val := ArgumentSite.oldSite_number X p
  have newSite := newSite_number s X p P hD hd internal
  exact ⟨⟨base,stride,oldNode,oldSite ▸ hs,oldIn,level.oldWidth_eq⟩,
    ⟨base,stride,newNode,newSite ▸ hs,heads.column_eq 4,heads.column_eq 5⟩,
    site,(congrArg Fin.val level.lanes_eq).trans (Nat.mod_eq_of_lt lanes),
    heads.scratch_eq 5,heads.scratch_eq 6,heads.scratch_eq 1,heads.scratch_eq 7,heads.demand_eq,heads.term_eq⟩

end CompressorRecords.PortRefresh.OperandInputs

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

private theorem addr_val {x : W w} {base offset : ℕ} (h : x.val = base)
    (room : base + offset < 2 ^ w) :
    (x + word offset).val = base + offset := by
  rw [Fin.val_add, h, Fin.val_ofNat, Nat.mod_eq_of_lt (show offset < 2 ^ w by omega),
    Nat.mod_eq_of_lt room]

end CompressorRecords.PortRefresh.TraversalHeaders

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorLevelOrder
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Order of the selected compressor levels

The native calendar repeats a fixed list of pass types. Choices alter the
data of the next level but preserve the scheduled order. The first indices
in a block enumerate shrinking transitions in increasing order, and the
last index is its refresh.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords

open Compression PairSimulation.LocalHistory
open _root_.OAI.Computability.VPVNP.CompressorRecords (bindOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (idOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (passOriginsOfPass)
open _root_.OAI.Computability.VPVNP.CompressorRecords (shrinkOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (refreshOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (prefixOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (blockOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (repeatOrigins)
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.seq)
open _root_.OAI.Computability.VPVNP.CompressorRecords (ProcedureOrigins.reindex)

variable {k : Type*} [_root_.Field k] {S : BlockSchedule k} {B : S.Templates}
variable {R : Type*} [CommRing R] {f : B.Entry → R} {hf : B.IsSolution f}

private theorem order_bind {a g b n b' n' : ℕ} {X : State a g} (E : StateExecution R b n X)
    (next : (z : E.Choices) → StateExecution R b' n' (E.finalState z)) (o : PassOrigins B f hf E)
    (after : ∀ z, PassOrigins B f hf (next z)) {js ks : List ℕ}
    (h : OrderMatches E o js) (h' : ∀ z, OrderMatches (next z) (after z) ks) :
    OrderMatches (E.bind next) (bindOrigins B f hf E next o after) (js++ks) := by
  induction E generalizing js with
  | done => change js = [] at h; subst js; exact h' ()
  | more p tail ih =>
    obtain ⟨t,rfl,ht⟩ := h
    exact ⟨t++ks,rfl,fun i ↦ ih i _ (o.2 i) _ (ht i) (fun z ↦ h' ⟨i,z⟩)⟩

variable {a b l d : ℕ} {μ : ℝ}

private theorem order_id (a : ℕ) : ProcedureOrder (idOrigins B f hf a) [] := by
  intro g n h X
  have hn := h.trans (Nat.zero_add g)
  subst g; rfl

private theorem order_seq {c l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ} {Q : Procedure R b c l' d' ν}
    {o : ProcedureOrigins B f hf P} {p : ProcedureOrigins B f hf Q} {js ks : List ℕ}
    (ho : ProcedureOrder o js) (hp : ProcedureOrder p ks) : ProcedureOrder (ProcedureOrigins.seq B f hf o p) (js++ks) :=
  fun g n h X ↦
    let E := P.run (l'+g) n (h.trans (Nat.add_assoc l l' g)) X
    order_bind E _ _ _ (ho _ _ _ X) (fun z ↦ hp _ _ _ (E.finalState z))

private theorem order_reindex {a' b' l' d' : ℕ} {ν : ℝ} {P : Procedure R a b l d μ}
    {o : ProcedureOrigins B f hf P} {js : List ℕ} (ho : ProcedureOrder o js)
    {ha : a=a'} {hb : b=b'} {hl : l=l'} {hd : d=d'} {hμ : μ=ν} :
    ProcedureOrder (ProcedureOrigins.reindex B f hf o (ha := ha) (hb := hb) (hl := hl) (hd := hd) (hμ := hμ)) js := by
  subst a' b' l' d' ν; exact ho

variable (B f hf)

private theorem order_shrink (i : Fin S.steps) : ProcedureOrder (shrinkOrigins B f hf i) [i.val] := by
  intro g n h X; subst n
  exact ⟨[],rfl,fun _ ↦ rfl⟩

private theorem order_refresh : ProcedureOrder (refreshOrigins B f hf) [S.steps] := by
  intro g n h X; subst n
  exact ⟨[],rfl,fun _ ↦ rfl⟩

private theorem order_prefix (j : ℕ) (hj : j ≤ S.steps) :
    ProcedureOrder (prefixOrigins B f hf j hj) (List.range j) := by
  induction j with
  | zero => rw [prefixOrigins]; exact order_reindex (order_id _)
  | succ j ih =>
    rw [prefixOrigins,List.range_succ]
    exact order_reindex (order_seq (ih _) (order_reindex (order_shrink B f hf ⟨j,hj⟩)))

private theorem order_block : ProcedureOrder (blockOrigins B f hf) (List.range (S.steps+1)) := by
  rw [List.range_succ]
  exact order_reindex (order_seq (order_reindex (order_prefix B f hf S.steps le_rfl)) (order_refresh B f hf))

private theorem order_repeat (g T n : ℕ) (h : n=T*S.laneBits+g) (X : State (S.degreeExponent 0) n) :
    OrderMatches _ (repeatOrigins B f hf g T n h X) (List.replicate T (List.range (S.steps+1))).flatten := by
  induction T generalizing n with
  | zero => exact order_id _ _ _ _ _
  | succ t ih =>
    let E := (B.procedure f hf).run (t*S.laneBits+g) n (by rw [h,Nat.succ_mul]; omega) X
    exact order_bind E _ _ _ (order_block B f hf _ _ _ X) (fun z ↦ ih _ rfl (E.finalState z))

private theorem collect_ordinals {a g b n : ℕ} {X : State a g} (E : StateExecution R b n X)
    (W : E.MapWitnesses f) (r : ExecutionReaders E W) (o : PassOrigins B f hf E) {js : List ℕ}
    (ho : OrderMatches E o js) (z : E.Choices) :
    (collectLevels B f hf E W r o z).map (fun v ↦ v.origin.ordinal) = js := by
  induction E generalizing js with
  | done => exact ho.symm
  | more p tail ih =>
    obtain ⟨t,rfl,ht⟩ := ho
    exact congrArg (o.1.ordinal :: ·) (ih z.1 (W.2 z.1) (r.2 z.1) (o.2 z.1) (ht z.1) z.2)

/-- On every branch, the exact chronological kernel sequence is the fixed
calendar block repeated the prescribed number of times. -/
theorem executeLevels_order {n : ℕ} (T : ℕ) (h : T*S.laneBits ≤ n) (X : State (S.degreeExponent 0) n)
    (z : (B.execute f hf T h X).Choices) :
    (executeLevels B f hf T h X z).map (fun v ↦ v.origin.ordinal) =
      (List.replicate T (List.range (S.steps+1))).flatten :=
  collect_ordinals B f hf _ _ _ _ (order_repeat B f hf _ T n (Nat.add_sub_of_le h).symm X) z

end CompressorRecords

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_PairVertexLevelSchedule
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.acceptedEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.BranchSegments.ExecutionTrace.allEquiv_bits _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.ofPublished_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.prepend_pub _root_.OAI.Computability.VPVNP.CompressorRecords.SelectedDirectoryHistory.Emission.transfer_pub _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_bits _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_memory _root_.OAI.Computability.VPVNP.PairSimulation.LocalHistory.WorkerInput.workspaceSelectorCut_state
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The level locator on the selected compression branch

Each block has one shrinking pass at each index, followed by its refresh.
The locator returns the ordinal of the pass producing the popped row. Its
remainder within the block selects the degree of the actual kernel reader.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace PairSimulation.VertexLevel

open BurstRAM BurstRAM.PrivateRAM CompressorRecords Compression LocalHistory CursorNetwork
open TraversalRoles TraversalRows NodeArguments.ChildScan
open scoped Fin.CommRing

private theorem repeated_range_get (s T i : ℕ)
    (h : i < (List.replicate T (List.range s)).flatten.length) :
    (List.replicate T (List.range s)).flatten[i] = i % s := by
  induction T generalizing i with
  | zero => simp at h
  | succ T ih =>
    simp only [List.replicate_succ, List.flatten_cons] at h ⊢
    by_cases hi : i < s
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_range, Nat.mod_eq_of_lt hi]
    · have le : s ≤ i := Nat.le_of_not_gt hi
      rw [List.getElem_append_right (by simpa using le), ih, List.length_range,
        ← Nat.mod_eq_sub_mod le]

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)
variable {lanes : ℕ} (T : ℕ) (hT : T * S.laneBits ≤ lanes) (X : State (S.degreeExponent 0) lanes)
variable (z : (B.execute f hf T hT X).Choices)
local notation "passes" => executeLevels B f hf T hT X z

/-- The block-relative ordinal is the one on the producing pass of the
mathematical execution, for every occurrence on every choice branch. -/
theorem selected_pass_ordinal (i : Fin (passes).length) :
    passes[i].origin.ordinal = i.val % (S.steps + 1) := by
  have order := executeLevels_order B f hf T hT X z
  have e := List.getElem_of_eq order (i := i.val) (by simp)
  rw [List.getElem_map] at e
  exact e.trans (repeated_range_get _ _ _ _)

end PairSimulation.VertexLevel

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshMapFrameFields
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native operand bases and lengths of the refresh motif

The same field descriptor table serves all promoted ports. Old demand endpoints read
their designated old slot, while new endpoints read the appropriate slice of the packed
external word. Supply endpoints read their designated expander slot. Lengths select the
payload part of the incident fields using the port computed from the current site.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.MapFrameFields

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open PhaseRecipe NewSlots OperandInputs PairSimulation PairSimulation.NodeArguments MapLookup RefreshMapOperands
open MotifSelector MotifConversion SpectralGeometry
open scoped Fin.CommRing

variable {D d₀ dH t bits : ℕ}

private theorem word_add (x y : ℕ) : word x + word y = word (bits := bits) (x+y) :=
  Fin.ext (Nat.add_mod x y _).symm

private theorem word_mul (x y : ℕ) : word x * word y = word (bits := bits) (x*y) :=
  Fin.ext (Nat.mul_mod x y _).symm

private theorem of_val (x : W bits) {n : ℕ} (h : x.val = n) : x = word n :=
  Fin.ext (h.trans (Nat.mod_eq_of_lt (h ▸ x.isLt)).symm)

section Base

variable {a g a₀ : ℕ} (X : State a (a+g)) (p : (X.Base × BitWord g) × Fin (2^a))
  (P : SlotGraph (Fin (2^a)) dH) (hD : 1 < 2^a) (hd : dH+1 ≤ 2^a₀)
  (internal : X.Base × BitWord g → Fin (2^a) × Fin dH → ℕ) (A : Arena) (child parent : ℕ)
  (old next : IncidenceDirectory bits) (q : Fin 8 → W bits) (demand term : W bits)
  (pub : Fin 5 → W bits) (state : W bits) (m : Memory bits) (I : Input)

local notation "Y" => newState X P hD hd internal
local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "N" => Fintype.card X.Base*2^a*2^g*2^a

/-- Every operand expression evaluates to the independent slot or packed-segment base
used by the resident map call, including its unselected fields. -/
theorem base_eval {fit : N ≤ 2^bits}
    (args : Describes I pub state m X p P hD hd internal A child parent old next q demand term)
    (oldCols : old.ActualColumns X m) (newCols : next.ActualColumns Y m)
    (segments : SegmentFields X q fit m) (dFit : 2^a < 2^bits) (f : FieldId (2^a) dH) :
    (base P hd I f).eval pub state m = word (operandBase X p P hD hd internal A child parent f) := by
  rcases f with ⟨dir,e⟩ | ⟨dir,e⟩
  · cases dir with
    | false => exact ArgumentAddress.eval_fieldStatic args.childRep oldCols _ _
    | true =>
      let idx := ArgumentSite.segment (2^a) I.parent.siteOrd (.lit (tieSource e).val)
      have he : idx.eval pub state m = idWord O fit (p,tieSource e) :=
        ArgumentSite.segment_eval X p pub state m _ args.site (.lit (tieSource e).val) (tieSource e)
          (Nat.mod_eq_of_lt ((tieSource e).isLt.trans dFit)) fit
      have hread : m (((if !e.1 then I.offIn else I.offOut).eval pub state m) + idx.eval pub state m).val =
          word (externalOffset X p (!e.1) (tieSource e)) := by
        obtain ⟨ho,hi⟩ := Readback.interval_spec X q m segments (p,tieSource e)
        cases h : e.1
        · rw [he]
          simp only [Bool.not_false,ite_true, if_true,args.offIn]
          exact of_val _ (congrArg Prod.snd hi)
        · rw [he]
          change m (I.offOut.eval pub state m + idWord O fit (p,tieSource e)).val = _
          rw [args.offOut]
          exact of_val _ (congrArg Prod.snd ho)
      change (ArgumentAddress.fieldStatic I.parent (!e.1) (refreshSlots hd (.inl 0))).eval pub state m +
        m (((if !e.1 then I.offIn else I.offOut).eval pub state m)+idx.eval pub state m).val = _
      rw [ArgumentAddress.eval_fieldStatic args.parentRep newCols,hread]
      exact word_add _ _
  · cases dir <;> exact ArgumentAddress.eval_fieldStatic args.parentRep newCols _ _

end Base

section Selected

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates) {g : ℕ}
  (X : State S.portExponent (S.portExponent+g))
  (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
  (p : (X.Base × BitWord g) × Fin (2^S.portExponent)) (A : Arena) (child parent : ℕ)
  (oldDir newDir : IncidenceDirectory bits) (ties : Fin t ≃ Tie (2^S.portExponent)) (start stride : ℕ)
  (pub : Fin 5 → W bits) (state : W bits) (m : Memory bits) (I : Input)

local notation "D" => 2^S.portExponent
local notation "H" => 2^S.expanderExponent
local notation "P" => S.graph.toSlotGraph
local notation "hD" => S.port_order
local notation "hd" => And.right S.degree_bounds
local notation "hc" => And.left (S.port_bound.connected_and_pos S.port_order)
local notation "internal" => blockSupplyWidths (splitSlots X) (bitWordFinEquiv _) (splitWidths X) S.graph (Nat.two_pow_pos _) hc B.refresh choice
local notation "Pₗ" => Allocation.plan X (S.degreeExponent 0) H t stride start
local notation "Q" => Allocation.Plan.scratch Pₗ bits
local notation "src" => word (bits := bits) (Allocation.Plan.demand Pₗ)
local notation "term" => word (bits := bits) (Allocation.Plan.term Pₗ)
local notation "N" => Fintype.card X.Base*D*2^g*D
local notation "dem" => blockDemandWidths (splitSlots X) (bitWordFinEquiv _) (splitWidths X)

/-- The live reads of the dense demand and strided term columns recover the selected
integer lengths in the fixed coordinate ordering. -/
theorem storedWidth_eval {fit : N ≤ 2^bits}
    (args : Describes I pub state m X p P hD hd internal A child parent oldDir newDir Q src term)
    (stored : Build.Stored X S.graph (Nat.two_pow_pos _) hc B.refresh choice ties start stride fit m)
    (dFit : D < 2^bits) (f : FieldId D H) :
    (storedWidth ties stride I f).eval pub state m = word (nominal (dem p.1) (choice p.1).val f) := by
  let b := ArgumentSite.blockIndex D I.parent.siteOrd I.lanes
  have hb : b.eval pub state m = word (DemandScan.blocks X p.1).val :=
    ArgumentSite.blockIndex_eval X p pub state m _ _ args.site args.lanes dFit
  rcases f with ⟨dir,e⟩ | ⟨dir,e⟩
  · change m (I.demandBase.eval pub state m + b.eval pub state m * word t + word (ties.symm e).val).val = _
    rw [args.demandBase,hb,word_mul]
    exact of_val _ (congrFun (stored.demands p.1) e)
  · let head := SupplyScan.recordBase X term stride p.1
    let slot := finProdFinEquiv e
    have hs : slot.val = e.1.val*H+e.2.val := by change e.2.val+H*e.1.val = _; ring
    have hb' : term + word (DemandScan.blocks X p.1).val * word stride = head := by rw [DemandScan.blocks_val]; rfl
    have room := stored.terms.fits p.1
    change head.val + 2 + D*H < 2^bits at room
    have hi := slot.isLt
    have index : (head + word (2+e.1.val*H+e.2.val)).val = head.val+2+slot.val := by
      rw [Fin.val_add,Fin.val_ofNat]
      have eqn : 2+e.1.val*H+e.2.val = 2+slot.val := by omega
      rw [eqn,Nat.mod_eq_of_lt (show 2+slot.val < 2^bits by omega),
        Nat.mod_eq_of_lt (show head.val+(2+slot.val) < 2^bits by omega),Nat.add_assoc]
    change m (I.termBase.eval pub state m + b.eval pub state m * word stride + word (2+e.1.val*H+e.2.val)).val = _
    rw [args.termBase,hb,hb',index]
    exact of_val _ (congrFun (Readback.payload_eq X m S.graph (Nat.two_pow_pos _) hc B.refresh choice ties start stride stored p.1) e)

end Selected
end CompressorRecords.PortRefresh.MapFrameFields

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshMapWorkspace
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.SiteProcessorPorts.instDecidableEqPort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform private workspace bounds for the actual refresh operand slices

All four kinds of physical operand start lie at most one maximum wire width beyond
the larger of the two node-buffer ends. Adding their raw width, including the full
selector suffix, needs at most one more wire width. The resulting bound also covers
absent endpoints, whose starts are nevertheless installed in the native descriptor.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.MapCallWords

open BurstRAM Compression Compression.Refresh Compression.DegreeRefresh NewSlots
open PairSimulation NodeArguments RefreshMapOperands MotifConversion MotifSelector PhaseRecipe OperandInputs
open scoped Fin.CommRing

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} {g : ℕ} (B : S.Templates)
  (X : State S.portExponent (S.portExponent+g))
  (choice : DyadicRefreshChoice X S.graph (Nat.two_pow_pos _) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
  (p : (X.Base × BitWord g) × Fin (2^S.portExponent)) (A : Arena) (child parent : ℕ)
  (old : X.network.Half (oldSite X p))
  (new : (dyadicRefreshNext X S.graph (Nat.two_pow_pos _) (And.left (S.port_bound.connected_and_pos S.port_order))
    B.refresh S.port_order S.degree_bounds.2 choice).network.Half (promotedSites p))

local notation "D" => 2^S.portExponent
local notation "H" => 2^S.expanderExponent
local notation "hD" => S.port_order
local notation "hd" => And.right S.degree_bounds
local notation "hc" => And.left (S.port_bound.connected_and_pos S.port_order)
local notation "internal" => blockSupplyWidths (splitSlots X) (bitWordFinEquiv _) (splitWidths X) S.graph (Nat.two_pow_pos _) hc B.refresh choice
local notation "Y" => dyadicRefreshNext X S.graph (Nat.two_pow_pos _) hc B.refresh hD hd choice

private theorem selected_widths (b : (X.Base × BitWord g) × Fin D) :
    (∑ j, bundleWidths (bitWordFinEquiv _) (splitWidths X) b j) ≤ (Y).maxWireWidth ∧
      ∀ h : Fin H, internal b.1 (b.2,h) ≤ (Y).maxWireWidth := by
  have bound (slot : RefreshSlot H S.baseDegree) := (Y).width_le_maxWireWidth
    (refreshedCoordinates.symm (b,refreshSlots hd slot))
  change ∀ slot, newWidths hd _ internal (refreshedCoordinates (refreshedCoordinates.symm _)).1
    (refreshedCoordinates (refreshedCoordinates.symm (b,refreshSlots hd slot))).2 ≤ (Y).maxWireWidth at bound
  simp only [Equiv.apply_symm_apply,newWidths,Equiv.symm_apply_apply] at bound
  exact ⟨bound (.inl 0),fun h => bound (.inr (.inl h))⟩

end CompressorRecords.PortRefresh.MapCallWords

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryCapacity
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The output states and private packets of retained descriptor passes -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open VPVNP Compression CompressorRecords DyadicBudget PairSimulation LocalHistory
open _root_.OAI.Computability.VPVNP.CompressorRecords (collectLevels)
noncomputable section

variable {k R : Type} [Field k] [CommRing R] {S : BlockSchedule k} {B : S.Templates}
  {f : B.Entry → R} {hf : B.IsSolution f}

/-- A maximal-size independent packet for one site fits in the native address space
at the grid's word width. -/
theorem packet_fits {a g n : ℕ} (X : State a g) (v : X.network.Site) (h : X.network.Half v)
    (degree : 2^a ≤ n) (width : X.maxWireWidth ≤ n) :
    (NodeArguments.packed X v h).length < 2^(CursorBounds.wordBits 1 n) := by
  let l := Nat.clog 2 n
  have size : n ≤ 2^l := Nat.le_pow_clog (by decide) _
  have exp : 1+l+l < CursorBounds.wordBits 1 n := by
    change 1+l+l < (1*l+10)^4
    simp only [one_mul]
    calc
      1+l+l < (l+10)^2 := by nlinarith [Nat.zero_le (l^2)]
      _ ≤ (l+10)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ 2 * n * n := (NodeArguments.packed_length_le X v h).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ degree) width)
    _ ≤ 2 * 2^l * 2^l := Nat.mul_le_mul (Nat.mul_le_mul_left _ size) size
    _ = 2^(1+l+l) := by simp only [pow_add,pow_one]
    _ < _ := Nat.pow_lt_pow_right (by decide) exp

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_OperandSpan
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading native operand ranges from packed node arguments -/

namespace OAI.Computability.MultitapeWeakETH.OperandSpan

open IntegerMultiplication Code VPVNP BurstRAM Compression PairSimulation NodeArguments
open NativeGrid TerminalWords CompressorRecords
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_poly)
open _root_.OAI.Computability.MultitapeWeakETH.TerminalWords (address_eq)
open scoped Fin.CommRing
noncomputable section

/-- The private node-buffer convention of the refresh geometry holds on the actual
packed bits, even for independent incoming and outgoing assignments of a loop. -/
theorem node_fields {w a g : ℕ} (X : State a g) (v : X.network.Site) (h : X.network.Half v)
    (fit : (packed X v h).length ≤ 2^w) :
    RefreshMapOperands.NodeFields ⟨0,0⟩ 0 X v h (memory (w:=w) (packed X v h)) := by
  intro dir j i
  obtain ⟨pre,post,rows,location⟩ := packed_member X v h dir j
  have inside := i.isLt
  have len : (packed X v h).length = pre.length + X.halfWidth v dir j + post.length := by simp [rows,Nat.add_assoc]
  have small : pre.length+i.val < 2^w := by omega
  simp only [memory,Arena.fieldAddress,Arena.base,Nat.zero_mul,Nat.zero_add]
  apply congrArg (PrimedInputRAM.encodeBit w)
  rw [← location]
  have valid : pre.length+i.val < (packed X v h).length := by omega
  simp only [cell,capped,value_native,Fin.val_natCast,Nat.mod_eq_of_lt small,ruler_length,
    Nat.min_eq_left valid.le,Iter.search _ _ _ valid]
  simp only [rows,List.append_assoc,List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,
    List.getElem_append_left (by simp : i.val < (List.ofFn (fieldBits X v h dir j)).length),
    List.getElem_ofFn]


theorem span_poly : Poly span := by
  have base : Poly (fun q : (Bits.Word × Bits.Word) × Tally => q.1.2) := by fun_prop
  have one := ((Easy.fst.compose Easy.fst).poly.pair ((base.pair Easy.snd.poly).compose address_poly)).compose cell_poly
  exact (Easy.fst.poly.pair (Easy.snd.poly.compose Iter.poly_line)).compose (Poly.push ([],[]) [] one)

theorem span_eq {w l : ℕ} (wide : 0 < w) (bs : Bits.Word) (start : ℕ) (v : Fin l → Bool)
    (data : ∀ i : Fin l, memory bs ((start+i.val : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) = PrimedInputRAM.encodeBit w (v i)) :
    span ((bs,wordBits (start : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)),tally l) = List.ofFn v := by
  simp only [span,Iter.lined,List.map_ofFn,Function.comp_def,address_eq]
  apply congrArg List.ofFn
  funext i
  have h := data i
  simp only [memory,Nat.cast_add] at h
  have one : (1 : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) ≠ 0 := fun eq => by
    have clash := congrArg Fin.val eq
    simp at clash
    omega
  cases hv : cell (bs,wordBits ((start : _root_.OAI.Computability.VPVNP.BurstRAM.Word w)+(i.val : _root_.OAI.Computability.VPVNP.BurstRAM.Word w))) <;> cases hb : v i <;>
    simp_all [PrimedInputRAM.encodeBit]

end
end OAI.Computability.MultitapeWeakETH.OperandSpan
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshDiagonalFrame
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.VPVNP.RAMTape.PublicGeometry.Physical.instFintypePort _root_.OAI.Computability.VPVNP.RAMTape.Sorter.sorterOrderingFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Native setup of the two diagonal comparisons at a refresh site

The six computed registers contain both old half-wire intervals and both starts in the
parent's external bundles. All offsets come from the constructed segment tables. The
expression program hands control directly to the linked comparison code.
-/

namespace OAI
namespace Computability
namespace VPVNP

namespace CompressorRecords.PortRefresh.DiagonalFrame

open BurstRAM BurstRAM.PrivateRAM Compression Compression.Refresh Compression.DegreeRefresh
open PhaseRecipe NewSlots PairSimulation NodeArguments RefreshMapOperands OperandInputs
open scoped Fin.CommRing

variable {a b g dH w pcs regs params d₀ : ℕ}

variable (X : State a (a+g)) (p : (X.Base × BitWord g) × Fin (2^a))
  (P : SlotGraph (Fin (2^a)) dH) (hD : 1 < 2^a) (hd : dH+1 ≤ 2^b)
  (internal : X.Base × BitWord g → Fin (2^a) × Fin dH → ℕ) (A : Arena) (child parent : ℕ)
  (old next : IncidenceDirectory w) (q : Fin 8 → W w) (demand term : W w) (I : OperandInputs.Input)
  (pub : Fin 5 → W w) (state : W w) (m : Memory w)

local notation "Y" => newState X P hD hd internal
local notation "G" => splitSlots X
local notation "port" => bitWordFinEquiv a
local notation "ws" => groupedWidths port (splitWidths X)
local notation "perm" => oldPortMatching G port
local notation "S" => Fintype.card X.Base * 2^a * 2^g * 2^a
local notation "O" => sites (D := 2^a) X.baseIndex (bitWordFinEquiv g)
local notation "f" => fields (2^a) (refreshSlots hd (Sum.inl 0)) I
local notation "args" => RefreshDiagonal.argumentPointers X p P hD hd internal A child parent

private theorem encode {u : W w} {n : ℕ} (h : u.val = n) : u = (n : W w) :=
  Fin.ext (h.trans (Nat.mod_eq_of_lt (h ▸ u.isLt)).symm)

/-- Evaluating the fixed setup formulas uses the actual old and new slot layouts.
Incoming half-wires keep their own lengths and their source-bundle ordering. -/
theorem values {fit : S ≤ 2^w} (h : Describes I pub state m X p P hD hd internal A child parent old next q demand term)
    (oldRows : old.ActualColumns X m) (newRows : next.ActualColumns Y m) (data : SegmentFields X q fit m)
    (wide : 2^a < 2^w) :
    let v : RefreshDiagonal.Pointers w := args
    ∀ i, (f i).eval pub state m = ![v.oldOut,v.oldOut+(ws (p,p.2) : W w),v.externalOut,
      v.oldIn,v.oldIn+(ws ((perm).symm (p,p.2)) : W w),v.externalIn] i := by
  let slot := ArgumentSite.portIndex (2^a) I.parent.siteOrd I.lanes
  let idx := ArgumentSite.diagonal (2^a) I.parent.siteOrd I.lanes
  have id : idx.eval pub state m = idWord O fit (p,p.2) :=
    ArgumentSite.diagonal_eval X p pub state m I.parent.siteOrd I.lanes h.site h.lanes wide fit
  have sj : slot.eval pub state m = CursorRAM.encode w p.2.val :=
    ArgumentSite.portIndex_eval X p pub state m I.parent.siteOrd I.lanes h.site h.lanes wide
  have oldAt (dir : Bool) := ArgumentAddress.eval_field h.childRep oldRows dir slot p.2 wide sj
  have newAt (dir : Bool) := ArgumentAddress.eval_fieldStatic h.parentRep newRows dir (refreshSlots hd (.inl 0))
  have pair := Readback.interval_spec X q m data (p,p.2)
  let i := idWord O fit (p,p.2)
  have wo : m (q 1+i).val = (ws (p,p.2) : W w) := encode (congrArg Prod.fst pair.1)
  have oo : m (q 5+i).val = ((outgoingRecord G port (splitWidths X) (p,p.2)).offset : W w) := encode (congrArg Prod.snd pair.1)
  have wi : m (q 7+i).val = (ws ((perm).symm (p,p.2)) : W w) := encode (congrArg Prod.fst pair.2)
  have oi : m (q 6+i).val = ((incomingRecord G port (splitWidths X) (p,p.2)).offset : W w) := encode (congrArg Prod.snd pair.2)
  have read (head : Expr) (c : Fin 8) (hc : head.eval pub state m = q c) :
      (Expr.load (head.add idx)).eval pub state m = m (q c+i).val := by
    change m ((head.eval pub state m)+(idx.eval pub state m)).val = _
    rw [hc,id]
  dsimp only
  intro j
  fin_cases j
  · exact oldAt false
  · exact congrArg₂ (·+·) (oldAt false) ((read _ _ h.widthOut).trans wo)
  · have eq := congrArg₂ (·+·) (newAt false) ((read _ _ h.offOut).trans oo)
    exact eq.trans (Nat.cast_add ..).symm
  · exact oldAt true
  · exact congrArg₂ (·+·) (oldAt true) ((read _ _ h.widthIn).trans wi)
  · have eq := congrArg₂ (·+·) (newAt true) ((read _ _ h.offIn).trans oi)
    exact eq.trans (Nat.cast_add ..).symm

end CompressorRecords.PortRefresh.DiagonalFrame

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshOperands
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Refresh operand addresses with child and parent on distinct tapes -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open VPVNP BurstRAM Compression Compression.Refresh Compression.DegreeRefresh CompressorRecords
open PortRefresh OperandInputs PhaseRecipe NewSlots PairSimulation.NodeArguments
open DescriptorSpace
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.TraversalHeaders (addr_val)
open scoped Fin.CommRing
noncomputable section

variable {w g : ℕ} (s : LevelRecipe.Shape) (X : State s.a (s.a+g))
  (p : (X.Base × BitWord g) × Fin (2^s.a)) (P : SlotGraph (Fin (2^s.a)) s.dH)
  (hD : 1 < 2^s.a) (hd : s.dH+1 ≤ 2^s.a₀)
  (internal : X.Base × BitWord g → Fin (2^s.a) × Fin s.dH → ℕ)
  (T U : IncidenceDirectory w) (C : LevelRecipe.Context w)

/-- The expressions use the old header, next header and site ordinal from the
caller's public context. The private operand addresses index the two bit packets. -/
theorem describes {oldHead newHead start : ℕ} {A : Arena}
    (G : TraversalHeaders.Geometry (Fintype.card X.Base) g oldHead newHead start A T U C.memory)
    (state : C.state.val = oldHead) (succ : (C.pub 2).val = newHead)
    (site : (C.pub 0).val = (sites X.baseIndex (bitWordFinEquiv g) p).val) (lanes : 2^g < 2^w) :
    let plan := Allocation.plan X s.a₀ s.dH s.ties s.stride start
    Describes (input s) C.pub C.state C.memory X p P hD hd internal ⟨0,0⟩ 0 0 T U
      (plan.scratch w) (word plan.demand) (word plan.term) := by
  dsimp only
  have oldRead (j : ℕ) (hj : j ≤ 60) : C.eval (.header j) = C.memory (oldHead+j) :=
    congrArg C.memory (addr_val state ((Nat.add_le_add_left hj _).trans_lt G.oldRoom))
  have newRead (j : ℕ) (hj : j ≤ 59) : C.eval (TraversalHeaders.current j) = C.memory (newHead+j) :=
    congrArg C.memory (addr_val succ ((Nat.add_le_add_left hj _).trans_lt G.newRoom))
  have level : LevelRecipe.Describes (s:=s) TraversalHeaders.level C X start T :=
    ⟨(oldRead 60 le_rfl).trans G.scratch,(oldRead 0 (by decide)).trans G.vertices,
     (oldRead 3 (by decide)).trans G.residual,(oldRead 54 (by decide)).trans (G.oldIncidence 0),
     (oldRead 56 (by decide)).trans (G.oldIncidence 2),(oldRead 59 (by decide)).trans (G.oldIncidence 5)⟩
  have prev := describes_fromLevel s TraversalHeaders.level placement C X p P
    hD hd internal ⟨0,0⟩ 0 0 start T level rfl rfl rfl rfl site
    ((oldRead 58 (by decide)).trans (G.oldIncidence 4)) lanes
  refine ⟨prev.childRep,?_,prev.site,prev.lanes,prev.offOut,prev.offIn,prev.widthOut,prev.widthIn,
    prev.demandBase,prev.termBase⟩
  exact ⟨prev.parentRep.arena,prev.parentRep.stride,prev.parentRep.node,prev.parentRep.site,
    (newRead 58 (by decide)).trans (G.newIncidence 4),(newRead 59 le_rfl).trans (G.newIncidence 5)⟩

end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshRecipe
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the refresh width table and its two packet reads -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open IntegerMultiplication Code VPVNP BurstRAM CompressorRecords PhaseRecipe Compression
open Compression.Refresh PortRefresh OperandInputs StackInterpreter NativeGrid TerminalWords

open scoped Fin.CommRing
noncomputable section
variable {A : Type} [Codec A]

variable (read : A × Bits.Word → Bits.Word) (hr : Poly read)

include hr in
theorem compile_expr (e : Expr) :
    ∃ run : Query A → Bits.Word, Poly run ∧ ∀ {w : ℕ} (ctx : A) (C : LevelRecipe.Context w)
      (old new : Bits.Word) (cap : ℕ), (∀ j : BurstRAM.Word w, read (ctx,wordBits j) = wordBits (C.memory j.val)) →
      run (encode ctx C old new cap) = wordBits (C.eval e) := by
  let pub (i : Fin 5) (x : Query A) := get i x.1.2
  let state (x : Query A) := x.1.1.2
  let mem (x : Query A × Bits.Word) := read (x.1.1.1.1,x.2)
  have pp (i : Fin 5) : Poly (pub i) := (Easy.fst.compose Easy.snd).poly.compose (get_easy i).poly
  have sp : Poly state := by unfold state; fun_prop
  have rp : Poly mem := (show Poly (fun x : Query A × Bits.Word => (x.1.1.1.1,x.2)) by fun_prop).compose hr
  obtain ⟨run,cost,exec⟩ := WordExpression.expression_program e pub state mem pp sp rp
  exact ⟨run,cost,fun ctx C old new cap rd => exec _ C.pub C.state C.memory (fun i => get_pack i _) rfl rd⟩

private theorem finitePort_poly (a : ℕ) : Poly (finitePort a) :=
  ((Code.Poly.const _).pair ((Poly.identity.pair (Code.Poly.const _)).compose capped_poly)).compose (Iter.facile _).poly

private theorem finitePort_eq {a w : ℕ} (j : Fin (2^a)) (fit : 2^a ≤ 2^w) :
    finitePort a (wordBits (j.val : BurstRAM.Word w)) = ⟨j⟩ := by
  simp only [finitePort,capped,value_native,Fin.val_natCast,Nat.mod_eq_of_lt (j.isLt.trans_le fit),
    tally_length,Nat.min_eq_left j.isLt.le,Iter.entry]

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
local notation "D" => 2^S.portExponent
local notation "H" => 2^S.expanderExponent
local notation "Id" => MapFrameFields.FieldId D H

private theorem packet_poly (f : Id) : Poly (packet (A:=A) f) := by
  rcases f with ⟨b,e⟩ | ⟨b,e⟩ <;> cases b <;> unfold packet <;> fun_prop

variable (eval : Expr → Query A → Bits.Word) (ep : ∀ e, Poly (eval e))

include ep in
theorem arguments_poly : Poly (arguments B eval) := by
  have pp := (ep (siteExpr B)).compose (finitePort_poly S.portExponent)
  have wp (f : Id) := ((ep (widthExpr B f)).pair (Easy.snd.compose Easy.snd).poly).compose capped_poly
  have fp (f : Id) := ((Easy.fst.poly.compose ((packet_poly f).pair (ep (baseExpr B f)))).pair Easy.snd.poly).compose OperandSpan.span_poly
  exact MotifFields.bufferInput_poly B.refresh _ _ _ _ _ pp (fun _ => wp _) (fun _ => wp _)
    (fun _ => fp _) (fun _ => fp _)

end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshPackets
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reconstructing the refresh map input from the two independent node packets -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.Refresh Compression.DegreeRefresh
open CompressorRecords PairSimulation NodeArguments StackInterpreter PortRefresh NewSlots
open MotifConversion LocalHistory RefreshMapOperands PhaseRecipe
open _root_.OAI.Computability.MultitapeWeakETH.RefreshOperands (packet)
open scoped Fin.CommRing
noncomputable section

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

variable {A k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  {w g : ℕ} (X : State S.portExponent (S.portExponent+g))
local notation "D" => 2^S.portExponent
local notation "H" => 2^S.expanderExponent
local notation "Id" => MapFrameFields.FieldId D H
local notation "P" => S.graph.toSlotGraph
local notation "hD" => S.port_order
local notation "hd" => And.right S.degree_bounds
local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)
variable (choice : DyadicRefreshChoice (a₀:=S.degreeExponent 0) (g:=g) X S.graph (Nat.two_pow_pos S.expanderExponent) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
local notation "Y" => dyadicRefreshNext X S.graph hE hC B.refresh hD hd choice
local notation "internal" => blockSupplyWidths (splitSlots X) (bitWordFinEquiv S.portExponent) (splitWidths X)
  S.graph hE hC B.refresh choice
variable (p : (X.Base × BitWord g) × Fin (2^S.portExponent))
variable (old : X.network.Half (oldSite X p))
  (parentBits : (dyadicRefreshNext X S.graph (Nat.two_pow_pos S.expanderExponent) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh S.port_order S.degree_bounds.2 choice).network.Half
    (promotedSites p))
local notation "E₀" => entryInput B X choice p old parentBits
local notation "base" => operandBase X p P hD hd internal ⟨0,0⟩ 0 0
local notation "before" => packed X (oldSite X p) old
local notation "after₀" => packed Y (promotedSites p) parentBits

/-- On the native addresses, both old and new ports give exactly the typed refresh
input. Incoming supply fields use the reverse edge's port. -/
theorem packets (wide : 0<w) (oldFit : (before).length ≤ 2^w) (newFit : (after₀).length ≤ 2^w)
    (eval : Expr → Query A → Bits.Word) (x : Query A) (bs : x.2.1 = (before,after₀))
    (port : party B eval x = ⟨p.2⟩)
    (dem : ∀ e, width B eval (.inl (false,e)) x = tally ((E₀).demand e))
    (pay : ∀ e, width B eval (.inr (false,e)) x = tally ((E₀).payload e))
    (addr : ∀ f : Id, eval (baseExpr B f) x = wordBits ((base f : ℕ) : BurstRAM.Word w)) :
    arguments B eval x = MotifFields.fixedInput B.refresh E₀ := by
  have oldData := OperandSpan.node_fields X (oldSite X p) old oldFit
  have newData := OperandSpan.node_fields Y (promotedSites p) parentBits newFit
  apply MotifFields.bufferInput_eq B.refresh _ _ _ _ _ x E₀ port dem pay
  · intro e he
    unfold field
    rw [addr]
    change OperandSpan.span ((x.2.1.1,_),_) = _
    rw [bs]
    apply OperandSpan.span_eq wide
    exact demand_out_read X p P hD hd internal ⟨0,0⟩ 0 0 old parentBits _ oldData e he
  · intro e he
    unfold field
    rw [addr]
    change OperandSpan.span ((x.2.1.2,_),_) = _
    rw [bs]
    apply OperandSpan.span_eq wide
    exact demand_in_read X p P hD hd internal ⟨0,0⟩ 0 0 old parentBits _ newData e he
  · intro e he
    unfold field
    rw [addr]
    change OperandSpan.span ((x.2.1.2,_),_) = _
    rw [bs]
    apply OperandSpan.span_eq wide
    exact supply_out_read X p P hD hd internal ⟨0,0⟩ 0 parentBits _ newData e he
  · intro e he
    unfold field
    rw [addr]
    change OperandSpan.span ((x.2.1.2,_),_) = _
    rw [bs]
    apply OperandSpan.span_eq wide
    exact supply_in_read X p P hD hd internal ⟨0,0⟩ 0 parentBits _ newData e he

end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshReadback
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reading actual refresh operand locations and widths from the selected pass -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.Refresh Compression.DegreeRefresh
open CompressorRecords PortRefresh OperandInputs PhaseRecipe PairSimulation.NodeArguments
open DescriptorSpace NewSlots StackInterpreter TerminalWords
open _root_.OAI.Computability.MultitapeWeakETH.RefreshOperands (finitePort)
open _root_.OAI.Computability.MultitapeWeakETH.RefreshOperands (finitePort_eq)
open _root_.OAI.Computability.MultitapeWeakETH.RefreshOperands (widthExpr)
open scoped Fin.CommRing
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

private theorem capped_word {v cap w : ℕ} (fits : v < 2^w) (bound : v ≤ cap) :
    capped (wordBits (word (bits:=w) v),tally cap) = tally v := by
  simp only [capped,NativeGrid.value_native,tally_length]
  change tally (min (v % 2^w) cap) = tally v
  rw [Nat.mod_eq_of_lt fits,Nat.min_eq_left bound]

variable {A k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
  {w g : ℕ} (L : Layout) (i n : ℕ) (X : State S.portExponent (S.portExponent+g))
local notation "s₀" => RefreshBlockPlan.shape B
local notation "D" => 2^S.portExponent
local notation "H" => 2^S.expanderExponent
local notation "Id" => MapFrameFields.FieldId D H
local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)
variable (choice : DyadicRefreshChoice (a₀ := S.degreeExponent 0) (g := g) X S.graph (Nat.two_pow_pos S.expanderExponent) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
local notation "Y" => dyadicRefreshNext X S.graph hE hC B.refresh S.port_order (And.right S.degree_bounds) choice
local notation "U" => packedIncidence L w i (X.positions*D)
local notation "V" => packedIncidence L w (i+1) (State.positions Y*2^(S.degreeExponent 0))
local notation "internal" => blockSupplyWidths (splitSlots X) (bitWordFinEquiv S.portExponent) (splitWidths X)
  S.graph hE hC B.refresh choice
local notation "demand" => blockDemandWidths (splitSlots X) (bitWordFinEquiv S.portExponent) (splitWidths X)
local notation "Pl" => Allocation.plan X (S.degreeExponent 0) H (LevelRecipe.Shape.ties s₀)
  (LevelRecipe.Shape.stride s₀) (arrayBase L i)
variable (p : (X.Base × BitWord g) × Fin (2^S.portExponent)) (C : LevelRecipe.Context w)
local notation "nominal" => MapFrameFields.nominal (demand (Prod.fst p)) (Subtype.val (choice (Prod.fst p)))
local notation "base" => RefreshMapOperands.operandBase X p S.graph.toSlotGraph S.port_order
  (And.right S.degree_bounds) internal ⟨0,0⟩ 0 0

private theorem width_read {f : Id} {ctx : A} {old new : Bits.Word} {cap v : ℕ} {eval : Expr → Query A → Bits.Word}
    (run : eval (widthExpr B f) (encode ctx C old new cap) = wordBits (C.eval (widthExpr B f)))
    (val : C.eval (widthExpr B f) = word v) (fits : v < 2^w) (bound : v ≤ cap) :
    width B eval f (encode ctx C old new cap) = tally v :=
  (congrArg (fun z => capped (z,tally cap)) (run.trans (congrArg wordBits val))).trans (capped_word fits bound)

/-- The compiled recipe yields every field's physical base and nominal length. Widths
are read for all fields, including those absent at the selected party. -/
theorem readback (ctx : A) (old new : Bits.Word) (cap : ℕ) (eval : Expr → Query A → Bits.Word)
    (run : ∀ e, eval e (encode ctx C old new cap) = wordBits (C.eval e))
    (stored : RefreshPayloadHistory.Data B L i n X choice C.memory)
    (state : C.state.val = levelStart L i) (succ : (C.pub 2).val = levelStart L (i+1))
    (site : (C.pub 0).val = (sites X.baseIndex (bitWordFinEquiv g) p).val) (lanes : 2^g < 2^w)
    (dFit : D < 2^w) (limit : ∀ f : Id, nominal f ≤ cap) (fits : ∀ f : Id, nominal f < 2^w) :
    let x := encode ctx C old new cap
    party B eval x = ⟨p.2⟩ ∧ (∀ f : Id, width B eval f x = tally (nominal f)) ∧
      ∀ f : Id, eval (baseExpr B f) x = wordBits ((base f : ℕ) : BurstRAM.Word w) :=
  let args : Describes (input s₀) C.pub C.state C.memory X p S.graph.toSlotGraph S.port_order
      S.degree_bounds.2 internal ⟨0,0⟩ 0 0 U V ((Pl).scratch w) (word (Pl).demand) (word (Pl).term) :=
    describes s₀ X p S.graph.toSlotGraph S.port_order S.degree_bounds.2 internal
    U V C stored.geometry state succ site lanes
  let pj := ArgumentSite.portIndex_eval X p C.pub C.state C.memory (input s₀).parent.siteOrd
    (input s₀).lanes args.site args.lanes dFit
  let address (f : Id) := MapFrameFields.base_eval X p S.graph.toSlotGraph S.port_order S.degree_bounds.2 internal
    ⟨0,0⟩ 0 0 U V ((Pl).scratch w) (word (Pl).demand) (word (Pl).term) C.pub C.state C.memory (input s₀)
    args stored.old.actual stored.new.actual stored.stored.segments dFit f
  let length (f : Id) := MapFrameFields.storedWidth_eval B X choice p ⟨0,0⟩ 0 0 U V (RefreshBlockPlan.order B)
    (arrayBase L i) (s₀).stride C.pub C.state C.memory (input s₀) args stored.stored dFit f
  ⟨(congrArg (finitePort S.portExponent) ((run (siteExpr B)).trans (congrArg wordBits pj))).trans
      (finitePort_eq p.2 dFit.le),
    fun f => width_read (A:=A) B C (eval:=eval) (ctx:=ctx) (old:=old) (new:=new) (cap:=cap) (v:=nominal f) (f:=f) (run (widthExpr B f)) (length f) (fits f) (limit f),
    fun f => (run (baseExpr B f)).trans (congrArg wordBits (address f))⟩
end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshEntry
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected refresh map on the actual retained descriptor memory -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.Refresh Compression.DegreeRefresh
open CompressorRecords PortRefresh MapCallWords PhaseRecipe PairSimulation LocalHistory NodeArguments
open RefreshMapOperands DescriptorSpace NewSlots MotifBlocks MotifConversion MotifSelector StackInterpreter
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.MapCallWords (selected_widths)
open _root_.OAI.Computability.VPVNP.CompressorRecords.PortRefresh.Build (demand_bound)
open scoped Fin.CommRing
noncomputable section

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

variable {A k : Type} [Codec A] [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
local notation "D" => 2^S.portExponent
local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)

/-- With a tape program for the retained memory, a single polynomial program runs the
chosen refresh motif directly on the two packed node arguments. It returns the full
ordered list of coefficient names on acceptance. -/
theorem refresh_entry (read : A × Bits.Word → Bits.Word) (hr : Poly read)
    (number : (parameterData B.refresh).Entry → ℕ) :
    ∃ run : Query A → Option (List Tally), Poly run ∧ ∀ {w g : ℕ} (ctx : A) (L : Layout) (i n : ℕ)
      (X : State S.portExponent (S.portExponent+g))
      (choice : DyadicRefreshChoice (a₀:=S.degreeExponent 0) (g:=g) X S.graph hE hC B.refresh)
      (p : (X.Base × BitWord g) × Fin (2^S.portExponent))
      (old : X.network.Half (oldSite X p))
      (new : (dyadicRefreshNext X S.graph hE hC B.refresh S.port_order S.degree_bounds.2 choice).network.Half
        (promotedSites p)) (C : LevelRecipe.Context w) (cap : ℕ),
      let Y := dyadicRefreshNext X S.graph hE hC B.refresh S.port_order S.degree_bounds.2 choice
      let I := entryInput B X choice p old new
      let bs := packed X (oldSite X p) old
      let cs := packed Y (promotedSites p) new
      (∀ j : BurstRAM.Word w, read (ctx,wordBits j) = wordBits (C.memory j.val)) →
      RefreshPayloadHistory.Data B L i n X choice C.memory →
      C.state.val = levelStart L i → (C.pub 2).val = levelStart L (i+1) →
      (C.pub 0).val = (sites X.baseIndex (bitWordFinEquiv g) p).val → 2^g < 2^w →
      D < 2^w → X.maxWireWidth ≤ cap → Y.maxWireWidth ≤ cap → cap < 2^w →
      bs.length ≤ 2^w → cs.length ≤ 2^w →
      run (encode ctx C bs cs cap) = (runEntry B.refresh (fun _ => zero_lt_one) I.demand I.payload I.party
        (MotifEntry.demandBits tieSource tieTarget I.party I.demandBits)
        (mapHalf S.portSupply (fun _ => MotifEntry.inputBits) I.supplyBits)).1.map (List.map (tally ∘ number)) := by
  choose eval ep exec using compile_expr read hr
  obtain ⟨lookup,cost,correct⟩ := MotifFields.fixed_program B.refresh (fun _ => zero_lt_one) number
  refine ⟨fun q => lookup (arguments B eval q),(arguments_poly B eval ep).compose cost,?_⟩
  intro w g ctx L i n X choice p old new C cap Y I bs cs rd stored state succ site lanes degree ow nw fit ob nb
  let x := encode ctx C bs cs cap
  let widths := MapFrameFields.nominal I.demand I.payload
  have bounded : ∀ f, widths f ≤ cap := by
    rintro (⟨d,e⟩ | ⟨d,e⟩)
    · exact (demand_bound X p.1 e).trans ow
    · have h := ((selected_widths B X choice (p.1,e.1)).2 e.2).trans nw
      exact (Nat.le_add_right (I.payload e) (repetitions B.refresh I.demand*B.refresh.selectorBits)).trans h
  obtain ⟨port,sizes,addr⟩ := readback B L i n X choice p C ctx bs cs cap eval
    (fun e => exec e ctx C bs cs cap rd) stored state succ site lanes degree bounded (fun f => (bounded f).trans_lt fit)
  have positive : 0 < w := by
    by_contra! h
    rw [show w=0 by omega,pow_zero] at degree
    exact (Nat.two_pow_pos S.portExponent).not_ge (Nat.lt_one_iff.mp degree).le
  have bits := packets B X choice p old new positive ob nb eval x rfl port
    (fun e => sizes (.inl (false,e))) (fun e => sizes (.inr (false,e))) addr
  exact (congrArg lookup bits).trans (correct I)

end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryRefreshQuery
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The refresh call's public operands on the retained chronological log -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code Carry Staff Strip VPVNP BurstRAM Compression CompressorRecords
open DyadicBudget DescriptorSpace PortRefresh StackInterpreter
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (clocks)
open _root_.OAI.Computability.MultitapeWeakETH.NativeGrid (encoded_short)
open scoped Fin.CommRing
noncomputable section

variable {k : Type} [Field k] {S : BlockSchedule k} (B : S.Templates)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory

set_option maxHeartbeats 1600000 in
theorem refreshQuery_poly : Poly (refreshQuery B) := by
  obtain ⟨ix,fuel,word⟩ := clocks B
  have vol : Poly (fun q : RefreshQuery => q.1.1.1.1) := by fun_prop
  have ip : Poly (fun q : RefreshQuery => q.1.1.2) := by fun_prop
  have hp : Poly headerInput := vol.pair ip
  have head := hp.compose (historyHeader_poly B)
  have next := (vol.pair ((Code.Poly.const ()).pair ip |>.compose Easy.cons.poly)).compose (historyHeader_poly B)
  have w : Realizes regime_p1 (fun q => CursorBounds.wordBits 1 (scale B (index (4*stepSize B) q.1.1.1.1.length))) :=
    vol.compose (show Poly (fun q : Tally => tally (CursorBounds.wordBits 1 (scale B (index (4*stepSize B) q.length)))) from word)
  have site : Realizes regime_p1 (fun q => q.1.2.length) := by
    change Poly (fun q : RefreshQuery => tally q.1.2.length)
    simpa only [recover_tally] using (show Poly (fun q : RefreshQuery => q.1.2) by fun_prop)
  have num : Poly (fun q : RefreshQuery => Bits.short (CursorBounds.wordBits 1 (scale B (index (4*stepSize B) q.1.1.1.1.length))) q.1.2.length) :=
    (Figure.of_spoken site).write w
  have bank : Poly (headerBits B) := by
    apply pack_poly
    intro j
    by_cases j₀ : j=0
    · simpa only [ite_eq_left j₀,headerInput] using num
    · by_cases j₂ : j=2
      · simpa only [ite_eq_right j₀,ite_eq_left j₂,headerInput] using next
      · simpa only [ite_eq_right j₀,ite_eq_right j₂] using head
  have cap := fuel.minused (Realizes.fix 24)
  change Poly (fun x : Tally => tally ((scale B (index (4*stepSize B) x.length)+24)-24)) at cap
  have cp : Poly (fun x : Tally => tally (scale B (index (4*stepSize B) x.length))) := by
    simpa only [Nat.add_sub_cancel] using cap
  have idx := vol.compose (show Poly (fun q : Tally => tally (index (4*stepSize B) q.length)) from ix)
  exact ((((idx.pair (show Poly (fun q : RefreshQuery => q.1.1.1.2) by fun_prop)).pair head).pair bank).pair
    (Easy.snd.poly.pair (vol.compose cp)))

set_option maxHeartbeats 1600000 in
theorem refreshQuery_eq (volume : Tally) (i site : ℕ) (old new : Bits.Word) :
    let s := index (4*stepSize B) volume.length
    let n := scale B s
    let w := CursorBounds.wordBits 1 n
    let L := gridLayout B volume
    ∀ (log : CallProgram.Stores w) (m : Memory w),
      refreshQuery B ((((volume,writes log),tally i),tally site),old,new) =
        RefreshOperands.encode (tally s,writes log) (refreshContext L i site m) old new n := by
  intro s n w L log m
  let x : RefreshQuery := ((((volume,writes log),tally i),tally site),old,new)
  have header : historyHeader B (volume,tally i) = wordBits ((levelStart L i : ℕ) : _root_.OAI.Computability.VPVNP.BurstRAM.Word w) := by
    unfold historyHeader
    rw [tally_length]
  have bank : headerBits B x = StackInterpreter.pack (wordBits ∘ (refreshContext L i site m).pub) := by
    unfold headerBits
    apply congrArg (StackInterpreter.pack (K:=Fin 5))
    funext j
    by_cases j₀ : j=0
    · simp only [x,headerInput,j₀,ite_true, if_true,tally_length,refreshContext,Function.comp_apply]
      exact (encoded_short w site).symm
    · by_cases j₂ : j=2
      · simp only [x,headerInput,refreshContext,ite_eq_right j₀,ite_eq_left j₂,Function.comp_apply,historyHeader,List.length_cons,tally_length]
        rfl
      · simp only [x,headerInput,refreshContext,ite_eq_right j₀,ite_eq_right j₂,Function.comp_apply,historyHeader,tally_length]
        rfl
  exact Prod.ext (Prod.ext (Prod.ext rfl header) bank) rfl

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryStageDispatch
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Selecting a fixed local kernel by its chronological pass ordinal -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression PairSimulation LocalHistory CompressorRecords

theorem dispatch_eq {A Y : Type} {stages : ℕ} (shrinking : Fin stages → A → Y) (refresh : A → Y) (j : ℕ) (x : A) :
    dispatch shrinking refresh (tally j,x) =
      if h : j%(stages+1) < stages then shrinking ⟨_,h⟩ x else refresh x := by
  unfold dispatch chooseAt
  rw [Staff.quot_r]
  simp only [Staff.box,tally_length]
  split
  next h =>
    rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using h),List.getElem_ofFn]
    rfl
  next h =>
    rw [List.getElem?_eq_none (by simpa only [List.length_ofFn] using Nat.le_of_not_gt h)]
    rfl

/-- The clock selects the actual origin of every pass on every chosen descriptor
history. Its program does not inspect the mathematical choice path. -/
theorem dispatch_origin {A Y k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
    (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) {lanes : ℕ} (T : ℕ) (fit : T*S.laneBits ≤ lanes)
    (X : State (S.degreeExponent 0) lanes) (path : (B.execute f hf T fit X).Choices)
    (shrinking : Fin S.steps → A → Y) (refresh : A → Y) (j : Fin (executeLevels B f hf T fit X path).length) (x : A) :
    let index := (executeLevels B f hf T fit X path)[j.val].origin.ordinal
    dispatch shrinking refresh (tally j.val,x) = if h : index < S.steps then shrinking ⟨index,h⟩ x else refresh x := by
  intro index
  let choose (a : ℕ) := if h : a < S.steps then shrinking ⟨a,h⟩ x else refresh x
  have stage : index = j.val % (S.steps + 1) := VertexLevel.selected_pass_ordinal B f hf T fit X path j
  exact (dispatch_eq shrinking refresh j.val x).trans (congrArg choose stage.symm)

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
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshDiagonal
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.advance_done
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two bit-string comparisons in a refresh entry -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open IntegerMultiplication Code VPVNP BurstRAM CompressorRecords PhaseRecipe Compression Compression.Refresh
open Compression.DegreeRefresh PortRefresh OperandInputs NewSlots StackInterpreter TerminalWords
open PairSimulation NodeArguments RefreshMapOperands NetworkKernel
open scoped Fin.CommRing
noncomputable section

variable {A : Type} [Codec A] (eval : Expr → Query A → Bits.Word) (ep : ∀ e, Poly (eval e))

include ep in
theorem compareSpan_poly (start stop seg : Expr) : Poly (compareSpan eval start stop seg) := by
  have len := ((ep (stop.sub start)).pair (Easy.snd.compose Easy.snd).poly).compose capped_poly
  have left : Poly (fun x : Query A => x.2.1.1) := by fun_prop
  have right : Poly (fun x : Query A => x.2.1.2) := by fun_prop
  have r₁ := (((left.pair (ep start)).pair len).compose OperandSpan.span_poly)
  have r₂ := (((right.pair (ep seg)).pair len).compose OperandSpan.span_poly)
  exact (r₁.pair r₂).compose NearSquareRoot.Benes.easyWordEq.poly

omit [Codec A] in
theorem compareSpan_eq {w l : ℕ} (wide : 0<w) (x : Query A) (C : LevelRecipe.Context w)
    (run : ∀ e, eval e x = wordBits (C.eval e)) (start stop seg : Expr) (base other : ℕ)
    (pos : C.eval start = (base : BurstRAM.Word w)) (target : C.eval seg = (other : BurstRAM.Word w))
    (finish : C.eval stop = (base : BurstRAM.Word w) + (l : BurstRAM.Word w))
    (room : l < 2^w) (bound : l ≤ x.2.2.length) (u v : Fin l → Bool)
    (lhs : ∀ i : Fin l, OperandSpan.memory x.2.1.1 ((base+i.val : ℕ) : BurstRAM.Word w) = PrimedInputRAM.encodeBit w (u i))
    (rhs : ∀ i : Fin l, OperandSpan.memory x.2.1.2 ((other+i.val : ℕ) : BurstRAM.Word w) = PrimedInputRAM.encodeBit w (v i)) :
    compareSpan eval start stop seg x = decide (u=v) := by
  classical
  have len : C.eval (stop.sub start) = (l : BurstRAM.Word w) := by
    change C.eval stop - C.eval start = _
    rw [finish,pos,add_sub_cancel_left]
  have size : capped (eval (stop.sub start) x,x.2.2) = tally l := by
    rw [run,len]
    simp only [capped,NativeGrid.value_native,Fin.val_natCast,Nat.mod_eq_of_lt room,Nat.min_eq_left bound]
  unfold compareSpan
  rw [size,run,run,pos,target]
  dsimp only
  rw [OperandSpan.span_eq wide _ _ _ lhs,OperandSpan.span_eq wide _ _ _ rhs]
  simp [List.ofFn_injective.eq_iff]

variable {k : Type} [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)

include ep in
theorem guard_poly : Poly (guard eval B) := by
  convert Poly.choose (compareSpan_poly eval ep (diagonalExpr B 0) (diagonalExpr B 1) (diagonalExpr B 2))
    (compareSpan_poly eval ep (diagonalExpr B 3) (diagonalExpr B 4) (diagonalExpr B 5)) (Code.Poly.const false) using 1
  all_goals try with_reducible_and_instances rfl
  funext x
  unfold guard
  cases compareSpan eval (diagonalExpr B 0) (diagonalExpr B 1) (diagonalExpr B 2) x <;> rfl

end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshGuard
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Correctness of the refresh guard for the two independently stored halves -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.Refresh Compression.DegreeRefresh
open CompressorRecords PortRefresh OperandInputs PhaseRecipe PairSimulation NodeArguments
open RefreshMapOperands NewSlots NetworkKernel StackInterpreter
open scoped Fin.CommRing
noncomputable section

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {A : Type} {a b g dH w : ℕ} (X : State a (a+g)) (v : (X.Base × BitWord g) × Fin (2^a))
  (P : SlotGraph (Fin (2^a)) dH) (hD : 1 < 2^a) (hd : dH+1 ≤ 2^b)
  (internal : X.Base × BitWord g → Fin (2^a) × Fin dH → ℕ)
  (old : X.network.Half (oldSite X v))
  (new : (newState X P hD hd internal).network.Half (promotedSites v))
local notation "Y" => newState X P hD hd internal
local notation "G" => splitSlots X
local notation "port" => bitWordFinEquiv a
local notation "ws" => groupedWidths port (splitWidths X)
local notation "perm" => oldPortMatching G port
local notation "outer" => segments X v P hD hd internal new
local notation "arg" => oldHalf X v old
local notation "bs" => packed X (oldSite X v) old
local notation "cs" => packed Y (promotedSites v) new
local notation "wo" => ws (v,Prod.snd v)
local notation "wi" => ws (Equiv.symm perm (v,Prod.snd v))
local notation "Z" => (⟨0,0⟩ : Arena)

theorem diagonal_test (I : Input) (C : LevelRecipe.Context w) (T U : IncidenceDirectory w)
    (q : Fin 8 → W w) (demand term : W w)
    {fit : Fintype.card X.Base*2^a*2^g*2^a ≤ 2^w}
    (args : Describes I C.pub C.state C.memory X v P hD hd internal Z 0 0 T U q demand term)
    (oldRows : T.ActualColumns X C.memory) (newRows : U.ActualColumns Y C.memory)
    (data : SegmentFields X q fit C.memory) (degree : 2^a < 2^w)
    (eval : Expr → Query A → Bits.Word) (x : Query A)
    (exec : ∀ e, eval e x = wordBits (C.eval e)) (rows : x.2.1 = (bs,cs))
    (oldFits : (bs).length ≤ 2^w) (newFits : (cs).length ≤ 2^w)
    (cap : X.maxWireWidth ≤ x.2.2.length) (fits : X.maxWireWidth < 2^w) :
    let f := DiagonalFrame.fields (2^a) (refreshSlots hd (.inl 0)) I
    (compareSpan eval (f 0) (f 1) (f 2) x && compareSpan eval (f 3) (f 4) (f 5) x) =
      decide (portDiagonal perm ws v.1 v.2 arg outer = (1:ℤ)) := by
  intro f
  have wide : 0 < w := by
    by_contra! bad
    rw [show w=0 by omega,pow_zero] at degree
    omega
  have ptr := DiagonalFrame.values X v P hD hd internal Z 0 0 T U q demand term I C.pub C.state C.memory
    args oldRows newRows data degree
  have oldData := OperandSpan.node_fields X (oldSite X v) old oldFits
  have newData := OperandSpan.node_fields Y (promotedSites v) new newFits
  let oldBase (dir : Bool) := (Z).fieldAddress X (oldSite X v) 0 dir v.2
  let newBase (dir : Bool) := (Z).fieldAddress Y (promotedSites v) 0 dir (refreshSlots hd (.inl 0)) +
    externalOffset X v dir v.2
  have ol : wo ≤ X.maxWireWidth := X.width_le_maxWireWidth _
  have il : wi ≤ X.maxWireWidth := X.width_le_maxWireWidth _
  let oo : Fin wo → Bool := (arg).1 (v,v.2) rfl
  let eo : Fin wo → Bool := (outer).1 v.2
  let oi : Fin wi → Bool := incomingHalf (R:=ℤ) perm ws v.1 v.2 v.2 arg
  let ei : Fin wi → Bool := (outer).2 v.2
  have out : compareSpan eval (f 0) (f 1) (f 2) x = decide (oo=eo) := by
    refine compareSpan_eq eval wide x C exec _ _ _ (oldBase false) (newBase false) (ptr 0) (ptr 2) (ptr 1)
      (ol.trans_lt fits) (ol.trans cap) ((arg).1 (v,v.2) rfl) ((outer).1 v.2) ?_ ?_
    · rw [rows]; exact old_out_read X v Z 0 old _ oldData v.2
    · rw [rows]; exact external_out_read X v P hD hd internal Z 0 new _ newData v.2
  have inc : compareSpan eval (f 3) (f 4) (f 5) x =
      decide (oi=ei) := by
    refine compareSpan_eq eval wide x C exec _ _ _ (oldBase true) (newBase true) (ptr 3) (ptr 5) (ptr 4)
      (il.trans_lt fits) (il.trans cap) (incomingHalf (R:=ℤ) perm ws v.1 v.2 v.2 arg) ((outer).2 v.2) ?_ ?_
    · rw [rows]; exact old_in_read X v Z 0 old _ oldData v.2
    · rw [rows]; exact external_in_read X v P hD hd internal Z 0 new _ newData v.2
  rw [out,inc]
  unfold portDiagonal segmentTest
  change (decide (oo=eo) && decide (oi=ei)) = decide ((@ite ℤ (oo=eo) (Classical.propDecidable _) 1 0) * (@ite ℤ (ei=oi) (Classical.propDecidable _) 1 0) = 1)
  by_cases ho : oo=eo <;> by_cases hi : oi=ei
  · simp only [ho,hi,decide_true,Bool.and_self,ite_true, if_true,mul_one]
  · simp only [decide_eq_true ho,decide_eq_false hi,Bool.and_false,ite_eq_left ho,ite_eq_right (Ne.symm hi),mul_zero,zero_ne_one,decide_false]
  · simp only [decide_eq_false ho,Bool.false_and,ite_eq_right ho,zero_mul,zero_ne_one,decide_false]
  · simp only [decide_eq_false ho,Bool.false_and,ite_eq_right ho,zero_mul,zero_ne_one,decide_false]

end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_RefreshRole
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete local refresh action on independent bit tapes -/

namespace OAI.Computability.MultitapeWeakETH.RefreshOperands

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.Refresh Compression.DegreeRefresh
open CompressorRecords PortRefresh OperandInputs PhaseRecipe PairSimulation LocalHistory NodeArguments
open RefreshMapOperands DescriptorSpace NewSlots MotifBlocks MotifConversion MotifSelector StackInterpreter
open scoped Fin.CommRing
noncomputable section

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {A k : Type} [Codec A] [_root_.Field k] {S : BlockSchedule k} (B : S.Templates)
local notation "D" => 2^S.portExponent
local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)

/-- On both successful and rejected refresh calls, the tape program agrees with the
native traversal's emitted list, including its test of the two diagonal ties. -/
theorem refresh_role {hist : ℕ} (order : B.Entry ≃ Fin hist) (read : A × Bits.Word → Bits.Word) (hr : Poly read) :
    ∃ run : Query A → Option (List Tally), Poly run ∧ ∀ {w g : ℕ} (ctx : A) (L : Layout) (i n : ℕ)
      (X : State S.portExponent (S.portExponent+g))
      (choice : DyadicRefreshChoice (a₀:=S.degreeExponent 0) (g:=g) X S.graph hE hC B.refresh)
      (p : (X.Base × BitWord g) × Fin (2^S.portExponent)) (old : X.network.Half (oldSite X p))
      (new : (dyadicRefreshNext X S.graph hE hC B.refresh S.port_order S.degree_bounds.2 choice).network.Half
        (promotedSites p)) (C : LevelRecipe.Context w) (cap : ℕ),
      let Y := dyadicRefreshNext X S.graph hE hC B.refresh S.port_order S.degree_bounds.2 choice
      let bs := packed X (oldSite X p) old
      let cs := packed Y (promotedSites p) new
      (∀ j : BurstRAM.Word w, read (ctx,wordBits j) = wordBits (C.memory j.val)) →
      RefreshPayloadHistory.Data B L i n X choice C.memory →
      C.state.val = levelStart L i → (C.pub 2).val = levelStart L (i+1) →
      (C.pub 0).val = (sites X.baseIndex (bitWordFinEquiv g) p).val → 2^g < 2^w →
      D < 2^w → X.maxWireWidth ≤ cap → Y.maxWireWidth ≤ cap → cap < 2^w →
      bs.length ≤ 2^w → cs.length ≤ 2^w →
      run (encode ctx C bs cs cap) = (TraversalPlan.emitted B order X choice p old new).map
        (List.map (tally ∘ Fin.val)) := by
  choose eval ep exec using compile_expr read hr
  let number (e : (parameterData B.refresh).Entry) := (order (.inr e)).val
  obtain ⟨lookup,cost,correct⟩ := refresh_entry B read hr number
  refine ⟨fun x => bif guard eval B x then lookup x else none,
    Poly.choose (guard_poly eval ep B) cost (Code.Poly.const none),?_⟩
  intro w g ctx L i n X choice p old new C cap Y bs cs rd stored state succ site lanes degree ow nw fit ob nb
  let x := encode ctx C bs cs cap
  let F := blockSupplyWidths (splitSlots X) (bitWordFinEquiv S.portExponent) (splitWidths X) S.graph hE hC B.refresh choice
  let U := packedIncidence L w i (X.positions*D)
  let V := packedIncidence L w (i+1) (Y.positions*2^(S.degreeExponent 0))
  let s := RefreshBlockPlan.shape B
  have args := describes s X p S.graph.toSlotGraph S.port_order S.degree_bounds.2 F U V C stored.geometry
    state succ site lanes
  have test := diagonal_test X p S.graph.toSlotGraph S.port_order S.degree_bounds.2 F old new
    (input s) C U V _ _ _ args stored.old.actual stored.new.actual stored.stored.segments degree eval x
    (fun e => exec e ctx C bs cs cap rd) rfl ob nb (by simpa only [x,encode,tally_length] using ow) (ow.trans_lt fit)
  let val : ℤ := portDiagonal (oldPortMatching (splitSlots X) (bitWordFinEquiv S.portExponent))
    (groupedWidths (bitWordFinEquiv S.portExponent) (splitWidths X)) p.1 p.2 (oldHalf X p old)
    (segments X p S.graph.toSlotGraph S.port_order S.degree_bounds.2 F new)
  have diag : guard eval B x = decide (val = (1:ℤ)) := test
  have found := correct ctx L i n X choice p old new C cap rd stored state succ site lanes degree ow nw fit ob nb
  change (bif guard eval B x then lookup x else none) = _
  rw [diag]
  unfold TraversalPlan.emitted
  by_cases good : val = (1:ℤ)
  · rw [decide_eq_true good,Bool.cond_true,ite_eq_left good]
    exact found.trans (by simp only [Option.map_map,List.map_map,Function.comp_def,number]; rfl)
  · rw [decide_eq_false good,Bool.cond_false,ite_eq_right good,Option.map_none]

end
end OAI.Computability.MultitapeWeakETH.RefreshOperands
end

section
-- module Solutions.OAIQ684.VPVNP_CompressorRefreshHookRetained
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Selected refresh data in the physical DFS memory

The calendar history identifies the producing refresh by its chronological index.
The terminal prefix writes outside its retained cells. Its vertex-entry headers
locate the old graph and the row base used by the child decoder.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.RefreshHookRetained

open BurstRAM Compression Compression.Refresh DescriptorSpace PairSimulation
open LocalHistory TraversalRows TraversalRoles NodeArguments
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
variable (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f)
variable {w g : ℕ} (workspace : BurstRAM.Word w) (positions blocks n : ℕ)
variable (X : State S.portExponent (S.portExponent + g))
variable (choice : DyadicRefreshChoice (a₀ := S.degreeExponent 0) (g := g) X S.graph
  (Nat.two_pow_pos _) (And.left (S.port_bound.connected_and_pos S.port_order)) B.refresh)
local notation "L" => BlockProgram.layout B workspace.val positions blocks
local notation "payload" => CompiledResident.payload B f hf workspace positions blocks n

/-- Recover the selected branch's source fields at its occurrence in the calendar. -/
theorem ofPast {past : List (SelectedLevel B f hf)} {m : Memory w}
    (retained : SelectedPayloadHistory.Past B f hf L payload past m) (i : Fin past.length)
    (bits : List Bool) (selected : past[i] =
      RefreshPlacement.selectedLevel (g := g) B f hf X choice bits) :
    LevelData B workspace positions blocks n X choice i.val m := by
  have data := CompiledResident.read (B := B) (f := f) (hf := hf) (workspace := workspace)
    (positions := positions) (blocks := blocks) (n := n) retained i
  apply (CompiledResident.refresh_payload (g := g) B f hf workspace positions blocks n i.val
    X choice bits m).mp
  exact Eq.mp (congrArg (fun v : SelectedLevel B f hf => payload i.val v m) selected) data

end CompressorRecords.RefreshHookRetained

end

end VPVNP
end Computability
end OAI
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryRefresh
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The refresh role at any selected occurrence in the actual chronological log -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP Compression Compression.Refresh Compression.DegreeRefresh BurstRAM
open CompressorRecords DescriptorSpace PairSimulation LocalHistory NodeArguments DyadicBudget
open PortRefresh NewSlots RefreshMapOperands StackInterpreter TraversalRows TraversalRoles
open scoped Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)

private theorem ordinals_fit {w a g : ℕ} (X : State a (a+g)) (p : (X.Base × BitWord g) × Fin (2^a))
    (degree : 1 < 2^a) (fit : Fintype.card X.Base*2^a*2^g*2^a ≤ 2^w) :
    2^g < 2^w ∧ (NewSlots.sites X.baseIndex (bitWordFinEquiv g) p).val < 2^w := by
  let u := Fintype.card X.Base*2^a*2^g
  have : Nonempty X.Base := ⟨p.1.1⟩
  have pos := Fintype.card_pos (α:=X.Base)
  have block : 0 < Fintype.card X.Base*2^a := Nat.mul_pos pos (Nat.two_pow_pos _)
  have up : 2^g ≤ u := Nat.le_mul_of_pos_left _ block
  have grow : u < u*2^a := by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left degree (Nat.mul_pos block (Nat.two_pow_pos _))
  exact ⟨up.trans_lt (grow.trans_le fit), (NewSlots.sites X.baseIndex (bitWordFinEquiv g) p).isLt.trans (grow.trans_le fit)⟩

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem history_refresh {hist : ℕ} (order : B.Entry ≃ Fin hist) (f : B.Entry → R) (hf : B.IsSolution f) :
    ∃ run : RefreshQuery → Option (List Tally), Poly run ∧ ∀ volume : Tally,
      let s := index (4*stepSize B) volume.length
      let n := scale B s
      let w := CursorBounds.wordBits 1 n
      let u := stepSize B*s
      let X := source B s
      let initial : TaggedLayer := ⟨leafLayer (siteOrder X),.cursor⟩
      let L := gridLayout B volume
      let base := entryMemory B (3*u) u n s w
      let E := B.execute f hf s (lanes_fit B s) X
      1 ≤ s → slotDegree S ≤ s → ∀ (z : E.Choices) (log : CallProgram.Stores w),
        let past := executeLevels B f hf s (lanes_fit B s) X z
        let m := memory base log
        CompiledResident.resident B f hf 0 X.positions s n initial
          (Frame.data (k:=8) (BlockHeaderRun.header w L 0+6) base) past (E.finalState z) m →
        ∀ (i : Fin past.length) {g : ℕ} (Z : State S.portExponent (S.portExponent+g))
          (c : DyadicRefreshChoice (a₀:=S.degreeExponent 0) (g:=g) Z S.graph hE hC B.refresh)
          (selector : List Bool), (past[i.val]'i.isLt) = RefreshPlacement.selectedLevel B f hf Z c selector →
          ∀ (p : (Z.Base × BitWord g) × Fin (2^S.portExponent)) (old : Z.network.Half (oldSite Z p))
            (new : (dyadicRefreshNext Z S.graph hE hC B.refresh S.port_order S.degree_bounds.2 c).network.Half (promotedSites p)),
            let Y := dyadicRefreshNext Z S.graph hE hC B.refresh S.port_order S.degree_bounds.2 c
            let site := (NewSlots.sites Z.baseIndex (bitWordFinEquiv g) p).val
            run ((((volume,writes log),tally i.val),tally site),packed Z (oldSite Z p) old,packed Y (promotedSites p) new) =
              (TraversalPlan.emitted B order Z c p old new).map (List.map (tally ∘ Fin.val)) := by
  obtain ⟨read,hr,spec⟩ := descriptor_memory_program B
  let rd (q : LogQuery × Bits.Word) := read ((q.1.1,q.2),q.1.2)
  have rp : Poly rd := (((Easy.fst.compose Easy.fst).pair Easy.snd).pair (Easy.fst.compose Easy.snd)).poly.compose hr
  obtain ⟨run,cost,exec⟩ := RefreshOperands.refresh_role B order rd rp
  refine ⟨fun x => run (refreshQuery B x),(refreshQuery_poly B).compose cost,?_⟩
  intro volume s n w u X initial L base E hs hd z log past m resident i g Z c selector occurrence p old new Y site
  let v := past[i.val]'i.isLt
  have member : v ∈ executeLevels B f hf s (lanes_fit B s) X z := List.getElem_mem i.isLt
  have oldBound := (history_size hs z v member).2
  have newBound := (history_output_size hs z v member).2
  have oldDeg := v.oldDegree_le.trans (hd.trans (scale_ge B s))
  have newDeg := v.outputDegree_le.trans (hd.trans (scale_ge B s))
  change v = RefreshPlacement.selectedLevel B f hf Z c selector at occurrence
  rw [occurrence] at oldBound newBound oldDeg newDeg
  have stored := RefreshHookRetained.ofPast B f hf (0 : BurstRAM.Word w) X.positions s n Z c resident.2 i selector occurrence
  let ctx : LogQuery := (tally s,writes log)
  let C := refreshContext L i.val site m
  have sizes := ordinals_fit Z p S.port_order stored.sources.fits
  have natFit : n < 2^w := resident.1.2.1.startup.length ▸ (m (levelStart L 0+29)).isLt
  have prev : levelStart L i.val < 2^w := lt_of_le_of_lt (Nat.le_add_right ..) stored.sources.geometry.oldRoom
  have next : levelStart L (i.val+1) < 2^w := lt_of_le_of_lt (Nat.le_add_right ..) stored.sources.geometry.newRoom
  change run (refreshQuery B _) = _
  rw [refreshQuery_eq B volume i.val site _ _ log m]
  exact exec ctx L i.val n Z c p old new C n (spec s log) stored.sources
    (Nat.mod_eq_of_lt prev) (Nat.mod_eq_of_lt next) (Nat.mod_eq_of_lt sizes.2) sizes.1
    (oldDeg.trans_lt natFit) oldBound newBound natFit
    (packet_fits Z _ old oldDeg oldBound).le (packet_fits Y _ new newDeg newBound).le

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

section
-- module Solutions.OAIQ684.MultitapeWeakETH_HistoryKernels
attribute [-instance] _root_.OAI.Computability.MultitapeWeakETH.WitnessWalk.instDecidableSafeReply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform kernel dispatch on an entire retained branch -/

namespace OAI.Computability.MultitapeWeakETH.NativeGrid

open IntegerMultiplication Code VPVNP BurstRAM Compression Compression.ShrinkMotif Compression.DegreeRefresh
open Compression.Refresh CompressorRecords NetworkKernel PairSimulation LocalHistory NodeArguments TraversalRows
open PortRefresh RefreshMapOperands ShrinkBlockInputs ShrinkMap DyadicBudget
open scoped Classical Fin.CommRing
noncomputable section

variable {k R : Type} [_root_.Field k] [CommRing R] {S : BlockSchedule k} (B : S.Templates)
  {hist : ℕ} (order : B.Entry ≃ Fin hist) (f : B.Entry → R) (hf : B.IsSolution f)

attribute [local irreducible] BlockProgram.script BlockProgram.layout source scale entryMemory executeLevels

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

local notation "hE" => Nat.two_pow_pos S.expanderExponent
local notation "hC" => And.left (S.port_bound.connected_and_pos S.port_order)

private theorem refreshing :
    ∃ run : RefreshQuery → Option (List Tally), Poly run ∧ ∀ (H : ResidentHistory B f hf),
      max 1 (slotDegree S) ≤ gridIndex B H.volume →
      ∀ (j : Fin H.passes.length) {g : ℕ} (X : State S.portExponent (S.portExponent+g))
        (c : DyadicRefreshChoice (a₀:=S.degreeExponent 0) X S.graph hE hC B.refresh) (tape : List Bool),
        H.passes[j.val] = RefreshPlacement.selectedLevel B f hf X c tape →
        LevelKernelSpec order f hf (RefreshPlacement.selectedLevel B f hf X c tape) (gridWidth B H.volume)
          (H.point j.val) (refreshKernel run) := by
  obtain ⟨run,cost,h⟩ := history_refresh B order f hf
  refine ⟨run,cost,?_⟩
  intro H room j g X c tape chosen
  apply refresh_level_spec
  exact h H.volume ((le_max_left ..).trans room) ((le_max_right ..).trans room) H.path H.log H.stored j X c tape chosen

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
/-- Finite schedule thresholds are uniform in the history, site, private stream
and level index. Every physical dispatch returns the scheduled word and exponents. -/
theorem history_kernels_oai :
    ∃ (sh : Fin S.steps → Kernel) (refresh : RefreshQuery → Option (List Tally)),
      (∀ i, Poly (sh i)) ∧ Poly refresh ∧ ∃ N : ℕ, ∀ H : ResidentHistory B f hf, N ≤ gridIndex B H.volume →
      ∀ j : Fin H.passes.length, LevelKernelSpec order f hf H.passes[j.val] (gridWidth B H.volume) (H.point j.val)
        (fun q => dispatch sh (refreshKernel refresh) (tally j.val,q)) := by
  choose sh hp stageN good using shrinking B order f hf
  obtain ⟨refresh,rp,fresh⟩ := refreshing B order f hf
  let bound := Finset.univ.sup stageN
  refine ⟨sh,refresh,hp,rp,max (max 1 (slotDegree S)) bound,?_⟩
  intro H large j
  let V := H.passes[j.val]
  let active (v : SelectedLevel B f hf) : Kernel :=
    if h : v.origin.ordinal < S.steps then sh ⟨_,h⟩ else refreshKernel refresh
  have eqn : (fun q => dispatch sh (refreshKernel refresh) (tally j.val,q)) = active V := by
    funext q
    have eval := dispatch_origin B f hf _ (lanes_fit B _) _ H.path sh (refreshKernel refresh) j q
    change _ = (if h : V.origin.ordinal < S.steps then sh ⟨_,h⟩ q else refreshKernel refresh q) at eval
    by_cases h : V.origin.ordinal < S.steps <;> simpa only [active,h,↓reduceDIte] using eval
  rw [eqn]
  suffices every : ∀ v : SelectedLevel B f hf, V = v →
      LevelKernelSpec order f hf v (gridWidth B H.volume) (H.point j.val) (active v) from every V rfl
  rintro ⟨a,g,b,n,X,pass,origin,term,tape⟩ occurrence
  cases origin with
  | shrink i length X =>
    subst g
    have fits : stageN i ≤ bound := Finset.le_sup (f:=stageN) (Finset.mem_univ i)
    have atSite := good i H (fits.trans ((le_max_right ..).trans large)) j X term tape occurrence
    change LevelKernelSpec order f hf (shrinkLevel B f hf i X term tape) _ _
      (if h : i.val < S.steps then sh ⟨i.val,h⟩ else refreshKernel refresh)
    simpa only [i.isLt,↓reduceDIte] using atSite
  | refresh X =>
    have atSite := fresh H ((le_max_left ..).trans large) j X term tape occurrence
    change LevelKernelSpec order f hf (RefreshPlacement.selectedLevel B f hf X term tape) _ _
      (if h : S.steps < S.steps then sh ⟨S.steps,h⟩ else refreshKernel refresh)
    simpa only [lt_irrefl,↓reduceDIte] using atSite

end
end OAI.Computability.MultitapeWeakETH.NativeGrid
end

theorem solution : type_of% @OAI.Computability.MultitapeWeakETH.NativeGrid.history_kernels_oai := @OAI.Computability.MultitapeWeakETH.NativeGrid.history_kernels_oai
