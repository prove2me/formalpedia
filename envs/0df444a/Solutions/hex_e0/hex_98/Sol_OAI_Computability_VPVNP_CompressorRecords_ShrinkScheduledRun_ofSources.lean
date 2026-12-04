-- Prove2me | solution 1 for OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledRun.ofSources
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T23:15:34.412066+00:00
-- url     : https://prove2.me/submissions/a589313a-62bf-49d3-89ce-2b173046558d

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
import Definitions.hex_bd.hex_93.Def_OAIQ684E021
import Definitions.hex_3b.hex_e9.Def_OAIQ684E026
import Theorems.hex_b0.hex_65.Thm_OAI_Computability_VPVNP_CompressorRecords_BlockProgram_directory_rows
import Theorems.hex_0e.hex_b7.Thm_OAI_Computability_VPVNP_CompressorRecords_CanonicalWorker_shrink_tapes
import Theorems.hex_49.hex_af.Thm_OAI_Computability_VPVNP_CompressorRecords_DetailedResident_transfer
import Theorems.hex_a4.hex_ad.Thm_OAI_Computability_VPVNP_CompressorRecords_PassTimeline_Located_finish_le_calendar
import Theorems.hex_92.hex_49.Thm_OAI_Computability_VPVNP_CompressorRecords_ScheduledTrace_PassRun_ofPacketGroups
import Theorems.hex_91.hex_16.Thm_OAI_Computability_VPVNP_CompressorRecords_ScheduledTrace_rawRate_le
import Theorems.hex_fb.hex_9e.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkCurrentBranch_sourceWorker
import Theorems.hex_e0.hex_51.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkScheduledFinish_Finish_advance
import Theorems.hex_83.hex_f0.Thm_OAI_Computability_VPVNP_CompressorRecords_ShrinkScheduledRun_Result_rate_shared

section
-- module Solutions.OAIQ684.VPVNP_CompressorShrinkPassSegments
attribute [-instance] _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.labelFintype _root_.OAI.Algorithms.SubexponentialSAT.FixedParameters.variableFintype _root_.OAI.Algorithms.SubexponentialSAT.StructuredProgram.siteFintype _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Algorithms.SubexponentialSAT.ExecCNF.not_true_iff _root_.OAI.Algorithms.SubexponentialSAT.ExecCNFRecords.update_stack _root_.OAI.Algorithms.SubexponentialSAT.ProgramLinking.extend_id _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_four_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_sixteen_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparseBudgetProgram.bits_three_length _root_.OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.DisjointReuse.SparsePriorityProgram.Selector.update_high_apply_low _root_.OAI.Computability.MultitapeWeakETH.PackedSwitches.lane_addressAt _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.active_result _root_.OAI.Computability.VPVNP.PairSimulation.TerminalPrefix.Worker.close_result
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A physical shrinking pass on the concrete resident graph

The default term supplies the common deterministic prefix and its actual
post-gather input. Each selected term supplies its own source packet and
suffix, which publish the chosen preimage history and successor incidence
columns. The source and live executions have the same selected state.
-/

namespace OAI
namespace Computability
namespace VPVNP

noncomputable section

namespace CompressorRecords.ShrinkScheduledRun

open BurstRAM Compression ShrinkBlockInputs BlockPlanner DescriptorSpace
open SourceOnline SourceTransport
open PairSimulation.LocalHistory PairSimulation.TraversalRows PairSimulation.TraversalRoles
open ShrinkOutput ScheduledTrace PassTimeline Schedule
open scoped Fin.CommRing

variable {k R : Type*} [_root_.Field k] [CommRing R] {S : BlockSchedule k}
  (B : S.Templates) (f : B.Entry → R) (hf : B.IsSolution f) (i : Fin S.steps)
  {g w : ℕ} (X : GreedyArena.ShrinkingState (a i) g) (pub : Fin 11 → Word w)
  (positions blocks round n : ℕ) (live : round < blocks) (initial : TaggedLayer)
  (initialFrame : Fin 8 → Word w)
  (fuel cap small refreshRate : ℕ) (past : List (SelectedLevel B f hf)) (m : Memory w)
  (encode : SelectedScore.Selection B X → List Bool)
set_option quotPrecheck false
local notation "base" => pub 2
local notation "layout" => BlockProgram.layout B (Fin.val (pub 2)) positions blocks
local notation "script" => BlockProgram.script B
local notation "loc" => (⟨round, .shrink i⟩ : Located S.steps)
local notation "o" => (PassOrigin.shrink i rfl X : PassOrigin B f hf (B.shrinkPassAt f hf i rfl X))
local notation "src" => old B i (Fin.val (pub 2)) positions blocks round live
local notation "dst" => next B i (Fin.val (pub 2)) positions blocks round live
local notation "inc" => packedIncidence layout w src (DemandRAM.oldCount X)
local notation "begin" => tableBase layout src (0 : Fin 6)
local notation "total" => directoryRows layout
local notation "resident" =>
  CompiledResident.resident B f hf (pub 2) positions blocks n initial initialFrame
local notation "rawRate" => commonRawRate (fixedRate B) refreshRate
local notation "rate" => nativePassRate (BlockProgram.script B) rawRate * positions
local notation "Choice" => SelectedScore.Selection B X
local notation "pkt" => SourceOnline.Packet script w

private theorem slot_count_le {c h : ℕ} {Y : State c h} (bound : Y.positions ≤ positions)
    (degree : 2 ^ c ≤ slotDegree S) :
    IncidenceDirectory.slotCount Y ≤
      slotCapacity (BlockProgram.layout B (Fin.val (pub 2)) positions blocks) := by
  have eqn : Y.positions = Fintype.card Y.Base * 2 ^ h := by
    simp [State.positions, BitWord]
  change Fintype.card Y.Base * 2 ^ h * 2 ^ c ≤ positions * slotDegree S
  rw [← eqn]
  exact Nat.mul_le_mul bound degree

private theorem block_degree (j : Fin (S.steps + 1)) : 2 ^ S.degreeExponent j ≤ slotDegree S :=
  (Finset.le_sup (f := fun x : Fin (S.steps + 1) => 2 ^ S.degreeExponent x)
    (Finset.mem_univ j)).trans (le_max_right ..)

set_option maxHeartbeats 2400000 in
-- Checking the dependent source windows and both resident memories exceeds the default budget.
set_option maxRecDepth 5000 in
/-- The real selected packet groups, fixed inner clocks and word geometry
construct the shrinking case of the scheduled execution. -/
theorem ofSources_oai
    (common : ShrinkCurrentBranch.Common B f hf i X base positions blocks src dst m fuel)
    (fits : ShrinkBranch.PrefixFits B X inc begin (10 : Word w) fuel)
    (index : past.length = (src).val) (size : X.positions ≤ positions)
    (room : endAddress layout < 2 ^ w)
    (width : SelectedTermWorker.fitConstant B + 4 * Nat.clog 2 (X.maxWireWidth + 1) ≤ w)
    (clock : small ≤ cap) (large : Online.Run.ControlBounds (script).plan cap (w := w))
    (little : Online.Run.ControlBounds (script).plan small (w := w))
    (ready : ScheduledTrace.Boundary resident pub (levelWords layout : Word w) total
      ((loc).first B) past X m)
    (pre : Choice → List pkt) (marker : Choice → pkt)
    (geom p₅ p₆ p₇ p₈ ms tail : Choice → List pkt) (tables : Choice → TablesRun w)
    (result : ∀ s, Result B i positions blocks round live f hf X base m fuel small common s
      (encode s) (pre s) (marker s) (geom s) (p₅ s) (p₆ s) (p₇ s) (p₈ s) (ms s) (tail s)
      (tables s)) :
    Nonempty (ScheduledTrace.PassRun resident pub (levelWords layout : Word w) total cap small rate
      loc o encode past m) := by
  classical
  let posts (s : SelectedScore.Selection B X) :=
    geom s ++ ((((p₅ s ++ p₆ s) ++ p₇ s) ++ p₈ s) ++ tail s)
  let ord := ShrinkForward.first B i round
  have hd := (result (defaultSelection o)).geometry
  have hpre : (pre (defaultSelection o)).length = 21 := hd.prefixLength
  have ordEq : (loc).first B = ord := rfl
  have preEq : post m (pre (defaultSelection o)) = common.pre.beforeTerm := hd.prefixPost
  -- Every fact about a generic selection is read under this one binder: the kernel's check that
  -- `common.pre` fits the geometry of a variable selection is slow, and it is cached per binder.
  have key : ∀ s : SelectedScore.Selection B X,
      SourceOnline.Group script layout (pub 2) small ((loc).first B + (pre (defaultSelection o)).length) total
        (SourceOnline.post m (pre (defaultSelection o))) [marker s] ∧
      SourceOnline.Group script layout (pub 2) small ((loc).first B + (pre (defaultSelection o)).length + 1) total
        (marker s).output (posts s) ∧
      (marker s).stage.choices = List.ofFn (workerTapes o w s) ∧
      (∀ e ∈ posts s, e.stage.choices = List.replicate e.stage.choices.length []) ∧
      resident (past ++ [ScheduledTrace.level o encode s]) ((B.shrinkPassAt f hf i rfl X).next s)
        (SourceOnline.post (marker s).output (posts s)) ∧
      (loc).first B + (pre (defaultSelection o)).length + 1 + (posts s).length = (loc).finish B := by
    intro s
    have r := result s
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ordEq, hpre, preEq]
      dsimp only [ord, ShrinkForward.first]
      exact r.geometry.selected
    · rw [ordEq, hpre]
      exact r.suffix
    · exact r.geometry.selectChoices.trans
        (congrArg List.ofFn (CanonicalWorker.shrink_tapes B f hf i X s w))
    · exact fun q hq => List.eq_replicate_length.mpr (r.quiet q hq)
    · dsimp only [posts]
      rw [r.final]
      have ix' : past.length = (src).val := index
      exact r.finish.advance (Classical.choice (common.selected s)) live size room src dst
        rfl rfl ix' ready.stored (common.header s (encode s)) r.geometry.frame
    · have e := r.suffixLength
      change 22 + (posts s).length = (BlockProgram.shrink B i).length at e
      rw [hpre]
      change _ = (loc).first B + (BlockProgram.shrink B i).length
      omega
  have endFits : (loc).finish B ≤ total := by
    rw [BlockProgram.directory_rows]
    exact (loc).finish_le_calendar B live
  have preFits : (loc).first B + (pre (defaultSelection o)).length < total := by have e := (key (defaultSelection o)).2.2.2.2.2; omega
  let worker := ShrinkCurrentBranch.workerInput B f hf i X inc begin fuel common.pre fits
  have floor : levelStart layout 0 ≤ begin := by
    have lower := levelStart_mono layout (Nat.zero_le (src).val)
    unfold tableBase arrayBase incidenceStart; omega
  have matchMarker : marker (defaultSelection o) = ShrinkTermOnline.packet B i X inc begin (defaultSelection o) fuel .select
      common.pre.beforeTerm (marker (defaultSelection o)).reports := by
    have inputEq : (marker (defaultSelection o)).input = common.pre.beforeTerm := hd.selectInput
    rw [← inputEq]
    simp only [ShrinkTermOnline.packet, ← hd.selectStage]
  have physical : ScheduledTrace.SelectorSite.SourceWorker worker layout (marker (defaultSelection o)) := by
    rw [matchMarker]
    exact ShrinkCurrentBranch.sourceWorker B f hf i X inc begin fuel common.pre fits layout (defaultSelection o)
      (marker (defaultSelection o)).reports floor width
  refine ScheduledTrace.PassRun.ofPacketGroups (B := B) (f := f) (hf := hf)
    (p := B.shrinkPassAt f hf i rfl X)
    («o» := o) («resident» := resident) («loc» := loc) (L := layout) (pub := pub)
    (past := past) (m := m) (raw := m)
    (encode := encode) (cap := cap) (small := small) («total» := total) («rate» := rate)
    (pre (defaultSelection o)) marker posts hd.prefixGroup
    (fun s => (key s).1) (fun s => (key s).2.1) (fun q hq => List.eq_replicate_length.mpr (hd.prefixEmpty q hq))
    (fun s => (key s).2.2.2.1)
    (fun s => (key s).2.2.1)
    clock large little rfl rfl
    (lt_of_le_of_lt (levelStart_mono layout (Nat.zero_le (layout).levels)) room)
    preFits endFits (fun s => (key s).2.2.2.2.2) le_rfl (fun _ _ => rfl) ready worker
    physical
    (fun s => (key s).2.2.2.2.1) (fun s u v agree stored => ?_) (fun s => ?_)
  · have ix : (past ++ [ScheduledTrace.level o encode s]).length < (layout).levels := by
      simp only [List.length_append, List.length_singleton, index]
      exact (dst).isLt
    have outSize := ((o).next_positions_le s).trans size
    exact DetailedResident.transfer stored ix room (by change 14 ≤ 54; decide)
      (slot_count_le (B := B) (pub := pub) (positions := positions) (blocks := blocks)
        outSize (block_degree i.succ)) agree
  · have ch := Result.rate_shared (B := B) (common := common) (sel := s) (other := defaultSelection o)
      (result s) (result (defaultSelection o))
    have coef := rawRate_le (PassTimeline.Pass.shrink i) (fixedRate B) refreshRate
    have larger : rawRate ≤ nativePassRate script rawRate := by
      unfold nativePassRate
      have pos : 0 < arity (script).catalog + 3 := Nat.zero_lt_succ _
      exact (Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right ..)
    exact ch.trans ((Nat.mul_comm X.positions (fixedRate B i)).le.trans
      (Nat.mul_le_mul (coef.trans larger) size))

end CompressorRecords.ShrinkScheduledRun

end

end VPVNP
end Computability
end OAI
end

theorem solution.{u_1, u_2} : type_of% @OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledRun.ofSources_oai.{u_1, u_2} := @OAI.Computability.VPVNP.CompressorRecords.ShrinkScheduledRun.ofSources_oai.{u_1, u_2}
