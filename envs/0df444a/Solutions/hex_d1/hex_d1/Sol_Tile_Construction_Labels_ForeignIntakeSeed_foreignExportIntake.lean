-- Prove2me | solution 1 for Tile.Construction.Labels.ForeignIntakeSeed.foreignExportIntake
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:51:58.050326+00:00
-- url     : https://prove2.me/submissions/80b06e74-d8e7-44f8-8a5b-6673ce545271

import Definitions.hex_f9.hex_8e.Def_Tile_Construction_Passes_Lift_TdnTailTraceGeometry
import Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
import Definitions.hex_bf.hex_b6.Def_Tile_Construction_Probe_TailScheduleBounds
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Theorems.hex_73.hex_a5.Thm_Tile_Construction_Seed_Intake_q6_geom
import Definitions.hex_7d.hex_d4.Def_Tile_Construction_Probe_Instance
import Definitions.hex_44.hex_d8.Def_Tile_Construction_Probe_TailSim
import Theorems.hex_0c.hex_b0.Thm_Tile_Construction_Intake_ReceiverCube_q6Piece_bounds
import Theorems.hex_f0.hex_f4.Thm_Tile_Construction_Native_WritersFull_q6_not_cross
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_45.hex_cf.Thm_Tile_Construction_Labels_ForeignIntakeDisjoint_foreign_lane_window
import Theorems.hex_42.hex_50.Thm_Tile_Construction_Intake_ReceiverCube_receiverCube
import Theorems.hex_84.hex_64.Thm_Tile_Construction_Probe_TailSchedule_completeScheduleS_positions
import Theorems.hex_58.hex_e3.Thm_Tile_Construction_Passes_Out_OutgoingEnvelope_registrationEnvelope_of_roots
import Theorems.hex_cb.hex_47.Thm_Tile_Construction_Labels_ForeignIntakeSeed_foreign_q6_miss
import Theorems.hex_e6.hex_10.Thm_Tile_Construction_Labels_ForeignIntakeDisjoint_foreign_chain_miss
import Mathlib.Tactic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Data.List.Zip
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Init.Data.Fin.Basic
import Init.Data.List.OfFn
import Init.Classical
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.FinRange
import Init.Data.List.Perm
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Result
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Init.Data.List.BasicAux
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Util
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Notation
import Mathlib.Order.SetNotation
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.System.IO
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Option.NAry
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Lex
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Option.Lemmas
import Init.Data.Nat.ToString
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Nth

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Geometry.Segments
section

set_option autoImplicit false

namespace Tile.Geometry.Segments

/-- Source interpolation stays in the endpoint box, even before imposing the
axis-alignment invariant on the source waypoints. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q := by
  dsimp only [axisSegment] at hq
  by_cases hx : (b.1 - a.1 != 0) = true
  · simp only [hx, ite_true, ite_false] at hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    have hi := List.mem_range.mp hi
    have h := signedStep_bounds a.1 (b.1 - a.1) i hi
    have hab : a.1 + (b.1 - a.1) = b.1 := by omega
    rw [hab] at h
    change InBox a b _
    exact ⟨h.1, h.2.1, min_le_left _ _, le_max_left _ _,
      min_le_left _ _, le_max_left _ _⟩
  · simp only [hx, ite_false] at hq
    by_cases hy : (b.2.1 - a.2.1 != 0) = true
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.1 (b.2.1 - a.2.1) i hi
      have hab : a.2.1 + (b.2.1 - a.2.1) = b.2.1 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, h.1, h.2.1,
        min_le_left _ _, le_max_left _ _⟩
    · simp only [hy, ite_true, ite_false] at hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      have h := signedStep_bounds a.2.2 (b.2.2 - a.2.2) i hi
      have hab : a.2.2 + (b.2.2 - a.2.2) = b.2.2 := by omega
      rw [hab] at h
      change InBox a b _
      exact ⟨min_le_left _ _, le_max_left _ _, min_le_left _ _,
        le_max_left _ _, h.1, h.2.1⟩

end Tile.Geometry.Segments



end

-- source: Tile.Construction.Passes.Tdn.KCells
section

set_option autoImplicit false

open Tile.Geometry

namespace Tile.Construction.Passes.Tdn.TDNPieceGenerated

end Tile.Construction.Passes.Tdn.TDNPieceGenerated

namespace Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell)

open Tile.Construction.Passes.Tdn.TDNKGenerated

open Tile.Geometry.Segments (polyline polyFrom pieceBoxes Covers covers_polyline InReg BoxIn InBox region_of_covers PointOff axisSegment)

namespace Corners

end Corners

end Tile.Construction.Passes.Tdn.KTables

namespace Tile.Construction.Passes.Tdn.KPass

open Tile.Construction.Passes.Tdn.TDNPieceGenerated (Cell cellPos)

open Tile.Construction.Passes.Tdn.KTables (stationCells prefixCells segCells headCells)

theorem pos_ext {p q : Position 3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) :
    p = q := by
  funext a; fin_cases a <;> assumption

end Tile.Construction.Passes.Tdn.KPass



end

-- source: Tile.Construction.Probe.Word
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Word

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym)

theorem decr_length : ∀ (c : Bool) (ds : List Bool), (decr c ds).1.length = ds.length := by
  intro c ds
  induction ds generalizing c with
  | nil => rfl
  | cons v ds ih => simp [decr, ih]

theorem rowWord_length (ds : List Bool) : ∀ k, (rowWord ds k).length = ds.length := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [rowWord, decr_length, ih]

/-- Every generation keeps the initial probe word's station count. -/
@[simp] theorem probeRow_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 19 + 6 * ds.length := by
  simp only [probeWord_length, rowWord_length]

end Tile.Construction.Probe.Word



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

namespace Move

@[simp] theorem toPlacement_position (S : System d Label)
    (move : PhysicalMove (d := d) (Label := Label)) :
    (toPlacement S move).position = move.1 := rfl

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Prefix.ProbeTailCellSim
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailCellSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver Tile.Construction.Passes.Declared

variable {d : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B]

namespace DriverCellSim

variable {N : Driver d A} {S : Driver d B} (C : DriverCellSim N S)

include C

/-- Station origins agree (equal pitch). -/
theorem origin_eq (k : ℕ) : S.origin k = N.origin k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Driver.origin_succ, Driver.origin_succ, ih, C.shift]

/-- The cells of a placed station agree. -/
theorem placed_pos (q : N.State) (b : Bool) (k : ℕ) :
    (S.placed (C.state q) b k).map Prod.fst = (N.placed q b k).map Prod.fst := by
  have h := C.template_pos q b
  simp only [Driver.placed, List.map_map, Function.comp_def, translateMove] at h ⊢
  rw [C.origin_eq k]
  have h' := congrArg (List.map (Position.translate (N.origin k))) h
  simpa only [List.map_map, Function.comp_def] using h'

/-- **The pass schedules have the same positions**, station by station. -/
theorem passSchedule_positions (SS : System d B) (SN : System d A) (q : N.State)
    (w : List Bool) :
    (S.passSchedule SS (C.state q) w).map (·.position) =
      (N.passSchedule SN q w).map (·.position) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
      rw [Driver.passSchedule_cons, Driver.passSchedule_cons, List.map_append,
        List.map_append, ← C.step q b, ih (N.step q b)]
      congr 1
      have h := C.placed_pos q b w.length
      simpa only [Driver.stationSchedule, List.map_map, Function.comp_def,
        Move.toPlacement_position] using h

end DriverCellSim

end Tile.Construction.Prefix.ProbeTailCellSim



end

-- source: Tile.Construction.Chain.RetentionHome
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `c = 34h + 340`. -/
theorem scale_eq (n : ℕ) : (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 34 * hz n + 340 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold hz
  rw [hc]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome



end

-- source: Tile.Construction.Chain.RetentionCommit
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `c = 2H`. -/
theorem scale_eq_two_half (n : ℕ) :
    (Tile.Construction.Model.Scale.scaleR5 n : ℤ) = 2 *
        Tile.Construction.Model.Repr.halfScale n := by
  rw [scale_eq, halfScale_eq]; ring

end Tile.Construction.Chain.RetentionCommit



end

-- source: Tile.Construction.Prefix.PathGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.NativeReturn (Pt)

open Tile.Construction.Prefix.Guide (axisSegment polyline)

/-- Source interpolation stays in the endpoint box. -/
theorem axisSegment_inBox (a b q : Pt) (hq : q ∈ axisSegment a b) : InBox a b q :=
  Tile.Geometry.Segments.axisSegment_inBox a b q hq

end Tile.Construction.Prefix.PathGeometry



end

-- source: Tile.Construction.Chain.RetentionSeedLayout
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RetentionSeedLayout

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Chain.RetentionHome Tile.Construction.Chain.RetentionCommit

open Tile.ATAM.R5Service

open Tile.Construction.Model.Scale (Pt)

/-- `H ≥ 32L + 671`, from `c ≥ 64L + 1342` (`scaleR5_closed_form`). -/
theorem half_ge_width (n : ℕ) : 32 * Lz n + 671 ≤ Tile.Construction.Model.Repr.halfScale n := by
  have h3 := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.2.1
  have hc := scale_eq_two_half n
  unfold Lz
  omega

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Chain.RetentionSeedLayout



end

-- source: Tile.Construction.Chain.TdmBox
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TdmBox

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass (cAt slot slot_zero stationRunCells segRunCells fullCells)

open Tile.Geometry.Segments (InReg region_of_covers)

theorem tdmLocal_cAt (w : List Bool) (u : Position 3) (c : Cell) :
    tdmLocal w u (cAt u c) = (c.1 + 32 * (w.length : ℤ), c.2.1, c.2.2) := by
  have h := tdmLocal_cAt_slot w u c 0
  rw [slot_zero] at h
  rw [h]; simp

theorem stationPart_eq_run (p : Bool) (u : Position 3) :
    ∀ (v : List Bool), stationPart p v u = stationRunCells p u v
  | [] => rfl
  | b :: w => by
      simp only [stationPart, sufStations, List.flatMap_cons, stationRunCells]
      congr 1
      exact stationPart_eq_run p u w

theorem segRun_false_eq (p : Bool) (u : Position 3) (n : ℕ) :
    ∀ (v : List Bool), v.length ≤ n →
      segRunCells p u n false v =
        (sufStations v).flatMap fun t =>
          (segCells p (decide (t.2 = n))).map fun c => cAt u (slot c (n - t.2))
  | [], _ => rfl
  | b :: w, h => by
      simp only [List.length_cons] at h
      have hd : decide (w.length = n) = false := by
        simp only [decide_eq_false_iff_not]; omega
      simp only [segRunCells, sufStations, List.flatMap_cons, hd]
      rw [segRun_false_eq p u n w (by omega)]

theorem segPart_eq_run (p b : Bool) (w : List Bool) (u : Position 3) :
    segPart p w (b :: w) u = segRunCells p u w.length true (b :: w) := by
  simp only [segPart, sufStations, List.flatMap_cons, segRunCells, decide_true]
  rw [segRun_false_eq p u w.length w le_rfl]

/-- **The TDM position schedule is the `TDN` position schedule** `fullCells`
(`Tile.Construction.Passes.Tdn.KCells`), placement for placement. -/
theorem tdmSched_eq_fullCells (p b : Bool) (w : List Bool) (u : Position 3) :
    tdmSched p b w u = fullCells p b w u := by
  simp only [tdmSched, fullCells, prefixPart, headPart, stationPart_eq_run, segPart_eq_run]

end Tile.Construction.Chain.TdmBox



end

-- source: Tile.Construction.Probe.ScheduleIdxKeys
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.Geometry Tile.Construction.Prefix.Q6serGen

theorem pgeom_key (g : Nat) : (pgeom g).map keyPos = pgeomK g := rfl

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Prefix.GeometrySegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment)

/-- The source waypoints lie in the slab: at most 31 waypoints per flag triple. -/
theorem probeCorners_slab (p b w : Bool) :
    ∀ q ∈ probeCorners p b w, InProbeSlab q := by
  cases p <;> cases b <;> cases w <;> decide +kernel

/-- The slab is a box, so it contains every source segment between two of its
points. -/
theorem InProbeSlab.of_axisSegment {a b q : ProbePoint}
    (ha : InProbeSlab a) (hb : InProbeSlab b) (hq : q ∈ axisSegment a b) :
    InProbeSlab q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

/-- Every geometry index other than the eight station shapes is empty. -/
theorem pgeom_mem_shape {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    ∃ p b w, q ∈ pgeom (Tile.Construction.Passes.Lift.ProbeGeometry.shape p b w) := by
  match g, hq with
  | 0, hq => exact ⟨false, false, false, hq⟩
  | 1, hq => exact ⟨false, true, true, hq⟩
  | 2, hq => exact ⟨false, false, true, hq⟩
  | 3, hq => exact ⟨false, true, false, hq⟩
  | 4, hq => exact ⟨true, false, false, hq⟩
  | 5, hq => exact ⟨true, true, true, hq⟩
  | 6, hq => exact ⟨true, false, true, hq⟩
  | 7, hq => exact ⟨true, true, false, hq⟩
  | _ + 8, hq => simp [pgeom] at hq

/-- Every cell of every station geometry lies in the slab. -/
theorem pgeom_slab {g : Nat} {q : Position 3} (hq : q ∈ pgeom g) :
    -1 ≤ q 0 ∧ q 0 ≤ 31 ∧ -1 ≤ q 1 ∧ q 1 ≤ 20 ∧ 0 ≤ q 2 ∧ q 2 ≤ 7 := by
  obtain ⟨p, b, w, hq⟩ := pgeom_mem_shape hq
  rw [pgeom_shape_segments] at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨⟨a, c⟩, hac, hr⟩ := List.mem_flatMap.mp hr
  have hpair := List.of_mem_zip hac
  have hslab : InProbeSlab r :=
    InProbeSlab.of_axisSegment (probeCorners_slab p b w a hpair.1)
      (probeCorners_slab p b w c (List.mem_of_mem_tail hpair.2)) hr
  exact hslab

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.ResetSegments
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PathGeometry

open Tile.Construction.Prefix.Guide (axisSegment polyline)

open Tile.Construction.Prefix.NativeReturn (Pt)

theorem ResetBox.of_axisSegment {x0 x1 y0 y1 z0 z1 : Int} {a b q : Pt}
    (ha : ResetBox x0 x1 y0 y1 z0 z1 a) (hb : ResetBox x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : ResetBox x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩ := axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨(le_min a1 b1).trans hx1, hx2.trans (max_le a2 b2),
    (le_min a3 b3).trans hy1, hy2.trans (max_le a4 b4),
    (le_min a5 b5).trans hz1, hz2.trans (max_le a6 b6)⟩

theorem polyline_take_one (ps : List Pt) : (polyline ps).take 1 = ps.take 1 := by
  rcases ps with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> rfl

/-- A polyline stays in any box holding its waypoints. -/
theorem resetPolyline_box {x0 x1 y0 y1 z0 z1 : Int} {ps : List Pt}
    (h : ∀ c ∈ ps, ResetBox x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline ps, ResetBox x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  have hq' : q ∈ (polyline ps).take 1 ++ (polyline ps).drop 1 := by
    rw [List.take_append_drop]; exact hq
  rw [polyline_take_one, polyline_drop_one_eq_pairSegments] at hq'
  rcases List.mem_append.mp hq' with hq | hq
  · exact h q (List.mem_of_mem_take hq)
  · obtain ⟨⟨a, b⟩, hab, hq⟩ := List.mem_flatMap.mp hq
    have hp := List.of_mem_zip hab
    exact ResetBox.of_axisSegment (h a hp.1) (h b (List.mem_of_mem_tail hp.2)) hq

/-- A translated box. -/
theorem ResetBox.resetShift {x0 x1 y0 y1 z0 z1 : Int} {q : Pt} (d : Int)
    (h : ResetBox x0 x1 y0 y1 z0 z1 q) : ResetBox (x0 + d) (x1 + d) y0 y1 z0 z1
        (resetShift d q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, h3, h4, h5, h6⟩
  · show x0 + d ≤ q.1 + d
    omega
  · show q.1 + d ≤ x1 + d
    omega

/-- Entries whose coordinates are a translated source path lie in the translated box. -/
theorem entry_box_of_points {L : List (Int × Int × Int × Nat)} {P : List Pt}
    {d x0 x1 y0 y1 z0 z1 : Int} (hL : L.map resetEntryPt = P.map (resetShift d))
    (hP : ∀ q ∈ P, ResetBox x0 x1 y0 y1 z0 z1 q) {e : Int × Int × Int × Nat} (he : e ∈ L) :
    ResetBox (x0 + d) (x1 + d) y0 y1 z0 z1 (resetEntryPt e) := by
  have hk : resetEntryPt e ∈ L.map resetEntryPt := List.mem_map_of_mem he
  rw [hL] at hk
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hk
  rw [← hqe]
  exact (hP q hq).resetShift d

theorem resetTail_points (p : Parity) :
    (resetTail p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .tail).map (resetShift 31) ++ [(31, 8, 5)] := by
  cases p <;> rfl

theorem resetLowerFirst_points (p : Parity) :
    (resetLowerFirst p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerFirst).map (resetShift 31) := by
  cases p <;> rfl

theorem resetLowerMid_points (p : Parity) :
    (resetLowerMid p).map resetEntryPt =
      (Tile.Construction.Prefix.Stitch.points .lowerMiddle).map (resetShift 31) := by
  cases p <;> rfl

theorem resetWest_points (p : Parity) :
    (resetWest p).map resetEntryPt = (Tile.Construction.Prefix.Stitch.points .west).map
        (resetShift 31) := by
  cases p <;> rfl

theorem resetMfork_points (p : Parity) : (resetMfork p).map resetEntryPt = [(-1, 8, 5)] := by
  cases p <;> rfl

theorem resetHead_points (p : Parity) :
    (resetHead p).map resetEntryPt =
      (Tile.Construction.Prefix.ProbeResetLN.points .head).map (resetShift (-1)) := by
  cases p <;> rfl

theorem tail_points_box : ∀ q ∈ Tile.Construction.Prefix.Stitch.points .tail,
    ResetBox 0 1 2 8 0 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points, Tile.Construction.Prefix.Stitch.tailCorners]
      at hq
  exact resetPolyline_box (by decide) q (List.mem_of_mem_dropLast hq)

theorem lowerFirst_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerFirst, ResetBox (-1) 1 8 19 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerFirstCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem lowerMiddle_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .lowerMiddle, ResetBox (-1) 1 8 19 (-1) 9 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points,
      Tile.Construction.Prefix.Stitch.lowerMiddleCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem west_points_box :
    ∀ q ∈ Tile.Construction.Prefix.Stitch.points .west, ResetBox (-31) (-2) 8 8 5 5 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.Stitch.points] at hq
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
  have hk' := List.mem_range.mp hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem head_points_box :
    ∀ q ∈ Tile.Construction.Prefix.ProbeResetLN.points .head, ResetBox (-2) 2 8 25 (-1) 11 q := by
  intro q hq
  simp only [Tile.Construction.Prefix.ProbeResetLN.points,
      Tile.Construction.Prefix.Stitch.headCorners] at hq
  exact resetPolyline_box (by decide) q hq

theorem resetTail_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetTail p) :
    31 ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1 ∧ e.2.1 ≤ 8 ∧ 0 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 5 := by
  have hk : resetEntryPt e ∈ (resetTail p).map resetEntryPt := List.mem_map_of_mem he
  rw [resetTail_points, List.mem_append] at hk
  rcases hk with hk | hk
  · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hk
    have hb := (tail_points_box q hq).resetShift 31
    rw [hqe] at hb
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hb
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  · have hfork : resetEntryPt e = (31, 8, 5) := List.mem_singleton.mp hk
    have h1 : e.1 = 31 := congrArg Prod.fst hfork
    have h2 : e.2.1 = 8 := congrArg (fun r : Pt => r.2.1) hfork
    have h3 : e.2.2.1 = 5 := congrArg (fun r : Pt => r.2.2) hfork
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem resetLower_cells {p : Parity} {s : Bool} {e : Int × Int × Int × Nat}
    (he : e ∈ (if s then resetLowerFirst p else resetLowerMid p)) :
    30 ≤ e.1 ∧ e.1 ≤ 32 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 9 := by
  cases s
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      entry_box_of_points (resetLowerMid_points p) lowerMiddle_points_box he
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      entry_box_of_points (resetLowerFirst_points p) lowerFirst_points_box he
    dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
    exact ⟨by omega, by omega, h3, h4, h5, h6⟩

theorem resetWest_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetWest p) :
    0 ≤ e.1 ∧ e.1 ≤ 29 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 8 ∧ 5 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := entry_box_of_points (resetWest_points p) west_points_box he
  dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

theorem resetMfork_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetMfork p) :
    e.1 = -1 ∧ e.2.1 = 8 ∧ e.2.2.1 = 5 := by
  have hk : resetEntryPt e ∈ (resetMfork p).map resetEntryPt := List.mem_map_of_mem he
  rw [resetMfork_points] at hk
  have hfork : resetEntryPt e = (-1, 8, 5) := List.mem_singleton.mp hk
  exact ⟨congrArg Prod.fst hfork, congrArg (fun r : Pt => r.2.1) hfork,
    congrArg (fun r : Pt => r.2.2) hfork⟩

theorem resetHead_cells {p : Parity} {e : Int × Int × Int × Nat} (he : e ∈ resetHead p) :
    -3 ≤ e.1 ∧ e.1 ≤ 1 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 25 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 11 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := entry_box_of_points (resetHead_points p) head_points_box he
  dsimp only [resetEntryPt] at h1 h2 h3 h4 h5 h6
  exact ⟨by omega, by omega, h3, h4, h5, h6⟩

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Chain.Data
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Geometry.Segments (polyline pieceBoxes Covers covers_polyline InReg region_of_covers ClipApart)

/-- **The cells of every template are the polyline through its turning points.** -/
theorem cellsK_poly (k : CKind) : cellsK k = polyline (chainTurns k) := by
  cases k <;> decide +kernel

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Chain.Chain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf headTile)

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem cellPos_addCell (v c : Cell) :
    cellPos (addCell v c) = Position.translate (cellPos v) (cellPos c) := by
  funext i
  fin_cases i <;> simp [addCell, cellPos, pos, Position.translate_apply]

theorem dec_atE (v : Cell) (e : Entry) :
    dec (atE v e) = translateMove (cellPos v) (dec e) := by
  show (cellPos (addCell v e.cell), _) = (Position.translate (cellPos v) (cellPos e.cell), _)
  rw [cellPos_addCell]
  rfl

end Tile.Construction.Chain.Chain



end

-- source: Tile.Construction.Chain.TemplateBoxes
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TemplateBoxes

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry Entry.cell cellsK cellsK_poly chainTurns)

open Tile.Geometry.Segments (Pt InBox InReg axisSegment axisSegment_inBox polyFrom polyline)

/-- A property closed under betweenness holds on every cell after the first corner. -/
theorem polyFrom_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ (a : Pt) (cs : List Pt), P a → (∀ c ∈ cs, P c) → ∀ q ∈ polyFrom a cs, P q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc : P c := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact hP a c q ha hc (axisSegment_inBox a c q hq)
    · exact polyFrom_closed P hP c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A property closed under betweenness holds on a polyline once it holds on its corners.** -/
theorem polyline_closed (P : Pt → Prop) (hP : ∀ a b q, P a → P b → InBox a b q → P q) :
    ∀ xs : List Pt, (∀ c ∈ xs, P c) → ∀ q ∈ polyline xs, P q
  | [], _, q, hq => by simp [polyline] at hq
  | a :: rest, h, q, hq => by
    simp only [polyline, List.mem_cons] at hq
    rcases hq with hq | hq
    · rw [hq]
      exact h a List.mem_cons_self
    · exact polyFrom_closed P hP a rest (h a List.mem_cons_self)
        (fun c hc => h c (List.mem_cons_of_mem _ hc)) q hq

theorem inChainBox_between (k : CKind) (a b q : Pt) (ha : InChainBox k a)
    (hb : InChainBox k b) (hq : InBox a b q) : InChainBox k q := by
  unfold InChainBox at ha hb ⊢
  unfold InBox at hq
  omega

/-- Every turning point of a chain template lies in its box. -/
theorem chainTurns_box (k : CKind) : ∀ c ∈ chainTurns k, InChainBox k c := by
  cases k <;> simp [chainTurns, InChainBox, chainLo, chainHi]

/-- **Every cell of a chain template lies in its box.** -/
theorem chainTmpl_box (k : CKind) : ∀ e ∈ chainTmpl k, InChainBox k (Entry.cell e) := by
  intro e he
  have hc : Entry.cell e ∈ polyline (chainTurns k) := by
    rw [← cellsK_poly]
    exact List.mem_map_of_mem he
  exact polyline_closed (InChainBox k) (inChainBox_between k) _ (chainTurns_box k) _ hc

end Tile.Construction.Chain.TemplateBoxes



end

-- source: Tile.Construction.Probe.Reset
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Reset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver luTile)

theorem return_origin (p : Parity) (k : ℕ) : (returnDriver p).origin k = cellPos (col k) := by
  funext i
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply]
  fin_cases i <;> simp [returnDriver, cellPos, col, pos] <;> ring

end Tile.Construction.Probe.Reset



end

-- source: Tile.Construction.Probe.RowFrame
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RowFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Probe.Probe Tile.Construction.Probe.Word

open Tile.Construction.Chain.ProbeCut

/-- The parity changes exactly once between adjacent generations. -/
@[simp] theorem rowParity_succ (k : ℕ) : rowParity (k + 1) = (rowParity k).flip := rfl

/-- Each value digit occupies six stations in the encoded probe word. -/
theorem bitSymbols_length (ds : List Bool) :
    (ds.flatMap Tile.Construction.Prefix.ReaderWord.bitSym).length = 6 * ds.length := by
  induction ds with
  | nil => simp
  | cons b ds ih =>
      simp [List.flatMap_cons, Tile.Construction.Prefix.ReaderWord.bitSym, ih, Nat.mul_add]

/-- The probe tail has two separators and an end symbol, each six bits long. -/
theorem probeTail_length (ds : List Bool) (k : ℕ) :
    (probeTail ds k).length = 6 * ds.length + 18 := by
  simp only [probeTail, probeWord, List.tail_cons, List.length_append]
  rw [bitSymbols_length, rowWord_length]
  simp only [Tile.Construction.Prefix.ReaderWord.sepSym, endSym, List.length_cons, List.length_nil]
  omega

/-- The full word starts with the fixed true launch bit. -/
theorem probeWord_eq_cons_tail (ds : List Bool) (k : ℕ) :
    probeWord (rowWord ds k) = true :: probeTail ds k := rfl

/-- All generations contain the same number of probe stations. -/
theorem probeWord_row_length (ds : List Bool) (k : ℕ) :
    (probeWord (rowWord ds k)).length = 6 * ds.length + 19 := by
  rw [probeWord_eq_cons_tail, List.length_cons, probeTail_length]

/-- The machine's initial word/chain coupling propagates to every generation
because decrement preserves the number of value digits. -/
theorem row_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeWord (rowWord ds k)).length = m + 2 := by
  rw [probeWord_row_length] at hlen ⊢
  exact hlen

/-- Under the machine coupling, the tail has exactly `m + 1` stations. -/
theorem tail_length_of_coupling (m : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = m + 2) (k : ℕ) :
    (probeTail ds k).length = m + 1 := by
  have h := row_length_of_coupling m ds hlen k
  rw [probeWord_eq_cons_tail, List.length_cons] at h
  omega

end Tile.Construction.Probe.RowFrame



end

-- source: Tile.Construction.Chain.TableEqsLiftPass
section

set_option autoImplicit false

namespace Tile.Construction.Chain.TableEqsLiftPass

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Tdn.KTables (stationCells prefixCells segCells headCells)

open Tile.Construction.Chain.LiftOutBox (sx liftSt liftPre liftSegE liftSegW liftHead liftPass stations route outPre outSegE outSegW outHead outRoute)

open Tile.Construction.Chain.TableEqsLift

open Tile.Construction.Chain.TdmBox (sufStations sufStations_lt tdmSched tdmLocal stationPart prefixPart segPart headPart tdmLocal_cAt_slot tdmLocal_cAt)

theorem sx_apply (d : ℤ) (c : C) : sx d c = (c.1 + d, c.2.1, c.2.2) := rfl

theorem flatMap_congr_mem {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- **The TDM pass in its leg frame is the TDN pieces assembled** like `uPass`. -/
theorem tdm_local_eq (p b : Bool) (w : List Bool) (u : Position 3) :
    (tdmSched p b w u).map (tdmLocal w u) =
      stationsOf (stationCells p) w.length (b :: w) ++ sxL (32 * (w.length : ℤ)) (prefixCells p) ++
        segsOf (segCells p) w.length (b :: w) ++ headCells p := by
  unfold tdmSched
  rw [List.map_append, List.map_append, List.map_append]
  congr 1
  · congr 1
    · congr 1
      · unfold stationPart stationsOf
        rw [List.map_flatMap]
        congr 1
        funext t
        try beta_reduce
        rw [List.map_map]
        unfold sxL
        congr 1
        funext c
        change tdmLocal w u (Tile.Construction.Passes.Tdn.KPass.cAt u
          (Tile.Construction.Passes.Tdn.KPass.slot c t.2)) = _
        rw [tdmLocal_cAt_slot, sx_apply]
        congr 1
        ring
      · unfold prefixPart sxL
        rw [List.map_map]
        congr 1
        funext c
        change tdmLocal w u (Tile.Construction.Passes.Tdn.KPass.cAt u c) = _
        rw [tdmLocal_cAt, sx_apply]
    · unfold segPart segsOf
      rw [List.map_flatMap]
      apply flatMap_congr_mem
      intro t ht
      try beta_reduce
      have hlt := sufStations_lt _ t ht
      simp only [List.length_cons] at hlt
      rw [List.map_map]
      unfold sxL
      congr 1
      funext c
      change tdmLocal w u (Tile.Construction.Passes.Tdn.KPass.cAt u
        (Tile.Construction.Passes.Tdn.KPass.slot c (w.length - t.2))) = _
      rw [tdmLocal_cAt_slot, sx_apply]
      have hc : ((w.length - t.2 : ℕ) : ℤ) = (w.length : ℤ) - t.2 := by omega
      rw [hc]
      congr 1
      ring
  · unfold headPart
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (headCells p)]
    congr 1
    funext c
    change tdmLocal w u (Tile.Construction.Passes.Tdn.KPass.cAt u
      (Tile.Construction.Passes.Tdn.KPass.slot c w.length)) = c
    rw [tdmLocal_cAt_slot]
    change (c.1 - 32 * (w.length : ℤ) + 32 * (w.length : ℤ), c.2.1, c.2.2) = c
    rw [sub_add_cancel]

end Tile.Construction.Chain.TableEqsLiftPass



end

-- source: Tile.Construction.Probe.ScheduleIdx
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.RowsRegionalComplete

open Tile.Construction.Probe.RowLedger (resetScheduleAt)

theorem placementKey_of_move (S : System 3 Label) (m : PhysicalMove 3 Label) :
    placementKey S (Move.toPlacement S m) = moveKey m := rfl

theorem keyPos_cellPos (u : Key) : keyPos (cellPos u) = u := by
  rcases u with ⟨x, y, z⟩
  rfl

theorem keyPos_translate (v p : Position 3) :
    keyPos (Position.translate v p) = addKey (keyPos v) (keyPos p) := by
  rfl

theorem decode_entry (e : Entry) : moveKey (dec e) = decodeIdx (entryIdx e) := by
  simp [moveKey, dec, Tile.Checker.TreeStock.Stock.decode, ent, entryIdx, decodeIdx,
    Tile.Construction.Prefix.PrefixReader.tileOf, keyPos_cellPos]

theorem entryList_bridge (es : List Entry) :
    (mv es).map moveKey = (es.map entryIdx).map decodeIdx := by
  simp [mv, List.map_map, decode_entry]

theorem stockList_bridge (es : List (Position 3 × ℕ)) :
    (es.map (stock.decode (N := labelCount))).map moveKey =
      (es.map (fun e => (keyPos e.1, e.2))).map decodeIdx := by
  simp [List.map_map, moveKey, Tile.Checker.TreeStock.Stock.decode, decodeIdx,
    Tile.Construction.Prefix.PrefixReader.tileOf]

theorem zip_key (xs : List (Position 3)) (ys : List ℕ) :
    (xs.zip ys).map (fun e => (keyPos e.1, e.2)) =
      (xs.map keyPos).zip ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [ih]

theorem probeTemplate_bridge (p : Parity) (s : PState) (b : Bool) :
    ((probeDriver p).template s b).map moveKey =
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)).map decodeIdx := by
  rw [show (probeDriver p).template s b =
      (ptemplate p s b).map (stock.decode (N := labelCount)) from rfl]
  rw [stockList_bridge]
  simp only [ptemplate, zip_key, pgeom_key]

theorem rowOffsetKey_eq (C M : ℕ) (ds : List Bool) (k : ℕ) :
    keyPos (rowOffset C M ds k) = rowOffsetKey C M ds k := by
  rfl

/-- Coordinate translation commutes with decoding an index-level list. -/
theorem translated_moves (v : Position 3) (es : List (PhysicalMove 3 Label))
    (is : List IdxEntry)
    (h : es.map moveKey = is.map decodeIdx) :
    (es.map (translateMove v)).map moveKey =
      (shiftEntries (keyPos v) is).map decodeIdx := by
  simp only [List.map_map]
  have h' := congrArg
    (List.map (fun e : Key × PhysicalTile 3 Label =>
      (addKey (keyPos v) e.1, e.2))) h
  simpa [List.map_map, Function.comp_def, moveKey, shiftEntries, decodeIdx,
    translateMove, keyPos_translate] using h'

theorem offsetTemplate_bridge (D : Tile.Construction.Passes.Driver.Driver 3 Label)
    (v : Position 3) (template : D.State → Bool → List IdxEntry)
    (h : ∀ s b, (D.template s b).map moveKey = (template s b).map decodeIdx)
    (s : D.State) (b : Bool) :
    ((D.offset v).template s b).map moveKey =
      (shiftEntries (keyPos v) (template s b)).map decodeIdx := by
  change ((D.template s b).map (translateMove v)).map moveKey = _
  exact translated_moves v (D.template s b) (template s b) (h s b)

/-- Generic station and whole-word bridge for any raw-index template. -/
theorem passKeys_bridge (S : System 3 Label) (D : Tile.Construction.Passes.Driver.Driver 3 Label)
    (step : D.State → Bool → D.State)
    (template : D.State → Bool → List IdxEntry) (origin : ℕ → Key)
    (hstep : ∀ s b, D.step s b = step s b)
    (htemplate : ∀ s b, (D.template s b).map moveKey =
      (template s b).map decodeIdx)
    (horigin : ∀ k, keyPos (D.origin k) = origin k)
    (s : D.State) (word : List Bool) :
    (D.passSchedule S s word).map (placementKey S) =
      (passKeys step template origin s word).map decodeIdx := by
  have station (s : D.State) (b : Bool) (k : ℕ) :
      (D.stationSchedule S s b k).map (placementKey S) =
        (shiftEntries (origin k) (template s b)).map decodeIdx := by
    simpa only [Tile.Construction.Passes.Driver.Driver.stationSchedule,
        Tile.Construction.Passes.Driver.Driver.placed,
      List.map_map, Function.comp_def, placementKey_of_move, horigin k] using
      (translated_moves (D.origin k) (D.template s b) (template s b)
        (htemplate s b))
  induction word generalizing s with
  | nil => rfl
  | cons b rest ih =>
      simp only [Tile.Construction.Passes.Driver.Driver.passSchedule_cons, passKeys,
          List.map_append]
      rw [station s b rest.length, hstep s b, ih (step s b)]

theorem probePass_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) (word : List Bool) :
    ((rowDriver C M ds k).passSchedule S pInitial word).map (placementKey S) =
      (probePassIdx (rowParity k) (rowOffsetKey C M ds k) pInitial word).map decodeIdx := by
  let p := rowParity k
  let v := rowOffset C M ds k
  change (((probeDriver p).offset v).passSchedule S pInitial word).map
      (placementKey S) = _
  apply passKeys_bridge S ((probeDriver p).offset v)
    (fun s b => (pdelta s b).2)
    (fun s b => shiftEntries (rowOffsetKey C M ds k)
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
    (fun j => (-32 * (j : ℤ), 0, 0))
  · intro s b
    rfl
  · intro s b
    simpa only [← rowOffsetKey_eq C M ds k] using
      (offsetTemplate_bridge (probeDriver p) v
        (fun s b => (pgeomK (pgeoOf p s b)).zip (pidx p s b))
        (probeTemplate_bridge p) s b)
  · intro j
    rw [Tile.Construction.Passes.Driver.Driver.offset_origin]
    simp [keyPos, Tile.Construction.Passes.Driver.Driver.origin_apply, probeDriver, pos]
    ring

theorem resetColumns_bridge (S : System 3 Label) (p : Parity) (n : ℕ)
    (word : List Bool) :
    ((resetDriver p n).passSchedule S true word).map (placementKey S) =
      (resetColumnsIdx p n true word).map decodeIdx := by
  apply passKeys_bridge S (resetDriver p n)
    (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ))) ((colT p s).map entryIdx))
    (fun j => col j)
  · intro s b
    rfl
  · intro s b
    change (((returnDriver p).offset (cellPos (col (-(n : ℤ))))).template s b).map
      moveKey = _
    simpa only [keyPos_cellPos] using
      (offsetTemplate_bridge (returnDriver p) (cellPos (col (-(n : ℤ))))
        (fun s _ => (colT p s).map entryIdx)
        (by intro t bit; change (mv (colT p t)).map moveKey = _;
            exact entryList_bridge (colT p t)) s b)
  · intro j
    rw [resetDriver, Tile.Construction.Passes.Driver.Driver.offset_origin, return_origin]
    exact keyPos_cellPos (col j)

theorem reset_bridge (S : System 3 Label) (p : Parity) (n : ℕ) :
    (resetSchedule S p n).map (placementKey S) =
      (resetIdx p n).map decodeIdx := by
  have htail : ((tailMoves p).map (Move.toPlacement S)).map (placementKey S) =
      ((resetTail p).map entryIdx).map decodeIdx := by
    simpa only [tailMoves, List.map_map, Function.comp_def,
      placementKey_of_move] using entryList_bridge (resetTail p)
  have hhead : ((headMoves p n).map (Move.toPlacement S)).map (placementKey S) =
      (shiftEntries (col (-(n : ℤ))) ((resetHead p).map entryIdx)).map decodeIdx := by
    have h := entryList_bridge (atL (col (-(n : ℤ))) (resetHead p))
    simpa only [headMoves, List.map_map, Function.comp_def,
      placementKey_of_move, atL, entryIdx, atE, Entry.cell,
      shiftEntries, addKey] using h
  simp only [resetSchedule, resetIdx, List.map_append]
  rw [htail, resetColumns_bridge S p n (resetWord n), hhead]
  rfl

theorem chainPiece_bridge (part : CKind × ℤ) :
    (pm part).map moveKey = (chainPieceIdx part).map decodeIdx := by
  rw [show pm part = mv (atL (col part.2) (chainTmpl part.1)) from rfl]
  rw [entryList_bridge]
  simp [chainPieceIdx, atL, entryIdx, atE, Entry.cell,
    addKey, List.map_map]

theorem chainRoute_bridge (parts : List (CKind × ℤ)) :
    (route parts).map moveKey = (chainRouteIdx parts).map decodeIdx := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
      simp only [route, chainRouteIdx, List.map_append]
      rw [chainPiece_bridge, ih]

theorem chain_bridge (S : System 3 Label) (C M : ℕ) :
    ((walkMoves C M).map (Move.toPlacement S)).map (placementKey S) =
      (chainIdx C M).map decodeIdx := by
  change ((route ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
    (mtail C ++ (qtail 2 C ++ wtail C M)))).map (Move.toPlacement S)).map
    (placementKey S) = _
  simpa only [List.map_map, Function.comp_def, placementKey_of_move, chainIdx] using
    chainRoute_bridge ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)))

theorem translated_placements (S : System 3 Label) (v : Position 3)
    (es : List S.Placement) (is : List IdxEntry)
    (h : es.map (placementKey S) = is.map decodeIdx) :
    (es.map fun pl => (⟨Position.translate v pl.position, pl.tile⟩ : S.Placement)).map
      (placementKey S) =
      (shiftEntries (keyPos v) is).map decodeIdx := by
  have h' := congrArg
    (List.map (fun e : Key × PhysicalTile 3 Label =>
      (addKey (keyPos v) e.1, e.2))) h
  simpa [List.map_map, Function.comp_def, placementKey, shiftEntries, decodeIdx,
    keyPos_translate] using h'

theorem resetAt_bridge (S : System 3 Label) (v : Position 3)
    (p : Parity) (n : ℕ) :
    (resetScheduleAt S v p n).map (placementKey S) =
      (shiftEntries (keyPos v) (resetIdx p n)).map decodeIdx := by
  exact translated_placements S v (resetSchedule S p n) (resetIdx p n)
    (reset_bridge S p n)

theorem round_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) :
    (roundSchedule S C M ds k).map (placementKey S) =
      (roundIdx C M ds k).map decodeIdx := by
  simp only [roundSchedule, roundIdx, List.map_append]
  rw [probePass_bridge S C M ds k]
  rw [resetAt_bridge S (rowOffset C M ds k) (rowParity k) (probeTail ds k).length]
  rw [rowOffsetKey_eq C M ds k]

theorem entrySchedule_bridge (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (k : ℕ) :
    (entrySchedule S C M ds k).map (placementKey S) =
      (entryScheduleIdx C M ds k).map decodeIdx := by
  induction k with
  | zero => exact chain_bridge S C M
  | succ k ih =>
      simp only [entrySchedule, entryScheduleIdx, List.map_append]
      rw [ih, round_bridge S C M ds k]

/-- The index schedule decodes to precisely the original canonical placement
sequence for every parameter tuple and every system over the pinned labels. -/
theorem completeSchedule_eq_idx (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) :
    (completeSchedule S C M ds).map
        (fun pl => (keyPos pl.position, pl.tile)) =
      (completeScheduleIdx C M ds).map
        (fun e => (e.1, Tile.Construction.Prefix.PrefixReader.tileOf e.2)) := by
  change (completeSchedule S C M ds).map (placementKey S) =
    (completeScheduleIdx C M ds).map decodeIdx
  simp only [completeSchedule, completeScheduleIdx, List.map_append]
  rw [entrySchedule_bridge S C M ds (val ds),
    probePass_bridge S C M ds (val ds)]

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Probe.TailScheduleBounds
section

set_option autoImplicit false

namespace Tile.Construction.Probe.ScheduleIdx

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

/-- The first component of a zipped pair comes from the first list. -/
theorem fst_mem_zip {α β : Type*} : ∀ (xs : List α) (ys : List β) (t : α × β),
    t ∈ xs.zip ys → t.1 ∈ xs
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, t, h => by
      rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · rw [h]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (fst_mem_zip xs ys t h)

/-- `chainRouteIdx` distributes over list append: it is a `flatMap`. -/
theorem chainRouteIdx_append : ∀ (L1 L2 : List (CKind × ℤ)),
    chainRouteIdx (L1 ++ L2) = chainRouteIdx L1 ++ chainRouteIdx L2
  | [], L2 => by simp [chainRouteIdx]
  | part :: L1, L2 => by
      simp only [List.cons_append, chainRouteIdx, chainRouteIdx_append L1 L2,
        List.append_assoc]

/-- Every entry of a `passKeys` schedule comes from some station index `j`
below the word length and some (unspecified) automaton state and bit, via
the station's own template, shifted by `origin j`. The automaton state and
bit are existentially discharged because every bound used below holds
uniformly over the whole state/bit family. -/
theorem mem_passKeys {State : Type} (step : State → Bool → State)
    (template : State → Bool → List IdxEntry) (origin : ℕ → Key) :
    ∀ (s : State) (word : List Bool) (e : IdxEntry),
      e ∈ passKeys step template origin s word →
      ∃ j, j < word.length ∧ ∃ s' b, ∃ t ∈ template s' b, e = (addKey (origin j) t.1, t.2)
  | _, [], _, h => by simp [passKeys] at h
  | s, b :: rest, e, h => by
      simp only [passKeys, List.mem_append] at h
      rcases h with h | h
      · simp only [shiftEntries, List.mem_map] at h
        obtain ⟨t, ht, rfl⟩ := h
        exact ⟨rest.length, by simp only [List.length_cons]; omega, s, b, t, ht, rfl⟩
      · obtain ⟨j, hj, s', b', t, ht, he⟩ := mem_passKeys step template origin (step s b) rest e h
        exact ⟨j, by simp only [List.length_cons]; omega, s', b', t, ht, he⟩

theorem chainTmplP_bound :
    (chainTmpl .P).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 0 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .P e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplF_bound :
    (chainTmpl .F).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .F e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplM_bound :
    (chainTmpl .M).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 31 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .M e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplHE_bound :
    (chainTmpl .HE).all (fun e => decide ((-35:ℤ) ≤ e.1 ∧ e.1 ≤ 0 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .HE e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplQ_bound :
    (chainTmpl .Q).all (fun e => decide ((-32:ℤ) ≤ e.1 ∧ e.1 ≤ 0 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .Q e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplTC_bound :
    (chainTmpl .TC).all (fun e => decide ((-2:ℤ) ≤ e.1 ∧ e.1 ≤ 33 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .TC e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplW_bound :
    (chainTmpl .W).all (fun e => decide ((-2:ℤ) ≤ e.1 ∧ e.1 ≤ 31 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .W e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem chainTmplHS_bound :
    (chainTmpl .HS).all (fun e => decide ((-3:ℤ) ≤ e.1 ∧ e.1 ≤ -1 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box .HS e he
    simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
        Tile.Construction.Chain.TemplateBoxes.chainLo,
      Tile.Construction.Chain.TemplateBoxes.chainHi, Entry.cell] at h
    exact decide_eq_true ⟨by omega, by omega, by omega⟩

theorem resetTail_bound (p : Parity) :
    (resetTail p).all (fun e => decide ((31:ℤ) ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, h3, -, -, -⟩ := resetTail_cells he
    exact decide_eq_true ⟨h1, h2, by omega⟩

/-- The column piece (lower path, west chain, middle fork) lies in the box of its source
paths (`Tile.Construction.Prefix.ResetSegments`). -/
theorem colT_cells {p : Parity} {s : Bool} {e : Entry} (he : e ∈ colT p s) :
    -1 ≤ e.1 ∧ e.1 ≤ 32 ∧ 8 ≤ e.2.1 ∧ e.2.1 ≤ 19 ∧ -1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ 9 := by
  simp only [colT, List.mem_append] at he
  rcases he with (he | he) | he
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetLower_cells he
    exact ⟨by omega, h2, h3, h4, h5, h6⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := resetWest_cells he
    exact ⟨by omega, by omega, h3, by omega, by omega, by omega⟩
  · obtain ⟨h1, h2, h3⟩ := resetMfork_cells he
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem colT_bound (p : Parity) (s : Bool) :
    (colT p s).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 32 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, h3, -, -, -⟩ := colT_cells he
    exact decide_eq_true ⟨h1, h2, by omega⟩

theorem resetHead_bound (p : Parity) :
    (resetHead p).all (fun e => decide ((-3:ℤ) ≤ e.1 ∧ e.1 ≤ 1 ∧ 2 ≤ e.2.1)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, h3, -, -, -⟩ := resetHead_cells he
    exact decide_eq_true ⟨h1, h2, by omega⟩

/-- Every probe-station key lies in the station slab of its source waypoints
(`Q6serGen.pgeom_slab`): local `x ∈ [-1, 31]`, `y ∈ [-1, 20]`, `z ∈ [0, 7]`. -/
theorem pgeomK_slab {g : Nat} {e} (he : e ∈ pgeomK g) :
    -1 ≤ e.1 ∧ e.1 ≤ 31 ∧ -1 ≤ e.2.1 ∧ e.2.1 ≤ 20 ∧ 0 ≤ e.2.2 ∧ e.2.2 ≤ 7 := by
  unfold pgeomK at he
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  exact Tile.Construction.Prefix.Q6serGen.pgeom_slab hq

/-- Every probe-station geometry has local `x ∈ [-1, 31]` and local `z ≤ 7`. -/
theorem pgeomK_bound (g : Nat) :
    (pgeomK g).all (fun e => decide ((-1:ℤ) ≤ e.1 ∧ e.1 ≤ 31 ∧ e.2.2 ≤ 7)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨h1, h2, -, -, -, h6⟩ := pgeomK_slab he
    exact decide_eq_true ⟨h1, h2, h6⟩

/-- The reset-pieces tail `mtail C` (columns `C .. 0` of `.M`, plus `.HE`
fixed at column `1`) has local `y ≥ 2` and absolute `x ∈ [-3, 32*C+32]`.
The lower end `-3` (attained at `.HE`, column `1`, regardless of `C`) is
the correction to the plan's claimed schedule lower bound. -/
theorem mtail_bound : ∀ (C : ℕ) (e : IdxEntry), e ∈ chainRouteIdx (mtail C) →
    2 ≤ e.1.2.1 ∧ (-3:ℤ) ≤ e.1.1 ∧ e.1.1 ≤ 32 * (C:ℤ) + 32
  | 0, e, he => by
      simp only [mtail, chainRouteIdx, chainPieceIdx, List.append_nil, List.mem_append,
        List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have hb := List.all_eq_true.mp chainTmplM_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        omega
      · have hb := List.all_eq_true.mp chainTmplHE_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        omega
  | i + 1, e, he => by
      simp only [mtail, chainRouteIdx, chainPieceIdx, List.mem_append, List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | he
      · have hb := List.all_eq_true.mp chainTmplM_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · obtain ⟨hy, hxlo, hxhi⟩ := mtail_bound i e he
        push_cast at hxhi ⊢
        exact ⟨hy, hxlo, by omega⟩

/-- The Q6RET periods `qtail c0 K` (`.Q` at columns `c0 .. c0+K`, `.TC` at
`c0+K-1`) have local `y ≥ 2` and absolute `x ∈ [32*c0-34, 32*(c0+K)+1]`. -/
theorem qtail_bound : ∀ (K : ℕ) (c0 : ℤ) (e : IdxEntry), e ∈ chainRouteIdx (qtail c0 K) →
    2 ≤ e.1.2.1 ∧ 32 * c0 - 34 ≤ e.1.1 ∧ e.1.1 ≤ 32 * (c0 + K) + 1
  | 0, c0, e, he => by
      simp only [qtail, chainRouteIdx, chainPieceIdx, List.append_nil, List.mem_append,
        List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have hb := List.all_eq_true.mp chainTmplQ_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · have hb := List.all_eq_true.mp chainTmplTC_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
  | K + 1, c0, e, he => by
      simp only [qtail, chainRouteIdx, chainPieceIdx, List.mem_append, List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | he
      · have hb := List.all_eq_true.mp chainTmplQ_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · obtain ⟨hy, hxlo, hxhi⟩ := qtail_bound K (c0 + 1) e he
        push_cast at hxlo hxhi ⊢
        exact ⟨hy, by omega, by omega⟩

/-- The Q6SEAL periods `wtail c0 K` (`.W` at columns `c0 .. c0-K`, `.HS` at
`c0-K`) have local `y ≥ 2` and absolute `x ∈ [32*(c0-K)-3, 32*c0+31]`. -/
theorem wtail_bound : ∀ (K : ℕ) (c0 : ℤ) (e : IdxEntry), e ∈ chainRouteIdx (wtail c0 K) →
    2 ≤ e.1.2.1 ∧ 32 * (c0 - K) - 3 ≤ e.1.1 ∧ e.1.1 ≤ 32 * c0 + 31
  | 0, c0, e, he => by
      simp only [wtail, chainRouteIdx, chainPieceIdx, List.append_nil, List.mem_append,
        List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · have hb := List.all_eq_true.mp chainTmplW_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · have hb := List.all_eq_true.mp chainTmplHS_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
  | K + 1, c0, e, he => by
      simp only [wtail, chainRouteIdx, chainPieceIdx, List.mem_append, List.mem_map] at he
      rcases he with ⟨t, ht, rfl⟩ | he
      · have hb := List.all_eq_true.mp chainTmplW_bound t ht
        simp only [decide_eq_true_eq] at hb
        simp only [addKey, Entry.cell, col]
        push_cast
        omega
      · obtain ⟨hy, hxlo, hxhi⟩ := wtail_bound K (c0 - 1) e he
        push_cast at hxlo hxhi ⊢
        exact ⟨hy, by omega, by omega⟩

/-- **The whole Q6SER/Q6RET/Q6SEAL chain's bounding box**, for every `C`,
`M` with `M ≤ C`: `y ≥ 2` and `x ∈ [-3, 32*(C+2)+1]`. This is the base case
(`entryScheduleIdx C M ds 0`) of the schedule induction, and independent of
`ds`/`hlen`. -/
theorem chainIdx_bound (C M : ℕ) (hCM : M ≤ C) (e : IdxEntry) (he : e ∈ chainIdx C M) :
    (2 ≤ e.1.2.1 ∨ e.1.2.2 ≤ -7) ∧ (-3:ℤ) ≤ e.1.1 ∧ e.1.1 ≤ 32 * ((C:ℤ) + 2) + 1 := by
  simp only [chainIdx, chainRouteIdx, chainPieceIdx, chainRouteIdx_append, List.mem_append,
    List.mem_map] at he
  rcases he with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | hM | hQ | hW
  · have hb := List.all_eq_true.mp chainTmplP_bound t ht
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hxlo, hxhi, hy⟩ := hb
    simp only [addKey, Entry.cell, col]
    exact ⟨Or.inl (by omega), by omega, by omega⟩
  · have hb := List.all_eq_true.mp chainTmplF_bound t ht
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hxlo, hxhi, hy⟩ := hb
    simp only [addKey, Entry.cell, col]
    exact ⟨Or.inl (by omega), by omega, by omega⟩
  · obtain ⟨hy, hxlo, hxhi⟩ := mtail_bound C e hM
    exact ⟨Or.inl hy, by omega, by omega⟩
  · obtain ⟨hy, hxlo, hxhi⟩ := qtail_bound C 2 e hQ
    exact ⟨Or.inl hy, by omega, by omega⟩
  · obtain ⟨hy, hxlo, hxhi⟩ := wtail_bound M C e hW
    have hCM' : (M:ℤ) ≤ (C:ℤ) := by exact_mod_cast hCM
    exact ⟨Or.inl hy, by omega, by omega⟩

/-- Every entry of a probe pass has `z ≤ v.2.2 + 7` and `x` within the
row's own window below and `31` above the pass frame `v`. -/
theorem probePassIdx_bound (p : Parity) (v : Key) (s0 : PState) (word : List Bool)
    (e : IdxEntry) (he : e ∈ probePassIdx p v s0 word) :
    e.1.2.2 ≤ v.2.2 + 7 ∧ v.1 - 32 * (word.length : ℤ) + 31 ≤ e.1.1 ∧ e.1.1 ≤ v.1 + 31 := by
  have he' : e ∈ passKeys (fun s b => (pdelta s b).2)
      (fun s b => shiftEntries v ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
      (fun k => ((-32 * (k:ℤ), 0, 0) : Key)) s0 word := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ := mem_passKeys _ _ _ s0 word e he'
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hg := fst_mem_zip _ _ u hu
  have hb := List.all_eq_true.mp (pgeomK_bound (pgeoOf p s' b')) u.1 hg
  simp only [decide_eq_true_eq] at hb
  obtain ⟨hxlo, hxhi, hz⟩ := hb
  simp only [addKey]
  refine ⟨by omega, by omega, by omega⟩

/-- The column pieces `resetColumnsIdx p n true (List.replicate (n+1) false)`
have local `y ≥ 2` and absolute `x ∈ [-32*n-1, 32]`. -/
theorem resetColumnsIdx_bound (p : Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetColumnsIdx p n true (List.replicate (n + 1) false)) :
    2 ≤ e.1.2.1 ∧ -32 * (n:ℤ) - 1 ≤ e.1.1 ∧ e.1.1 ≤ 32 := by
  have he' : e ∈ passKeys (fun _ _ => false)
      (fun s _ => shiftEntries (col (-(n:ℤ))) ((colT p s).map entryIdx))
      (fun k => col k) true (List.replicate (n + 1) false) := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ true (List.replicate (n + 1) false) e he'
  simp only [List.length_replicate] at hj
  simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at ht
  obtain ⟨w, hw, rfl⟩ := ht
  have hb := List.all_eq_true.mp (colT_bound p s') w hw
  simp only [decide_eq_true_eq] at hb
  obtain ⟨hxlo, hxhi, hy⟩ := hb
  simp only [addKey, col, entryIdx, Entry.cell]
  refine ⟨by omega, by omega, by omega⟩

/-- **The whole row-to-row reset's bounding box**, for any parity and any
station count `n`: local `y ≥ 2` and absolute `x ∈ [-32*n-3, 32]`. -/
theorem resetIdx_bound (p : Parity) (n : ℕ) (e : IdxEntry) (he : e ∈ resetIdx p n) :
    2 ≤ e.1.2.1 ∧ -32 * (n:ℤ) - 3 ≤ e.1.1 ∧ e.1.1 ≤ 32 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨w, hw, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_bound p) w hw
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hxlo, hxhi, hy⟩ := hb
    simp only [entryIdx, Entry.cell]
    exact ⟨by omega, by omega, by omega⟩
  · obtain ⟨hy, hxlo, hxhi⟩ := resetColumnsIdx_bound p n e hCols
    exact ⟨hy, by omega, by omega⟩
  · simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at hHead
    obtain ⟨w, hw, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_bound p) w hw
    simp only [decide_eq_true_eq] at hb
    obtain ⟨hxlo, hxhi, hy⟩ := hb
    simp only [addKey, col, entryIdx, Entry.cell]
    exact ⟨by omega, by omega, by omega⟩

/-- Under the machine/word-length coupling, every row's frame origin sits at
absolute column `C + 1`, regardless of the row index `k`. -/
theorem rowOffsetKey_x (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) :
    (rowOffsetKey C M ds k).1 = 32 * ((C:ℤ) + 1) := by
  have h := tail_length_of_coupling M ds hlen k
  have h' : ((probeTail ds k).length : ℤ) = (M:ℤ) + 1 := by exact_mod_cast h
  simp only [rowOffsetKey]
  rw [h']
  ring

/-- **One probe row's bounding box**, under the coupling `hlen`: absolute
`z ≤ -7` (uniformly, no disjunction needed) and `x ∈ [32*(C-M)-1,
32*(C+1)+31]`. -/
theorem probeRow_bound (C M : ℕ) (ds : List Bool)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (e : IdxEntry)
    (he : e ∈ probePassIdx (rowParity k) (rowOffsetKey C M ds k) pInitial
      (probeWord (rowWord ds k))) :
    e.1.2.2 ≤ (-7:ℤ) ∧ 32 * ((C:ℤ) - M) - 1 ≤ e.1.1 ∧ e.1.1 ≤ 32 * ((C:ℤ) + 1) + 31 := by
  have hwlen := row_length_of_coupling M ds hlen k
  have hb := probePassIdx_bound (rowParity k) (rowOffsetKey C M ds k) pInitial
    (probeWord (rowWord ds k)) e he
  rw [hwlen] at hb
  have hx := rowOffsetKey_x C M ds hlen k
  have hz : (rowOffsetKey C M ds k).2.2 = (-14:ℤ) := by simp [rowOffsetKey]
  obtain ⟨h1, h2, h3⟩ := hb
  rw [hz] at h1
  rw [hx] at h2 h3
  push_cast at h2 h3
  exact ⟨by omega, by omega, by omega⟩

/-- **One row-generation's bounding box** (probe pass plus its trailing
reset), under `hCM` and `hlen`: same window as `schedCell_bounds` below. -/
theorem roundIdx_bound (C M : ℕ) (ds : List Bool) (hCM : M ≤ C)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (k : ℕ) (e : IdxEntry)
    (he : e ∈ roundIdx C M ds k) :
    (2 ≤ e.1.2.1 ∨ e.1.2.2 ≤ -7) ∧ (-3:ℤ) ≤ e.1.1 ∧ e.1.1 ≤ 32 * ((C:ℤ) + 2) + 1 := by
  simp only [roundIdx, List.mem_append] at he
  rcases he with hProbe | hReset
  · obtain ⟨hz, hxlo, hxhi⟩ := probeRow_bound C M ds hlen k e hProbe
    have hCM' : (M:ℤ) ≤ (C:ℤ) := by exact_mod_cast hCM
    exact ⟨Or.inr hz, by omega, by omega⟩
  · simp only [shiftEntries, List.mem_map] at hReset
    obtain ⟨u, hu, rfl⟩ := hReset
    have hn := tail_length_of_coupling M ds hlen k
    have hb := resetIdx_bound (rowParity k) (probeTail ds k).length u hu
    obtain ⟨hy, hxlo, hxhi⟩ := hb
    have hn' : ((probeTail ds k).length : ℤ) = (M:ℤ) + 1 := by exact_mod_cast hn
    have hx := rowOffsetKey_x C M ds hlen k
    have hy0 : (rowOffsetKey C M ds k).2.1 = 17 * ((k:ℤ) + 1) := by simp [rowOffsetKey]
    have hCM' : (M:ℤ) ≤ (C:ℤ) := by exact_mod_cast hCM
    have hk0 : (0:ℤ) ≤ (k:ℤ) := by exact_mod_cast Nat.zero_le k
    simp only [addKey]
    rw [hn'] at hxlo
    exact ⟨Or.inl (by omega), by omega, by omega⟩

/-- The chain plus every round up to (not including) generation `kk`. -/
theorem entryScheduleIdx_bound (C M : ℕ) (ds : List Bool) (hCM : M ≤ C)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) :
    ∀ (kk : ℕ) (e : IdxEntry), e ∈ entryScheduleIdx C M ds kk →
      (2 ≤ e.1.2.1 ∨ e.1.2.2 ≤ -7) ∧ (-3:ℤ) ≤ e.1.1 ∧ e.1.1 ≤ 32 * ((C:ℤ) + 2) + 1
  | 0, e, he => chainIdx_bound C M hCM e he
  | kk + 1, e, he => by
      simp only [entryScheduleIdx, List.mem_append] at he
      rcases he with h | h
      · exact entryScheduleIdx_bound C M ds hCM hlen kk e h
      · exact roundIdx_bound C M ds hCM hlen kk e h

/-- **Main result (step 3).** For every `C`, `M`, `ds` with `M ≤ C` and the
machine/word-length coupling `hlen`, every `SchedCell` satisfies the local
disjunction `y ≥ 2 ∨ z ≤ -7` and the x-window `[-3, 32*(C+2)+1]`. The upper
end matches the plan; the lower end corrects it from `32*(C-M)-1` to the
tight constant `-3` (see the file docstring). -/
theorem schedCell_bounds (C M : ℕ) (ds : List Bool) (hCM : M ≤ C)
    (hlen : (probeWord (rowWord ds 0)).length = M + 2) (q : Key) (hq : SchedCell C M ds q) :
    (2 ≤ q.2.1 ∨ q.2.2 ≤ -7) ∧ (-3:ℤ) ≤ q.1 ∧ q.1 ≤ 32 * ((C:ℤ) + 2) + 1 := by
  simp only [SchedCell, completeScheduleIdx, List.mem_map, List.mem_append] at hq
  obtain ⟨e, he, rfl⟩ := hq
  rcases he with h | h
  · exact entryScheduleIdx_bound C M ds hCM hlen (val ds) e h
  · obtain ⟨hz, hxlo, hxhi⟩ := probeRow_bound C M ds hlen (val ds) e h
    have hCM' : (M:ℤ) ≤ (C:ℤ) := by exact_mod_cast hCM
    exact ⟨Or.inr hz, by omega, by omega⟩

end Tile.Construction.Probe.ScheduleIdx



end

-- source: Tile.Construction.Model.ServiceInstallLayout
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.RetentionHome (Lz hz leg Leg.place Leg.landing vec place Site)

open Tile.Construction.Chain.RetentionCommit (dirOf face InCube at_ recv)

theorem destination_incoming (b : Macro) (s : Side) :
    destination (incoming b s) = b ∧ receivingSide (incoming b s) = s := by
  refine ⟨?_, opp_opp s⟩
  simp only [destination, incoming, Position.translate, sideStep_opp]
  abel

theorem Lz_nonneg (n : ℕ) : 0 ≤ Lz n := by unfold Lz; positivity

theorem hz_nonneg (n : ℕ) : 0 ≤ hz n := by unfold hz; positivity

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

end Tile.Construction.Model.ServiceInstallLayout



end

-- source: Tile.Construction.Model.ServiceModel
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceModel

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.ATAM.R5Service

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (place)

variable {SL : Type} [DecidableEq SL] {TT : Type}

theorem centred_at (n : ℕ) (q : Position 3) (w : Pt) :
    centred n q (Tile.Construction.Chain.RetentionCommit.at_ n q w) = w := by
  obtain ⟨w1, w2, w3⟩ := w
  simp [centred, Tile.Construction.Chain.RetentionCommit.at_,
      Tile.Construction.Chain.RetentionHome.vec]

end Tile.Construction.Model.ServiceModel



end

-- source: Tile.Construction.Chain.CrossSiteKinds
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSiteKinds

open Tile.Construction.Chain.RetentionHome (Site)

open Tile.Construction.Chain.CrossSplit (siteLeg)

open Tile.Construction.Chain.CrossSplit (passTemplates)

open Tile.Construction.Chain.TemplatesAll (genBoxes)

open Tile.Construction.Chain.RetentionHome (leg place)

open Tile.Construction.Model.ServiceInstallLayout (slice portOwn)

open Tile.Construction.Chain.Templates

open Tile.Construction.Chain.Footprint

/-- A crossing site's leg cannot be matched to a different generator role. -/
theorem siteLeg_role_kind (n : ℕ) (s : Site) {k : GenKind}
    (h : (siteLeg n s, k) ∈ chainRoles n) : k = siteTag s := by
  cases s <;>
    simp [siteTag, siteLeg, chainRoles, chain0, chain1, chain3,
      kinds0, kinds1, kinds3] at h ⊢ <;>
    tauto

/-- The actual pass template at a crossing site has exactly that site's
generated kind; no other generator family is hidden in its cell set. -/
theorem passTemplates_site_kind (n : ℕ) (s : Site) (i : ℤ)
    {u : Tile.Construction.Model.Scale.Pt}
    (hu : u ∈ (passTemplates n).cells s i) :
    u ∈ kindCells n (genBoxes n) (siteTag s) i := by
  change (∃ k, (siteLeg n s, k) ∈ chainRoles n ∧
    u ∈ kindCells n (genBoxes n) k i) at hu
  obtain ⟨k, hk, hv⟩ := hu
  rw [siteLeg_role_kind n s hk] at hv
  exact hv

end Tile.Construction.Chain.CrossSiteKinds



end

-- source: Tile.Construction.Chain.CrossSiteExact
section

set_option autoImplicit false

namespace Tile.Construction.Chain.CrossSiteExact

open Tile.Construction.Chain.RetentionHome (Site)

open Tile.Construction.Chain.CrossSplit (siteLeg passTemplates)

open Tile.Construction.Chain.CrossSiteKinds (siteTag passTemplates_site_kind)

open Tile.Construction.Chain.Footprint

open Tile.Construction.Chain.Templates

open Tile.Construction.Chain.TemplatesAll (genBoxes)

/-- The advertised generator role really occurs in the source's role table. -/
theorem siteRole_mem (n : ℕ) (s : Site) :
    (siteLeg n s, siteTag s) ∈ chainRoles n := by
  cases s <;>
    simp [siteTag, siteLeg, chainRoles, chain0, chain1, chain3,
      kinds0, kinds1, kinds3]

/-- Exact source membership at each of the five crossing sites, all n and
all legal or illegal pass indices alike (pass range is checked separately). -/
theorem passTemplates_cells_exact (n : ℕ) (s : Site) (i : ℤ)
    (u : Tile.Construction.Model.Scale.Pt) :
    u ∈ (passTemplates n).cells s i ↔
      u ∈ kindCells n (genBoxes n) (siteTag s) i := by
  constructor
  · exact passTemplates_site_kind n s i
  · intro hu
    change ∃ k, (siteLeg n s, k) ∈ chainRoles n ∧
      u ∈ kindCells n (genBoxes n) k i
    exact ⟨siteTag s, siteRole_mem n s, hu⟩

end Tile.Construction.Chain.CrossSiteExact



end

-- source: Tile.Construction.Model.ServiceSeam
section

set_option autoImplicit false

namespace Tile.Construction.Model.ServiceSeam

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Tdn.TDNPieceGenerated

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Passes.Tdn.KPass

open Tile.Construction.Passes.Tdn.KSep

open Tile.Construction.Passes.Tdn.Chain

open Tile.Construction.Chain.Chain (cp)

open Tile.Construction.Probe.RowReset (posCell)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.ATAM.R5Service (Edge)

/-- **Odd Q6SER**: a station's geometry is one of the seven and reads its bit. -/
theorem geo_odd (s : Tile.Construction.Prefix.Q6serGen.QState) : ∀ b,
    Tile.Construction.Prefix.Q6serGen.qgeoOf s b < 7 ∧
        geoBit (Tile.Construction.Prefix.Q6serGen.qgeoOf s b) = b := by
  cases s <;> intro b <;> cases b <;> decide

theorem cp_coords (j : ℤ) (q : Cell) :
    cp j q 0 = 32 * j + q.1 ∧ cp j q 1 = q.2.1 ∧ cp j q 2 = q.2.2 := by
  simp [cp, Tile.Construction.Chain.Chain.cellPos, Tile.Construction.Chain.Chain.addCell,
      Tile.Construction.Chain.Chain.col,
    Tile.Checker.TreeStock.pos]

end Tile.Construction.Model.ServiceSeam



end

-- source: Tile.Construction.Chain.RegionOwned
section

set_option autoImplicit false

namespace Tile.Construction.Chain.RegionOwned

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Intake.Lane (lanePt laneCell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.RetentionNotch (depthOf)

/-- The scale facts: `H = 17h + 170` and `17h ≥ 32L + 501`. -/
theorem scale_facts (n : ℕ) :
    Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 ∧ 32 * Lz n + 501 ≤ 17 * hz n ∧ 0 ≤
        Lz n ∧
      0 ≤ hz n := by
  have hH := Tile.Construction.Chain.RetentionHome.halfScale_eq n
  have hW := Tile.Construction.Chain.RetentionSeedLayout.half_ge_width n
  exact ⟨hH, by omega, Lz_nonneg n, hz_nonneg n⟩

variable {SL : Type} [DecidableEq SL] {TT : Type}

end Tile.Construction.Chain.RegionOwned



end

-- source: Tile.Construction.Intake.LaneExtra
section

set_option autoImplicit false

namespace Tile.Construction.Intake.LaneExtra

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Intake.Lane

open Tile.Construction.Seed.LaneVacant

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz vec)

open Tile.Construction.Chain.RetentionSeedLayout

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (mtail qtail wtail)

open Tile.Construction.Probe.Word (val probeWord rowWord)

@[simp] theorem keyPos_0 (q : Key) : keyPos q 0 = q.1 := rfl

@[simp] theorem keyPos_1 (q : Key) : keyPos q 1 = q.2.1 := rfl

@[simp] theorem keyPos_2 (q : Key) : keyPos q 2 = q.2.2 := rfl

variable {SL : Type}

theorem resetTail_box (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetTail p).all (yzBox 2) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := Tile.Construction.Prefix.Q6serGen.resetTail_cells he
    exact decide_eq_true ⟨h3, by omega, by omega, by omega⟩

theorem resetHead_box (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetHead p).all (yzBox 2) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := Tile.Construction.Prefix.Q6serGen.resetHead_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem colT_box (p : Tile.Construction.Prefix.Q6serGen.Parity) (s : Bool) :
    (Tile.Construction.Probe.Reset.colT p s).all (yzBox 2) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := colT_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem pgeomK_box (g : ℕ) :
    (pgeomK g).all (fun q => decide (-1 ≤ q.2.1 ∧ q.2.1 ≤ 30 ∧ -20 ≤ q.2.2 ∧ q.2.2 ≤ 20)) = true :=
  List.all_eq_true.mpr fun q hq => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := pgeomK_slab hq
    exact decide_eq_true ⟨h3, by omega, by omega, by omega⟩

theorem probePassIdx_yz (p : Tile.Construction.Prefix.Q6serGen.Parity) (v : Key)
    (s0 : Tile.Construction.Prefix.Q6serGen.PState)
    (word : List Bool) (e : IdxEntry) (he : e ∈ probePassIdx p v s0 word) :
    v.2.1 - 1 ≤ e.1.2.1 ∧ e.1.2.1 ≤ v.2.1 + 30 ∧ v.2.2 - 20 ≤ e.1.2.2 ∧
      e.1.2.2 ≤ v.2.2 + 20 := by
  have he' : e ∈ passKeys (fun s b => (Tile.Construction.Prefix.Q6serGen.pdelta s b).2)
      (fun s b => shiftEntries v ((pgeomK (Tile.Construction.Prefix.Q6serGen.pgeoOf p s b)).zip
          (Tile.Construction.Prefix.Q6serGen.pidx p s b)))
      (fun k => ((-32 * (k:ℤ), 0, 0) : Key)) s0 word := he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ := mem_passKeys _ _ _ s0 word e he'
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hg := fst_mem_zip _ _ u hu
  have hb := List.all_eq_true.mp (pgeomK_box (Tile.Construction.Prefix.Q6serGen.pgeoOf p s' b')) u.1
      hg
  simp only [decide_eq_true_eq] at hb
  simp only [addKey]
  omega

theorem resetIdx_yz (p : Tile.Construction.Prefix.Q6serGen.Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetIdx p n) :
    2 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 30 ∧ -20 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 20 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨w, hw, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_box p) w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [entryIdx, Tile.Construction.Chain.Chain.Entry.cell]
    omega
  · have he' : e ∈ passKeys (fun _ _ => false)
        (fun s _ => shiftEntries (Tile.Construction.Chain.Chain.col (-(n:ℤ)))
          ((Tile.Construction.Probe.Reset.colT p s).map entryIdx))
        (fun k => Tile.Construction.Chain.Chain.col k) true (List.replicate (n + 1) false) := hCols
    obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
      mem_passKeys _ _ _ true (List.replicate (n + 1) false) e he'
    simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at ht
    obtain ⟨w, hw, rfl⟩ := ht
    have hb := List.all_eq_true.mp (colT_box p s') w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [addKey, Tile.Construction.Chain.Chain.col, entryIdx,
        Tile.Construction.Chain.Chain.Entry.cell]
    omega
  · simp only [shiftEntries, List.map_map, Function.comp, List.mem_map] at hHead
    obtain ⟨w, hw, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_box p) w hw
    simp only [yzBox, decide_eq_true_eq] at hb
    simp only [addKey, Tile.Construction.Chain.Chain.col, entryIdx,
        Tile.Construction.Chain.Chain.Entry.cell]
    omega

end Tile.Construction.Intake.LaneExtra



end

-- source: Tile.Construction.Native.WritersFull
section

set_option autoImplicit false

namespace Tile.Construction.Native.WritersFull

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Chain.RetentionCommit (InStrip InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz Site leg PassTemplates)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Native.Writers (handOwn)

open Tile.Construction.Chain.Chain (cp)

open Tile.Construction.Model.ServiceSeam (qGeo isGuard cp_coords)

open Tile.Construction.Chain.RegionOwned (InLaneBox)

open Tile.Construction.Passes.Tdn.KSep (Kind kCells slotOK)

open Tile.Construction.Head.EvenTemplates (IsFinal tdnEven evenTemplates)

export Tile.Construction.Head.EvenTemplates (IsFinal tdnEven evenTemplates)

theorem tdnEven_sub (n : ℕ) {v : Pt} (hv : v ∈ tdnEven n) : v ∈
    Tile.Construction.Chain.Templates.tdnCells n := by
  obtain ⟨bb, w, u, hw, q, hq, rfl⟩ := hv
  exact ⟨false, bb, w, u, hw, q, hq, rfl⟩

section Shape

open Tile.Construction.Passes.Tdn.KPass

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Chain.TdnBox

end Shape

end Tile.Construction.Native.WritersFull



end

-- source: Tile.Construction.Passes.Tdn.StructJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.StructJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Tdm.North (sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift point)

open Tile.Construction.Passes.Tdn.Station (northBefore northAfter returnBefore returnAfter returnX outerShift)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove tile2L setFaceL MoveL readerTileL startTileL guideTileL forkTileL guidePieceL)

section Mirror

end Mirror

section Source

open Tile.Construction.Passes.Tdn.Station (localLab transitionLab bridgeLab)

theorem relabel_tile2N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) = Tile.Construction.Passes.Tdm.North.tile2 d₁ (g g₁) d₂
        (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Passes.Tdm.North.tile2]
  split_ifs <;> rfl

theorem relabel_tile3N (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) (d₃ : Direction 3) (g₃ : LL) :
    relabel g (tile3L d₁ g₁ d₂ g₂ d₃ g₃) =
      Tile.Construction.Passes.Tdm.North.tile3 d₁ (g g₁) d₂ (g g₂) d₃ (g g₃) := by
  funext e
  simp only [relabel, tile3L, Tile.Construction.Passes.Tdm.North.tile3]
  split_ifs <;> rfl

theorem relabel_setFace (g : LL → String) (t : PhysicalTile 3 LL) (d : Direction 3)
    (o : Option LL) :
    relabel g (setFaceL t d o) = Tile.Construction.Family.F0Tdm.withFace (relabel g t) d
        (o.map g) := by
  funext e
  simp only [relabel, setFaceL, Tile.Construction.Family.F0Tdm.withFace]
  split_ifs <;> rfl

theorem reader_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.reader j p b =
        (readerN b).map (relabelMove (spellN j p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdn.Station.reader, readerN, relabelMove, relabel_tile2N,
        relabel_tile3N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa] <;> rfl

theorem store_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.store j p b =
        (storeN p b).map (relabelMove (spellN j p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdn.Station.store, storeN, relabelMove, relabel_tile2N,
      spellN, spellBase, Tile.Construction.Passes.Tdn.Station.sa,
          Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell,
      Function.comp_def] <;> rfl

theorem returning_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.returning j p b =
        (returningN p b).map (relabelMove (spellN j p b)) := by
  simp only [Tile.Construction.Passes.Tdn.Station.returning, returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
  simp only [Tile.Construction.Passes.Tdn.Station.returnTile, returnTileN, relabel_tile2N]
  congr 1
  rw [apply_ite (spellN j p b)]
  rfl

theorem loTail_eq (j : Pass) (p : Bool) :
    Tile.Construction.Passes.Tdn.Station.loTail j p = (loTailN p).map
        (relabelMove (spellN j p false)) := by
  cases p <;> simp [Tile.Construction.Passes.Tdn.Station.loTail, loTailN, relabelMove,
      relabel_tile2N,
    spellN, spellBase] <;> rfl

/-- `lo` labels do not read the bit. -/
theorem loTail_eq' (j : Pass) (p b : Bool) :
    (loTailN p).map (relabelMove (spellN j p b)) =
      (loTailN p).map (relabelMove (spellN j p false)) := by
  cases p <;> simp [loTailN, relabelMove, relabel_tile2N, spellN, spellBase]

theorem rawNative_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.rawNative j p b =
        (rawNativeN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.rawNative, rawNativeN, reader_eq, store_eq, returning_eq,
    loTail_eq, ← loTail_eq' j p b]
  simp only [List.map_append]

theorem patchLo3_relabel (j : Pass) (p b : Bool) (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdn.Station.patchLo3 j p q (relabel (spellN j p b) t) =
      relabel (spellN j p b) (patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdn.Station.patchLo3 patchLo3N
  split_ifs
  · rw [relabel_setFace, relabel_setFace]
    rfl
  · rfl

/-- A spelled north17 bridge face edit is the spelling of the local edit. -/
theorem withFace_bridge (j : Pass) (p b : Bool) (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace (relabel (spellN j p b) t) d
        (some (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b k o)) =
      relabel (spellN j p b) (setFaceL t d (some (.bridge k o))) := by
  rw [relabel_setFace]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem nativeStation_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.Station.nativeStation j p b =
      (nativeStationN p b).map (relabelMove (spellN j p b)) := by
  rw [Tile.Construction.Passes.Tdn.Station.nativeStation, rawNative_eq, nativeStationN,
      List.flatMap_map,
    List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [Function.comp_apply, relabelMove]
  split_ifs <;>
    simp [relabelMove, withFace_bridge, patchLo3_relabel,
        Tile.Construction.Passes.Tdn.Station.bridge0,
      Tile.Construction.Passes.Tdn.Station.bridge1, bridge0N, bridge1N, relabel_tile2N, spellN,
          spellBase] <;>
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem outerBaseMove_relabel (j : Pass) (p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdn.Station.outerBaseMove j p b (relabelMove (spellN j p b) m) =
      relabelMove (spellN j p b) (outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  simp only [Tile.Construction.Passes.Tdn.Station.outerBaseMove, outerBaseMoveN, relabelMove]
  congr 1
  split_ifs <;> simp only [relabel_setFace] <;> rfl

theorem bridgeTile_relabel (j : Pass) (p b : Bool)
    (c : Tile.Construction.Passes.Tdn.Station.Crossing)
    (k : Fin 7) :
    relabel (spellN j p b) (bridgeTileN p b c k) = Tile.Construction.Passes.Tdn.Station.bridgeTile j
        p b c k := by
  cases c <;>
    simp only [bridgeTileN, Tile.Construction.Passes.Tdn.Station.bridgeTile,
        Tile.Construction.Passes.Tdn.Station.crossed] <;>
    split_ifs <;>
    simp only [shearBridgeTileN, Tile.Construction.Passes.Tdn.Station.shearBridgeTile,
        relabel_tile2N] <;> rfl

theorem orderedStation_eq (j : Pass) (p b : Bool) :
    srcOrderedStation j p b = (orderedStationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcOrderedStation, nativeStation_eq, orderedStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, outerBaseMove_relabel]
  have hpos : (relabelMove (spellN j p b) m).1 = m.1 := rfl
  rw [hpos]
  split_ifs <;>
    simp [srcNorthBridgeMoves, srcReturnBridgeMoves, northBridgeMovesN, returnBridgeMovesN,
      List.map_ofFn, Function.comp_def, relabelMove, bridgeTile_relabel]

theorem guide_eq (j : Pass) (p b : Bool) :
    srcGuide j p = guidePieceL.map (relabelMove (spellN j p b)) := by
  simp only [srcGuide, guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile, relabel,
      guideTileL]
  split_ifs
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming]
    split_ifs <;> rfl
  · simp only [Option.map_some, Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing]
    split_ifs <;> rfl
  · rfl

theorem fork_eq (j : Pass) (p b : Bool) :
    Tile.Construction.Passes.Tdn.GuideFork.forkTile j p = relabel (spellN j p b) forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdn.GuideFork.forkTile,
      Tile.Construction.Passes.Tdm.North.tile3, relabel, forkTileL]
  split_ifs <;> rfl

/-- **The positioned source station is the local station spelled**: for every
pass `j`, parity `p` and bit `b`. -/
theorem srcStation_eq (j : Pass) (p b : Bool) :
    srcStation j p b = (stationN p b).map (relabelMove (spellN j p b)) := by
  rw [srcStation, stationN, orderedStation_eq, guide_eq j p b, fork_eq j p b]
  simp [List.map_append, relabelMove]

end Source

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Lift.TdnTailStation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailStation

/-- The structural station follows precisely the old table's ordered cells.
The two Boolean parameters choose local geometry, not a stock or control
state census.  This is the local bridge for an arbitrary-word pass. -/
theorem station_cells (p b : Bool) :
    (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Passes.Tdn.KTables.stationCells p b := by
  cases p <;> cases b <;> decide +kernel

end Tile.Construction.Passes.Lift.TdnTailStation



end

-- source: Tile.Construction.Passes.Lift.TdnTailRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailRoute

/-- The legacy prefix includes precisely the typed tail and its fork. -/
theorem prefix_cells (p : Bool) :
    Tile.Construction.Passes.Tdn.RouteJ.TR.map (fun m =>
        Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Passes.Tdn.KTables.prefixCells p := by
  cases p <;> decide

/-- A legacy return segment is the typed lower path followed by the west
chain and fork, in the same order. -/
theorem segment_cells (p first : Bool) :
    (Tile.Construction.Passes.Tdn.RouteJ.LoR first ++ Tile.Construction.Passes.Tdn.RouteJ.WR).map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Passes.Tdn.KTables.segCells p first := by
  cases p <;> cases first <;> decide

/-- Both head lists include the final gate but exclude the next LU. -/
theorem head_cells (p : Bool) :
    Tile.Construction.Passes.Tdn.RouteJ.HR.map (fun m =>
        Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Passes.Tdn.KTables.headCells p := by
  cases p <;> decide

end Tile.Construction.Passes.Lift.TdnTailRoute



end

-- source: Tile.Construction.Passes.Lift.TdnTailRouteOrder
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailRouteOrder

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Annotation retains the complete ordered position list. -/
theorem annotated_cells (pr : Tile.Construction.Model.Scale.Pt)
    (ms : List Tile.Construction.Passes.Lift.Lift1RouteJ.MoveR) :
    (Tile.Construction.Passes.Tdn.RouteJ.annotateR pr ms).map
        Tile.Construction.Passes.Tdn.RouteJ.EntR.c = ms.map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) := by
  induction ms generalizing pr with
  | nil => rfl
  | cons m ms ih => simp only [Tile.Construction.Passes.Tdn.RouteJ.annotateR, List.map_cons, ih]

/-- A block shifted along the row has the shifted list of source cells. -/
theorem block_cells {L : Type} (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
    PhysicalTile 3 L)
    (x : ℤ) (es : List Tile.Construction.Passes.Tdn.RouteJ.EntR) :
    (es.map (Tile.Construction.Passes.Tdn.RouteJ.mvS M (x, 0, 0))).map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Chain.TableEqsLift.sxL x (es.map
          Tile.Construction.Passes.Tdn.RouteJ.EntR.c) := by
  simp only [List.map_map, Tile.Construction.Chain.TableEqsLift.sxL]
  apply List.map_congr_left
  intro e he
  change (e.c.1 + x, e.c.2.1 + 0, e.c.2.2 + 0) =
    (e.c.1 + x, e.c.2.1, e.c.2.2)
  simp only [add_zero]

/-- Suffix lengths, in source station order, are the descending range. -/
theorem suffix_indices (w : List Bool) :
    (Tile.Construction.Chain.TdmBox.sufStations w).map Prod.snd =
        (List.range w.length).reverse := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      simp only [Tile.Construction.Chain.TdmBox.sufStations, List.map_cons, List.length_cons,
        List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, ih]

/-- The segments over a word, read in source station order, are the segments over the
descending suffix lengths. -/
theorem segsOf_range (Q : Bool → List (ℤ × ℤ × ℤ)) (n : ℕ) (v : List Bool) :
    Tile.Construction.Chain.TableEqsLiftPass.segsOf Q n v =
      (List.range v.length).reverse.flatMap fun k : ℕ =>
        Tile.Construction.Chain.TableEqsLift.sxL (32 * (k : ℤ)) (Q (decide (k = n))) := by
  unfold Tile.Construction.Chain.TableEqsLiftPass.segsOf
  rw [← suffix_indices v, List.flatMap_map]

/-- Exact ordered route cells, in the station frame with the first station
at x=0.  Prefix and head include their forks/gate, but never the next LU. -/
theorem route_cells {L : Type} (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR →
    PhysicalTile 3 L)
    (p b : Bool) (w : List Bool) :
    (Tile.Construction.Passes.Tdn.RouteJ.routeBody M (w.length + 1)).map
        (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
      Tile.Construction.Chain.TableEqsLift.sxL (32 * (w.length : ℤ))
          (Tile.Construction.Passes.Tdn.KTables.prefixCells p) ++
      Tile.Construction.Chain.TableEqsLiftPass.segsOf (Tile.Construction.Passes.Tdn.KTables.segCells
          p) w.length (b :: w) ++
      Tile.Construction.Passes.Tdn.KTables.headCells p := by
  have hT : Tile.Construction.Passes.Tdn.RouteJ.eT.map Tile.Construction.Passes.Tdn.RouteJ.EntR.c =
      Tile.Construction.Passes.Tdn.KTables.prefixCells p :=
    (annotated_cells _ _).trans (Tile.Construction.Passes.Lift.TdnTailRoute.prefix_cells p)
  have hH : Tile.Construction.Passes.Tdn.RouteJ.eH.map Tile.Construction.Passes.Tdn.RouteJ.EntR.c =
      Tile.Construction.Passes.Tdn.KTables.headCells p :=
    (annotated_cells _ _).trans (Tile.Construction.Passes.Lift.TdnTailRoute.head_cells p)
  have hS (first : Bool) : (Tile.Construction.Passes.Tdn.RouteJ.eLo
      first ++ Tile.Construction.Passes.Tdn.RouteJ.eW).map
      Tile.Construction.Passes.Tdn.RouteJ.EntR.c =
      Tile.Construction.Passes.Tdn.KTables.segCells p first := by
    unfold Tile.Construction.Passes.Tdn.RouteJ.eLo Tile.Construction.Passes.Tdn.RouteJ.eW
    rw [List.map_append, annotated_cells, annotated_cells, ← List.map_append]
    exact Tile.Construction.Passes.Lift.TdnTailRoute.segment_cells p first
  have hseg : (Tile.Construction.Passes.Tdn.RouteJ.segG Tile.Construction.Passes.Tdn.RouteJ.eLo
      Tile.Construction.Passes.Tdn.RouteJ.eW M (w.length + 1) (w.length + 1)).map
      (fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) =
        Tile.Construction.Chain.TableEqsLiftPass.segsOf
            (Tile.Construction.Passes.Tdn.KTables.segCells p) w.length (b :: w) := by
    unfold Tile.Construction.Passes.Tdn.RouteJ.segG
    rw [List.map_flatMap, segsOf_range]
    simp only [List.length_cons, Tile.Construction.Passes.Tdn.RouteJ.sh32, block_cells, hS,
        Nat.add_right_cancel_iff]
  simp only [Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.map_append,
      Tile.Construction.Passes.Tdn.RouteJ.sh32]
  rw [block_cells, hT, block_cells, hH, hseg]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, mul_zero,
    Tile.Construction.Chain.TableEqsLift.sxL]
  have hzero : Tile.Construction.Chain.LiftOutBox.sx 0 = id := by
    funext c
    change (c.1 + 0, c.2.1, c.2.2) = c
    simp only [add_zero]
  rw [hzero, List.map_id]
  exact (List.append_assoc _ _ _).symm

end Tile.Construction.Passes.Lift.TdnTailRouteOrder



end

-- source: Tile.Construction.Native.ZoneTable
section

open Tile.Construction.Return.CdNativeJ (cdFullJ cellsK cdOff sh)

set_option autoImplicit false

namespace Tile.Construction.Native.ZoneTable

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Edge Cell)

open Tile.Construction.Chain.RetentionCommit (InCube at_)

open Tile.Construction.Chain.RetentionHome (Lz hz vec place Leg)

open Tile.Construction.Model.Scale (Pt rot rot1)

open Tile.Construction.Chain.Footprint (chainLegs ChainLeg kindBox stdBox dlyBox)

open Tile.Construction.Race (Race55Source.zp Race55Source.zm)

section Centre

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Centre

open Tile.Construction.Chain.Footprint (params yF T1 T31 T32 T33 chain0 chain1 chain3)

open Tile.Construction.Chain.RetentionCommit (InStrip recv dirOf)

open Tile.Construction.Model.ServiceInstallLayout (incoming destination destination_incoming)

section Selected2

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Selected2

section Carried

open Tile.Construction.Prefix.ReaderRetFrame (qFrame)

open Tile.Construction.Model.PayloadScale (r5C)

open Tile.Construction.Model.ServiceInstallLayout (opp)

variable {SL : Type} [DecidableEq SL] {U : System 3 SL}

end Carried

section TailCells

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

/-- `apexOff` stays in `x ∈ [-18, 0]`, `y ∈ [-37, -1]`. -/
theorem apexOff_bounds (k : Fin 55) :
    -18 ≤ apexOff k 0 ∧ apexOff k 0 ≤ 0 ∧ -37 ≤ apexOff k 1 ∧ apexOff k 1 ≤ -1 := by
  obtain ⟨k, hk⟩ := k
  unfold apexOff
  by_cases h : k ≤ 18 <;> simp [h] <;> omega

end TailCells

end Tile.Construction.Native.ZoneTable



end

-- source: Tile.Construction.Intake.TailRuns
section

open Tile.Construction.Return.RetNativeJ (rotD rotP claimPos)

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.unnecessarySeqFocus false

namespace Tile.Construction.Intake.TailRuns

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell Tile3)

section Coupling

open Tile.Construction.Probe.Word (val)

open Tile.Construction.Model.Params (paddedBitsLE)

/-- The value of padded little-endian digits. -/
theorem val_paddedBitsLE : ∀ (w v : ℕ), val (paddedBitsLE w v) = v % 2 ^ w
  | 0, v => by simp [paddedBitsLE, val, Nat.mod_one]
  | w + 1, v => by
      simp only [paddedBitsLE, val]
      rw [val_paddedBitsLE w (v / 2), pow_succ', Nat.mod_mul]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

/-- **The height fits its width** (the width fixed point). -/
theorem heightR5_lt (n : ℕ) : Tile.Construction.Model.Scale.heightR5 n < 2 ^
    (Tile.Construction.Model.Scale.widths n).2 := by
  have hf := congrArg Prod.snd (Tile.Construction.Model.Scale.widths_fixed n)
  simp only [Tile.Construction.Model.Scale.widthStep] at hf
  have hs := Nat.lt_size_self (Tile.Construction.Model.Scale.heightR5 n)
  have hle : Nat.size (Tile.Construction.Model.Scale.heightR5 n) ≤
      (Tile.Construction.Model.Scale.widths n).2 := by
    rw [← hf]; exact le_max_right _ _
  exact lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) hle)

/-- **The delivered probe digits encode the block height.** -/
theorem val_seedProbe (n : ℕ) :
    val (Tile.Construction.Seed.MacroSeedWord.seedProbe n) =
        Tile.Construction.Model.Scale.heightR5 n := by
  rw [Tile.Construction.Seed.MacroSeedWord.seedProbe, val_paddedBitsLE]
  exact Nat.mod_eq_of_lt (heightR5_lt n)

end Coupling

section Bridge

open Tile.Construction.Race.Race55Source (aIn aOut nativeTile)

open Tile.Construction.Intake.TailConcrete (apexOff apexTile)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

open Tile.Construction.Passes.Choice (Entry)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Bridge

end Tile.Construction.Intake.TailRuns



end

-- source: Tile.Construction.Intake.ProbeTailInTailNative
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ProbeTailInTailNative

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.ATAM.R5Service (Macro Side Tile3)

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word (val rowWord probeWord)

open Tile.Construction.Probe.RowFrame (rowParity probeTail)

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Seed.MacroSeedWord (seedProbe)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Model.Scale (Pt rot)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp)

/-- One fixed chain template per constructor case, including the exit X. -/
theorem chainTmpl_yz (k : CKind) :
    (chainTmpl k).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 55 ∧
        (-64 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 64)) = true :=
  List.all_eq_true.mpr fun e he => by
    have h := Tile.Construction.Chain.TemplateBoxes.chainTmpl_box k e he
    refine decide_eq_true ?_
    cases k <;>
      simp only [Tile.Construction.Chain.TemplateBoxes.InChainBox,
          Tile.Construction.Chain.TemplateBoxes.chainLo,
        Tile.Construction.Chain.TemplateBoxes.chainHi, Tile.Construction.Chain.Chain.Entry.cell]
            at h <;>
      omega

theorem resetTail_yz (p : Parity) :
    (resetTail p).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 32)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := resetTail_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem colT_yz (p : Parity) (s : Bool) :
    (colT p s).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 32)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := colT_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

theorem resetHead_yz (p : Parity) :
    (resetHead p).all (fun e => decide
      ((0 : ℤ) ≤ e.2.1 ∧ e.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ e.2.2.1 ∧ e.2.2.1 ≤ 32)) = true :=
  List.all_eq_true.mpr fun e he => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := resetHead_cells he
    exact decide_eq_true ⟨by omega, by omega, by omega, by omega⟩

/-- The eight probe geometries; all other geometry indices are empty. -/
theorem pgeomK_yz (g : ℕ) :
    (pgeomK g).all (fun q => decide
      ((-1 : ℤ) ≤ q.2.1 ∧ q.2.1 ≤ 38 ∧
        (-32 : ℤ) ≤ q.2.2 ∧ q.2.2 ≤ 32)) = true :=
  List.all_eq_true.mpr fun q hq => by
    obtain ⟨-, -, h3, h4, h5, h6⟩ := pgeomK_slab hq
    exact decide_eq_true ⟨h3, by omega, by omega, by omega⟩

/-- Column translations do not change either y or z. -/
theorem chainRouteIdx_yz :
    ∀ (parts : List (CKind × ℤ)) (e : IdxEntry),
      e ∈ chainRouteIdx parts →
      0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 55 ∧
        (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64
  | [], e, he => by simp [chainRouteIdx] at he
  | part :: parts, e, he => by
      simp only [chainRouteIdx, List.mem_append] at he
      rcases he with he | he
      · simp only [chainPieceIdx, List.mem_map] at he
        obtain ⟨t, ht, rfl⟩ := he
        have hb := List.all_eq_true.mp (chainTmpl_yz part.1) t ht
        simp only [decide_eq_true_eq] at hb
        simpa only [addKey, col, Entry.cell, zero_add] using hb
      · exact chainRouteIdx_yz parts e he

theorem chainIdx_yz (C M : ℕ) (e : IdxEntry)
    (he : e ∈ chainIdx C M) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 55 ∧
      (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64 := by
  unfold chainIdx at he
  exact chainRouteIdx_yz _ e he

/-- The arbitrary station-origin x shift is irrelevant to these bounds. -/
theorem probePassIdx_yz (p : Parity) (v : Key) (s : PState)
    (word : List Bool) (e : IdxEntry)
    (he : e ∈ probePassIdx p v s word) :
    v.2.1 - 1 ≤ e.1.2.1 ∧ e.1.2.1 ≤ v.2.1 + 38 ∧
      v.2.2 - 32 ≤ e.1.2.2 ∧ e.1.2.2 ≤ v.2.2 + 32 := by
  change e ∈ passKeys (fun s b => (pdelta s b).2)
    (fun s b => shiftEntries v
      ((pgeomK (pgeoOf p s b)).zip (pidx p s b)))
    (fun j => (-32 * (j : ℤ), 0, 0)) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (pgeomK_yz (pgeoOf p s' b'))
    u.1 (fst_mem_zip _ _ u hu)
  simp only [decide_eq_true_eq] at hb
  simp only [addKey]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- This works for any state and word, not just the reset's replicated word. -/
theorem resetColumnsIdx_yz (p : Parity) (n : ℕ) (s : Bool)
    (word : List Bool) (e : IdxEntry)
    (he : e ∈ resetColumnsIdx p n s word) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 38 ∧
      (-32 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 32 := by
  change e ∈ passKeys (fun _ _ => false)
    (fun s _ => shiftEntries (col (-(n : ℤ)))
      ((colT p s).map entryIdx))
    (fun j => col j) s word at he
  obtain ⟨j, hj, s', b', t, ht, rfl⟩ :=
    mem_passKeys _ _ _ s word e he
  simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  have hb := List.all_eq_true.mp (colT_yz p s') u hu
  simp only [decide_eq_true_eq] at hb
  simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

theorem resetIdx_yz (p : Parity) (n : ℕ) (e : IdxEntry)
    (he : e ∈ resetIdx p n) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 38 ∧
      (-32 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 32 := by
  simp only [resetIdx, List.mem_append] at he
  rcases he with (hTail | hCols) | hHead
  · simp only [List.mem_map] at hTail
    obtain ⟨u, hu, rfl⟩ := hTail
    have hb := List.all_eq_true.mp (resetTail_yz p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [entryIdx, Entry.cell] using hb
  · exact resetColumnsIdx_yz p n true (List.replicate (n + 1) false) e hCols
  · simp only [shiftEntries, List.map_map, Function.comp_def, List.mem_map] at hHead
    obtain ⟨u, hu, rfl⟩ := hHead
    have hb := List.all_eq_true.mp (resetHead_yz p) u hu
    simp only [decide_eq_true_eq] at hb
    simpa only [addKey, col, entryIdx, Entry.cell, zero_add] using hb

/-- A row begins at y = 17*(k+1), z = -14. No length coupling is needed. -/
theorem probeRow_yz (C M : ℕ) (ds : List Bool) (k : ℕ) (e : IdxEntry)
    (he : e ∈ probePassIdx (rowParity k) (rowOffsetKey C M ds k)
      pInitial (probeWord (rowWord ds k))) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * (k : ℤ) + 55 ∧
      (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64 := by
  have hb := probePassIdx_yz (rowParity k) (rowOffsetKey C M ds k)
    pInitial (probeWord (rowWord ds k)) e he
  simp only [rowOffsetKey] at hb
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem roundIdx_yz (C M : ℕ) (ds : List Bool) (k : ℕ) (e : IdxEntry)
    (he : e ∈ roundIdx C M ds k) :
    0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * (k : ℤ) + 55 ∧
      (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64 := by
  simp only [roundIdx, List.mem_append] at he
  rcases he with hProbe | hReset
  · exact probeRow_yz C M ds k e hProbe
  · simp only [shiftEntries, List.mem_map] at hReset
    obtain ⟨u, hu, rfl⟩ := hReset
    have hb := resetIdx_yz (rowParity k) (probeTail ds k).length u hu
    simp only [addKey, rowOffsetKey]
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem entryScheduleIdx_yz (C M : ℕ) (ds : List Bool) :
    ∀ (k : ℕ) (e : IdxEntry), e ∈ entryScheduleIdx C M ds k →
      0 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 17 * (k : ℤ) + 55 ∧
        (-64 : ℤ) ≤ e.1.2.2 ∧ e.1.2.2 ≤ 64
  | 0, e, he => by
      simpa only [Nat.cast_zero, mul_zero, zero_add] using chainIdx_yz C M e he
  | k + 1, e, he => by
      simp only [entryScheduleIdx, List.mem_append] at he
      rcases he with h | h
      · obtain ⟨hy0, hy1, hz0, hz1⟩ := entryScheduleIdx_yz C M ds k e h
        exact ⟨hy0, by omega, hz0, hz1⟩
      · obtain ⟨hy0, hy1, hz0, hz1⟩ := roundIdx_yz C M ds k e h
        exact ⟨hy0, by omega, hz0, hz1⟩

/-- The missing y upper bound, together with both y/z lower bounds. -/
theorem schedCell_yz (C M : ℕ) (ds : List Bool) (q : Key)
    (hq : SchedCell C M ds q) :
    0 ≤ q.2.1 ∧ q.2.1 ≤ 17 * (val ds : ℤ) + 55 ∧
      (-64 : ℤ) ≤ q.2.2 ∧ q.2.2 ≤ 64 := by
  simp only [SchedCell, completeScheduleIdx, List.mem_map, List.mem_append] at hq
  obtain ⟨e, he, rfl⟩ := hq
  rcases he with h | h
  · exact entryScheduleIdx_yz C M ds (val ds) e h
  · exact probeRow_yz C M ds (val ds) e h

/-- Transport physical-schedule membership without evaluating that schedule. -/
theorem schedCell_of_complete_mem (S : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (C M : ℕ) (ds : List Bool) {pl : S.Placement}
    (hpl : pl ∈ Tile.Construction.Probe.RowsRegionalComplete.completeSchedule S C M ds) :
    SchedCell C M ds (keyPos pl.position) := by
  have hm : (keyPos pl.position, pl.tile) ∈
      (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule S C M ds).map
        (fun p => (keyPos p.position, p.tile)) :=
    List.mem_map.mpr ⟨pl, hpl, rfl⟩
  rw [completeSchedule_eq_idx S C M ds] at hm
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hm
  change keyPos pl.position ∈ (completeScheduleIdx C M ds).map Prod.fst
  exact List.mem_map.mpr ⟨e, he, congrArg Prod.fst heq⟩

theorem seedProbe_coupling (n : ℕ) :
    (probeWord (rowWord (seedProbe n) 0)).length = r5M n + 2 := by
  simp only [Tile.Construction.Probe.Word.probeRow_length,
      Tile.Construction.Seed.MacroSeedWord.seedProbe,
    Tile.Construction.Model.Params.paddedBitsLE_length, Tile.Construction.Model.PayloadScale.r5M]
  omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Intake.ProbeTailInTailNative



end

-- source: Tile.Construction.Return.CdCoherence
section

open Tile.Construction.Return.RetNativeJ (rotP rotD retFrame claimPos)

set_option autoImplicit false

namespace Tile.Construction.Return.CdCoherence

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.CdNativeJ

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.QT (rhoPow)

open Tile.ATAM.R5Service (Macro)

/-- Station origins of the SELECT row: `origin j = (-32 j, 0, 0)`. -/
theorem origin_eq (Dt : Tile.Construction.Select.Select.Data) :
    ∀ j : ℕ, Dt.driver.origin j = ![-(32 * (j : ℤ)), 0, 0]
  | 0 => by
    funext i; fin_cases i <;> rfl
  | j + 1 => by
    show Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0) (Dt.driver.origin j) = _
    rw [origin_eq Dt j]
    funext i
    fin_cases i <;> simp [Position.translate, Tile.Construction.Select.Select.pos] <;> ring

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

section Spelling

open Tile.Construction.Labels.CDprime

open Tile.Construction.Return.Generated (inventoryTileAt cprimeIn)

end Spelling

end Tile.Construction.Return.CdCoherence



end

-- source: Tile.Construction.Reset.TailHead
section

set_option autoImplicit false

namespace Tile.Construction.Reset.TailHead

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform
    Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory

theorem resetTail_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetTail p =
      (List.finRange 13).map (tailEntry p) ++ [forkEntry p true] := by
  cases p <;> rfl

theorem resetHead_entries (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    Tile.Construction.Prefix.Q6serGen.resetHead p =
      (List.finRange 51).map (headEntry p) := by
  cases p <;> rfl

theorem tail_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    (renderEntry (tailEntry p i)).1 = (tailSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

theorem head_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    (renderEntry (headEntry p i)).1 = (headSourceMove p i).1 := by
  cases p <;> fin_cases i <;>
    funext axis <;> fin_cases axis <;> rfl

theorem fork_position (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    (renderEntry (forkEntry p first)).1 =
      (forkSourceMove p first).1 := by
  cases first <;> cases p <;>
    funext axis <;> fin_cases axis <;> rfl

/-- Six-face equality for all thirteen actual serial tail occurrences.
The fourteenth numeric row is separately proved to be the first fork. -/
theorem tail_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 13) :
    rawTail p i = Tile.Construction.Prefix.ProbeResetLN.faces (tailRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- All 51 actual head rows, including the last opposite-parity launch. -/
theorem head_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 51) :
    rawHead p i = Tile.Construction.Prefix.ProbeResetLN.faces (headRole p i) := by
  cases p <;> fin_cases i <;> decide +kernel

/-- Both fork classes in the existing Probe source grammar. -/
theorem fork_numeric_spell (p : Tile.Construction.Prefix.Q6serGen.Parity) (first : Bool) :
    rawFork p first = Tile.Construction.Prefix.ProbeResetLN.faces (forkRole p first) := by
  cases p <;> cases first <;> decide +kernel

/-- Ordered original 14-entry tail, not a fictitious 13-entry reset. -/
theorem numeric_tail_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetTail p).map renderEntry =
      (List.finRange 13).map (tailSourceMove p) ++
        [forkSourceMove p true] := by
  rw [resetTail_entries, List.map_append, List.map_map, List.map_singleton]
  have hs :
      (List.finRange 13).map (renderEntry ∘ tailEntry p) =
        (List.finRange 13).map (tailSourceMove p) := by
    apply List.map_congr_left
    intro i _
    exact Prod.ext (tail_position p i) (tail_numeric_spell p i)
  have hf : renderEntry (forkEntry p true) = forkSourceMove p true :=
    Prod.ext (fork_position p true) (fork_numeric_spell p true)
  rw [hs, hf]

theorem numeric_head_source_list (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetHead p).map renderEntry =
      (List.finRange 51).map (headSourceMove p) := by
  rw [resetHead_entries, List.map_map]
  apply List.map_congr_left
  intro i _
  exact Prod.ext (head_position p i) (head_numeric_spell p i)

theorem renderEntry_atE (v : Tile.Construction.Chain.Chain.Cell)
    (e : Tile.Construction.Chain.Chain.Entry) :
    renderEntry (Tile.Construction.Chain.Chain.atE v e) =
      translateMove (Tile.Construction.Chain.Chain.cellPos v) (renderEntry e) := by
  unfold renderEntry
  rw [Tile.Construction.Chain.Chain.dec_atE]
  rfl

theorem numeric_head_source_list_atE (v : Tile.Construction.Chain.Chain.Cell)
    (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    ((Tile.Construction.Prefix.Q6serGen.resetHead p).map (Tile.Construction.Chain.Chain.atE v)).map
        renderEntry =
      ((List.finRange 51).map (headSourceMove p)).map
        (translateMove (Tile.Construction.Chain.Chain.cellPos v)) := by
  calc
    _ = ((Tile.Construction.Prefix.Q6serGen.resetHead p).map renderEntry).map
        (translateMove (Tile.Construction.Chain.Chain.cellPos v)) := by
      simp only [List.map_map, Function.comp_def, renderEntry_atE]
    _ = _ := by rw [numeric_head_source_list]

end

end Tile.Construction.Reset.TailHead



end

-- source: Tile.Construction.Passes.Lift.TdnTailTraceGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.TdnTailTraceGeometry

open Tile.ATAM Tile.Geometry

/-- The TDN position schedule has this exact ordered local geometry, independently of
the base. (The numeric pass `fullSched` places these positions:
`original_cells`, module `R5TdnNumericBridge`.) -/
theorem fullCells_local (p b : Bool) (w : List Bool) (u : Position 3) :
    (Tile.Construction.Passes.Tdn.KPass.fullCells p b w u).map
        (Tile.Construction.Chain.TdnBox.legLocal w u) = cells p b w := by
  rw [← Tile.Construction.Chain.TdmBox.tdmSched_eq_fullCells]
  exact Tile.Construction.Chain.TableEqsLiftPass.tdm_local_eq p b w u

end Tile.Construction.Passes.Lift.TdnTailTraceGeometry



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



end

-- source: Tile.Construction.Probe.TailSim
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailCellSim

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem renderMove_fst (s : Fin 4) (L : List (PhysicalMove 3 String)) :
    (L.map (renderMove s)).map Prod.fst = L.map Prod.fst := by
  simp only [List.map_map, Function.comp_def, renderMove]

theorem tailMovesS_pos (s : Fin 4) (p : Parity) :
    (tailMovesS s p).map Prod.fst = (Tile.Construction.Probe.Reset.tailMoves p).map Prod.fst := by
  unfold tailMovesS Tile.Construction.Probe.Reset.tailMoves
  rw [renderMove_fst, ← Tile.Construction.Reset.TailHead.numeric_tail_source_list]
  simp only [mv, List.map_map, Function.comp_def]
  rfl

theorem headMovesS_pos (s : Fin 4) (p : Parity) (n : ℕ) :
    (headMovesS s p n).map Prod.fst = (Tile.Construction.Probe.Reset.headMoves p n).map
        Prod.fst := by
  have h := congrArg (List.map Prod.fst)
    (Tile.Construction.Reset.TailHead.numeric_head_source_list_atE (col (-(n : ℤ))) p)
  simp only [List.map_map, Function.comp_def] at h
  unfold headMovesS Tile.Construction.Probe.Reset.headMoves
  simp only [mv, atL, List.map_map, Function.comp_def]
  have e1 : ∀ x : Fin 51,
      (translateMove (cellPos (col (-(n : ℤ))))
        (renderMove s (Tile.Construction.Reset.TailHead.headSourceMove p x))).1 =
      (translateMove (cellPos (col (-(n : ℤ))))
        (Tile.Construction.Reset.TailHead.headSourceMove p x)).1 := fun _ => rfl
  simp only [e1]
  rw [← h]
  rfl

theorem placements_pos {S : System 3 String}
    {SN : System 3 Tile.Construction.Prefix.Q6serGen.Label}
    (L : List (PhysicalMove 3 String)) (LN : List (PhysicalMove 3
        Tile.Construction.Prefix.Q6serGen.Label))
    (h : L.map Prod.fst = LN.map Prod.fst) :
    (L.map (Move.toPlacement S)).map (·.position) =
      (LN.map (Move.toPlacement SN)).map (·.position) := by
  simpa only [List.map_map, Function.comp_def, Move.toPlacement_position] using h

/-- **The structural reset has the cells of the numeric reset.** -/
theorem resetScheduleS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (p : Parity) (n : ℕ) :
    (resetScheduleS S s p n).map (·.position) =
      (Tile.Construction.Probe.Reset.resetSchedule SN p n).map (·.position) := by
  unfold resetScheduleS Tile.Construction.Probe.Reset.resetSchedule
  simp only [List.map_append]
  rw [placements_pos _ _ (tailMovesS_pos s p), placements_pos _ _ (headMovesS_pos s p n)]
  congr 2
  exact (resetSim s p n).passSchedule_positions S SN true _

theorem resetScheduleAtS_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (v : Position 3) (s : Fin 4) (p : Parity) (r : ℕ) :
    (resetScheduleAtS S v s p r).map (·.position) =
      (Tile.Construction.Probe.RowLedger.resetScheduleAt SN v p r).map (·.position) := by
  unfold resetScheduleAtS Tile.Construction.Probe.RowLedger.resetScheduleAt
  have h := congrArg (List.map (Position.translate v)) (resetScheduleS_positions S SN s p r)
  simpa only [List.map_map, Function.comp_def] using h

end Tile.Construction.Probe.TailSim



end

-- source: Tile.Construction.Probe.TailSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSchedule

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Probe.TailSim

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Model.ServiceInstallLayout (incoming)

open Tile.Construction.Model.PayloadScale (r5C r5M)

noncomputable section

theorem sourceState_pInitial :
    Tile.Construction.Passes.Lift.ProbeState.sourceState
        Tile.Construction.Prefix.Q6serGen.pInitial =
        Tile.Construction.Prefix.ProbeState.State.head := rfl

theorem rowSchedule_positions (S : System 3 String)
    (SN : System 3 Tile.Construction.Prefix.Q6serGen.Label)
    (s : Fin 4) (n m : ℕ) (ds : List Bool) (k : ℕ) (w : List Bool) :
    ((rowDriverS s n m ds k).passSchedule S Tile.Construction.Prefix.ProbeState.State.head w).map
        (·.position) =
      ((Tile.Construction.Probe.RowFrame.rowDriver n m ds k).passSchedule SN
          Tile.Construction.Prefix.Q6serGen.pInitial w).map
        (·.position) := by
  rw [← sourceState_pInitial]
  exact (rowSim s n m ds k).passSchedule_positions S SN Tile.Construction.Prefix.Q6serGen.pInitial w

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Probe.TailSchedule



end

-- source: Tile.Construction.Invariant.SourceAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.SourceAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- An ancestor is not later. -/
theorem anc_rank_le {a b : history.NonseedOccurrence} (h : Anc raw a b) :
    history.rank a ≤ history.rank b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => exact le_trans ih (Nat.le_of_lt (parentOf_rank_lt hbc))

end

end Tile.Construction.Invariant.SourceAncestry



end

-- source: Tile.Construction.Invariant.RootOwnership
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.RootOwnership

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- A bounded signed cell placed in block `q` has exactly its signed
coordinates as centred coordinates. -/
theorem centred_cellOf_blockOff (n : ℕ) (q w : Position 3)
    (hw : Tile.Construction.Select.Sites.Bounded n w) :
    Tile.Construction.Model.ServiceModel.centred n q (Blocks.cellOf
        (Tile.Construction.Model.Repr.blockScale n) q (Tile.Construction.Model.Repr.blockOff n w)) =
      (w 0, w 1, w 2) := by
  simp only [Tile.Construction.Model.ServiceModel.centred, Blocks.cellOf]
  rw [Tile.Construction.Select.Sites.blockOff_coe_of_bounded hw 0,
      Tile.Construction.Select.Sites.blockOff_coe_of_bounded hw 1,
    Tile.Construction.Select.Sites.blockOff_coe_of_bounded hw 2]
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- The decoder centre cell is at depth `halfScale ≥ 170` from every face. -/
theorem centre_deepIn (n : ℕ) (q : Position 3) :
    DeepIn n q (Blocks.cellOf (Tile.Construction.Model.Repr.blockScale n) q
        (Tile.Construction.Model.Repr.centerOff n)) := by
  have hH := Tile.Construction.Chain.RetentionCommit.half_ge n
  have hb : Tile.Construction.Select.Sites.Bounded n
      (Tile.Construction.Race.Generated.pos 0 0 (-14)) := by
    intro i
    fin_cases i <;> simp [Tile.Construction.Race.Generated.pos] <;> omega
  intro f
  rw [centerOff_eq, centred_cellOf_blockOff n q _ hb]
  fin_cases f <;> simp [Tile.Construction.Native.RetentionNotch.depthOf,
                      Tile.Construction.Race.Generated.pos] <;> omega

section Layout

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Layout

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The slice embedding is injective (it has a left inverse). -/
theorem embed_injective : Function.Injective (Tile.Construction.Encoding.GridLayout.slice.embed) :=
  Tile.Construction.Encoding.GridLayout.slice.project_embed.injective

end

end Tile.Construction.Invariant.RootOwnership



end

-- source: Tile.Construction.Take.Address
section

set_option autoImplicit false

namespace Tile.Construction.Take.Address

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

/-- The station origin of column `col` of a CBP row is `(32 col, 0, 0)`. -/
theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (len col : Nat) (h : col < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len col =
        ![32 * (col : ℤ), 0, 0] := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin
  dsimp only
  rw [Tile.Construction.Return.CdCoherence.origin_eq,
      Tile.Construction.Return.CdCoherence.origin_eq]
  funext i
  fin_cases i <;> simp [Position.translate] <;> omega

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)

end Tile.Construction.Take.Address



end

-- source: Tile.Construction.Intake.ReceiverCube
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ReceiverCube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every cell of the complete numeric P5 chronology (chain, all continuing
generations and the terminal row) has coarse chain-frame bounds
(`Tile.Construction.Probe.TailScheduleBounds.schedCell_bounds`,
`Tile.Construction.Intake.ProbeTailInTailNative.schedCell_yz`). -/
theorem complete_bounds (n : ℕ) {p : Position 3}
    (hp : p ∈ (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule
        Tile.Construction.Probe.Instance.probeSystem
      (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe n)).map
        (·.position)) :
    (-100 ≤ p 0 ∧ p 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 60) ∧
      (-100 ≤ p 1 ∧ p 1 ≤ 17 * Tile.Construction.Chain.RetentionHome.hz n + 100) ∧
          (-100 ≤ p 2 ∧ p 2 ≤ 100) := by
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hp
  have hcell := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_of_complete_mem _ _ _ _ hpl
  have hb := Tile.Construction.Probe.ScheduleIdx.schedCell_bounds _ _ _
      (Tile.Construction.Model.PayloadScale.r5M_le_r5C n)
    (Tile.Construction.Intake.ProbeTailInTailNative.seedProbe_coupling n) _ hcell
  have hyz := Tile.Construction.Intake.ProbeTailInTailNative.schedCell_yz _ _ _ _ hcell
  rw [Tile.Construction.Intake.TailRuns.val_seedProbe] at hyz
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two n
  simp only [Tile.Construction.Probe.ScheduleIdx.keyPos] at hb hyz
  unfold Tile.Construction.Chain.RetentionHome.Lz Tile.Construction.Chain.RetentionHome.hz
  push_cast [← hC]
  omega

/-- Each continuing generation lies inside every later entry schedule. -/
theorem round_sub_entry (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) :
    ∀ j k, k < j → ∀ pl ∈ Tile.Construction.Probe.TailSchedule.roundScheduleS S s C M ds k,
      pl ∈ Tile.Construction.Probe.TailSchedule.entryScheduleS S s C M ds j
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | j + 1, k, h => by
    intro pl hpl
    simp only [Tile.Construction.Probe.TailSchedule.entryScheduleS, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Or.inl (round_sub_entry S s C M ds j k h pl hpl)
    · exact Or.inr hpl

/-- A structural complete-schedule position is a coarse lane point. -/
theorem completeS_bounds (n : ℕ) (S : System 3 String) (s : Fin 4) {p : Position 3}
    (hp : p ∈ (Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe n)).map (·.position)) :
    (-100 ≤ p 0 ∧ p 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 60) ∧
      (-100 ≤ p 1 ∧ p 1 ≤ 17 * Tile.Construction.Chain.RetentionHome.hz n + 100) ∧
          (-100 ≤ p 2 ∧ p 2 ≤ 100) := by
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions S
      Tile.Construction.Probe.Instance.probeSystem] at hp
  exact complete_bounds n hp

/-- A probe row at most the terminal generation is part of the complete chronology. -/
theorem probe_mem_completeS (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) (k : ℕ)
    (hk : k < Tile.Construction.Probe.Word.val ds + 1) (pl : S.Placement)
    (hpl : pl ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS s C M ds k).passSchedule S
      Tile.Construction.Prefix.ProbeState.State.head (Tile.Construction.Probe.Word.probeWord
          (Tile.Construction.Probe.Word.rowWord ds k))) :
    pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s C M ds := by
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
  · refine List.mem_append_left _ (round_sub_entry S s C M ds _ k h pl ?_)
    unfold Tile.Construction.Probe.TailSchedule.roundScheduleS
    exact List.mem_append_left _ hpl
  · exact List.mem_append_right _ hpl

/-- A reset below the terminal generation is part of the complete chronology. -/
theorem reset_mem_completeS (S : System 3 String) (s : Fin 4) (C M : ℕ) (ds : List Bool) (k : ℕ)
    (hk : k < Tile.Construction.Probe.Word.val ds) (pl : S.Placement)
    (hpl : pl ∈ Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS S
        (Tile.Construction.Probe.RowFrame.rowOffset C M ds k) s
      (Tile.Construction.Probe.RowFrame.rowParity k) (Tile.Construction.Probe.RowFrame.probeTail ds
          k).length) :
    pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS S s C M ds := by
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  refine List.mem_append_left _ (round_sub_entry S s C M ds _ k hk pl ?_)
  unfold Tile.Construction.Probe.TailSchedule.roundScheduleS
  exact List.mem_append_right _ hpl

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

/-- The source station origin of column `j` is `32 j` east of the first station. -/
theorem q6_station_coords (L j : ℕ) (hj : j < L) (p : Position 3) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 0 =
        p 0 + 32 * j ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 1 =
        p 1 ∧
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver L j) p 2 =
        p 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, L = j + 1 + k := ⟨L - j - 1, by omega⟩
  have e1 : j + 1 + k - 1 = j + k := by omega
  have e2 : j + k - j = k := by omega
  unfold Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
  rw [e1, e2]
  refine ⟨?_,?_,?_⟩ <;>
    simp only [Position.translate_apply, Pi.neg_apply,
        Tile.Construction.Passes.Driver.Driver.origin_apply] <;>
    simp [Tile.Construction.Prefix.PrefixReader.q6serDriver, Tile.Checker.TreeStock.pos] <;> ring

end Q6

end

end Tile.Construction.Intake.ReceiverCube



end

-- source: Tile.Construction.Progress.CaseHeadNoClaim
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseHeadNoClaim

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_intakeRoles (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (h : IsIntake r) : r ∈ intakeRoles hcode hseed c := by
  unfold intakeRoles
  cases r with
  | q6 column i =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ ?_)))
    exact List.mem_flatMap.mpr ⟨column,List.mem_finRange _,
      List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩
  | chain i =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ ?_)))
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  | probe row i =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact List.mem_flatMap.mpr ⟨row,List.mem_finRange _,
      List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)⟩
  | reset row i =>
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    refine List.mem_flatMap.mpr ⟨row.castSucc,List.mem_finRange _,List.mem_append_right _ ?_⟩
    unfold resetRolesAt
    rw [dif_pos (show row.castSucc.val < c.height from row.isLt)]
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  | apex i =>
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  | claim => exact List.mem_append_right _ (List.mem_singleton_self _)
  | ret i => exact h.elim
  | cd i => exact h.elim

end

end Tile.Construction.Progress.CaseHeadNoClaim



end

-- source: Tile.Construction.Intake.Bands
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Bands

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A lane point of the context is the centred point of the turned lane offset. -/
theorem place_eq_at (context : ReceiverContext code) (q : Position 3) :
    context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
        context.receiver)
      (rotSide (opp context.side) (gX code.tiles.length + q 0 + 1,
        gY code.tiles.length + q 1 - 1, q 2)) := by
  unfold ReceiverContext.place Tile.Construction.Intake.Lane.laneCell
      Tile.Construction.Intake.Lane.lanePt
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1]
  rfl

/-- The APEX rotation `rotP 2 s` on a flat offset is the lane turn `rotSide (opp s)`. -/
theorem rotP_flat (s : Fin 4) (a : Position 3) (ha : a 2 = 0) :
    ((Tile.Construction.Return.RetNativeJ.rotP 2 s a 0,
        Tile.Construction.Return.RetNativeJ.rotP 2 s a 1, Tile.Construction.Return.RetNativeJ.rotP 2
        s a 2 - 14) :
        Tile.Construction.Model.Scale.Pt) = rotSide (opp s) (a 0, a 1, -14) := by
  fin_cases s <;>
    simp [Tile.Construction.Return.RetNativeJ.rotP, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.comp, Tile.Construction.Native.QT.rho,
      QuarterTurn.rotatePosition, opp, rotSide, ha]

/-- Members of `I(c)` are intake roles. -/
theorem isIntake_of_mem (context : ReceiverContext code) (r : ReceiverRole hcode hseed context)
    (h : r ∈ intakeRoles hcode hseed context) : IsIntake r := by
  cases r with
  | ret index =>
    exfalso
    unfold intakeRoles resetRolesAt at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at h
    rcases h with (((⟨_, _, h⟩ | ⟨_, h⟩) | ⟨row, h⟩) | ⟨_, h⟩) | h
    · cases h
    · cases h
    · split_ifs at h <;> simp_all
    · cases h
    · cases h
  | cd index =>
    exfalso
    unfold intakeRoles resetRolesAt at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
      List.mem_singleton] at h
    rcases h with (((⟨_, _, h⟩ | ⟨_, h⟩) | ⟨row, h⟩) | ⟨_, h⟩) | h
    · cases h
    · cases h
    · split_ifs at h <;> simp_all
    · cases h
    · cases h
  | _ => trivial

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Dispatch.Cube
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Dispatch.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render recsFrom recSyms segsOf segSyms flagSyms cbSyms preSyms postSyms Sym)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

section Lengths

end Lengths

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem columnOrigin_coords (len c : ℕ) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.columnOrigin len c = ![32 * (c : ℤ), 0, 0] := by
  rw [← Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq 0 false,
    Tile.Construction.Take.Address.cbpStationOrigin_eq _ _ _ _ hc]

section CBP

variable {root : Root} (h : AnchoredRoot code hcode hseed root)
  (phase : Fin (root.content.n+1))

include h

end CBP

section FUP

variable {root : Root} (h : AnchoredRoot code hcode hseed root) (pass : Fin 9)

include h

end FUP

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Fan.Route (segmentPiece lowerCorners lowerPoints routeColumn point tailPoints tailPiece serialPiece headPoints)

section FAN

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

end FAN

end Tile.Construction.Dispatch.Cube



end

end

-- source: Tile.Construction.Passes.Out.OutgoingParity
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingParity

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Delay.Generation

open Tile.Construction.Passes.Delay.Control (Parity uniformLaunch)

theorem oddB_add (a b : ℕ) : oddB (a + b) = xor (oddB a) (oddB b) := by
  unfold oddB
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

theorem oddB_succ (m : ℕ) : oddB (m + 1) = !oddB m := by
  rw [oddB_add]; cases oddB m <;> rfl

/-- `parAt p m = p ⊕ [m odd]`. -/
theorem parAt_eq (p : Bool) (m : ℕ) : Tile.Construction.Passes.Fup.Stage.parAt p m =
    xor p (oddB m) := by
  induction m generalizing p with
  | zero => simp [Tile.Construction.Passes.Fup.Stage.parAt, oddB]
  | succ m ih =>
      rw [Tile.Construction.Passes.Fup.Stage.parAt, ih, oddB_succ]
      cases p <;> cases oddB m <;> rfl

theorem flips_append (l l' : List Arm) : flips (l ++ l') = flips l + flips l' := by
  simp [flips]

theorem flips_replicate (n : ℕ) (a : Arm) :
    flips (List.replicate n a) = n * (if a.flip then 1 else 0) := by
  simp [flips, List.map_replicate, List.sum_replicate]

theorem flips_delayArms (g : ℕ) : flips (delayArms g) = 0 := by
  simp [delayArms, flips_append, flips_replicate, Arm.flip, flips]

theorem flips_travelArms (v : ℕ) : flips (travelArms v) = v + 1 := by
  simp [travelArms, flips_replicate, Arm.flip]

theorem flips_tdnArms (off : ℕ) : flips (tdnArms off) = 11 - off := by
  simp [tdnArms, flips_replicate, Arm.flip]

theorem flips_liftArms : flips liftArms = 4 := by
  simp [liftArms, flips, Arm.flip]

/-- The source-correct flip count from OUT to `tdnRoute _ 11 _`. -/
theorem flips_schedule (g₁ g₂ g₃ : ℕ) (k : ℕ) (V : List ℕ)
    (hk : k ∈ Tile.Construction.Model.Scale.chains)
    (hV : V.length = (Tile.Construction.Model.Scale.counters 0 0 0 k).length) :
    flips (schedule g₁ g₂ g₃ k V) =
      4 + (V.map (· + 1)).sum + (if k = 3 then 3 else 0) + (11 - tdnOffset k) := by
  simp only [Tile.Construction.Model.Scale.chains, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · match V, hV with
    | [a, b], _ =>
        simp only [schedule, flips_append, flips_liftArms, flips_travelArms, flips_tdnArms]
        simp; omega
  · match V, hV with
    | [a, b, c], _ =>
        simp only [schedule, flips_append, flips_liftArms, flips_travelArms, flips_tdnArms,
          flips_delayArms]
        simp; omega
  · match V, hV with
    | [a, b, c, d, e], _ =>
        simp only [schedule, flips_append, flips_liftArms, flips_travelArms, flips_tdnArms,
          flips_delayArms, flips_replicate]
        simp [Arm.flip]; omega

/-- **The arithmetic of ParityOdd**: on the solved counters, for every `n`,
widths and chain, the parity reached at `tdnRoute _ 11 _` from OUT parity
`!parAt false (n+11)` is `false`. -/
theorem tdn11_parity_false (n w wh g₁ g₂ g₃ k : ℕ) (hk : k ∈ Tile.Construction.Model.Scale.chains) :
    xor (!Tile.Construction.Passes.Fup.Stage.parAt false (n + 11))
      (oddB (flips (schedule g₁ g₂ g₃ k (Tile.Construction.Model.Scale.counters n w wh k)))) =
          false := by
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n w wh
  have key : ∀ t : ℕ, t % 2 = n % 2 →
      xor (!Tile.Construction.Passes.Fup.Stage.parAt false (n + 11)) (oddB t) = false := by
    intro t ht
    rw [parAt_eq]
    unfold oddB
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have h1 : (n + 11) % 2 = 1 := by omega
      simp [h1, ht, hn]
    · have h1 : (n + 11) % 2 = 0 := by omega
      simp [h1, ht, hn]
  apply key
  simp only [Tile.Construction.Model.Scale.chains, List.mem_cons, List.not_mem_nil, or_false] at hk
  simp only [Tile.Construction.Model.Scale.passRows] at hR
  rcases hk with rfl | rfl | rfl
  · simp only [Tile.Construction.Model.Scale.counters, schedule, flips_append, flips_liftArms,
      flips_travelArms,
      flips_tdnArms, tdnOffset, Tile.Construction.Model.Scale.passRows]
    omega
  · simp only [Tile.Construction.Model.Scale.counters, schedule, flips_append, flips_liftArms,
      flips_travelArms,
      flips_tdnArms, flips_delayArms, tdnOffset, Tile.Construction.Model.Scale.passRows]
    omega
  · simp only [Tile.Construction.Model.Scale.counters, schedule, flips_append, flips_liftArms,
      flips_travelArms,
      flips_tdnArms, flips_delayArms, flips_replicate, tdnOffset,
          Tile.Construction.Model.Scale.passRows]
    simp only [Arm.flip, if_true, mul_one]
    omega

/-- The FAN parity of an even root is `parAt false (n+11)`. -/
theorem fanParity_eq (root : Dispatch.Root) (h : root.parity = false) :
    root.fanParity = Tile.Construction.Passes.Fup.Stage.parAt false (root.content.n + 11) := by
  simp only [Dispatch.Root.fanParity, Dispatch.Root.fupFirstParity, h, parAt_eq]
  rw [Bool.xor_assoc, ← oddB_add]

end Tile.Construction.Passes.Out.OutgoingParity



end

-- source: Tile.Construction.Passes.Out.OutgoingFrames
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingFrames

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (vec place Leg)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

theorem rot_mod (u : Pt) (s : ℕ) : Tile.Construction.Model.Scale.rot u s =
    Tile.Construction.Model.Scale.rot u (s % 4) := by
  unfold Tile.Construction.Model.Scale.rot; rw [Nat.mod_mod]

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

section Seams

variable (n : ℕ)

local notation "L" => Tile.Construction.Chain.RetentionHome.Lz n

end Seams

end Root

end Tile.Construction.Passes.Out.OutgoingFrames



end

end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at rotP_flat)

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- An APEX tile is the lane point `(a₀+32L+17, a₁+17h+56, -14)`. -/
theorem apex_lane (context : ReceiverContext code) (index : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) (.apex index)).1 =
      context.place ![Tile.Construction.Intake.TailConcrete.apexOff index 0 + 32 *
          Lz code.tiles.length + 17,
        Tile.Construction.Intake.TailConcrete.apexOff index 1 + 17 * hz code.tiles.length + 56,
            -14] := by
  show Position.translate (context.centre hcode hseed)
    (Tile.Construction.Return.RetNativeJ.rotP 2 context.side
        (Tile.Construction.Intake.TailConcrete.apexOff index)) = _
  have hz0 : Tile.Construction.Intake.TailConcrete.apexOff index 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  rw [Position.translate, add_comm, ← Position.translate, context_centre,
    translate_centre_eq_at, rotP_flat context.side _ hz0, place_eq_at]
  congr 2
  simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

section Ret

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Passes.Out.OutgoingLegs
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingLegs

open Tile.ATAM Tile.Geometry

open Tile.Construction.Chain.Footprint (ChainLeg Kind chain0 chain1 chain3 chainLegs dlyLast yF Rz T1 T31 T32 T33)

open Tile.Construction.Chain.RetentionHome (Leg Lz hz Site)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame turnPoint ptOf)

open Tile.Construction.Travel.Word (stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (prog PK)

theorem tdn_leg (n : ℕ) (bay : Fin 3) {idx : ℕ} (h : idx < len bay) (hs : segAt bay idx = .tdn) :
    idx + 1 = len bay ∧ (legAt n bay idx).hi = 11 - (tdnOff bay : ℤ) ∧ (legAt n bay idx).dz =
        -7 := by
  ((
      (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                    at h <;>
          interval_cases idx <;>
          simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
            List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;> simp_all [tdnOff, len, segs]

local notation "chainK" => Tile.Construction.Passes.Fan.StructuralWord.chainId

end Tile.Construction.Passes.Out.OutgoingLegs



end

-- source: Tile.Construction.Transport.SenderCommit
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- A proper ancestor is strictly earlier. -/
theorem rank_lt_of_anc_ne {a b : history.NonseedOccurrence} (h : Anc raw a b) (hne : a ≠ b) :
    history.rank a < history.rank b := by
  rcases h.cases_tail with heq | ⟨c, hac, hcb⟩
  · exact absurd heq.symm hne
  · exact lt_of_le_of_lt (anc_rank_le hac) (parentOf_rank_lt hcb)

end

end Tile.Construction.Transport.SenderCommit



end

-- source: Tile.Construction.Passes.Out.OutgoingEnvelope
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Out.OutgoingEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Select.Select (Framed)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem canonical_n {ρ : Root} (hc : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) :
    ρ.content.n = code.tiles.length := by
  obtain ⟨dig, h⟩ := hc; exact h.1

theorem chainId_cases (bay : Fin 3) : chainId bay = 0 ∨ chainId bay = 1 ∨ chainId bay = 3 := by
  fin_cases bay <;> simp [chainId]

theorem anchored_parity {ρ : Root} (h : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed ρ) :
    ρ.parity = false := by
  obtain ⟨_, before, -, -, hodd, -, -, -, -, hp, -⟩ := h
  rw [hp, hodd]

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

theorem place_mod (n : ℕ) (b : Position 3) (s : ℕ) (v : Tile.Construction.Model.Scale.Pt) :
    Tile.Construction.Chain.RetentionHome.place n b s v =
        Tile.Construction.Chain.RetentionHome.place n b (s % 4) v := by
  unfold Tile.Construction.Chain.RetentionHome.place; rw
      [Tile.Construction.Passes.Out.OutgoingFrames.rot_mod v s]

/-- `φ` at the last TDN pass is the flip count of the chain's schedule. -/
theorem phi_last (n : ℕ) (bay : Fin 3) :
    phi n bay (len bay - 1) (11 - tdnOff bay) =
      Tile.Construction.Passes.Out.OutgoingParity.flips
          (Tile.Construction.Passes.Out.OutgoingParity.schedule 0 0 0 (chainId bay)
        (Tile.Construction.Model.Scale.counters n (Tile.Construction.Model.Scale.widths n).1
            (Tile.Construction.Model.Scale.widths n).2 (chainId bay))) := by
  have hk : chainId bay ∈ Tile.Construction.Model.Scale.chains := by
    rcases chainId_cases bay with h | h | h <;> simp [h, Tile.Construction.Model.Scale.chains]
  rw [Tile.Construction.Passes.Out.OutgoingParity.flips_schedule 0 0 0 _ _ hk (by
    rcases chainId_cases bay with h | h | h <;> simp [h, Tile.Construction.Model.Scale.counters])]
  have hv : ∀ j, j < (chainVals n (chainId bay)).length →
      stageVal n (chainId bay) j = (chainVals n (chainId bay)).getD j 0 :=
    fun j hj => Tile.Construction.Travel.Word.stageVal_eq_chain n _ j hj
  have hR := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  fin_cases bay
  · have h0 := hv 0 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h1 := hv 1 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    simp [chainVals, Tile.Construction.Model.Scale.counters, chainId] at h0 h1
    simp [phi, phiBase, segs, segFlips, segAt, passFlips, tdnOff, len, chainId,
        Tile.Construction.Model.Scale.counters,
      Tile.Construction.Passes.Out.OutgoingParity.tdnOffset,
      h0, h1]
    omega
  · have h0 := hv 0 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h1 := hv 1 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h2 := hv 2 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    simp [chainVals, Tile.Construction.Model.Scale.counters, chainId] at h0 h1 h2
    simp [phi, phiBase, segs, segFlips, segAt, passFlips, tdnOff, len, chainId,
        Tile.Construction.Model.Scale.counters,
      Tile.Construction.Passes.Out.OutgoingParity.tdnOffset,
      h0, h1, h2]
    omega
  · have h0 := hv 0 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h1 := hv 1 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h2 := hv 2 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h3 := hv 3 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    have h4 := hv 4 (by simp [chainVals, Tile.Construction.Model.Scale.counters, chainId])
    simp [chainVals, Tile.Construction.Model.Scale.counters, chainId] at h0 h1 h2 h3 h4
    simp [phi, phiBase, segs, segFlips, segAt, passFlips, tdnOff, len, chainId,
        Tile.Construction.Model.Scale.counters,
      Tile.Construction.Passes.Out.OutgoingParity.tdnOffset,
      h0, h1, h2, h3, h4]
    omega

end Tile.Construction.Passes.Out.OutgoingEnvelope



end

end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderCommit Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`RootsCanonical`** (consumer 5, `RenderedEq` form). -/
theorem rootsCanonical (F : ChainFacts code hcode hseed) :
    Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed := by
  intro source history raw ancestry _materials child
  have hinv := inv_all F ancestry child
  generalize hs : (ancestry.registration child).source = s at hinv ⊢
  cases s with
  | dispatch d => exact hinv.2.1
  | _ => trivial

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Labels.SenderOutputs
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SenderOutputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.SourceAncestry Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderCommit Tile.Construction.Transport.SenderPrime

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`outgoing_O`** (output (iv)): every registered outgoing occurrence carries the root-indexed
chain invariant of the root of a registered dispatch ancestor. -/
theorem outgoing_O (F : ChainFacts code hcode hseed) (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (x : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
    (hreg : (ancestry.registration child).source = .outgoing x) :
    ∃ (ρ : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) (bay : ℕ)
        (φ : history.NonseedOccurrence)
      (φd : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence),
      (ancestry.registration φ).source = .dispatch φd ∧ φd.source.root = ρ ∧ Anc raw φ child ∧
      history.rank φ < history.rank child ∧ F.O ρ bay x := by
  have hinv := inv_all F ancestry child
  rw [hreg] at hinv
  obtain ⟨ρ, bay, φ, φd, hφ, hroot, hanc, hO⟩ := hinv
  refine ⟨ρ, bay, φ, φd, hφ, hroot, hanc, ?_, hO⟩
  apply rank_lt_of_anc_ne hanc
  intro h
  rw [h, hreg] at hφ
  cases hφ

end

end Tile.Construction.Labels.SenderOutputs



end

-- source: Tile.Construction.Tower.Chronology
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Classical

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The registration envelope, proved from the transport lanes. -/
theorem registrationEnvelope (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Tile.Construction.Invariant.RootOwnership.RegistrationEnvelope
        code hcode hseed :=
  Tile.Construction.Passes.Out.OutgoingEnvelope.registrationEnvelope_of_roots
    (Tile.Construction.Transport.SenderPrime.rootsCanonical
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))

namespace TowerData

end TowerData

end

end Tile.Construction.Tower.Sites



end

-- source: Tile.Construction.Labels.ForeignIntakeGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeGeometry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Actual

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

/-- Foreign actual material cannot occupy a receiver site deeper than its envelope. -/
theorem foreign_not_deep (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver)
    (hp : (history.placement o).position = r.move.1)
    (hd : DeepIn code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver)
        r.move.1) : False := by
  have hc := Tile.Construction.Intake.ReceiverCube.receiverCube c r
  have he := Tile.Construction.Tower.Sites.registrationEnvelope code hcode hseed st history raw
      ancestry materials o
  rw [hx] at he
  change EnvelopeAt code.tiles.length x.owner True (history.placement o).position at he
  rcases he with ho | ⟨-,f,-,hdepth⟩
  · rw [hp,hc] at ho
    exact hne (embed_injective ho.symm)
  · rw [hp,hc] at hdepth
    have := hd f
    omega

/-- No foreign exporter occupies the claim centre, without a selected sender. -/
theorem foreign_no_claim (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver)
    (hp : (history.placement o).position = r.move.1) : ¬ IsClaim r := by
  intro hclaim
  cases r <;> first | exact hclaim.elim | skip
  apply foreign_not_deep ancestry materials o x hx c .claim hne hp
  change DeepIn code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver)
      (c.centre hcode hseed)
  rw [Tile.Construction.Intake.ReceiverCube.context_centre]
  exact centre_deepIn code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
      c.receiver)

omit materials

/-- The actual sender induction already supplies the outgoing chain invariant. -/
theorem registered_O_at (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x) :
    ∃ (ρ : Dispatch.Root) (bay : Fin 3), O_at code hcode hseed ρ bay x := by
  obtain ⟨ρ,bay,-,-,-,-,-,-,hO⟩ := Tile.Construction.Labels.SenderOutputs.outgoing_O
    (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed) ancestry o x hx
  obtain ⟨b,-,hb,-⟩ := hO
  exact ⟨ρ,b,hb⟩

/-- The actual foreign coincidence is outside its dispatch root's owner cube. -/
theorem foreign_outside (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver) (hp : (history.placement o).position = r.move.1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) x.position ≠
      Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender := by
  intro he
  have hn := (ancestry.registration o).node_eq
  rw [hx] at hn
  have hxpos : x.position = (history.placement o).position := congrArg Prod.fst hn
  have hc := Tile.Construction.Intake.ReceiverCube.receiverCube c r
  rw [← hp,← hxpos,he] at hc
  have howner : x.owner = ρ.word.sender := by
    obtain ⟨-,-,s,-,idx,i,-,hsend,-⟩ := hO
    exact hsend
  exact hne (howner.trans (embed_injective hc))

end Actual

section ActualEdge

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

end ActualEdge

end

end Tile.Construction.Labels.ForeignIntakeGeometry

open Tile.Construction.Labels.ForeignIntakeGeometry in
#print axioms registered_O_at



end

-- source: Tile.Construction.Labels.ForeignIntakeDisjoint
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeDisjoint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Final-pass even parity depends on the actual run context, so applies to
station cells as well as the terminal route. -/
theorem tdn11_kind_parity {ρ : Dispatch.Root} {bay : Fin 3} {x : Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingEnvelope.O_at code hcode hseed ρ bay x) {p : Bool}
    (hkind : x.source.context.kind = .tdn 11 p) : p = false := by
  obtain ⟨ha,hc,s,-,idx,i,hidx,-,-,hbit,hcl⟩ := h
  rw [hkind] at hbit
  simp only [Tile.Construction.Passes.Out.OutgoingParity.runBit] at hbit
  cases hseg : segAt bay idx with
  | out =>
    rw [hseg] at hcl
    obtain ⟨-,-,hq,-⟩ := hcl
    rw [hkind] at hq
    cases hq
  | lift =>
    rw [hseg] at hcl
    rcases hcl.2 with ⟨-,⟨q,hq⟩,-⟩ | ⟨-,⟨q,hq⟩,-⟩ | ⟨-,⟨q,hq⟩,-⟩ <;>
      rw [hkind] at hq <;> cases hq
  | trv j => rw [hseg] at hcl; obtain ⟨-,-,⟨q,hq⟩,-⟩ := hcl; rw [hkind] at hq; cases hq
  | dly j => rw [hseg] at hcl; obtain ⟨run,hctx,-⟩ := hcl; rw [hctx] at hkind; cases hkind
  | tdm j => rw [hseg] at hcl; obtain ⟨-,h3,q,hq,-⟩ := hcl; rw [hkind] at hq; cases hq
  | tdn =>
    rw [hseg] at hcl
    obtain ⟨-,hoff,q,hq,-⟩ := hcl
    rw [hkind] at hq
    simp only [RunKind.tdn.injEq,Fin.mk.injEq] at hq
    obtain ⟨h11,rfl⟩ := hq
    obtain ⟨hlast,-,-⟩ := tdn_leg code.tiles.length bay hidx hseg
    have hidx' : idx = len bay - 1 := by omega
    have hi : i = 11 - tdnOff bay := by
      have he : (11 : Fin 12).val = tdnOff bay + i := congrArg Fin.val h11
      simp at he
      omega
    rw [hidx',hi,phi_last,Tile.Construction.Passes.Out.OutgoingParity.fanParity_eq ρ
        (anchored_parity ha),
      canonical_n hc] at hbit
    rw [hbit]
    have hk : Tile.Construction.Passes.Fan.StructuralWord.chainId bay ∈
        Tile.Construction.Model.Scale.chains := by
      rcases chainId_cases bay with h | h | h <;> simp [h,Tile.Construction.Model.Scale.chains]
    exact Tile.Construction.Passes.Out.OutgoingParity.tdn11_parity_false _ _ _ 0 0 0 _ hk

/-- A final crossing window identifies the actual TDN pass number. -/
theorem final_window_index (n : Nat) (bay : Fin 3) (idx i : Nat)
    (site : Tile.Construction.Chain.RetentionHome.Site)
    (hidx : idx < len bay)
    (hsite : Tile.Construction.Chain.CrossSplit.siteLeg n site = chainLegAt n bay idx)
    (hf : Tile.Construction.Head.EvenTemplates.IsFinal site (i : Int)) : segAt bay idx = .tdn ∧
        tdnOff bay + i = 11 := by
  rcases hf with ⟨rfl,hi⟩ | ⟨rfl,hi⟩ | ⟨rfl,hi⟩
  all_goals (open Tile.Construction.Passes Tile.Construction.Passes.Out Tile.Construction.Chain.Footprint Tile.Construction.Chain.RetentionHome Tile.Construction.Passes.Out.OutgoingFrames Tile.Construction.Travel.Word Tile.Construction.Travel.RouteOK in (
                (fin_cases bay <;> simp only [len, segs, List.length_cons, List.length_nil]
                                              at hidx <;>
                    interval_cases idx <;>
                    simp only [segAt, legAt, chainLegAt, chainOf, segs, chain0, chain1, chain3, List.getD_cons_succ,
                      List.getD_cons_zero, reduceCtorEq, Seg.trv.injEq, Seg.dly.injEq, Seg.tdm.injEq] at *))) <;>
    first | exact
                ⟨by trivial,by simp [tdnOff]; omega⟩ | simp
                                                        [Tile.Construction.Chain.CrossSplit.siteLeg]
                                                        at hsite

/-- The source column has its exact suffix index in the native station list. -/
theorem suffix_at (v : List Bool) (k : Nat) (hk : k < v.length) :
    ∃ m, (v[k]'hk,m) ∈ Tile.Construction.Chain.TdmBox.sufStations v ∧ k+m+1=v.length := by
  induction v generalizing k with
  | nil => simp at hk
  | cons b v ih =>
    cases k with
    | zero => exact ⟨v.length,by simp [Tile.Construction.Chain.TdmBox.sufStations],by simp⟩
    | succ k =>
      obtain ⟨m,hm,hlen⟩ := ih k (by simp only [List.length_cons] at hk; omega)
      exact ⟨m,List.mem_cons_of_mem _ hm,by simp only [List.length_cons]; omega⟩

/-- A positioned structural TDN station belongs to the original ordered
station geometry. The source bit and its column are retained exactly. -/
theorem tdn_station_cells (word : WordVersion) (j : Fin 12) (p b : Bool) (w : List Bool)
    (hw : word.bits=b::w) (column : Fin word.bits.length) (turn : Fin 4) (mv : StringMove)
    (hm : mv ∈ (SourcePiece.tdnStation
      word j p column).moves turn) :
    Tile.Construction.Passes.Out.OutgoingFrames.ptOf mv.1 ∈
        Tile.Construction.Passes.Lift.TdnTailTraceGeometry.cells p b w := by
  rcases word with ⟨sender,anchor,job,version,bits⟩
  dsimp only at hw
  subst bits
  unfold SourcePiece.moves at hm
  obtain ⟨m,hm,he⟩ := List.mem_map.mp hm
  unfold shiftMoves at hm
  obtain ⟨loc,hl,heLoc⟩ := List.mem_map.mp hm
  have hpos := (congrArg Prod.fst he).symm.trans (congrArg Prod.fst heLoc).symm
  rw [hpos]
  have hc : Tile.Construction.Passes.Lift.Lift1J.P3 loc.1 ∈
      Tile.Construction.Passes.Tdn.KTables.stationCells p ((b::w)[column.val]) := by
    rw [Tile.Construction.Passes.Tdn.StructJ.srcStation_eq] at hl
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
    rw [← Tile.Construction.Passes.Lift.TdnTailStation.station_cells]
    exact List.mem_map_of_mem hm
  obtain ⟨m,hm,hlen⟩ := suffix_at (b::w) column.val column.isLt
  have hshift : 32*((w.length : Int)-(m : Int))=32*(column.val : Int) := by
    simp only [List.length_cons] at hlen
    have hc : (column.val : Int)+(m : Int)=(w.length : Int) := by
        exact_mod_cast (by omega : column.val+m=w.length)
    omega
  unfold Tile.Construction.Passes.Lift.TdnTailTraceGeometry.cells
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  unfold Tile.Construction.Chain.TableEqsLiftPass.stationsOf
  apply List.mem_flatMap.mpr
  refine ⟨(_,m),hm,?_⟩
  unfold Tile.Construction.Chain.TableEqsLift.sxL
  apply List.mem_map.mpr
  refine ⟨Tile.Construction.Passes.Lift.Lift1J.P3 loc.1,hc,?_⟩
  rw [hshift,Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ column.isLt]
  change (loc.1 0+32*(column.val : Int),loc.1 1,loc.1 2) =
    (32*(column.val : Int)+loc.1 0,0+loc.1 1,0+loc.1 2)
  simp only [zero_add,add_comm]

/-- A structural TDN route belongs to the same exact native geometry. -/
theorem tdn_route_cells (word : WordVersion) (j : Fin 12) (p b : Bool) (w : List Bool)
    (hw : word.bits=b::w) (turn : Fin 4) (mv : StringMove)
    (hm : mv ∈ (SourcePiece.tdnRoute word j p).moves turn) :
    Tile.Construction.Passes.Out.OutgoingFrames.ptOf mv.1 ∈
        Tile.Construction.Passes.Lift.TdnTailTraceGeometry.cells p b w := by
  unfold SourcePiece.moves at hm
  obtain ⟨m,hm,he⟩ := List.mem_map.mp hm
  rw [← congrArg Prod.fst he]
  rw [hw,List.length_cons] at hm
  have h := List.mem_map_of_mem (f := fun m => Tile.Construction.Passes.Lift.Lift1J.P3 m.1) hm
  rw [Tile.Construction.Passes.Lift.TdnTailRouteOrder.route_cells _ p b w] at h
  simpa only [Tile.Construction.Passes.Lift.TdnTailTraceGeometry.cells,List.mem_append,or_assoc,
    Tile.Construction.Passes.Out.OutgoingFrames.ptOf,Tile.Construction.Passes.Lift.Lift1J.P3] using
    (Or.inr h : Tile.Construction.Passes.Lift.Lift1J.P3 m.1 ∈
        Tile.Construction.Chain.TableEqsLiftPass.stationsOf
      (Tile.Construction.Passes.Tdn.KTables.stationCells p) w.length (b::w) ∨ _)

/-- Every TDN source atom is a cell of its exact native word trace. This
splits source constructors, with no enumeration of control states or stock. -/
theorem tdn_piece_cells (piece : SourcePiece) (turn : Fin 4) (mv : StringMove)
    (hm : mv ∈ piece.moves turn) (j : Fin 12) (p : Bool)
    (hkind : piece.context.kind=.tdn j p) (hne : piece.context.word.bits≠[]) :
    ∃ b w, piece.context.word.bits=b::w ∧
      Tile.Construction.Passes.Out.OutgoingFrames.ptOf mv.1 ∈
          Tile.Construction.Passes.Lift.TdnTailTraceGeometry.cells p b w := by
  cases piece
  case tdnStation word pass parity column =>
    change RunKind.tdn pass parity=.tdn j p at hkind
    obtain ⟨rfl,rfl⟩ := RunKind.tdn.inj hkind
    change word.bits≠[] at hne
    change ∃ b w, word.bits=b::w ∧ _
    cases hw : word.bits with
    | nil => exact False.elim (hne hw)
    | cons b w => exact ⟨b,w,rfl,tdn_station_cells word pass parity b w hw column turn mv hm⟩
  case tdnRoute word pass parity =>
    change RunKind.tdn pass parity=.tdn j p at hkind
    obtain ⟨rfl,rfl⟩ := RunKind.tdn.inj hkind
    change word.bits≠[] at hne
    change ∃ b w, word.bits=b::w ∧ _
    cases hw : word.bits with
    | nil => exact False.elim (hne hw)
    | cons b w => exact ⟨b,w,rfl,tdn_route_cells word pass parity b w hw turn mv hm⟩
  all_goals simp only [SourcePiece.context] at hkind; cases hkind

/-- Actual final even TDN atoms belong to the checked parity-specific
native template (positions of the TDN position schedule). -/
theorem final_tdn_even (n : Nat) (x : Occurrence)
    (hkind : x.source.context.kind=.tdn 11 false)
    (hlen : x.source.context.word.bits.length=Tile.Construction.Model.Scale.wordLengthR5 n) :
    Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1 ∈
        Tile.Construction.Head.EvenTemplates.tdnEven n := by
  obtain ⟨b,w,hw,hc⟩ := tdn_piece_cells x.source x.frame.turn x.localMove
    (List.getElem_mem _) 11 false hkind x.nonemptyWord
  have hwlen : (w.length : Int)+1=Tile.Construction.Chain.RetentionHome.Lz n := by
    rw [hw,List.length_cons] at hlen
    unfold Tile.Construction.Chain.RetentionHome.Lz
    exact_mod_cast hlen
  rw [← Tile.Construction.Passes.Lift.TdnTailTraceGeometry.fullCells_local false b w
      (0 : Position 3)] at hc
  obtain ⟨q,hq,heq⟩ := List.mem_map.mp hc
  exact ⟨b,w,0,hwlen,q,hq,heq.symm⟩

/-- The actual structural Q6 role has an exact native odd geometry,
including its read bit. Guard and port cells are retained. -/
theorem q6_native_geometry (c : ReceiverContext code) (column : Fin c.original.bits.length)
    (index : Fin (c.q6Moves column).length) :
    ∃ g < 7, ∃ q ∈ Tile.Construction.Model.ServiceSeam.qGeo true g,
      Tile.Construction.Model.ServiceSeam.geoBit g=c.original.bits[column.val] ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1 =
        Tile.Construction.Intake.Lane.laneCell code.tiles.length
            (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side)
          (Tile.Construction.Chain.Chain.cp (column.val : Int) q) := by
  have hm := List.get_mem (c.q6Moves column) index
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,heq⟩ := List.mem_map.mp hm
  obtain ⟨S,hgeom⟩ := Tile.Construction.Seed.Intake.q6_geom c.original.bits c.word_eq
    c.fields.fields_length column.val column.isLt hmv
  let q := Tile.Construction.Probe.RowReset.posCell mv.1
  have hgeo : q ∈ Tile.Construction.Model.ServiceSeam.qGeo true
      (Tile.Construction.Prefix.Q6serGen.qgeoOf S (c.original.bits.get column)) :=
    List.mem_map_of_mem hgeom
  refine ⟨Tile.Construction.Prefix.Q6serGen.qgeoOf S (c.original.bits.get column),
    (Tile.Construction.Model.ServiceSeam.geo_odd S _).1,q,hgeo,
        (Tile.Construction.Model.ServiceSeam.geo_odd S _).2,?_⟩
  change ((c.q6Moves column).get index).1 = _
  unfold ReceiverContext.q6Moves
  rw [← congrArg Prod.fst heq]
  change c.place (Position.translate _ mv.1)=c.place
      (Tile.Construction.Chain.Chain.cp (column.val : Int) q)
  apply congrArg c.place
  obtain ⟨h0,h1,h2⟩ := Tile.Construction.Intake.ReceiverCube.q6_station_coords
      c.original.bits.length column.val column.isLt mv.1
  obtain ⟨c0,c1,c2⟩ := Tile.Construction.Model.ServiceSeam.cp_coords (column.val : Int) q
  apply Tile.Construction.Passes.Tdn.KPass.pos_ext
  · rw [h0,c0]; change mv.1 0+_= _+mv.1 0; omega
  · rw [h1,c1]; rfl
  · rw [h2,c2]; rfl

/-- Every actual Q6 role is a native lane point, a literal read guard,
or an interface port; no branch is discarded. -/
theorem q6_classify (c : ReceiverContext code) (column : Fin c.original.bits.length)
    (index : Fin (c.q6Moves column).length) :
    let p := (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
        (.q6 column index)).1
    p ∈ Tile.Construction.Native.WritersFull.q6Lane code.tiles.length c.receiver ∨
      p ∈ Tile.Construction.Native.Writers.handOwn code.tiles.length
          (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) ∨
      ∃ b, p ∈ Tile.Construction.Model.ServiceInstallLayout.portOwn code.tiles.length b := by
  dsimp only
  obtain ⟨g,hg,q,hq,hbit,hpos⟩ := q6_native_geometry c column index
  have hj : column.val<Tile.Construction.Model.Scale.wordLengthR5 code.tiles.length := by
    have hlen : c.original.bits.length=Tile.Construction.Model.PayloadScale.r5C
        code.tiles.length+2 := by
      rw [c.word_eq,← Tile.Construction.Intake.ReceiverCube.receiverC_eq]
      exact c.fields.full_length
    have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
    have hc := column.isLt
    omega
  by_cases hguard : Tile.Construction.Model.ServiceSeam.isGuard q=true
  · exact Or.inr (Or.inl ⟨column.val,hj,q,hguard,hpos⟩)
  · by_cases hport : ∃ b, (ReceiverRole.move (hcode := hcode) (hseed := hseed)
        (context := c) (.q6 column index)).1 ∈ Tile.Construction.Model.ServiceInstallLayout.portOwn
            code.tiles.length b
    · exact Or.inr (Or.inr hport)
    · exact Or.inl ⟨Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side,
        (Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1,column.val,hj,g,
            hg,q,hq,
        by simpa using hguard,hpos,fun b hb => hport ⟨b,hb⟩⟩

/-- The coarse complete-chronology bounds suffice for depth 130 once the
actual row is at height 16. This is symbolic affine geometry in four faces. -/
theorem lane_high_deep (n : Nat) (c : ReceiverContext code) (q : Position 3)
    (hx : -100≤q 0 ∧ q 0≤32*Tile.Construction.Chain.RetentionHome.Lz n+60)
    (hy : 16≤q 1 ∧ q 1≤17*Tile.Construction.Chain.RetentionHome.hz n+100) :
    Tile.Construction.Invariant.RootOwnership.DeepIn n
        (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver)
      (Tile.Construction.Intake.Lane.laneCell n
          (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) q) := by
  intro f
  unfold Tile.Construction.Intake.Lane.laneCell
  rw [(Tile.Construction.Model.ServiceInstallLayout.destination_incoming _ _).1,
      Tile.Construction.Model.ServiceModel.centred_at]
  change 130≤Tile.Construction.Native.RetentionNotch.depthOf
      (Tile.Construction.Model.Repr.halfScale n) f
    (Tile.Construction.Intake.Lane.lanePt n (Tile.Construction.Model.ServiceInstallLayout.opp
        c.side) q)
  obtain ⟨hH,hwidth,hL,hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts n
  rw [hH]
  generalize hs : Tile.Construction.Model.ServiceInstallLayout.opp c.side = side
  fin_cases side <;> fin_cases f <;>
    simp only
        [Tile.Construction.Intake.Lane.lanePt,Tile.Construction.Model.ServiceInstallLayout.opp,
        Tile.Construction.Model.ServiceInstallLayout.rotSide,
      Tile.Construction.Model.ServiceInstallLayout.gX,
          Tile.Construction.Model.ServiceInstallLayout.gY,
          Tile.Construction.Native.RetentionNotch.depthOf] <;> omega

/-- A source PROBE row is already at chain-frame height at least 16. -/
theorem probe_high (S : System 3 String) (side : Fin 4) (C M : Nat) (ds : List Bool)
    (k : Nat) (pl : S.Placement)
    (hpl : pl ∈ (Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS side C M ds k).passSchedule S
      Tile.Construction.Prefix.ProbeState.State.head (Tile.Construction.Probe.Word.probeWord
          (Tile.Construction.Probe.Word.rowWord ds k))) :
    16≤pl.position 1 := by
  have hp := List.mem_map_of_mem (f := fun pl => pl.position) hpl
  rw [Tile.Construction.Probe.TailSchedule.rowSchedule_positions S
      Tile.Construction.Probe.Instance.probeSystem] at hp
  obtain ⟨pn,hpn,heq⟩ := List.mem_map.mp hp
  have hk := List.mem_map_of_mem (f := Tile.Construction.Probe.ScheduleIdx.placementKey
      Tile.Construction.Probe.Instance.probeSystem) hpn
  rw [Tile.Construction.Probe.ScheduleIdx.probePass_bridge] at hk
  obtain ⟨e,he,hkey⟩ := List.mem_map.mp hk
  have hy := Tile.Construction.Intake.LaneExtra.probePassIdx_yz _ _ _ _ e he
  have h1 : e.1.2.1=pn.position 1 := congrArg (fun m => m.1.2.1) hkey
  have hpos := congrArg (fun p : Position 3 => p 1) heq
  simp only [Tile.Construction.Probe.ScheduleIdx.rowOffsetKey] at hy
  omega

/-- An actual reset is translated to a row at positive generation height. -/
theorem reset_high (S : System 3 String) (side : Fin 4) (C M : Nat) (ds : List Bool)
    (k : Nat) (pl : S.Placement)
    (hpl : pl ∈ Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS S
        (Tile.Construction.Probe.RowFrame.rowOffset C M ds k)
      side (Tile.Construction.Probe.RowFrame.rowParity k)
          (Tile.Construction.Probe.RowFrame.probeTail ds k).length) :
    16≤pl.position 1 := by
  have hp := List.mem_map_of_mem (f := fun pl => pl.position) hpl
  rw [Tile.Construction.Probe.TailSim.resetScheduleAtS_positions S
      Tile.Construction.Probe.Instance.probeSystem] at hp
  obtain ⟨pn,hpn,heq⟩ := List.mem_map.mp hp
  have hk := List.mem_map_of_mem (f := Tile.Construction.Probe.ScheduleIdx.placementKey
      Tile.Construction.Probe.Instance.probeSystem) hpn
  rw [Tile.Construction.Probe.ScheduleIdx.resetAt_bridge] at hk
  obtain ⟨e,he,hkey⟩ := List.mem_map.mp hk
  unfold Tile.Construction.Probe.ScheduleIdx.shiftEntries at he
  obtain ⟨inner,hinner,hshift⟩ := List.mem_map.mp he
  have hy := Tile.Construction.Intake.LaneExtra.resetIdx_yz _ _ inner hinner
  have h1 := congrArg (fun m => m.1.2.1) hkey
  rw [← hshift] at h1
  have hpos := congrArg (fun p : Position 3 => p 1) heq
  change (Tile.Construction.Probe.ScheduleIdx.addKey
      (Tile.Construction.Probe.ScheduleIdx.keyPos (Tile.Construction.Probe.RowFrame.rowOffset C M ds
      k)) inner.1).2.1 = pn.position 1 at h1
  rw [Tile.Construction.Probe.ScheduleIdx.rowOffsetKey_eq] at h1
  simp only [Tile.Construction.Probe.ScheduleIdx.addKey,
      Tile.Construction.Probe.ScheduleIdx.rowOffsetKey] at h1
  omega

/-- Every APEX script cell is deep in its receiver's own block. -/
theorem apex_deep (c : ReceiverContext code) (index : Fin 55) :
    Tile.Construction.Invariant.RootOwnership.DeepIn code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed c.receiver)
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.apex index)).1 := by
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane]
  have hoff := Tile.Construction.Native.ZoneTable.apexOff_bounds index
  obtain ⟨-, -,hL,hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  apply lane_high_deep <;>
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] <;> omega

/-- Every actual PROBE script cell is deep in its receiver block. -/
theorem probe_deep (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length) :
    Tile.Construction.Invariant.RootOwnership.DeepIn code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.probe row index)).1 := by
  show Tile.Construction.Invariant.RootOwnership.DeepIn code.tiles.length
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      ((context.probeMoves hcode hseed row).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.probeMoves hcode hseed row,
      m = (context.probeMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow : row.val < Tile.Construction.Probe.Word.val context.fields.ds + 1 := by
    have h := row.isLt
    simp only [ReceiverContext.height, Tile.Construction.Intake.ReceiverCube.receiverHeight_eq] at h
    rw [context.probe_eq, Tile.Construction.Intake.ReceiverCube.receiverProbe_eq,
        Tile.Construction.Intake.TailRuns.val_seedProbe]
    exact h
  have hhigh := probe_high (simulator code hcode hseed) context.side context.C context.M
    context.fields.ds row.val pl hpl
  have hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS
      (simulator code hcode hseed) context.side
      context.C context.M context.fields.ds :=
    Tile.Construction.Intake.ReceiverCube.probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
  rw [show context.C = Tile.Construction.Model.PayloadScale.r5C _ from
      Tile.Construction.Intake.ReceiverCube.receiverC_eq _,
    show context.M = Tile.Construction.Model.PayloadScale.r5M _ from
        Tile.Construction.Intake.ReceiverCube.receiverM_eq _, context.probe_eq,
    Tile.Construction.Intake.ReceiverCube.receiverProbe_eq] at hmem
  obtain ⟨hx,hy,hz⟩ := Tile.Construction.Intake.ReceiverCube.completeS_bounds _ _ _
      (List.mem_map_of_mem hmem)
  exact lane_high_deep code.tiles.length context pl.position hx ⟨hhigh,hy.2⟩

/-- Every actual RESET script cell is deep in its receiver block. -/
theorem reset_deep (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length) :
    Tile.Construction.Invariant.RootOwnership.DeepIn code.tiles.length
        (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
        (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.reset row index)).1 := by
  show Tile.Construction.Invariant.RootOwnership.DeepIn code.tiles.length
      (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
      ((context.resetMoves hcode hseed row).get index).1
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.resetMoves hcode hseed row,
      m = (context.resetMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.resetMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow := row.isLt
  simp only
      [ReceiverContext.C, ReceiverContext.M, Tile.Construction.Intake.ReceiverCube.receiverC_eq,
      Tile.Construction.Intake.ReceiverCube.receiverM_eq, context.probe_eq,
    Tile.Construction.Intake.ReceiverCube.receiverProbe_eq] at hpl
  simp only [ReceiverContext.height, Tile.Construction.Intake.ReceiverCube.receiverHeight_eq]
      at hrow
  rw [← Tile.Construction.Intake.TailRuns.val_seedProbe] at hrow
  have hhigh := reset_high (simulator code hcode hseed) context.side
    (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
        (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)
    (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length) row.val pl hpl
  have hmem := Tile.Construction.Intake.ReceiverCube.reset_mem_completeS _ _ _ _ _ _ hrow pl hpl
  obtain ⟨hx,hy,hz⟩ := Tile.Construction.Intake.ReceiverCube.completeS_bounds _ _ _
      (List.mem_map_of_mem hmem)
  exact lane_high_deep code.tiles.length context pl.position hx ⟨hhigh,hy.2⟩

section ActualLane

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

/-- At an intake lane point of height at least -1, a foreign crossing is
an even final TDN pass. The incoming edge is proved from the original setting. -/
theorem foreign_lane_final (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver) (hr : r ∈ Tile.Construction.Progress.CaseHeadNoClaim.intakeRoles
        hcode hseed c)
    (hp : (history.placement o).position = r.move.1)
    (q : Position 3) (hq : r.move.1 = c.place q) (hy : -1 ≤ q 1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    x.source.context.kind = .tdn 11 false := by
  obtain ⟨s,idx,i,site,hAt,hsite,-,-,hfin,-⟩ :=
    foreign_lane_window ancestry materials o x hx c r hne hr hp q hq hy hO
  obtain ⟨hseg,hi⟩ := final_window_index code.tiles.length bay idx i site hAt.1 hsite hfin
  have hcl := hAt.2.2.2.2
  rw [hseg] at hcl
  obtain ⟨-,hpass,p,hkind,-⟩ := hcl
  have hpassEq : (⟨tdnOff bay+i,hpass⟩ : Fin 12) = 11 := Fin.ext hi
  rw [hpassEq] at hkind
  have he : x.source.context.kind = .tdn 11 p := hkind
  rw [tdn11_kind_parity hO he] at he
  exact he

/-- The actual final TDN point lies in the exact parity-specific transit
footprint. Port membership is retained for the caller to classify. -/
theorem foreign_lane_transit (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hne : x.owner ≠ c.receiver) (hr : r ∈ Tile.Construction.Progress.CaseHeadNoClaim.intakeRoles
        hcode hseed c)
    (hp : (history.placement o).position = r.move.1)
    (q : Position 3) (hq : r.move.1 = c.place q) (hy : -1 ≤ q 1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    Tile.Construction.Chain.RetentionHome.r5Transit code.tiles.length
        (Tile.Construction.Head.EvenTemplates.evenTemplates code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed ρ.word.sender) x.position := by
  obtain ⟨s,idx,i,site,hAt,hsite,hlo,hhi,hfin,hpos⟩ :=
    foreign_lane_window ancestry materials o x hx c r hne hr hp q hq hy hO
  have hkind := foreign_lane_final ancestry materials o x hx c r hne hr hp q hq hy hO
  have heven := final_tdn_even code.tiles.length x hkind hAt.2.2.1
  have htag : Tile.Construction.Chain.CrossSiteKinds.siteTag site=.tdn := by
    rcases hfin with ⟨rfl,-⟩ | ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> rfl
  have hpass : Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1 ∈
      (Tile.Construction.Chain.CrossSplit.passTemplates code.tiles.length).cells site
          (i : Int) := by
    apply (Tile.Construction.Chain.CrossSiteExact.passTemplates_cells_exact _ _ _ _).mpr
    rw [htag]
    exact Tile.Construction.Native.WritersFull.tdnEven_sub _ heven
  refine ⟨⟨⟨s%4,Nat.mod_lt _ (by norm_num)⟩,site,(i : Int),hlo,hhi,
    Tile.Construction.Passes.Out.OutgoingFrames.ptOf x.localMove.1,⟨hpass,fun _ => heven⟩,?_⟩,
    Tile.Construction.Labels.ForeignIntakeGeometry.foreign_outside ancestry o x hx c r hne hp hO⟩
  rw [place_mod] at hpos
  exact hpos

omit materials

include materials

/-- A foreign coincidence with the actual Q6 script is confined to a
read guard or interface port. All ordinary Q6 positions are excluded. -/
theorem foreign_q6_interface (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (column : Fin c.original.bits.length)
    (index : Fin (c.q6Moves column).length) (hne : x.owner ≠ c.receiver)
    (hp : (history.placement o).position =
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1 ∈
      Tile.Construction.Native.Writers.handOwn code.tiles.length
          (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) ∨
    ∃ b, (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.q6 column index)).1 ∈
      Tile.Construction.Model.ServiceInstallLayout.portOwn code.tiles.length b := by
  have hm := List.get_mem (c.q6Moves column) index
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,heq⟩ := List.mem_map.mp hm
  let q := Position.translate (stationOrigin Tile.Construction.Prefix.PrefixReader.q6serDriver
      c.original.bits.length column.val) mv.1
  have hq : (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c)
      (.q6 column index)).1 =
      c.place q := by
    change ((c.q6Moves column).get index).1 = _
    unfold ReceiverContext.q6Moves
    exact congrArg Prod.fst heq.symm
  have hb := Tile.Construction.Intake.ReceiverCube.q6Piece_bounds c.original.bits c.word_eq
      c.fields.fields_length
    column.val column.isLt hmv
  have hc := (Tile.Construction.Intake.ReceiverCube.q6_station_coords c.original.bits.length
      column.val column.isLt mv.1).2.1
  have hy : -1 ≤ q 1 := by
    change -1 ≤ Position.translate _ mv.1 1
    rw [hc]
    exact hb.2.1.1
  have htrans := foreign_lane_transit ancestry materials o x hx c (.q6 column index) hne
    (Tile.Construction.Progress.CaseHeadNoClaim.mem_intakeRoles c _ trivial) hp q hq hy hO
  rcases q6_classify c column index with hlane | hinter
  · have hn := (ancestry.registration o).node_eq
    rw [hx] at hn
    have hpoint : x.position=(ReceiverRole.move (hcode := hcode) (hseed := hseed)
        (context := c) (.q6 column index)).1 := (congrArg Prod.fst hn).trans hp
    rw [hpoint] at htrans
    have hports : ∀ b, (ReceiverRole.move (hcode := hcode) (hseed := hseed)
        (context := c) (.q6 column index)).1 ∉ Tile.Construction.Model.ServiceInstallLayout.portOwn
            code.tiles.length b := by
      obtain ⟨e,-,j,-,g,-,q,-,-,-,hports⟩ := hlane
      exact hports
    exact False.elim (Tile.Construction.Native.WritersFull.q6_not_cross code.tiles.length
        ⟨htrans,hports⟩ hlane)
  · exact hinter

/-- All actual foreign coincidences with the complete intake script are
Q6 interface cells. PROBE, resets and APEX are excluded by depth, CHAIN by
exact native crossing geometry, and claim by the actual outgoing envelope. -/
theorem foreign_intake_q6 (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source=.outgoing x) (c : ReceiverContext code)
    (hne : x.owner≠c.receiver) (r : ReceiverRole hcode hseed c)
    (hr : r ∈ Tile.Construction.Progress.CaseHeadNoClaim.intakeRoles hcode hseed c)
    (hp : (history.placement o).position=r.move.1) :
    ∃ (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length),
      r=.q6 column index ∧
      (r.move.1 ∈ Tile.Construction.Native.Writers.handOwn code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) ∨
       ∃ b, r.move.1 ∈ Tile.Construction.Model.ServiceInstallLayout.portOwn code.tiles.length
           b) := by
  obtain ⟨ρ,bay,hO⟩ := Tile.Construction.Labels.ForeignIntakeGeometry.registered_O_at ancestry o x
      hx
  have hi := Tile.Construction.Intake.Bands.isIntake_of_mem c r hr
  cases r with
  | q6 column index => exact ⟨column,index,rfl,
      foreign_q6_interface ancestry materials o x hx c column index hne hp hO⟩
  | chain index => exact False.elim (foreign_chain_miss ancestry materials o x hx c index hne hp hO)
  | probe row index =>
      exact False.elim (Tile.Construction.Labels.ForeignIntakeGeometry.foreign_not_deep ancestry
          materials o x hx c (.probe row index)
        hne hp (probe_deep c row index))
  | reset row index =>
      exact False.elim (Tile.Construction.Labels.ForeignIntakeGeometry.foreign_not_deep ancestry
          materials o x hx c (.reset row index)
        hne hp (reset_deep c row index))
  | apex index =>
      exact False.elim (Tile.Construction.Labels.ForeignIntakeGeometry.foreign_not_deep ancestry
          materials o x hx c (.apex index)
        hne hp (apex_deep c index))
  | claim =>
      exact False.elim (Tile.Construction.Labels.ForeignIntakeGeometry.foreign_no_claim ancestry
          materials o x hx c .claim hne hp trivial)
  | ret index => exact hi.elim
  | cd index => exact hi.elim

end ActualLane

end

end Tile.Construction.Labels.ForeignIntakeDisjoint

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms tdn11_kind_parity

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms foreign_lane_final

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms tdn_station_cells

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms tdn_route_cells

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms final_tdn_even

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms foreign_lane_transit

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms foreign_chain_miss

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms q6_classify

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms foreign_q6_interface

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms apex_deep

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms probe_high

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms reset_high

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms probe_deep

open Tile.Construction.Labels.ForeignIntakeDisjoint in
#print axioms reset_deep



end

-- source: Tile.Construction.Labels.ForeignIntakeSeed
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeSeed

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Progress.CaseHeadNoClaim

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- ForeignExportIntake for the complete original intake script. Every
possible actual foreign coincidence has now been excluded. -/
theorem foreignExportIntake_proof : ForeignExportIntake code hcode hseed := by
  intro st placements run raw ancestry materials child c role hreg hclaim hselect hund o x hx hne r
      hr hp
  obtain ⟨column,index,rfl,hinterface⟩ :=
    Tile.Construction.Labels.ForeignIntakeDisjoint.foreign_intake_q6 ancestry materials o x hx c hne
        r hr hp
  exact False.elim (foreign_q6_miss ancestry materials child c role hreg o x hx hne column index hp)

end

end Tile.Construction.Labels.ForeignIntakeSeed





end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Labels in
open Tile.Construction.Labels.ForeignIntakeSeed in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource in
open Tile.Construction.Progress.CaseHeadNoClaim in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1},
    ForeignExportIntake code hcode hseed :=
  @Tile.Construction.Labels.ForeignIntakeSeed.foreignExportIntake_proof
end
