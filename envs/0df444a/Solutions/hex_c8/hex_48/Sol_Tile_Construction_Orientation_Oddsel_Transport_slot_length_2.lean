-- Prove2me | solution 2 for Tile.Construction.Orientation.Oddsel.Transport.slot_length
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T21:49:42.239314+00:00
-- url     : https://prove2.me/submissions/a49e23af-dbaf-4b8b-b264-b37e59566af3

import Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp
import Definitions.hex_6d.hex_12.Def_Tile_Construction_Orientation_OddselEarly
import Definitions.hex_a3.hex_f3.Def_Tile_Construction_Odd_CbpRegistration_part2
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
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
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Nonempty
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Lex
import Mathlib.Order.Nat
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelClasses
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Antilipschitz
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

set_option autoImplicit false
set_option relaxedAutoImplicit false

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

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

theorem complete_of_completeB (h : D.completeB = true) : D.Complete := by
  unfold completeB at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hs, he⟩ := h
  constructor
  · intro b bp x hx q c hc
    have hbb : (b, bp) ∈ ([(false, false), (false, true), (true, false), (true, true)] :
        List (Bool × Bool)) := by cases b <;> cases bp <;> simp
    have := hs _ hbb x hx q (mem_directions q)
    rw [hc] at this
    simpa using this
  · intro v hv q L hL
    have := he v hv q (mem_directions q)
    rw [hL] at this
    simpa using this

end Data

namespace Data

variable (D : Data)

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Passes.Cbp.Elbow
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

theorem tile_elbow (D : Data) (κ : Kind) (r : Row) : D.elbow.tile κ r = D.tile κ r := rfl

end Tile.Construction.Passes.Cbp.Elbow



end

-- source: Tile.Construction.Odd.CbpRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Odd.CbpRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts (Admitted)

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Occurrence SourcePiece Root CbpExit SourceSuccessor)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.Select.Data (occList)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

namespace Elbow

theorem swapFace_involutive (e : Direction 3) : swapFace (swapFace e) = e := by
  obtain ⟨axis,sign⟩ := e
  fin_cases axis <;> cases sign <;> rfl

theorem faceFor_involutive (l : Label) (e : Direction 3) :
    faceFor l (faceFor l e) = e := by
  unfold faceFor
  split_ifs
  · exact swapFace_involutive e
  · rfl

/-- All four installed sides have these same symbolic shape constructors;
only their row-machine objects differ. No row list is expanded. -/
theorem source_slots (side : Fin 4) (read write : Bool) :
    (Tile.Construction.Family.Select.oddData side).slots read write = BF0o.slots read write := by
  fin_cases side <;> rfl

/-- The untouched source suffix has three structural regions: the
west store column above height one, the far guide, and the eastern route.
This projects scalar coordinates of the original shapes only. -/
theorem tail_slab (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11) :
    (x.1 0 = -1 ∧ 2 ≤ x.1 2) ∨ 17 ≤ x.1 1 ∨ 2 ≤ x.1 0 := by
  rw [source_slots] at hx
  cases read <;> cases write
  all_goals simp only [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
    List.drop_succ_cons,List.drop_zero,List.mem_cons,List.not_mem_nil,or_false] at hx
  all_goals repeat' rcases hx with rfl | hx
  all_goals try subst x
  all_goals norm_num [pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

theorem source_sites (side : Fin 4) :
    (Tile.Construction.Family.Select.oddData side).sites = BF0o.sites := by
  fin_cases side <;> rfl

/-- Completeness of the original symbolic site index confines every moved
label to one of the three original store constructors. Only the eight
original class slices are projected; machine rows are not inspected. -/
theorem moved_kind_at_store (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write)
    (e : Direction 3) (c : Nat) (selectors : List Sel)
    (hf : x.2.1.face e = some (c,selectors)) (hc : movedClass c) :
    ∃ j : Nat, j < 3 ∧
      (((Tile.Construction.Family.Select.oddData side).slots read write)[8+j]?).map
        (fun z => z.2.1) = some x.2.1 := by
  have hC := Data.complete_of_completeB _ (Tile.Construction.Passes.Cbp.StationLinks.odd_wf
      side).complete
  have hclass : x.2.1.classAt e = some c := by
    simp only [Kind.classAt,hf,Option.map_some]
  have hs := (hC.slots read write x hx e c hclass).2
  unfold Data.sitesOf at hs
  rw [source_sites] at hs
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals change _ ∈ [_,_] at hs
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hs
  all_goals rcases hs with ⟨hr,hw,_,hk,_⟩ | ⟨hr,hw,_,hk,_⟩
  all_goals subst read; subst write; rw [hk]; fin_cases side
  all_goals first
    | exact ⟨0,by omega,rfl⟩
    | exact ⟨1,by omega,rfl⟩
    | exact ⟨2,by omega,rfl⟩

/-- A constructor carrying a moved class cannot occur in the untouched prefix
or suffix. Projecting its one source marker avoids comparing whole
tiles or evaluating any rows. -/
theorem untouched_no_moved (side : Fin 4) (read write : Bool) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11)
    (e : Direction 3) (c : Nat) (selectors : List Sel)
    (hf : x.2.1.face e = some (c,selectors)) : ¬ movedClass c := by
  intro moved
  have hxall : x ∈ (Tile.Construction.Family.Select.oddData side).slots read write := by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  obtain ⟨j,hj,hkind⟩ := moved_kind_at_store side read write x hxall e c selectors hf moved
  have hm : marker j x.2.1 ∈
      (((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
        ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11).map
          (fun z => marker j z.2.1) := List.mem_map.mpr ⟨x,hx,rfl⟩
  rw [source_slots] at hm hkind
  cases read <;> cases write <;> interval_cases j
  all_goals change some _ = some _ at hkind
  all_goals have hk := Option.some.inj hkind
  all_goals rw [← hk] at hm
  all_goals simp only [marker,BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
    List.map,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    List.map_append,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    Nat.reduceEqDiff,ite_true,ite_false] at hm
  all_goals repeat' rcases hm with hm | hm
  all_goals cases hm

theorem transport_of_forwards {old new : PTile}
    (forward : ∀ e l, old e = some l → new (faceFor l e) = some l)
    (backward : ∀ e l, new e = some l → old (faceFor l e) = some l) :
    TileTransport old new := by
  intro e l
  constructor
  · exact backward e l
  · intro h
    simpa only [faceFor_involutive] using forward (faceFor l e) l h

theorem sa_tile_transport (a q : Label)
    (ha : movedClass a.1) (hq : ¬ movedClass q.1) :
    TileTransport (mk (some a) (some q) none none none none)
      (mk none (some q) none none none (some a)) := by
  apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,swapFace,ha,hq,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

theorem middle_tile_transport (a b : Label)
    (ha : movedClass a.1) (hb : movedClass b.1) :
    TileTransport (mk none (some a) none none none (some b))
      (mk (some b) none none none (some a) none) := by
  apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,swapFace,ha,hb,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

theorem sb_tile_transport (b q : Label)
    (hb : movedClass b.1) (hq : ¬ movedClass q.1) :
    TileTransport (mk none none none none (some b) (some q))
      (mk none (some b) none none none (some q)) := by
  apply transport_of_forwards
  all_goals intro e l hf
  all_goals obtain ⟨axis,sign⟩ := e
  all_goals fin_cases axis <;> cases sign
  all_goals simp [mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff] at hf
  all_goals subst l
  all_goals simp [faceFor,swapFace,hb,hq,mk,xm,xp,ym,yp,zm,zp,Fin.ext_iff]

theorem tile_eq_mk (D : Data) (k : Tile.Construction.Select.Select.Kind) (r : Row) :
    D.tile k r = mk
      (k.fxm.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fxp.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fym.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fyp.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fzm.map fun f => (f.1,f.2.map (evalSel D.keyOf r)))
      (k.fzp.map fun f => (f.1,f.2.map (evalSel D.keyOf r))) := by
  funext e
  unfold Data.tile Kind.face mk
  split_ifs <;> rfl

/-- All three original store tiles obey the same full-tile transport for
arbitrary row states. The matched source constructors are projected before
evaluating their symbolic faces. -/
theorem actual_store_transport (side : Fin 4) (read write : Bool) (r : Row)
    (a b c : Slot) (rest : List Slot)
    (hd : ((Tile.Construction.Family.Select.oddData side).slots read write).drop 8 = a :: b :: c ::
        rest) :
    TileTransport ((Tile.Construction.Family.Select.oddData side).tile a.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile
          (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1) r) ∧
    TileTransport ((Tile.Construction.Family.Select.oddData side).tile b.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile
          (Tile.Construction.Passes.Cbp.Elbow.elbowKind a.2.1 b.2.1) r) ∧
    TileTransport ((Tile.Construction.Family.Select.oddData side).tile c.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile
          (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1) r) := by
  rw [source_slots] at hd
  cases read <;> cases write
  all_goals change _ :: _ :: _ :: _ = a :: b :: c :: rest at hd
  all_goals obtain ⟨ha,ht⟩ := List.cons.inj hd
  all_goals obtain ⟨hb,ht⟩ := List.cons.inj ht
  all_goals obtain ⟨hc,_⟩ := List.cons.inj ht
  all_goals subst a; subst b; subst c
  all_goals simp only [tile_eq_mk,Tile.Construction.Passes.Cbp.Elbow.saKind,
      Tile.Construction.Passes.Cbp.Elbow.elbowKind,Tile.Construction.Passes.Cbp.Elbow.sbKind,
    BF0o.k8,BF0o.k9,BF0o.k10,BF0o.k11,BF0o.k133,BF0o.k134,
    BF0o.k195,BF0o.k196,BF0o.k197,BF0o.k252,BF0o.k253,BF0o.k254,
    Option.map_none,Option.map_some,List.map_cons,List.map_nil,evalSel]
  all_goals constructor
  all_goals first
    | (apply sa_tile_transport <;> simp [movedClass])
    | constructor
  all_goals first
    | (apply middle_tile_transport <;> simp [movedClass])
    | (apply sb_tile_transport <;> simp [movedClass])

/-- The three store positions are absent from the untouched source part. -/
theorem untouched_positions (side : Fin 4) (read write : Bool) (p : Position 3)
    (hp : p ∈ (((Tile.Construction.Family.Select.oddData side).slots read write).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots read write).drop 11).map Prod.fst) :
    p ≠ anchor read ∧ p ≠ anchor read + pos (-1) 0 0 ∧
      p ≠ anchor read + pos (-1) 0 1 := by
  rw [List.map_append,List.mem_append] at hp
  rcases hp with hp | hp
  · rw [source_slots] at hp
    refine ⟨?_,?_,?_⟩
    all_goals intro h; subst p; cases read <;> cases write
    all_goals simp [BF0o.slots,BF0o.slots00,BF0o.slots01,BF0o.slots10,BF0o.slots11,
      anchor,pos,funext_iff,Fin.forall_fin_succ] at hp
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    have slab := tail_slab side read write x hx
    refine ⟨?_,?_,?_⟩
    all_goals intro h; rw [h] at slab; cases read
    all_goals norm_num [anchor,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at slab

theorem tileMap_spec (side : Fin 4) (u : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).stock) :
    tileMap side u ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock ∧
      TileTransport u (tileMap side u) := by
  simp only [tileMap,dif_pos hu]
  exact Classical.choose_spec (stock_image side u hu)

theorem tileMap_eq (side : Fin 4) (u v : PTile)
    (hu : u ∈ (Tile.Construction.Family.Select.oddData side).stock) (ht : TileTransport u v) :
    tileMap side u = v := (tileMap_spec side u hu).2.unique ht

/-- Untouched source slots retain their complete positioned tile. -/
theorem map_untouched (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) (x : Slot)
    (hx : x ∈ ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8 ++
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11) :
    mapMove side r.b (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) =
      (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
  have hp := untouched_positions side r.b r.bp x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)
  have hall : x ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    rcases List.mem_append.mp hx with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  have ht : TileTransport ((Tile.Construction.Family.Select.oddData side).tile x.2.1 r)
      ((Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
    apply untouched_tile
    intro e cls selectors hf
    exact untouched_no_moved side r.b r.bp x hx e cls selectors hf
  have hm := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      x hall) ht
  simp only [mapMove,cellMap,if_neg hp.2.1,hm]

/-- The three moved slots use their original row and exact new positions. -/
theorem map_store (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows)
    (a b c : Slot) (rest : List Slot)
    (hd : ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 8 = a :: b :: c ::
        rest) :
    mapMove side r.b (a.1,(Tile.Construction.Family.Select.oddData side).tile a.2.1 r) =
      ((Tile.Construction.Select.OddElbowSource.saSlot a).1,
        (Tile.Construction.Family.Select.oddData side).tile
            (Tile.Construction.Select.OddElbowSource.saSlot a).2.1 r) ∧
    mapMove side r.b (b.1,(Tile.Construction.Family.Select.oddData side).tile b.2.1 r) =
      ((Tile.Construction.Select.OddElbowSource.elbowSlot a b).1,
        (Tile.Construction.Family.Select.oddData side).tile
            (Tile.Construction.Select.OddElbowSource.elbowSlot a b).2.1 r) ∧
    mapMove side r.b (c.1,(Tile.Construction.Family.Select.oddData side).tile c.2.1 r) =
      ((Tile.Construction.Select.OddElbowSource.sbSlot b c).1,
        (Tile.Construction.Family.Select.oddData side).tile
            (Tile.Construction.Select.OddElbowSource.sbSlot b c).2.1 r) := by
  have ha : a ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8); rw [hd]; simp
  have hb : b ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8); rw [hd]; simp
  have hc : c ∈ (Tile.Construction.Family.Select.oddData side).slots r.b r.bp := by
    apply List.mem_of_mem_drop (i := 8); rw [hd]; simp
  have ht := actual_store_transport side r.b r.bp r a b c rest hd
  have ta := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      a ha) ht.1
  have tb := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      b hb) ht.2.1
  have tc := tileMap_eq side _ _ ((Tile.Construction.Family.Select.oddData side).tile_mem_stock r hr
      c hc) ht.2.2
  simp only [mapMove,Tile.Construction.Select.OddElbowSource.saSlot,
      Tile.Construction.Select.OddElbowSource.elbowSlot,
    Tile.Construction.Select.OddElbowSource.sbSlot,ta,tb,tc,Prod.mk.injEq,and_true]
  rw [source_slots] at hd
  cases hread : r.b <;> cases hwrite : r.bp
  all_goals rw [hread,hwrite] at hd
  all_goals change _ :: _ :: _ :: _ = a :: b :: c :: rest at hd
  all_goals obtain ⟨ha,ht⟩ := List.cons.inj hd
  all_goals obtain ⟨hb,ht⟩ := List.cons.inj ht
  all_goals obtain ⟨hc,_⟩ := List.cons.inj ht
  all_goals subst a; subst b; subst c
  all_goals simp [cellMap,anchor,hread,pos,funext_iff,Fin.forall_fin_succ]

/-- Spatial and full-tile transport gives exactly the installed elbowed
station, preserving its original ordering and arbitrary row states. -/
theorem map_station (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).rows) :
    (Tile.Construction.Head.EvenCbpRegistration.station
        (Tile.Construction.Family.Select.oddData side) r).map (mapMove side r.b) =
      Tile.Construction.Head.EvenCbpRegistration.station
          (Tile.Construction.Family.Select.oddData side).elbow r := by
  obtain ⟨a,b,c,rest,hd,_,hn⟩ := actual_slots side r.b r.bp
  have ho : (Tile.Construction.Family.Select.oddData side).slots r.b r.bp =
      ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8 ++ a :: b :: c ::
          rest := by
    conv_lhs => rw [← List.take_append_drop 8 ((Tile.Construction.Family.Select.oddData side).slots
        r.b r.bp)]
    rw [hd]
  have hs : ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).drop 11 = rest := by
    have h := congrArg (List.drop 3) hd
    simpa only [List.drop_drop,List.drop_succ_cons,List.drop_zero] using h
  have hp : ∀ x ∈ ((Tile.Construction.Family.Select.oddData side).slots r.b r.bp).take 8,
      mapMove side r.b (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) =
        (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
    intro x hx
    exact map_untouched side r hr x (List.mem_append.mpr (Or.inl hx))
  have htail : ∀ x ∈ rest,
      mapMove side r.b (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) =
        (x.1,(Tile.Construction.Family.Select.oddData side).tile x.2.1 r) := by
    intro x hx
    exact map_untouched side r hr x (List.mem_append.mpr (Or.inr (hs.symm ▸ hx)))
  have hstore := map_store side r hr a b c rest hd
  unfold Tile.Construction.Head.EvenCbpRegistration.station
  rw [hn]
  conv_lhs => rw [ho]
  simp only [List.map_append,List.map_cons,List.map_map,
      Tile.Construction.Passes.Cbp.Elbow.tile_elbow,
    Function.comp_def]
  rw [List.map_congr_left hp,List.map_congr_left htail,hstore.1,hstore.2.1,hstore.2.2]

end Elbow

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

open Tile.Construction.Head.EvenCbpRegistration (station route)

end

end Tile.Construction.Odd.CbpRegistration



end

-- source: Tile.Construction.Orientation.Oddsel
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Oddsel

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Select.Select.Data (occList)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk)

open Tile.Construction.Orientation.SelectOccurrence (Occurrence)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Select.Select.Data.stock Tile.Construction.Select.Select.Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

noncomputable section

namespace Transport

open Tile.Construction.Odd.CbpRegistration.Elbow

open Tile.Construction.Passes.Cbp.StationLinks

theorem map_station (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows) :
    (Tile.Construction.Head.EvenCbpRegistration.station (Tile.Construction.Family.Select.oddData k)
        r).map (mapMove k r.b) =
      Tile.Construction.Head.EvenCbpRegistration.station
          (Tile.Construction.Family.Select.oddData k).elbow r :=
  Tile.Construction.Odd.CbpRegistration.Elbow.map_station k r hr

theorem slot_length_proof (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows) :
    ((Tile.Construction.Family.Select.oddData k).elbow.slots r.b r.bp).length =
      ((Tile.Construction.Family.Select.oddData k).slots r.b r.bp).length := by
  have h := congrArg List.length (map_station k r hr)
  simpa only [Tile.Construction.Head.EvenCbpRegistration.station, List.length_map] using h.symm

end Transport

namespace OddOccurrence

variable {k : Fin 4}

end OddOccurrence

namespace OddSupport

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

end OddSupport

namespace OldReceiver

end OldReceiver

namespace OldReceiver

end OldReceiver

namespace OldReceiver

end OldReceiver

namespace OddHead

open Tile.Construction.Orientation.SelectOddExtras (sourceHead sourceBlank)

open Tile.Construction.Family.SelectKeyedRoute (Key)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Labels.SelExhaustion (σk σk_symm)

open Tile.Construction.Orientation.SelectKeyedFibre (renderKeyed)

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.DepositRepairStock (PortCover)

end OddHead

end

end Tile.Construction.Orientation.Oddsel



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Orientation in
open Tile.Construction.Orientation.Oddsel in
open Tile.Construction.Orientation.Oddsel.Transport in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.Data (occList) in
open Tile.Construction.Native.SelectClassifier (renderSelect) in
open Tile.Construction.Labels.SelExhaustion (σk) in
open Tile.Construction.Orientation.SelectOccurrence (Occurrence) in
open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory) in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock) in
open Tile.Construction.Passes.Cbp.StationLinks in
theorem solution :
    ∀ (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows),
    ((Tile.Construction.Family.Select.oddData k).elbow.slots r.b r.bp).length =
      ((Tile.Construction.Family.Select.oddData k).slots r.b r.bp).length :=
  @Tile.Construction.Orientation.Oddsel.Transport.slot_length_proof
end
