-- Prove2me | solution 1 for Tile.Construction.Family.FRoot.FTrv.trv_stem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:09:16.753585+00:00
-- url     : https://prove2.me/submissions/62180f83-70bd-4857-b2ba-21837c169f94

import Definitions.hex_df.hex_b7.Def_Tile_Construction_Family_ApexSeamF0GuideFree_grp
import Definitions.hex_93.hex_db.Def_Tile_Construction_Travel_TrvFamily
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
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
import Init.Data.Option.Basic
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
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
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lex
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Travel.TrvStation
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling

open Tile.Construction.Travel.TrvReader

open Tile.Construction.Travel.TrvStore

open Tile.Construction.Travel.TrvReturn

open Tile.Construction.Travel.TrvGuide

theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Travel.TrvStation



end

-- source: Tile.Construction.Travel.TrvFamily
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_trvFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ trvFamily.stock ↔
      t ∈ Tile.Construction.Travel.TrvStation.stationFamily.stock ∨
      t ∈ Tile.Construction.Travel.TrvRoute.routeFamily.stock := by
  simp only [trvFamily, Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Travel.TrvFamily



end

-- source: Tile.Construction.Family.AlphabetPresenter
section

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

end CBP

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

namespace NP

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

section Lo

/-- Every TRAVEL source state name begins with `TRV`. -/
theorem trv_ssn (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ r, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV" ++ r := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  generalize Tile.Construction.Travel.TrvControl.stateName s = n
  cases n with
  | q c =>
    refine ⟨".q" ++ toString c, ?_⟩
    show "TRV.q" ++ toString c = _
    rw [← String.append_assoc, show ("TRV" ++ ".q" : String) = "TRV.q" by decide]
  | header m =>
    cases m
    all_goals first | exact ⟨".HD", by decide⟩ | exact ⟨".HT", by decide⟩
  | final k =>
    refine ⟨".END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, ?_⟩
    show "TRV.END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k = _
    rw [← String.append_assoc, show ("TRV" ++ ".END." : String) = "TRV.END." by decide]

/-- Every DELAY state name begins with `DLY.`. -/
theorem dly_ssn (s : Tile.Construction.Passes.Delay.Control.DState) :
    ∃ r, Tile.Construction.Passes.Delay.Control.stateName s = "DLY." ++ r := by
  obtain ⟨v, hv⟩ := s
  cases v with
  | idle phase =>
    refine ⟨"I" ++ toString phase.val, ?_⟩
    show "DLY.I" ++ toString phase.val = _
    rw [← String.append_assoc, show ("DLY." ++ "I" : String) = "DLY.I" by decide]
  | output phase first held seen =>
    refine ⟨"O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen, ?_⟩
    show "DLY.O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen = _
    simp only [String.append_assoc]
    rw [show ("DLY.O" : String) = "DLY." ++ "O" by decide, String.append_assoc]

end Lo

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end NP

open Tile.ATAM Tile.Geometry Tile.Simulation

end Tile.Construction.Family.AlphabetPresenter

set_option autoImplicit false

namespace Tile.Construction.Family.AlphabetPresenter

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end Z10BT

end Tile.Construction.Family.AlphabetPresenter



end

-- source: Tile.Construction.Family.FRootStems
section

set_option autoImplicit false

namespace Tile.Construction.Family.FRoot

theorem sep_0 : "c43-r1-north[" ∈ fRoots := List.Mem.head _

theorem sep_1 : "c43-r1-guide-" ∈ fRoots := List.Mem.tail _ (List.Mem.head _)

theorem sep_2 : "c43-r1-edge[" ∈ fRoots := List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

theorem sep_3 : "c43-r1-reset-" ∈ fRoots :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))

theorem Pre.intro {p ℓ : String} (hs : p ∈ fRoots) (hp : p.toList <+: ℓ.toList) : Pre ℓ :=
  ⟨p, hs, hp⟩

theorem Stem.lit {ℓ : String} (h : Pre ℓ) : Stem ℓ := by
  obtain ⟨p, hs, t, ht⟩ := h
  refine ⟨p, String.ofList t, hs, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- `String.intercalate` with a literal first field: the first field leads. -/
theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

/-- Two leading fields. -/
theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r := by
  obtain ⟨r, hr⟩ := intercalate_head b fs
  exact ⟨r, by rw [String.intercalate_cons_cons, hr, String.append_assoc, String.append_assoc,
    String.append_assoc]⟩

end Tile.Construction.Family.FRoot



end

-- source: Tile.Construction.Family.FRootTrv
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FRoot

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.AlphabetPresenter

namespace FTrv

theorem allStem_nil : AllStem [] := by intro x hx; simp at hx

theorem allStem_append {a b : List (Position 3 × PhysicalTile 3 String)}
    (ha : AllStem a) (hb : AllStem b) : AllStem (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem allStem_cons {x : Position 3 × PhysicalTile 3 String}
    {l : List (Position 3 × PhysicalTile 3 String)}
    (hx : TileStem x.2) (hl : AllStem l) : AllStem (x :: l) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | h
  · exact hx
  · exact hl y h

theorem allStem_map {α : Type} (l : List α)
    (f : α → Position 3 × PhysicalTile 3 String)
    (h : ∀ a ∈ l, TileStem (f a).2) : AllStem (l.map f) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact h a ha

theorem allStem_flatMap {α : Type} (l : List α)
    (f : α → List (Position 3 × PhysicalTile 3 String))
    (h : ∀ a ∈ l, AllStem (f a)) : AllStem (l.flatMap f) := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
  exact h a ha x hx

section Shared

/-- Every DELAY north17 station port: parity, then the state-name root `DLY.`. -/
theorem dly_north_stem (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    Stem (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port) := by
  cases port with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := NP.dly_ssn s
    cases p <;>
      (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.Control.sourceStateName,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                          repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                                      first
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                              (by decide)))) | apply Stem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := NP.dly_ssn c
    cases p <;>
      (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple,
        Tile.Construction.Passes.Delay.Control.sourceStateName,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                          repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                                      first
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                              (by decide)))) | apply Stem.append)))))))

theorem dly_lo_stem (μ p s) (n : Nat) :
    Stem (Tile.Construction.Passes.Delay.NorthSpelling.spell μ (.lo p s n)) := dly_north_stem _ _

theorem tdm_passName_root (j : Tile.Construction.Passes.Tdm.Core.Pass) :
    ∃ r, Tile.Construction.Passes.Tdm.Core.passName j = "T" ++ r :=
  ⟨"DM." ++ toString (j.val + 1), by
    unfold Tile.Construction.Passes.Tdm.Core.passName
    rw [← String.append_assoc, show ("T" ++ "DM." : String) = "TDM." by decide]⟩

/-- A TDM station label: `north17[base,<family>[<parity>,<parity>:kTDM.…`. -/
theorem tdm_baseLab_stem (μ : Tile.Construction.Passes.Tdm.Core.Mode) (family : String)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (p : Tile.Construction.Passes.Tdm.Core.Parity)
        (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdm.North.baseLab μ family
      (Tile.Construction.Passes.Tdm.Core.parityName p ::
          Tile.Construction.Passes.Tdm.North.stateName j p :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head2 (Tile.Construction.Passes.Tdm.Core.parityName p)
    (Tile.Construction.Passes.Tdm.North.stateName j p) fields
  obtain ⟨t, ht⟩ := tdm_passName_root j
  unfold Tile.Construction.Passes.Tdm.North.baseLab Tile.Construction.Passes.Tdm.North.rawLab
      Tile.Construction.Passes.Tdm.Core.modeSpell
  rw [hr]
  apply Stem.append
  cases p
  · have h := (Stem.lit he).append
      ("," ++ Tile.Construction.Passes.Tdm.North.stateName j false ++ r ++ "]" ++ "]]")
    have e : ("[e" : String) = "[" ++ "e" := by decide
    simpa only [Tile.Construction.Passes.Tdm.Core.parityName, Bool.false_eq_true, ↓reduceIte, e,
      String.append_assoc] using h
  · have h := (Stem.lit ho).append (t ++ r ++ "]" ++ "]]")
    have e : ("[o,o:kT" : String) = "[" ++ ("o" ++ ("," ++ ("o" ++ (":k" ++ "T")))) := by decide
    simpa only [Tile.Construction.Passes.Tdm.Core.parityName,
        Tile.Construction.Passes.Tdm.North.stateName, ht, ↓reduceIte, e,
      String.append_assoc] using h

theorem tdm_localLab_stem (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (μ : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) (family : String) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdm.North.localLab j μ p family fields) :=
  tdm_baseLab_stem μ family j p fields he ho

theorem tdm_lo_stem (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (μ : Tile.Construction.Passes.Tdm.Core.Mode)
    (p : Tile.Construction.Passes.Tdm.Core.Parity) (k : Nat) :
        Stem (Tile.Construction.Passes.Tdm.North.lo j μ p k) :=
  tdm_localLab_stem j μ p "lo" _ (by ((
                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                          first
                                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                  (by decide)
                                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                  (by decide))))))) (by ((
                                                         ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                          first
                                                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                  (by decide)
                                                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                  (by decide)
                                                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                  (by decide)
                                                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                  (by decide)
                                                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                  (by decide)
                                                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                  (by decide)))))))

end Shared

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

/-- Every north17 station port of TRAVEL: parity, then the state-name root `TRV`. -/
theorem trv_northPort_stem (g : NorthPort) : Stem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := NP.trv_ssn s
    cases p <;>
      (dsimp only [northPortSpell, northBase, Tile.Construction.Travel.TrvSpelling.sourceStateName,
          paritySpell]
       ((
           (simp only [hr, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                               repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                           first
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                   (by decide)))) | apply Stem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := NP.trv_ssn c
    cases p <;>
      (dsimp only [northPortSpell, northBase, transitionTuple,
        Tile.Construction.Travel.TrvSpelling.sourceStateName, paritySpell]
       ((
           (simp only [hr, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                               repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                           first
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                   (by decide)))) | apply Stem.append)))))))

theorem trv_lo_stem (p s) (n : Nat) :
    Stem (Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s n)) := trv_northPort_stem _

/-- Every TRAVEL guide port: parity, then the state-name root. -/
theorem trv_guidePort_stem (p : Parity) (next : Tile.Construction.Travel.TrvControl.State)
    (g : GuidePort) : Stem (guidePortSpell p next g) := by
  obtain ⟨r, hr⟩ := NP.trv_ssn next
  cases g <;> cases p <;> (dsimp only [guidePortSpell, paritySpell]; ((
                                                                         (simp only [hr, ↓reduceIte, ← String.append_assoc,
                                                                             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                             repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                                                         first
                                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                                                 (by decide)
                                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                                                 (by decide)
                                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                                                 (by decide)
                                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                                                 (by decide)
                                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                                                 (by decide)
                                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                                                 (by decide)))) | apply Stem.append)))))))

/-- Every TRAVEL route key name begins with `TRV`. -/
theorem trv_keyName_root (k : Tile.Construction.Travel.TrvKey.Key) :
    ∃ r, Tile.Construction.Travel.TrvKey.keyName k = "TRV" ++ r := by
  cases k with
  | contD => exact ⟨"cD", by decide⟩
  | contT => exact ⟨"cT", by decide⟩
  | nextD => exact ⟨"nD", by decide⟩
  | nextT => exact ⟨"nT", by decide⟩
  | delayD => exact ⟨"dlyD", by decide⟩
  | delayT => exact ⟨"dlyT", by decide⟩
  | tdmD => exact ⟨"tdmD", by decide⟩
  | tdmT => exact ⟨"tdmT", by decide⟩
  | tdn0 => exact ⟨"tdn0", by decide⟩
  | tdn1 => exact ⟨"tdn1", by decide⟩
  | tdn3 => exact ⟨"tdn3", by decide⟩

/-- The station reset start: the token is a `TRV…` key, `dormant-bad`, or `dormant-TRV…`. -/
theorem trv_resetStartSpell_stem (p : Parity) (s : Tile.Construction.Travel.TrvControl.State) :
    Stem (resetStartSpell p s) := by
  obtain ⟨r, hr⟩ := NP.trv_ssn s
  cases p
  · dsimp only [resetStartSpell, paritySpell]
    ((
        ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
            String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                             repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                         first
                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                 (by decide)
                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                 (by decide)
                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                 (by decide)
                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                 (by decide)
                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                 (by decide)
                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                 (by decide)))) | apply Stem.append))))))
  · dsimp only [resetStartSpell, paritySpell, resetTokenSpell]
    split
    · rename_i key _
      obtain ⟨t, ht⟩ := trv_keyName_root key
      ((
          (simp only [ht, ↓reduceIte, ← String.append_assoc,
              String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                              repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                          first
                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                  (by decide)
                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                  (by decide)
                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                  (by decide)
                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                  (by decide)
                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                  (by decide)
                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                  (by decide)))) | apply Stem.append))))))
    · ((
          ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
              String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                               repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                           first
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                   (by decide)
                                                               | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                   (by decide)))) | apply Stem.append))))))
    · ((
          (simp only [hr, ↓reduceIte, ← String.append_assoc,
              String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                              repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                          first
                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                  (by decide)
                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                  (by decide)
                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                  (by decide)
                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                  (by decide)
                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                  (by decide)
                                                              | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                  (by decide)))) | apply Stem.append))))))

theorem trv_resetStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (resetStart p k) := by
  obtain ⟨t, ht⟩ := trv_keyName_root k
  cases p <;> (dsimp only [resetStart, paritySpell]; ((
                                                         (simp only [ht, ↓reduceIte, ← String.append_assoc,
                                                             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                             repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                                         first
                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                                 (by decide)))) | apply Stem.append)))))))

/-- A keyed route label stems as soon as its `c43-r1-<family>` head does. -/
theorem trv_routeLabel_stem (k : Tile.Construction.Travel.TrvKey.Key) (family : String)
    (fields : List String) (h : Pre ("c43-r1-" ++ family)) :
    Stem (routeLabel k family fields) := by
  simp only [routeLabel, keyed, ← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

/-- A keyed route label of the family `edge` stems at its first field. -/
theorem trv_routeLabel_stem1 (k : Tile.Construction.Travel.TrvKey.Key) (family f0 : String)
    (fields : List String) (h : Pre ("c43-r1-" ++ family ++ "[" ++ f0)) :
    Stem (routeLabel k family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  simp only [routeLabel, keyed, hr, ← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem trv_tailEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    Stem (tailEdge p k i) := trv_routeLabel_stem1 _ _ _ _ (by ((
                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                                   first
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                           (by decide)))))))

theorem trv_tailFork_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (tailFork p k) := trv_routeLabel_stem _ _ _ (by ((
                                                             ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                              first
                                                                                                  | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                      (by decide)
                                                                                                  | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                      (by decide)))))))

theorem trv_lowerStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool) :
    Stem (lowerStart p k b) := trv_routeLabel_stem _ _ _ (by ((
                                                                 ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                                  first
                                                                                                      | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                          (by decide)
                                                                                                      | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                          (by decide)))))))

theorem trv_lowerEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool)
    (i : Nat) :
    Stem (lowerEdge p k b i) := trv_routeLabel_stem1 _ _ _ _ (by ((
                                                                     ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                                      first
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                              (by decide)
                                                                                                          | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                              (by decide)))))))

theorem trv_westIn_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (westIn p k) := trv_routeLabel_stem _ _ _ (by ((
                                                           ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                            first
                                                                                                | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                    (by decide)
                                                                                                | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                    (by decide)))))))

theorem trv_westEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    Stem (westEdge p k i) := trv_routeLabel_stem1 _ _ _ _ (by ((
                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                                   first
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                           (by decide)))))))

theorem trv_westArrive_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (westArrive p k) := trv_routeLabel_stem _ _ _ (by ((
                                                               ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                                first
                                                                                                    | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                        (by decide)))))))

theorem trv_upperStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (upperStart p k) := trv_routeLabel_stem _ _ _ (by ((
                                                               ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                                first
                                                                                                    | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                        (by decide)
                                                                                                    | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                        (by decide)))))))

theorem trv_headEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    Stem (headEdge p k i) := trv_routeLabel_stem1 _ _ _ _ (by ((
                                                                  ((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                                   first
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                           (by decide)
                                                                                                       | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                           (by decide)))))))

/-- A TDN launch `lo[<parity>,<parity>:kTDN.<pass>,3]`. -/
theorem trv_tdnLaunch_stem (q : Parity) (n : Nat) : Stem (tdnLaunch q n) := by
  cases q <;> (dsimp only [tdnLaunch, paritySpell]; ((
                                                        ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                                                            String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                             repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.FRoot in (
                                                                                                         first
                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_0
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_1
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_2
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_3
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_4
                                                                                                                 (by decide)
                                                                                                             | exact Tile.Construction.Family.FRoot.Pre.intro Tile.Construction.Family.FRoot.sep_5
                                                                                                                 (by decide)))) | apply Stem.append)))))))

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port of that machine. -/
theorem trv_nextLaunch_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    Stem (nextLaunch p k) := by
  cases k <;> (dsimp only [nextLaunch, trvLaunch, delayLaunch, tdmLaunch]; try simp only []) <;>
  first
    | with_reducible exact trv_lo_stem _ _ _
    | with_reducible exact dly_lo_stem _ _ _ _
    | with_reducible exact tdm_lo_stem _ _ _ _
    | with_reducible exact trv_tdnLaunch_stem _ _

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : Stem g₁) (h₂ : Stem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_readerTile_stem (p : Parity) (s : State) (b : Bool) (r : Role) :
    TileStem (readerTile p s b r) := by
  intro e l h
  cases r <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact trv_northPort_stem _

theorem trv_rawStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (rawStorePiece p s b) := by
  have hn := trv_northPort_stem
  unfold rawStorePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append (allStem_append
    (allStem_cons ?_ allStem_nil) ?_) (allStem_cons ?_ (allStem_cons ?_ allStem_nil)))
    (allStem_map _ _ ?_)) ?_
  · dsimp only [startTile]; split_ifs <;> exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
    · exact allStem_nil
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · intro i _; exact trv_tile2_stem _ _ _ _ (hn _) (hn _)
  · split_ifs
    · simp only [oddTerminal]
      repeat (first | exact allStem_nil |
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ‹_› |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    · simp only [evenTerminal]
      repeat (first | exact allStem_nil |
        refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)

theorem trv_changedStoreTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact ht e l h

theorem trv_nativeStorePiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeStorePiece p s b) := by
  unfold nativeStorePiece
  dsimp only
  apply allStem_flatMap
  intro x hx
  obtain ⟨q, t⟩ := x
  have ht : TileStem t := trv_rawStorePiece_stem p s b _ hx
  dsimp only
  split_ifs
  · exact allStem_cons (trv_tile2_stem _ _ _ _ (trv_northPort_stem _) (trv_northPort_stem _))
      (allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil)
  · exact allStem_cons (trv_changedStoreTile_stem p s b q t ht) allStem_nil

theorem trv_returnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact trv_northPort_stem _

theorem trv_changedReturnTile_stem (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact trv_northPort_stem _
  · cases h; exact trv_northPort_stem _
  · exact trv_returnTile_stem p s b i e l h

theorem trv_changedLoTile_stem (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String) (ht : TileStem t) :
    TileStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (cases h; exact trv_guidePort_stem _ _ _)
    | exact ht e l h

theorem trv_nativeReturnPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (nativeReturnPiece p s b) := by
  have hn := trv_northPort_stem
  unfold nativeReturnPiece
  refine allStem_append ?_ ?_
  · unfold nativeReturnPath
    dsimp only
    apply allStem_flatMap
    intro i _
    split_ifs
    · exact allStem_cons (trv_changedReturnTile_stem p s b i)
        (allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil)
    · exact allStem_cons (trv_changedReturnTile_stem p s b i) allStem_nil
  · apply allStem_map
    intro x hx
    obtain ⟨q, t⟩ := x
    apply trv_changedLoTile_stem
    have hl : AllStem (if p = .odd then oddLoTail p s b else evenLoTail p s b) := by
      split_ifs
      · simp only [oddLoTail]
        exact allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) allStem_nil
      · simp only [evenLoTail]
        repeat (first | exact allStem_nil |
          refine allStem_cons (trv_tile2_stem _ _ _ _ (hn _) (hn _)) ?_)
    exact hl _ hx

theorem trv_guideTile_stem (p : Parity) (next : State) (i : Fin 63) :
    TileStem (guideTile p next i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact trv_guidePort_stem _ _ _

theorem trv_forkTile_stem (p : Parity) (s : State) (b : Bool) :
    TileStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> cases h
  · exact trv_guidePort_stem _ _ _
  · exact trv_northPort_stem _
  · exact trv_resetStartSpell_stem _ _

/-- Every placed tile of a TRAVEL station has only stemmed labels. -/
theorem trv_stationPiece_stem (p : Parity) (s : State) (b : Bool) :
    AllStem (stationPiece p s b) := by
  unfold stationPiece nativeStationPiece
  refine allStem_append (allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_)
    (allStem_cons (trv_forkTile_stem p s b) allStem_nil)
  · unfold readerPiece
    exact allStem_map _ _ (fun r _ => trv_readerTile_stem p s b r)
  · exact trv_nativeStorePiece_stem p s b
  · exact trv_nativeReturnPiece_stem p s b
  · unfold guidePiece
    exact allStem_map _ _ (fun i _ => trv_guideTile_stem p _ i)

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

theorem trv_serialTile_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length)
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TileStem (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  cases finalPort with
  | none =>
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
  | some dg =>
    obtain ⟨d₀, g₀⟩ := dg
    split_ifs at h
    all_goals first
      | (cases h; exact hin)
      | (cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hedge _)
      | (simp only at h; split_ifs at h; cases h; exact hfin d₀ _ rfl)

theorem trv_serialPiece_stem (xs : List Pt) (producer : Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    AllStem (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allStem_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

theorem trv_twoTile_stem (a b : String) (ha : Stem a) (hb : Stem b) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_westTile_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Fin 30) :
    TileStem (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_stem _ _
    · exact trv_westEdge_stem _ _ _
  · split
    · exact trv_westEdge_stem _ _ _
    · exact trv_westArrive_stem _ _

theorem trv_threeTile_stem (a b c : String) (ha : Stem a) (hb : Stem b) (hc : Stem c) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only stemmed labels. -/
theorem trv_routePiece_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (n0 : Fin 5) :
    AllStem (routePiece p k n0) := by
  unfold routePiece
  dsimp only
  refine allStem_append (allStem_append (allStem_append ?_ ?_) ?_) ?_
  · unfold tailPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_resetStart_stem p k)
      (trv_tailEdge_stem p k) (by intro d g h; cases h; exact trv_tailFork_stem p k)
  · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_tailFork_stem p k)
      (trv_lowerStart_stem p k true) (trv_upperStart_stem p k)) allStem_nil
  · apply allStem_flatMap
    intro j _
    unfold segmentPiece
    dsimp only
    refine allStem_append (allStem_append ?_ ?_) ?_
    · unfold lowerPiece
      exact trv_serialPiece_stem _ _ _ _ _ (trv_lowerStart_stem p k _)
        (trv_lowerEdge_stem p k _) (by intro d g h; cases h; exact trv_westIn_stem p k)
    · unfold westPiece
      exact allStem_map _ _ (fun i _ => trv_westTile_stem p k i)
    · exact allStem_cons (trv_threeTile_stem _ _ _ (trv_westArrive_stem p k)
        (trv_lowerStart_stem p k false) (trv_upperStart_stem p k)) allStem_nil
  · unfold headPiece
    exact trv_serialPiece_stem _ _ _ _ _ (trv_upperStart_stem p k)
      (trv_headEdge_stem p k) (by intro d g h; cases h; exact trv_nextLaunch_stem p k)

end TRVRoute

/-- **TRAVEL face labels are stemmed.**  Every face label generated by the
frame-zero TRAVEL family (stations and the eleven keyed return routes)
begins with a separating literal stem.  Proof: a station or route index
names a placed tile of `stationPiece` / `routePiece`, and every placed tile
of those lists has only stemmed labels (`trv_stationPiece_stem`,
`trv_routePiece_stem`). -/
theorem trv_stem_proof :
    Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  have ht : Tile.Construction.Travel.TrvFamily.trvFamily.gen i ∈
      Tile.Construction.Travel.TrvFamily.trvFamily.stock :=
          Tile.Construction.Family.Family.mem_stock.mpr ⟨i, rfl⟩
  generalize Tile.Construction.Travel.TrvFamily.trvFamily.gen i = t at ht h
  rcases (Tile.Construction.Travel.TrvFamily.mem_trvFamily_stock_iff t).mp ht with hs | hr
  · obtain ⟨p, u, b, q, hm⟩ := (Tile.Construction.Travel.TrvStation.mem_stationFamily_stock_iff
      t).mp hs
    exact trv_stationPiece_stem p u b (q, t) hm e l h
  · obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hr
    exact trv_routePiece_stem i.1.1 i.1.2.1 i.1.2.2 _ (List.getElem_mem i.2.isLt) e l h

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FTrv

end Tile.Construction.Family.FRoot



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.FRoot in
open Tile.Construction.Family.FRoot.FTrv in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvControl in
open Tile.Construction.Travel.TrvReader in
open Tile.Construction.Travel.TrvStore in
open Tile.Construction.Travel.TrvReturn in
open Tile.Construction.Travel.TrvGuide in
open Tile.Construction.Travel.TrvStation in
open Tile.Construction.Travel.TrvSpelling in
open Tile.Construction.Travel.TrvRoute in
theorem solution :
    Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) :=
  @Tile.Construction.Family.FRoot.FTrv.trv_stem_proof
end
