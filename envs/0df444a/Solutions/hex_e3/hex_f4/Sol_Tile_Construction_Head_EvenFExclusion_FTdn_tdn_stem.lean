-- Prove2me | solution 1 for Tile.Construction.Head.EvenFExclusion.FTdn.tdn_stem
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T01:35:51.085902+00:00
-- url     : https://prove2.me/submissions/9f44978b-2d75-4ae9-b635-bf7025ac730e

import Definitions.hex_cd.hex_bf.Def_Tile_Construction_Head_EvenFTdn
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Coe
import Init.Control.Basic
import Init.Control.Id
import Init.Control.Reader
import Init.Control.StateRef
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.BitVec.BasicAux
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Function
import Init.Data.Hashable
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.Iterators.PostconditionMonad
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
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Ord.UInt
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
import Init.Data.ToString.Name
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Data.Zero
import Init.Dynamic
import Init.Ext
import Init.GetElem
import Init.Meta.Defs
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.System.IOError
import Init.System.ST
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic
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
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.String.ToNat
import Std.Data.TreeMap.Basic
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.F0Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdn

open Tile.ATAM Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Station

open Tile.Construction.Passes.Tdn.GuideFork

open Tile.Construction.Passes.Tdn.Route

/-- Physical deduplication is precisely the union of the four source components. -/
theorem component_stock : componentFamily.stock =
    ((shearedStationFamily.stock ∪ guideFamily.stock) ∪ forkFamily.stock) ∪
      shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Family.F0Tdn



end

-- source: Tile.Construction.Head.EvenFStem
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- A source spelling projection; the target is not replaced by an unrelated literal. -/
theorem evenHead_literal :
    evenHead = "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]" := by
  change
    ("c43-r1-north[north17[base," ++
      ("ln[" ++ "e" ++ "," ++ ("e" ++ ":k" ++ "Q6SER.HEAD") ++ "," ++
        "0" ++ "]")) ++ "]]" =
      "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]"
  rfl

theorem Stem.intro {s : String} (n x y : Nat)
    (hs : (s.toList[n]?).map Char.toNat = some x)
    (hq : (evenHead.toList[n]?).map Char.toNat = some y)
    (hne : x ≠ y) : Stem s := ⟨n, x, y, hs, hq, hne⟩

theorem Stem.lit {s : String} (h : Pre s) : Stem s := h

theorem entry_append (xs ys : List Char) (n x : Nat)
    (h : (xs[n]?).map Char.toNat = some x) :
    ((xs ++ ys)[n]?).map Char.toNat = some x := by
  induction xs generalizing n with
  | nil => simp at h
  | cons c xs ih =>
    cases n with
    | zero => exact h
    | succ n => exact ih n h

/-- A frame suffix, mode suffix, or arbitrary right continuation preserves a witness. -/
theorem Stem.append {s : String} (h : Stem s) (tail : String) : Stem (s ++ tail) := by
  obtain ⟨n, x, y, hs, hq, hne⟩ := h
  refine ⟨n, x, y, ?_, hq, hne⟩
  rw [String.toList_append]
  exact entry_append _ _ n x hs

theorem diffB_witness : ∀ (xs ys : List Char), diffB xs ys = true →
    ∃ n x y : Nat, (xs[n]?).map Char.toNat = some x ∧ (ys[n]?).map Char.toNat = some y ∧ x ≠ y
  | [], _, h => by simp only [diffB, Bool.false_eq_true] at h
  | _ :: _, [], h => by simp only [diffB, Bool.false_eq_true] at h
  | x :: xs, y :: ys, h => by
    simp only [diffB, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact ⟨0, x.toNat, y.toNat, rfl, rfl, fun e => h (Char.toNat_inj.mp e)⟩
    · obtain ⟨n, a, b, h1, h2, h3⟩ := diffB_witness xs ys h
      exact ⟨n + 1, a, b, h1, h2, h3⟩

/-- A literal differing from the target spelling at some position is a stem. -/
theorem Stem.of_diffB {s : String}
    (h : diffB s.toList "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]".toList = true) :
    Stem s := by
  obtain ⟨n, x, y, h1, h2, h3⟩ := diffB_witness _ _ h
  exact ⟨n, x, y, h1, by rw [evenHead_literal]; exact h2, h3⟩

theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

theorem intercalate_head2 (a b : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: b :: fs) = a ++ "," ++ b ++ r := by
  obtain ⟨r, hr⟩ := intercalate_head b fs
  exact ⟨r, by rw [String.intercalate_cons_cons, hr, String.append_assoc,
    String.append_assoc, String.append_assoc]⟩

end Tile.Construction.Head.EvenFExclusion



end

-- source: Tile.Construction.Head.EvenFTdn
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Head.EvenFExclusion

namespace FTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

theorem OS_none : OS none := fun _ h => by cases h

theorem OS_some {g : String} (h : Stem g) : OS (some g) := fun _ hl => by
  cases hl; exact h

theorem tile2_TS {d₁ d₂ : Direction 3} {g₁ g₂ : String} (h₁ : Stem g₁) (h₂ : Stem g₂) :
    TS (Tile.Construction.Passes.Tdm.North.tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tile3_TS {d₁ d₂ d₃ : Direction 3} {g₁ g₂ g₃ : String}
    (h₁ : Stem g₁) (h₂ : Stem g₂) (h₃ : Stem g₃) :
    TS (Tile.Construction.Passes.Tdm.North.tile3 d₁ g₁ d₂ g₂ d₃ g₃) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.North.tile3] at h
  split_ifs at h <;> cases h <;> assumption

theorem withFace_TS {t : PhysicalTile 3 String} {f : Direction 3} {v : Option String}
    (ht : TS t) (hv : OS v) : TS (Tile.Construction.Family.F0Tdm.withFace t f v) := by
  intro e l h
  simp only [Tile.Construction.Family.F0Tdm.withFace] at h
  split_ifs at h
  · exact hv l h
  · exact ht e l h

theorem ite_TS {c : Prop} [Decidable c] {a b : PhysicalTile 3 String}
    (ha : TS a) (hb : TS b) : TS (if c then a else b) := by
  split <;> assumption

/-- The generic serial route tile: faces are the incoming label, an edge label,
or the final port label. -/
theorem serialTile_TS (xs : List Tile.Construction.Passes.Tdm.RouteFamily.Pt)
    (producer : Tile.Construction.Passes.Tdm.RouteFamily.Pt) (incoming : String)
    (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : Stem incoming) (hedge : ∀ n, Stem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → Stem g) :
    TS (Tile.Construction.Passes.Tdm.RouteFamily.serialTile xs producer incoming edge finalPort
        i) := by
  intro e l h
  simp only [Tile.Construction.Passes.Tdm.RouteFamily.serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hdg
      split at h
      · cases h
        split at hdg
        · cases hdg; exact hedge _
        · exact hfin d l hdg
      · cases h
    · cases h

theorem passName_root (j : Pass) : ∃ r, passName j = "T" ++ r :=
  ⟨"DN." ++ toString (j.val + 1), by
    unfold passName
    rw [← String.append_assoc, show ("T" ++ "DN." : String) =
        "TDN." by simp only [String.reduceAppend]]⟩

theorem lo_stem (j : Pass) (p : Parity) (k : Nat) : Stem (lo j p k) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [Tile.Construction.Passes.Tdn.Core.lo, northBase, stateName]; ((
                                                                                            (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                                                                                Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                                                                                String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))

theorem shear_stem (crossed : String) (k : Nat) : Stem (shearSpelling crossed k) := by
  unfold shearSpelling; ((repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))

theorem guideIn_stem (j : Pass) (p : Parity) : Stem (guideIn j p) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideIn]; ((
                                         (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                             Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))

theorem guideEdge_stem (j : Pass) (p : Parity) (k : Fin 62) : Stem (guideEdge j p k) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideEdge]; ((
                                           (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                               Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))

theorem guideFork_stem (j : Pass) (p : Parity) : Stem (guideFork j p) := by
  obtain ⟨t, ht⟩ := passName_root j
  cases p <;> (dsimp only [guideFork]; ((
                                           (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
                                               Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
                                               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))

/-- The reset start: the key is `TDN<n>`, or `Q6SER-land` on pass twelve. -/
theorem resetStart_stem (j : Pass) (p : Parity) : Stem (resetStart j p) := by
  cases p
  · dsimp only [resetStart]
    simp only [Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend]
    ((repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))
  · dsimp only [resetStart, keyName]
    split <;>
      (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend]
       ((repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append))))

/-- The gate launch after a pass.  Pass twelve launches the Q6SER HEAD station: at parity `o`
this is the launch literal, which begins with `loH`. -/
theorem nextLaunch_stem (j : Pass) (p : Parity) : Stem (nextLaunch j p) := by
  unfold nextLaunch
  split
  · exact lo_stem _ _ _
  · cases p <;>
      (dsimp only [q6serLaunch, northBase]
       simp only [Tile.Construction.Passes.Tdn.Core.parityName, Bool.false_eq_true, Bool.not_true,
         Bool.not_false, ↓reduceIte, ← String.append_assoc, String.reduceAppend]
       ((repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append))))

/-- A TDN station label: `north17[base,<family>[<parity>,<parity>:kTDN.…`. -/
theorem baseLab_stem (family : String) (j : Pass) (p : Parity) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.baseLab family
        (parityName p :: stateName j p :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head2 (parityName p) (stateName j p) fields
  obtain ⟨t, ht⟩ := passName_root j
  unfold Tile.Construction.Passes.Tdn.Station.baseLab northBase
      Tile.Construction.Passes.Tdn.Station.rawLab
  rw [hr]
  cases p
  · have h := (Stem.lit he).append (t ++ r ++ "]" ++ "]]")
    have e : ("[e,e:kT" : String) = "[" ++ ("e" ++ ("," ++ ("e" ++ (":k" ++ "T")))) := by
      simp only [String.reduceAppend]
    simpa only [Tile.Construction.Passes.Tdn.Core.parityName,
        Tile.Construction.Passes.Tdn.Core.stateName, ht,
      Bool.false_eq_true, ↓reduceIte, e, String.append_assoc] using h
  · have h := (Stem.lit ho).append (t ++ r ++ "]" ++ "]]")
    have e : ("[o,o:kT" : String) = "[" ++ ("o" ++ ("," ++ ("o" ++ (":k" ++ "T")))) := by
        simp only [String.reduceAppend]
    simpa only [Tile.Construction.Passes.Tdn.Core.parityName,
        Tile.Construction.Passes.Tdn.Core.stateName, ht, ↓reduceIte, e,
      String.append_assoc] using h

theorem localLab_stem (j : Pass) (p : Parity) (family : String) (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.localLab j p family fields) :=
  baseLab_stem family j p fields he ho

theorem transitionLab_stem (j : Pass) (p : Parity) (b : Bool) (family : String)
    (fields : List String)
    (he : Pre ("c43-r1-north[north17[base," ++ family ++ "[e,e:kT"))
    (ho : Pre ("c43-r1-north[north17[base," ++ family ++ "[o,o:kT")) :
    Stem (Tile.Construction.Passes.Tdn.Station.transitionLab j p b family fields) :=
  baseLab_stem family j p _ he ho

theorem sa_stem (j : Pass) (p : Parity) (b : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.sa j p b) :=
  localLab_stem _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))))))) (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

theorem bridgeLab_stem (j : Pass) (p : Parity) (b : Bool) (n : Fin 2) (o : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Station.bridgeLab j p b n o) := by
  obtain ⟨t, ht⟩ := passName_root j
  unfold Tile.Construction.Passes.Tdn.Station.bridgeLab
  cases p <;>
    (simp only [Tile.Construction.Passes.Tdn.Station.transitionFields, String.intercalate_cons_cons,
      String.intercalate_singleton, Tile.Construction.Passes.Tdn.Core.stateName]
     ((
         (simp only [Tile.Construction.Passes.Tdn.Core.parityName, ht, Bool.false_eq_true,
             Bool.not_true, Bool.not_false, ↓reduceIte, ← String.append_assoc,
             String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))

/-- A keyed route label stems as soon as `c43-r1-` followed by its family does. -/
theorem routeLabel_stem (j : Pass) (family : String) (fields : List String)
    (h : Pre ("c43-r1-" ++ family)) :
    Stem (Tile.Construction.Passes.Tdn.Route.routeLabel j family fields) := by
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  exact (((((Stem.lit h).append _).append _).append _).append _).append _

/-- A keyed route label of the family `edge` stems at its first field. -/
theorem routeLabel_stem1 (j : Pass) (family f0 : String) (fields : List String)
    (h : Pre ("c43-r1-" ++ family ++ "[" ++ f0)) :
    Stem (Tile.Construction.Passes.Tdn.Route.routeLabel j family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  unfold Tile.Construction.Passes.Tdn.Route.routeLabel Tile.Construction.Passes.Tdn.Route.keyed
  rw [hr]
  simp only [← String.append_assoc]
  repeat (first | exact Stem.lit h | apply Stem.append)

theorem tailEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.tailEdge j p i) :=
  routeLabel_stem1 _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

theorem tailFork_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.tailFork j p) :=
  routeLabel_stem _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

theorem lowerStart_stem (j : Pass) (p : Parity) (f : Bool) :
    Stem (Tile.Construction.Passes.Tdn.Route.lowerStart j p f) :=
  routeLabel_stem _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

theorem lowerEdge_stem (j : Pass) (p : Parity) (f : Bool) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.lowerEdge j p f i) :=
  routeLabel_stem1 _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

theorem westIn_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.westIn j p) :=
  routeLabel_stem _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

theorem westEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.westEdge j p i) :=
  routeLabel_stem1 _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

theorem westArrive_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.westArrive j p) :=
  routeLabel_stem _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

theorem upperStart_stem (j : Pass) (p : Parity) :
    Stem (Tile.Construction.Passes.Tdn.Route.upperStart j p) :=
  routeLabel_stem _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

theorem headEdge_stem (j : Pass) (p : Parity) (i : Nat) :
    Stem (Tile.Construction.Passes.Tdn.Route.headEdge j p i) :=
  routeLabel_stem1 _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))

theorem prefix_ln_e :
    Pre ("c43-r1-north[north17[base," ++ "ln" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,ln[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_ln_o :
    Pre ("c43-r1-north[north17[base," ++ "ln" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,ln[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_bi_e :
    Pre ("c43-r1-north[north17[base," ++ "bi" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,bi[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_bi_o :
    Pre ("c43-r1-north[north17[base," ++ "bi" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,bi[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_cp_e :
    Pre ("c43-r1-north[north17[base," ++ "cp" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,cp[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_cp_o :
    Pre ("c43-r1-north[north17[base," ++ "cp" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,cp[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_branch_e :
    Pre ("c43-r1-north[north17[base," ++ "branch" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,branch[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_branch_o :
    Pre ("c43-r1-north[north17[base," ++ "branch" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,branch[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_q_e :
    Pre ("c43-r1-north[north17[base," ++ "q" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,q[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_q_o :
    Pre ("c43-r1-north[north17[base," ++ "q" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,q[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_d_e :
    Pre ("c43-r1-north[north17[base," ++ "d" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,d[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_d_o :
    Pre ("c43-r1-north[north17[base," ++ "d" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,d[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_store_e :
    Pre ("c43-r1-north[north17[base," ++ "store" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,store[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_store_o :
    Pre ("c43-r1-north[north17[base," ++ "store" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,store[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_np_e :
    Pre ("c43-r1-north[north17[base," ++ "np" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,np[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_np_o :
    Pre ("c43-r1-north[north17[base," ++ "np" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,np[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_even_jog_e :
    Pre ("c43-r1-north[north17[base," ++ "even-jog" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,even-jog[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_even_jog_o :
    Pre ("c43-r1-north[north17[base," ++ "even-jog" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,even-jog[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_even_drop_e :
    Pre ("c43-r1-north[north17[base," ++ "even-drop" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,even-drop[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_even_drop_o :
    Pre ("c43-r1-north[north17[base," ++ "even-drop" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,even-drop[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_odd_repair_e :
    Pre ("c43-r1-north[north17[base," ++ "odd-repair" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,odd-repair[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_odd_repair_o :
    Pre ("c43-r1-north[north17[base," ++ "odd-repair" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,odd-repair[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_return_e :
    Pre ("c43-r1-north[north17[base," ++ "return" ++ "[e,e:kT") := by
  change Pre "c43-r1-north[north17[base,return[e,e:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

theorem prefix_return_o :
    Pre ("c43-r1-north[north17[base," ++ "return" ++ "[o,o:kT") := by
  change Pre "c43-r1-north[north17[base,return[o,o:kT"
  ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))

open Tile.Construction.Passes.Tdn.Station in
theorem reader_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ reader j p b, TS m.2 := by
  intro m hm
  cases b <;> simp only [reader, Bool.false_eq_true, if_true, if_false, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    rcases hm with h | h | h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                          repeat (with_reducible first
                                                                                              | apply tile2_TS
                                                                                              | apply tile3_TS
                                                                                              | apply ite_TS
                                                                                              | apply withFace_TS
                                                                                              | exact OS_none
                                                                                              | apply OS_some
                                                                                              | exact lo_stem _ _ _
                                                                                              | exact shear_stem _ _
                                                                                              | exact guideIn_stem _ _
                                                                                              | exact guideEdge_stem _ _ _
                                                                                              | exact guideFork_stem _ _
                                                                                              | exact resetStart_stem _ _
                                                                                              | exact nextLaunch_stem _ _
                                                                                              | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                                   first
                                                                                                                       | exact prefix_lo_e
                                                                                                                       | exact prefix_lo_o
                                                                                                                       | exact prefix_ln_e
                                                                                                                       | exact prefix_ln_o
                                                                                                                       | exact prefix_bi_e
                                                                                                                       | exact prefix_bi_o
                                                                                                                       | exact prefix_cp_e
                                                                                                                       | exact prefix_cp_o
                                                                                                                       | exact prefix_branch_e
                                                                                                                       | exact prefix_branch_o
                                                                                                                       | exact prefix_q_e
                                                                                                                       | exact prefix_q_o
                                                                                                                       | exact prefix_d_e
                                                                                                                       | exact prefix_d_o
                                                                                                                       | exact prefix_sa_e
                                                                                                                       | exact prefix_sa_o
                                                                                                                       | exact prefix_store_e
                                                                                                                       | exact prefix_store_o
                                                                                                                       | exact prefix_np_e
                                                                                                                       | exact prefix_np_o
                                                                                                                       | exact prefix_even_jog_e
                                                                                                                       | exact prefix_even_jog_o
                                                                                                                       | exact prefix_even_drop_e
                                                                                                                       | exact prefix_even_drop_o
                                                                                                                       | exact prefix_odd_repair_e
                                                                                                                       | exact prefix_odd_repair_o
                                                                                                                       | exact prefix_return_e
                                                                                                                       | exact prefix_return_o)))
                                                                                              | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                                        first
                                                                                                                            | exact prefix_lo_e
                                                                                                                            | exact prefix_lo_o
                                                                                                                            | exact prefix_ln_e
                                                                                                                            | exact prefix_ln_o
                                                                                                                            | exact prefix_bi_e
                                                                                                                            | exact prefix_bi_o
                                                                                                                            | exact prefix_cp_e
                                                                                                                            | exact prefix_cp_o
                                                                                                                            | exact prefix_branch_e
                                                                                                                            | exact prefix_branch_o
                                                                                                                            | exact prefix_q_e
                                                                                                                            | exact prefix_q_o
                                                                                                                            | exact prefix_d_e
                                                                                                                            | exact prefix_d_o
                                                                                                                            | exact prefix_sa_e
                                                                                                                            | exact prefix_sa_o
                                                                                                                            | exact prefix_store_e
                                                                                                                            | exact prefix_store_o
                                                                                                                            | exact prefix_np_e
                                                                                                                            | exact prefix_np_o
                                                                                                                            | exact prefix_even_jog_e
                                                                                                                            | exact prefix_even_jog_o
                                                                                                                            | exact prefix_even_drop_e
                                                                                                                            | exact prefix_even_drop_o
                                                                                                                            | exact prefix_odd_repair_e
                                                                                                                            | exact prefix_odd_repair_o
                                                                                                                            | exact prefix_return_e
                                                                                                                            | exact prefix_return_o)))
                                                                                              | exact sa_stem _ _ _
                                                                                              | exact bridgeLab_stem _ _ _ _ _
                                                                                              | exact tailEdge_stem _ _ _
                                                                                              | exact tailFork_stem _ _
                                                                                              | exact lowerStart_stem _ _ _
                                                                                              | exact lowerEdge_stem _ _ _ _
                                                                                              | exact westIn_stem _ _
                                                                                              | exact westEdge_stem _ _ _
                                                                                              | exact westArrive_stem _ _
                                                                                              | exact upperStart_stem _ _
                                                                                              | exact headEdge_stem _ _ _
                                                                                              | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem store_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ store j p b, TS m.2 := by
  intro m hm
  unfold store at hm
  dsimp only at hm
  simp only [List.mem_append] at hm
  rcases hm with ((hstart | htwo | hrun) | hfinish)
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hstart <;>
      (try rcases hstart with h | h) <;> (try subst h) <;>
      (try dsimp only) <;> ((
                               repeat (with_reducible first
                                   | apply tile2_TS
                                   | apply tile3_TS
                                   | apply ite_TS
                                   | apply withFace_TS
                                   | exact OS_none
                                   | apply OS_some
                                   | exact lo_stem _ _ _
                                   | exact shear_stem _ _
                                   | exact guideIn_stem _ _
                                   | exact guideEdge_stem _ _ _
                                   | exact guideFork_stem _ _
                                   | exact resetStart_stem _ _
                                   | exact nextLaunch_stem _ _
                                   | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                        first
                                                            | exact prefix_lo_e
                                                            | exact prefix_lo_o
                                                            | exact prefix_ln_e
                                                            | exact prefix_ln_o
                                                            | exact prefix_bi_e
                                                            | exact prefix_bi_o
                                                            | exact prefix_cp_e
                                                            | exact prefix_cp_o
                                                            | exact prefix_branch_e
                                                            | exact prefix_branch_o
                                                            | exact prefix_q_e
                                                            | exact prefix_q_o
                                                            | exact prefix_d_e
                                                            | exact prefix_d_o
                                                            | exact prefix_sa_e
                                                            | exact prefix_sa_o
                                                            | exact prefix_store_e
                                                            | exact prefix_store_o
                                                            | exact prefix_np_e
                                                            | exact prefix_np_o
                                                            | exact prefix_even_jog_e
                                                            | exact prefix_even_jog_o
                                                            | exact prefix_even_drop_e
                                                            | exact prefix_even_drop_o
                                                            | exact prefix_odd_repair_e
                                                            | exact prefix_odd_repair_o
                                                            | exact prefix_return_e
                                                            | exact prefix_return_o)))
                                   | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                             first
                                                                 | exact prefix_lo_e
                                                                 | exact prefix_lo_o
                                                                 | exact prefix_ln_e
                                                                 | exact prefix_ln_o
                                                                 | exact prefix_bi_e
                                                                 | exact prefix_bi_o
                                                                 | exact prefix_cp_e
                                                                 | exact prefix_cp_o
                                                                 | exact prefix_branch_e
                                                                 | exact prefix_branch_o
                                                                 | exact prefix_q_e
                                                                 | exact prefix_q_o
                                                                 | exact prefix_d_e
                                                                 | exact prefix_d_o
                                                                 | exact prefix_sa_e
                                                                 | exact prefix_sa_o
                                                                 | exact prefix_store_e
                                                                 | exact prefix_store_o
                                                                 | exact prefix_np_e
                                                                 | exact prefix_np_o
                                                                 | exact prefix_even_jog_e
                                                                 | exact prefix_even_jog_o
                                                                 | exact prefix_even_drop_e
                                                                 | exact prefix_even_drop_o
                                                                 | exact prefix_odd_repair_e
                                                                 | exact prefix_odd_repair_o
                                                                 | exact prefix_return_e
                                                                 | exact prefix_return_o)))
                                   | exact sa_stem _ _ _
                                   | exact bridgeLab_stem _ _ _ _ _
                                   | exact tailEdge_stem _ _ _
                                   | exact tailFork_stem _ _
                                   | exact lowerStart_stem _ _ _
                                   | exact lowerEdge_stem _ _ _ _
                                   | exact westIn_stem _ _
                                   | exact westEdge_stem _ _ _
                                   | exact westArrive_stem _ _
                                   | exact upperStart_stem _ _
                                   | exact headEdge_stem _ _ _
                                   | assumption)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htwo
    rcases htwo with h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                    repeat (with_reducible first
                                                                        | apply tile2_TS
                                                                        | apply tile3_TS
                                                                        | apply ite_TS
                                                                        | apply withFace_TS
                                                                        | exact OS_none
                                                                        | apply OS_some
                                                                        | exact lo_stem _ _ _
                                                                        | exact shear_stem _ _
                                                                        | exact guideIn_stem _ _
                                                                        | exact guideEdge_stem _ _ _
                                                                        | exact guideFork_stem _ _
                                                                        | exact resetStart_stem _ _
                                                                        | exact nextLaunch_stem _ _
                                                                        | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                             first
                                                                                                 | exact prefix_lo_e
                                                                                                 | exact prefix_lo_o
                                                                                                 | exact prefix_ln_e
                                                                                                 | exact prefix_ln_o
                                                                                                 | exact prefix_bi_e
                                                                                                 | exact prefix_bi_o
                                                                                                 | exact prefix_cp_e
                                                                                                 | exact prefix_cp_o
                                                                                                 | exact prefix_branch_e
                                                                                                 | exact prefix_branch_o
                                                                                                 | exact prefix_q_e
                                                                                                 | exact prefix_q_o
                                                                                                 | exact prefix_d_e
                                                                                                 | exact prefix_d_o
                                                                                                 | exact prefix_sa_e
                                                                                                 | exact prefix_sa_o
                                                                                                 | exact prefix_store_e
                                                                                                 | exact prefix_store_o
                                                                                                 | exact prefix_np_e
                                                                                                 | exact prefix_np_o
                                                                                                 | exact prefix_even_jog_e
                                                                                                 | exact prefix_even_jog_o
                                                                                                 | exact prefix_even_drop_e
                                                                                                 | exact prefix_even_drop_o
                                                                                                 | exact prefix_odd_repair_e
                                                                                                 | exact prefix_odd_repair_o
                                                                                                 | exact prefix_return_e
                                                                                                 | exact prefix_return_o)))
                                                                        | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                  first
                                                                                                      | exact prefix_lo_e
                                                                                                      | exact prefix_lo_o
                                                                                                      | exact prefix_ln_e
                                                                                                      | exact prefix_ln_o
                                                                                                      | exact prefix_bi_e
                                                                                                      | exact prefix_bi_o
                                                                                                      | exact prefix_cp_e
                                                                                                      | exact prefix_cp_o
                                                                                                      | exact prefix_branch_e
                                                                                                      | exact prefix_branch_o
                                                                                                      | exact prefix_q_e
                                                                                                      | exact prefix_q_o
                                                                                                      | exact prefix_d_e
                                                                                                      | exact prefix_d_o
                                                                                                      | exact prefix_sa_e
                                                                                                      | exact prefix_sa_o
                                                                                                      | exact prefix_store_e
                                                                                                      | exact prefix_store_o
                                                                                                      | exact prefix_np_e
                                                                                                      | exact prefix_np_o
                                                                                                      | exact prefix_even_jog_e
                                                                                                      | exact prefix_even_jog_o
                                                                                                      | exact prefix_even_drop_e
                                                                                                      | exact prefix_even_drop_o
                                                                                                      | exact prefix_odd_repair_e
                                                                                                      | exact prefix_odd_repair_o
                                                                                                      | exact prefix_return_e
                                                                                                      | exact prefix_return_o)))
                                                                        | exact sa_stem _ _ _
                                                                        | exact bridgeLab_stem _ _ _ _ _
                                                                        | exact tailEdge_stem _ _ _
                                                                        | exact tailFork_stem _ _
                                                                        | exact lowerStart_stem _ _ _
                                                                        | exact lowerEdge_stem _ _ _ _
                                                                        | exact westIn_stem _ _
                                                                        | exact westEdge_stem _ _ _
                                                                        | exact westArrive_stem _ _
                                                                        | exact upperStart_stem _ _
                                                                        | exact headEdge_stem _ _ _
                                                                        | assumption)))
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hrun
    subst hk
    (try dsimp only)
    ((
        repeat (with_reducible first
            | apply tile2_TS
            | apply tile3_TS
            | apply ite_TS
            | apply withFace_TS
            | exact OS_none
            | apply OS_some
            | exact lo_stem _ _ _
            | exact shear_stem _ _
            | exact guideIn_stem _ _
            | exact guideEdge_stem _ _ _
            | exact guideFork_stem _ _
            | exact resetStart_stem _ _
            | exact nextLaunch_stem _ _
            | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                 first
                                     | exact prefix_lo_e
                                     | exact prefix_lo_o
                                     | exact prefix_ln_e
                                     | exact prefix_ln_o
                                     | exact prefix_bi_e
                                     | exact prefix_bi_o
                                     | exact prefix_cp_e
                                     | exact prefix_cp_o
                                     | exact prefix_branch_e
                                     | exact prefix_branch_o
                                     | exact prefix_q_e
                                     | exact prefix_q_o
                                     | exact prefix_d_e
                                     | exact prefix_d_o
                                     | exact prefix_sa_e
                                     | exact prefix_sa_o
                                     | exact prefix_store_e
                                     | exact prefix_store_o
                                     | exact prefix_np_e
                                     | exact prefix_np_o
                                     | exact prefix_even_jog_e
                                     | exact prefix_even_jog_o
                                     | exact prefix_even_drop_e
                                     | exact prefix_even_drop_o
                                     | exact prefix_odd_repair_e
                                     | exact prefix_odd_repair_o
                                     | exact prefix_return_e
                                     | exact prefix_return_o)))
            | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                      first
                                          | exact prefix_lo_e
                                          | exact prefix_lo_o
                                          | exact prefix_ln_e
                                          | exact prefix_ln_o
                                          | exact prefix_bi_e
                                          | exact prefix_bi_o
                                          | exact prefix_cp_e
                                          | exact prefix_cp_o
                                          | exact prefix_branch_e
                                          | exact prefix_branch_o
                                          | exact prefix_q_e
                                          | exact prefix_q_o
                                          | exact prefix_d_e
                                          | exact prefix_d_o
                                          | exact prefix_sa_e
                                          | exact prefix_sa_o
                                          | exact prefix_store_e
                                          | exact prefix_store_o
                                          | exact prefix_np_e
                                          | exact prefix_np_o
                                          | exact prefix_even_jog_e
                                          | exact prefix_even_jog_o
                                          | exact prefix_even_drop_e
                                          | exact prefix_even_drop_o
                                          | exact prefix_odd_repair_e
                                          | exact prefix_odd_repair_o
                                          | exact prefix_return_e
                                          | exact prefix_return_o)))
            | exact sa_stem _ _ _
            | exact bridgeLab_stem _ _ _ _ _
            | exact tailEdge_stem _ _ _
            | exact tailFork_stem _ _
            | exact lowerStart_stem _ _ _
            | exact lowerEdge_stem _ _ _ _
            | exact westIn_stem _ _
            | exact westEdge_stem _ _ _
            | exact westArrive_stem _ _
            | exact upperStart_stem _ _
            | exact headEdge_stem _ _ _
            | assumption)))
  · cases p <;> simp only [Bool.false_eq_true, if_true, if_false, List.mem_cons,
      List.not_mem_nil, or_false] at hfinish
    · rcases hfinish with h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                     repeat (with_reducible first
                                                                                         | apply tile2_TS
                                                                                         | apply tile3_TS
                                                                                         | apply ite_TS
                                                                                         | apply withFace_TS
                                                                                         | exact OS_none
                                                                                         | apply OS_some
                                                                                         | exact lo_stem _ _ _
                                                                                         | exact shear_stem _ _
                                                                                         | exact guideIn_stem _ _
                                                                                         | exact guideEdge_stem _ _ _
                                                                                         | exact guideFork_stem _ _
                                                                                         | exact resetStart_stem _ _
                                                                                         | exact nextLaunch_stem _ _
                                                                                         | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                              first
                                                                                                                  | exact prefix_lo_e
                                                                                                                  | exact prefix_lo_o
                                                                                                                  | exact prefix_ln_e
                                                                                                                  | exact prefix_ln_o
                                                                                                                  | exact prefix_bi_e
                                                                                                                  | exact prefix_bi_o
                                                                                                                  | exact prefix_cp_e
                                                                                                                  | exact prefix_cp_o
                                                                                                                  | exact prefix_branch_e
                                                                                                                  | exact prefix_branch_o
                                                                                                                  | exact prefix_q_e
                                                                                                                  | exact prefix_q_o
                                                                                                                  | exact prefix_d_e
                                                                                                                  | exact prefix_d_o
                                                                                                                  | exact prefix_sa_e
                                                                                                                  | exact prefix_sa_o
                                                                                                                  | exact prefix_store_e
                                                                                                                  | exact prefix_store_o
                                                                                                                  | exact prefix_np_e
                                                                                                                  | exact prefix_np_o
                                                                                                                  | exact prefix_even_jog_e
                                                                                                                  | exact prefix_even_jog_o
                                                                                                                  | exact prefix_even_drop_e
                                                                                                                  | exact prefix_even_drop_o
                                                                                                                  | exact prefix_odd_repair_e
                                                                                                                  | exact prefix_odd_repair_o
                                                                                                                  | exact prefix_return_e
                                                                                                                  | exact prefix_return_o)))
                                                                                         | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                                   first
                                                                                                                       | exact prefix_lo_e
                                                                                                                       | exact prefix_lo_o
                                                                                                                       | exact prefix_ln_e
                                                                                                                       | exact prefix_ln_o
                                                                                                                       | exact prefix_bi_e
                                                                                                                       | exact prefix_bi_o
                                                                                                                       | exact prefix_cp_e
                                                                                                                       | exact prefix_cp_o
                                                                                                                       | exact prefix_branch_e
                                                                                                                       | exact prefix_branch_o
                                                                                                                       | exact prefix_q_e
                                                                                                                       | exact prefix_q_o
                                                                                                                       | exact prefix_d_e
                                                                                                                       | exact prefix_d_o
                                                                                                                       | exact prefix_sa_e
                                                                                                                       | exact prefix_sa_o
                                                                                                                       | exact prefix_store_e
                                                                                                                       | exact prefix_store_o
                                                                                                                       | exact prefix_np_e
                                                                                                                       | exact prefix_np_o
                                                                                                                       | exact prefix_even_jog_e
                                                                                                                       | exact prefix_even_jog_o
                                                                                                                       | exact prefix_even_drop_e
                                                                                                                       | exact prefix_even_drop_o
                                                                                                                       | exact prefix_odd_repair_e
                                                                                                                       | exact prefix_odd_repair_o
                                                                                                                       | exact prefix_return_e
                                                                                                                       | exact prefix_return_o)))
                                                                                         | exact sa_stem _ _ _
                                                                                         | exact bridgeLab_stem _ _ _ _ _
                                                                                         | exact tailEdge_stem _ _ _
                                                                                         | exact tailFork_stem _ _
                                                                                         | exact lowerStart_stem _ _ _
                                                                                         | exact lowerEdge_stem _ _ _ _
                                                                                         | exact westIn_stem _ _
                                                                                         | exact westEdge_stem _ _ _
                                                                                         | exact westArrive_stem _ _
                                                                                         | exact upperStart_stem _ _
                                                                                         | exact headEdge_stem _ _ _
                                                                                         | assumption)))
    · rcases hfinish with h | h | h | h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact lo_stem _ _ _
                                                                                             | exact shear_stem _ _
                                                                                             | exact guideIn_stem _ _
                                                                                             | exact guideEdge_stem _ _ _
                                                                                             | exact guideFork_stem _ _
                                                                                             | exact resetStart_stem _ _
                                                                                             | exact nextLaunch_stem _ _
                                                                                             | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                                  first
                                                                                                                      | exact prefix_lo_e
                                                                                                                      | exact prefix_lo_o
                                                                                                                      | exact prefix_ln_e
                                                                                                                      | exact prefix_ln_o
                                                                                                                      | exact prefix_bi_e
                                                                                                                      | exact prefix_bi_o
                                                                                                                      | exact prefix_cp_e
                                                                                                                      | exact prefix_cp_o
                                                                                                                      | exact prefix_branch_e
                                                                                                                      | exact prefix_branch_o
                                                                                                                      | exact prefix_q_e
                                                                                                                      | exact prefix_q_o
                                                                                                                      | exact prefix_d_e
                                                                                                                      | exact prefix_d_o
                                                                                                                      | exact prefix_sa_e
                                                                                                                      | exact prefix_sa_o
                                                                                                                      | exact prefix_store_e
                                                                                                                      | exact prefix_store_o
                                                                                                                      | exact prefix_np_e
                                                                                                                      | exact prefix_np_o
                                                                                                                      | exact prefix_even_jog_e
                                                                                                                      | exact prefix_even_jog_o
                                                                                                                      | exact prefix_even_drop_e
                                                                                                                      | exact prefix_even_drop_o
                                                                                                                      | exact prefix_odd_repair_e
                                                                                                                      | exact prefix_odd_repair_o
                                                                                                                      | exact prefix_return_e
                                                                                                                      | exact prefix_return_o)))
                                                                                             | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                                       first
                                                                                                                           | exact prefix_lo_e
                                                                                                                           | exact prefix_lo_o
                                                                                                                           | exact prefix_ln_e
                                                                                                                           | exact prefix_ln_o
                                                                                                                           | exact prefix_bi_e
                                                                                                                           | exact prefix_bi_o
                                                                                                                           | exact prefix_cp_e
                                                                                                                           | exact prefix_cp_o
                                                                                                                           | exact prefix_branch_e
                                                                                                                           | exact prefix_branch_o
                                                                                                                           | exact prefix_q_e
                                                                                                                           | exact prefix_q_o
                                                                                                                           | exact prefix_d_e
                                                                                                                           | exact prefix_d_o
                                                                                                                           | exact prefix_sa_e
                                                                                                                           | exact prefix_sa_o
                                                                                                                           | exact prefix_store_e
                                                                                                                           | exact prefix_store_o
                                                                                                                           | exact prefix_np_e
                                                                                                                           | exact prefix_np_o
                                                                                                                           | exact prefix_even_jog_e
                                                                                                                           | exact prefix_even_jog_o
                                                                                                                           | exact prefix_even_drop_e
                                                                                                                           | exact prefix_even_drop_o
                                                                                                                           | exact prefix_odd_repair_e
                                                                                                                           | exact prefix_odd_repair_o
                                                                                                                           | exact prefix_return_e
                                                                                                                           | exact prefix_return_o)))
                                                                                             | exact sa_stem _ _ _
                                                                                             | exact bridgeLab_stem _ _ _ _ _
                                                                                             | exact tailEdge_stem _ _ _
                                                                                             | exact tailFork_stem _ _
                                                                                             | exact lowerStart_stem _ _ _
                                                                                             | exact lowerEdge_stem _ _ _ _
                                                                                             | exact westIn_stem _ _
                                                                                             | exact westEdge_stem _ _ _
                                                                                             | exact westArrive_stem _ _
                                                                                             | exact upperStart_stem _ _
                                                                                             | exact headEdge_stem _ _ _
                                                                                             | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem returning_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ returning j p b, TS m.2 := by
  intro m hm
  unfold returning at hm
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  subst hi
  dsimp only
  unfold returnTile
  dsimp only
  apply tile2_TS
  · exact transitionLab_stem _ _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))))))) (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))
  · split
    · exact transitionLab_stem _ _ _ _ _ (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))))))) (by ((((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))))
    · exact lo_stem _ _ _

open Tile.Construction.Passes.Tdn.Station in
theorem loTail_TS (j : Pass) (p : Parity) :
    ∀ m ∈ loTail j p, TS m.2 := by
  intro m hm
  cases p <;> simp only [loTail, Bool.false_eq_true, if_true, if_false, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  · rcases hm with h | h | h <;> subst h <;> (try dsimp only) <;> ((
                                                                      repeat (with_reducible first
                                                                          | apply tile2_TS
                                                                          | apply tile3_TS
                                                                          | apply ite_TS
                                                                          | apply withFace_TS
                                                                          | exact OS_none
                                                                          | apply OS_some
                                                                          | exact lo_stem _ _ _
                                                                          | exact shear_stem _ _
                                                                          | exact guideIn_stem _ _
                                                                          | exact guideEdge_stem _ _ _
                                                                          | exact guideFork_stem _ _
                                                                          | exact resetStart_stem _ _
                                                                          | exact nextLaunch_stem _ _
                                                                          | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                               first
                                                                                                   | exact prefix_lo_e
                                                                                                   | exact prefix_lo_o
                                                                                                   | exact prefix_ln_e
                                                                                                   | exact prefix_ln_o
                                                                                                   | exact prefix_bi_e
                                                                                                   | exact prefix_bi_o
                                                                                                   | exact prefix_cp_e
                                                                                                   | exact prefix_cp_o
                                                                                                   | exact prefix_branch_e
                                                                                                   | exact prefix_branch_o
                                                                                                   | exact prefix_q_e
                                                                                                   | exact prefix_q_o
                                                                                                   | exact prefix_d_e
                                                                                                   | exact prefix_d_o
                                                                                                   | exact prefix_sa_e
                                                                                                   | exact prefix_sa_o
                                                                                                   | exact prefix_store_e
                                                                                                   | exact prefix_store_o
                                                                                                   | exact prefix_np_e
                                                                                                   | exact prefix_np_o
                                                                                                   | exact prefix_even_jog_e
                                                                                                   | exact prefix_even_jog_o
                                                                                                   | exact prefix_even_drop_e
                                                                                                   | exact prefix_even_drop_o
                                                                                                   | exact prefix_odd_repair_e
                                                                                                   | exact prefix_odd_repair_o
                                                                                                   | exact prefix_return_e
                                                                                                   | exact prefix_return_o)))
                                                                          | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                    first
                                                                                                        | exact prefix_lo_e
                                                                                                        | exact prefix_lo_o
                                                                                                        | exact prefix_ln_e
                                                                                                        | exact prefix_ln_o
                                                                                                        | exact prefix_bi_e
                                                                                                        | exact prefix_bi_o
                                                                                                        | exact prefix_cp_e
                                                                                                        | exact prefix_cp_o
                                                                                                        | exact prefix_branch_e
                                                                                                        | exact prefix_branch_o
                                                                                                        | exact prefix_q_e
                                                                                                        | exact prefix_q_o
                                                                                                        | exact prefix_d_e
                                                                                                        | exact prefix_d_o
                                                                                                        | exact prefix_sa_e
                                                                                                        | exact prefix_sa_o
                                                                                                        | exact prefix_store_e
                                                                                                        | exact prefix_store_o
                                                                                                        | exact prefix_np_e
                                                                                                        | exact prefix_np_o
                                                                                                        | exact prefix_even_jog_e
                                                                                                        | exact prefix_even_jog_o
                                                                                                        | exact prefix_even_drop_e
                                                                                                        | exact prefix_even_drop_o
                                                                                                        | exact prefix_odd_repair_e
                                                                                                        | exact prefix_odd_repair_o
                                                                                                        | exact prefix_return_e
                                                                                                        | exact prefix_return_o)))
                                                                          | exact sa_stem _ _ _
                                                                          | exact bridgeLab_stem _ _ _ _ _
                                                                          | exact tailEdge_stem _ _ _
                                                                          | exact tailFork_stem _ _
                                                                          | exact lowerStart_stem _ _ _
                                                                          | exact lowerEdge_stem _ _ _ _
                                                                          | exact westIn_stem _ _
                                                                          | exact westEdge_stem _ _ _
                                                                          | exact westArrive_stem _ _
                                                                          | exact upperStart_stem _ _
                                                                          | exact headEdge_stem _ _ _
                                                                          | assumption)))
  · subst hm; (try dsimp only); ((
                                    repeat (with_reducible first
                                        | apply tile2_TS
                                        | apply tile3_TS
                                        | apply ite_TS
                                        | apply withFace_TS
                                        | exact OS_none
                                        | apply OS_some
                                        | exact lo_stem _ _ _
                                        | exact shear_stem _ _
                                        | exact guideIn_stem _ _
                                        | exact guideEdge_stem _ _ _
                                        | exact guideFork_stem _ _
                                        | exact resetStart_stem _ _
                                        | exact nextLaunch_stem _ _
                                        | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                             first
                                                                 | exact prefix_lo_e
                                                                 | exact prefix_lo_o
                                                                 | exact prefix_ln_e
                                                                 | exact prefix_ln_o
                                                                 | exact prefix_bi_e
                                                                 | exact prefix_bi_o
                                                                 | exact prefix_cp_e
                                                                 | exact prefix_cp_o
                                                                 | exact prefix_branch_e
                                                                 | exact prefix_branch_o
                                                                 | exact prefix_q_e
                                                                 | exact prefix_q_o
                                                                 | exact prefix_d_e
                                                                 | exact prefix_d_o
                                                                 | exact prefix_sa_e
                                                                 | exact prefix_sa_o
                                                                 | exact prefix_store_e
                                                                 | exact prefix_store_o
                                                                 | exact prefix_np_e
                                                                 | exact prefix_np_o
                                                                 | exact prefix_even_jog_e
                                                                 | exact prefix_even_jog_o
                                                                 | exact prefix_even_drop_e
                                                                 | exact prefix_even_drop_o
                                                                 | exact prefix_odd_repair_e
                                                                 | exact prefix_odd_repair_o
                                                                 | exact prefix_return_e
                                                                 | exact prefix_return_o)))
                                        | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                  first
                                                                      | exact prefix_lo_e
                                                                      | exact prefix_lo_o
                                                                      | exact prefix_ln_e
                                                                      | exact prefix_ln_o
                                                                      | exact prefix_bi_e
                                                                      | exact prefix_bi_o
                                                                      | exact prefix_cp_e
                                                                      | exact prefix_cp_o
                                                                      | exact prefix_branch_e
                                                                      | exact prefix_branch_o
                                                                      | exact prefix_q_e
                                                                      | exact prefix_q_o
                                                                      | exact prefix_d_e
                                                                      | exact prefix_d_o
                                                                      | exact prefix_sa_e
                                                                      | exact prefix_sa_o
                                                                      | exact prefix_store_e
                                                                      | exact prefix_store_o
                                                                      | exact prefix_np_e
                                                                      | exact prefix_np_o
                                                                      | exact prefix_even_jog_e
                                                                      | exact prefix_even_jog_o
                                                                      | exact prefix_even_drop_e
                                                                      | exact prefix_even_drop_o
                                                                      | exact prefix_odd_repair_e
                                                                      | exact prefix_odd_repair_o
                                                                      | exact prefix_return_e
                                                                      | exact prefix_return_o)))
                                        | exact sa_stem _ _ _
                                        | exact bridgeLab_stem _ _ _ _ _
                                        | exact tailEdge_stem _ _ _
                                        | exact tailFork_stem _ _
                                        | exact lowerStart_stem _ _ _
                                        | exact lowerEdge_stem _ _ _ _
                                        | exact westIn_stem _ _
                                        | exact westEdge_stem _ _ _
                                        | exact westArrive_stem _ _
                                        | exact upperStart_stem _ _
                                        | exact headEdge_stem _ _ _
                                        | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem rawNative_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ rawNative j p b, TS m.2 := by
  intro m hm
  unfold rawNative at hm
  simp only [List.mem_append] at hm
  rcases hm with ((h | h) | h) | h
  · exact reader_TS j p b m h
  · exact store_TS j p b m h
  · exact returning_TS j p b m h
  · exact loTail_TS j p m h

open Tile.Construction.Passes.Tdn.Station in
theorem patchLo3_TS (j : Pass) (p : Parity) (q : Position 3) {t : PhysicalTile 3 String}
    (ht : TS t) : TS (patchLo3 j p q t) := by
  unfold patchLo3
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact nextLaunch_stem _ _
          | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                               first
                                   | exact prefix_lo_e
                                   | exact prefix_lo_o
                                   | exact prefix_ln_e
                                   | exact prefix_ln_o
                                   | exact prefix_bi_e
                                   | exact prefix_bi_o
                                   | exact prefix_cp_e
                                   | exact prefix_cp_o
                                   | exact prefix_branch_e
                                   | exact prefix_branch_o
                                   | exact prefix_q_e
                                   | exact prefix_q_o
                                   | exact prefix_d_e
                                   | exact prefix_d_o
                                   | exact prefix_sa_e
                                   | exact prefix_sa_o
                                   | exact prefix_store_e
                                   | exact prefix_store_o
                                   | exact prefix_np_e
                                   | exact prefix_np_o
                                   | exact prefix_even_jog_e
                                   | exact prefix_even_jog_o
                                   | exact prefix_even_drop_e
                                   | exact prefix_even_drop_o
                                   | exact prefix_odd_repair_e
                                   | exact prefix_odd_repair_o
                                   | exact prefix_return_e
                                   | exact prefix_return_o)))
          | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                    first
                                        | exact prefix_lo_e
                                        | exact prefix_lo_o
                                        | exact prefix_ln_e
                                        | exact prefix_ln_o
                                        | exact prefix_bi_e
                                        | exact prefix_bi_o
                                        | exact prefix_cp_e
                                        | exact prefix_cp_o
                                        | exact prefix_branch_e
                                        | exact prefix_branch_o
                                        | exact prefix_q_e
                                        | exact prefix_q_o
                                        | exact prefix_d_e
                                        | exact prefix_d_o
                                        | exact prefix_sa_e
                                        | exact prefix_sa_o
                                        | exact prefix_store_e
                                        | exact prefix_store_o
                                        | exact prefix_np_e
                                        | exact prefix_np_o
                                        | exact prefix_even_jog_e
                                        | exact prefix_even_jog_o
                                        | exact prefix_even_drop_e
                                        | exact prefix_even_drop_o
                                        | exact prefix_odd_repair_e
                                        | exact prefix_odd_repair_o
                                        | exact prefix_return_e
                                        | exact prefix_return_o)))
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge0_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge0 j p b).2 := by
  unfold bridge0; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact lo_stem _ _ _
                                      | exact shear_stem _ _
                                      | exact guideIn_stem _ _
                                      | exact guideEdge_stem _ _ _
                                      | exact guideFork_stem _ _
                                      | exact resetStart_stem _ _
                                      | exact nextLaunch_stem _ _
                                      | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                           first
                                                               | exact prefix_lo_e
                                                               | exact prefix_lo_o
                                                               | exact prefix_ln_e
                                                               | exact prefix_ln_o
                                                               | exact prefix_bi_e
                                                               | exact prefix_bi_o
                                                               | exact prefix_cp_e
                                                               | exact prefix_cp_o
                                                               | exact prefix_branch_e
                                                               | exact prefix_branch_o
                                                               | exact prefix_q_e
                                                               | exact prefix_q_o
                                                               | exact prefix_d_e
                                                               | exact prefix_d_o
                                                               | exact prefix_sa_e
                                                               | exact prefix_sa_o
                                                               | exact prefix_store_e
                                                               | exact prefix_store_o
                                                               | exact prefix_np_e
                                                               | exact prefix_np_o
                                                               | exact prefix_even_jog_e
                                                               | exact prefix_even_jog_o
                                                               | exact prefix_even_drop_e
                                                               | exact prefix_even_drop_o
                                                               | exact prefix_odd_repair_e
                                                               | exact prefix_odd_repair_o
                                                               | exact prefix_return_e
                                                               | exact prefix_return_o)))
                                      | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                first
                                                                    | exact prefix_lo_e
                                                                    | exact prefix_lo_o
                                                                    | exact prefix_ln_e
                                                                    | exact prefix_ln_o
                                                                    | exact prefix_bi_e
                                                                    | exact prefix_bi_o
                                                                    | exact prefix_cp_e
                                                                    | exact prefix_cp_o
                                                                    | exact prefix_branch_e
                                                                    | exact prefix_branch_o
                                                                    | exact prefix_q_e
                                                                    | exact prefix_q_o
                                                                    | exact prefix_d_e
                                                                    | exact prefix_d_o
                                                                    | exact prefix_sa_e
                                                                    | exact prefix_sa_o
                                                                    | exact prefix_store_e
                                                                    | exact prefix_store_o
                                                                    | exact prefix_np_e
                                                                    | exact prefix_np_o
                                                                    | exact prefix_even_jog_e
                                                                    | exact prefix_even_jog_o
                                                                    | exact prefix_even_drop_e
                                                                    | exact prefix_even_drop_o
                                                                    | exact prefix_odd_repair_e
                                                                    | exact prefix_odd_repair_o
                                                                    | exact prefix_return_e
                                                                    | exact prefix_return_o)))
                                      | exact sa_stem _ _ _
                                      | exact bridgeLab_stem _ _ _ _ _
                                      | exact tailEdge_stem _ _ _
                                      | exact tailFork_stem _ _
                                      | exact lowerStart_stem _ _ _
                                      | exact lowerEdge_stem _ _ _ _
                                      | exact westIn_stem _ _
                                      | exact westEdge_stem _ _ _
                                      | exact westArrive_stem _ _
                                      | exact upperStart_stem _ _
                                      | exact headEdge_stem _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem bridge1_TS (j : Pass) (p : Parity) (b : Bool) : TS (bridge1 j p b).2 := by
  unfold bridge1; dsimp only; ((
                                  repeat (with_reducible first
                                      | apply tile2_TS
                                      | apply tile3_TS
                                      | apply ite_TS
                                      | apply withFace_TS
                                      | exact OS_none
                                      | apply OS_some
                                      | exact lo_stem _ _ _
                                      | exact shear_stem _ _
                                      | exact guideIn_stem _ _
                                      | exact guideEdge_stem _ _ _
                                      | exact guideFork_stem _ _
                                      | exact resetStart_stem _ _
                                      | exact nextLaunch_stem _ _
                                      | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                           first
                                                               | exact prefix_lo_e
                                                               | exact prefix_lo_o
                                                               | exact prefix_ln_e
                                                               | exact prefix_ln_o
                                                               | exact prefix_bi_e
                                                               | exact prefix_bi_o
                                                               | exact prefix_cp_e
                                                               | exact prefix_cp_o
                                                               | exact prefix_branch_e
                                                               | exact prefix_branch_o
                                                               | exact prefix_q_e
                                                               | exact prefix_q_o
                                                               | exact prefix_d_e
                                                               | exact prefix_d_o
                                                               | exact prefix_sa_e
                                                               | exact prefix_sa_o
                                                               | exact prefix_store_e
                                                               | exact prefix_store_o
                                                               | exact prefix_np_e
                                                               | exact prefix_np_o
                                                               | exact prefix_even_jog_e
                                                               | exact prefix_even_jog_o
                                                               | exact prefix_even_drop_e
                                                               | exact prefix_even_drop_o
                                                               | exact prefix_odd_repair_e
                                                               | exact prefix_odd_repair_o
                                                               | exact prefix_return_e
                                                               | exact prefix_return_o)))
                                      | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                first
                                                                    | exact prefix_lo_e
                                                                    | exact prefix_lo_o
                                                                    | exact prefix_ln_e
                                                                    | exact prefix_ln_o
                                                                    | exact prefix_bi_e
                                                                    | exact prefix_bi_o
                                                                    | exact prefix_cp_e
                                                                    | exact prefix_cp_o
                                                                    | exact prefix_branch_e
                                                                    | exact prefix_branch_o
                                                                    | exact prefix_q_e
                                                                    | exact prefix_q_o
                                                                    | exact prefix_d_e
                                                                    | exact prefix_d_o
                                                                    | exact prefix_sa_e
                                                                    | exact prefix_sa_o
                                                                    | exact prefix_store_e
                                                                    | exact prefix_store_o
                                                                    | exact prefix_np_e
                                                                    | exact prefix_np_o
                                                                    | exact prefix_even_jog_e
                                                                    | exact prefix_even_jog_o
                                                                    | exact prefix_even_drop_e
                                                                    | exact prefix_even_drop_o
                                                                    | exact prefix_odd_repair_e
                                                                    | exact prefix_odd_repair_o
                                                                    | exact prefix_return_e
                                                                    | exact prefix_return_o)))
                                      | exact sa_stem _ _ _
                                      | exact bridgeLab_stem _ _ _ _ _
                                      | exact tailEdge_stem _ _ _
                                      | exact tailFork_stem _ _
                                      | exact lowerStart_stem _ _ _
                                      | exact lowerEdge_stem _ _ _ _
                                      | exact westIn_stem _ _
                                      | exact westEdge_stem _ _ _
                                      | exact westArrive_stem _ _
                                      | exact upperStart_stem _ _
                                      | exact headEdge_stem _ _ _
                                      | assumption)))

open Tile.Construction.Passes.Tdn.Station in
theorem nativeStation_TS (j : Pass) (p : Parity) (b : Bool) :
    ∀ m ∈ nativeStation j p b, TS m.2 := by
  intro m hm
  unfold nativeStation at hm
  obtain ⟨⟨q, t⟩, ha, hm⟩ := List.mem_flatMap.mp hm
  have ht : TS t := rawNative_TS j p b (q, t) ha
  dsimp only at hm
  split_ifs at hm <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm <;>
    (try rcases hm with h | h) <;> (try subst h) <;>
    first
      | exact bridge0_TS j p b
      | exact bridge1_TS j p b
      | (apply patchLo3_TS; ((
                                repeat (with_reducible first
                                    | apply tile2_TS
                                    | apply tile3_TS
                                    | apply ite_TS
                                    | apply withFace_TS
                                    | exact OS_none
                                    | apply OS_some
                                    | exact lo_stem _ _ _
                                    | exact shear_stem _ _
                                    | exact guideIn_stem _ _
                                    | exact guideEdge_stem _ _ _
                                    | exact guideFork_stem _ _
                                    | exact resetStart_stem _ _
                                    | exact nextLaunch_stem _ _
                                    | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                         first
                                                             | exact prefix_lo_e
                                                             | exact prefix_lo_o
                                                             | exact prefix_ln_e
                                                             | exact prefix_ln_o
                                                             | exact prefix_bi_e
                                                             | exact prefix_bi_o
                                                             | exact prefix_cp_e
                                                             | exact prefix_cp_o
                                                             | exact prefix_branch_e
                                                             | exact prefix_branch_o
                                                             | exact prefix_q_e
                                                             | exact prefix_q_o
                                                             | exact prefix_d_e
                                                             | exact prefix_d_o
                                                             | exact prefix_sa_e
                                                             | exact prefix_sa_o
                                                             | exact prefix_store_e
                                                             | exact prefix_store_o
                                                             | exact prefix_np_e
                                                             | exact prefix_np_o
                                                             | exact prefix_even_jog_e
                                                             | exact prefix_even_jog_o
                                                             | exact prefix_even_drop_e
                                                             | exact prefix_even_drop_o
                                                             | exact prefix_odd_repair_e
                                                             | exact prefix_odd_repair_o
                                                             | exact prefix_return_e
                                                             | exact prefix_return_o)))
                                    | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                              first
                                                                  | exact prefix_lo_e
                                                                  | exact prefix_lo_o
                                                                  | exact prefix_ln_e
                                                                  | exact prefix_ln_o
                                                                  | exact prefix_bi_e
                                                                  | exact prefix_bi_o
                                                                  | exact prefix_cp_e
                                                                  | exact prefix_cp_o
                                                                  | exact prefix_branch_e
                                                                  | exact prefix_branch_o
                                                                  | exact prefix_q_e
                                                                  | exact prefix_q_o
                                                                  | exact prefix_d_e
                                                                  | exact prefix_d_o
                                                                  | exact prefix_sa_e
                                                                  | exact prefix_sa_o
                                                                  | exact prefix_store_e
                                                                  | exact prefix_store_o
                                                                  | exact prefix_np_e
                                                                  | exact prefix_np_o
                                                                  | exact prefix_even_jog_e
                                                                  | exact prefix_even_jog_o
                                                                  | exact prefix_even_drop_e
                                                                  | exact prefix_even_drop_o
                                                                  | exact prefix_odd_repair_e
                                                                  | exact prefix_odd_repair_o
                                                                  | exact prefix_return_e
                                                                  | exact prefix_return_o)))
                                    | exact sa_stem _ _ _
                                    | exact bridgeLab_stem _ _ _ _ _
                                    | exact tailEdge_stem _ _ _
                                    | exact tailFork_stem _ _
                                    | exact lowerStart_stem _ _ _
                                    | exact lowerEdge_stem _ _ _ _
                                    | exact westIn_stem _ _
                                    | exact westEdge_stem _ _ _
                                    | exact westArrive_stem _ _
                                    | exact upperStart_stem _ _
                                    | exact headEdge_stem _ _ _
                                    | assumption))))

open Tile.Construction.Passes.Tdn.Station in
theorem outerBaseMove_TS (j : Pass) (p : Parity) (b : Bool)
    (m : Tile.Construction.Passes.Tdm.North.Move)
    (h : TS m.2) : TS (outerBaseMove j p b m).2 := by
  unfold outerBaseMove
  dsimp only
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact nextLaunch_stem _ _
          | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                               first
                                   | exact prefix_lo_e
                                   | exact prefix_lo_o
                                   | exact prefix_ln_e
                                   | exact prefix_ln_o
                                   | exact prefix_bi_e
                                   | exact prefix_bi_o
                                   | exact prefix_cp_e
                                   | exact prefix_cp_o
                                   | exact prefix_branch_e
                                   | exact prefix_branch_o
                                   | exact prefix_q_e
                                   | exact prefix_q_o
                                   | exact prefix_d_e
                                   | exact prefix_d_o
                                   | exact prefix_sa_e
                                   | exact prefix_sa_o
                                   | exact prefix_store_e
                                   | exact prefix_store_o
                                   | exact prefix_np_e
                                   | exact prefix_np_o
                                   | exact prefix_even_jog_e
                                   | exact prefix_even_jog_o
                                   | exact prefix_even_drop_e
                                   | exact prefix_even_drop_o
                                   | exact prefix_odd_repair_e
                                   | exact prefix_odd_repair_o
                                   | exact prefix_return_e
                                   | exact prefix_return_o)))
          | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                    first
                                        | exact prefix_lo_e
                                        | exact prefix_lo_o
                                        | exact prefix_ln_e
                                        | exact prefix_ln_o
                                        | exact prefix_bi_e
                                        | exact prefix_bi_o
                                        | exact prefix_cp_e
                                        | exact prefix_cp_o
                                        | exact prefix_branch_e
                                        | exact prefix_branch_o
                                        | exact prefix_q_e
                                        | exact prefix_q_o
                                        | exact prefix_d_e
                                        | exact prefix_d_o
                                        | exact prefix_sa_e
                                        | exact prefix_sa_o
                                        | exact prefix_store_e
                                        | exact prefix_store_o
                                        | exact prefix_np_e
                                        | exact prefix_np_o
                                        | exact prefix_even_jog_e
                                        | exact prefix_even_jog_o
                                        | exact prefix_even_drop_e
                                        | exact prefix_even_drop_o
                                        | exact prefix_odd_repair_e
                                        | exact prefix_odd_repair_o
                                        | exact prefix_return_e
                                        | exact prefix_return_o)))
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

theorem stationBase_TS (i : Tile.Construction.Passes.Tdn.Station.stationBaseFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBaseFamily.gen i) := by
  change TS ((Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2)[i.2.val]'i.2.isLt).2
  have hm := List.getElem_mem (l := Tile.Construction.Passes.Tdn.Station.outerBaseMoves
      i.1.1.1 i.1.1.2 i.1.2) i.2.isLt
  unfold Tile.Construction.Passes.Tdn.Station.outerBaseMoves at hm ⊢
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact outerBaseMove_TS _ _ _ a (nativeStation_TS _ _ _ a ha)

theorem stationBridge_TS (i : Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.Station.stationBridgeFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.Station.bridgeTile i.1.1.1 i.1.1.2 i.1.2 i.2.1 i.2.2)
  unfold Tile.Construction.Passes.Tdn.Station.bridgeTile
  split <;> split <;> simp only
                          [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                         repeat (with_reducible first
                                                                                             | apply tile2_TS
                                                                                             | apply tile3_TS
                                                                                             | apply ite_TS
                                                                                             | apply withFace_TS
                                                                                             | exact OS_none
                                                                                             | apply OS_some
                                                                                             | exact lo_stem _ _ _
                                                                                             | exact shear_stem _ _
                                                                                             | exact guideIn_stem _ _
                                                                                             | exact guideEdge_stem _ _ _
                                                                                             | exact guideFork_stem _ _
                                                                                             | exact resetStart_stem _ _
                                                                                             | exact nextLaunch_stem _ _
                                                                                             | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                                  first
                                                                                                                      | exact prefix_lo_e
                                                                                                                      | exact prefix_lo_o
                                                                                                                      | exact prefix_ln_e
                                                                                                                      | exact prefix_ln_o
                                                                                                                      | exact prefix_bi_e
                                                                                                                      | exact prefix_bi_o
                                                                                                                      | exact prefix_cp_e
                                                                                                                      | exact prefix_cp_o
                                                                                                                      | exact prefix_branch_e
                                                                                                                      | exact prefix_branch_o
                                                                                                                      | exact prefix_q_e
                                                                                                                      | exact prefix_q_o
                                                                                                                      | exact prefix_d_e
                                                                                                                      | exact prefix_d_o
                                                                                                                      | exact prefix_sa_e
                                                                                                                      | exact prefix_sa_o
                                                                                                                      | exact prefix_store_e
                                                                                                                      | exact prefix_store_o
                                                                                                                      | exact prefix_np_e
                                                                                                                      | exact prefix_np_o
                                                                                                                      | exact prefix_even_jog_e
                                                                                                                      | exact prefix_even_jog_o
                                                                                                                      | exact prefix_even_drop_e
                                                                                                                      | exact prefix_even_drop_o
                                                                                                                      | exact prefix_odd_repair_e
                                                                                                                      | exact prefix_odd_repair_o
                                                                                                                      | exact prefix_return_e
                                                                                                                      | exact prefix_return_o)))
                                                                                             | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                                       first
                                                                                                                           | exact prefix_lo_e
                                                                                                                           | exact prefix_lo_o
                                                                                                                           | exact prefix_ln_e
                                                                                                                           | exact prefix_ln_o
                                                                                                                           | exact prefix_bi_e
                                                                                                                           | exact prefix_bi_o
                                                                                                                           | exact prefix_cp_e
                                                                                                                           | exact prefix_cp_o
                                                                                                                           | exact prefix_branch_e
                                                                                                                           | exact prefix_branch_o
                                                                                                                           | exact prefix_q_e
                                                                                                                           | exact prefix_q_o
                                                                                                                           | exact prefix_d_e
                                                                                                                           | exact prefix_d_o
                                                                                                                           | exact prefix_sa_e
                                                                                                                           | exact prefix_sa_o
                                                                                                                           | exact prefix_store_e
                                                                                                                           | exact prefix_store_o
                                                                                                                           | exact prefix_np_e
                                                                                                                           | exact prefix_np_o
                                                                                                                           | exact prefix_even_jog_e
                                                                                                                           | exact prefix_even_jog_o
                                                                                                                           | exact prefix_even_drop_e
                                                                                                                           | exact prefix_even_drop_o
                                                                                                                           | exact prefix_odd_repair_e
                                                                                                                           | exact prefix_odd_repair_o
                                                                                                                           | exact prefix_return_e
                                                                                                                           | exact prefix_return_o)))
                                                                                             | exact sa_stem _ _ _
                                                                                             | exact bridgeLab_stem _ _ _ _ _
                                                                                             | exact tailEdge_stem _ _ _
                                                                                             | exact tailFork_stem _ _
                                                                                             | exact lowerStart_stem _ _ _
                                                                                             | exact lowerEdge_stem _ _ _ _
                                                                                             | exact westIn_stem _ _
                                                                                             | exact westEdge_stem _ _ _
                                                                                             | exact westArrive_stem _ _
                                                                                             | exact upperStart_stem _ _
                                                                                             | exact headEdge_stem _ _ _
                                                                                             | assumption)))

theorem guide_TS (i : Tile.Construction.Passes.Tdn.GuideFork.guideFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.guideFamily.gen i) := by
  rcases i with ⟨q, k⟩
  change TS (GlueLift.liftTile (Tile.Construction.Passes.Tdn.GuideFork.guideRelabel q)
      (Tile.Construction.Passes.Tdm.GuideFamily.baseTile k))
  intro e l h
  rw [GlueLift.liftTile_apply] at h
  cases hg : Tile.Construction.Passes.Tdm.GuideFamily.baseTile k e with
  | none => rw [hg] at h; cases h
  | some g =>
      rw [hg] at h
      cases h
      cases g <;> simp only [Tile.Construction.Passes.Tdn.GuideFork.guideRelabel] <;> ((
                                                                                          repeat (with_reducible first
                                                                                              | apply tile2_TS
                                                                                              | apply tile3_TS
                                                                                              | apply ite_TS
                                                                                              | apply withFace_TS
                                                                                              | exact OS_none
                                                                                              | apply OS_some
                                                                                              | exact lo_stem _ _ _
                                                                                              | exact shear_stem _ _
                                                                                              | exact guideIn_stem _ _
                                                                                              | exact guideEdge_stem _ _ _
                                                                                              | exact guideFork_stem _ _
                                                                                              | exact resetStart_stem _ _
                                                                                              | exact nextLaunch_stem _ _
                                                                                              | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                                   first
                                                                                                                       | exact prefix_lo_e
                                                                                                                       | exact prefix_lo_o
                                                                                                                       | exact prefix_ln_e
                                                                                                                       | exact prefix_ln_o
                                                                                                                       | exact prefix_bi_e
                                                                                                                       | exact prefix_bi_o
                                                                                                                       | exact prefix_cp_e
                                                                                                                       | exact prefix_cp_o
                                                                                                                       | exact prefix_branch_e
                                                                                                                       | exact prefix_branch_o
                                                                                                                       | exact prefix_q_e
                                                                                                                       | exact prefix_q_o
                                                                                                                       | exact prefix_d_e
                                                                                                                       | exact prefix_d_o
                                                                                                                       | exact prefix_sa_e
                                                                                                                       | exact prefix_sa_o
                                                                                                                       | exact prefix_store_e
                                                                                                                       | exact prefix_store_o
                                                                                                                       | exact prefix_np_e
                                                                                                                       | exact prefix_np_o
                                                                                                                       | exact prefix_even_jog_e
                                                                                                                       | exact prefix_even_jog_o
                                                                                                                       | exact prefix_even_drop_e
                                                                                                                       | exact prefix_even_drop_o
                                                                                                                       | exact prefix_odd_repair_e
                                                                                                                       | exact prefix_odd_repair_o
                                                                                                                       | exact prefix_return_e
                                                                                                                       | exact prefix_return_o)))
                                                                                              | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                                        first
                                                                                                                            | exact prefix_lo_e
                                                                                                                            | exact prefix_lo_o
                                                                                                                            | exact prefix_ln_e
                                                                                                                            | exact prefix_ln_o
                                                                                                                            | exact prefix_bi_e
                                                                                                                            | exact prefix_bi_o
                                                                                                                            | exact prefix_cp_e
                                                                                                                            | exact prefix_cp_o
                                                                                                                            | exact prefix_branch_e
                                                                                                                            | exact prefix_branch_o
                                                                                                                            | exact prefix_q_e
                                                                                                                            | exact prefix_q_o
                                                                                                                            | exact prefix_d_e
                                                                                                                            | exact prefix_d_o
                                                                                                                            | exact prefix_sa_e
                                                                                                                            | exact prefix_sa_o
                                                                                                                            | exact prefix_store_e
                                                                                                                            | exact prefix_store_o
                                                                                                                            | exact prefix_np_e
                                                                                                                            | exact prefix_np_o
                                                                                                                            | exact prefix_even_jog_e
                                                                                                                            | exact prefix_even_jog_o
                                                                                                                            | exact prefix_even_drop_e
                                                                                                                            | exact prefix_even_drop_o
                                                                                                                            | exact prefix_odd_repair_e
                                                                                                                            | exact prefix_odd_repair_o
                                                                                                                            | exact prefix_return_e
                                                                                                                            | exact prefix_return_o)))
                                                                                              | exact sa_stem _ _ _
                                                                                              | exact bridgeLab_stem _ _ _ _ _
                                                                                              | exact tailEdge_stem _ _ _
                                                                                              | exact tailFork_stem _ _
                                                                                              | exact lowerStart_stem _ _ _
                                                                                              | exact lowerEdge_stem _ _ _ _
                                                                                              | exact westIn_stem _ _
                                                                                              | exact westEdge_stem _ _ _
                                                                                              | exact westArrive_stem _ _
                                                                                              | exact upperStart_stem _ _
                                                                                              | exact headEdge_stem _ _ _
                                                                                              | assumption)))

theorem fork_TS (i : Tile.Construction.Passes.Tdn.GuideFork.forkFamily.Index) :
    TS (Tile.Construction.Passes.Tdn.GuideFork.forkFamily.gen i) := by
  change TS (Tile.Construction.Passes.Tdn.GuideFork.forkTile i.1 i.2)
  unfold Tile.Construction.Passes.Tdn.GuideFork.forkTile
  ((
      repeat (with_reducible first
          | apply tile2_TS
          | apply tile3_TS
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact lo_stem _ _ _
          | exact shear_stem _ _
          | exact guideIn_stem _ _
          | exact guideEdge_stem _ _ _
          | exact guideFork_stem _ _
          | exact resetStart_stem _ _
          | exact nextLaunch_stem _ _
          | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                               first
                                   | exact prefix_lo_e
                                   | exact prefix_lo_o
                                   | exact prefix_ln_e
                                   | exact prefix_ln_o
                                   | exact prefix_bi_e
                                   | exact prefix_bi_o
                                   | exact prefix_cp_e
                                   | exact prefix_cp_o
                                   | exact prefix_branch_e
                                   | exact prefix_branch_o
                                   | exact prefix_q_e
                                   | exact prefix_q_o
                                   | exact prefix_d_e
                                   | exact prefix_d_o
                                   | exact prefix_sa_e
                                   | exact prefix_sa_o
                                   | exact prefix_store_e
                                   | exact prefix_store_o
                                   | exact prefix_np_e
                                   | exact prefix_np_o
                                   | exact prefix_even_jog_e
                                   | exact prefix_even_jog_o
                                   | exact prefix_even_drop_e
                                   | exact prefix_even_drop_o
                                   | exact prefix_odd_repair_e
                                   | exact prefix_odd_repair_o
                                   | exact prefix_return_e
                                   | exact prefix_return_o)))
          | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                    first
                                        | exact prefix_lo_e
                                        | exact prefix_lo_o
                                        | exact prefix_ln_e
                                        | exact prefix_ln_o
                                        | exact prefix_bi_e
                                        | exact prefix_bi_o
                                        | exact prefix_cp_e
                                        | exact prefix_cp_o
                                        | exact prefix_branch_e
                                        | exact prefix_branch_o
                                        | exact prefix_q_e
                                        | exact prefix_q_o
                                        | exact prefix_d_e
                                        | exact prefix_d_o
                                        | exact prefix_sa_e
                                        | exact prefix_sa_o
                                        | exact prefix_store_e
                                        | exact prefix_store_o
                                        | exact prefix_np_e
                                        | exact prefix_np_o
                                        | exact prefix_even_jog_e
                                        | exact prefix_even_jog_o
                                        | exact prefix_even_drop_e
                                        | exact prefix_even_drop_o
                                        | exact prefix_odd_repair_e
                                        | exact prefix_odd_repair_o
                                        | exact prefix_return_e
                                        | exact prefix_return_o)))
          | exact sa_stem _ _ _
          | exact bridgeLab_stem _ _ _ _ _
          | exact tailEdge_stem _ _ _
          | exact tailFork_stem _ _
          | exact lowerStart_stem _ _ _
          | exact lowerEdge_stem _ _ _ _
          | exact westIn_stem _ _
          | exact westEdge_stem _ _ _
          | exact westArrive_stem _ _
          | exact upperStart_stem _ _
          | exact headEdge_stem _ _ _
          | assumption)))

open Tile.Construction.Passes.Tdn.Route in
theorem roleTile_TS (j : Pass) (p : Parity) (r : Role) : TS (roleTile j p r) := by
  cases r with
  | tail i =>
      exact serialTile_TS _ _ _ _ _ i (resetStart_stem _ _) (tailEdge_stem _ _)
        (fun d g h => by cases h; exact tailFork_stem _ _)
  | tailFork =>
      intro e l h
      simp only [roleTile, tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact nextLaunch_stem _ _
                                             | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                  first
                                                                      | exact prefix_lo_e
                                                                      | exact prefix_lo_o
                                                                      | exact prefix_ln_e
                                                                      | exact prefix_ln_o
                                                                      | exact prefix_bi_e
                                                                      | exact prefix_bi_o
                                                                      | exact prefix_cp_e
                                                                      | exact prefix_cp_o
                                                                      | exact prefix_branch_e
                                                                      | exact prefix_branch_o
                                                                      | exact prefix_q_e
                                                                      | exact prefix_q_o
                                                                      | exact prefix_d_e
                                                                      | exact prefix_d_o
                                                                      | exact prefix_sa_e
                                                                      | exact prefix_sa_o
                                                                      | exact prefix_store_e
                                                                      | exact prefix_store_o
                                                                      | exact prefix_np_e
                                                                      | exact prefix_np_o
                                                                      | exact prefix_even_jog_e
                                                                      | exact prefix_even_jog_o
                                                                      | exact prefix_even_drop_e
                                                                      | exact prefix_even_drop_o
                                                                      | exact prefix_odd_repair_e
                                                                      | exact prefix_odd_repair_o
                                                                      | exact prefix_return_e
                                                                      | exact prefix_return_o)))
                                             | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                       first
                                                                           | exact prefix_lo_e
                                                                           | exact prefix_lo_o
                                                                           | exact prefix_ln_e
                                                                           | exact prefix_ln_o
                                                                           | exact prefix_bi_e
                                                                           | exact prefix_bi_o
                                                                           | exact prefix_cp_e
                                                                           | exact prefix_cp_o
                                                                           | exact prefix_branch_e
                                                                           | exact prefix_branch_o
                                                                           | exact prefix_q_e
                                                                           | exact prefix_q_o
                                                                           | exact prefix_d_e
                                                                           | exact prefix_d_o
                                                                           | exact prefix_sa_e
                                                                           | exact prefix_sa_o
                                                                           | exact prefix_store_e
                                                                           | exact prefix_store_o
                                                                           | exact prefix_np_e
                                                                           | exact prefix_np_o
                                                                           | exact prefix_even_jog_e
                                                                           | exact prefix_even_jog_o
                                                                           | exact prefix_even_drop_e
                                                                           | exact prefix_even_drop_o
                                                                           | exact prefix_odd_repair_e
                                                                           | exact prefix_odd_repair_o
                                                                           | exact prefix_return_e
                                                                           | exact prefix_return_o)))
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | lowerFirst i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | lowerMiddle i =>
      exact serialTile_TS _ _ _ _ _ i (lowerStart_stem _ _ _) (lowerEdge_stem _ _ _)
        (fun d g h => by cases h; exact westIn_stem _ _)
  | west i =>
      intro e l h
      simp only [roleTile, westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact nextLaunch_stem _ _
                                             | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                  first
                                                                      | exact prefix_lo_e
                                                                      | exact prefix_lo_o
                                                                      | exact prefix_ln_e
                                                                      | exact prefix_ln_o
                                                                      | exact prefix_bi_e
                                                                      | exact prefix_bi_o
                                                                      | exact prefix_cp_e
                                                                      | exact prefix_cp_o
                                                                      | exact prefix_branch_e
                                                                      | exact prefix_branch_o
                                                                      | exact prefix_q_e
                                                                      | exact prefix_q_o
                                                                      | exact prefix_d_e
                                                                      | exact prefix_d_o
                                                                      | exact prefix_sa_e
                                                                      | exact prefix_sa_o
                                                                      | exact prefix_store_e
                                                                      | exact prefix_store_o
                                                                      | exact prefix_np_e
                                                                      | exact prefix_np_o
                                                                      | exact prefix_even_jog_e
                                                                      | exact prefix_even_jog_o
                                                                      | exact prefix_even_drop_e
                                                                      | exact prefix_even_drop_o
                                                                      | exact prefix_odd_repair_e
                                                                      | exact prefix_odd_repair_o
                                                                      | exact prefix_return_e
                                                                      | exact prefix_return_o)))
                                             | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                       first
                                                                           | exact prefix_lo_e
                                                                           | exact prefix_lo_o
                                                                           | exact prefix_ln_e
                                                                           | exact prefix_ln_o
                                                                           | exact prefix_bi_e
                                                                           | exact prefix_bi_o
                                                                           | exact prefix_cp_e
                                                                           | exact prefix_cp_o
                                                                           | exact prefix_branch_e
                                                                           | exact prefix_branch_o
                                                                           | exact prefix_q_e
                                                                           | exact prefix_q_o
                                                                           | exact prefix_d_e
                                                                           | exact prefix_d_o
                                                                           | exact prefix_sa_e
                                                                           | exact prefix_sa_o
                                                                           | exact prefix_store_e
                                                                           | exact prefix_store_o
                                                                           | exact prefix_np_e
                                                                           | exact prefix_np_o
                                                                           | exact prefix_even_jog_e
                                                                           | exact prefix_even_jog_o
                                                                           | exact prefix_even_drop_e
                                                                           | exact prefix_even_drop_o
                                                                           | exact prefix_odd_repair_e
                                                                           | exact prefix_odd_repair_o
                                                                           | exact prefix_return_e
                                                                           | exact prefix_return_o)))
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | middleFork =>
      intro e l h
      simp only [roleTile, middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         repeat (with_reducible first
                                             | apply tile2_TS
                                             | apply tile3_TS
                                             | apply ite_TS
                                             | apply withFace_TS
                                             | exact OS_none
                                             | apply OS_some
                                             | exact lo_stem _ _ _
                                             | exact shear_stem _ _
                                             | exact guideIn_stem _ _
                                             | exact guideEdge_stem _ _ _
                                             | exact guideFork_stem _ _
                                             | exact resetStart_stem _ _
                                             | exact nextLaunch_stem _ _
                                             | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                  first
                                                                      | exact prefix_lo_e
                                                                      | exact prefix_lo_o
                                                                      | exact prefix_ln_e
                                                                      | exact prefix_ln_o
                                                                      | exact prefix_bi_e
                                                                      | exact prefix_bi_o
                                                                      | exact prefix_cp_e
                                                                      | exact prefix_cp_o
                                                                      | exact prefix_branch_e
                                                                      | exact prefix_branch_o
                                                                      | exact prefix_q_e
                                                                      | exact prefix_q_o
                                                                      | exact prefix_d_e
                                                                      | exact prefix_d_o
                                                                      | exact prefix_sa_e
                                                                      | exact prefix_sa_o
                                                                      | exact prefix_store_e
                                                                      | exact prefix_store_o
                                                                      | exact prefix_np_e
                                                                      | exact prefix_np_o
                                                                      | exact prefix_even_jog_e
                                                                      | exact prefix_even_jog_o
                                                                      | exact prefix_even_drop_e
                                                                      | exact prefix_even_drop_o
                                                                      | exact prefix_odd_repair_e
                                                                      | exact prefix_odd_repair_o
                                                                      | exact prefix_return_e
                                                                      | exact prefix_return_o)))
                                             | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                       first
                                                                           | exact prefix_lo_e
                                                                           | exact prefix_lo_o
                                                                           | exact prefix_ln_e
                                                                           | exact prefix_ln_o
                                                                           | exact prefix_bi_e
                                                                           | exact prefix_bi_o
                                                                           | exact prefix_cp_e
                                                                           | exact prefix_cp_o
                                                                           | exact prefix_branch_e
                                                                           | exact prefix_branch_o
                                                                           | exact prefix_q_e
                                                                           | exact prefix_q_o
                                                                           | exact prefix_d_e
                                                                           | exact prefix_d_o
                                                                           | exact prefix_sa_e
                                                                           | exact prefix_sa_o
                                                                           | exact prefix_store_e
                                                                           | exact prefix_store_o
                                                                           | exact prefix_np_e
                                                                           | exact prefix_np_o
                                                                           | exact prefix_even_jog_e
                                                                           | exact prefix_even_jog_o
                                                                           | exact prefix_even_drop_e
                                                                           | exact prefix_even_drop_o
                                                                           | exact prefix_odd_repair_e
                                                                           | exact prefix_odd_repair_o
                                                                           | exact prefix_return_e
                                                                           | exact prefix_return_o)))
                                             | exact sa_stem _ _ _
                                             | exact bridgeLab_stem _ _ _ _ _
                                             | exact tailEdge_stem _ _ _
                                             | exact tailFork_stem _ _
                                             | exact lowerStart_stem _ _ _
                                             | exact lowerEdge_stem _ _ _ _
                                             | exact westIn_stem _ _
                                             | exact westEdge_stem _ _ _
                                             | exact westArrive_stem _ _
                                             | exact upperStart_stem _ _
                                             | exact headEdge_stem _ _ _
                                             | assumption)))
  | head i =>
      exact serialTile_TS _ _ _ _ _ i (upperStart_stem _ _) (headEdge_stem _ _)
        (fun d g h => by cases h; exact nextLaunch_stem _ _)

open Tile.Construction.Passes.Tdn.Route in
theorem routeBase_TS (j : Pass) (p : Parity) (r : Role) : TS (baseTile j p r) := by
  have hl : ∀ f i, TS (lowerTile j p f i) := fun f i => by
    cases f
    · exact roleTile_TS j p (.lowerMiddle i)
    · exact roleTile_TS j p (.lowerFirst i)
  have hh : ∀ i, TS (headTile j p i) := fun i => roleTile_TS j p (.head i)
  cases r <;> simp only [baseTile, clearAndSet, shearLabel] <;>
    first
      | exact roleTile_TS j p _
      | (repeat (with_reducible first
          | apply ite_TS
          | apply withFace_TS
          | exact OS_none
          | apply OS_some
          | exact shear_stem _ _
          | exact hl _ _
          | exact hh _))

open Tile.Construction.Passes.Tdn.Route in
theorem route_TS (i : shearedRouteFamily.Index) : TS (shearedRouteFamily.gen i) := by
  change TS (shearedRoleTile i.1.1 i.1.2 i.2)
  cases i.2 with
  | base r => exact routeBase_TS _ _ r
  | bridge c k =>
      simp only [shearedRoleTile, bridgeTile]
      cases c <;> dsimp only <;> split <;>
        simp only [Tile.Construction.Passes.Tdn.Station.shearBridgeTile] <;> ((
                                                                                 repeat (with_reducible first
                                                                                     | apply tile2_TS
                                                                                     | apply tile3_TS
                                                                                     | apply ite_TS
                                                                                     | apply withFace_TS
                                                                                     | exact OS_none
                                                                                     | apply OS_some
                                                                                     | exact lo_stem _ _ _
                                                                                     | exact shear_stem _ _
                                                                                     | exact guideIn_stem _ _
                                                                                     | exact guideEdge_stem _ _ _
                                                                                     | exact guideFork_stem _ _
                                                                                     | exact resetStart_stem _ _
                                                                                     | exact nextLaunch_stem _ _
                                                                                     | (apply localLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                          first
                                                                                                              | exact prefix_lo_e
                                                                                                              | exact prefix_lo_o
                                                                                                              | exact prefix_ln_e
                                                                                                              | exact prefix_ln_o
                                                                                                              | exact prefix_bi_e
                                                                                                              | exact prefix_bi_o
                                                                                                              | exact prefix_cp_e
                                                                                                              | exact prefix_cp_o
                                                                                                              | exact prefix_branch_e
                                                                                                              | exact prefix_branch_o
                                                                                                              | exact prefix_q_e
                                                                                                              | exact prefix_q_o
                                                                                                              | exact prefix_d_e
                                                                                                              | exact prefix_d_o
                                                                                                              | exact prefix_sa_e
                                                                                                              | exact prefix_sa_o
                                                                                                              | exact prefix_store_e
                                                                                                              | exact prefix_store_o
                                                                                                              | exact prefix_np_e
                                                                                                              | exact prefix_np_o
                                                                                                              | exact prefix_even_jog_e
                                                                                                              | exact prefix_even_jog_o
                                                                                                              | exact prefix_even_drop_e
                                                                                                              | exact prefix_even_drop_o
                                                                                                              | exact prefix_odd_repair_e
                                                                                                              | exact prefix_odd_repair_o
                                                                                                              | exact prefix_return_e
                                                                                                              | exact prefix_return_o)))
                                                                                     | (apply transitionLab_stem <;> (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FTdn Tile.Construction.Head.EvenFExclusion.FTdn.TdnStem Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Tdn.Core in (
                                                                                                               first
                                                                                                                   | exact prefix_lo_e
                                                                                                                   | exact prefix_lo_o
                                                                                                                   | exact prefix_ln_e
                                                                                                                   | exact prefix_ln_o
                                                                                                                   | exact prefix_bi_e
                                                                                                                   | exact prefix_bi_o
                                                                                                                   | exact prefix_cp_e
                                                                                                                   | exact prefix_cp_o
                                                                                                                   | exact prefix_branch_e
                                                                                                                   | exact prefix_branch_o
                                                                                                                   | exact prefix_q_e
                                                                                                                   | exact prefix_q_o
                                                                                                                   | exact prefix_d_e
                                                                                                                   | exact prefix_d_o
                                                                                                                   | exact prefix_sa_e
                                                                                                                   | exact prefix_sa_o
                                                                                                                   | exact prefix_store_e
                                                                                                                   | exact prefix_store_o
                                                                                                                   | exact prefix_np_e
                                                                                                                   | exact prefix_np_o
                                                                                                                   | exact prefix_even_jog_e
                                                                                                                   | exact prefix_even_jog_o
                                                                                                                   | exact prefix_even_drop_e
                                                                                                                   | exact prefix_even_drop_o
                                                                                                                   | exact prefix_odd_repair_e
                                                                                                                   | exact prefix_odd_repair_o
                                                                                                                   | exact prefix_return_e
                                                                                                                   | exact prefix_return_o)))
                                                                                     | exact sa_stem _ _ _
                                                                                     | exact bridgeLab_stem _ _ _ _ _
                                                                                     | exact tailEdge_stem _ _ _
                                                                                     | exact tailFork_stem _ _
                                                                                     | exact lowerStart_stem _ _ _
                                                                                     | exact lowerEdge_stem _ _ _ _
                                                                                     | exact westIn_stem _ _
                                                                                     | exact westEdge_stem _ _ _
                                                                                     | exact westArrive_stem _ _
                                                                                     | exact upperStart_stem _ _
                                                                                     | exact headEdge_stem _ _ _
                                                                                     | assumption)))

theorem stock_TS_of_gen {F : Tile.Construction.Family.Family String} (h : ∀ i, TS (F.gen i)) :
    ∀ t ∈ F.stock, TS t := by
  intro t ht
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact h i

theorem component_stock_TS :
    ∀ t ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock, TS t := by
  intro t ht
  rw [Tile.Construction.Family.F0Tdn.component_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hg) | hf) | hr
  · rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
      Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at hs
    rcases hs with hb | hb
    · exact stock_TS_of_gen stationBase_TS t hb
    · exact stock_TS_of_gen stationBridge_TS t hb
  · exact stock_TS_of_gen guide_TS t hg
  · exact stock_TS_of_gen fork_TS t hf
  · exact stock_TS_of_gen route_TS t hr

end TdnStem

/-- **TDN stems on every face.**  Every face label of every tile of the R5 F0 TDN component
(stations with their bridges and outer shear, guide, fork, keyed return route) begins with a
literal carrying a character distinct from the even ordinary HEAD output. -/
theorem tdn_stem_proof :
    Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by
  intro i e l h
  exact TdnStem.component_stock_TS _ (Tile.Construction.Family.Family.gen_mem_stock _ i) e l h

end FTdn

end Tile.Construction.Head.EvenFExclusion



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Head in
open Tile.Construction.Head.EvenFExclusion in
open Tile.Construction.Head.EvenFExclusion.FTdn in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdn.Core in
theorem solution :
    Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) :=
  @Tile.Construction.Head.EvenFExclusion.FTdn.tdn_stem_proof
end
