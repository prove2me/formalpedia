-- Prove2me | solution 1 for Tile.Construction.Family.FLaunchFree.FLaunchStructuralProof.trv_inert
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:48:45.316231+00:00
-- url     : https://prove2.me/submissions/ef392773-137f-4a17-8a6a-66cc4d444995

import Definitions.hex_7f.hex_2d.Def_Tile_Construction_Labels_WorldAtActCensus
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
import Definitions.hex_37.hex_14.Def_Tile_Construction_Seed_ClosureZLabels_grp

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

-- source: Tile.Construction.Labels.WorldAtActCensusFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Labels.WorldAtActCensusFrameZero

/-- `toString` of a string is the string (the simp lemma of the source environment). -/
theorem toString_string_eq (s : String) : toString s = s := rfl

/-- The launch character lists are the four framed constructor families.  The rule side is
normalised by rewriting: the four sides, the frame suffix `@F<-side>`, the side digit and the
parity letter are unfolded and each spelling is read back as characters
(`String.reduceToList`); the literal side is only unfolded.  Nothing is decided. -/
theorem launchChars_eq_flatMap :
    Tile.Construction.FrameZero.Z10BInert.launchChars =
      (List.finRange 4).flatMap (fun side : Fin 4 =>
        (Tile.Construction.Select.StoreSpelling.launchSet side).map String.toList) := by
  simp [toString_string_eq, Tile.Construction.FrameZero.Z10BInert.launchChars,
      Tile.Construction.Select.StoreSpelling.launchSet, List.finRange_succ,
    Tile.Construction.Frames.Frozen.label, Tile.Construction.Frames.Frozen.suffix,
        Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex, Fin.neg_def,
    Tile.Construction.Family.SelectKeyedRoute.spell,
        Tile.Construction.Family.SelectKeyedRoute.launchSpell,
    Tile.Construction.Family.SelectKeyedRoute.parityName, Nat.toString_eq_repr, Nat.repr_of_lt,
    Nat.digitChar, Nat.toDigits_of_lt_base]

/-- The launch labels are the literal character lists of the kernel check. -/
theorem launch_chars : ∀ i : Fin 4, ∀ L ∈ Tile.Construction.Select.StoreSpelling.launchSet i,
    L.toList ∈ Tile.Construction.FrameZero.Z10BInert.launchChars := by
  intro i L hL
  rw [launchChars_eq_flatMap]
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map_of_mem hL⟩

theorem bfLit_eq : Tile.Construction.Select.StoreSpelling.bfChars =
    Tile.Construction.FrameZero.Z10BInert.bfLit := by
  simp only [Tile.Construction.Select.StoreSpelling.bfChars,
      Tile.Construction.FrameZero.Z10BInert.bfLit]

end Tile.Construction.Labels.WorldAtActCensusFrameZero



end

-- source: Tile.Construction.Family.FLaunchFree
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Family.FLaunchFree

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

namespace FLaunchStructuralProof

theorem CentreStem.lit {ℓ : String} (h : CentreSep ℓ) : CentreStem ℓ :=
  ⟨ℓ, "", h, by simp⟩

theorem CentreStem.append {ℓ : String} (h : CentreStem ℓ) (x : String) :
    CentreStem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

/-- The two literal heads are the rendering of the original source rule. -/
theorem lftLaunchHead_eq_rule (par : Bool) :
    lftLaunchHead par = lftLaunchRule par := by
  cases par <;> rfl

theorem fup_launch_prefix (side : Fin 4) (par : Bool) :
    fupLaunchPrefix.toList <+:
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .fup).toList := by
  let q := Tile.Construction.Family.SelectKeyedRoute.parityName (!par)
  let rest := toString side.val ++ ":north[north17[base,lo[" ++ q ++ "," ++ q ++
    ":kFUP.1,3]]]"
  refine ⟨rest.toList, ?_⟩
  rw [← String.toList_append]
  apply congrArg String.toList
  change ("c43-r1-" ++ "FUP") ++ rest = _
  simp [Tile.Construction.Labels.WorldAtActCensusFrameZero.toString_string_eq, fupLaunchPrefix, rest, q, Tile.Construction.Family.SelectKeyedRoute.launchSpell,
    String.append_assoc]
  simp only [← String.append_assoc, String.reduceAppend]

theorem bterm_launch_eq (side : Fin 4) (par : Bool) :
    Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .bterm = lftLaunchHead par := by
  rw [lftLaunchHead_eq_rule]
  rfl

/-- Every launch extends the FUP prefix or one parity-specific LFT head.
The proof eliminates source constructors and preserves an arbitrary frame suffix. -/
theorem launchChars_prefix_cover (L : List Char)
    (hL : L ∈ Tile.Construction.FrameZero.Z10BInert.launchChars) :
    fupLaunchPrefix.toList <+: L ∨ ∃ par : Bool, (lftLaunchHead par).toList <+: L := by
  rw [Tile.Construction.Labels.WorldAtActCensusFrameZero.launchChars_eq_flatMap] at hL
  obtain ⟨side, _, hside⟩ := List.mem_flatMap.mp hL
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hside
  unfold Tile.Construction.Select.StoreSpelling.launchSet at hs
  obtain ⟨par, _, hmem⟩ := List.mem_flatMap.mp hs
  obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp hmem
  have hk : key = Tile.Construction.Family.SelectKeyedRoute.Key.fup ∨
      key = Tile.Construction.Family.SelectKeyedRoute.Key.bterm := by
    simpa only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] using hkey
  rcases hk with rfl | rfl
  · left
    change fupLaunchPrefix.toList <+:
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .fup ++ _).toList
    rw [String.toList_append]
    exact (fup_launch_prefix side par).trans (List.prefix_append _ _)
  · right
    refine ⟨par, ?_⟩
    change (lftLaunchHead par).toList <+:
      (Tile.Construction.Family.SelectKeyedRoute.launchSpell side par .bterm ++ _).toList
    rw [bterm_launch_eq, String.toList_append]
    exact List.prefix_append _ _

/-- Incomparable prefixes cannot both extend to the same word. -/
theorem launch_prefix_excluded {p q L : List Char}
    (h : Tile.Construction.Prefix.Q6ECodebook.incomparable p q = true) (hq : q <+: L) : ¬ p <+:
        L := by
  intro hp
  simp only [Tile.Construction.Prefix.Q6ECodebook.incomparable, Bool.and_eq_true, Bool.not_eq_true']
      at h
  rcases List.prefix_or_prefix_of_prefix hp hq with h' | h'
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h
    cases h.1
  · rw [List.isPrefixOf_iff_prefix.mpr h'] at h
    cases h.2

/-- Fixed source heads exclude every side and every appended frame label. -/
theorem CentreSep.of_clashes {p : String}
    (hbf : Tile.Construction.Prefix.Q6ECodebook.incomparable
        Tile.Construction.FrameZero.Z10BInert.bfLit p.toList = true)
    (hfup : Tile.Construction.Prefix.Q6ECodebook.incomparable p.toList fupLaunchPrefix.toList =
        true)
    (hlft : ∀ par : Bool,
      Tile.Construction.Prefix.Q6ECodebook.incomparable p.toList (lftLaunchRule par).toList =
          true) :
    CentreSep p := by
  refine ⟨hbf, ?_⟩
  intro L hL
  rcases launchChars_prefix_cover L hL with hp | ⟨par, hp⟩
  · exact launch_prefix_excluded hfup hp
  · rw [lftLaunchHead_eq_rule] at hp
    exact launch_prefix_excluded (hlft par) hp

/-- A list-level prefix gives a string-level head. -/
theorem eq_append_of_prefix {P ℓ : String} (h : P.toList <+: ℓ.toList) :
    ∃ r, ℓ = P ++ r := by
  obtain ⟨t, ht⟩ := h
  refine ⟨String.ofList t, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem prefix_lit_append {A B : String} (x : String) (h : A.toList <+: B.toList) :
    A.toList <+: (B ++ x).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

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

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

/-- Every north17 station port of TRAVEL begins with `c43-r1-north[north17[`. -/
theorem trv_name (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ r, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV." ++ r := by
  apply eq_append_of_prefix
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  cases Tile.Construction.Travel.TrvControl.stateName s with
  | q c => exact prefix_lit_append _ (by decide : ("TRV.":String).toList <+:
                                          ("TRV.q":String).toList)
  | header m => cases m <;> decide
  | final key =>
    exact prefix_lit_append _ (by decide : ("TRV.":String).toList <+: ("TRV.END.":String).toList)

theorem trv_northPort_stem (g : NorthPort) : CentreStem (northPortSpell g) := by
  cases g
  case lo p s n =>
    obtain ⟨r, hr⟩ := trv_name s
    unfold northPortSpell northBase Tile.Construction.Travel.TrvSpelling.sourceStateName
    dsimp only
    rw [hr]
    cases p <;> (simp only [← String.append_assoc]; (repeat (first
        | exact CentreStem.lit (by
            exact CentreSep.of_clashes (by decide) (by decide)
              (by intro par; cases par <;> decide))
        | apply CentreStem.append)))
  all_goals ((try simp only [← String.append_assoc]) <;>
    ((repeat (first | unfold northPortSpell | (first | unfold northBase | (fail "r5fl_unfold: nothing to unfold"))))) <;>
    (try dsimp only) <;>
    (try simp only [← String.append_assoc])) <;>
    (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

/-- Every TRAVEL guide port begins with a literal guide/edge head. -/
theorem trv_guidePort_stem (p : Parity) (next : Tile.Construction.Travel.TrvControl.State)
    (g : GuidePort) : CentreStem (guidePortSpell p next g) := by
  cases g <;>
    ((try simp only [← String.append_assoc]) <;>
    ((repeat (first | unfold guidePortSpell | (fail "r5fl_unfold: nothing to unfold")))) <;>
    (try dsimp only) <;>
    (try simp only [← String.append_assoc])) <;>
    (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem trv_resetStartSpell_stem (p : Parity)
    (s : Tile.Construction.Travel.TrvControl.State) :
    CentreStem (resetStartSpell p s) := by
  ((try simp only [← String.append_assoc]) <;>
    ((repeat (first | unfold resetStartSpell | (fail "r5fl_unfold: nothing to unfold")))) <;>
    (try dsimp only) <;>
    (try simp only [← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem trv_resetStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (resetStart p k) := by
  ((try simp only [← String.append_assoc]) <;>
    ((repeat (first | unfold resetStart | (fail "r5fl_unfold: nothing to unfold")))) <;>
    (try dsimp only) <;>
    (try simp only [← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

/-- A keyed route label stems as soon as its `c43-r1-<family>` head separates. -/
theorem trv_routeLabel_stem (k : Tile.Construction.Travel.TrvKey.Key) (family : String)
    (fields : List String) (h : CentreSep ("c43-r1-" ++ family)) :
    CentreStem (routeLabel k family fields) := by
  ((try simp only [← String.append_assoc]) <;> ((repeat (first | unfold routeLabel | (first | unfold keyed | (fail "r5fl_unfold: nothing to unfold"))))) <;> (try dsimp only) <;> (try simp only [←
      String.append_assoc]))
  repeat (first | exact CentreStem.lit h | apply CentreStem.append)

theorem trv_tailEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    CentreStem (tailEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    ((repeat (first | unfold tailEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fl_unfold: nothing to unfold")))))) <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem trv_tailFork_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (tailFork p k) := trv_routeLabel_stem _ _ _ (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))

theorem trv_lowerStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (b : Bool) :
    CentreStem (lowerStart p k b) := trv_routeLabel_stem _ _ _ (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))

theorem trv_lowerEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (b : Bool)
    (i : Nat) :
    CentreStem (lowerEdge p k b i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    ((repeat (first | unfold lowerEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fl_unfold: nothing to unfold")))))) <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem trv_westIn_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (westIn p k) := trv_routeLabel_stem _ _ _ (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))

theorem trv_westEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    CentreStem (westEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    ((repeat (first | unfold westEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fl_unfold: nothing to unfold")))))) <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

theorem trv_westArrive_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (westArrive p k) := trv_routeLabel_stem _ _ _ (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))

theorem trv_upperStart_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (upperStart p k) := trv_routeLabel_stem _ _ _ (by
        exact CentreSep.of_clashes (by decide) (by decide)
          (by intro par; cases par <;> decide))

theorem trv_headEdge_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) (i : Nat) :
    CentreStem (headEdge p k i) := by
  ((try simp only [String.intercalate_cons_cons,
      String.intercalate_singleton, ← String.append_assoc]) <;>
    ((repeat (first | unfold headEdge | (first | unfold routeLabel | (first | unfold keyed | (fail "r5fl_unfold: nothing to unfold")))))) <;>
    (try dsimp only) <;>
    (try simp only [String.intercalate_cons_cons,
        String.intercalate_singleton, ← String.append_assoc])); (repeat (first
      | exact CentreStem.lit (by
          exact CentreSep.of_clashes (by decide) (by decide)
            (by intro par; cases par <;> decide))
      | apply CentreStem.append))

/-- Every receiver launch (TRV, DELAY, TDM, TDN) is a north17 `lo` port. -/
theorem trv_nextLaunch_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key) :
    CentreStem (nextLaunch p k) := by
  cases k <;> cases p <;> exact CentreStem.lit (by
      exact CentreSep.of_clashes (by decide) (by decide)
        (by intro par; cases par <;> decide))

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

theorem trv_tile2_stem (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : CentreStem g₁) (h₂ : CentreStem g₂) : TileStem (tile2 d₁ g₁ d₂ g₂) := by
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
    (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → CentreStem g) :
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
    (hin : CentreStem incoming) (hedge : ∀ n, CentreStem (edge n))
    (hfin : ∀ d g, finalPort = some (d, g) → CentreStem g) :
    AllStem (serialPiece xs producer incoming edge finalPort) := by
  unfold serialPiece
  exact allStem_map _ _ (fun i _ =>
    trv_serialTile_stem xs producer incoming edge finalPort i hin hedge hfin)

theorem trv_twoTile_stem (a b : String) (ha : CentreStem a) (hb : CentreStem b) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = xm then some b else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

theorem trv_westTile_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (i : Fin 30) :
    TileStem (westTile p k i) := by
  unfold westTile
  apply trv_twoTile_stem
  · split
    · exact trv_westIn_stem _ _
    · exact trv_westEdge_stem _ _ _
  · split
    · exact trv_westEdge_stem _ _ _
    · exact trv_westArrive_stem _ _

theorem trv_threeTile_stem (a b c : String) (ha : CentreStem a) (hb : CentreStem b)
    (hc : CentreStem c) :
    TileStem (fun e : Direction 3 =>
      if e = xp then some a else if e = zm then some b
      else if e = zp then some c else none) := by
  intro e l h
  simp only at h
  split_ifs at h <;> cases h <;> assumption

/-- Every placed tile of a TRAVEL keyed return route has only stemmed labels. -/
theorem trv_routePiece_stem (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (n0 : Fin 5) :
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
theorem trv_stem :
    Tile.Construction.Travel.TrvFamily.trvFamily.FaceLabelsIn (fun _ ℓ => CentreStem ℓ) := by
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

end FLCTrv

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

open Tile.Construction.Family.F0TaggedCore

theorem render_stem {g : FGlue} (h : CentreStem g.1) :
    CentreStem (render g) := by
  unfold render
  split_ifs
  · exact h
  · exact (h.append _).append _

/-- A label with a separating head is inert. -/
theorem CentreStem.inert {ℓ : String} (h : CentreStem ℓ) :
    Tile.Construction.Labels.WorldAtActCensus.LabelInert ℓ := by
  obtain ⟨p, rest, ⟨h1, h2⟩, rfl⟩ := h
  have hp : p.toList <+: (p ++ rest).toList := ⟨rest.toList, String.toList_append.symm⟩
  simp only [Tile.Construction.Prefix.Q6ECodebook.incomparable, Bool.and_eq_true, Bool.not_eq_true']
      at h1
  refine ⟨fun hb => ?_, fun i hl => ?_⟩
  · rw [Tile.Construction.Labels.WorldAtActCensusFrameZero.bfLit_eq] at hb
    rcases List.prefix_or_prefix_of_prefix hb hp with h' | h'
    · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
      cases h1.1
    · rw [List.isPrefixOf_iff_prefix.mpr h'] at h1
      cases h1.2
  · have hc := Tile.Construction.Labels.WorldAtActCensusFrameZero.launch_chars i _ hl
    exact h2 _ hc hp

/-- **TRV is inert** (every frame). -/
theorem trv_inert_proof (j : Fin 4) (k : Tile.Construction.Travel.TrvFamily.trvFamily.Index)
    (d : Direction 3) (s : String)
    (hs : Tile.Construction.Travel.TrvFamily.trvFamily.gen k d = some s) :
    Tile.Construction.Labels.WorldAtActCensus.LabelInert
        (render ((FrameAction.standard String).rotLabel j
      (FrameAction.tag0 String s))) :=
  (render_stem (FLCTrv.trv_stem k _ s hs)).inert

end FLaunchStructuralProof

end Tile.Construction.Family.FLaunchFree



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Family in
open Tile.Construction.Family.FLaunchFree in
open Tile.Construction.Family.FLaunchFree.FLaunchStructuralProof in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Labels.Inventory in
open Tile.Construction.Seed.RootedNative (NoStartIn) in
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
open Tile.Construction.Passes.Delay.Core in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdm.Core in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdn.Core in
open Tile.Construction.Family.F0TaggedCore in
theorem solution :
    ∀ (j : Fin 4) (k : Tile.Construction.Travel.TrvFamily.trvFamily.Index)
    (d : Direction 3) (s : String)
    (hs : Tile.Construction.Travel.TrvFamily.trvFamily.gen k d = some s),
    Tile.Construction.Labels.WorldAtActCensus.LabelInert
        (render ((FrameAction.standard String).rotLabel j
      (FrameAction.tag0 String s))) :=
  @Tile.Construction.Family.FLaunchFree.FLaunchStructuralProof.trv_inert_proof
end
