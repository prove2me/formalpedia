-- Prove2me | solution 1 for Tile.Construction.Labels.BFNamespaceCensus.z10b_faceB
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T03:45:11.546354+00:00
-- url     : https://prove2.me/submissions/4ba56443-d008-4a58-97be-80fa47f47e3e

import Definitions.hex_82.hex_65.Def_Tile_Construction_Labels_SelExhaustion
import Definitions.hex_22.hex_71.Def_Tile_Construction_Labels_LabelOwnershipR1FrameZero
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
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
import Init.Core
import Init.Data.Char.Basic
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
import Init.Prelude
import Mathlib.Tactic
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.DeriveFintype
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.System.IO
import Init.WF
import Lean.Elab.DocString.Builtin
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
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
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.Vector.Basic
import Init.Ext
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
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
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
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

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : Tile.Construction.Labels.DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

end Tile.Construction.FrameZero.ReaderDrop



end

-- source: Tile.Construction.Labels.LabelOwnershipR1FrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1FrameZero

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Each source generator satisfies its own face-indexed emission grammar. -/
theorem emits_sound (F : Tile.Construction.Family.Family String) :
    F.FaceLabelsIn (Emits F) := by
  intro i e l h
  exact ⟨i, h⟩

/-- A source union emits on a face through one of its two summands. -/
theorem union_sound (F G : Tile.Construction.Family.Family String)
    (P Q : Direction 3 → String → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun e l => P e l ∨ Q e l) := by
  intro i e l h
  cases i with
  | inl i => exact Or.inl (hF i e l h)
  | inr i => exact Or.inr (hG i e l h)

/-- The complete structural base obeys the seed/DROP/core grammar. This
follows the source union constructor, without a stock or codebook check. -/
theorem base_sound : Tile.Construction.FrameZero.Z10BStructural.base.FaceLabelsIn sourceAllows := by
  exact union_sound _ _ _ _ (emits_sound _)
    (union_sound _ _ _ _ (emits_sound _) (emits_sound _))

/-- Every installed frame obeys the transported source grammar. The proof
inverts the option map on one generator face, without inspecting stock. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.z10b j)).FaceLabelsIn (allows j) := by
  intro i e l h
  change (Tile.Construction.FrameZero.Z10BStructural.base.gen i
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  obtain ⟨a, ha, hl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a, base_sound i _ a ha, hl⟩

end Tile.Construction.Labels.LabelOwnershipR1FrameZero



end

-- source: Tile.Construction.Labels.SelExhaustion
section

set_option autoImplicit false

namespace Tile.Construction.Labels.BFNamespaceCensus

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Seed.RootedNative (NoStartIn)

theorem Stem.lit {ℓ : String} (h : Sep ℓ) : Stem ℓ := ⟨ℓ, "", h, by simp⟩

theorem Stem.append {ℓ : String} (h : Stem ℓ) (x : String) : Stem (ℓ ++ x) := by
  obtain ⟨p, rest, hp, rfl⟩ := h
  exact ⟨p, rest ++ x, hp, String.append_assoc ..⟩

theorem Pre.lit {P ℓ : String} (h : P.toList <+: ℓ.toList) : Pre P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨String.ofList t, ?_⟩
  apply String.toList_injective
  simpa only [String.toList_append, String.toList_ofList] using ht.symm

theorem Pre.append {P ℓ : String} (h : Pre P ℓ) (x : String) : Pre P (ℓ ++ x) := by
  obtain ⟨rest, rfl⟩ := h
  exact ⟨rest ++ x, String.append_assoc ..⟩

theorem faceB_union {F G : Tile.Construction.Family.Family String} (hF : FaceB F) (hG : FaceB G) :
    FaceB (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceB_of_stock {F : Tile.Construction.Family.Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Stem l) :
    FaceB F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

/-- Appending a frame suffix keeps a stem. -/
theorem Stem.label {s : String} (h : Stem s) (j : Fin 4) :
    Stem (Tile.Construction.Frames.Frozen.label j s) :=
  h.append _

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

namespace Z10BT

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

theorem leg_t (l : Tile.Construction.Labels.LegSource.Label) :
    Stem (Tile.Construction.Labels.LegSource.spell l) := by
  cases l <;> (try (rename_i b; cases b)) <;> simp only
                                                  [Tile.Construction.Labels.LegSource.spell] <;>
    ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem root_t : Stem Tile.Construction.FrameZero.Seed.privateRootGlue := by
  (dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]; try simp only [])
  ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem seed_t : FaceB Tile.Construction.FrameZero.Seed.family := by
  apply faceB_of_stock
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Stem l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_t m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_t .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_t)

section Drop

open Tile.Construction.Prefix.DropSource

theorem prefix_t (g : String) : Stem (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))
  · ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem bridge_t (g : String) (k : Nat) : Stem (bridgeLabel g k) := by
  simp only [bridgeLabel]
  ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem oldLaunch_t : Stem (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  exact Stem.lit (by decide)

/-- `portLabel` itself separates from `tdnLaunch` (parity `o` against `e`). -/
theorem portLabel_t : Stem Tile.Construction.Labels.DRPString.portLabel := by
  simp only [Tile.Construction.Labels.DRPString.portLabel]
  exact Stem.lit (by decide)

theorem private_prefix_t (g : String) : Stem ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem old_t : FaceB Tile.Construction.FrameZero.Drop.oldFamily := by
  apply faceB_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_t g))
    (fun g k hg => hn (hg ▸ bridge_t g k))
    (fun hg => hn (hg ▸ oldLaunch_t))] at hm
  exact Finset.notMem_empty _ hm

theorem private_t : FaceB Tile.Construction.FrameZero.Drop.privateFamily := by
  apply faceB_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_t))
    (fun g hg => hn (hg ▸ private_prefix_t g))] at hm
  exact Finset.notMem_empty _ hm

theorem drop_t : FaceB Tile.Construction.FrameZero.Drop.family :=
  faceB_union old_t private_t

end Drop

theorem q6_sourceName_pre (s : Tile.Construction.Prefix.State.State) :
    Pre "Q6SER." (Tile.Construction.Prefix.State.sourceName s) := by
  cases s <;> simp only [Tile.Construction.Prefix.State.sourceName] <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))

theorem probe_sourceName_pre (s : Tile.Construction.Prefix.ProbeState.State) :
    Pre "PROBE6." (Tile.Construction.Prefix.ProbeState.sourceName s) := by
  cases s <;> (dsimp only [Tile.Construction.Prefix.ProbeState.sourceName]; try
                  simp only []) <;> ((repeat (first | apply Pre.append | exact Pre.lit (by decide))))

/-- Q6 north ports: separated at the port tag, the parity, or the `kQ6SER.` key. -/
theorem q6_north_t (g : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    Stem (Tile.Construction.Prefix.Spelling.northPortSpell g) := by
  cases g with
  | lo p s n =>
    obtain ⟨r, hr⟩ := q6_sourceName_pre s
    cases p <;>
      (dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
          Tile.Construction.Prefix.Spelling.northBase, Tile.Construction.Prefix.Spelling.stateSpell,
          Tile.Construction.Prefix.Spelling.paritySpell]; try
          simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc]) <;>
      ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))
  | _ =>
    (dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]; try simp only [← String.append_assoc])
    ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem probe_north_t (g : Tile.Construction.Prefix.ProbeReader.NorthPort) :
    Stem (Tile.Construction.Prefix.ProbeReader.northPortSpell g) := by
  cases g with
  | lo p s n =>
    obtain ⟨r, hr⟩ := probe_sourceName_pre s
    cases p <;>
      (dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
          Tile.Construction.Prefix.ProbeReader.northBase,
          Tile.Construction.Prefix.ProbeReader.stateSpell,
          Tile.Construction.Prefix.ProbeReader.paritySpell]; try
          simp only [hr, Bool.false_eq_true, ↓reduceIte, ← String.append_assoc]) <;>
      ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))
  | _ =>
    (dsimp only [Tile.Construction.Prefix.ProbeReader.northPortSpell,
        Tile.Construction.Prefix.ProbeReader.northBase]; try simp only [← String.append_assoc])
    ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem q6_label_t (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Stem (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port => exact q6_north_t port
  | downDown l =>
    (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; try simp only [])
    ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
                    Tile.Construction.Prefix.Spelling.guidePortSpell]; try
                    simp only []) <;> ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))
  | _ =>
    (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; try simp only [])
    ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem probe_label_t (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Stem (Tile.Construction.Prefix.ProbeReader.labelSpell l) := by
  cases l with
  | north port => exact probe_north_t port
  | guide a b port =>
    cases port <;> (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell,
                    Tile.Construction.Prefix.ProbeReader.guidePortSpell]; try
                    simp only []) <;> ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))
  | _ =>
    (dsimp only [Tile.Construction.Prefix.ProbeReader.labelSpell]; try simp only [])
    ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem reset_namespace_t (l : String) :
    Stem (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  (dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only [])
  ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem reset_first_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Stem (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
                  Tile.Construction.Prefix.WorkingReset.resetEntry,
                  Tile.Construction.Prefix.WorkingReset.namespaceReset]; try
                  simp only []) <;> ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem reset_final_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Stem (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
                  Tile.Construction.Prefix.WorkingReset.returnEntry,
                  Tile.Construction.Prefix.WorkingReset.namespaceReset]; try
                  simp only []) <;> ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem reset_edge_t (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    Stem (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  (dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]; try simp only [])
  ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem reset_role_t (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : Stem l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_final_t _
      | with_reducible exact reset_edge_t _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_t _
      | with_reducible exact reset_namespace_t _

theorem return_port_t (a : Tile.Construction.Prefix.Return.Port) :
    Stem (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> (dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab]; try simp only []) <;> ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem probe_reset_port_t (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    Stem (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_label_t (.north (.lo (!b) .head 3))
  | _ => (dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; try simp only []); ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem seal_port_t (a : Tile.Construction.Prefix.SealLN.Port) :
    Stem (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact probe_label_t (.north (.lo false .head 3))
  | _ => (dsimp only [Tile.Construction.Prefix.SealLN.spell,
          Tile.Construction.Prefix.SealLN.oddNamespace,
          Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]; try simp only []); ((repeat (first | exact Stem.lit (by decide) | apply Stem.append)))

theorem core_t : FaceB Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact q6_label_t m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_t r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_t m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_t m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        Stem m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_label_t a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact (hbase _ m hm).append _
      · exact hbase e l h
    · exact hbase e l h
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact probe_reset_port_t m

end Z10BT

section F

open Tile.Construction.Family.F0TaggedCore

end F

/-- **`.z10b`: every face of every installed Z10B frame family is stemmed.** -/
theorem z10b_faceB_proof (j : Fin 4) : FaceB (r5Inventory.family (.z10b j)) := by
  intro i e l h
  obtain ⟨a, ha, rfl⟩ := Tile.Construction.Labels.LabelOwnershipR1FrameZero.installed_sound j i e l
      h
  have ht : Stem a := by
    rcases ha with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Z10BT.seed_t k _ a hk
    · exact Z10BT.drop_t k _ a hk
    · exact Z10BT.core_t k _ a hk
  exact ht.label j

section Seed

end Seed

section DRP

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end DRP

section GateDir

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

end GateDir

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

end Tile.Construction.Labels.BFNamespaceCensus

set_option autoImplicit false

namespace Tile.Construction.Labels.SelExhaustion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Select.CertNative

open Tile.Construction.Seed.RootedNative (CBPCodebookNamespaced CBPNative cbpLft NoStartIn)

section CBPGrammar

open Tile.Construction.Family.SelectSpelling

end CBPGrammar

section Assembly

open Tile.Construction.Family.SelectSpelling

variable (T : BFSelectTable) (k : Fin 4)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

end Assembly

section Tables

open Tile.Construction.Family.SelectSpelling

end Tables

end Tile.Construction.Labels.SelExhaustion



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Labels in
open Tile.Construction.Labels.BFNamespaceCensus in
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
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Control in
open Tile.Construction.Passes.Lift.Lft1Spelling in
open Tile.Construction.Passes.Lift.Lft1Reader in
open Tile.Construction.Passes.Lift.Lft1Store in
open Tile.Construction.Passes.Lift.Lft1Return in
open Tile.Construction.Passes.Lift.Lft1Guide in
open Tile.Construction.Passes.Lift.Lft1Station in
open Tile.Construction.Passes.Lift.Lft1Route in
open Tile.Construction.Passes.Lift.Lft1Shear in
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
open Tile.Checker.TreeStock (xm xp ym yp zm zp) in
open Tile.Construction.Prefix.DropSource in
open Tile.Construction.Family.F0TaggedCore in
theorem solution :
    ∀ (j : Fin 4),
    FaceB (r5Inventory.family (.z10b j)) :=
  @Tile.Construction.Labels.BFNamespaceCensus.z10b_faceB_proof
end
