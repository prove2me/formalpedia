-- Prove2me | solution 2 for Tile.Construction.Prefix.EvenStationOwnership.star_owned
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T23:41:59.022285+00:00
-- url     : https://prove2.me/submissions/1e342cc3-0c65-4b20-a184-adbddb111d20

import Theorems.hex_1b.hex_6c.Thm_Tile_Construction_Family_OwnedFamGroupB_stitch_source_stem
import Definitions.hex_f9.hex_83.Def_Tile_Construction_Prefix_PrefixeTypedEven
import Theorems.hex_d5.hex_92.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_reset_port_headIn
import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
import Theorems.hex_b9.hex_7a.Thm_Tile_Construction_Prefix_EvenSourceLabels_base_closed
import Theorems.hex_5b.hex_cc.Thm_Tile_Construction_FrameZero_ProbeTailOwnClass_probe_headIn
import Theorems.hex_f5.hex_1f.Thm_Tile_Construction_Family_OwnedFamRet_ret_grammar
import Theorems.hex_47.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupA_fan_grammar
import Theorems.hex_2a.hex_51.Thm_Tile_Construction_Family_OwnedFamGroupB_race55_grammar
import Theorems.hex_23.hex_ed.Thm_Tile_Construction_Family_OwnedFamCbp_cbp_grammar
import Theorems.hex_11.hex_8f.Thm_Tile_Construction_Family_OwnedFamGroupB_seed_grammar
import Theorems.hex_e0.hex_6b.Thm_Tile_Construction_Family_OwnedFamGroupA_originSeal_grammar
import Theorems.hex_8f.hex_d2.Thm_Tile_Construction_Family_ProbeTailOwnForeign_drp_grammar
import Theorems.hex_8c.hex_4d.Thm_Tile_Construction_Family_OwnedFamGroupA_leg_grammar
import Theorems.hex_f5.hex_9e.Thm_Tile_Construction_Family_OwnedFamGroupA_originGate_grammar
import Theorems.hex_59.hex_2d.Thm_Tile_Construction_Family_OwnedFamRet_retSide_grammar
import Theorems.hex_82.hex_98.Thm_Tile_Construction_Prefix_EvenStationForeign_z10b_free
import Theorems.hex_8b.hex_1e.Thm_Tile_Construction_Prefix_Q6EvenFExclusion_f_free
import Theorems.hex_32.hex_d8.Thm_Tile_Construction_Prefix_EvenSourceLabels_probeSpell_shaped
import Init.Core
import Init.Data.Option.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean.Elab.Tactic.Omega
import Mathlib.Data.String.Basic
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
import Mathlib.Tactic.DeriveFintype
import Init.Data.Char.Basic
import Init.Data.List.Basic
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
import Init.Data.String.Lemmas.StringOrder
import Mathlib.Data.List.Basic
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.List.Attach
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Ord.Basic
import Init.Data.Zero
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic
import Init.Data.List.Sublist
import Init.GetElem
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Fintype.Sets
import Lean
import Mathlib.Data.List.Infix
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.List.BasicAux
import Init.Data.Nat.Lemmas
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Util
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Filter
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.Filter
import Lean.Elab.Tactic
import Init.Data.Nat.Internal.Linear
import Mathlib.Data.Finset.Empty
import Std.Data.String.ToNat
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.Vector.Basic
import Init.System.IO
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Mathlib
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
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
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Nodup
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Batteries.Data.Fin.Lemmas
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Ext
import Init.Tactics
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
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
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Construction.Family.OwnedSplit (macro-body dependencies)
section

namespace Tile.Construction.Family.OwnedSplit

theorem toString_zero : toString (0 : Nat) = "0" := rfl

theorem toString_one : toString (1 : Nat) = "1" := rfl

end Tile.Construction.Family.OwnedSplit

end

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

end Tile.Construction.Labels.SourceLabelGrammar



end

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

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Labels.CDprime
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank serial faces come from one of the two specified pairs. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

/-- Classify both serial endpoints or an internal edge by the independent grammar. -/
theorem sourceFaces_portFace (r : Role) (d : Direction 3) (p : Port)
    (h : sourceFaces r d = some p) : PortFace d p := by
  cases r with
  | c i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | cont i =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold incoming
      split_ifs <;> simp [PortFace]
    · unfold outgoing
      split_ifs <;> simp [PortFace]
  | fork =>
    simp only [sourceFaces] at h
    split_ifs at h with h₁ h₂ h₃ <;>
      simp only [Option.some.injEq] at h
    all_goals subst p; simp_all [PortFace]
  | stop =>
    rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [PortFace]

end Tile.Construction.Labels.CDprime



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

@[simp] theorem family_gen_zero (F : Tile.Construction.Family.Family String) (i : F.Index) :
    (family (0 : Fin 4) F).gen i = F.gen i := by
  simp [family, Tile.Construction.Family.Family.map]

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Labels.CDprimeSourceSpell
section

set_option autoImplicit false

namespace Tile.Construction.Labels.CDprimeSourceSpell

open Tile.ATAM Tile.Geometry

open Tile.Construction.Labels.CDprime

/-- A source face satisfies the independent direction/port grammar after
rendering. The proof eliminates a single optional face, not a stock. -/
theorem stringFamily_faceLabelsIn : stringFamily.FaceLabelsIn baseAllows := by
  intro r d s h
  obtain ⟨p, hp, hs⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p, sourceFaces_portFace r d p hp, hs⟩

end Tile.Construction.Labels.CDprimeSourceSpell



end

-- source: Tile.Construction.Family.OriginE
section

set_option autoImplicit false

namespace Tile.Construction.Family.OriginE

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OriginEProbeData

theorem probeRace_eq (j : Fin 4) : probeRace j = taggedFamily.map (rotate j) := by
  unfold probeRace
  rfl

theorem retCd_eq (j : Fin 4) : retCd j =
    (Tile.Construction.Family.OriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map
        (rotate j) := by
  unfold retCd
  rfl

end Tile.Construction.Family.OriginE



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Prefix.Stitch
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Stitch

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

/-- Family-local receiver boundary, retaining the semantic source witness
through physical deduplication. Full-U4 still requires cross-family containment. -/
theorem mem_fibre_iff (d : Direction 3) (l : String) (t : PhysicalTile 3 String) :
    t ∈ family.fibre d (some l) ↔
      ∃ r : StitchRole, faces r = t ∧ t d = some l := by
  rw [Tile.Construction.Family.Family.mem_fibre]
  change (t ∈ recipe.family.stock ∧ t d = some l) ↔ _
  rw [Recipe.family_stock, Recipe.mem_stock_iff]
  exact ⟨fun ⟨⟨r,hr⟩,he⟩ => ⟨r,hr,he⟩, fun ⟨r,hr,he⟩ => ⟨⟨r,hr⟩,he⟩⟩

end Tile.Construction.Prefix.Stitch



end

-- source: Tile.Construction.Prefix.Decrement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Decrement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

/-- The direct-even repair and odd reader both retain the raw HEAD interfaces. -/
theorem reader_eq_raw (p b : Bool) : reader p b = rawTile p .head b .lu := by
  funext e
  cases p <;> simp [reader, Tile.Construction.Prefix.EvenStation.reader, readerTile,
    Tile.Construction.Prefix.Transition.hasTail]

/-- The even literal key is the restored direct-even HEAD reader. -/
theorem even_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[0] = family.gen (0 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- The odd literal key is the native odd HEAD reader. -/
theorem odd_key : Tile.Construction.Family.FamiliesSmall.q6dKeys[1] = family.gen (1 : Fin 2) := by
  funext ⟨a, sign⟩
  fin_cases a <;> cases sign <;> rfl

/-- Reindex each of the two installed keys by its semantic reader role.
This is a two-constructor unfolding, not a stock or codebook certificate. -/
theorem installed_reindex (i : Tile.Construction.Family.FamiliesSmall.q6dFamily.Index) :
    ∃ r : Fin 2, Tile.Construction.Family.FamiliesSmall.q6dFamily.gen i = family.gen r := by
  have hi := i.property
  change i.val ∈ Tile.Construction.Family.FamiliesSmall.q6dKeys.toFinset at hi
  simp only [List.mem_toFinset, Tile.Construction.Family.FamiliesSmall.q6dKeys, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  rcases hi with hi | hi
  · exact ⟨0, hi.trans even_key⟩
  · exact ⟨1, hi.trans odd_key⟩

end Tile.Construction.Prefix.Decrement



end

-- source: Tile.Construction.Prefix.PrefixeTypedEven
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail (markerPiece markerTile markerIncoming markerOutgoing)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

theorem pure_tile2 {d1 d2 : Direction 3} {g1 g2 : NorthPort} (h1 : NorthEven g1)
    (h2 : NorthEven g2) : PureE (tile2 d1 (.north g1) d2 (.north g2)) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h
  · cases h; exact ⟨_, rfl, h1⟩
  · cases h; exact ⟨_, rfl, h2⟩

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

/-- A pure tile is even. -/
theorem allEven_of_pure {t : PhysicalTile 3 Label} (ht : PureE t) : AllEven t := by
  intro e l h
  obtain ⟨g, rfl, hg⟩ := ht e l h
  exact hg

/-- The double `downlabel` wrapper of a raw north cell is even. -/
theorem allEven_wrap (s : State) {t : PhysicalTile 3 Label} (ht : PureE t) :
    AllEven (wrapNative s t) := by
  intro e l h
  by_cases hT : hasTail s = true
  · rw [wrapNative, if_pos hT] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := ht e x hx
    exact hg
  · rw [wrapNative, if_neg hT] at h
    obtain ⟨g, rfl, hg⟩ := ht e l h
    exact hg

theorem raw_pure (s : State) (b : Bool) (role : Role) : PureE (rawTile false s b role) := by
  intro e l h
  cases role <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;>
    exact ⟨_, rfl, rfl⟩

/-- The patched even reader away from the initial LU cell: no entry route. -/
theorem patched_even (s : State) (b : Bool) (role : Role)
    (hc : ¬ (s = State.head ∧ role = Role.lu)) : AllEven (readerTile false s b role) := by
  intro e l h
  unfold Tile.Construction.Prefix.PrefixStructuralReader.readerTile at h
  split_ifs at h with h1 h2 h3
  · exfalso
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h2
    exact hc h2.1
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := raw_pure s b role e x hx
    exact hg
  · obtain ⟨g, rfl, hg⟩ := raw_pure s b role e l h
    exact hg

/-- The direct even reader (native initial LU, patched elsewhere). -/
theorem reader_even (s : State) (b : Bool) (role : Role) :
    AllEven (Tile.Construction.Prefix.EvenStation.reader s b role) := by
  by_cases hc : s = State.head ∧ role = Role.lu
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_pos hc]
    exact allEven_of_pure (raw_pure s b role)
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_neg hc]
    exact patched_even s b role hc

theorem northRun_pure (s : State) (b : Bool) (i : Fin (northRunCount b (step s b).1)) :
    PureE (northRunTile false s b i) := by
  intro e l h
  simp only [northRunTile, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem rawStore_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ rawStorePiece false s b) : PureE t := by
  have hh : ∀ a ∈ rawStorePiece false s b, PureE a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | exact fun _ he => absurd he List.not_mem_nil
      | (intro i hi; exact northRun_pure s b i)
      | (intro e l hl
         try simp only [startTile, bridgeStartTile, northCornerTile,
           Bool.false_eq_true, ↓reduceIte, tile2] at hl
         split_ifs at hl <;> (((cases hl <;> exact ⟨_, rfl, rfl⟩))))
  exact hh (q, t) hm

theorem storeBridge_pure (s : State) (b : Bool) : PureE (storeBridge false s b).2 := by
  intro e l h
  simp only [storeBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStoreTile_pure (s : State) (b : Bool) (q : Position 3)
    {t : PhysicalTile 3 Label} (ht : PureE t) : PureE (shiftedStoreTile false s b q t) := by
  intro e l h
  simp only [shiftedStoreTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStore_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedStorePiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedStorePiece, List.mem_flatMap] at hm
  obtain ⟨⟨q0, t0⟩, h0, hm⟩ := hm
  have ht0 : PureE t0 := rawStore_pure s b q0 t0 h0
  dsimp only at hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact storeBridge_pure s b
    · rw [List.mem_singleton] at hm
      subst hm
      exact shiftedStoreTile_pure s b q0 ht0
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedStoreTile_pure s b q0 ht0

theorem nativeStore_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeStoreTile false s b q t) := by
  intro e l h
  simp only [nativeStoreTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem double_even (s : State) (b : Bool) :
    ∀ m ∈ Tile.Construction.Prefix.EvenStation.doublePiece s b, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : Tile.Construction.Prefix.EvenStation.doubleTile s b i e = some l := h
  unfold Tile.Construction.Prefix.EvenStation.doubleTile at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem returnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) : PureE (returnTile false s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    PureE (shiftedReturnTile false s b i) := by
  intro e l h
  simp only [shiftedReturnTile] at h
  split_ifs at h
  all_goals first
    | exact returnTile_pure s b i e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem returnBridge_pure (s : State) (b : Bool) : PureE (returnBridge false s b).2 := by
  intro e l h
  simp only [returnBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturn_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedReturnPiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedReturnPiece, List.mem_flatMap] at hm
  obtain ⟨i, -, hm⟩ := hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact shiftedReturnTile_pure s b i
    · rw [List.mem_singleton] at hm
      subst hm
      exact returnBridge_pure s b
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedReturnTile_pure s b i

theorem nativeReturn_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeReturnTile false s b q t) := by
  intro e l h
  simp only [nativeReturnTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem loTail_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedLoTail false s b) : PureE t := by
  simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  all_goals exact pure_tile2 (by exact rfl) (by exact rfl)

theorem nativeLo_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeLoTile false s b q t) := by
  intro e l h
  simp only [nativeLoTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem marker_even (next : State) : ∀ m ∈ markerPiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : markerTile false next i e = some l := h
  simp only [markerTile, markerIncoming, markerOutgoing] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem guide_even (next : State) : ∀ m ∈ guidePiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : guideTile false next i e = some l := h
  simp only [guideTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem firstGuide_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : AllEven t) : AllEven (firstGuideTile false s b q t) := by
  intro e l h
  simp only [firstGuideTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem fork_even (s : State) (b : Bool) : AllEven (forkTile false s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem native_even (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ Tile.Construction.Prefix.EvenStation.native s b) : AllEven t := by
  simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r, -, he⟩ := List.mem_map.mp h
    cases he
    exact reader_even s b r
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeStore_even s b q0 (shiftedStore_pure s b _ hm)
  · exact double_even s b _ (mem_ite_nil h)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeReturn_even s b q0 (shiftedReturn_pure s b _ hm)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeLo_even s b q0 (loTail_pure s b q0 t0 hm)

/-- The three label shapes of the repaired even BACKWRITE detour.  The predicate is a variable,
so that the case dispatch compares label terms only and never unfolds a spelling. -/
theorem detour_cases (P : String → Prop) (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some ℓ) : P ℓ := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (have he := Option.some.inj h
       subst he
       first
         | exact hin
         | exact hres
         | exact hedge _)

end Tile.Construction.Prefix.PrefixeTypedEven



end

-- source: Tile.Construction.FrameZero.Probe
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Probe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact retained source-role provenance for the reset component. -/
theorem mem_reset_stock (t : PhysicalTile 3 String) :
    t ∈ resetFamily.stock ↔ ∃ r : Tile.Construction.Prefix.ProbeResetLN.Role,
      keepReset r = true ∧ Tile.Construction.Prefix.ProbeResetLN.faces r = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨r, hr⟩, ht⟩
    exact ⟨r, hr, ht⟩
  · rintro ⟨r, hr, ht⟩
    exact ⟨⟨r, hr⟩, ht⟩

end Tile.Construction.FrameZero.Probe



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Prefix.PrefixeTypedProbe
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedProbe

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Passes.Lift.SpellChars (nameChars)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

/-- A face of a repaired tile is a face of the tile, or its `yp` face tagged `#side0`. -/
theorem repair_face (t : PhysicalTile 3 String) (d : Direction 3) (ℓ : String)
    (h : Tile.Construction.FrameZero.Probe.repair t d = some ℓ) :
    t d = some ℓ ∨ ∃ ℓ0, t Tile.Checker.TreeStock.yp = some ℓ0 ∧ ℓ = ℓ0 ++ "#side0" := by
  unfold Tile.Construction.FrameZero.Probe.repair at h
  split_ifs at h
  · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
    split_ifs at h
    · obtain ⟨ℓ0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr ⟨ℓ0, h0, rfl⟩
    · exact Or.inl h
  · exact Or.inl h

end Tile.Construction.Prefix.PrefixeTypedProbe



end

-- source: Tile.Construction.Prefix.PrefixeTypedFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.PrefixeTypedOff

/-- The four typed components of the source union. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock ↔
      t ∈ Tile.Construction.Prefix.EvenStation.family.stock ∨
      t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [Tile.Construction.Prefix.Lo3PrefixEven.sourceBase,
      Tile.Construction.Family.Family.stock_union, Finset.mem_union]

end Tile.Construction.Prefix.PrefixeTypedFamily



end

-- source: Tile.Construction.Prefix.EvenSourceLabels
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

namespace Tile.Construction.Prefix.EvenSourceLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem stemmed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : StemC pc) :
    Stemmed p := by
  subst hp
  unfold Stemmed
  rw [String.toList_ofList]
  exact h

/-- `Stemmed` is stable under appending. -/
theorem Stemmed.append {ℓ : String} (h : Stemmed ℓ) (x : String) : Stemmed (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  refine ⟨p, hp, hpre.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem closed_of (p : String) (pc : List Char) (hp : p = String.ofList pc) (h : ClosedC pc) :
    Closed p := by
  subst hp
  unfold Closed
  rw [String.toList_ofList]
  exact h

/-- A closed right factor closes the concatenation. -/
theorem Closed.of_append (a : String) {b : String} (h : Closed b) : Closed (a ++ b) := by
  unfold Closed at h ⊢
  have hb : b.toList ≠ [] := by
    intro h0
    rw [h0] at h
    cases h
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]
  exact h

theorem prefix_append_str {p a : String} (h : p.toList <+: a.toList) (b : String) :
    p.toList <+: (a ++ b).toList := by
  rw [String.toList_append]
  exact h.trans (List.prefix_append _ _)

/-- **Every Q6SER state name begins with `Q6SER.`** (one case per state constructor). -/
theorem q6ser_name_stem (s : Tile.Construction.Prefix.State.State) :
    ∃ r, Tile.Construction.Prefix.State.sourceName s = "Q6SER." ++ r := by
  have key : ("Q6SER." : String).toList <+: (Tile.Construction.Prefix.State.sourceName
      s).toList := by
    cases s <;>
      simp only [Tile.Construction.Prefix.State.sourceName, ← String.append_assoc,
          String.reduceAppend] <;>
      repeat (first
        | (decide)
        | apply prefix_append_str)
  obtain ⟨t, ht⟩ := key
  refine ⟨String.ofList t, ?_⟩
  calc Tile.Construction.Prefix.State.sourceName s
        = String.ofList (Tile.Construction.Prefix.State.sourceName s).toList :=
            (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

/-- **Every Q6SER typed label of the even station grammar is shaped.**  The parity hypothesis
`EvenL` is used at the LO role only, whose stem runs to the state-name root. -/
theorem labelSpell_shaped (l : Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (h : Tile.Construction.Prefix.PrefixeTypedEven.EvenL l) :
    Shaped (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north g =>
    cases g with
    | lo p s n =>
      replace h : p = false := h
      subst h
      obtain ⟨r, hr⟩ := q6ser_name_stem s
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase, Tile.Construction.Prefix.Spelling.stateSpell,
        Tile.Construction.Prefix.Spelling.paritySpell]
      simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
        String.reduceAppend]
      ((
          (try simp only [← String.append_assoc, String.reduceAppend]
           refine ⟨?_, ?_⟩
           · repeat (first
               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                     exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                         (by decide +kernel)))
               | apply Stemmed.append)
           · first
               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                         (by decide +kernel)))
               | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                              exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                  (by decide +kernel)))))))
    | _ =>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.northPortSpell,
          Tile.Construction.Prefix.Spelling.northBase]
      ((
          (try simp only [← String.append_assoc, String.reduceAppend]
           refine ⟨?_, ?_⟩
           · repeat (first
               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                     exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                         (by decide +kernel)))
               | apply Stemmed.append)
           · first
               | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                         (by decide +kernel)))
               | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                              exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                  (by decide +kernel)))))))
  | guide p s port =>
    cases port <;>
      (dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.guidePortSpell]
       ((
           (try simp only [← String.append_assoc, String.reduceAppend]
            refine ⟨?_, ?_⟩
            · repeat (first
                | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                      exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                          (by decide +kernel)))
                | apply Stemmed.append)
            · first
                | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                      exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                          (by decide +kernel)))
                | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                               exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                   (by decide +kernel))))))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))

/-- The even spelling differs from `labelSpell` at the two private BACKWRITE ports only. -/
theorem evenSpell_shaped (l : Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (h : Tile.Construction.Prefix.PrefixeTypedEven.EvenL l) :
    Shaped (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l
  case backwriteIn =>
    show Shaped "c43-r1-Q6SER[backwrite,e,in]"
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))
  case backwriteResume =>
    show Shaped "c43-r1-Q6SER[backwrite,e,resume]"
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))
  all_goals exact labelSpell_shaped _ h

theorem backwriteEdge_shaped (i : Nat) : Shaped (Tile.Construction.Prefix.EvenStation.backwriteEdge
    i) := by
  show Shaped ("c43-r1-edge[Q6SER,backwrite,e," ++ toString i ++ "]")
  ((
      (try simp only [← String.append_assoc, String.reduceAppend]
       refine ⟨?_, ?_⟩
       · repeat (first
           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                 exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                     (by decide +kernel)))
           | apply Stemmed.append)
       · first
           | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                 exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                     (by decide +kernel)))
           | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                          exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                              (by decide +kernel)))))))

/-- **Every retained even seal port is shaped.** -/
theorem sealSpell_shaped (p : Tile.Construction.Prefix.SealLN.Port) :
    Shaped (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  cases p with
  | edge ph i =>
    show Shaped ("c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL," ++
      Tile.Construction.Prefix.SealLN.phaseName ph ++ "," ++ toString i ++ "]]")
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))
  | forkIn =>
    show Shaped "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]"
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))
  | continuePort =>
    show Shaped "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]"
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))
  | stopPort =>
    show Shaped "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]"
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))
  | originalReset =>
    show Shaped "c43-r1-reset-start[e,Q6SER-complete]"
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))
  | directReturn =>
    show Shaped "c43-r1-Q6SER-direct-return-even[to-q0]"
    ((
        (try simp only [← String.append_assoc, String.reduceAppend]
         refine ⟨?_, ?_⟩
         · repeat (first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.stemmed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | apply Stemmed.append)
         · first
             | (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                       (by decide +kernel)))
             | (apply Closed.of_append; (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenSourceLabels Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                            exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                (by decide +kernel)))))))
  | launch => exact probeSpell_shaped _

/-- The spelled faces of an even typed tile are shaped. -/
theorem spellTile_shaped {t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label}
    (ht : Tile.Construction.Prefix.PrefixeTypedEven.AllEven t) (e : Direction 3) (ℓ : String)
    (h : Tile.Construction.Prefix.EvenStation.spellTile t e = some ℓ) : Shaped ℓ := by
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  exact evenSpell_shaped l (ht e l hl)

/-- **Every face label of an even station piece is shaped.**  The station spells its typed
tiles by `evenSpell` (all of them even, by the generator walk of
`Tile.Construction.Prefix.PrefixeTypedEven`), and the repaired BACKWRITE detour by three direct
literals. -/
theorem stationPiece_shaped (s : Tile.Construction.Prefix.State.State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s
        b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : Shaped ℓ := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine spellTile_shaped ?_ e ℓ h
    rcases List.mem_append.mp hsource with hn | hn
    · exact Tile.Construction.Prefix.PrefixeTypedEven.native_even s b q0 t0 hn
    · exact Tile.Construction.Prefix.PrefixeTypedEven.marker_even _ _
        (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hn)
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (Tile.Construction.Prefix.PrefixeTypedEven.mem_ite_nil hm)
    cases he
    exact Tile.Construction.Prefix.PrefixeTypedEven.detour_cases Shaped
        (evenSpell_shaped .backwriteIn trivial)
      (evenSpell_shaped .backwriteResume trivial) backwriteEdge_shaped i e ℓ h
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine spellTile_shaped ?_ e ℓ h
    rcases List.mem_append.mp hsource with hg | hf
    · unfold Tile.Construction.Prefix.Station.patchedGuidePiece at hg
      obtain ⟨⟨q1, t1⟩, hm1, he⟩ := List.mem_map.mp hg
      cases he
      exact Tile.Construction.Prefix.PrefixeTypedEven.firstGuide_even s b _
          (Tile.Construction.Prefix.PrefixeTypedEven.guide_even _ _ hm1)
    · rw [List.mem_singleton] at hf
      cases hf
      exact Tile.Construction.Prefix.PrefixeTypedEven.fork_even s b

/-- **Every face label of the typed even station family is shaped.** -/
theorem station_shaped (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (h : t e = some ℓ) : Shaped ℓ := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_shaped i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

/-- **The retained even seal is shaped.** -/
theorem seal_shaped (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock) (d : Direction 3)
        (ℓ : String)
    (h : t d = some ℓ) : Shaped ℓ := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r d).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact sealSpell_shaped p

end Tile.Construction.Prefix.EvenSourceLabels



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem lastChar_label {j : Fin 4} (hj : j ≠ 0) (ℓ : String) :
    lastChar (label j ℓ) = some (digit j) := by
  unfold label
  fin_cases j
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem digit_ne_rbracket {j : Fin 4} (hj : j ≠ 0) : digit j ≠ ']' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_ne_zero {j : Fin 4} (hj : j ≠ 0) : digit j ≠ '0' := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem digit_injective {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) (h : digit j = digit j') :
    j = j' := by
  fin_cases j <;> fin_cases j'
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hj' | exact absurd h (by decide)

theorem Shaped.ne_digit {ℓ : String} (h : Shaped ℓ) {j : Fin 4} (hj : j ≠ 0) :
    lastChar ℓ ≠ some (digit j) := by
  intro hd
  rcases h with hc | hc
  · exact digit_ne_rbracket hj (Option.some.inj (hd.symm.trans hc))
  · exact digit_ne_zero hj (Option.some.inj (hd.symm.trans hc))

theorem Shaped.unframed {m : String} (h : Shaped m) : Unframed m := by
  intro j hj ℓ hm
  exact h.ne_digit hj (by rw [hm, lastChar_label hj])

theorem Closed.unframed {m : String} (h : Closed m) : Unframed m :=
  Shaped.unframed (Or.inl h)

theorem unframed_of_closed_or_side {ℓ : String} (h : Closed ℓ ∨ ∃ a, ℓ = a ++ "#side0") :
    Unframed ℓ := by
  rcases h with h | ⟨a, rfl⟩
  · exact Closed.unframed h
  · refine Shaped.unframed (Or.inr ?_)
    rw [lastChar_append _ (by decide)]
    rfl

/-- **A closed source label framed in any frame never equals a non-closed source label framed
in a nonzero frame.** -/
theorem label_ne_of_closed {j j' : Fin 4} (hj' : j' ≠ 0) {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' ≠ some ']') : label j ℓ ≠ label j' ℓ' := by
  intro h
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj : j = 0
  · subst hj
    rw [Tile.Construction.Frames.Frozen.label_zero] at h
    have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
    exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
  · have h1 : some (digit j) = some (digit j') := by
      rw [← lastChar_label hj, ← lastChar_label hj', h]
    have hjj := digit_injective hj hj' (Option.some.inj h1)
    subst hjj
    have hℓℓ := Tile.Construction.Frames.Frozen.label_injective j h
    subst hℓℓ
    exact hℓ' hℓ0

/-- A closed source label framed in any frame never equals a `0`-terminated source label framed
in any frame. -/
theorem label_ne_of_closed_zero {j j' : Fin 4} {ℓ ℓ' : String} (hℓ : Closed ℓ)
    (hℓ' : lastChar ℓ' = some '0') : label j ℓ ≠ label j' ℓ' := by
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero]
    intro h
    by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at h
      subst h
      exact absurd (hℓ0.symm.trans hℓ') (by decide)
    · have h1 : lastChar (label j ℓ) = some '0' := by rw [h, hℓ']
      rw [lastChar_label hj] at h1
      exact digit_ne_zero hj (Option.some.inj h1)
  · exact label_ne_of_closed hj' hℓ (by rw [hℓ']; decide)

/-- **Two framed closed source labels agree only in the same frame with the same label.** -/
theorem label_eq_of_closed {j j' : Fin 4} {ℓ ℓ' : String} (hℓ : Closed ℓ) (hℓ' : Closed ℓ')
    (h : label j ℓ = label j' ℓ') : j = j' ∧ ℓ = ℓ' := by
  have hℓ0 : lastChar ℓ = some ']' := hℓ
  have hℓ0' : lastChar ℓ' = some ']' := hℓ'
  by_cases hjj : j = j'
  · subst hjj
    exact ⟨rfl, Tile.Construction.Frames.Frozen.label_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst hj
      have hj' : j' ≠ 0 := fun h0 => hjj h0.symm
      rw [Tile.Construction.Frames.Frozen.label_zero] at h
      have h1 : lastChar ℓ = some (digit j') := by rw [h, lastChar_label hj']
      exact digit_ne_rbracket hj' (Option.some.inj (h1.symm.trans hℓ0))
    · by_cases hj' : j' = 0
      · subst hj'
        rw [Tile.Construction.Frames.Frozen.label_zero] at h
        have h1 : lastChar ℓ' = some (digit j) := by rw [← h, lastChar_label hj]
        exact digit_ne_rbracket hj (Option.some.inj (h1.symm.trans hℓ0'))
      · have h1 : some (digit j) = some (digit j') := by
          rw [← lastChar_label hj, ← lastChar_label hj', h]
        exact hjj (digit_injective hj hj' (Option.some.inj h1))

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnFibre
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign (oldFork seamLabel outputDir Delete6)

open Tile.Construction.FrameZero.ApexSeamRepair (seamFork seamRepairAll)

open Tile.Construction.Frames.Frozen (label suffix tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

theorem tile_turn (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turn j e) = (t e).map (label j) := by
  change (t ((turn j).symm (turn j e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

theorem mem_installed_iff (F : Tile.Construction.Family.Family String) (x : PhysicalTile 3 String) :
    x ∈ (installed F).stock ↔ ∃ y ∈ F.stock, seamRepairAll y = x := by
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- An installed tile is a surviving v7g tile of the family, or the seam key that replaced an
old fork of the family (as `Tile.Construction.Family.ExemptWorld.mem_installed_family_cases`). -/
theorem mem_installed_cases {F : Tile.Construction.Family.Family String} {x : PhysicalTile 3 String}
    (hx : x ∈ (installed F).stock) :
    (x ∈ F.stock ∧ ¬ Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = seamFork j p ∧ oldFork j p ∈ F.stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_iff F x).1 hx
  by_cases hd : Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

/-- The output face of an old fork carries the framed side-zero reset-terminal label. -/
theorem oldFork_output (j : Fin 4) (p : Bool) :
    oldFork j p (outputDir j) = some (label j (sideZeroLabel p)) := by
  unfold oldFork outputDir
  rw [tile_turn]
  rfl

theorem lastChar_sideZero (p : Bool) : lastChar (sideZeroLabel p) = some '0' := by
  rw [lastChar_append _ (by decide)]
  rfl

/-- The seam label is the frame-`2` image of a side-tagged (not closed) source label. -/
theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    seamLabel s p = label 2 (Tile.Construction.Race.Race55Source.spell (s, .resetTerminal p)) := rfl

theorem lastChar_seamSpell (s : Fin 4) (p : Bool) :
    lastChar (Tile.Construction.Race.Race55Source.spell (s, .resetTerminal p)) ≠ some ']' := by
  change lastChar (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
      ("#side" ++ toString s.val)) ≠ _
  rw [lastChar_append _ (by fin_cases s <;> decide)]
  fin_cases s <;> decide

/-- A seam fork's output face never carries a closed framed label. -/
theorem seamFork_output_ne (j'' : Fin 4) (p : Bool) {j : Fin 4} {ℓ : String} (hℓ : Closed ℓ) :
    seamFork j'' p (outputDir j'') ≠ some (label j ℓ) := by
  rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output, seamLabel_eq]
  intro h
  exact label_ne_of_closed (by decide) hℓ (lastChar_seamSpell _ p) (Option.some.inj h).symm

/-- **The installed tile presents the framed label on the turned face** (a closed label is never
on the replaced output face of an old fork). -/
theorem inst_face (j : Fin 4) (u : PhysicalTile 3 String) (e0 : Direction 3) (ℓ : String)
    (hℓ : Closed ℓ) (hu : u e0 = some ℓ) :
    seamRepairAll (tile j u) (turn j e0) = some (label j ℓ) := by
  by_cases hdel : Delete6 (tile j u)
  · obtain ⟨j'', p, -, hold⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdel
    rw [hold, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
    by_cases hout : turn j e0 = outputDir j''
    · exfalso
      have h1 : tile j u (turn j e0) = some (label j ℓ) := by
        rw [tile_turn, hu]
        rfl
      rw [hout, hold, oldFork_output] at h1
      exact label_ne_of_closed_zero hℓ (lastChar_sideZero p) (Option.some.inj h1).symm
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output _ _ _ hout, ← hold,
        tile_turn, hu]
      rfl
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _ hdel, tile_turn,
      hu]
    rfl

/-- **A framed source tile presents a framed class label only in its own frame.** -/
theorem framed_frame_eq {F0 : Tile.Construction.Family.Family String} {j' : Fin 4}
    {y : PhysicalTile 3 String}
    (hy : y ∈ F0.stock) {Cls : String → Prop} (hCls : ∀ a b, Cls a → Cls (a ++ b))
    (hcls : ClassShaped F0 Cls) {j : Fin 4} {ℓ : String} (hℓ : Shaped ℓ) (hℓc : Cls ℓ)
    {d : Direction 3} (h : tile j' y d = some (label j ℓ)) : j' = j := by
  by_contra hjj
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  by_cases hj' : j' = 0
  · subst hj'
    rw [Tile.Construction.Frames.Frozen.label_zero] at hml
    have hj : j ≠ 0 := fun h0 => hjj h0.symm
    have hcm : Cls m := by
      rw [hml]
      exact hCls _ _ hℓc
    exact hcls y hy _ m hm hcm j hj ℓ hml
  · by_cases hj : j = 0
    · subst hj
      rw [Tile.Construction.Frames.Frozen.label_zero] at hml
      have h1 : lastChar ℓ = some (digit j') := by rw [← hml, lastChar_label hj']
      exact hℓ.ne_digit hj' h1
    · have h1 : some (digit j') = some (digit j) := by
        rw [← lastChar_label hj', ← lastChar_label hj, hml]
      exact hjj (digit_injective hj' hj (Option.some.inj h1))

/-- **Receivers in a frozen-frame family at a framed closed class label come from the same frame
and the frame-zero face.** -/
theorem framed_recv {F0 : Tile.Construction.Family.Family String} {j' : Fin 4}
    {y : PhysicalTile 3 String}
    (hy : y ∈ F0.stock) {Cls : String → Prop} (hCls : ∀ a b, Cls a → Cls (a ++ b))
    (hcls : ClassShaped F0 Cls) {j : Fin 4} {ℓ : String} (hℓ : Closed ℓ) (hℓc : Cls ℓ)
    {d0 : Direction 3} (h : tile j' y (turn j d0) = some (label j ℓ)) :
    j' = j ∧ y d0 = some ℓ := by
  have hjj := framed_frame_eq hy hCls hcls (Or.inl hℓ) hℓc h
  subst hjj
  refine ⟨rfl, ?_⟩
  rw [tile_turn] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  rw [hm, Tile.Construction.Frames.Frozen.label_injective j' hml]

/-- **The installed fibre of a frozen-frame family at a framed closed class label.**  In the
frame of the label it is the installation image of the frame-zero fibre; in every other frame it
is empty.  `hk` identifies the v7g family `F` as the frame-`j'` image of the frame-zero family
`F0`; `hcls` says the class labels of `F0` are unframed; `hside` that the side-zero
reset-terminal tag of the old forks is in the class (it is read on the output face of a seam
fork of another frame). -/
theorem recv_frame (F0 F : Tile.Construction.Family.Family String) (j' : Fin 4)
    (hk : F.stock = F0.stock.image (tile j'))
    (Cls : String → Prop) (hCls : ∀ a b, Cls a → Cls (a ++ b)) (hcls : ClassShaped F0 Cls)
    (hside : ∀ p, Cls (sideZeroLabel p))
    (j : Fin 4) (ℓ : String) (hℓ : Closed ℓ) (hℓc : Cls ℓ) (d0 : Direction 3) :
    Recv F (turn j d0) (label j ℓ) =
      if j' = j then (F0.fibre d0 (some ℓ)).image (fun y => seamRepairAll (tile j y)) else ∅ := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxs, hxd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hx
    rcases mem_installed_cases hxs with ⟨hold, hnd⟩ | ⟨j'', p, -, rfl, hold⟩
    · rw [hk] at hold
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hold
      obtain ⟨rfl, hyd⟩ := framed_recv hy hCls hcls hℓ hℓc hxd
      rw [if_pos rfl]
      refine Finset.mem_image.mpr ⟨y, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy, hyd⟩, ?_⟩
      exact Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _ hnd
    · rw [hk] at hold
      obtain ⟨y0, hy0, hy0e⟩ := Finset.mem_image.mp hold
      -- the old fork of frame `j''` is the frame-`j'` image of `y0`: so `j' = j''`
      have hfr : j' = j'' := by
        have hout : tile j' y0 (turn j'' Tile.Construction.Race.Race55Source.yp) =
            some (label j'' (sideZeroLabel p)) := by
          rw [hy0e]
          exact oldFork_output j'' p
        exact framed_frame_eq hy0 hCls hcls (Or.inr (lastChar_sideZero p)) (hside p) hout
      subst hfr
      by_cases hout : turn j d0 = outputDir j'
      · rw [hout] at hxd
        exact absurd hxd (seamFork_output_ne j' p hℓ)
      · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output _ _ _ hout, ← hy0e]
          at hxd
        obtain ⟨rfl, hyd⟩ := framed_recv hy0 hCls hcls hℓ hℓc hxd
        rw [if_pos rfl]
        refine Finset.mem_image.mpr ⟨y0, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hy0, hyd⟩,
            ?_⟩
        rw [hy0e, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
  · intro hx
    by_cases hjj : j' = j
    · subst hjj
      rw [if_pos rfl] at hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy, hyd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
      refine Tile.Construction.Family.Family.mem_fibre.mpr ⟨?_, inst_face j' y d0 ℓ hℓ hyd⟩
      refine (mem_installed_iff F _).mpr ⟨tile j' y, ?_, rfl⟩
      rw [hk]
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · rw [if_neg hjj] at hx
      exact absurd hx (Finset.notMem_empty _)

/-- **Every label of the structural Q6E source is unframed** (closed or side-zero tagged,
`Tile.Construction.Prefix.EvenSourceLabels.base_closed`). -/
theorem classShaped_q6e (Cls : String → Prop) :
    ClassShaped Tile.Construction.Prefix.Lo3PrefixEven.sourceBase Cls :=
  fun y hy d m hm _ =>
      unframed_of_closed_or_side (Tile.Construction.Prefix.EvenSourceLabels.base_closed y hy d m hm)

end Tile.Construction.FrameZero.ProbeTailOwnFibre



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnClass
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre (sideZeroLabel)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

/-- **Every face label of the repaired PROBE station family is in the class.** -/
theorem station_headIn (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : P5Cls ℓ := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change Tile.Construction.FrameZero.Probe.repair
    (physicalSpell (Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i)) d = some ℓ at h
  generalize Tile.Construction.Prefix.ProbeFamily.stationFamily.gen i = a at h
  rcases Tile.Construction.Prefix.PrefixeTypedProbe.repair_face _ _ _ h with h' | ⟨ℓ0, h', rfl⟩
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact probe_headIn l
  · obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact (probe_headIn l).append _

/-- **Every face label of the retained PROBE reset family is in the class.** -/
theorem reset_headIn (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock) (d : Direction 3) (ℓ : String)
    (h : t d = some ℓ) : P5Cls ℓ := by
  obtain ⟨r, -, rfl⟩ := (Tile.Construction.FrameZero.Probe.mem_reset_stock t).mp ht
  change (Tile.Construction.Prefix.ProbeResetLN.typedFaces r d).map
      Tile.Construction.Prefix.ProbeResetLN.spell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact reset_port_headIn p

end Tile.Construction.FrameZero.ProbeTailOwnClass



end

-- source: Tile.Construction.FrameZero.ProbeTailOwnBase
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnBase

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnFibre (ClassShaped)

/-- The PROBE heads are the grammar heads: the one comparison of the literal list with its
grammar. -/
theorem HProbe_toList : HProbe.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.HProbeL := by
  decide +kernel

/-- The character lists of the class heads are `HP5c`. -/
theorem HP5c_eq : HP5.map String.toList = HP5c := by
  rw [HP5, List.map_append, HProbe_toList, HP5c]

/-- The character list of a class head is in `HP5c`. -/
theorem mem_HP5c {s : String} (hs : s ∈ HP5) : s.toList ∈ HP5c := by
  rw [← HP5c_eq]
  exact List.mem_map.mpr ⟨s, hs, rfl⟩

section Q6SER

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

end Q6SER

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

section WorkingReset

open Tile.Construction.Prefix.WorkingReset

end WorkingReset

section Even

open Tile.Construction.Prefix.EvenStation

end Even

end Tile.Construction.FrameZero.ProbeTailOwnBase



end

-- source: Tile.Construction.Labels.LabelOwnershipR1Gates
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1Gates

open Tile.ATAM Tile.Geometry

/-- Source-key faces contain only the RET input and the frame-selected BF wire. -/
theorem source_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.sourceKey j e = some l) :
    l = "c43-r1-RET:ret[D,gate]" ∨ l = Tile.Construction.Frames.FrozenBgate.bfLaunch j := by
  unfold Tile.Construction.Frames.FrozenBgate.sourceKey Tile.Construction.Family.FamiliesSmall.mk
      at h
  split_ifs at h <;> simp_all

/-- Physical rotation preserves the source grammar while adding its frame suffix. -/
theorem frameKey_sound (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Frames.FrozenBgate.frameKey j e = some l) : allows j e l := by
  change (Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e)).map
      (Tile.Construction.Frames.Frozen.label j) = some l at h
  cases hs : Tile.Construction.Frames.FrozenBgate.sourceKey j
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm
        e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    rcases source_sound j _ s hs with rfl | rfl
    · exact Or.inl hl.symm
    · exact Or.inr hl.symm

/-- Soundness for every frame of the source-shaped BGATE constructor. -/
theorem sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgate.sourceKey j := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change Tile.Construction.Frames.Frozen.tile j i.val e = some l at h
  rw [hi] at h
  exact frameKey_sound j e l h

/-- The frame-zero catalog branch obeys the same two-production grammar. -/
theorem zero_sound : Tile.Construction.Family.FamiliesSmall.bgateFamily.FaceLabelsIn
    (allows 0) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Family.FamiliesSmall.bgateKey := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  have hs := source_sound 0 e l h
  simpa [allows] using hs

/-- All sixteen side/outer-frame gate instances share one source proof. -/
theorem side_sound (side outer : Fin 4) :
    (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
        (sideAllows side outer) := by
  intro i e l h
  have hi : i.val = Tile.Construction.Frames.FrozenBgateSides.key side outer := by
    simpa only [List.mem_toFinset, List.mem_singleton] using i.property
  change i.val e = some l at h
  rw [hi] at h
  unfold Tile.Construction.Frames.FrozenBgateSides.key at h
  by_cases he : e = Tile.Construction.Frames.FrozenBgateSides.inputDir side outer
  · exact Or.inl ⟨he, (Option.some.inj (by simpa [he] using h)).symm⟩
  · exact Or.inr ⟨he, frameKey_sound _ e l (by simpa [he] using h)⟩

/-- The installed BGATE entry uses the literal source at zero and the framed
source elsewhere; both obey the same parameterized grammar. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgate j)).FaceLabelsIn (allows j) := by
  change (if j.val = 0 then Tile.Construction.Family.FamiliesSmall.bgateFamily
    else Tile.Construction.Frames.FrozenBgate.family j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    simpa using zero_sound
  · rw [if_neg hj]
    exact sound j

/-- The installed side-gate entries are exactly the source-shaped constructors. -/
theorem installed_side_sound (side outer : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.bgateSide side outer)).FaceLabelsIn
      (sideAllows side outer) := by
  change (Tile.Construction.Frames.FrozenBgateSides.family side outer).FaceLabelsIn
      (sideAllows side outer)
  exact side_sound side outer

end Tile.Construction.Labels.LabelOwnershipR1Gates



end

-- source: Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch

open Tile.ATAM Tile.Geometry

/-- Each canonical physical splice index has a source role, so its occupied
faces satisfy the constructor grammar even after physical deduplication. -/
theorem source_sound :
    Tile.Construction.Prefix.Stitch.family.FaceLabelsIn sourceAllows := by
  intro i e l h
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Stitch.recipe.gen_surjective i
  change Tile.Construction.Prefix.Stitch.recipe.gen i e = some l at h
  rw [← hr] at h
  cases r with
  | workingReset p k => exact Or.inl ⟨p, k, h⟩
  | resetFork b => exact Or.inr (Or.inl ⟨b, h⟩)
  | periodicReturn r => exact Or.inr (Or.inr (Or.inl ⟨r, h⟩))
  | capReentry => exact Or.inr (Or.inr (Or.inr h))

/-- All source-generated frame images satisfy the rotated constructor grammar. -/
theorem frame_sound (j : Fin 4) :
    (Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Prefix.Stitch.family.gen i) e =
      some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Prefix.Stitch.family.gen i
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          j.val)).symm e) with
  | none => simp [hs] at h
  | some s =>
    have hl : Tile.Construction.Frames.Frozen.label j s = l := by simpa [hs] using h
    exact ⟨s, source_sound i _ s hs, hl.symm⟩

/-- The installed family uses the direct structural source at frame zero and
its physical frame images at frames one through three. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6eStitch j)).FaceLabelsIn
        (allows j) := by
  change (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
    else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).FaceLabelsIn (allows j)
  by_cases hj : j.val = 0
  · have hj0 : j = 0 := Fin.ext hj
    subst j
    intro i e l h
    have h0 := frame_sound (0 : Fin 4) i e l
    apply h0
    simpa [Tile.Construction.Frames.FrozenFamilies.frame,
        Tile.Construction.Frames.FrozenFamilies.source,
      Tile.Construction.Frames.Frozen.family_gen_zero] using h
  · simpa [hj] using frame_sound j

end Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch



end

-- source: Tile.Construction.Passes.Delay.DepositRepairLabels
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairLabels

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.SpellingFields

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] oldStock oldStrings oldLengths M

theorem old_face_mem (t : PhysicalTile 3 String) (ht : t ∈ oldStock)
    (e : Direction 3) (g : String) (hg : t e = some g) : g ∈ oldStrings := by
  rw [oldStrings]
  apply Finset.mem_biUnion.mpr
  refine ⟨t,ht,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,?_⟩⟩
  simp [hg]

theorem old_length_le (g : String) (hg : g ∈ oldStrings) : g.length ≤ M := by
  rw [M]
  apply Finset.le_sup (f := id)
  rw [oldLengths]
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g,hg,rfl⟩)

theorem freshBase_length (a : Fields) : M+1 ≤ (freshBase a).length := by
  simp only [freshBase,bangs,String.length_append,String.length_ofList,List.length_replicate]
  omega

theorem freshRendered_length (a : Fields) (j : Fin 4) :
    M+1 ≤ (freshRendered a j).length := by
  have h := freshBase_length a
  unfold freshRendered Tile.Construction.Family.F0DelayTagged.render
  split_ifs <;> simp only [String.length_append] <;> omega

/-- Freshness holds against every face label after all old renderers. -/
theorem freshRendered_ne_old (a : Fields) (j : Fin 4) (g : String)
    (hg : g ∈ oldStrings) : freshRendered a j ≠ g := by
  intro he
  have hnew := freshRendered_length a j
  have hold := old_length_le g hg
  rw [he] at hnew
  omega

theorem freshRendered_ne_old_face (a : Fields) (j : Fin 4)
    (t : PhysicalTile 3 String) (ht : t ∈ oldStock) (e : Direction 3)
    (g : String) (hg : t e = some g) : freshRendered a j ≠ g :=
  freshRendered_ne_old a j g (old_face_mem t ht e g hg)

theorem boundary_gate (μ : Mode) (p : Parity) (j : Fin 4) :
    boundaryRendered (.gate μ p) j =
      Tile.Construction.Family.F0DelayTagged.render (Tile.Construction.Family.F0DelayTagged.gateBase
          μ p, (1 : Fin 4)+j) := rfl

end Tile.Construction.Passes.Delay.DepositRepairLabels



end

-- source: Tile.Construction.Passes.Delay.DepositRepairStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward polyline axisSegment)

open Tile.Construction.Passes.Delay.PrefixGeometry (polyline_cleanCorners)

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N

attribute [local irreducible] starInventory

theorem not_cover_of_three {α : Type} (t : PhysicalTile 3 α)
    (h3 : ThreePorts t) : ¬ PortCover t := by
  rintro ⟨u,v,h⟩
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h3
  rcases h a ha with hau | hav <;>
    rcases h b hb with hbu | hbv <;>
    rcases h c hc with hcu | hcv <;> simp_all

theorem map_ne_none {α β : Type} (f : α → β) (o : Option α) :
    o.map f ≠ none ↔ o ≠ none := by cases o <;> simp

theorem three_lift {α β : Type} (f : α → β) (t : PhysicalTile 3 α)
    (h : ThreePorts t) : ThreePorts (GlueLift.liftTile f t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  exact ⟨a,b,c,hab,hac,hbc,(map_ne_none f _).mpr ha,
    (map_ne_none f _).mpr hb,(map_ne_none f _).mpr hc⟩

theorem three_image {α β : Type} (f : α → β) (π : Equiv.Perm (Direction 3))
    (t : PhysicalTile 3 α) (h : ThreePorts t) :
    ThreePorts (fun d => (t (π.symm d)).map f) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  refine ⟨π a,π b,π c,fun h => hab (π.injective h),
    fun h => hac (π.injective h),fun h => hbc (π.injective h),?_,?_,?_⟩
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using ha
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hb
  · simpa only [Equiv.symm_apply_apply,map_ne_none] using hc

/-- The three source fork ports are distinct for every symbolic parity. -/
theorem nativeFork_three (p : Bool) : ThreePorts (Tile.Construction.Race.Race55Source.nativeTile
    (.fork p)) := by
  refine ⟨Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [Tile.Construction.Race.Race55Source.nativeTile,
      Tile.Construction.Race.Race55Source.xm,Tile.Construction.Race.Race55Source.yp,
      Tile.Construction.Race.Race55Source.zp]

theorem sideZeroFork_three (t : PhysicalTile 3 String) (h : ThreePorts t) :
    ThreePorts (Tile.Construction.Prefix.InventoryRepair.sideZeroFork t) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  have hs (d : Direction 3) : Tile.Construction.Prefix.InventoryRepair.sideZeroFork t d ≠ none ↔
      t d ≠ none := by
    by_cases hd : d = yp <;> simp [Tile.Construction.Prefix.InventoryRepair.sideZeroFork,hd,
        map_ne_none]
  exact ⟨a,b,c,hab,hac,hbc,(hs a).mpr ha,(hs b).mpr hb,(hs c).mpr hc⟩

/-- All actual P5-deleted fork functions retain three ports after framing. -/
theorem oldFork_three (j : Fin 4) (p : Bool) :
    ThreePorts (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p) := by
  apply three_image
  apply sideZeroFork_three
  apply three_lift
  exact nativeFork_three p

end Tile.Construction.Passes.Delay.DepositRepairStock



end

-- source: Tile.Construction.Passes.Delay.DepositBoundaryEncoding
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositBoundaryEncoding

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.SpellingFields

open Tile.Construction.Passes.Delay.WestSpelling

theorem boundary_reset (μ : Mode) (p : Parity) (t : ResetToken) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.resetStart μ p t) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p t,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

theorem boundary_tail (μ : Mode) (p : Parity) (k : DKey) (j : Fin 4) :
    Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered (.route μ p k .tailFork) j =
      Tile.Construction.Family.F0DelayTagged.render
          (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork,j) := by
  simp [Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered,
      Tile.Construction.Family.F0DelayTagged.taggedSpell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Tile.Construction.Passes.Delay.Spelling.spell]

end Tile.Construction.Passes.Delay.DepositBoundaryEncoding



end

-- source: Tile.Construction.Probe.TailOwnPlatform
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailOwnPlatform

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zp)

open Tile.Construction.FrameZero.ApexSeamRepair (seamRepairAll)

open Tile.Construction.Frames.Frozen (label tile)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnFibre

open Tile.Construction.FrameZero.ProbeTailOwnClass

open Tile.Construction.FrameZero.ProbeTailOwnBase

theorem q6e_stock (j' : Fin 4) :
    (Inv.family (.q6e j')).stock = Tile.Construction.Prefix.Lo3PrefixEven.sourceBase.stock.image
        (tile j') := by
  change
      (Tile.Construction.Frames.Frozen.family j'
      Tile.Construction.Prefix.Lo3PrefixEven.sourceBase).stock = _
  exact Tile.Construction.Frames.Frozen.stock_family _ _

end Tile.Construction.Probe.TailOwnPlatform



end

-- source: Tile.Construction.Seed.ForeignLabelCensus
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

/-- `rlab` always renders in the restart namespace: it is `lab` applied to
`"c43-r1-" ++ family`, so its value is literally `"c43-r1-"` followed by the
rest of the render, for every family name and argument list. -/
theorem rlab_prefix (fam : String) (args : List String) :
    Tile.Construction.Labels.SourceSpell.rlab fam args =
      "c43-r1-" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
  simp only [Tile.Construction.Labels.SourceSpell.rlab, Tile.Construction.Labels.SourceSpell.lab,
      String.append_assoc]

/-- `Tile.Construction.Labels.SourceSpell.pfx driver` applied to a value that already carries the
restart root renders `"c43-r1-" ++ driver ++ ":"` followed by that value's own
tail, read off the literal 7-character length of `"c43-r1-"`. -/
theorem pfx_of_append (driver tail : String) :
    Tile.Construction.Labels.SourceSpell.pfx driver ("c43-r1-" ++ tail) = "c43-r1-" ++ driver ++
        ":" ++ tail := by
  have hstarts : ("c43-r1-" ++ tail).startsWith "c43-r1-" = true := by
    simp [String.startsWith_string_iff]
  unfold Tile.Construction.Labels.SourceSpell.pfx
  rw [if_pos hstarts, String.toList_append]
  have h7 : ("c43-r1-" : String).toList.length = 7 := by decide
  rw [List.drop_left' h7, String.ofList_toList]

/-- Every frame-zero CDPRIME face spells `"c43-r1-RET:" ++ rest` for some
`rest`: `Tile.Construction.Labels.SourceSpell.pfx "RET" base` strips `base`'s own `"c43-r1-"` and
replaces it, and every CDPRIME base (a `walker.chain`/`rlab` render) carries
that root. -/
theorem cdprime_base_prefix (p : Tile.Construction.Labels.CDprime.Port) :
    ∃ rest, Tile.Construction.Labels.CDprimeSourceSpell.spell p = "c43-r1-RET:" ++ rest := by
  have hconv : ∀ rest : String, "c43-r1-" ++ "RET" ++ ":" ++ rest = "c43-r1-RET:" ++ rest := by
    intro rest; congr 1
  have hmain : ∀ (fam : String) (args : List String),
      Tile.Construction.Labels.SourceSpell.pfx "RET" (Tile.Construction.Labels.SourceSpell.rlab fam
          args) =
        "c43-r1-RET:" ++ (fam ++ ("[" ++ (String.intercalate "," args ++ "]"))) := by
    intro fam args
    rw [rlab_prefix, pfx_of_append, hconv]
  cases p with
  | konn => exact ⟨_, hmain "ret" ["konn"]⟩
  | cEdge i => exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.c.tupleText,
      toString i.val]⟩
  | dEntry => exact ⟨_, hmain "ret" ["D", "entry"]⟩
  | dCont => exact ⟨_, hmain "ret" ["D", "cont"]⟩
  | dStop => exact ⟨_, hmain "ret" ["D", "stop"]⟩
  | contEdge i =>
      exact ⟨_, hmain "ret" [Tile.Construction.Labels.SourceSpell.ChainFamily.dcont.tupleText,
      toString i.val]⟩
  | dGate => exact ⟨_, hmain "ret" ["D", "gate"]⟩

theorem fup_labelName_prefix (side : Fin 4) (k : Fin 7888) :
    ∃ rest, Tile.Construction.Passes.Fup.String.labelName side k = "c43-r1-F" ++ rest := by
  have hFUP : "c43-r1-FUP" = "c43-r1-F" ++ "UP" := by decide
  have hFAN : "c43-r1-FAN" = "c43-r1-F" ++ "AN" := by decide
  unfold Tile.Construction.Passes.Fup.String.labelName
  split_ifs
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[e,e:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanEven Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"AN" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      "north[north17[base,lo[o,o:kFAN" ++
      Tile.Construction.Passes.Fup.String.sideText side ++ ".14,3]]]", ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fanOdd Tile.Construction.Passes.Fup.String.fanPrefix
    rw [hFAN]; simp only [String.append_assoc]
  · refine ⟨"UP" ++ Tile.Construction.Passes.Fup.String.sideText side ++ ":" ++
      Tile.Construction.Passes.Fup.G4Spell.tailG k, ?_⟩
    unfold Tile.Construction.Passes.Fup.String.fupPrefix
    rw [hFUP]; simp only [String.append_assoc]

open Tile.Construction.Return.Source

open Tile.Construction.Return.BodyGrammar (Body Digit digitsText)

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte)

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Passes.Delay.DepositPrefixForeign
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Passes.Delay.Control

theorem PrefixHead.append {l : String} (h : PrefixHead l) (x : String) :
    PrefixHead (l ++ x) := by
  obtain ⟨pc,hp,hl⟩ := h
  refine ⟨pc,hp,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem Head.of_prefix {l : String} (h : PrefixHead l) : Head l := Or.inl h

theorem head_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : SepC pc) : PrefixHead p := by
  subst hp
  exact ⟨pc, hs, by simpa only [String.toList_ofList] using (List.prefix_refl pc)⟩

/-- The actual physical frame marker is distinct from a DELAY key suffix. -/
theorem probeTail_frame_prefix (p : Bool) : PrefixHead (probeTail p ++ "@F") := by
  cases p <;> dsimp only [probeTail, Tile.Construction.Prefix.ProbeResetLN.spell,
    Tile.Construction.Prefix.ProbeReader.paritySpell] <;> ((
                                                              (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                 ← String.append_assoc, String.reduceAppend]
                                                               repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                   exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                       (by decide +kernel))) | apply PrefixHead.append))))

/-- A physical frame preserves the grammar, including its exceptional
unkeyed tail constructor in frame zero. -/
theorem Head.frame {l : String} (h : Head l) (j : Fin 4) :
    Head (Tile.Construction.Frames.Frozen.label j l) := by
  rcases h with h | ⟨p,rfl⟩
  · exact Or.inl (h.append _)
  · unfold Tile.Construction.Frames.Frozen.label Tile.Construction.Frames.Frozen.suffix
    split_ifs
    · rw [String.append_empty]
      change PrefixHead (probeTail p) ∨ ∃ p_1 : Bool, probeTail p = probeTail p_1
      exact Or.inr ⟨p,rfl⟩
    · apply Head.of_prefix
      simpa only [← String.append_assoc] using (probeTail_frame_prefix p).append (toString j.val)

theorem faceHead_of_stock {F : Tile.Construction.Family.Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Head l) :
    FaceHead F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

/-- Q6 north LO states begin with Q6SER, including both parities. -/
theorem q6_north_head (port : Tile.Construction.Prefix.PrefixStructuralReader.NorthPort) :
    Head (Tile.Construction.Prefix.Spelling.northPortSpell port) := by
  cases port with
  | lo p s n =>
    obtain ⟨r, hr⟩ := Tile.Construction.Prefix.EvenSourceLabels.q6ser_name_stem s
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase,
      Tile.Construction.Prefix.Spelling.stateSpell, Tile.Construction.Prefix.Spelling.paritySpell]
    cases p <;> simp only [hr, Bool.false_eq_true, ↓reduceIte,
      ← String.append_assoc, String.reduceAppend] <;> ((
                                                          (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                             ← String.append_assoc, String.reduceAppend]
                                                                           repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                               exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                   (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ =>
    dsimp only [Tile.Construction.Prefix.Spelling.northPortSpell,
        Tile.Construction.Prefix.Spelling.northBase]
    all_goals ((
                  (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                     ← String.append_assoc, String.reduceAppend]
                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                           (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The complete Q6 typed spelling grammar, before framing. -/
theorem q6_label_head (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Head (Tile.Construction.Prefix.Spelling.labelSpell l) := by
  cases l with
  | north port => exact q6_north_head port
  | guide a b port =>
    cases port <;> dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
      Tile.Construction.Prefix.Spelling.guidePortSpell] <;> ((
                                                                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                   ← String.append_assoc, String.reduceAppend]
                                                                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                         (by decide +kernel))) | apply PrefixHead.append)))))))
  | resetStart p key =>
    cases p <;> cases key <;>
      dsimp only [Tile.Construction.Prefix.Spelling.labelSpell,
          Tile.Construction.Prefix.Spelling.paritySpell,
        Tile.Construction.Prefix.Spelling.resetKeySpell] <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
        String.reduceAppend] <;> ((
                                     (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                        ← String.append_assoc, String.reduceAppend]
                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                              (by decide +kernel))) | apply PrefixHead.append)))))))
  | _ => dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]; ((
                                                                        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                           ← String.append_assoc, String.reduceAppend]
                                                                                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                                                                                 (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The even spelling's two overrides retain their private Q6SER prefix. -/
theorem even_label_head (l : Tile.Construction.Prefix.PrefixStructuralReader.Label) :
    Head (Tile.Construction.Prefix.EvenStation.evenSpell l) := by
  cases l
  case backwriteIn =>
    dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
        Tile.Construction.Prefix.EvenStation.backwriteIn]
    ((
        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  case backwriteResume =>
    dsimp only [Tile.Construction.Prefix.EvenStation.evenSpell,
        Tile.Construction.Prefix.EvenStation.backwriteResume]
    ((
        (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                        (try simp only [Bool.false_eq_true, ↓reduceIte,
                           ← String.append_assoc, String.reduceAppend]
                         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                 (by decide +kernel))) | apply PrefixHead.append)))))))
  all_goals exact q6_label_head _

/-- Every nonblank face of a spelled typed tile has the grammar, regardless
of the tile geometry and source-state parameters. -/
theorem even_tile_head (t : PhysicalTile 3 Tile.Construction.Prefix.PrefixStructuralReader.Label)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.EvenStation.spellTile t e = some l) : Head l := by
  obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h
  exact even_label_head a

/-- BACKWRITE paths are handled by their three port constructors, without
unfolding the finite path or inspecting any geometric index. -/
theorem detour_head (i : Fin Tile.Construction.Prefix.EvenStation.detour.length)
    (e : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some l) : Head l := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  beta_reduce at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst h
  all_goals dsimp only [Tile.Construction.Prefix.EvenStation.backwriteIn,
    Tile.Construction.Prefix.EvenStation.backwriteEdge,
        Tile.Construction.Prefix.EvenStation.backwriteResume]
  all_goals ((
                (apply Head.of_prefix; (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                (try simp only [Bool.false_eq_true, ↓reduceIte,
                                   ← String.append_assoc, String.reduceAppend]
                                 repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                     exact Tile.Construction.Passes.Delay.DepositPrefixForeign.head_of _ _ String.ofList_toList.symm
                                                         (by decide +kernel))) | apply PrefixHead.append)))))))

/-- The two spelled typed blocks and the inserted BACKWRITE path exhaust
an actual even station piece. -/
theorem even_station_piece_head (s : Tile.Construction.Prefix.State.State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q,t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (e : Direction 3) (l : String) (h : t e = some l) : Head l := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0,t0⟩,_,he⟩ := List.mem_map.mp hm
    cases he
    exact even_tile_head t0 e l h
  · split_ifs at hm
    · obtain ⟨i,_,he⟩ := List.mem_map.mp hm
      cases he
      exact detour_head i e l h
    · simp at hm
  · obtain ⟨⟨q0,t0⟩,_,he⟩ := List.mem_map.mp hm
    cases he
    exact even_tile_head t0 e l h

/-- The physical quotient retains a source station-piece witness. -/
theorem even_station_head : FaceHead Tile.Construction.Prefix.EvenStation.family := by
  apply faceHead_of_stock
  intro t ht e l h
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i,rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact even_station_piece_head i.1.1 i.1.2 cell.1 cell.2 hm e l h

theorem QueryStem.append {l : String} (h : QueryStem l) (x : String) :
    QueryStem (l ++ x) := by
  obtain ⟨q,hq,hl⟩ := h
  refine ⟨q,hq,hl.trans ?_⟩
  rw [String.toList_append]
  exact List.prefix_append _ _

theorem query_of (p : String) (pc : List Char) (hp : p = String.ofList pc)
    (hs : QueryC pc) : QueryStem p := by
  subst hp
  simpa only [QueryStem,String.toList_ofList] using hs

/-- Every live-key reset spelling has its DELAY key prefix. -/
theorem live_reset_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.live k)) := by
  cases p <;> cases k <;>
    dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
      Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;>
    ((
        (try simp only [Bool.false_eq_true, ↓reduceIte,
           ← String.append_assoc, String.reduceAppend]
         repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                             exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                 (by decide +kernel))) | apply QueryStem.append))))

/-- The explicit fallback marker has a short fixed query prefix. The
literal check concerns that prefix only, before its remaining suffix. -/
theorem invalid_reset_query (μ : Mode) (p : Parity) :
    QueryStem ("c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
      "," ++ "INVALID-DORMANT-STATE" ++ "]~" ++
      Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ) := by
  cases p with
  | even =>
    have h : QueryStem "c43-r1-reset-start[e,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)
  | odd =>
    have h : QueryStem "c43-r1-reset-start[o,I" :=
      query_of _ (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'I']) rfl (by decide)
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell, ← String.append_assoc,
      String.reduceAppend] using
      (h.append "NVALID-DORMANT-STATE]~").append
          (Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ)

/-- Raw dormant tokens either carry the dormant spelling or the explicit
invalid marker, both separated from Q6SER/PROBE reset keys. -/
theorem dormant_reset_query (μ : Mode) (p : Parity) (s : DState) :
    QueryStem (Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell μ p (.dormant s)) := by
  have htoken : Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell (.dormant s) =
      (match Tile.Construction.Passes.Delay.StateView.view s with
       | .output phase first held false =>
           if held then "DLYdormantFZ"
           else "DLYdormant" ++ toString phase.val ++ (if first then "F" else "")
       | _ => "INVALID-DORMANT-STATE") := rfl
  cases hv : Tile.Construction.Passes.Delay.StateView.view s with
  | idle ph =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    exact invalid_reset_query μ p
  | output ph first held seen =>
    simp only [hv] at htoken
    unfold Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [htoken]
    cases seen with
    | false =>
      cases p <;> cases held <;>
        dsimp only [Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                                        ← String.append_assoc, String.reduceAppend]
                                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                                              (by decide +kernel))) | apply QueryStem.append))))
    | true => exact invalid_reset_query μ p

/-- Arbitrary key fields do not alter the reset-tail prefix. -/
theorem tail_query (μ : Mode) (p : Parity) (k : DKey) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p k .tailFork) := by
  cases p <;> cases k <;> dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
    Tile.Construction.Passes.Delay.Spelling.routePortSpell,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
    Tile.Construction.Passes.Delay.WestSpelling.keySpell] <;> ((
                                                                  (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                     ← String.append_assoc, String.reduceAppend]
                                                                   repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                       exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                           (by decide +kernel))) | apply QueryStem.append))))

/-- Arbitrary phase and edge indices do not alter the excursion prefix. -/
theorem excursion_query (μ : Mode) (p : Parity) (ph : Nat)
    (bit first final : Bool) (n : Nat) :
    QueryStem (Tile.Construction.Passes.Delay.Spelling.routeSpell μ p (.deposit ph bit first final)
      (.excursionEdge n)) := by
  dsimp only [Tile.Construction.Passes.Delay.Spelling.routeSpell,
      Tile.Construction.Passes.Delay.Spelling.routePortSpell]
  ((
      (try simp only [Bool.false_eq_true, ↓reduceIte,
         ← String.append_assoc, String.reduceAppend]
       repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                           exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                               (by decide +kernel))) | apply QueryStem.append))))

/-- Each gate spells the TRAVEL header state, rather than a Q6SER/PROBE state. -/
theorem gate_query (μ : Mode) (p : Parity) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.gateBase μ p) := by
  cases p <;> dsimp only [Tile.Construction.Family.F0DelayTagged.gateBase,
    Tile.Construction.Passes.Delay.WestSpelling.paritySpell] <;> ((
                                                                     (try simp only [Bool.false_eq_true, ↓reduceIte,
                                                                        ← String.append_assoc, String.reduceAppend]
                                                                      repeat (first | (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Delay Tile.Construction.Passes.Delay.DepositPrefixForeign Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Passes.Delay.Control in (
                                                                                          exact Tile.Construction.Passes.Delay.DepositPrefixForeign.query_of _ _ String.ofList_toList.symm
                                                                                              (by decide +kernel))) | apply QueryStem.append))))

/-- The exact physical renderer preserves the selected query prefix. -/
theorem foreign_query_rendered (μ : Mode) (p : Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    QueryStem (Tile.Construction.Family.F0DelayTagged.render (g,j)) := by
  have h : QueryStem g := by
    rcases hg with ⟨k,_,rfl⟩ | ⟨s,_,rfl⟩ | ⟨k,_,rfl⟩ |
      ⟨ph,bit,first,final,n,rfl⟩ | rfl
    · exact live_reset_query μ p k
    · exact dormant_reset_query μ p s
    · exact tail_query μ p k
    · exact excursion_query μ p ph bit first final n
    · exact gate_query μ p
  unfold Tile.Construction.Family.F0DelayTagged.render
  split_ifs
  · exact h
  · exact (h.append "@F").append _

/-- An unframed unkeyed PROBE tail is shorter than every compatible
DELAY tail prefix, and distinct from every other query class. -/
theorem probeTail_not_query (p : Bool) : ¬ QueryStem (probeTail p) := by
  cases p <;> unfold QueryStem probeTail Tile.Construction.Prefix.ProbeResetLN.spell
  all_goals dsimp only [Tile.Construction.Prefix.ProbeReader.paritySpell]
  all_goals decide

/-- Prefix incomparability, with the explicit unkeyed-tail case, excludes
physical label equality directly. -/
theorem Head.ne_query {a b : String} (ha : Head a) (hb : QueryStem b) : a ≠ b := by
  rcases ha with ⟨pc,hp,hpa⟩ | ⟨p,rfl⟩
  · obtain ⟨q,hq,hqb⟩ := hb
    intro he
    rw [he] at hpa
    rcases List.prefix_or_prefix_of_prefix hpa hqb with h | h
    · exact (hp q hq).1 h
    · exact (hp q hq).2 h
  · intro he
    exact probeTail_not_query p (he.symm ▸ hb)

end Tile.Construction.Passes.Delay.DepositPrefixForeign



end

-- source: Tile.Construction.Passes.Delay.DepositRepairInternal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem render_freshTag (a : Params) (n : Nat) (j : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render ((Tile.Construction.Family.FrameAction.standard
        String).rotLabel j (freshTag a n)) =
      Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j := by
  simp only [freshTag,Tile.Construction.Family.FrameAction.standard_rotLabel,
      Tile.Construction.Family.FrameAction.tagAdd,
    Equiv.coe_fn_mk,zero_add,Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered]

theorem serialPort_source {α : Type} (din : Direction 3) (input : α)
    (out : Option (Direction 3 × α)) (e : Direction 3) (g : α)
    (h : serialPort din input out e = some g) :
    (e = din ∧ input = g) ∨ (∃ d, out = some (d,g) ∧ e = d) := by
  unfold serialPort at h
  split_ifs at h with hin
  · exact Or.inl ⟨hin,Option.some.inj h⟩
  · cases ho : out with
    | none => simp only [ho] at h; cases h
    | some dg =>
      rcases dg with ⟨d,l⟩
      simp only [ho] at h
      split_ifs at h with hd
      · obtain rfl := Option.some.inj h
        exact Or.inr ⟨d,rfl,hd⟩

theorem frame_face_eq (j : Fin 4) (e d : Direction 3)
    (h : ((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e = d) :
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := by
  calc
    e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) :=
      (Equiv.apply_symm_apply _ e).symm
    _ = (Tile.Construction.Family.FrameAction.standard String).rotDir j d := congrArg _ h

/-- Every face follows the actual serial constructor: its initial reset,
preceding fresh edge, current fresh output, or declared old final handoff. -/
theorem newTile_face_source (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (0 < i.val ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a (i.val-1)) j) ∨
    (∃ hi : i.val+1 < (newPoints a).length,
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j (internalOut a i hi) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a i.val) j) ∨
    (∃ d l, ¬ i.val+1 < (newPoints a).length ∧
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
          some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rw [newTile,renderTile_face] at h
  obtain ⟨raw,hraw,hspell⟩ := Option.map_eq_some_iff.mp h
  change serialPort (newInputFace a i) (newInput a i) (newOutput a i)
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e) = some raw at hraw
  rcases serialPort_source _ _ _ _ _ hraw with hin | ⟨d,hout,hd⟩
  · have he := frame_face_eq j e (newInputFace a i) hin.1
    have hs : Tile.Construction.Family.F0DelayTagged.render
        ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (newInput a i)) = g := by
      rw [hin.2]
      exact hspell
    by_cases hz : i.val = 0
    · left
      refine ⟨hz,he,?_⟩
      rw [newInput,if_pos hz] at hs
      exact hs.symm
    · right; left
      refine ⟨by omega,he,?_⟩
      rw [newInput,if_neg hz,render_freshTag] at hs
      exact hs.symm
  · by_cases hi : i.val+1 < (newPoints a).length
    · rw [newOutput,dif_pos hi] at hout
      have hp := Option.some.inj hout
      have hdir := congrArg Prod.fst hp
      have hlabel := congrArg Prod.snd hp
      dsimp only [Prod.snd] at hlabel
      right; right; left
      refine ⟨hi,frame_face_eq j e (internalOut a i hi) (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j (freshTag a i.val)) =
              g := by
        rw [hlabel]
        exact hspell
      exact hs.symm.trans (render_freshTag a i.val j)
    · rw [newOutput,dif_neg hi] at hout
      obtain ⟨pair,hfinal,hpair⟩ := Option.map_eq_some_iff.mp hout
      have hdir := congrArg Prod.fst hpair
      have hlabel := congrArg Prod.snd hpair
      dsimp only [Prod.snd] at hlabel
      right; right; right
      refine ⟨pair.1,pair.2,hi,hfinal,frame_face_eq j e pair.1 (hd.trans hdir.symm),?_⟩
      have hs : Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered pair.2 j =
          g := by
        change Tile.Construction.Family.F0DelayTagged.render
          ((Tile.Construction.Family.FrameAction.standard String).rotLabel j
              (Tile.Construction.Family.F0DelayTagged.taggedSpell pair.2)) = g
        rw [hlabel]
        exact hspell
      exact hs.symm

/-- The boundary consumer needs only the two endpoint kinds or a fresh
internal label; both indexed fresh cases above retain their source frame. -/
theorem newTile_boundary_or_fresh (a : Params) (j : Fin 4) (i : Fin (newPoints a).length)
    (e : Direction 3) (g : String) (h : newTile a j i e = some g) :
    (i.val = 0 ∧ e = (Tile.Construction.Family.FrameAction.standard String).rotDir j
        (newInputFace a i) ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered
          (.resetStart a.1 a.2.1 (.live (key a))) j) ∨
    (∃ n, g = Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered (fields a n) j) ∨
    (∃ d l, Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,l) ∧
      e = (Tile.Construction.Family.FrameAction.standard String).rotDir j d ∧
      g = Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered l j) := by
  rcases newTile_face_source a j i e g h with hreset | hprev | hnext | hfinal
  · exact Or.inl hreset
  · exact Or.inr (Or.inl ⟨i.val-1,hprev.2.2⟩)
  · obtain ⟨hi,_,hg⟩ := hnext
    exact Or.inr (Or.inl ⟨i.val,hg⟩)
  · obtain ⟨d,l,_,hf,he,hg⟩ := hfinal
    exact Or.inr (Or.inr ⟨d,l,hf,he,hg⟩)

end Tile.Construction.Passes.Delay.DepositRepairInternal



end

-- source: Tile.Construction.Passes.Delay.DepositRepairFibres
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem key_live (a : Params) : (key a).live = true := by
  obtain ⟨ph,b,f,z,hk⟩ := key_deposit a
  simp only [hk,DKey.live]

end Tile.Construction.Passes.Delay.DepositRepairFibres



end

-- source: Tile.Construction.Family.ExemptWorld
section

set_option autoImplicit false

namespace Tile.Construction.Family.ExemptWorld

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.Construction.Probe.SpellFaithful3

section Local

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Local

section Native

open Tile.Construction.Platform (TileNumbering.platform TileNumbering.tileIndex)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Simulation (CanonicalTargetCode)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

variable {La : Type} [DecidableEq La]

/-- **Installed family stock**: the image of the v7g family stock under `seamRepairAll`. -/
theorem mem_installed_family_iff (k : Tile.Construction.Labels.Inventory.r5Inventory.Fam)
    (x : PhysicalTile 3 String) :
    x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock ↔
      ∃ y ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock,
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll y = x := by
  change x ∈ ((Tile.Construction.Labels.Inventory.r5Inventory.family k).map
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock ↔ _
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- **An installed family tile is a surviving v7g tile of the same family, or the seam key that
replaced an old fork of that family.** -/
theorem mem_installed_family_cases {k : Tile.Construction.Labels.Inventory.r5Inventory.Fam}
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock) :
    (x ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock ∧
        ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p ∧
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p ∈
          (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_family_iff k x).1 hx
  by_cases hd : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

open Tile.Construction.Passes.Tdn.StructJ (globSys t0Tile entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (routeSys mem_stockR)

end Native

end Tile.Construction.Family.ExemptWorld



end

-- source: Tile.Construction.Family.OwnedTdnCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedTdnCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Family.ExemptWorld (OwnedX)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG globSys t0Tile)

open Tile.Construction.Passes.Tdn.RouteJ (GR stockR routeSys)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- A property of labels on every face of an installed family tile, from the same property on
the v7g family and on the output labels of the seam keys replacing its old forks. -/
theorem installed_faces_of_old (k : Inv.Fam) (P : String → Prop)
    (hold : ∀ x ∈ (Inv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ)
    (hseam : ∀ j p, j ≠ 2 → P (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    ∀ x ∈ (InstInv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ := by
  intro x hx d ℓ hxd
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
    ⟨hx', -⟩ | ⟨j, p, hj, rfl, hold'⟩
  · exact hold x hx' d ℓ hxd
  · by_cases hd : d = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
    · subst hd
      rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at hxd
      cases hxd
      exact hseam j p hj
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p d hd] at hxd
      exact hold _ hold' d ℓ hxd

end Tile.Construction.Family.OwnedTdnCore



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- Freeness of the installed family from freeness of the v7g family and of the seam output
labels of the P5 fork replacement
(`Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old`). -/
theorem free_installed_of_old (Ns : String → Prop) (k : Inv.Fam)
    (hold : Free Ns (Inv.family k))
    (hseam : ∀ j p, j ≠ 2 → ¬ Ns (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    Free Ns (InstInv.family k) :=
  Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old k (fun ℓ => ¬ Ns ℓ) hold hseam

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

theorem StemIn.lit {P : List String} {ℓ : String} (h : ℓ ∈ P) : StemIn P ℓ :=
  ⟨ℓ, h, "", by simp⟩

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

theorem stemGrammar_of_gen {P : List String} {F : Family String}
    (h : ∀ (i : F.Index) (e : Direction 3) (l : String), F.gen i e = some l → StemIn P l) :
    StemGrammar P F := by
  intro x hx d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  exact h i d ℓ hℓ

theorem stemGrammar_of_faceLabelsIn {P : List String} {F : Family String}
    (h : F.FaceLabelsIn (fun _ ℓ => StemIn P ℓ)) : StemGrammar P F :=
  stemGrammar_of_gen h

/-- **The disjointness table entry**: a family whose stems all separate from the heads `H` is
free of the namespace `HeadIn H`.  The separation is a decidable literal fact. -/
theorem free_of_stemGrammar {H P : List String} {F : Family String} (hG : StemGrammar P F)
    (hsep : ∀ p ∈ P, Sep p H) : Free (HeadIn H) F :=
  fun x hx d ℓ hℓ => not_headIn_of_stemIn hsep (hG x hx d ℓ hℓ)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

/-- A label with a literal prefix `p ∈ P` has a stem of `P`. -/
theorem stemIn_of_prefix {p : String} {P : List String} {ℓ : String} (hp : p ∈ P)
    (h : p.toList <+: ℓ.toList) : StemIn P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

/-- A frozen frame only appends its suffix. -/
theorem stemIn_frame {P : List String} {ℓ : String} (h : StemIn P ℓ) (j : Fin 4) :
    StemIn P (Tile.Construction.Frames.Frozen.label j ℓ) :=
  h.append _

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

/-- **Installed freeness from a v7g stem grammar.** -/
theorem free_installed_of_grammar {H P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p H)
    (hseam : ∀ p ∈ seamStems, Sep p H) : Free (HeadIn H) (InstInv.family k) :=
  free_installed_of_old (HeadIn H) k (free_of_stemGrammar hG hsep)
    (fun j p _ => not_headIn_of_stemIn hseam (seam_grammar (j + 2) p))

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Family.OwnedFamOddHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

end Tile.Construction.Family.OwnedFamOddHeads



end

-- source: Tile.Construction.Family.OwnedFamGroupA
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupA

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

theorem grammar_of_gen {P : List String} {k : Fam} (h : Gen P k) :
    StemGrammar P (Inv.family k) :=
  stemGrammar_of_faceLabelsIn h

theorem gates_allows_stem (j : Fin 4) (e : Direction 3) (l : String)
    (h : Tile.Construction.Labels.LabelOwnershipR1Gates.allows j e l) : StemIn gateStems l := by
  rcases h with hl | hl
  · exact stemIn_head (Tile.Construction.Frames.Frozen.suffix j) (by rw [hl]; rfl)
  · have hl' : l = "c43-r1-BF" ++
        (toString (Tile.Construction.Frames.FrozenBgate.bfIndex j) ++
          (":north[north17[base,lo[e,e:kH.sel,3]]]" ++ Tile.Construction.Frames.Frozen.suffix
              j)) := by
      rw [hl]; simp [Tile.Construction.Frames.Frozen.label,
          Tile.Construction.Frames.FrozenBgate.bfLaunch, String.append_assoc]
    exact stemIn_tail (stemIn_head _ hl')

theorem bgate_gen (j : Fin 4) : Gen gateStems (.bgate j) := by
  intro i e l h
  exact gates_allows_stem j e l (Tile.Construction.Labels.LabelOwnershipR1Gates.installed_sound j i
      e l h)

theorem bgateSide_gen (side outer : Fin 4) : Gen gateSideStems (.bgateSide side outer) := by
  intro i e l h
  rcases Tile.Construction.Labels.LabelOwnershipR1Gates.installed_side_sound side outer i e l h with
      ⟨_, hl⟩ | ⟨_, hl⟩
  · have hl' : l = "c43-r1-ret[D,gate]#side" ++
        (toString side.val ++ Tile.Construction.Frames.Frozen.suffix outer) := by
      rw [hl]
      unfold Tile.Construction.Frames.FrozenBgateSides.inputLabel
          Tile.Construction.Frames.Frozen.label
      exact String.append_assoc ..
    exact stemIn_head _ hl'
  · exact stemIn_tail (gates_allows_stem _ e l hl)

theorem cdprime_gen (j : Fin 4) : Gen cdprimeStems (.cdprime j) := by
  intro i e l h
  change Tile.Construction.Frames.Frozen.tile j (Tile.Construction.Labels.CDprimeString.base.gen i)
      e = some l at h
  rw [Tile.Construction.Frames.Frozen.tile_apply] at h
  cases hs : Tile.Construction.Labels.CDprimeString.base.gen i
      ((FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow j.val)).symm e) with
  | none => simp [hs] at h
  | some x =>
    have hl : Tile.Construction.Frames.Frozen.label j x = l := by simpa [hs] using h
    change Tile.Construction.Labels.CDprimeSourceSpell.stringFamily.gen i _ = some x at hs
    obtain ⟨p, _, hp⟩ := Tile.Construction.Labels.CDprimeSourceSpell.stringFamily_faceLabelsIn i _ x
        hs
    obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.cdprime_base_prefix p
    have hl' : l = "c43-r1-RET:" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix j) := by
      rw [← hl, Tile.Construction.Frames.Frozen.label, ← hp, hrest, String.append_assoc]
    exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem fup_gen (side : Fin 4) : Gen fupStems (.fup side) := by
  unfold Gen
  change (Tile.Construction.Passes.Fup.String.family side).FaceLabelsIn _
  rw [show Tile.Construction.Passes.Fup.String.family side =
      Tile.Construction.Frames.Frozen.family (Tile.Construction.Passes.Fup.String.outerFrame side)
          (Tile.Construction.Passes.Fup.String.sourceFamily side) from rfl,
    show Tile.Construction.Passes.Fup.String.sourceFamily side =
      Tile.Construction.Passes.Fup.Restrict.fupFamily.map
          (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side)) from rfl]
  intro i e l h
  simp only [Tile.Construction.Frames.Frozen.family, Tile.Construction.Family.Family.map,
      Function.comp_apply, Tile.Construction.Frames.Frozen.tile_apply,
    GlueLift.liftTile_apply, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨k, _, hk⟩ := h
  obtain ⟨rest, hrest⟩ := Tile.Construction.Seed.RootedNative.fup_labelName_prefix side k
  have hl' : l = "c43-r1-F" ++ (rest ++ Tile.Construction.Frames.Frozen.suffix
      (Tile.Construction.Passes.Fup.String.outerFrame side)) := by
    rw [← hk]
    unfold Tile.Construction.Frames.Frozen.label
    rw [hrest, String.append_assoc]
  exact stemIn_head _ hl'

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

set_option backward.isDefEq.respectTransparency false in
theorem originProbeRace_gen (j : Fin 4) : Gen originTagStems (.originProbeRace j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.probeRace j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.probeRace_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.OriginE.taggedFamily, Tile.Construction.Family.Family.map,
      Function.comp_apply,
    GlueLift.liftTile_apply, Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

set_option backward.isDefEq.respectTransparency false in
theorem originRetCd_gen (j : Fin 4) : Gen originTagStems (.originRetCd j) := by
  unfold Gen
  change (Tile.Construction.Family.OriginE.retCd j).FaceLabelsIn _
  rw [Tile.Construction.Family.OriginE.retCd_eq]
  intro i e l h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply] at h
  unfold Tile.Construction.Family.OriginE.rotate at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨x, hx, hl⟩ := h
  simp only [Tile.Construction.Family.Family.map, Function.comp_apply, GlueLift.liftTile_apply,
    Option.map_eq_some_iff] at hx
  obtain ⟨s0, _, hs0⟩ := hx
  have hl' : l = "WRITER_ORIGIN_E:" ++
      (s0 ++ (if j.val = 0 then "" else "@F" ++ toString j.val)) := by
    rw [← hl, ← hs0]
    unfold Tile.Construction.Family.OriginE.tag Tile.Construction.Family.OriginE.frameLabel
    split_ifs <;> first | rfl | exact String.append_assoc | simp
  exact stemIn_head _ hl'

theorem bgate_grammar (j : Fin 4) : StemGrammar gateStems (Inv.family (.bgate j)) :=
  grammar_of_gen (bgate_gen j)

theorem bgateSide_grammar (s j : Fin 4) :
    StemGrammar gateSideStems (Inv.family (.bgateSide s j)) :=
  grammar_of_gen (bgateSide_gen s j)

theorem cdprime_grammar (j : Fin 4) : StemGrammar cdprimeStems (Inv.family (.cdprime j)) :=
  grammar_of_gen (cdprime_gen j)

theorem fup_grammar (s : Fin 4) : StemGrammar fupStems (Inv.family (.fup s)) :=
  grammar_of_gen (fup_gen s)

theorem originProbeRace_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originProbeRace j)) :=
  grammar_of_gen (originProbeRace_gen j)

theorem originRetCd_grammar (j : Fin 4) :
    StemGrammar originTagStems (Inv.family (.originRetCd j)) :=
  grammar_of_gen (originRetCd_gen j)

end Tile.Construction.Family.OwnedFamGroupA



end

-- source: Tile.Construction.Family.OwnedFamGroupB
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupB

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

section Seed

open Tile.Construction.Family.Seed

end Seed

section Stitch

open Tile.Construction.Prefix.Stitch

theorem q6eStitch_grammar (j : Fin 4) :
    StemGrammar stitchStems (Inv.family (.q6eStitch j)) := by
  apply stemGrammar_of_gen
  intro i e l h
  obtain ⟨x, hx, hl⟩ := Tile.Construction.Labels.LabelOwnershipR1PrefixEvenStitch.installed_sound j
      i e l h
  rw [hl]
  exact stemIn_frame (stitch_source_stem _ x hx) j

end Stitch

end Tile.Construction.Family.OwnedFamGroupB



end

-- source: Tile.Construction.Family.OwnedSplit
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- Two heads that are prefix-incomparable cannot both begin the same label. -/
theorem not_both {p : String} {H : List String} (hsep : Sep p H) {ℓ : String}
    (h1 : HeadIn [p] ℓ) (h2 : HeadIn H ℓ) : False := by
  obtain ⟨p', hp', hpre1⟩ := h1
  rcases List.mem_singleton.mp hp' with rfl
  obtain ⟨q, hq, hpre2⟩ := h2
  obtain ⟨hD1, hD2⟩ := hsep q hq
  rcases List.prefix_or_prefix_of_prefix hpre1 hpre2 with h' | h'
  · exact hD1 h'
  · exact hD2 h'

end Tile.Construction.Family.OwnedSplit



end

-- source: Tile.Construction.Prefix.EvenStationHeads
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationHeads

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- **The literal list is the generated list.**  The grammar side is normalised by rewriting:
the character lists are concatenated (`List.cons_append`) and each is read back as a string
literal (`String.reduceOfList`); the literal side is only unfolded.  Nothing is decided. -/
theorem restE_chars : restE = restC.map String.ofList := by
  simp only [restE, restC, portsC, rolesC, northC, bridgeC, stateHeadsC, initialsC, wrapC, auxC,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, String.reduceOfList]

theorem ln0E_chars : ln0E = String.ofList ln0C := by rfl

theorem doneE_chars : doneE = String.ofList doneC := by rfl

theorem heads_chars : heads = headsChars.map String.ofList := by
  rw [heads, restE_chars, ln0E_chars, doneE_chars, headsChars, List.map_cons, List.map_cons]

theorem rest_chars : ln0E :: restE = (ln0C :: restC).map String.ofList := by
  rw [restE_chars, ln0E_chars, List.map_cons]

theorem sep_of_charSepIn {H : List (List Char)} {p : String} (h : CharSepIn H p.toList) :
    Sep p (H.map String.ofList) := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  rw [String.toList_ofList]
  exact h c hc

/-- A stem separated from the generated heads is separated from `heads`. -/
theorem sep_heads {p : String} (h : CharSepIn headsChars p.toList) : Sep p heads := by
  rw [heads_chars]
  exact sep_of_charSepIn h

theorem sep_heads_all {P : List String} (h : ∀ p ∈ P, CharSepIn headsChars p.toList) :
    ∀ p ∈ P, Sep p heads :=
  fun p hp => sep_heads (h p hp)

theorem sep_rest_all {P : List String} (h : ∀ p ∈ P, CharSepIn (ln0C :: restC) p.toList) :
    ∀ p ∈ P, Sep p (ln0E :: restE) := by
  rw [rest_chars]
  exact fun p hp => sep_of_charSepIn (h p hp)

theorem loE_charSep : CharSepIn headsChars loE.toList := by decide +kernel

/-- The launch head is prefix-incomparable with every station head. -/
theorem loE_sep : Sep loE heads := sep_heads loE_charSep

theorem lo_headIn (n : Nat) : HeadIn [loE] (labelSpell (.north (.lo false .head n))) := by
  unfold loE
  (open Tile.Construction.Family in (
      (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          sourceName]
       simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend]
       (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
           repeat (first
               | (exact headIn_of_any (by decide))
               | apply HeadIn.append))))))

/-- The launch port is never under the station heads, after any suffix. -/
theorem lo_not_evenNs (n : Nat) (x : String) :
    ¬ EvenNs (labelSpell (.north (.lo false .head n)) ++ x) := by
  intro h
  exact Tile.Construction.Family.OwnedSplit.not_both loE_sep ((lo_headIn n).append x) h

end Tile.Construction.Prefix.EvenStationHeads



end

-- source: Tile.Construction.Prefix.ProbeTailChainPrivateWire
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailChainPrivateWire

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls chainHeads)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- Each real wire spelling ends with a closing bracket, irrespective of index. -/
theorem wire_closed (w : W) : Closed (spellW w) := by
  cases w with
  | rEdge ph n =>
    exact Closed.of_append _ (by (open Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                         (by decide +kernel))))
  | rLower first => cases first <;> exact Closed.of_append _ (by (open Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                                                     exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                         (by decide +kernel))))
  | sEdge ph n => exact Closed.of_append _ (by (open Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                                   exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                       (by decide +kernel))))
  | retE n | retM n | retT n => exact Closed.of_append _ (by (open Tile.Geometry Tile.Checker.FiniteSingletonTrace in (
                                                                 exact Tile.Construction.Prefix.EvenSourceLabels.closed_of _ _ String.ofList_toList.symm
                                                                     (by decide +kernel))))
  | _ => unfold Closed; decide

end Tile.Construction.Prefix.ProbeTailChainPrivateWire



end

-- source: Tile.Construction.Prefix.ProbeTailRouteChainTyped
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailRouteChainTyped

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainWire

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

/-- The typed return tiles agree with their symbolic input/output normal forms. -/
theorem ret_tile2_eq (a b : Direction 3) (wa wb : Tile.Construction.Prefix.Return.Port)
    (hab : a ≠ b) (e : Direction 3) :
    (Tile.Construction.Prefix.Return.tile2 a wa b wb e).map retW =
      ioT a (retW wa) [(b, retW wb)] e := by
  simp only [Tile.Construction.Prefix.Return.tile2, ioT, ioOut]
  split_ifs <;> simp_all

theorem ret_terminal_low (i : Fin 36) (e : Direction 3) (hi : i.val < 22) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
      i.val = 4 ∨ 5 ≤ i.val := by omega
  rcases hcases with h | h | h | h | h | h
  · have hi0 : i = ⟨0, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi1 : i = ⟨1, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi2 : i = ⟨2, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi3 : i = ⟨3, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi4 : i = ⟨4, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h35 : i.val ≠ 35 := by omega
    have h23 : ¬ 23 ≤ i.val := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : i.val ≤ 21 := by omega
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h35,
      h23, hle4, hle3, hle21, hi, h] using
      (ret_tile2_eq yp ym (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)

theorem ret_terminal_high (i : Fin 36) (e : Direction 3) (hi : 22 ≤ i.val) :
    (Tile.Construction.Prefix.Return.typedFaces (.terminal i) e).map retW =
      ioT (retInF (.terminal i)) (retInW (.terminal i))
        (retOuts (.terminal i)) e := by
  have hcases : i.val = 22 ∨ (23 ≤ i.val ∧ i.val < 34) ∨
      i.val = 34 ∨ i.val = 35 := by
    have := i.isLt
    omega
  rcases hcases with h | h | h | h
  · have hi22 : i = ⟨22, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have h0 : i.val ≠ 0 := by omega
    have h1 : i.val ≠ 1 := by omega
    have h2 : i.val ≠ 2 := by omega
    have h3 : i.val ≠ 3 := by omega
    have h4 : i.val ≠ 4 := by omega
    have h22 : i.val ≠ 22 := by omega
    have h34 : i.val ≠ 34 := by omega
    have h35 : i.val ≠ 35 := by omega
    have hlt22 : ¬ i.val < 22 := by omega
    have hle4 : ¬ i.val ≤ 4 := by omega
    have hle3 : ¬ i.val ≤ 3 := by omega
    have hle21 : ¬ i.val ≤ 21 := by omega
    have hle33 : i.val ≤ 33 := by omega
    have h23 : 23 ≤ i.val := h.1
    simpa [Tile.Construction.Prefix.Return.typedFaces, Tile.Construction.Prefix.Return.terminalTile,
      retInF, retInW, retOuts, retW, h0, h1, h2, h3, h4, h22, h34, h35,
      hlt22, hle4, hle3, hle21, hle33, h23] using
      (ret_tile2_eq zp zm (.terminal i.val) (.terminal (i.val + 1))
        (by decide) e)
  · have hi34 : i = ⟨34, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel
  · have hi35 : i = ⟨35, by decide⟩ := Fin.ext h
    subst i
    revert e
    decide +kernel

theorem ret_typed_eq : ∀ (r : Tile.Construction.Prefix.Return.Role) (e : Direction 3),
    (Tile.Construction.Prefix.Return.typedFaces r e).map retW =
        ioT (retInF r) (retInW r) (retOuts r) e := by
  intro r e
  cases r with
  | entrance i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.entranceTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | middle i =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.middleTile,
        Tile.Construction.Prefix.Return.tile2, retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [Tile.Construction.Prefix.Return.tile2, retW]
  | terminal i =>
      by_cases hi : i.val < 22
      · exact ret_terminal_low i e hi
      · exact ret_terminal_high i e (by omega)
  | fork =>
      simp only [Tile.Construction.Prefix.Return.typedFaces,
          Tile.Construction.Prefix.Return.forkTile,
        retInF, retInW, retOuts, ioT, ioOut]
      split_ifs <;> simp_all [retW]

end Tile.Construction.Prefix.ProbeTailRouteChainTyped



end

-- source: Tile.Construction.Prefix.EvenWire
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenWire

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW Tag tag num ofTag Incomparable preT)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (ioT ioOut TW inF inW outs firstW finalW rInF rInW rOutF rOutW rPrev retW retInF retInW retOuts)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node recv nodeInF)

open Tile.Construction.Prefix.Stitch (ResetPhase points)

theorem spellE_firstW (p : ResetPhase) :
    spellE (firstW p) = Tile.Construction.Prefix.Stitch.firstLabel p := by cases p <;> rfl

theorem spellE_finalW (p : ResetPhase) :
    spellE (finalW p) = Tile.Construction.Prefix.Stitch.finalLabel p := by cases p <;> rfl

theorem spellE_rEdge (p : ResetPhase) (k : ℕ) :
    spellE (.rEdge p k) = Tile.Construction.Prefix.Stitch.edge p k := rfl

theorem spellE_retW (p : Tile.Construction.Prefix.Return.Port) :
    spellE (retW p) = Tile.Construction.Prefix.Return.spellEven p := by cases p <;> rfl

theorem producer_eq (p : ResetPhase) :
    Tile.Construction.Prefix.Stitch.producer p = Tile.Construction.Prefix.WorkingReset.producer
        p := by cases p <;> rfl

theorem finalDirection_eq (p : ResetPhase) :
    Tile.Construction.Prefix.Stitch.finalDirection p =
        Tile.Construction.Prefix.WorkingReset.finalDirection p := by
  cases p <;> rfl

theorem reset_eq (p : ResetPhase) (i : Fin (points p).length) :
    Tile.Construction.Prefix.Stitch.resetTile p i = spellTileE (TW (.inl (.inl ⟨p, i⟩))) := by
  funext d
  simp only [Tile.Construction.Prefix.Stitch.resetTile, spellTileE, TW, inF, inW, outs, ioT, ioOut,
    rInF, rInW, rOutF, rOutW, rPrev, producer_eq, finalDirection_eq]
  by_cases h : i.val + 1 < (points p).length
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spellE_firstW, spellE_rEdge]
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    split_ifs <;> simp_all [spellE_firstW, spellE_finalW, spellE_rEdge]

theorem fork_eq (b : Bool) :
    Tile.Construction.Prefix.Stitch.resetFork b = spellTileE (TW (.inl (.inr b))) := by
  funext d
  cases b <;>
    simp only [Tile.Construction.Prefix.Stitch.resetFork, spellTileE, TW, inF, inW, outs, ioT,
        ioOut,
      Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> simp_all <;> rfl

theorem ret_eq (r : Tile.Construction.Prefix.Return.Role) :
    Tile.Construction.Prefix.Return.evenFaces r = spellTileE (TW (.inr (.inl r))) := by
  funext e
  show (Tile.Construction.Prefix.Return.typedFaces r e).map
      Tile.Construction.Prefix.Return.spellEven = _
  simp only
      [spellTileE, TW, inF, inW,
      outs, ← Tile.Construction.Prefix.ProbeTailRouteChainTyped.ret_typed_eq,
    Option.map_map]
  congr 1
  funext p
  exact (spellE_retW p).symm

theorem faces_eq (r : Tile.Construction.Prefix.Stitch.StitchRole)
    (c : Tile.Construction.Passes.Lift.ChainStock.Role)
    (h : toChain r = some c) : Tile.Construction.Prefix.Stitch.faces r = spellTileE (TW c) := by
  cases r with
  | workingReset p i => cases h; exact reset_eq p i
  | resetFork b => cases h; exact fork_eq b
  | periodicReturn r => cases h; exact ret_eq r
  | capReentry => cases h

/-- The cap re-entry's faces. -/
theorem capReentry_some {d : Direction 3} {l : String}
    (h : Tile.Construction.Prefix.Stitch.capReentry d = some l) :
    (d = Tile.Construction.Prefix.Return.xp ∧ l = spellE .toQ0) ∨
        (d = Tile.Construction.Prefix.Return.zm ∧ l = cap14) := by
  unfold Tile.Construction.Prefix.Stitch.capReentry at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨h2, (Option.some.inj h).symm⟩

end Tile.Construction.Prefix.EvenWire



end

-- source: Tile.Construction.Orientation.Heads
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Heads

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

theorem base_input (parity : Bool) :
    base parity zm = some (inputLabel parity) := by
  change ((Tile.Construction.Prefix.Decrement.reader parity false) zm).map labelSpell = _
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw] <;> rfl

theorem base_output (parity : Bool) :
    base parity xp = some (outputLabel parity) := by
  change ((Tile.Construction.Prefix.Decrement.reader parity false) xp).map labelSpell = _
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw] <;> rfl

theorem base_support (parity : Bool) (e : Direction 3)
    (h : base parity e ≠ none) : e = zm ∨ e = xp := by
  by_cases hi : e = zm
  · exact Or.inl hi
  by_cases ho : e = xp
  · exact Or.inr ho
  exfalso
  apply h
  change ((Tile.Construction.Prefix.Decrement.reader parity false) e).map labelSpell = none
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw]
  simp only [rawTile, if_neg hi, if_neg ho, Option.map_none]

theorem rotation_zm (turn : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
        zm = zm := by
  generalize Tile.Construction.Native.QT.rhoPow turn.val = q
  cases q <;> rfl

theorem inverse_rotation_zm (turn : Fin 4) :
    (Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        turn.val)).symm zm = zm := by
  apply (Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).injective
  simpa only [Equiv.apply_symm_apply] using (rotation_zm turn).symm

theorem input_face (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn zm =
      some (Tile.Construction.Frames.Frozen.label turn (inputLabel parity)) := by
  change (base parity ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).symm zm)).map
    (Tile.Construction.Frames.Frozen.label turn) = _
  rw [inverse_rotation_zm, base_input] <;> rfl

theorem output_face (parity : Bool) (turn : Fin 4) :
    ordinaryHead parity turn (output turn) =
      some (Tile.Construction.Frames.Frozen.label turn (outputLabel parity)) := by
  change (base parity ((Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow turn.val)).symm
    ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow turn.val))
        xp))).map
      (Tile.Construction.Frames.Frozen.label turn) = _
  rw [Equiv.symm_apply_apply, base_output] <;> rfl

/-- The support statement keeps the actual rotated output, not a chosen alias. -/
theorem support (parity : Bool) (turn : Fin 4) (e : Direction 3)
    (h : ordinaryHead parity turn e ≠ none) : e = zm ∨ e = output turn := by
  have hbase : base parity
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          turn.val)).symm e) ≠ none :=
    (Tile.Construction.Passes.Delay.DepositRepairStock.map_ne_none
        (Tile.Construction.Frames.Frozen.label turn) _).mp h
  rcases base_support parity _ hbase with hi | ho
  · exact Or.inl (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) hi
      simpa only [Equiv.apply_symm_apply, rotation_zm] using he)
  · exact Or.inr (by
      have he := congrArg (Tile.Construction.Family.FrameAction.dirPerm
          (Tile.Construction.Native.QT.rhoPow turn.val)) ho
      simpa only [Equiv.apply_symm_apply, output] using he)

/-- Reindex every installed base generator before any physical projection. -/
theorem base_coverage (tile : PhysicalTile 3 String)
    (h : tile ∈ Tile.Construction.Family.FamiliesSmall.q6dFamily.stock) :
    ∃ parity : Bool, tile = base parity := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp h
  obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Decrement.installed_reindex i
  exact ⟨Tile.Construction.Prefix.Decrement.parity r, hr⟩

/-- Normalize only the designated Q6D catalog row, including frame zero. -/
theorem catalog_stock (turn : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d turn)).stock =
      (Tile.Construction.Frames.Frozen.family turn
          Tile.Construction.Family.FamiliesSmall.q6dFamily).stock := by
  by_cases hz : turn.val = 0
  · have ht : turn = 0 := Fin.ext hz
    subst turn
    change Tile.Construction.Family.FamiliesSmall.q6dFamily.stock =
      (Tile.Construction.Frames.Frozen.family 0
          Tile.Construction.Family.FamiliesSmall.q6dFamily).stock
    exact (Tile.Construction.Frames.Frozen.stock_family_zero
        Tile.Construction.Family.FamiliesSmall.q6dFamily).symm
  · change (if turn.val = 0 then Tile.Construction.Family.FamiliesSmall.q6dFamily else
      Tile.Construction.Frames.FrozenFamilies.frame .q6d turn).stock = _
    rw [if_neg hz] <;> rfl

/-- Every tile in the actual installed Q6D row retains its parity source. -/
theorem catalog_coverage (turn : Fin 4) (tile : PhysicalTile 3 String)
    (h : tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d turn)).stock) :
    ∃ parity : Bool, tile = ordinaryHead parity turn := by
  rw [catalog_stock, Tile.Construction.Frames.Frozen.stock_family] at h
  obtain ⟨source, hsource, rfl⟩ := Finset.mem_image.mp h
  obtain ⟨parity, hp⟩ := base_coverage source hsource
  exact ⟨parity, congrArg (Tile.Construction.Frames.Frozen.tile turn) hp⟩

theorem not_delete6 (parity : Bool) (turn : Fin 4) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (ordinaryHead parity turn) := by
  intro hdelete
  obtain ⟨j, p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hdelete
  have hcover : Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (ordinaryHead parity turn) :=
    ⟨zm, output turn, support parity turn⟩
  rw [he] at hcover
  exact Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
    (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three j p) hcover

theorem seam_unchanged (parity : Bool) (turn : Fin 4) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll (ordinaryHead parity turn) =
        ordinaryHead parity turn :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _
      (not_delete6 parity turn)

/-- The actual P5 row keeps the original source witness for each generator. -/
theorem seam_generator_coverage (turn : Fin 4)
    (i : (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6d turn)).Index) :
    ∃ parity : Bool,
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6d turn)).gen i =
        ordinaryHead parity turn := by
  obtain ⟨parity, hp⟩ := catalog_coverage turn _
    (Tile.Construction.Family.Family.gen_mem_stock
        (Tile.Construction.Labels.Inventory.r5Inventory.family (.q6d turn)) i)
  exact ⟨parity, (congrArg Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll hp).trans
    (seam_unchanged parity turn)⟩

end Tile.Construction.Orientation.Heads



end

-- source: Tile.Construction.Prefix.WorkingResetContact
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.WorkingResetContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.WorkingReset

open Tile.Construction.Prefix.Stitch (ResetPhase points)

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

open Tile.Construction.Passes.Delay.DepositPrefixForeign

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls)

open Tile.Construction.Prefix.Return (xm xp ym yp zm zp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem head_ne_query {L : String} (hH : Head L) (turn : Fin 4)
    (μ : Mode) (p : Tile.Construction.Passes.Delay.Control.Parity) (g : String)
    (hg : ForeignQuery μ p g) (j : Fin 4) :
    Tile.Construction.Frames.Frozen.label turn L ≠ Tile.Construction.Family.F0DelayTagged.render
        (g,j) :=
  (hH.frame turn).ne_query (foreign_query_rendered μ p g hg j)

theorem head_ne_final {L : String} (hH : Head L) (turn : Fin 4)
    (a : Params) (j : Fin 4) (d : Direction 3) (lab : Tile.Construction.Passes.Delay.Core.Label)
    (hf : Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1 (key a) =
        some (d,lab)) :
    Tile.Construction.Frames.Frozen.label turn L ≠
        Tile.Construction.Passes.Delay.DepositRepairLabels.boundaryRendered lab j := by
  obtain ⟨ph,bit,first,final,hkey⟩ := key_deposit a
  rw [hkey] at hf
  cases final with
  | false =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_tail]
    apply head_ne_query hH turn a.1 a.2.1
    exact Or.inr (Or.inr (Or.inl
      ⟨.deposit ph bit first false,by rfl,rfl⟩))
  | true =>
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal] at hf
    have hl := congrArg Prod.snd (Option.some.inj hf)
    dsimp only [Prod.snd] at hl
    rw [← hl,Tile.Construction.Passes.Delay.DepositRepairLabels.boundary_gate]
    apply head_ne_query hH turn a.1 (uniformLaunch a.2.1 ph)
    exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- No face of a new deposit tile carries a framed headed label that some U5 tile carries. -/
theorem N_no_head {L : String} (hH : Head L) (turn : Fin 4) (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (dy : Direction 3)
    (hyl : y dy = some (Tile.Construction.Frames.Frozen.label turn L))
    (x : PhysicalTile 3 String) (hx : x ∈ N) (e : Direction 3) :
    x e ≠ some (Tile.Construction.Frames.Frozen.label turn L) := by
  obtain ⟨a,j,i,rfl⟩ := (mem_N_iff x).mp hx
  intro hface
  rcases newTile_boundary_or_fresh a j i e _ hface with
    ⟨_,_,hspell⟩ | ⟨n,hfresh⟩ | ⟨d,lab,hf,_,hspell⟩
  · rw [Tile.Construction.Passes.Delay.DepositBoundaryEncoding.boundary_reset] at hspell
    exact head_ne_query hH turn a.1 a.2.1 _
      (Or.inl ⟨key a,Tile.Construction.Passes.Delay.DepositRepairFibres.key_live a,rfl⟩) j hspell
  · have hold : y ∈ Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock := by
      rw [Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock]
      exact Finset.mem_union_right _ hy
    exact Tile.Construction.Passes.Delay.DepositRepairLabels.freshRendered_ne_old_face (fields a n)
        j
      y hold dy _ hyl hfresh.symm
  · exact head_ne_final hH turn a j d lab hf hspell

theorem closed_lit {s : String} (h : Tile.Construction.Labels.SourceLabelGrammar.lastChar s =
    some ']') : Closed s := h

end Tile.Construction.Prefix.WorkingResetContact



end

-- source: Tile.Construction.Prefix.EvenPlatform
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenPlatform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems drp_grammar)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

/-- The Q6ESTITCH catalogue stock in frame `j`. -/
theorem q6eStitch_stock (j : Fin 4) :
    (Inv.family (.q6eStitch j)).stock =
      Tile.Construction.Prefix.Stitch.family.stock.image
          (Tile.Construction.Frames.Frozen.tile j) := by
  change (if j.val = 0 then Tile.Construction.Prefix.Stitch.family
    else Tile.Construction.Frames.FrozenFamilies.frame .q6estitch j).stock = _
  by_cases h : j.val = 0
  · have h0 : j = 0 := Fin.ext h
    subst h0
    rw [if_pos (show ((0 : Fin 4)).val = 0 from rfl)]
    ext t
    simp only [Finset.mem_image, Tile.Construction.Frames.Frozen.tile_zero]
    constructor
    · intro ht
      exact ⟨t, ht, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact hu
  · rw [if_neg h]
    exact Tile.Construction.Frames.Frozen.stock_family _ _

end Tile.Construction.Prefix.EvenPlatform



end

-- source: Tile.Construction.Prefix.EvenStitchRoles
section

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenStitchRoles

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W Tag tag)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (TW inF inW outs)

open Tile.Construction.Prefix.EvenWire (spellE spellTileE toChain faces_eq cap14 capReentry_some preE restE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem closed_end (a : String) : Closed (a ++ "]") :=
  Tile.Construction.Labels.SourceLabelGrammar.lastChar_append a (b := "]") (by decide)

theorem spellE_closed (w : W) : Closed (spellE w) := by
  cases w with
  | rEdge p k => exact closed_end _
  | rLower b => cases b <;> exact closed_end _
  | rWestIn | rUpper | rTailFork | rArrive => exact closed_end _
  | resetEntry | fromHead | toQ0 => exact Tile.Construction.Prefix.WorkingResetContact.closed_lit
                                      (by decide)
  | retE i | retM i | retT i => exact closed_end _
  | retFork | retCont | retStop => exact closed_end _
  | sEdge p i => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed (.sEdge p i)
  | sFork => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed .sFork
  | sCont => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed .sCont
  | sStop => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed .sStop
  | launch => exact Tile.Construction.Prefix.ProbeTailChainPrivateWire.wire_closed .launch

/-- Every face of a stitch role is the respelled typed tile or a cap re-entry face. -/
theorem role_face (r : Role) (d : Direction 3) (l : String)
    (h : Tile.Construction.Prefix.Stitch.faces r d = some l) :
    (∃ c w, toChain r = some c ∧ TW c d = some w ∧ l = spellE w) ∨
      (r = .capReentry ∧ ((d = Tile.Construction.Prefix.Return.xp ∧ l = spellE .toQ0) ∨
        (d = Tile.Construction.Prefix.Return.zm ∧ l = cap14))) := by
  cases hc : toChain r with
  | some c =>
    rw [faces_eq r c hc] at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inl ⟨c, w, rfl, hw, rfl⟩
  | none =>
    cases r with
    | capReentry => exact Or.inr ⟨rfl, capReentry_some h⟩
    | _ => cases hc

theorem stitch_closed (u : PhysicalTile 3 String) (hu : u ∈
    Tile.Construction.Prefix.Stitch.family.stock)
    (e : Direction 3) (l : String) (h : u e = some l) : Closed l := by
  obtain ⟨r, rfl, _⟩ := (Tile.Construction.Prefix.Stitch.mem_fibre_iff e l u).mp
      (Tile.Construction.Family.Family.mem_fibre.mpr ⟨hu, h⟩)
  rcases role_face r e l h with ⟨_, w, _, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · exact spellE_closed w
  · exact spellE_closed _
  · exact Tile.Construction.Prefix.WorkingResetContact.closed_lit (by decide)

open Tile.Construction.Prefix.SealLN (Phase serialTile firstPort finalPort)

end Tile.Construction.Prefix.EvenStitchRoles



end

-- source: Tile.Construction.Prefix.EvenStationForeign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA

open Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems drp_grammar)

open Tile.Construction.Prefix.EvenStationHeads

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem Away.append {m : String} (h : Away m) (y : String) : Away (m ++ y) := by
  intro x hx
  exact h (y ++ x) (by rwa [← String.append_assoc])

theorem Away.not {m : String} (h : Away m) : ¬ EvenNs m := by
  intro hm
  exact h "" (by rwa [String.append_empty])

theorem Away.label {m : String} (h : Away m) (j : Fin 4) : ¬ EvenNs
    (Tile.Construction.Frames.Frozen.label j m) :=
  h _

theorem away_of_stemIn {P : List String} (hsep : ∀ p ∈ P, Sep p heads) {m : String}
    (h : StemIn P m) : Away m :=
  fun x => not_headIn_of_stemIn hsep (h.append x)

theorem away_of_headIn {A : List String} (hsep : ∀ a ∈ A, Sep a heads) {m : String}
    (h : HeadIn A m) : Away m := by
  obtain ⟨a, ha, hpre⟩ := h
  exact away_of_stemIn hsep (stemIn_of_prefix ha hpre)

/-- Each stem list against the generated heads
(`Tile.Construction.Prefix.EvenStationHeads.headsChars`). -/
theorem gateStems_charSep : ∀ p ∈ gateStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem gateSideStems_charSep : ∀ p ∈ gateSideStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem cbpStems_charSep : ∀ p ∈ cbpStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem cdprimeStems_charSep : ∀ p ∈ cdprimeStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem fanStems_charSep : ∀ p ∈ fanStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem fupStems_charSep : ∀ p ∈ fupStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem legStems_charSep : ∀ p ∈ legStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem originGateStems_charSep : ∀ p ∈ originGateStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem originTagStems_charSep : ∀ p ∈ originTagStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem originSealStems_charSep : ∀ p ∈ originSealStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem retStems_charSep : ∀ p ∈ retStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem strippedStems_charSep : ∀ p ∈ strippedStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem seedStems_charSep : ∀ p ∈ seedStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem drpStems_charSep : ∀ p ∈ drpStems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem race55Stems_charSep : ∀ p ∈ race55Stems, CharSepIn headsChars p.toList := by
  decide +kernel

theorem gateStems_sep : ∀ p ∈ gateStems, Sep p heads := sep_heads_all gateStems_charSep

theorem gateSideStems_sep : ∀ p ∈ gateSideStems, Sep p heads :=
  sep_heads_all gateSideStems_charSep

theorem cbpStems_sep : ∀ p ∈ cbpStems, Sep p heads := sep_heads_all cbpStems_charSep

theorem cdprimeStems_sep : ∀ p ∈ cdprimeStems, Sep p heads :=
  sep_heads_all cdprimeStems_charSep

theorem fanStems_sep : ∀ p ∈ fanStems, Sep p heads := sep_heads_all fanStems_charSep

theorem fupStems_sep : ∀ p ∈ fupStems, Sep p heads := sep_heads_all fupStems_charSep

theorem legStems_sep : ∀ p ∈ legStems, Sep p heads := sep_heads_all legStems_charSep

theorem originGateStems_sep : ∀ p ∈ originGateStems, Sep p heads :=
  sep_heads_all originGateStems_charSep

theorem originTagStems_sep : ∀ p ∈ originTagStems, Sep p heads :=
  sep_heads_all originTagStems_charSep

theorem originSealStems_sep : ∀ p ∈ originSealStems, Sep p heads :=
  sep_heads_all originSealStems_charSep

theorem retStems_sep : ∀ p ∈ retStems, Sep p heads := sep_heads_all retStems_charSep

theorem strippedStems_sep : ∀ p ∈ strippedStems, Sep p heads :=
  sep_heads_all strippedStems_charSep

theorem seedStems_sep : ∀ p ∈ seedStems, Sep p heads := sep_heads_all seedStems_charSep

theorem drpStems_sep : ∀ p ∈ drpStems, Sep p heads := sep_heads_all drpStems_charSep

theorem race55Stems_sep : ∀ p ∈ race55Stems, Sep p heads :=
  sep_heads_all race55Stems_charSep

theorem seamStems_charSep : ∀ p ∈ seamStems, CharSepIn headsChars p.toList := by
  decide +kernel

/-- The seam stems separate from the station heads. -/
theorem seamStems_sep : ∀ p ∈ seamStems, Sep p heads := sep_heads_all seamStems_charSep

/-- The PROBE heads by their grammar and the reset heads
(`Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c`), against the even station heads. -/
theorem hp5c_charSep : ∀ c ∈ Tile.Construction.FrameZero.ProbeTailOwnBase.HP5c,
    CharSepIn headsChars c := by
  decide +kernel

/-- The PROBE heads separate from the even station heads. -/
theorem hp5_sep : ∀ p ∈ Tile.Construction.FrameZero.ProbeTailOwnClass.HP5, Sep p heads :=
    fun _ hp =>
  sep_heads (hp5c_charSep _ (Tile.Construction.FrameZero.ProbeTailOwnBase.mem_HP5c hp))

theorem stitch_rest_charSep : ∀ p ∈ stitchStems, CharSepIn (ln0C :: restC) p.toList := by
  decide +kernel

theorem seam_rest_charSep : ∀ p ∈ seamStems, CharSepIn (ln0C :: restC) p.toList := by
  decide +kernel

/-- The stitch stems separate from every station head but the final reset start. -/
theorem stitch_rest_sep : ∀ p ∈ stitchStems, Sep p (ln0E :: restE) :=
  sep_rest_all stitch_rest_charSep

theorem seam_rest_sep : ∀ p ∈ seamStems, Sep p (ln0E :: restE) := sep_rest_all seam_rest_charSep

theorem installed_free {P : List String} {k : Inv.Fam}
    (hG : StemGrammar P (Inv.family k)) (hsep : ∀ p ∈ P, Sep p heads) :
    Free EvenNs (InstInv.family k) :=
  free_installed_of_grammar hG hsep seamStems_sep

/-- **The other seventeen installed schemas carry no even-station label.** -/
theorem foreign_free (k : Inv.Fam) (hk : ¬ Residual k) :
    Free EvenNs (InstInv.family k) := by
  cases k with
  | bgate j => exact installed_free (bgate_grammar j) gateStems_sep
  | bgateSide s j => exact installed_free (bgateSide_grammar s j) gateSideStems_sep
  | cbp s => exact installed_free (cbp_grammar s) cbpStems_sep
  | cdprime j => exact installed_free (cdprime_grammar j) cdprimeStems_sep
  | drp j => exact installed_free (drp_grammar j) drpStems_sep
  | f j => exact (hk trivial).elim
  | fan s => exact installed_free (fan_grammar s) fanStems_sep
  | fup s => exact installed_free (fup_grammar s) fupStems_sep
  | leg j => exact installed_free (leg_grammar j) legStems_sep
  | originGate j => exact installed_free (originGate_grammar j) originGateStems_sep
  | originProbeRace j => exact installed_free (originProbeRace_grammar j) originTagStems_sep
  | originRetCd j => exact installed_free (originRetCd_grammar j) originTagStems_sep
  | originSeal j => exact installed_free (originSeal_grammar j) originSealStems_sep
  | q6d j => exact (hk trivial).elim
  | q6eStitch j => exact (hk trivial).elim
  | q6e j => exact (hk trivial).elim
  | race55 j => exact installed_free (race55_grammar j) race55Stems_sep
  | ret j => exact installed_free (ret_grammar j) retStems_sep
  | retSide s j => exact installed_free (retSide_grammar s j) strippedStems_sep
  | seed => exact installed_free seed_grammar seedStems_sep
  | z10b j => exact (hk trivial).elim

/-- **Q6ESTITCH carries no label under the station heads other than `doneE`.** -/
theorem stitch_rest_free (j : Fin 4) :
    Free (HeadIn (ln0E :: restE)) (InstInv.family (.q6eStitch j)) :=
  free_installed_of_grammar (q6eStitch_grammar j) stitch_rest_sep seam_rest_sep

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

theorem probe_away (l : Tile.Construction.Prefix.ProbeReader.Label) :
    Away (Tile.Construction.Prefix.ProbeReader.labelSpell l) :=
  away_of_headIn hp5_sep (Tile.Construction.FrameZero.ProbeTailOwnClass.probe_headIn l)

theorem odd_input_charSep :
    ∀ p ∈ [Tile.Construction.Orientation.Heads.inputLabel true], CharSepIn headsChars p.toList := by
  decide +kernel

theorem odd_output_charSep :
    ∀ p ∈ [Tile.Construction.Orientation.Heads.outputLabel true],
        CharSepIn headsChars p.toList := by
  decide +kernel

theorem odd_input_away : Away (Tile.Construction.Orientation.Heads.inputLabel true) :=
  away_of_stemIn (sep_heads_all odd_input_charSep) (StemIn.lit (List.mem_singleton_self _))

theorem odd_output_away : Away (Tile.Construction.Orientation.Heads.outputLabel true) :=
  away_of_stemIn (sep_heads_all odd_output_charSep) (StemIn.lit (List.mem_singleton_self _))

/-- **The only installed Q6D tile presenting an even-station label is the even ordinary HEAD of
the same frame, on its output face, with the framed LN0 label.** -/
theorem q6d_cases (j : Fin 4) (x : PhysicalTile 3 String)
    (hx : x ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family (.q6d j)).stock)
        (d : Direction 3)
    (ℓ : String) (hd : x d = some ℓ) (hns : EvenNs ℓ) :
    x = ordinaryHead false j ∧ d = Tile.Construction.Orientation.Heads.output j ∧
      ℓ = Tile.Construction.Frames.Frozen.label j (Tile.Construction.Orientation.Heads.outputLabel
          false) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hx
  obtain ⟨p, hp⟩ := Tile.Construction.Orientation.Heads.seam_generator_coverage j i
  rw [hp] at hd ⊢
  have hn : ordinaryHead p j d ≠ none := by
    rw [hd]
    exact Option.some_ne_none _
  rcases Tile.Construction.Orientation.Heads.support p j d hn with rfl | rfl
  · rw [Tile.Construction.Orientation.Heads.input_face] at hd
    have hl := (Option.some.inj hd).symm
    subst hl
    exfalso
    cases p with
    | false => exact lo_not_evenNs 3 _ hns
    | true => exact odd_input_away.label j hns
  · rw [Tile.Construction.Orientation.Heads.output_face] at hd
    have hl := (Option.some.inj hd).symm
    subst hl
    cases p with
    | false => exact ⟨rfl, rfl, rfl⟩
    | true => exact (odd_output_away.label j hns).elim

end Tile.Construction.Prefix.EvenStationForeign



end

-- source: Tile.Construction.Prefix.EvenStationOwnership
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn Sep not_headIn_of_sep Inv InstInv)

open Tile.Construction.Family.OwnedFrame (turnJ tile_face)

open Tile.Construction.Prefix.EvenStationHeads

open Tile.Construction.Prefix.EvenStationForeign

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- A literal separated from the station heads. -/
theorem away_lit {m : String} (h : Sep m heads) : Away m :=
  fun _ => not_headIn_of_sep h

/-- The station namespace splits into the stitch-free part and the final reset port. -/
theorem evenNs_cases {ℓ : String} (h : EvenNs ℓ) :
    HeadIn (ln0E :: restE) ℓ ∨ HeadIn [doneE] ℓ := by
  obtain ⟨a, ha, hp⟩ := h
  have ha' : a ∈ ln0E :: doneE :: restE := ha
  rcases List.mem_cons.mp ha' with rfl | ha''
  · exact Or.inl ⟨_, List.mem_cons.mpr (Or.inl rfl), hp⟩
  rcases List.mem_cons.mp ha'' with rfl | ha'''
  · exact Or.inr ⟨_, List.mem_cons.mpr (Or.inl rfl), hp⟩
  · exact Or.inl ⟨a, List.mem_cons.mpr (Or.inr ha'''), hp⟩

theorem sealEdge_charSep :
    CharSepIn headsChars "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,".toList := by decide +kernel

theorem sealForkIn_charSep :
    CharSepIn headsChars "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[fork-in]]".toList := by decide +kernel

theorem sealContinue_charSep :
    CharSepIn headsChars "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[continue]]".toList := by decide +kernel

theorem sealStop_charSep :
    CharSepIn headsChars "c43-r1-Q6SEAL-even[c43-r1-Q6SEAL[stop]]".toList := by decide +kernel

theorem returnExit_charSep :
    CharSepIn headsChars Tile.Construction.Prefix.Stitch.returnExit.toList := by decide +kernel

/-- **The retained even seal presents a station-namespace label only at its original reset
port**, which is `doneE`. -/
theorem seal_done (p : Tile.Construction.Prefix.SealLN.Port)
    (h : EvenNs (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p)) :
    HeadIn [doneE] (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell p) := by
  cases p with
  | edge ph i =>
    have ha : Away (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell (.edge ph i)) := by
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      exact ((((away_lit (sep_heads sealEdge_charSep)).append _).append _).append _).append _
    exact (ha.not h).elim
  | forkIn =>
    have ha : Away (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .forkIn) := by
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      exact away_lit (sep_heads sealForkIn_charSep)
    exact (ha.not h).elim
  | continuePort =>
    have ha : Away (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .continuePort) := by
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      exact away_lit (sep_heads sealContinue_charSep)
    exact (ha.not h).elim
  | stopPort =>
    have ha : Away (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .stopPort) := by
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      exact away_lit (sep_heads sealStop_charSep)
    exact (ha.not h).elim
  | originalReset =>
    exact ⟨doneE, List.mem_cons.mpr (Or.inl rfl), List.prefix_refl _⟩
  | directReturn =>
    have ha : Away (Tile.Construction.Prefix.Lo3PrefixEven.sealSpell .directReturn) := by
      dsimp only [Tile.Construction.Prefix.Lo3PrefixEven.sealSpell]
      exact away_lit (sep_heads returnExit_charSep)
    exact (ha.not h).elim
  | launch => exact ((probe_away _).not h).elim

theorem seal_done_label (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.stock) (d : Direction 3)
        (ℓ : String)
    (h : y d = some ℓ) (hns : EvenNs ℓ) : HeadIn [doneE] ℓ := by
  obtain ⟨r, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
  change (Tile.Construction.Prefix.Lo3PrefixEven.sealTypedFaces r d).map
      Tile.Construction.Prefix.Lo3PrefixEven.sealSpell =
    some ℓ at h
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.mp h
  exact seal_done p hns

theorem outputLabel_closed :
    Tile.Construction.Prefix.EvenSourceLabels.Closed
        (Tile.Construction.Orientation.Heads.outputLabel false) := rfl

/-- **A framed tile all of whose labels are closed is not an old fork**: the old fork presents
the side-zero label (last character `0`) on its output face. -/
theorem not_delete6_of_closed (j : Fin 4) (y : PhysicalTile 3 String)
    (hy : ∀ d m, y d = some m → Tile.Construction.Prefix.EvenSourceLabels.Closed m) :
    ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6
        (Tile.Construction.Frames.Frozen.tile j y) := by
  intro hd
  obtain ⟨j', p, _, he⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff _).mp hd
  have h := Tile.Construction.FrameZero.ProbeTailOwnFibre.oldFork_output j' p
  rw [← he, Tile.Construction.Frames.Frozen.tile_apply] at h
  obtain ⟨m, hm, hml⟩ := Option.map_eq_some_iff.mp h
  exact Tile.Construction.Family.ProbeTailOwnStrings.label_ne_of_closed_zero (hy _ _ hm)
    (Tile.Construction.FrameZero.ProbeTailOwnFibre.lastChar_sideZero p) hml

theorem seam_fixed (j : Fin 4) (y : PhysicalTile 3 String)
    (hy : ∀ d m, y d = some m → Tile.Construction.Prefix.EvenSourceLabels.Closed m) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        (Tile.Construction.Frames.Frozen.tile j y) = Tile.Construction.Frames.Frozen.tile j y :=
  Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 _
      (not_delete6_of_closed j y hy)

theorem stitch_classShaped :
    Tile.Construction.FrameZero.ProbeTailOwnFibre.ClassShaped Tile.Construction.Prefix.Stitch.family
        (fun _ => True) :=
  fun y hy d m hm _ => Tile.Construction.Family.ProbeTailOwnStrings.unframed_of_closed_or_side
    (Or.inl (by exact Tile.Construction.Prefix.EvenStitchRoles.stitch_closed y hy d m hm))

/-- **Installed owners of a framed even-station label.** -/
theorem u5_owned (turn : Fin 4) (ℓ : String) (hcl :
    Tile.Construction.Prefix.EvenSourceLabels.Closed ℓ)
    (hns : EvenNs ℓ) (d0 : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (hf : x (turnJ turn d0) = some (Tile.Construction.Frames.Frozen.label turn ℓ)) :
    (∃ y ∈ Tile.Construction.Prefix.EvenStation.family.fibre d0 (some ℓ), x =
        Tile.Construction.Frames.Frozen.tile turn y) ∨
    (HeadIn [doneE] ℓ ∧
      ((∃ y ∈ Tile.Construction.Prefix.Stitch.family.fibre d0 (some ℓ), x =
          Tile.Construction.Frames.Frozen.tile turn y) ∨
       (∃ y ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre d0 (some ℓ),
          x = Tile.Construction.Frames.Frozen.tile turn y))) ∨
    (x = ordinaryHead false turn ∧ turnJ turn d0 = Tile.Construction.Orientation.Heads.output turn ∧
      ℓ = Tile.Construction.Orientation.Heads.outputLabel false) := by
  have hns' : EvenNs (Tile.Construction.Frames.Frozen.label turn ℓ) := hns.append _
  obtain ⟨fam, hfam⟩ := Tile.Construction.Family.Inventory.mem_stock.mp hx
  change x ∈ (InstInv.family fam).stock at hfam
  by_cases hr : Residual fam
  swap
  · exact (foreign_free fam hr x hfam _ _ hf hns').elim
  cases fam with
  | z10b j => exact (z10b_free j x hfam _ _ hf hns').elim
  | f j => exact (Tile.Construction.Prefix.Q6EvenFExclusion.f_free j x hfam _ _ hf hns').elim
  | q6d j =>
    obtain ⟨rfl, hd, hl⟩ := q6d_cases j x hfam _ _ hf hns'
    obtain ⟨rfl, rfl⟩ := Tile.Construction.Family.ProbeTailOwnStrings.label_eq_of_closed hcl
        outputLabel_closed hl
    exact Or.inr (Or.inr ⟨rfl, hd, rfl⟩)
  | q6eStitch j' =>
    rcases evenNs_cases hns with hrest | hdone
    · exact (stitch_rest_free j' x hfam _ _ hf (hrest.append _)).elim
    · have h := Tile.Construction.FrameZero.ProbeTailOwnFibre.recv_frame
        Tile.Construction.Prefix.Stitch.family
        (Inv.family (.q6eStitch j')) j' (Tile.Construction.Prefix.EvenPlatform.q6eStitch_stock j')
        (fun _ => True) (fun _ _ _ => True.intro) stitch_classShaped (fun _ => True.intro)
        turn ℓ hcl True.intro d0
      have hmem : x ∈ Tile.Construction.FrameZero.ProbeTailOwnFibre.Recv
          (Inv.family (.q6eStitch j'))
          (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn d0)
              (Tile.Construction.Frames.Frozen.label turn ℓ) :=
        Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hf⟩
      rw [h] at hmem
      split_ifs at hmem with hj
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
        obtain ⟨hys, -⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
        refine Or.inr (Or.inl ⟨hdone, Or.inl ⟨y, hy, ?_⟩⟩)
        exact seam_fixed turn y (fun d m hm => by
          exact Tile.Construction.Prefix.EvenStitchRoles.stitch_closed y hys d m hm)
      · exact absurd hmem (Finset.notMem_empty _)
  | q6e j' =>
    have h := Tile.Construction.FrameZero.ProbeTailOwnFibre.recv_frame
        Tile.Construction.Prefix.Lo3PrefixEven.sourceBase
      (Inv.family (.q6e j')) j' (Tile.Construction.Probe.TailOwnPlatform.q6e_stock j')
      (fun _ => True) (fun _ _ _ => True.intro)
      (Tile.Construction.FrameZero.ProbeTailOwnFibre.classShaped_q6e (fun _ => True))
          (fun _ => True.intro)
      turn ℓ hcl True.intro d0
    have hmem : x ∈ Tile.Construction.FrameZero.ProbeTailOwnFibre.Recv (Inv.family (.q6e j'))
        (Tile.Construction.FrameZero.ProbeTailOwnFibre.turn turn d0)
            (Tile.Construction.Frames.Frozen.label turn ℓ) :=
      Tile.Construction.Family.Family.mem_fibre.mpr ⟨hfam, hf⟩
    rw [h] at hmem
    split_ifs at hmem with hj
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hmem
      obtain ⟨hys, hyd⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
      rcases (Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock y).mp hys with
          hs | hs | hs | hs
      · refine Or.inl ⟨y, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hs, hyd⟩, ?_⟩
        exact seam_fixed turn y
            (fun d m hm => (Tile.Construction.Prefix.EvenSourceLabels.station_shaped y hs d m hm).2)
      · refine Or.inr (Or.inl ⟨seal_done_label y hs d0 ℓ hyd hns,
          Or.inr ⟨y, Tile.Construction.Family.Family.mem_fibre.mpr ⟨hs, hyd⟩, ?_⟩⟩)
        exact seam_fixed turn y
            (fun d m hm => (Tile.Construction.Prefix.EvenSourceLabels.seal_shaped y hs d m hm).2)
      · exact ((away_of_headIn hp5_sep
          (Tile.Construction.FrameZero.ProbeTailOwnClass.station_headIn y hs d0 ℓ hyd)).not
              hns).elim
      · exact ((away_of_headIn hp5_sep
          (Tile.Construction.FrameZero.ProbeTailOwnClass.reset_headIn y hs d0 ℓ hyd)).not hns).elim
    · exact absurd hmem (Finset.notMem_empty _)
  | _ => exact (show False from hr).elim

/-- A framed even station tile is installed (the seam repair fixes it). -/
theorem station_mem_U5 (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) :
    Tile.Construction.Frames.Frozen.tile turn t ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  apply Tile.Construction.Family.Inventory.mem_stock.mpr
  refine ⟨.q6e turn, ?_⟩
  show Tile.Construction.Frames.Frozen.tile turn t ∈
    (Tile.Construction.FrameZero.ProbeTailOwnFibre.installed (Inv.family (.q6e turn))).stock
  refine (Tile.Construction.FrameZero.ProbeTailOwnFibre.mem_installed_iff _ _).mpr
      ⟨Tile.Construction.Frames.Frozen.tile turn t, ?_, ?_⟩
  · rw [Tile.Construction.Probe.TailOwnPlatform.q6e_stock]
    exact Finset.mem_image_of_mem _ ((Tile.Construction.Prefix.PrefixeTypedFamily.mem_base_stock
        t).mpr (Or.inl ht))
  · exact seam_fixed turn t (fun d m hm => (Tile.Construction.Prefix.EvenSourceLabels.station_shaped
                                              t ht d m hm).2)

/-- **U* owners of a framed even-station face label.**  For `ℓ` a face label of an even station
tile in the station namespace, every U* tile presenting `label turn ℓ` on `turnJ turn d0` is one of
the U5 owners of `u5_owned`; no new deposit tile presents it. -/
theorem star_owned_proof (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (hte : t e = some ℓ) (hns : EvenNs ℓ) (d0 : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : x (turnJ turn d0) = some (Tile.Construction.Frames.Frozen.label turn ℓ)) :
    (∃ y ∈ Tile.Construction.Prefix.EvenStation.family.fibre d0 (some ℓ), x =
        Tile.Construction.Frames.Frozen.tile turn y) ∨
    (HeadIn [doneE] ℓ ∧
      ((∃ y ∈ Tile.Construction.Prefix.Stitch.family.fibre d0 (some ℓ), x =
          Tile.Construction.Frames.Frozen.tile turn y) ∨
       (∃ y ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre d0 (some ℓ),
          x = Tile.Construction.Frames.Frozen.tile turn y))) ∨
    (x = ordinaryHead false turn ∧ turnJ turn d0 = Tile.Construction.Orientation.Heads.output turn ∧
      ℓ = Tile.Construction.Orientation.Heads.outputLabel false) := by
  have hcl := (Tile.Construction.Prefix.EvenSourceLabels.station_shaped t ht e ℓ hte).2
  rcases (Tile.Construction.Passes.Delay.DepositRepairStock.mem_star_iff x).mp hx with
      ⟨hold, _⟩ | hnew
  · exact u5_owned turn ℓ hcl hns d0 x hold hf
  · exfalso
    have hH : Tile.Construction.Passes.Delay.DepositPrefixForeign.Head ℓ := by
      obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      exact Tile.Construction.Passes.Delay.DepositPrefixForeign.even_station_head i e ℓ hte
    have hyl : Tile.Construction.Frames.Frozen.tile turn t (turnJ turn e) =
        some (Tile.Construction.Frames.Frozen.label turn ℓ) := by
      rw [tile_face, hte]
      rfl
    exact Tile.Construction.Prefix.WorkingResetContact.N_no_head hH turn _
        (station_mem_U5 turn t ht)
      (turnJ turn e) hyl x hnew _ hf

end Tile.Construction.Prefix.EvenStationOwnership



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.EvenStationOwnership in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Construction.Family.OwnedCore (HeadIn Sep Inv InstInv) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Prefix.EvenStationHeads in
open Tile.Construction.Prefix.EvenStationForeign in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (ordinaryHead) in
theorem solution :
    ∀ (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (hte : t e = some ℓ) (hns : EvenNs ℓ) (d0 : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : x (turnJ turn d0) = some (Tile.Construction.Frames.Frozen.label turn ℓ)),
    (∃ y ∈ Tile.Construction.Prefix.EvenStation.family.fibre d0 (some ℓ), x =
        Tile.Construction.Frames.Frozen.tile turn y) ∨
    (HeadIn [doneE] ℓ ∧
      ((∃ y ∈ Tile.Construction.Prefix.Stitch.family.fibre d0 (some ℓ), x =
          Tile.Construction.Frames.Frozen.tile turn y) ∨
       (∃ y ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre d0 (some ℓ),
          x = Tile.Construction.Frames.Frozen.tile turn y))) ∨
    (x = ordinaryHead false turn ∧ turnJ turn d0 = Tile.Construction.Orientation.Heads.output turn ∧
      ℓ = Tile.Construction.Orientation.Heads.outputLabel false) :=
  @Tile.Construction.Prefix.EvenStationOwnership.star_owned_proof
end
