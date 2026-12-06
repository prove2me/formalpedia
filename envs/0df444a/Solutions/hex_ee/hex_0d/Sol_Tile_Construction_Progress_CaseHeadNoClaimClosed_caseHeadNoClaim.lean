-- Prove2me | solution 1 for Tile.Construction.Progress.CaseHeadNoClaimClosed.caseHeadNoClaim
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T21:51:22.060839+00:00
-- url     : https://prove2.me/submissions/81670209-a1a2-4dff-b668-ca3926b447c9

import Theorems.hex_3b.hex_ae.Thm_Tile_Construction_Intake_OwnIntakeRet_q6_hit
import Definitions.hex_63.hex_36.Def_Tile_Construction_Intake_LaneExtra
import Definitions.hex_05.hex_e9.Def_Tile_Construction_Intake_TailRuns
import Definitions.hex_7d.hex_d4.Def_Tile_Construction_Probe_Instance
import Theorems.hex_84.hex_64.Thm_Tile_Construction_Probe_TailSchedule_completeScheduleS_positions
import Definitions.hex_bf.hex_b6.Def_Tile_Construction_Probe_TailScheduleBounds
import Definitions.hex_bb.hex_4e.Def_Tile_Construction_Chain_RegionOwned
import Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Theorems.hex_42.hex_50.Thm_Tile_Construction_Intake_ReceiverCube_receiverCube
import Theorems.hex_c2.hex_e8.Thm_Tile_Construction_Passes_Delay_DepositOldBoundary_nonF_foreign
import Theorems.hex_0c.hex_b0.Thm_Tile_Construction_Intake_ReceiverCube_q6Piece_bounds
import Theorems.hex_ab.hex_e5.Thm_Tile_Construction_Intake_Parents_intake_chain
import Theorems.hex_1d.hex_a3.Thm_Tile_Construction_Prefix_StationContact_frame_mem_star
import Theorems.hex_0a.hex_73.Thm_Tile_Construction_Passes_Delay_DepositProbeTailBoundary_oldFork_faces
import Theorems.hex_a5.hex_b7.Thm_Tile_Construction_Dispatch_Cube_registrationEnvelope_of_outgoing
import Theorems.hex_d1.hex_d1.Thm_Tile_Construction_Labels_ForeignIntakeSeed_foreignExportIntake
import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_fb.hex_25.Thm_Tile_Construction_Seed_Intake_seedIntake
import Theorems.hex_74.hex_32.Thm_Tile_Construction_Prefix_ReaderChainVacancy_delivered_misses_initialVacNeed
import Theorems.hex_fc.hex_d0.Thm_Tile_Construction_Intake_Sites_p5_ne_apex
import Theorems.hex_73.hex_29.Thm_Tile_Construction_Intake_Sites_p5_nodup
import Theorems.hex_01.hex_5b.Thm_Tile_Construction_Intake_Sites_q6_nodup
import Mathlib.Tactic
import Init.Core
import Init.Data.Option.Basic
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean.Elab.Tactic.Omega
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.DeriveFintype
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz
import Init.Data.Char.Basic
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
import Init.Control.Id
import Init.Data.Array.Basic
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Ord.Basic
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
import Init.Util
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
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
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Logic.Function.Basic
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.Chain
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Classical
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Nat.Internal.Linear
import Init.Data.Vector.Basic
import Init.WFExtrinsicFix
import Mathlib.Data.Finset.SDiff
import Init.Ext
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Set.CoeSort
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Init.Data.Nat.Log2
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.PNat.Notation
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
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
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
import Lean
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
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic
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

-- source: Tile.Geometry.SegmentCorners
section

set_option autoImplicit false

namespace Tile.Geometry.SegmentCorners

open Tile.Geometry.Segments (Pt axisSegment polyFrom polyline InReg)

/-- A cell of a half-open segment between two points of a region lies in the region. -/
theorem axisSegment_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {a b q : Pt}
    (ha : InReg x0 x1 y0 y1 z0 z1 a) (hb : InReg x0 x1 y0 y1 z0 z1 b)
    (hq : q ∈ axisSegment a b) : InReg x0 x1 y0 y1 z0 z1 q := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Segments.axisSegment_inBox a b q hq
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  exact ⟨le_trans (le_min a1 b1) h1, le_trans h2 (max_le a2 b2),
    le_trans (le_min a3 b3) h3, le_trans h4 (max_le a4 b4),
    le_trans (le_min a5 b5) h5, le_trans h6 (max_le a6 b6)⟩

theorem polyFrom_inReg {x0 x1 y0 y1 z0 z1 : ℤ} :
    ∀ (a : Pt) (cs : List Pt), InReg x0 x1 y0 y1 z0 z1 a →
      (∀ c ∈ cs, InReg x0 x1 y0 y1 z0 z1 c) → ∀ q ∈ polyFrom a cs, InReg x0 x1 y0 y1 z0 z1 q
  | _, [], _, _, q, hq => by simp [polyFrom] at hq
  | a, c :: rest, ha, hcs, q, hq => by
    have hc := hcs c List.mem_cons_self
    simp only [polyFrom, List.mem_append] at hq
    rcases hq with hq | hq
    · exact axisSegment_inReg ha hc hq
    · exact polyFrom_inReg c rest hc (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) q hq

/-- **A polyline lies in every region that holds its corners.** -/
theorem polyline_inReg {x0 x1 y0 y1 z0 z1 : ℤ} {xs : List Pt}
    (h : ∀ c ∈ xs, InReg x0 x1 y0 y1 z0 z1 c) :
    ∀ q ∈ polyline xs, InReg x0 x1 y0 y1 z0 z1 q := by
  intro q hq
  cases xs with
  | nil => simp [polyline] at hq
  | cons a rest =>
    simp only [polyline, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact h q List.mem_cons_self
    · exact polyFrom_inReg a rest (h a List.mem_cons_self)
        (fun d hd => h d (List.mem_cons_of_mem _ hd)) q hq

end Tile.Geometry.SegmentCorners



end

-- source: Tile.Construction.Labels.SourceLabelGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Labels.SourceLabelGrammar

open Tile.Construction.Labels.SourceSpell (frame side)

theorem fin_four_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

theorem lastChar_append (a : String) {b : String} (hb : b.toList ≠ []) :
    lastChar (a ++ b) = lastChar b := by
  unfold lastChar
  rw [String.toList_append, List.getLast?_append_of_ne_nil _ hb]

theorem penult_append (a : String) {b : String} (hb : 2 ≤ b.toList.length) :
    penult (a ++ b) = penult b := by
  unfold penult
  rw [String.toList_append, List.reverse_append, List.getElem?_append_left]
  rwa [List.length_reverse]

@[simp] theorem frame_zero (a : String) : frame a 0 = a := by
  simp [frame, Tile.Construction.Labels.SourceSpell.suffix]

theorem frame_injective (j : Fin 4) : Function.Injective (fun a => frame a j) := by
  intro a b h
  exact (String.append_left_inj _).mp h

theorem lastChar_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    lastChar (frame a j) = some (digit j) := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [lastChar_append _ (by decide)]; rfl)

theorem penult_frame {j : Fin 4} (hj : j ≠ 0) (a : String) :
    penult (frame a j) = some 'F' := by
  unfold frame Tile.Construction.Labels.SourceSpell.suffix
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals (rw [penult_append _ (by decide)]; rfl)

theorem digit_injective {j k : Fin 4} (hj : j ≠ 0) (hk : k ≠ 0)
    (h : digit j = digit k) : j = k := by
  ((rcases fin_four_cases j with h | h | h | h <;> subst j)) <;> ((rcases fin_four_cases k with h | h | h | h <;> subst k))
  all_goals first | rfl | exact absurd rfl hj | exact absurd rfl hk |
    exact absurd h (by decide)

theorem Closed.unframed {a : String} (ha : Closed a) : Unframed a := by
  intro j hj b h
  have hd : some (digit j) = some ']' := by
    rw [← lastChar_frame hj, ← h]
    exact ha
  ((rcases fin_four_cases j with h | h | h | h <;> subst j))
  · exact absurd rfl hj
  all_goals exact absurd hd (by decide)

/-- This extends frame uniqueness beyond the Closed/side-zero-shaped restriction. -/
theorem frame_eq_of_unframed {j k : Fin 4} {a b : String}
    (ha : Unframed a) (hb : Unframed b) (h : frame a j = frame b k) :
    j = k ∧ a = b := by
  by_cases hjk : j = k
  · subst k
    exact ⟨rfl, frame_injective j h⟩
  · exfalso
    by_cases hj : j = 0
    · subst j
      have hk : k ≠ 0 := fun hk => hjk hk.symm
      rw [frame_zero] at h
      exact ha k hk b h
    · by_cases hk : k = 0
      · subst k
        rw [frame_zero] at h
        exact hb j hj a h.symm
      · have hd : some (digit j) = some (digit k) := by
          rw [← lastChar_frame hj, ← lastChar_frame hk, h]
        exact hjk (digit_injective hj hk (Option.some.inj hd))

/-- Exact exclusion needed for F: non-Closed AND Unframed, not non-Closed alone. -/
theorem framed_nonclosed_ne_closed {a b : String}
    (ha : Unframed a) (hna : ¬ Closed a) (hb : Closed b) (j k : Fin 4) :
    frame a j ≠ frame b k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed ha (Closed.unframed hb) h
  apply hna
  rw [hab]
  exact hb

theorem unframed_of_penult {a : String} (ha : penult a ≠ some 'F') : Unframed a := by
  intro j hj b h
  exact ha (by rw [h, penult_frame hj])

/-- Arbitrary prefixes require no @-freeness or state-name hypothesis. -/
theorem suffix_nonclosed_unframed (a : String) {z : String}
    (hz : 2 ≤ z.toList.length) (hlast : lastChar z ≠ some ']')
    (hpenult : penult z ≠ some 'F') :
    ¬ Closed (a ++ z) ∧ Unframed (a ++ z) := by
  have hne : z.toList ≠ [] := by
    intro hnil
    rw [hnil] at hz
    exact (by decide : ¬ 2 ≤ ([] : List Char).length) hz
  constructor
  · intro h
    apply hlast
    change lastChar (a ++ z) = some ']' at h
    rwa [lastChar_append a hne] at h
  · apply unframed_of_penult
    rwa [penult_append a hz]

theorem mode_nonclosed_unframed (a : String) (travel : Bool) :
    ¬ Closed (a ++ (if travel then "~T" else "~D")) ∧
      Unframed (a ++ (if travel then "~T" else "~D")) := by
  apply suffix_nonclosed_unframed
  · cases travel <;> decide
  · cases travel <;> decide
  · cases travel <;> decide

theorem framed_mode_ne_closed (a : String) (travel : Bool) {b : String}
    (hb : Closed b) (j k : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame b k := by
  obtain ⟨hn, hu⟩ := mode_nonclosed_unframed a travel
  exact framed_nonclosed_ne_closed hu hn hb j k

theorem side_unframed (a : String) (s : Fin 4) : Unframed (side a s) := by
  apply unframed_of_penult
  change penult (a ++ ("#side" ++ toString s.val)) ≠ some 'F'
  rw [penult_append a (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)]
  ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide

/-- The terminal-specific F suffix argument, valid although terminal queries are non-Closed. -/
theorem framed_mode_ne_side (a b : String) (travel : Bool) (j k s : Fin 4) :
    frame (a ++ (if travel then "~T" else "~D")) j ≠ frame (side b s) k := by
  intro h
  obtain ⟨_, hab⟩ := frame_eq_of_unframed (mode_nonclosed_unframed a travel).2
    (side_unframed b s) h
  change a ++ (if travel then "~T" else "~D") =
    b ++ ("#side" ++ toString s.val) at hab
  have hd := congrArg lastChar hab
  rw [lastChar_append a (by cases travel <;> decide),
    lastChar_append b (by ((rcases fin_four_cases s with h | h | h | h <;> subst s)) <;> decide)] at hd
  cases travel <;> ((rcases fin_four_cases s with h | h | h | h <;> subst s))
  all_goals exact absurd hd (by decide)

end Tile.Construction.Labels.SourceLabelGrammar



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

-- source: Tile.Construction.Progress.FirstMissing
section

set_option autoImplicit false

namespace Tile.Construction.Progress.FirstMissing

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- The first-missing rule needs parents only at entries not already present
exactly: the first missing entry is the only one whose parent is consumed. -/
theorem first_missing_canAttach_of_absent (S : System d Label) (X : S.State)
    (script : List (Position d × TileType d (GluePort Label)))
    (stock : ∀ a ∈ script, a.2 ∈ S.tileSet)
    (parent : ∀ i : Fin script.length,
      X.1 (script.get i).1 ≠ some (script.get i).2 → ParentAt S X.1 script i)
    (compatible : Compatible X.1 script)
    (missing : ∃ a ∈ script, X.1 a.1 ≠ some a.2) :
    ∃ a ∈ script, X.1 a.1 = none ∧ S.CanAttach X a.1 a.2 := by
  classical
  have hex : ∃ n, ∃ h : n < script.length,
      X.1 (script.get ⟨n,h⟩).1 ≠ some (script.get ⟨n,h⟩).2 := by
    obtain ⟨a,ha,hne⟩ := missing
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i.val,i.isLt,hne⟩
  let n := Nat.find hex
  obtain ⟨hn,hmiss⟩ := Nat.find_spec hex
  have hmin : ∀ m < n, ∀ h : m < script.length,
      X.1 (script.get ⟨m,h⟩).1 = some (script.get ⟨m,h⟩).2 := by
    intro m hm h
    by_contra hne
    exact Nat.find_min hex hm ⟨h,hne⟩
  let i : Fin script.length := ⟨n,hn⟩
  have hmem : script.get i ∈ script := List.get_mem script i
  have hvac : X.1 (script.get i).1 = none := by
    rcases compatible _ hmem with h | h
    · exact h
    · exact (hmiss h).elim
  refine ⟨script.get i,hmem,hvac,stock _ hmem,?_⟩
  obtain ⟨e,neighbor,hbond,hsrc⟩ := parent i hmiss
  have hnb : X.1 (Position.translate e.step (script.get i).1) = some neighbor := by
    rcases hsrc with ⟨j,hj,hpos,htile⟩ | h
    · rw [← hpos,← htile]
      exact hmin j.val hj j.isLt
    · exact h
  apply enabledAt_of_singleSideSufficient hvac
  refine ⟨e,?_⟩
  unfold contribution
  rw [hnb]
  exact hbond

theorem parentAt_of_scriptParent (S : System d Label) (X : RawAssembly d (GluePort Label))
    (script : List (Position d × TileType d (GluePort Label))) (i : Fin script.length)
    (h : ScriptParent S script i) : ParentAt S X script i := by
  obtain ⟨e,j,hj,hpos,hbond⟩ := h
  exact ⟨e,(script.get j).2,hbond,Or.inl ⟨j,hj,hpos,rfl⟩⟩

end Tile.Construction.Progress.FirstMissing



end

-- source: Tile.Construction.Passes.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Driver

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Driver

variable (D : Driver d Label)

set_option linter.unusedSectionVars false

@[simp] theorem stations_nil (s : D.State) : D.stations s [] = [] := rfl

@[simp] theorem stations_cons (s : D.State) (b : Bool) (w : List Bool) :
    D.stations s (b :: w) = (s, b, w) :: D.stations (D.step s b) w := rfl

@[simp] theorem lastStation_nil (s : D.State) (b : Bool) : D.lastStation s b [] = (s, b) := rfl

/-- Every placement of a row is a template entry of one of its stations at
that station's origin. -/
theorem mem_passSchedule (S : System d Label) (s : D.State) (w : List Bool)
    (pl : S.Placement) :
    pl ∈ D.passSchedule S s w ↔
      ∃ t ∈ D.stations s w, ∃ q ∈ D.template t.1 t.2.1,
        pl = Move.toPlacement S (translateMove (D.origin t.2.2.length) q) := by
  induction w generalizing s with
  | nil => simp [passSchedule]
  | cons b w ih =>
      rw [passSchedule_cons, List.mem_append, ih, stations_cons]
      constructor
      · rintro (h | ⟨t, ht, q, hq, rfl⟩)
        · simp only [stationSchedule, placed, List.mem_map] at h
          obtain ⟨m, ⟨q, hq, rfl⟩, rfl⟩ := h
          exact ⟨(s, b, w), List.mem_cons_self, q, hq, rfl⟩
        · exact ⟨t, List.mem_cons_of_mem _ ht, q, hq, rfl⟩
      · rintro ⟨t, ht, q, hq, rfl⟩
        rw [List.mem_cons] at ht
        rcases ht with rfl | ht
        · left
          simp only [stationSchedule, placed, List.mem_map]
          exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        · right
          exact ⟨t, ht, q, hq, rfl⟩

end Driver

end Tile.Construction.Passes.Driver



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

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Passes.Declared
section

set_option autoImplicit false

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace Tile.Construction.Passes.Declared

theorem mem_listUnion {α β : Type*} [DecidableEq β] {l : List α} {f : α → Finset β}
    {x : β} : x ∈ listUnion l f ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp [listUnion]
  | cons a l ih =>
      change x ∈ f a ∪ listUnion l f ↔ _
      rw [Finset.mem_union, ih]
      simp

end Tile.Construction.Passes.Declared

open Tile.Construction.Passes.Declared

namespace Tile.Construction.Passes.Driver.Driver

variable {d : ℕ} {Label : Type*} [DecidableEq Label] (D : Driver d Label)

end Tile.Construction.Passes.Driver.Driver

namespace Tile.Construction.Passes.Choice

variable {d : ℕ} {Label : Type} [DecidableEq Label]

section DeclRunPass

variable {S : System d Label}

end DeclRunPass

end Tile.Construction.Passes.Choice



end

-- source: Tile.Construction.Frames.Frozen
section

set_option autoImplicit false

namespace Tile.Construction.Frames.Frozen

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem mem_stock_image {j : Fin 4} {F : Tile.Construction.Family.Family String}
    {s : PhysicalTile 3 String} (hs : s ∈ F.stock) :
    tile j s ∈ (family j F).stock := by
  rw [stock_family]
  exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

end Tile.Construction.Frames.Frozen



end

-- source: Tile.Construction.Prefix.Return
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Return

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Index

theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ recipe.stock ↔ ∃ r : Role, faces r = t := recipe.mem_stock_iff

end Tile.Construction.Prefix.Return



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

-- source: Tile.Construction.Prefix.ProbeFamily
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStation

/-- The typed station stock is exactly the image of source station roles. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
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

/-- String stock membership retains a source-role witness. This makes no
injectivity claim about label spelling or physical tile identity. -/
theorem mem_stringFamily_stock_iff (t : PhysicalTile 3 String) :
    t ∈ stringFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3)
        (a : PhysicalTile 3 Label),
        (q, a) ∈ stationPiece p s b ∧ physicalSpell a = t := by
  rw [Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨i, rfl⟩
    rcases (mem_stationFamily_stock_iff (stationTile i)).mp
        (Tile.Construction.Family.Family.gen_mem_stock stationFamily i) with ⟨p, s, b, q, hmem⟩
    exact ⟨p, s, b, q, stationTile i, hmem, rfl⟩
  · rintro ⟨p, s, b, q, a, hmem, rfl⟩
    obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp
      ((mem_stationFamily_stock_iff a).mpr ⟨p, s, b, q, hmem⟩)
    exact ⟨i, by
      change physicalSpell (stationFamily.gen i) = physicalSpell a
      exact congrArg physicalSpell hi⟩

end Tile.Construction.Prefix.ProbeFamily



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

-- source: Tile.Construction.Prefix.SealLN
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.SealLN

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.StationRouteReceivers

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (polyline)

/-- Exact physical stock image of the retained cap, west, head and fork roles. -/
theorem mem_stock_iff (t : PhysicalTile 3 String) :
    t ∈ family.stock ↔ ∃ r : Role, faces r = t := by
  change t ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  rfl

end Tile.Construction.Prefix.SealLN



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

-- source: Tile.Construction.FrameZero.Core
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Core

open Tile.Checker.FiniteSingletonTrace

/-- Physical union of the six source stocks, retaining their source order. -/
theorem core_stock : coreFamily.stock =
    Tile.Construction.Prefix.OddFamily.stringFamily.stock ∪
      (Tile.Construction.Prefix.WorkingReset.family.stock ∪
        (Tile.Construction.Prefix.Return.family.stock ∪
          (Tile.Construction.Prefix.SealLN.family.stock ∪
            (Tile.Construction.FrameZero.Probe.stationFamily.stock ∪
              Tile.Construction.FrameZero.Probe.resetFamily.stock)))) := by
  simp only [coreFamily, Tile.Construction.Family.Family.stock_union]

/-- Every core tile has provenance in one of the six source components. -/
theorem mem_core_stock (t : PhysicalTile 3 String) :
    t ∈ coreFamily.stock ↔
      t ∈ Tile.Construction.Prefix.OddFamily.stringFamily.stock ∨
      t ∈ Tile.Construction.Prefix.WorkingReset.family.stock ∨
      t ∈ Tile.Construction.Prefix.Return.family.stock ∨
      t ∈ Tile.Construction.Prefix.SealLN.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.stationFamily.stock ∨
      t ∈ Tile.Construction.FrameZero.Probe.resetFamily.stock := by
  simp only [core_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Core



end

-- source: Tile.Construction.FrameZero.Base
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Z10BStructural

open Tile.Checker.FiniteSingletonTrace

/-- Physical stock of the source union, with the same right association as
the family constructor. This exposes component provenance to the catalog. -/
theorem base_stock : base.stock =
    Tile.Construction.FrameZero.Seed.family.stock ∪
      (Tile.Construction.FrameZero.Drop.family.stock ∪
          Tile.Construction.FrameZero.Core.coreFamily.stock) := by
  simp only [base, Tile.Construction.Family.Family.stock_union]

/-- A source-base tile comes from the seed, one of the DROP writers, or the
six-component core. This membership interface does not require disjointness. -/
theorem mem_base_stock (t : PhysicalTile 3 String) :
    t ∈ base.stock ↔
      t ∈ Tile.Construction.FrameZero.Seed.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Drop.family.stock ∨
      t ∈ Tile.Construction.FrameZero.Core.coreFamily.stock := by
  simp only [base_stock, Finset.mem_union]

end Tile.Construction.FrameZero.Z10BStructural



end

-- source: Tile.Construction.Probe.SeamRepairTransport
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SeamRepairTransport

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.Construction.FrameZero.ApexSeamRepair

/-- Directly unfold the three production replacement steps; no Delete6,
old-key installation, frame equality or stock hypothesis is required. -/
theorem seamRepairAll_fixed_of_ne (t : PhysicalTile 3 String)
    (hne : ∀ (j : Fin 4) (p : Bool), t ≠ oldFork j p) : seamRepairAll t = t := by
  unfold seamRepairAll
  rw [seamRepair_of_ne 3 t (hne 3 true) (hne 3 false),
    seamRepair_of_ne 1 t (hne 1 true) (hne 1 false),
    seamRepair_of_ne 0 t (hne 0 true) (hne 0 false)]

end Tile.Construction.Probe.SeamRepairTransport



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

@[simp] theorem cellPos_zero (c : Cell) : cellPos c 0 = c.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_one (c : Cell) : cellPos c 1 = c.2.1 := by simp [cellPos, pos]

@[simp] theorem cellPos_two (c : Cell) : cellPos c 2 = c.2.2 := by simp [cellPos, pos]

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

-- source: Tile.Construction.Passes.Lift.ChainStock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ChainStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry dec)

/-- Exact whole-tile source provenance of every listed numeric CHAIN
template occurrence, in the original order. Only eight fixed templates are
checked; source membership below is obtained from their constructors. -/
theorem chain_source (k : CKind) (hk : k ≠ .X) :
    (chainTmpl k).map (fun e => GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (dec e).2) =
      (roles k).map faces := by
  cases k <;> first | contradiction | decide +kernel

end Tile.Construction.Passes.Lift.ChainStock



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

-- source: Tile.Construction.Prefix.ProbeTailSchedVacNeed
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailSchedVacNeed

open Tile.ATAM Tile.Geometry

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.RowsRegionalComplete

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

/-- Every placement of a pass lies in the `cutVacant` of its entry cut. -/
theorem passSchedule_mem_cutVacant {d : ℕ} {L : Type*} [DecidableEq L]
    (D : Driver d L) (S : System d L) (s : D.State) (b : Bool) (w : List Bool)
    (pl : S.Placement) (hpl : pl ∈ D.passSchedule S s (b :: w)) :
    pl.position ∈ D.cutVacant s b w := by
  obtain ⟨t, ht, m, hm, rfl⟩ := (D.mem_passSchedule S s (b :: w) pl).mp hpl
  refine Finset.mem_union_left _ (mem_listUnion.mpr ⟨t, ht, ?_⟩)
  exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_map_of_mem hm))

/-- The probe pass of row `k` lies in the initial reserve when `k ≤ val ds`. -/
theorem probe_mem_reserve (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (k : ℕ) (hk : k ≤ val ds) (pl : S.Placement)
    (hpl : pl ∈ (rowDriver C M ds k).passSchedule S pInitial
      (probeWord (rowWord ds k))) :
    pl.position ∈ initialVacantReserve S C M ds := by
  rw [probeWord_eq_cons_tail] at hpl
  refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, ?_, ?_⟩)
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  · exact passSchedule_mem_cutVacant _ S _ _ _ pl hpl

/-- The reset of row `k` lies in the initial reserve when `k < val ds`. -/
theorem reset_mem_reserve (S : System 3 Label) (C M : ℕ) (ds : List Bool)
    (k : ℕ) (hk : k < val ds) (pl : S.Placement)
    (hpl : pl ∈ resetScheduleAt S (rowOffset C M ds k) (rowParity k)
      (probeTail ds k).length) :
    pl.position ∈ initialVacantReserve S C M ds := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, ?_, ?_⟩)
  · exact Finset.mem_range.mpr hk
  · exact Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_map_of_mem hpl))

/-- Every placement of the chronological prefix up to row `k ≤ val ds`
writes an initial vacancy. -/
theorem entrySchedule_mem_initialVacNeed (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) :
    ∀ k, k ≤ val ds → ∀ pl ∈ entrySchedule S C M ds k,
      pl.position ∈ initialVacNeed S C M ds
  | 0, _, pl, hpl => by
      simp only [entrySchedule, List.mem_map] at hpl
      obtain ⟨m, hm, rfl⟩ := hpl
      refine Finset.mem_union_left _ (List.mem_toFinset.mpr ?_)
      exact List.mem_map.mpr ⟨m, List.mem_append_left _ hm, rfl⟩
  | k + 1, hk, pl, hpl => by
      simp only [entrySchedule, roundSchedule, List.mem_append] at hpl
      rcases hpl with hpl | hpl | hpl
      · exact entrySchedule_mem_initialVacNeed S C M ds k (by omega) pl hpl
      · exact Finset.mem_union_right _
          (probe_mem_reserve S C M ds k (by omega) pl hpl)
      · exact Finset.mem_union_right _
          (reset_mem_reserve S C M ds k (by omega) pl hpl)

/-- Every placement of the complete schedule writes an initial vacancy. -/
theorem completeSchedule_mem_initialVacNeed (S : System 3 Label) (C M : ℕ)
    (ds : List Bool) (pl : S.Placement) (hpl : pl ∈ completeSchedule S C M ds) :
    pl.position ∈ initialVacNeed S C M ds := by
  simp only [completeSchedule, List.mem_append] at hpl
  rcases hpl with hpl | hpl
  · exact entrySchedule_mem_initialVacNeed S C M ds (val ds) le_rfl pl hpl
  · exact Finset.mem_union_right _
      (probe_mem_reserve S C M ds (val ds) le_rfl pl hpl)

end Tile.Construction.Prefix.ProbeTailSchedVacNeed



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

theorem mem_E_iff (t : PhysicalTile 3 String) :
    t ∈ E ↔ ∃ a j i, oldTile a j i = t := by
  rw [E,Tile.Construction.Family.Family.mem_stock]
  constructor
  · rintro ⟨⟨a,j,i⟩,h⟩
    exact ⟨a,j,i,h⟩
  · rintro ⟨a,j,i,h⟩
    exact ⟨⟨a,j,i⟩,h⟩

theorem old_mem_star (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (he : t ∉ E) :
    t ∈ starInventory.stock := (mem_star_iff t).mpr (Or.inl ⟨ht,he⟩)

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

-- source: Tile.Construction.Passes.Delay.DepositProbeTailBoundary
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem query_mode (q : Query) : ∃ stem μ,
    querySpell q = stem ++ "~" ++ Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ := by
  cases q with
  | reset μ p t =>
    refine ⟨"c43-r1-reset-start[" ++ Tile.Construction.Passes.Delay.WestSpelling.paritySpell p ++
        "," ++
      Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell t ++ "]",μ,?_⟩
    unfold querySpell Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell
    rw [show "]~" = "]" ++ "~" from by decide]
    simp only [String.append_assoc]
  | tail μ p k => exact ⟨_,μ,rfl⟩
  | excursion μ p ph b f z n => exact ⟨_,μ,rfl⟩

theorem mode_ne_closed (stem : String) (μ : Mode) (s : String)
    (hs : Tile.Construction.Labels.SourceLabelGrammar.Closed s) (j k : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame s k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem false hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_closed stem true hs j k
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem mode_ne_side (stem : String) (μ : Mode) (s : String) (j k side : Fin 4) :
    Tile.Construction.Family.F0DelayTagged.render (stem ++ "~" ++
        Tile.Construction.Passes.Delay.WestSpelling.modeSpell μ,j) ≠
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side s side)
          k := by
  rw [render_eq_frame]
  cases μ with
  | D =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s false j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~D" = "~" ++ "D" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h
  | T =>
    have h := Tile.Construction.Labels.SourceLabelGrammar.framed_mode_ne_side stem s true j k side
    simp only [Bool.false_eq_true,↓reduceIte] at h
    rw [show "~T" = "~" ++ "T" from by decide] at h
    simpa only [Tile.Construction.Passes.Delay.WestSpelling.modeSpell,String.append_assoc] using h

theorem append_closed (s : String) : Tile.Construction.Labels.SourceLabelGrammar.Closed
    (s ++ "]") := by
  unfold Tile.Construction.Labels.SourceLabelGrammar.Closed
      Tile.Construction.Labels.SourceLabelGrammar.lastChar
  rw [String.toList_append,List.getLast?_append]
  rfl

theorem rlab_closed (name : String) (args : List String) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Labels.SourceSpell.rlab name args) := by
  unfold Tile.Construction.Labels.SourceSpell.rlab Tile.Construction.Labels.SourceSpell.lab
  exact append_closed _

theorem guide_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.guideFork p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem launch_closed (p : Bool) :
    Tile.Construction.Labels.SourceLabelGrammar.Closed
        (Tile.Construction.Race.Race55Source.baseSpell (.launchNorth p)) := by
  unfold Tile.Construction.Race.Race55Source.baseSpell
  exact rlab_closed _ _

theorem query_ne_oldFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p e ≠
        some (framedQuery q j) := by
  intro h
  obtain ⟨stem,μ,hm⟩ := query_mode q
  rcases oldFork_faces k p e _ h with hg | hr | hn
  · exact mode_ne_closed stem μ _ (guide_closed p) j k
      (by simpa only [framedQuery,hm] using hg)
  · exact mode_ne_side stem μ _ j k 0 (by simpa only [framedQuery,hm] using hr)
  · exact mode_ne_closed stem μ _ (launch_closed p) j k
      (by simpa only [framedQuery,hm] using hn)

theorem seamLabel_eq (s : Fin 4) (p : Bool) :
    Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Labels.SourceSpell.frame (Tile.Construction.Labels.SourceSpell.side
          (Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p)) s) 2 := rfl

theorem query_ne_seamFork (q : Query) (j k : Fin 4) (p : Bool) (e : Direction 3) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamFork k p e ≠ some (framedQuery q j) := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.seamFork
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.newFork
  split_ifs with he
  · intro h
    obtain ⟨stem,μ,hm⟩ := query_mode q
    exact mode_ne_side stem μ _ j 2 (k+2)
      (by simpa only [framedQuery,hm,seamLabel_eq] using (Option.some.inj h).symm)
  · exact query_ne_oldFork q j k p e

end Tile.Construction.Passes.Delay.DepositProbeTailBoundary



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

-- source: Tile.Construction.Progress.DemandSupport
section

set_option autoImplicit false

namespace Tile.Construction.Progress.DemandSupport

open Tile.ATAM Tile.Geometry Tile.Blocks

variable {SL TL : Type} [DecidableEq SL] [DecidableEq TL] {scale : ℕ+}

/-- **Demand reduction** (M4 §1, line 72). At temperature one a raw demand at
`y` has `y` undecoded and a face neighbour decoded to `u` with a positive bond
between the demanded `t` and `u` on that face. -/
theorem demand_support
    (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
    (slice : Blocks.SliceEmbedding 2 3) (T : System 2 TL) (hone : T.temperature = 1)
    {X : RawAssembly 3 (GluePort SL)} {y : Position 2} {t : TileType 2 (GluePort TL)}
    (h : Tile.Construction.Model.Witness.RawDemand R slice T X y t) :
    t ∈ T.tileSet ∧ R.represented slice X y = none ∧
      ∃ (e : Direction 2) (u : TileType 2 (GluePort TL)),
        R.represented slice X (Position.translate e.step y) = some u ∧
          0 < bondStrength T.glue.interactionLaw t u e := by
  obtain ⟨ht,hen⟩ := h
  rw [hone] at hen
  obtain ⟨hvac,e,hside⟩ := (enabledAt_one_iff _ _ _ _).mp hen
  refine ⟨ht,hvac,e,?_⟩
  unfold SupportingSide contribution at hside
  rcases hx : R.represented slice X (Position.translate e.step y) with _ | u
  · rw [hx] at hside
    exact (Nat.lt_irrefl 0 hside).elim
  · rw [hx] at hside
    exact ⟨u,rfl,hside⟩

end Tile.Construction.Progress.DemandSupport



end

-- source: Tile.Construction.Model.PayloadScale
section

set_option autoImplicit false

namespace Tile.Construction.Model.PayloadScale

open Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

theorem r5C_le (n : ℕ) : r5C n ≤ Tile.Construction.Model.Scale.wordLengthR5 n := by
  unfold r5C; omega

/-- **The `hC` premise**: the payload size is at most the R5 word length. -/
theorem r5C_le_Lz (n : ℕ) : (r5C n : ℤ) ≤ Tile.Construction.Chain.RetentionHome.Lz n := by
  unfold Tile.Construction.Chain.RetentionHome.Lz; exact_mod_cast r5C_le n

open Tile.Construction.Intake.Lane

open Tile.ATAM Tile.Geometry

open Tile.ATAM.R5Service (Tile3)

variable {SL : Type} [DecidableEq SL]

end Tile.Construction.Model.PayloadScale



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

/-- The cell of a template entry lies on the polyline through the template's turning points
(`Tile.Construction.Chain.Chain.cellsK_poly`). -/
theorem tmpl_cell_mem {K : CKind} {t : ℤ × ℤ × ℤ × ℕ} (ht : t ∈ chainTmpl K) :
    (t.1, t.2.1, t.2.2.1) ∈ Segments.polyline (Tile.Construction.Chain.Chain.chainTurns K) := by
  rw [← Tile.Construction.Chain.Chain.cellsK_poly]
  exact List.mem_map_of_mem ht

/-- The chain templates are polylines through their turning points, so their box is read off
the corners. -/
theorem chainTmpl_box (K : CKind) : (chainTmpl K).all (yzBox 2) = true := by
  have hc : ∀ c ∈ Tile.Construction.Chain.Chain.chainTurns K,
      Segments.InReg (-100) 100 2 30 (-20) 20 c := by
    cases K <;> simp [Tile.Construction.Chain.Chain.chainTurns, Segments.InReg]
  refine List.all_eq_true.mpr fun e he => ?_
  have hr := SegmentCorners.polyline_inReg hc _ (tmpl_cell_mem he)
  unfold Segments.InReg at hr
  obtain ⟨-, -, h3, h4, h5, h6⟩ := hr
  exact decide_eq_true ⟨h3, h4, h5, h6⟩

theorem chainRouteIdx_box : ∀ (L : List (CKind × ℤ)) (e : IdxEntry), e ∈ chainRouteIdx L →
    2 ≤ e.1.2.1 ∧ e.1.2.1 ≤ 30 ∧ -20 ≤ e.1.2.2 ∧ e.1.2.2 ≤ 20
  | [], e, h => by simp [chainRouteIdx] at h
  | part :: L, e, h => by
      simp only [chainRouteIdx, List.mem_append, chainPieceIdx, List.mem_map] at h
      rcases h with ⟨t, ht, rfl⟩ | h
      · have hb := List.all_eq_true.mp (chainTmpl_box part.1) t ht
        simp only [yzBox, decide_eq_true_eq] at hb
        simp only [addKey, Tile.Construction.Chain.Chain.Entry.cell,
            Tile.Construction.Chain.Chain.col]
        omega
      · exact chainRouteIdx_box L e h

end Tile.Construction.Intake.LaneExtra



end

-- source: Tile.Construction.Probe.RegionBounds
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RegionBounds

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Declared

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.Probe (probeDriver)

open Tile.Construction.Probe.Reset

open Tile.Construction.Probe.Word

open Tile.Construction.Probe.RowFrame

open Tile.Construction.Probe.RowLedger

open Tile.Construction.Probe.RowsAllCuts

open Tile.Construction.Probe.ScheduleIdx

open Tile.Construction.Prefix.ProbeTailDiagnosticInitialMaterial

/-- Every chain route move sits at the key of a `chainIdx` entry. -/
theorem walk_key {C M : ℕ} {mv : PhysicalMove 3 Label} (h : mv ∈ walkMoves C M) :
    ∃ e ∈ chainIdx C M, keyPos mv.1 = e.1 := by
  have hb := congrArg (List.map Prod.fst) (chainRoute_bridge ((.P, (C : ℤ) + 2) ::
    (.F, (C : ℤ) + 1) :: (mtail C ++ (qtail 2 C ++ wtail C M))))
  simp only [List.map_map] at hb
  have hmem : keyPos mv.1 ∈ (route ((.P, (C : ℤ) + 2) :: (.F, (C : ℤ) + 1) ::
      (mtail C ++ (qtail 2 C ++ wtail C M)))).map (Prod.fst ∘ moveKey) :=
    List.mem_map.mpr ⟨mv, h, rfl⟩
  rw [hb] at hmem
  obtain ⟨e, he, hk⟩ := List.mem_map.mp hmem
  exact ⟨e, he, hk.symm⟩

section Ret

open Tile.Construction.Return.WinnerReturnForced

end Ret

end Tile.Construction.Probe.RegionBounds



end

-- source: Tile.Construction.Native.Writers
section

set_option autoImplicit false

namespace Tile.Construction.Native.Writers

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Chain.RetentionCommit (InStrip InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Probe.ScheduleIdx (IdxEntry chainIdx chainRouteIdx)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Intake.LaneExtra (keyPos)

/-- Every chain-schedule cell is in the lane box, at chain height `≥ 2`. -/
theorem chain_inBox {n : ℕ} {x : IdxEntry}
    (hx : x ∈ chainIdx (Tile.Construction.Model.PayloadScale.r5C n)
        (Tile.Construction.Model.PayloadScale.r5M n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n) 0
        (keyPos x.1) ∧ 2 ≤ keyPos x.1 1 := by
  have hM := Tile.Construction.Model.PayloadScale.r5M_le_r5C n
  have hbound := Tile.Construction.Probe.ScheduleIdx.chainIdx_bound
    (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n) hM x
        hx
  have hxroute : x ∈ chainRouteIdx
      (Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts
          (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M
          n)) := by
    simpa [Tile.Construction.Probe.ScheduleIdx.chainIdx,
        Tile.Construction.Chain.ProbeTailScheduleEntryPieces.chainParts] using hx
  have hyz := Tile.Construction.Intake.LaneExtra.chainRouteIdx_box _ x hxroute
  have hscale := Tile.Construction.Chain.RegionOwned.scale_facts n
  refine ⟨⟨Tile.Construction.Model.PayloadScale.r5C_le_Lz n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · omega
  all_goals (simp only [Tile.Construction.Intake.LaneExtra.keyPos_0,
      Tile.Construction.Intake.LaneExtra.keyPos_1,
    Tile.Construction.Intake.LaneExtra.keyPos_2]; omega)

end Tile.Construction.Native.Writers



end

-- source: Tile.Construction.Return.RetResidue
section

set_option autoImplicit false

set_option linter.unusedSectionVars false

namespace Tile.Construction.Return.RetResidue

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice (Entry)

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Race (Race55Source.zp)

open Tile.Construction.Native.QT (rhoPow)

section Spelling

end Spelling

section Lane

open Tile.Construction.Family.FamNativeIntake (AffineFrame laneFrame)

open Tile.Construction.Model.ServiceInstallLayout (incoming opp destination_incoming gX gY rotSide)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Chain.RetentionCommit (at_)

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

theorem rotSide_vertical (d : Side) : rotSide d ((0, 0, -14) : Tile.Construction.Model.Scale.Pt) =
    (0, 0, -14) := by
  fin_cases d <;> rfl

end Lane

section Readers

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

variable {L : Type} [DecidableEq L] {U : System 3 L}

end Readers

end Tile.Construction.Return.RetResidue



end

-- source: Tile.Construction.Passes.Delay.DepositSignature
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositSignature

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositBoundaryEncoding

theorem old_excursion_start (ph : Nat) (bit first final : Bool) :
    ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints 31 0 ph bit first final =
      (31,2,0) :: (32,2,0) :: rest := by
  have hc : ∃ rest, Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionCorners 31 0
      (Tile.Construction.Passes.Delay.StructuralRouteGeometry.depositOffset ph) bit first final =
      (31,2,0) :: (34,2,0) :: rest := by
    cases first <;> cases final <;> exact ⟨_,rfl⟩
  obtain ⟨rest,hc⟩ := hc
  rw [Tile.Construction.Passes.Delay.StructuralRouteGeometry.excursionPoints,
    Tile.Construction.Passes.Delay.PrefixGeometry.polyline_cleanCorners,hc]
  simp only [Tile.Construction.Passes.Fan.StructuralGuide.polyline]
  norm_num [Tile.Construction.Passes.Fan.StructuralGuide.axisSegment,List.range_succ]

theorem oldPoints_start (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) :
    ∃ rest, Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a = (31,2,0) :: (32,2,0) ::
        rest := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨rest,hr⟩ := old_excursion_start ph b f z
  unfold Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
  simp only [hk,Tile.Construction.Passes.Delay.StructuralRouteGeometry.prefixPoints]
  cases z <;> simp only [Bool.false_eq_true,↓reduceIte,hr,List.cons_append]
  all_goals exact ⟨_,rfl⟩

/-- Every old deposit-prefix physical type has a signature face. At zero
the distinct east output supplies it; elsewhere the incoming rule does. -/
theorem oldTyped_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (n : Nat),
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixTile a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a) 31 0 i e =
        some (.route a.1 a.2.1 (Tile.Construction.Passes.Delay.DepositRepairStock.key a)
            (.excursionEdge n)) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  by_cases hz : i.val = 0
  · obtain ⟨rest,hs⟩ := oldPoints_start a
    have hn : i.val + 1 < (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints
        a).length := by
      simp only [hs,List.length_cons]
      omega
    have hh : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i = (31,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hnext : Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a)
        ⟨i.val+1,hn⟩ = (32,2,0) := by
      simp [Tile.Construction.Passes.Delay.StructuralRoutePrefix.point,hs,hz]
    have hin : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i) = ym := by
      simp [hh,Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior,hz,
          Tile.Construction.Passes.Fan.StructuralGuide.toward,ym]
    have hout : Tile.Construction.Passes.Fan.StructuralGuide.toward
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
        (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
            (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) ⟨i.val+1,hn⟩) = xp := by
      rw [hh,hnext]
      rfl
    simp only [hz,Nat.zero_add] at hn hout
    refine ⟨xp,0,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i xp = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,hin,
      if_neg (by decide : xp ≠ ym),hz,Nat.zero_add,dif_pos hn,hout,if_pos rfl,
      Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk,hz,ite_true]
  · refine ⟨Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.point
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) i)
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prior
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0) i),i.val-1,?_⟩
    change Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile
        (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a) (31,1,0)
      (.resetStart a.1 a.2.1 (.live (Tile.Construction.Passes.Delay.DepositRepairStock.key a)))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a))
      (Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixFinal a.1 a.2.1
          (Tile.Construction.Passes.Delay.DepositRepairStock.key a)) i _ = _
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.serialTile,if_pos rfl,if_neg hz]
    simp only [Tile.Construction.Passes.Delay.StructuralRoutePrefix.prefixEdge,hk]

theorem oldTile_dlyx_face (a : Tile.Construction.Passes.Delay.DepositRepairStock.Params) (j : Fin 4)
    (i : Fin (Tile.Construction.Passes.Delay.DepositRepairStock.oldPoints a).length) :
    ∃ (e : Direction 3) (ph : Nat) (b f z : Bool) (n : Nat),
      Tile.Construction.Passes.Delay.DepositRepairStock.key a = .deposit ph b f z ∧
      Tile.Construction.Passes.Delay.DepositRepairStock.oldTile a j i e =
        some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
            (.excursion a.1 a.2.1 ph b f z n) j) := by
  obtain ⟨ph,b,f,z,hk⟩ := Tile.Construction.Passes.Delay.DepositRepairStock.key_deposit a
  obtain ⟨e,n,he⟩ := oldTyped_dlyx_face a i
  refine ⟨(Tile.Construction.Family.FrameAction.standard String).rotDir j e,ph,b,f,z,n,hk,?_⟩
  simp only [Tile.Construction.Passes.Delay.DepositRepairStock.oldTile,
      Tile.Construction.Passes.Delay.DepositRepairStock.renderTile,
    GlueLift.liftTile_apply,Tile.Construction.Family.FrameAction.rotateTile_apply,
        Equiv.symm_apply_apply,
    he,Option.map_some]
  simp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
      Tile.Construction.Passes.Delay.Spelling.spell,
    Tile.Construction.Family.FrameAction.standard_rotLabel,
        Tile.Construction.Family.FrameAction.tagAdd,Equiv.coe_fn_mk,zero_add,
    Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery,
        Tile.Construction.Passes.Delay.DepositProbeTailBoundary.querySpell,hk]

theorem E_has_dlyx (t : PhysicalTile 3 String) (ht : t ∈
    Tile.Construction.Passes.Delay.DepositRepairStock.E) :
    ∃ (e : Direction 3) (μ : Mode) (p : Parity) (ph : Nat) (b f z : Bool)
      (n : Nat) (j : Fin 4),
      t e = some (Tile.Construction.Passes.Delay.DepositProbeTailBoundary.framedQuery
          (.excursion μ p ph b f z n) j) := by
  obtain ⟨a,j,i,rfl⟩ := (Tile.Construction.Passes.Delay.DepositRepairStock.mem_E_iff t).mp ht
  obtain ⟨e,ph,b,f,z,n,_,he⟩ := oldTile_dlyx_face a j i
  exact ⟨e,a.1,a.2.1,ph,b,f,z,n,j,he⟩

end Tile.Construction.Passes.Delay.DepositSignature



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

theorem offN_eq (k : Fin 55) : offN k.val = apexOff k := by
  unfold offN apexOff
  by_cases h : k.val ≤ 18
  · simp [h]
  · simp [h, k.isLt]

/-- The bridge cells (and the centre) are distinct. -/
theorem offN_inj {a b : ℕ} (ha : a ≤ 55) (hb : b ≤ 55) (h : offN a = offN b) : a = b := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  unfold offN at h0 h1
  split_ifs at h0 h1 <;> simp_all <;> omega

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

end Bridge

end Tile.Construction.Intake.TailRuns



end

-- source: Tile.Construction.Seed.Seed
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Seed

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Seed.MacroSeedValid Tile.Construction.Seed.MacroSeedGlue

open Tile.Construction.Seed.Inventory

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositCatalogForeign

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

attribute [local irreducible] E N starInventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

/-- Whole physical deletion is impossible for any family whose actual
face classifier excludes every framed excursion signature. -/
theorem foreign_not_E (F : Tile.Construction.Family.Family String) (hF : Foreign F)
    (t : PhysicalTile 3 String) (ht : t ∈ F.stock) : t ∉ E := by
  intro hE
  obtain ⟨e,μ,p,ph,b,f,z,n,j,hface⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx t
      hE
  have hm : t ∈ F.fibre e (some (framedQuery (.excursion μ p ph b f z n) j)) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨ht,hface⟩
  rw [hF.1 (.excursion μ p ph b f z n) j e] at hm
  exact Finset.notMem_empty t hm

end Tile.Construction.Seed.Seed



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

-- source: Tile.Construction.Passes.Lift.SemanticWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SemanticWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Spelling

attribute [local irreducible] Tile.Construction.Platform.TileNumbering.platform

theorem station_head (T : System 3 String) (u : Position 3) (s : State) (b : Bool) :
    (station T u s b).head? = some (first T u s b) := rfl

end Tile.Construction.Passes.Lift.SemanticWord



end

-- source: Tile.Construction.Native.ApexGeometryReduction
section

set_option autoImplicit false

namespace Tile.Construction.Native.ApexGeometryReduction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side Cell)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Native.IntakeSeparation (apexLocal)

open Tile.Construction.Intake.TailConcrete (apexOff)

open Tile.Construction.Model.PayloadScale (r5C r5M)

open Tile.Construction.Model.ServiceInstallLayout (incoming)

open Tile.Construction.Prefix.ReaderRetFrame (qFrame)

open Tile.Construction.Native.ProbeTailLawU (refP5)

/-- Existing scale arithmetic supplies this bound uniformly, including n=0. -/
theorem native_height_lower (n : ℕ) : 16 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have h := Tile.Construction.Model.Scale.passRows_add_le_height n
      (Tile.Construction.Model.Scale.widths n).1 (Tile.Construction.Model.Scale.widths n).2
  change Tile.Construction.Model.Scale.passRows n + 16 ≤
      Tile.Construction.Model.Scale.heightR5 n at h
  omega

end Tile.Construction.Native.ApexGeometryReduction



end

-- source: Tile.Construction.Chain.SourceMembership
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ChainStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen (CKind chainTmpl)

open Tile.Construction.Chain.Chain (Entry dec mv atL pm route walkMoves)

/-- Every role is in the actual installed structural base before framing. -/
theorem role_mem_base (r : Role) : faces r ∈
    Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock _).mpr
  apply Or.inr
  apply Or.inr
  apply (Tile.Construction.FrameZero.Core.mem_core_stock _).mpr
  cases r with
  | inl r =>
      apply Or.inr
      apply Or.inl
      change Tile.Construction.Prefix.WorkingReset.faces r ∈
          Tile.Construction.Prefix.WorkingReset.recipe.family.stock
      rw [Tile.Construction.Prefix.Index.Recipe.family_stock]
      exact Tile.Construction.Prefix.WorkingReset.recipe.mem_stock_iff.mpr ⟨r, rfl⟩
  | inr r =>
      cases r with
      | inl r =>
          have hr : Tile.Construction.Prefix.Return.faces r ∈
              Tile.Construction.Prefix.Return.family.stock := by
            change Tile.Construction.Prefix.Return.faces r ∈
                Tile.Construction.Prefix.Return.recipe.family.stock
            rw [Tile.Construction.Prefix.Index.Recipe.family_stock]
            exact (Tile.Construction.Prefix.Return.mem_stock_iff
                (Tile.Construction.Prefix.Return.faces r)).mpr ⟨r, rfl⟩
          change _ ∨ _ ∨ Tile.Construction.Prefix.Return.faces r ∈
              Tile.Construction.Prefix.Return.family.stock ∨ _
          exact Or.inr (Or.inr (Or.inl hr))
      | inr r =>
          have hr : Tile.Construction.Prefix.SealLN.faces r ∈
              Tile.Construction.Prefix.SealLN.family.stock := by
            with_reducible exact ((Tile.Construction.Prefix.SealLN.mem_stock_iff
                (Tile.Construction.Prefix.SealLN.faces r)).mpr ⟨r, rfl⟩)
          change _ ∨ _ ∨ _ ∨ Tile.Construction.Prefix.SealLN.faces r ∈
              Tile.Construction.Prefix.SealLN.family.stock ∨ _
          exact Or.inr (Or.inr (Or.inr (Or.inl hr)))

end Tile.Construction.Passes.Lift.ChainStock



end

-- source: Tile.Construction.Probe.TailSim
section

set_option autoImplicit false

namespace Tile.Construction.Probe.TailSim

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver

open Tile.Construction.Prefix.ProbeTailDrivers

open Tile.Construction.Chain.Chain (Entry Cell cellPos addCell col dec mv atE atL)

open Tile.Construction.Prefix.Q6serGen (Parity PState pdelta pHead)

theorem zipWith_fst {α β γ δ : Type} (h : α → γ) (g : α → β → δ) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (List.zipWith (fun a b => (h a, g a b)) l1 l2).map Prod.fst = l1.map h
  | [], [], _ => rfl
  | a :: l1, b :: l2, hl => by
      simp only [List.zipWith_cons_cons, List.map_cons, List.cons.injEq, true_and]
      exact zipWith_fst h g l1 l2 (by simpa using hl)
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

theorem roles_length (k : Tile.Construction.Prefix.Q6serGen.CKind) (hk : k ≠ .X) :
    (Tile.Construction.Prefix.Q6serGen.chainTmpl k).length =
        (Tile.Construction.Passes.Lift.ChainStock.roles k).length := by
  have h := congrArg List.length (Tile.Construction.Passes.Lift.ChainStock.chain_source k hk)
  simpa only [List.length_map] using h

/-- A chain piece has the cells of the numeric piece. -/
theorem pmS_pos (s : Fin 4) (x : Tile.Construction.Prefix.Q6serGen.CKind × ℤ) (hx : x.1 ≠ .X) :
    (pmS s x).map Prod.fst = (Tile.Construction.Chain.Chain.pm x).map Prod.fst := by
  unfold pmS
  rw [zipWith_fst (fun c => cellPos (addCell (col x.2) c))
    (fun _ r => renderS s (Tile.Construction.Passes.Lift.ChainStock.faces r))]
  · simp only [Tile.Construction.Chain.Chain.pm, mv, atL, List.map_map, Function.comp_def]
    rfl
  · rw [List.length_map]
    exact roles_length x.1 hx

theorem routeS_pos (s : Fin 4) :
    ∀ pieces : List (Tile.Construction.Prefix.Q6serGen.CKind × ℤ), (∀ x ∈ pieces, x.1 ≠ .X) →
      (routeS s pieces).map Prod.fst = (Tile.Construction.Chain.Chain.route pieces).map Prod.fst
  | [], _ => rfl
  | x :: r, h => by
      simp only [routeS, Tile.Construction.Chain.Chain.route, List.map_append]
      rw [pmS_pos s x (h x List.mem_cons_self),
        routeS_pos s r (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem mtail_ne_X (n : ℕ) : ∀ x ∈ Tile.Construction.Chain.Chain.mtail n, x.1 ≠ .X := by
  induction n with
  | zero => simp [Tile.Construction.Chain.Chain.mtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih x hx

theorem qtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ Tile.Construction.Chain.Chain.qtail c n,
    x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.qtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c + 1) x hx

theorem wtail_ne_X (n : ℕ) (c : ℤ) : ∀ x ∈ Tile.Construction.Chain.Chain.wtail c n,
    x.1 ≠ .X := by
  induction n generalizing c with
  | zero => simp [Tile.Construction.Chain.Chain.wtail]
  | succ n ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih (c - 1) x hx

/-- **The structural chain has the cells of the numeric chain.** -/
theorem walkMovesS_pos (s : Fin 4) (n m : ℕ) :
    (walkMovesS s n m).map Prod.fst = (Tile.Construction.Chain.Chain.walkMoves n m).map
        Prod.fst := by
  apply routeS_pos
  intro x hx
  simp only [List.mem_cons, List.mem_append] at hx
  rcases hx with rfl | rfl | hx | hx | hx
  · simp
  · simp
  · exact mtail_ne_X n x hx
  · exact qtail_ne_X n 2 x hx
  · exact wtail_ne_X m n x hx

end Tile.Construction.Probe.TailSim



end

-- source: Tile.Construction.Probe.RetForeign
section

set_option autoImplicit false

namespace Tile.Construction.Probe.RetForeign

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Labels.LabelHead

variable {code : CanonicalTargetCode 2} (hcode : code.Valid) (hseed : code.seed.length = 1)
  (context : Tile.Construction.Prefix.Source.ReceiverContext code)

/-- A pass places only (translated) template tiles. -/
theorem passSchedule_tiles {S : System 3 String}
    (D : Tile.Construction.Passes.Driver.Driver 3 String) (P : PhysicalTile 3 String → Prop)
    (h : ∀ s b, ∀ m ∈ D.template s b, P m.2) :
    ∀ (q : D.State) (w : List Bool), ∀ pl ∈ D.passSchedule S q w, P pl.tile := by
  intro q w
  induction w generalizing q with
  | nil => intro pl hpl; simp [Tile.Construction.Passes.Driver.Driver.passSchedule] at hpl
  | cons b w ih =>
      intro pl hpl
      rw [Tile.Construction.Passes.Driver.Driver.passSchedule_cons, List.mem_append] at hpl
      rcases hpl with hpl | hpl
      · unfold Tile.Construction.Passes.Driver.Driver.stationSchedule
          Tile.Construction.Passes.Driver.Driver.placed at hpl
        simp only [List.map_map, List.mem_map, Function.comp_apply] at hpl
        obtain ⟨m, hm, rfl⟩ := hpl
        exact h q b m hm
      · exact ih _ pl hpl

end Tile.Construction.Probe.RetForeign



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

section Layout

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Layout

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every tile of the final state of an actual history is an initial seed
tile or the tile of one of its noninitial occurrences, at that cell. -/
theorem final_seed_or_occurrence {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source)
    {p : Position 3} {t : TileType 3 (GluePort String)} (h : source.1 p = some t) :
    (simulator code hcode hseed).seed p = some t ∨
      ∃ o : history.NonseedOccurrence,
        (history.placement o).position = p ∧ (history.placement o).tile = t := by
  cases history with
  | finite placements run =>
    rcases run.start_value_or_exists_placement _ h with hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
      right
      refine ⟨i,?_,?_⟩
      · change (placements.get i).position = p
        rw [hi]; exact hpos
      · change (placements.get i).tile = t
        rw [hi]; exact htile
  | omega src trace finish_eq =>
    rw [← finish_eq,System.OmegaSequence.limitState_val] at h
    obtain ⟨stage,hstage⟩ := (src.limitRaw_eq_some_iff (simulator code hcode hseed) p t).mp h
    rcases (trace.prefixRun stage).start_value_or_exists_placement _ hstage with
      hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements at hmem
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hmem
      right
      refine ⟨(i.val : Nat),?_,?_⟩
      · change (trace.placement i.val).position = p
        rw [hi]; exact hpos
      · change (trace.placement i.val).tile = t
        rw [hi]; exact htile

/-- The slice embedding is injective (it has a left inverse). -/
theorem embed_injective : Function.Injective (Tile.Construction.Encoding.GridLayout.slice.embed) :=
  Tile.Construction.Encoding.GridLayout.slice.project_embed.injective

end

end Tile.Construction.Invariant.RootOwnership



end

-- source: Tile.Construction.Progress.OwnerDescent
section

set_option autoImplicit false

namespace Tile.Construction.Progress.OwnerDescent

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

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

theorem selectDescent_init (y : Position 2) (s : AuthSource code hcode hseed)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : SelectDescent y s) : ClaimOf y s := by
  cases s with
  | receiver context role =>
    cases role <;> first | exact h.elim | exact hP.elim | exact hP
  | selectStation role choice => exact h.elim
  | selectReturn role choice => exact h.elim
  | dispatch role => exact h.elim
  | outgoing role => exact h.elim

theorem selectDescent_edge (y : Position 2) (ref :
    Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : SelectDescent y t) : ClaimOf y t ∨ SelectDescent y s := by
  cases hedge with
  | receiver context before after edge =>
    cases edge <;> first
      | exact (hP : False).elim
      | exact Or.inl hP
      | exact Or.inr hP
  | receiverSelect context index after last word side parity frame column first =>
    right
    change after.word.sender = y at hP
    change context.receiver = y
    rw [word] at hP
    exact hP
  | selectStation before after oldChoice newChoice edge choice =>
    right
    change after.word.sender = y at hP
    change before.word.sender = y
    cases edge with
    | serial word => rw [word]; exact hP
    | pending refinement next =>
      obtain ⟨word,-⟩ := refinement
      rw [word]; exact hP
    | nextColumn word => rw [word]; exact hP
  | selectReset before after choice edge =>
    right
    change after.word.sender = y at hP
    change before.word.sender = y
    rw [edge.1]; exact hP
  | selectReturn before after choice edge =>
    right
    change after.word.sender = y at hP
    change before.word.sender = y
    rw [edge.1]; exact hP
  | selectDispatch => exact (hP : False).elim
  | dispatch => exact (hP : False).elim
  | dispatchOutgoing => exact (hP : False).elim
  | outgoing => exact (hP : False).elim
  | outgoingReceiver => exact (hP : False).elim

theorem claimOf_inv {y : Position 2} {s : AuthSource code hcode hseed} (hs : ClaimOf y s) :
    ∃ context : ReceiverContext code, s = .receiver context .claim ∧ context.receiver = y := by
  cases s with
  | receiver context role =>
    cases role <;> first | exact (hs : False).elim | exact ⟨context,rfl,hs⟩
  | selectStation => exact (hs : False).elim
  | selectReturn => exact (hs : False).elim
  | dispatch => exact (hs : False).elim
  | outgoing => exact (hs : False).elim

section State

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

end State

section Owner

open Tile.Construction.Passes.Out.OutgoingSource

end Owner

theorem postDescent_init (y : Position 2) (s : AuthSource code hcode hseed)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : PostDescent y s) : ReturnOf y s := by
  cases s with
  | receiver context role => exact (hP : False).elim
  | selectStation role choice => exact h.elim
  | selectReturn role choice => exact hP
  | dispatch role => exact h.elim
  | outgoing role => exact h.elim

theorem postDescent_edge (y : Position 2)
    (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : PostDescent y t) : ReturnOf y t ∨ PostDescent y s := by
  cases hedge with
  | receiver => exact (hP : False).elim
  | receiverSelect => exact (hP : False).elim
  | selectStation => exact (hP : False).elim
  | selectReset => exact Or.inl hP
  | selectReturn => exact Or.inl hP
  | selectDispatch before choice after root phase column trace piece body last word sender =>
    right
    change after.owner = y at hP
    change before.word.sender = y
    rw [dispatch_owner_root,piece] at hP
    rw [← sender]
    exact hP
  | dispatch before after edge =>
    right
    change after.owner = y at hP
    change before.owner = y
    rw [dispatch_successor_owner edge]; exact hP
  | dispatchOutgoing before after edge =>
    right
    change after.owner = y at hP
    change before.owner = y
    rw [dispatch_outgoing_owner edge]; exact hP
  | outgoing before after edge =>
    right
    change after.owner = y at hP
    change before.owner = y
    rw [outgoing_successor_owner edge]; exact hP
  | outgoingReceiver => exact (hP : False).elim

theorem returnOf_inv {y : Position 2} {s : AuthSource code hcode hseed} (hs : ReturnOf y s) :
    ∃ role choice, s = .selectReturn role choice ∧ role.word.sender = y := by
  cases s with
  | selectReturn role choice => exact ⟨role,choice,rfl,hs⟩
  | receiver => exact (hs : False).elim
  | selectStation => exact (hs : False).elim
  | dispatch => exact (hs : False).elim
  | outgoing => exact (hs : False).elim

section State2

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

/-- Owner-`y` dispatch material has an earlier owner-`y` SELECT return. -/
theorem dispatch_selectPresent {ancestry : AuthenticatedAncestry raw} {y : Position 2}
    {child : history.NonseedOccurrence}
        {role : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (hreg : (ancestry.registration child).source = .dispatch role) (hy : role.owner = y) :
    SelectPresent ancestry y := by
  have hP : PostDescent y (ancestry.registration child).source := by rw [hreg]; exact hy
  obtain ⟨c,-,hQ⟩ := exists_ancestor (postDescent_init y) (postDescent_edge y) ancestry child hP
  obtain ⟨r,ch,hr,hs⟩ := returnOf_inv hQ
  exact ⟨c,Or.inr ⟨r,ch,hr,hs⟩⟩

/-- Owner-`y` outgoing material has an earlier owner-`y` SELECT return. -/
theorem outgoing_selectPresent {ancestry : AuthenticatedAncestry raw} {y : Position 2}
    {child : history.NonseedOccurrence}
        {role : Tile.Construction.Passes.Out.OutgoingSource.Occurrence}
    (hreg : (ancestry.registration child).source = .outgoing role) (hy : role.owner = y) :
    SelectPresent ancestry y := by
  have hP : PostDescent y (ancestry.registration child).source := by rw [hreg]; exact hy
  obtain ⟨c,-,hQ⟩ := exists_ancestor (postDescent_init y) (postDescent_edge y) ancestry child hP
  obtain ⟨r,ch,hr,hs⟩ := returnOf_inv hQ
  exact ⟨c,Or.inr ⟨r,ch,hr,hs⟩⟩

end State2

end

end Tile.Construction.Progress.OwnerDescent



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

/-- Every structural CHAIN move is a lane-box point (`walkMovesS_pos`,
`walk_key`, `Tile.Construction.Native.Writers.chain_inBox`). -/
theorem walk_inBox (n : ℕ) (s : Fin 4) {mv : Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (h : mv ∈ Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS s
        (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)) :
    Tile.Construction.Chain.RegionOwned.InLaneBox n (Tile.Construction.Model.PayloadScale.r5C n) 0
        mv.1 := by
  have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS s
      (Tile.Construction.Model.PayloadScale.r5C n)
      (Tile.Construction.Model.PayloadScale.r5M n)).map Prod.fst := List.mem_map_of_mem h
  rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
  obtain ⟨e,he,hk⟩ := Tile.Construction.Probe.RegionBounds.walk_key hmv'
  have hbox := (Tile.Construction.Native.Writers.chain_inBox he).1
  have hpt : mv.1 = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
    rw [← hk, ← heq]
    funext i
    fin_cases i <;> rfl
  rw [hpt]
  exact hbox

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

-- source: Tile.Construction.Progress.ReceiverIdentity
section

set_option autoImplicit false

namespace Tile.Construction.Progress.ReceiverIdentity

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.OwnerDescent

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

section State

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

end State

/-- The HEAD site depends only on the receiver block and the side. -/
theorem headPosition_eq {c₁ c₂ : ReceiverContext code} (hr : c₁.receiver = c₂.receiver)
    (hs : c₁.side = c₂.side) : c₁.headPosition = c₂.headPosition := by
  unfold ReceiverContext.headPosition ReceiverContext.place
  rw [hr,hs]

/-- **Context identity.** In a finite actual history, receiver material of two
contexts with the same receiver block and side belongs to the same context. -/
theorem context_unique {st : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState
      placements st}
    {raw : RawSkeleton (SourceHistory.finite placements run)}
    (ancestry : AuthenticatedAncestry raw)
    {o₁ o₂ : (SourceHistory.finite placements run).NonseedOccurrence}
    {c₁ c₂ : ReceiverContext code} {r₁ : ReceiverRole hcode hseed c₁}
    {r₂ : ReceiverRole hcode hseed c₂}
    (h₁ : (ancestry.registration o₁).source = .receiver c₁ r₁)
    (h₂ : (ancestry.registration o₂).source = .receiver c₂ r₂)
    (hr : c₁.receiver = c₂.receiver) (hs : c₁.side = c₂.side) : c₁ = c₂ := by
  obtain ⟨a,-,⟨col₁,idx₁,ha,-⟩,-,hpa,-⟩ := receiver_head_root ancestry h₁
  obtain ⟨b,-,⟨col₂,idx₂,hb,-⟩,-,hpb,-⟩ := receiver_head_root ancestry h₂
  have hab : a = b := finite_occurrence_eq_of_position
    (hpa.trans ((headPosition_eq hr hs).trans hpb.symm))
  subst hab
  rw [ha] at hb
  simp only [AuthSource.receiver.injEq] at hb
  exact hb.1

end

end Tile.Construction.Progress.ReceiverIdentity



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

/-- Owner-`y` RET/CD material forces an actual claim of `y`. -/
theorem claimPresent_of_retCd {source : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) {o : history.NonseedOccurrence}
    {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hreg : (ancestry.registration o).source = .receiver c r) (hr : ¬IsIntake r ∨ IsClaim r) :
    ClaimPresent ancestry c.receiver := by
  have hP : SelectDescent c.receiver (ancestry.registration o).source := by
    rw [hreg]
    cases r <;> first | rfl | exact (hr.elim (fun h => h trivial) (fun h => h.elim))
  obtain ⟨a,-,hQ⟩ := exists_ancestor (selectDescent_init c.receiver)
    (selectDescent_edge c.receiver) ancestry o hP
  obtain ⟨context,ha,hy⟩ := claimOf_inv hQ
  exact ⟨a,context,ha,hy⟩

theorem embed_eq_of_cube {n : ℕ} {p : Position 3} {a b : Position 2}
    (ha : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
        Tile.Construction.Encoding.GridLayout.slice.embed a)
    (hb : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
        Tile.Construction.Encoding.GridLayout.slice.embed b) : a = b :=
  embed_injective (ha.symm.trans hb)

/-- **Case §2.2** from its residuals. -/
theorem caseHeadNoClaim_of (h1 : code.temperature = 1)
    (envelope : RegistrationEnvelope code hcode hseed)
    (stock : IntakeStock code hcode hseed) (functional : IntakeFunctional code hcode hseed)
    (claimSite : ClaimSiteUnique code hcode hseed)
    (parents : IntakeParents code hcode hseed) (sides : SidesDisjoint code hcode hseed)
    (seedR : SeedIntake code hcode hseed) (exportR : ForeignExportIntake code hcode hseed) :
    CaseHeadNoClaim code hcode hseed := by
  classical
  intro st placements run raw ancestry materials y t hdemand
      ⟨⟨child,c,role,hreg,hy⟩,hnoclaim,hnosel⟩
  subst hy
  have hund : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1
      c.receiver = none :=
    (Tile.Construction.Progress.DemandSupport.demand_support _ _ _
        (by rw [CanonicalTargetCode.system_temperature]; exact h1)
      hdemand).2.1
  have hstock := stock st placements run raw ancestry materials child c role hreg hnoclaim hnosel
      hund
  have hfun := functional st placements run raw ancestry materials child c role hreg hnoclaim hnosel
      hund
  have hclaimSite := claimSite st placements run raw ancestry materials child c role hreg hnoclaim
      hnosel hund
  have hpar := parents st placements run raw ancestry materials child c role hreg hnoclaim hnosel
      hund
  have hsides := sides st placements run raw ancestry materials child c role hreg hnoclaim hnosel
      hund
  have hseedR := seedR st placements run raw ancestry materials child c role hreg hnoclaim hnosel
      hund
  have hexport := exportR st placements run raw ancestry materials child c role hreg hnoclaim hnosel
      hund
  -- every intake site is in B(c.receiver)
  have hcubeR : ∀ r : ReceiverRole hcode hseed c,
      Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) r.move.1 =
        Tile.Construction.Encoding.GridLayout.slice.embed c.receiver :=
    fun r => Tile.Construction.Intake.ReceiverCube.receiverCube c r
  -- the occupant classification
  have occupant : ∀ r ∈ intakeRoles hcode hseed c, ∀ τ, st.1 r.move.1 = some τ →
      τ = r.move.2 ∧ ¬IsClaim r := by
    intro r hr τ hτ
    rcases final_seed_or_occurrence (SourceHistory.finite placements run) hτ with
        hsp | ⟨o,hpos,htile⟩
    · rcases hseedR r hr with hn | ⟨hnc,hs⟩
      · rw [hn] at hsp; cases hsp
      · rw [hs] at hsp
        exact ⟨(Option.some.inj hsp).symm,hnc⟩
    · have hnode := (ancestry.registration o).node_eq
      have henv := envelope st (SourceHistory.finite placements run) raw ancestry materials o
      have hcubeP : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          ((SourceHistory.finite placements run).placement o).position =
            Tile.Construction.Encoding.GridLayout.slice.embed c.receiver := by
        rw [hpos]; exact hcubeR r
      generalize hs : (ancestry.registration o).source = s at hnode henv
      cases s with
      | receiver c' r' =>
        have hmv : r'.move.1 = r.move.1 := by
          have := congrArg Prod.fst hnode
          simp only [AuthSource.move] at this
          rw [this,hpos]
        have hrecv : c'.receiver = c.receiver :=
          embed_eq_of_cube (hmv ▸ Tile.Construction.Intake.ReceiverCube.receiverCube c' r')
              (hcubeR r)
        have hnotclaim : IsIntake r' ∧ ¬IsClaim r' := by
          by_contra hbad
          apply hnoclaim
          rw [← hrecv]
          refine claimPresent_of_retCd ancestry hs ?_
          by_cases hi : IsIntake r'
          · exact Or.inr (by by_contra hc; exact hbad ⟨hi,hc⟩)
          · exact Or.inl hi
        by_cases hside : c'.side = c.side
        · have hcc := context_unique ancestry hs hreg hrecv hside
          subst hcc
          have hr'mem := mem_intakeRoles c' r' hnotclaim.1
          have htt : r'.move.2 = r.move.2 := hfun r' hr'mem r hr hmv
          have ht := congrArg Prod.snd hnode
          simp only [AuthSource.move] at ht
          rw [htile] at ht
          refine ⟨ht.symm.trans htt,?_⟩
          intro hrc
          have hsite : r'.move.1 = (ReceiverRole.claim : ReceiverRole hcode hseed c').move.1 := by
            rw [hmv]
            cases r <;> first | exact hrc.elim | rfl
          exact hnotclaim.2 (hclaimSite r' hr'mem hsite)
        · exact absurd hmv.symm (hsides o c' r' hs hrecv hside hnotclaim.1 hnotclaim.2 r hr)
      | selectStation sr ch =>
        exfalso
        rcases henv with hin | ⟨hf,-⟩
        · by_cases ho : sr.word.sender = c.receiver
          · exact hnosel ⟨o,Or.inl ⟨sr,ch,hs,ho⟩⟩
          · exact ho (embed_eq_of_cube hin hcubeP)
        · exact hf
      | selectReturn sr ch =>
        exfalso
        rcases henv with hin | ⟨hf,-⟩
        · by_cases ho : sr.word.sender = c.receiver
          · exact hnosel ⟨o,Or.inr ⟨sr,ch,hs,ho⟩⟩
          · exact ho (embed_eq_of_cube hin hcubeP)
        · exact hf
      | dispatch dr =>
        exfalso
        rcases henv with hin | ⟨hf,-⟩
        · by_cases ho : dr.owner = c.receiver
          · exact hnosel (dispatch_selectPresent hs ho)
          · exact ho (embed_eq_of_cube hin hcubeP)
        · exact hf
      | outgoing orr =>
        by_cases ho : orr.owner = c.receiver
        · exact (hnosel (outgoing_selectPresent hs ho)).elim
        · obtain ⟨hnc,ht⟩ := hexport o orr hs ho r hr hpos
          rw [htile] at ht
          exact ⟨ht,hnc⟩
  -- compatibility, the missing claim, and absent-entry parents
  have hcompat : Tile.Construction.Progress.FirstMissing.Compatible st.1
      (intakeScript hcode hseed c) := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    rcases hval : st.1 r.move.1 with _ | τ
    · exact Or.inl rfl
    · exact Or.inr (by rw [(occupant r hr τ hval).1])
  have hmissing : ∃ a ∈ intakeScript hcode hseed c, st.1 a.1 ≠ some a.2 := by
    have hcm := mem_intakeRoles c (.claim : ReceiverRole hcode hseed c) trivial
    refine ⟨(ReceiverRole.claim : ReceiverRole hcode hseed c).move,List.mem_map_of_mem hcm,?_⟩
    intro hpresent
    exact (occupant _ hcm _ hpresent).2 trivial
  have hstock' : ∀ a ∈ intakeScript hcode hseed c, a.2 ∈ (simulator code hcode hseed).tileSet := by
    intro a ha
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact hstock a ha
  -- the HEAD entry is present
  have hheadPresent : ∀ r : ReceiverRole hcode hseed c, IsHeadRole r →
      st.1 r.move.1 = some r.move.2 := by
    intro r hhr
    obtain ⟨h,-,⟨col,idx,hq,hcol,hidx⟩,-⟩ := receiver_head_root ancestry hreg
    have hnode := (ancestry.registration h).node_eq
    rw [hq] at hnode
    have hpres := (SourceHistory.finite placements run).nodeAtFinal h
    cases r with
    | q6 col' idx' =>
      obtain ⟨hc',hi'⟩ := hhr
      have hcc : col' = col := Fin.ext (hc'.trans hcol.symm)
      subst hcc
      have hii : idx' = idx := Fin.ext (hi'.trans hidx.symm)
      subst hii
      simp only [AuthSource.move] at hnode
      rw [hnode]
      exact hpres
    | chain => exact hhr.elim
    | probe => exact hhr.elim
    | reset => exact hhr.elim
    | apex => exact hhr.elim
    | claim => exact hhr.elim
    | ret => exact hhr.elim
    | cd => exact hhr.elim
  have hlen : (intakeScript hcode hseed c).length = (intakeRoles hcode hseed c).length :=
    List.length_map _
  have hget : ∀ (i : Fin (intakeScript hcode hseed c).length),
      (intakeScript hcode hseed c).get i = ((intakeRoles hcode hseed c).get
          (Fin.cast hlen i)).move := by
    intro i
    unfold intakeScript
    first
      | (rw [List.get_map]; rfl)
      | (show (List.map ReceiverRole.move (intakeRoles hcode hseed c))[i.val] = _
         simp only [List.getElem_map]; rfl)
      | simp
  have hparent : ∀ i : Fin (intakeScript hcode hseed c).length,
      st.1 ((intakeScript hcode hseed c).get i).1 ≠ some ((intakeScript hcode hseed c).get i).2 →
        Tile.Construction.Progress.FirstMissing.ParentAt (simulator code hcode hseed) st.1
            (intakeScript hcode hseed c) i := by
    intro i hne
    rcases hpar (Fin.cast hlen i) with hh | ⟨e,j,hj,hpos,hbond⟩
    · rw [hget i] at hne
      exact (hne (hheadPresent _ hh)).elim
    · apply Tile.Construction.Progress.FirstMissing.parentAt_of_scriptParent
      refine ⟨e,Fin.cast hlen.symm j,hj,?_,?_⟩
      · rw [hget,hget]
        simpa using hpos
      · rw [hget,hget,Tile.Construction.Platform.Construction.simulator_temperature]
        exact hbond
  obtain ⟨a,ha,-,hcan⟩ := Tile.Construction.Progress.FirstMissing.first_missing_canAttach_of_absent
    (simulator code hcode hseed) st (intakeScript hcode hseed c) hstock' hparent hcompat hmissing
  obtain ⟨r,-,rfl⟩ := List.mem_map.mp ha
  exact ⟨r.move.1,r.move.2,hcubeR r,hcan⟩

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

theorem at_inj (n : ℕ) (D : Position 3) {w w' : Tile.Construction.Model.Scale.Pt}
    (h : at_ n D w = at_ n D w') :
    w = w' := by
  rw [← Tile.Construction.Model.ServiceModel.centred_at n D w, h,
      Tile.Construction.Model.ServiceModel.centred_at]

/-- Two band points turned by different sides differ. -/
theorem band_apart (k d : Fin 4) (hkd : k ≠ d) (u v : Tile.Construction.Model.Scale.Pt)
    (hu : Band u) (hv : Band v) :
    rotSide k u ≠ rotSide d v := by
  obtain ⟨ux, uy, uz⟩ := u
  obtain ⟨vx, vy, vz⟩ := v
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  simp only at hu1 hu2 hv1 hv2
  fin_cases k <;> fin_cases d <;> simp [rotSide] at hkd ⊢ <;> omega

/-- The centre is in no turned band. -/
theorem centre_not_band (k : Fin 4) (u : Tile.Construction.Model.Scale.Pt) (hu : Band u) :
    ((0, 0, -14) : Tile.Construction.Model.Scale.Pt) ≠ rotSide k u := by
  obtain ⟨ux, uy, uz⟩ := u
  obtain ⟨hu1, hu2⟩ := hu
  simp only at hu1 hu2
  fin_cases k <;> simp [rotSide] <;> omega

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

/-- A lane point with `q₀ ≤ 32L+17` and `q₁ < 17h+56` is in the turned band. -/
theorem lane_band (context : ReceiverContext code) (q : Position 3)
    (hx : q 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz code.tiles.length + 17)
    (hy : q 1 < 17 * Tile.Construction.Chain.RetentionHome.hz code.tiles.length + 56) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      context.place q = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
          context.receiver)
        (rotSide (opp context.side) u) := by
  refine ⟨_, ⟨?_, ?_⟩, place_eq_at context q⟩ <;> simp only [gX, gY] <;> omega

theorem q6_band (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.q6 column index)).1 =
        at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧ ((context.q6Moves column).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.q6Moves column, m = (context.q6Moves column).get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨⟨x0,x1⟩,⟨y0,y1⟩,⟨z0,z1⟩⟩ := q6Piece_bounds context.original.bits context.word_eq
    context.fields.fields_length column.val column.isLt hmv
  obtain ⟨c0,c1,c2⟩ := q6_station_coords context.original.bits.length column.val column.isLt mv.1
  have hlen : context.original.bits.length = Tile.Construction.Model.PayloadScale.r5C
      code.tiles.length + 2 := by
    rw [context.word_eq, ← receiverC_eq]
    exact context.fields.full_length
  have hcol := column.isLt
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  obtain ⟨-, -, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  apply lane_band
  · rw [c0]; unfold Tile.Construction.Chain.RetentionHome.Lz; push_cast [← hC]; omega
  · rw [c1]; omega

theorem chain_band (context : ReceiverContext code) (index : Fin context.chainMoves.length) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.chain index)).1 =
        at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧ (context.chainMoves.get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.chainMoves, m = context.chainMoves.get index :=
    ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  simp only [ReceiverContext.C,ReceiverContext.M,receiverC_eq,receiverM_eq] at hmv
  have hbox := walk_inBox _ _ hmv
  have hpos : mv.1 ∈ (Tile.Construction.Prefix.ProbeTailDrivers.walkMovesS context.side
      (Tile.Construction.Model.PayloadScale.r5C code.tiles.length)
          (Tile.Construction.Model.PayloadScale.r5M code.tiles.length)).map
        Prod.fst := List.mem_map_of_mem hmv
  rw [Tile.Construction.Probe.TailSim.walkMovesS_pos] at hpos
  obtain ⟨mv',hmv',heq⟩ := List.mem_map.mp hpos
  obtain ⟨e,he,hk⟩ := Tile.Construction.Probe.RegionBounds.walk_key hmv'
  have hpt : mv.1 = Tile.Construction.Intake.LaneExtra.keyPos e.1 := by
    rw [← hk, ← heq]
    funext i
    fin_cases i <;> rfl
  have hb := Tile.Construction.Probe.ScheduleIdx.chainIdx_bound _ _
      (Tile.Construction.Model.PayloadScale.r5M_le_r5C code.tiles.length)
    e he
  have hC := Tile.Construction.Model.PayloadScale.r5C_add_two code.tiles.length
  obtain ⟨-, hLh, hL, hh⟩ := Tile.Construction.Chain.RegionOwned.scale_facts code.tiles.length
  have hy := hbox.y_hi
  apply lane_band
  · rw [hpt, Tile.Construction.Intake.LaneExtra.keyPos_0]; unfold
      Tile.Construction.Chain.RetentionHome.Lz; push_cast [← hC]; omega
  · push_cast at hy; omega

/-- A complete-chronology position is in the band rectangle `q₀ ≤ 32L+1`, `q₁ ≤ 17h+55`
(`schedCell_bounds`, `schedCell_yz`). -/
theorem complete_band (n : ℕ) {p : Position 3}
    (hp : p ∈ (Tile.Construction.Probe.RowsRegionalComplete.completeSchedule
        Tile.Construction.Probe.Instance.probeSystem
      (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe n)).map
        (·.position)) :
    p 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 1 ∧ p 1 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 55 := by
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

theorem completeS_band (n : ℕ) (S : System 3 String) (s : Fin 4) {p : Position 3}
    (hp : p ∈ (Tile.Construction.Probe.TailSchedule.completeScheduleS S s
        (Tile.Construction.Model.PayloadScale.r5C n) (Tile.Construction.Model.PayloadScale.r5M n)
      (Tile.Construction.Seed.MacroSeedWord.seedProbe n)).map (·.position)) :
    p 0 ≤ 32 * Tile.Construction.Chain.RetentionHome.Lz n + 1 ∧ p 1 ≤ 17 *
        Tile.Construction.Chain.RetentionHome.hz n + 55 := by
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions S
      Tile.Construction.Probe.Instance.probeSystem] at hp
  exact complete_band n hp

theorem probe_band (context : ReceiverContext code) (row : Fin (context.height+1))
    (index : Fin (context.probeMoves hcode hseed row).length) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.probe row index)).1 =
        at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      ((context.probeMoves hcode hseed row).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.probeMoves hcode hseed row,
      m = (context.probeMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow : row.val < Tile.Construction.Probe.Word.val context.fields.ds + 1 := by
    have h := row.isLt
    simp only [ReceiverContext.height, receiverHeight_eq] at h
    rw [context.probe_eq, receiverProbe_eq, Tile.Construction.Intake.TailRuns.val_seedProbe]
    exact h
  have hmem : pl ∈ Tile.Construction.Probe.TailSchedule.completeScheduleS
      (simulator code hcode hseed) context.side
      context.C context.M context.fields.ds :=
    probe_mem_completeS _ _ _ _ _ row.val hrow pl hpl
  rw [show context.C = Tile.Construction.Model.PayloadScale.r5C _ from receiverC_eq _,
    show context.M = Tile.Construction.Model.PayloadScale.r5M _ from receiverM_eq _,
        context.probe_eq,
    receiverProbe_eq] at hmem
  obtain ⟨hx,hy⟩ := completeS_band _ _ _ (List.mem_map_of_mem hmem)
  exact lane_band context _ (by omega) (by omega)

theorem reset_band (context : ReceiverContext code) (row : Fin context.height)
    (index : Fin (context.resetMoves hcode hseed row).length) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.reset row index)).1 =
        at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      ((context.resetMoves hcode hseed row).get index).1 = _
  obtain ⟨m,hm,hmeq⟩ : ∃ m ∈ context.resetMoves hcode hseed row,
      m = (context.resetMoves hcode hseed row).get index := ⟨_,List.get_mem _ _,rfl⟩
  rw [← hmeq]
  unfold ReceiverContext.resetMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  have hrow := row.isLt
  simp only [ReceiverContext.C, ReceiverContext.M, receiverC_eq, receiverM_eq, context.probe_eq,
    receiverProbe_eq] at hpl
  simp only [ReceiverContext.height, receiverHeight_eq] at hrow
  rw [← Tile.Construction.Intake.TailRuns.val_seedProbe] at hrow
  have hmem := reset_mem_completeS _ _ _ _ _ _ hrow pl hpl
  obtain ⟨hx,hy⟩ := completeS_band _ _ _ (List.mem_map_of_mem hmem)
  exact lane_band context _ (by omega) (by omega)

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

theorem apex_band (context : ReceiverContext code) (index : Fin 55) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
          (.apex index)).1 =
        at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (rotSide (opp context.side) u) := by
  show ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      Position.translate (context.centre hcode hseed)
    (Tile.Construction.Return.RetNativeJ.rotP 2 context.side
        (Tile.Construction.Intake.TailConcrete.apexOff index)) = _
  have hoff := Tile.Construction.Native.ZoneTable.apexOff_bounds index
  have hz : Tile.Construction.Intake.TailConcrete.apexOff index 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  refine ⟨(Tile.Construction.Intake.TailConcrete.apexOff index 0,
      Tile.Construction.Intake.TailConcrete.apexOff index 1, -14),
    ⟨?_, ?_⟩, ?_⟩
  · dsimp only; omega
  · dsimp only; omega
  · rw [Position.translate, add_comm, ← Position.translate, context_centre,
      translate_centre_eq_at, rotP_flat context.side _ hz]

/-- **Every non-claim intake role is in its side's turned band.** -/
theorem intake_band (context : ReceiverContext code) (r : ReceiverRole hcode hseed context)
    (hi : IsIntake r) (hnc : ¬IsClaim r) :
    ∃ u : Tile.Construction.Model.Scale.Pt, Band u ∧
      r.move.1 = at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed
          context.receiver)
        (rotSide (opp context.side) u) := by
  cases r with
  | q6 column index => exact q6_band context column index
  | chain index => exact chain_band context index
  | probe row index => exact probe_band context row index
  | reset row index => exact reset_band context row index
  | apex index => exact apex_band context index
  | claim => exact (hnc trivial).elim
  | ret index => exact hi.elim
  | cd index => exact hi.elim

/-- The claim site is the centred point `(0,0,-14)`. -/
theorem claim_at (context : ReceiverContext code) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      at_ code.tiles.length (Tile.Construction.Encoding.GridLayout.slice.embed context.receiver)
          (0, 0, -14) :=
  context_centre_at context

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

/-- **`SidesDisjoint`**: another side's non-claim intake misses `I(c)`. -/
theorem sidesDisjoint : SidesDisjoint code hcode hseed := by
  intro st placements run raw ancestry _ child c role _ _ _ _ o' c' r' _ hrec hside hi' hnc'
    r hr
  obtain ⟨u', hu', hp'⟩ := intake_band c' r' hi' hnc'
  rw [hrec] at hp'
  rw [hp']
  intro he
  have hopp : opp c.side ≠ opp c'.side := by
    intro h
    have := congrArg opp h
    rw [Tile.Construction.Model.ServiceInstallLayout.opp_opp,
        Tile.Construction.Model.ServiceInstallLayout.opp_opp] at this
    exact hside this.symm
  by_cases hc : IsClaim r
  · cases r with
    | claim =>
      rw [claim_at] at he
      exact centre_not_band _ u' hu' (at_inj _ _ he)
    | _ => exact hc.elim
  · obtain ⟨u, hu, hp⟩ := intake_band c r (isIntake_of_mem c r hr) hc
    rw [hp] at he
    exact band_apart _ _ hopp u u' hu hu' (at_inj _ _ he)

end

end Tile.Construction.Intake.Bands



end

-- source: Tile.Construction.Intake.Static
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Static

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **The claim is the only `I(c)` entry at the centre.** The centre is in no
turned intake band (`centre_not_band`) while every non-claim intake role lies in
one (`intake_band`). -/
theorem claimSiteUnique : ClaimSiteUnique code hcode hseed := by
  intro st placements run raw ancestry materials child c role hreg hnoclaim hnosel hund
    r hr hmove
  by_contra hnc
  obtain ⟨u, hu, hp⟩ := Tile.Construction.Intake.Bands.intake_band c r
    (Tile.Construction.Intake.Bands.isIntake_of_mem c r hr) hnc
  rw [Tile.Construction.Intake.Bands.claim_at, hp] at hmove
  exact Tile.Construction.Intake.Bands.centre_not_band (opp c.side) u hu
    (Tile.Construction.Intake.Bands.at_inj _ _ hmove).symm

end

end Tile.Construction.Intake.Static



end

-- source: Tile.Construction.Intake.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Stock

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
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

theorem seam_eq : Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam =
    Tile.Construction.FrameZero.ApexSeamRepair.mapInventory
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
        Tile.Construction.Labels.Inventory.r5Inventory := by
  unfold Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  rfl

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The seam repair of a pre-repair tile lies in the seam inventory. -/
theorem seam_mem_U5 {f : Tile.Construction.Labels.Inventory.Fam} {T : PhysicalTile 3 String}
    (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∈
        Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock := by
  rw [seam_eq,Tile.Construction.FrameZero.ApexSeamRepair.stock_mapInventory]
  exact Finset.mem_image_of_mem _ (Tile.Construction.Family.Inventory.mem_stock.mpr ⟨f,hT⟩)

/-- The seam repair of a tile of a non-F family is not a deleted DELAY tile. -/
theorem seam_not_E {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {T : PhysicalTile 3 String} (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∉
        Tile.Construction.Passes.Delay.DepositRepairStock.E := by
  by_cases h : ∃ (k : Fin 4) (p : Bool), T =
      Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork k p
  · obtain ⟨k,p,rfl⟩ := h
    rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork]
    intro hE
    obtain ⟨e,μ,q,ph,b,f',z,n,j,he⟩ := Tile.Construction.Passes.Delay.DepositSignature.E_has_dlyx _
        hE
    exact Tile.Construction.Passes.Delay.DepositProbeTailBoundary.query_ne_seamFork _ j k p e he
  · push Not at h
    rw [Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne T h]
    exact Tile.Construction.Seed.Seed.foreign_not_E _
        (Tile.Construction.Passes.Delay.DepositOldBoundary.nonF_foreign f hf) T hT

/-- **The seam step**: the seam repair of a tile of a non-F family is a U* tile. -/
theorem seam_mem_star {f : Tile.Construction.Labels.Inventory.Fam}
    (hf : Tile.Construction.Passes.Delay.DepositOldBoundary.NonF f)
    {T : PhysicalTile 3 String} (hT : T ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family
        f).stock) :
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll T ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  Tile.Construction.Passes.Delay.DepositRepairStock.old_mem_star _ (seam_mem_U5 hT)
      (seam_not_E hf hT)

theorem q6_mem_star (c : ReceiverContext code) (column : Fin c.original.bits.length)
    (i : Fin (c.q6Moves column).length) :
    ((c.q6Moves column).get i).2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hm : (c.q6Moves column).get i ∈ c.q6Moves column := List.get_mem _ _
  generalize (c.q6Moves column).get i = m at hm ⊢
  unfold ReceiverContext.q6Moves at hm
  simp only [q6SourcePiece, if_true, List.map_map, List.mem_map, Function.comp_apply] at hm
  obtain ⟨qt,hqt,rfl⟩ := hm
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hqt
  exact Tile.Construction.Prefix.StationContact.frame_mem_star _ _ _ k hk

theorem serial_cover (di do_ : Direction 3) (li lo :
    Tile.Construction.Race.Race55Source.BaseLabel) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Race.Race55Source.serial di do_ li lo) := by
  refine ⟨di,do_,fun e he => ?_⟩
  unfold Tile.Construction.Race.Race55Source.serial at he
  by_cases h1 : e = di
  · exact Or.inl h1
  · by_cases h2 : e = do_
    · exact Or.inr h2
    · simp [h1,h2] at he

theorem native_cover (r : Tile.Construction.Race.Race55Source.Role) (hr : ∀ p, r ≠ .fork p) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
        (Tile.Construction.Race.Race55Source.nativeTile r) := by
  cases r with
  | fork p => exact absurd rfl (hr p)
  | apex p k => exact serial_cover _ _ _ _
  | claim => exact serial_cover _ _ _ _
  | start k => exact serial_cover _ _ _ _
  | ain0 => exact serial_cover _ _ _ _

theorem race_face (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role) (d : Direction 3) :
    Tile.Construction.Race.Race55Source.stringFamily.gen (s,r) d =
      (Tile.Construction.Race.Race55Source.nativeTile r ((Tile.Construction.Race.Race55Source.rot
          s).symm d)).map
        (fun g => Tile.Construction.Race.Race55Source.spell (s,g)) := by
  simp [Tile.Construction.Race.Race55Source.stringFamily, Tile.Construction.Family.Family.lift,
      Tile.Construction.Family.Family.map, GlueLift.liftTile_apply,
    Tile.Construction.Race.Race55Source.typedFamily, Tile.Construction.Race.Race55Source.typedTile,
        Option.map_map, Function.comp_def]

theorem race_cover (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role)
    (hr : ∀ p, r ≠ .fork p) :
    Tile.Construction.Passes.Delay.DepositRepairStock.PortCover
      (Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
          (s,r))) := by
  obtain ⟨a,b,h⟩ := native_cover r hr
  refine ⟨Tile.Construction.Family.FrameAction.dirPerm
      (Tile.Construction.Native.QT.rhoPow (2 : Fin 4).val)
      (Tile.Construction.Race.Race55Source.rot s a),
    Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
        (2 : Fin 4).val) (Tile.Construction.Race.Race55Source.rot s b),fun e he => ?_⟩
  rw [Tile.Construction.Frames.Frozen.tile_apply,race_face] at he
  have he' : Tile.Construction.Race.Race55Source.nativeTile r
      ((Tile.Construction.Race.Race55Source.rot s).symm
      ((Tile.Construction.Family.FrameAction.dirPerm (Tile.Construction.Native.QT.rhoPow
          (2 : Fin 4).val)).symm e)) ≠ none := by
    intro hn
    rw [hn] at he
    exact he rfl
  rcases h _ he' with h' | h'
  · left
    rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq] at h'
    exact h'
  · right
    rw [Equiv.symm_apply_eq,Equiv.symm_apply_eq] at h'
    exact h'

theorem race_mem (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role) :
    Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
        (s,r)) ∈
      (Tile.Construction.Labels.Inventory.r5Inventory.family (.race55 2)).stock := by
  have hs := Tile.Construction.Family.Family.gen_mem_stock
      Tile.Construction.Race.Race55Source.stringFamily (s,r)
  have hf := Tile.Construction.Frames.Frozen.mem_stock_image (j := (2 : Fin 4)) hs
  change _ ∈ (if (2 : Fin 4).val = 0 then Tile.Construction.Race.Race55Source.stringFamily
    else Tile.Construction.Frames.Frozen.family 2
            Tile.Construction.Race.Race55Source.stringFamily).stock
  simpa using hf

/-- **A serial RACE55 role of frame 2 is a U* tile.** -/
theorem race_mem_star (s : Fin 4) (r : Tile.Construction.Race.Race55Source.Role)
    (hr : ∀ p, r ≠ .fork p) :
    Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
        (s,r)) ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hfix : Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll
      (Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
      (s,r))) =
      Tile.Construction.Frames.Frozen.tile 2 (Tile.Construction.Race.Race55Source.stringFamily.gen
          (s,r)) :=
    Tile.Construction.Probe.SeamRepairTransport.seamRepairAll_fixed_of_ne _ fun k p he =>
      Tile.Construction.Passes.Delay.DepositRepairStock.not_cover_of_three _
          (Tile.Construction.Passes.Delay.DepositRepairStock.oldFork_three k p)
        (he ▸ race_cover s r hr)
  rw [← hfix]
  exact seam_mem_star (f := .race55 2) trivial (race_mem s r)

theorem apex_mem_star (c : ReceiverContext code) (k : Fin 55) :
    (c.apexMove hcode hseed k).2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  race_mem_star _ _ (fun _ h => by cases h)

theorem claim_mem_star (c : ReceiverContext code) :
    c.claimTile ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  race_mem_star _ _ (fun _ h => by cases h)

/-- A structural Z10B source tile, rendered in the lane frame of side `s`, is a U* tile. -/
theorem renderS_mem_star (s : Fin 4) {u : PhysicalTile 3 String}
    (hu : u ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock) :
    Tile.Construction.Prefix.ProbeTailDrivers.renderS s u ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  unfold Tile.Construction.Prefix.ProbeTailDrivers.renderS
  refine seam_mem_star (f := .z10b (s+2)) trivial ?_
  change _ ∈ (Tile.Construction.Frames.Frozen.family (s+2)
      Tile.Construction.FrameZero.Z10BStructural.base).stock
  exact Tile.Construction.Frames.Frozen.mem_stock_image hu

theorem core_mem_base {u : PhysicalTile 3 String} (hu : u ∈
    Tile.Construction.FrameZero.Core.coreFamily.stock) :
    u ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock :=
  (Tile.Construction.FrameZero.Z10BStructural.mem_base_stock u).mpr (Or.inr (Or.inr hu))

/-- A repaired spelled PROBE station role is a Z10B source tile. -/
theorem station_mem_base {p : Bool} {q : Tile.Construction.Prefix.ProbeState.State} {b : Bool}
    {m : PhysicalMove 3 Tile.Construction.Prefix.ProbeReader.Label}
    (hm : m ∈ Tile.Construction.Prefix.ProbeStation.stationPiece p q b) :
    Tile.Construction.FrameZero.Probe.repair (Tile.Construction.Prefix.ProbeReader.physicalSpell
        m.2) ∈
      Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply core_mem_base
  apply (Tile.Construction.FrameZero.Core.mem_core_stock _).mpr
  right; right; right; right; left
  unfold Tile.Construction.FrameZero.Probe.stationFamily
  rw [Tile.Construction.Family.Family.stock_map]
  apply Finset.mem_image_of_mem
  exact (Tile.Construction.Prefix.ProbeFamily.mem_stringFamily_stock_iff _).mpr
      ⟨p,q,b,m.1,m.2,hm,rfl⟩

/-- A retained reset role is a Z10B source tile. -/
theorem reset_mem_base (r : Tile.Construction.Prefix.ProbeResetLN.Role)
    (hr : Tile.Construction.FrameZero.Probe.keepReset r = true) :
    Tile.Construction.Prefix.ProbeResetLN.faces r ∈
        Tile.Construction.FrameZero.Z10BStructural.base.stock := by
  apply core_mem_base
  apply (Tile.Construction.FrameZero.Core.mem_core_stock _).mpr
  right; right; right; right; right
  exact (Tile.Construction.FrameZero.Probe.mem_reset_stock _).mpr ⟨r,hr,rfl⟩

theorem mem_zipWith' {α β γ : Type} (f : α → β → γ) :
    ∀ (l : List α) (l' : List β) (x : γ), x ∈ List.zipWith f l l' →
      ∃ a b, b ∈ l' ∧ x = f a b
  | [], _, x, h => by simp at h
  | _ :: _, [], x, h => by simp at h
  | a :: l, b :: l', x, h => by
    rw [List.zipWith_cons_cons,List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a,b,List.mem_cons_self,rfl⟩
    · obtain ⟨a',b',hb,rfl⟩ := mem_zipWith' f l l' x h
      exact ⟨a',b',List.mem_cons_of_mem _ hb,rfl⟩

theorem routeS_mem_star (s : Fin 4) :
    ∀ (xs : List (Tile.Construction.Prefix.Q6serGen.CKind × ℤ)), ∀ m ∈
        Tile.Construction.Prefix.ProbeTailDrivers.routeS s xs,
      m.2 ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock
  | [], m, h => by simp [Tile.Construction.Prefix.ProbeTailDrivers.routeS] at h
  | x :: xs, m, h => by
    rw [Tile.Construction.Prefix.ProbeTailDrivers.routeS,List.mem_append] at h
    rcases h with h | h
    · unfold Tile.Construction.Prefix.ProbeTailDrivers.pmS at h
      obtain ⟨c,r,-,rfl⟩ := mem_zipWith' _ _ _ _ h
      exact renderS_mem_star s (Tile.Construction.Passes.Lift.ChainStock.role_mem_base r)
    · exact routeS_mem_star s xs m h

theorem chain_mem_star (c : ReceiverContext code) (i : Fin c.chainMoves.length) :
    (c.chainMoves.get i).2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hm : c.chainMoves.get i ∈ c.chainMoves := List.get_mem _ _
  generalize c.chainMoves.get i = m at hm ⊢
  unfold ReceiverContext.chainMoves at hm
  obtain ⟨m0,hm0,rfl⟩ := List.mem_map.mp hm
  exact routeS_mem_star _ _ m0 hm0

theorem probe_mem_star (c : ReceiverContext code) (row : Fin (c.height+1))
    (i : Fin (c.probeMoves hcode hseed row).length) :
    ((c.probeMoves hcode hseed row).get i).2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hm : (c.probeMoves hcode hseed row).get i ∈ c.probeMoves hcode hseed row := List.get_mem _ _
  generalize (c.probeMoves hcode hseed row).get i = m at hm ⊢
  unfold ReceiverContext.probeMoves at hm
  obtain ⟨pl,hpl,rfl⟩ := List.mem_map.mp hm
  refine Tile.Construction.Probe.RetForeign.passSchedule_tiles (S := simulator code hcode hseed) _
    (· ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ?_ _ _ pl hpl
  intro q b x hx
  unfold Tile.Construction.Prefix.ProbeTailDrivers.rowDriverS
      Tile.Construction.Passes.Driver.Driver.offset at hx
  simp only [List.mem_map] at hx
  obtain ⟨x0,hx0,rfl⟩ := hx
  unfold Tile.Construction.Prefix.ProbeTailDrivers.probeDriverS at hx0
  simp only [List.mem_map] at hx0
  obtain ⟨m1,hm1,rfl⟩ := hx0
  exact renderS_mem_star _ (station_mem_base hm1)

theorem reset_mem_star (c : ReceiverContext code) (row : Fin c.height)
    (i : Fin (c.resetMoves hcode hseed row).length) :
    ((c.resetMoves hcode hseed row).get i).2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  have hm : (c.resetMoves hcode hseed row).get i ∈ c.resetMoves hcode hseed row := List.get_mem _ _
  generalize (c.resetMoves hcode hseed row).get i = m at hm ⊢
  unfold ReceiverContext.resetMoves Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleAtS
    Tile.Construction.Prefix.ProbeTailDrivers.resetScheduleS at hm
  simp only [List.map_map, List.mem_map, Function.comp_apply] at hm
  obtain ⟨pl,hpl,rfl⟩ := hm
  rw [List.mem_append,List.mem_append] at hpl
  rcases hpl with (hpl | hpl) | hpl
  · unfold Tile.Construction.Prefix.ProbeTailDrivers.tailMovesS at hpl
    simp only [List.map_map, List.mem_map, List.map_append, List.mem_append,
      List.mem_singleton, Function.comp_apply] at hpl
    rcases hpl with ⟨i,_,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact renderS_mem_star _ (reset_mem_base _ rfl)
    · exact renderS_mem_star _ (reset_mem_base _ rfl)
  · refine Tile.Construction.Probe.RetForeign.passSchedule_tiles (S := simulator code hcode hseed) _
      (· ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock) ?_ _ _ pl hpl
    intro q b x hx
    unfold Tile.Construction.Prefix.ProbeTailDrivers.resetDriverS
        Tile.Construction.Passes.Driver.Driver.offset at hx
    simp only [List.mem_map] at hx
    obtain ⟨x0,hx0,rfl⟩ := hx
    unfold Tile.Construction.Prefix.ProbeTailDrivers.returnDriverS
        Tile.Construction.Prefix.ProbeTailDrivers.colS at hx0
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx0
    apply renderS_mem_star
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | rfl
    · split at hy <;> (obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy; exact reset_mem_base _ rfl)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy; exact reset_mem_base _ rfl
    · exact reset_mem_base _ rfl
  · unfold Tile.Construction.Prefix.ProbeTailDrivers.headMovesS at hpl
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hpl
    obtain ⟨i,_,rfl⟩ := hpl
    exact renderS_mem_star _ (reset_mem_base _ rfl)

/-- Every intake role's tile is a U* tile. -/
theorem role_mem_star (c : ReceiverContext code) (r : ReceiverRole hcode hseed c)
    (hr : IsIntake r) : r.move.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  cases r with
  | q6 column i => exact q6_mem_star c column i
  | chain i => exact chain_mem_star c i
  | probe row i => exact probe_mem_star c row i
  | reset row i => exact reset_mem_star c row i
  | apex k => exact apex_mem_star c k
  | claim => exact claim_mem_star c
  | ret i => exact hr.elim
  | cd i => exact hr.elim

/-- **`IntakeStock`** (`docs/r5-m4-proof.md` §2.2 line 111), with no premise:
every tile of `I(c)` is an installed U* tile. -/
theorem intakeStock : IntakeStock code hcode hseed := by
  intro _ _ _ _ _ _ _ c _ _ _ _ _ a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  exact role_mem_star c r (Tile.Construction.Intake.Bands.isIntake_of_mem c r hr)

end

end Tile.Construction.Intake.Stock



end

-- source: Tile.Construction.Intake.OwnIntakeRet
section

set_option autoImplicit false

namespace Tile.Construction.Intake.OwnIntakeRet

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.Bands (place_eq_at at_inj claim_at rotP_flat)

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

theorem rotSide_inj (k : Fin 4) {u v : Tile.Construction.Model.Scale.Pt}
    (h : rotSide k u = rotSide k v) : u = v := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  fin_cases k <;> simp [rotSide] at h ⊢ <;> omega

/-- The context's lane placement is injective. -/
theorem place_inj (context : ReceiverContext code) {q q' : Position 3}
    (h : context.place q = context.place q') : q = q' := by
  rw [place_eq_at, place_eq_at] at h
  have h' := rotSide_inj _ (at_inj _ _ h)
  simp only [Prod.mk.injEq] at h'
  funext i
  fin_cases i
  · show q 0 = q' 0; omega
  · show q 1 = q' 1; omega
  · show q 2 = q' 2; omega

/-- The claim (decoder centre) is the lane point `(32L+17, 17h+56, -14)`. -/
theorem claim_lane (context : ReceiverContext code) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context) .claim).1 =
      context.place ![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] := by
  rw [claim_at, place_eq_at]
  have h : ((gX code.tiles.length +
      (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 0 + 1,
      gY code.tiles.length +
        (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 1 - 1,
      (![32 * Lz code.tiles.length + 17, 17 * hz code.tiles.length + 56, -14] : Position 3) 2) :
        Tile.Construction.Model.Scale.Pt) = (0, 0, -14) := by
    simp only [gX, gY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  rw [h, Tile.Construction.Return.RetResidue.rotSide_vertical]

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

theorem height_pos (n : ℕ) : 1 ≤ Tile.Construction.Model.Scale.heightR5 n := by
  have := Tile.Construction.Native.ApexGeometryReduction.native_height_lower n
  omega

end Ret

section Q6

open Tile.Construction.Prefix.Q6serGen (QState qdelta qInitial qgeom qgeoOf sourceState)

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

end Q6

end

end Tile.Construction.Intake.OwnIntakeRet



end

-- source: Tile.Construction.Intake.Functional
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Functional

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The apex offset is injective on `Fin 55`. -/
theorem apex_index_inj (k l : Fin 55)
    (h : Tile.Construction.Intake.TailConcrete.apexOff k =
        Tile.Construction.Intake.TailConcrete.apexOff l) : k = l := by
  have hn : Tile.Construction.Intake.TailRuns.offN k.val =
      Tile.Construction.Intake.TailRuns.offN l.val := by
    rw [Tile.Construction.Intake.TailRuns.offN_eq k, Tile.Construction.Intake.TailRuns.offN_eq l]
    exact h
  exact Fin.ext (Tile.Construction.Intake.TailRuns.offN_inj (Nat.le_of_lt k.isLt)
      (Nat.le_of_lt l.isLt) hn)

/-- **Q6 misses every APEX site.** -/
theorem q6_ne_apex (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) (k : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.q6 column index)).1 ≠
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.apex k)).1 := by
  show ((context.q6Moves column).get index).1 ≠
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
      (.apex k)).1
  intro h
  obtain ⟨m, hm, hmeq⟩ : ∃ m ∈ context.q6Moves column,
      m = (context.q6Moves column).get index := ⟨_, List.get_mem _ _, rfl⟩
  rw [← hmeq] at h
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane] at h
  have hq := Tile.Construction.Intake.OwnIntakeRet.place_inj context h
  have h1 := congrFun hq 1
  obtain ⟨-, c1, -⟩ := q6_station_coords context.original.bits.length column.val
    column.isLt mv.1
  obtain ⟨-, ⟨-, hh⟩, -⟩ := q6Piece_bounds context.original.bits context.word_eq
    context.fields.fields_length column.val column.isLt hmv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1
  rw [c1] at h1
  have hb := Tile.Construction.Native.ZoneTable.apexOff_bounds k
  have hz1 : (1 : ℤ) ≤ hz code.tiles.length := by
    rw [Tile.Construction.Chain.RetentionHome.hz]
    exact_mod_cast Tile.Construction.Intake.OwnIntakeRet.height_pos code.tiles.length
  omega

/-- **Q6 misses the claim site.** -/
theorem q6_ne_claim (context : ReceiverContext code) (column : Fin context.original.bits.length)
    (index : Fin (context.q6Moves column).length) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.q6 column index)).1 ≠
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        .claim).1 := by
  show ((context.q6Moves column).get index).1 ≠
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
      .claim).1
  intro h
  obtain ⟨m, hm, hmeq⟩ : ∃ m ∈ context.q6Moves column,
      m = (context.q6Moves column).get index := ⟨_, List.get_mem _ _, rfl⟩
  rw [← hmeq] at h
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv, hmv, rfl⟩ := List.mem_map.mp hm
  rw [Tile.Construction.Intake.OwnIntakeRet.claim_lane] at h
  have hq := Tile.Construction.Intake.OwnIntakeRet.place_inj context h
  have h1 := congrFun hq 1
  obtain ⟨-, c1, -⟩ := q6_station_coords context.original.bits.length column.val
    column.isLt mv.1
  obtain ⟨-, ⟨-, hh⟩, -⟩ := q6Piece_bounds context.original.bits context.word_eq
    context.fields.fields_length column.val column.isLt hmv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1
  rw [c1] at h1
  have hz1 : (1 : ℤ) ≤ hz code.tiles.length := by
    rw [Tile.Construction.Chain.RetentionHome.hz]
    exact_mod_cast Tile.Construction.Intake.OwnIntakeRet.height_pos code.tiles.length
  omega

/-- **The APEX family misses the claim site.** -/
theorem apex_ne_claim (context : ReceiverContext code) (k : Fin 55) :
    (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        (.apex k)).1 ≠
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := context)
        .claim).1 := by
  intro h
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane,
      Tile.Construction.Intake.OwnIntakeRet.claim_lane] at h
  have hq := Tile.Construction.Intake.OwnIntakeRet.place_inj context h
  have h1 := congrFun hq 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1
  have hb := Tile.Construction.Native.ZoneTable.apexOff_bounds k
  omega

end

end Tile.Construction.Intake.Functional



end

-- source: Tile.Construction.Intake.Chain
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Chain

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim

noncomputable section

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

attribute [local irreducible] Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem stationOrigin_eq (L k : ℕ) (hk : k < L) :
    Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
        Tile.Construction.Prefix.PrefixReader.q6serDriver L k = colOrigin k := by
  funext i
  obtain ⟨c0,c1,c2⟩ := Tile.Construction.Intake.ReceiverCube.q6_station_coords L k hk 0
  fin_cases i
  · have := c0
    simp only [Position.translate_apply,Pi.zero_apply] at this
    simpa [colOrigin,Tile.Checker.TreeStock.pos] using this
  · have := c1
    simp only [Position.translate_apply,Pi.zero_apply] at this
    simpa [colOrigin,Tile.Checker.TreeStock.pos] using this
  · have := c2
    simp only [Position.translate_apply,Pi.zero_apply] at this
    simpa [colOrigin,Tile.Checker.TreeStock.pos] using this

theorem q6Moves_eq (c : ReceiverContext code) (col : Fin c.original.bits.length) :
    c.q6Moves col = (Tile.Construction.Passes.Lift.SemanticWord.station (simulator code hcode hseed)
        (colOrigin col.val)
      (q6Run .head (c.original.bits.take col.val)).2 (c.original.bits.get col)).map (frame c) := by
  rw [← stationOrigin_eq _ _ col.isLt]
  unfold ReceiverContext.q6Moves
  simp only [q6SourcePiece,if_true,Tile.Construction.Passes.Lift.SemanticWord.station,List.map_map]
  rfl

end

end Tile.Construction.Intake.Chain



end

-- source: Tile.Construction.Intake.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Intake.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim Tile.Construction.Intake.ReceiverCube

open Tile.Construction.Intake.OwnIntakeRet (place_inj)

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.ProbeTailLawU (refP5)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem map_get_comp {α β : Type} (l : List α) (f : Fin l.length → β) (g : β → α)
    (hf : ∀ i, g (f i) = l.get i) : ((List.finRange l.length).map f).map g = l := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    rw [hf]
    rfl

theorem finRange_flatMap {α : Type} :
    ∀ (L : ℕ) (F : ℕ → List α),
      (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

theorem intakeRoles_eq (c : ReceiverContext code) :
    intakeRoles hcode hseed c =
      q6Roles hcode hseed c ++ (p5Roles hcode hseed c ++
          (apexRoles hcode hseed c ++ [.claim])) := by
  unfold intakeRoles q6Roles p5Roles apexRoles
  simp only [List.append_assoc]

theorem mem_q6Roles {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hr : r ∈ q6Roles hcode hseed c) :
    ∃ column index, r = .q6 column index := by
  unfold q6Roles at hr
  obtain ⟨column, -, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨index, -, rfl⟩ := List.mem_map.mp hr
  exact ⟨column, index, rfl⟩

theorem p5_not_claim {c : ReceiverContext code} {r : ReceiverRole hcode hseed c}
    (hr : r ∈ p5Roles hcode hseed c) : ¬IsClaim r := by
  intro hcl
  cases r with
  | claim =>
    unfold p5Roles resetRolesAt at hr
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hr
    rcases hr with ⟨_, h⟩ | ⟨row, h⟩
    · cases h
    · split_ifs at h <;> simp_all
  | _ => exact hcl

theorem row_move (c : ReceiverContext code) (row : Fin (c.height+1)) :
    ((List.finRange (c.probeMoves hcode hseed row).length).map
        (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ++
      resetRolesAt hcode hseed c row).map ReceiverRole.move =
      rowMoves hcode hseed c row.val := by
  rw [List.map_append, map_get_comp (c.probeMoves hcode hseed row)
    (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ReceiverRole.move
    (fun _ => rfl)]
  unfold resetRolesAt rowMoves
  by_cases h : row.val < c.height
  · rw [dif_pos h, if_pos h, map_get_comp (c.resetMoves hcode hseed ⟨row.val,h⟩)
      (fun i => (ReceiverRole.reset ⟨row.val,h⟩ i : ReceiverRole hcode hseed c))
      ReceiverRole.move (fun _ => rfl)]
    unfold ReceiverContext.probeMoves ReceiverContext.resetMoves
    rfl
  · rw [dif_neg h, if_neg h, List.map_nil]
    unfold ReceiverContext.probeMoves
    rfl

theorem rows_move (c : ReceiverContext code) :
    ((List.finRange (c.height+1)).flatMap fun row =>
        (List.finRange (c.probeMoves hcode hseed row).length).map
          (fun i => (ReceiverRole.probe row i : ReceiverRole hcode hseed c)) ++
          resetRolesAt hcode hseed c row).map ReceiverRole.move =
      (List.range (c.height+1)).flatMap (rowMoves hcode hseed c) := by
  rw [List.map_flatMap, ← finRange_flatMap]
  congr 1
  funext row
  exact row_move c row

theorem rows_range (c : ReceiverContext code) :
    ∀ k, k ≤ c.height →
      (List.range k).flatMap (rowMoves hcode hseed c) =
        ((List.range k).flatMap (Tile.Construction.Probe.TailSchedule.roundScheduleS
            (simulator code hcode hseed)
          c.side c.C c.M c.fields.ds)).map (laneMove hcode hseed c)
  | 0, _ => by simp
  | k+1, hk => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_append, rows_range c k (by omega),
      List.map_append]
    refine congrArg₂ (· ++ ·) rfl ?_
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    unfold rowMoves Tile.Construction.Probe.TailSchedule.roundScheduleS ReceiverContext.probeWord
    rw [if_pos (by omega : k < c.height), List.map_append]

theorem entry_eq (S : System 3 String) (s : Fin 4) (n m : ℕ) (ds : List Bool) :
    ∀ k, Tile.Construction.Probe.TailSchedule.entryScheduleS S s n m ds k =
      Tile.Construction.Probe.TailSchedule.entryScheduleS S s n m ds 0 ++
        (List.range k).flatMap (Tile.Construction.Probe.TailSchedule.roundScheduleS S s n m ds)
  | 0 => by simp
  | k+1 => by
    show Tile.Construction.Probe.TailSchedule.entryScheduleS S s n m ds k ++
      Tile.Construction.Probe.TailSchedule.roundScheduleS S s n m ds k = _
    rw [entry_eq S s n m ds k, List.range_succ, List.flatMap_append, List.append_assoc]
    simp

theorem chain_eq (c : ReceiverContext code) :
    c.chainMoves = (Tile.Construction.Probe.TailSchedule.entryScheduleS (simulator code hcode hseed)
        c.side c.C c.M
      c.fields.ds 0).map (laneMove hcode hseed c) := by
  unfold ReceiverContext.chainMoves
  simp only [Tile.Construction.Probe.TailSchedule.entryScheduleS, List.map_map]
  rfl

theorem height_val (c : ReceiverContext code) : Tile.Construction.Probe.Word.val c.fields.ds =
    c.height := by
  rw [c.probe_eq, receiverProbe_eq, Tile.Construction.Intake.TailRuns.val_seedProbe]
  show _ = receiverHeight _
  rw [receiverHeight_eq]

/-- **The P5 part of `I(c)` is the structural complete chronology in the lane.** -/
theorem p5_move (c : ReceiverContext code) :
    (p5Roles hcode hseed c).map ReceiverRole.move =
      (Tile.Construction.Probe.TailSchedule.completeScheduleS (simulator code hcode hseed) c.side
          c.C c.M
        c.fields.ds).map (laneMove hcode hseed c) := by
  unfold p5Roles
  rw [List.map_append, map_get_comp c.chainMoves
    (fun i => (ReceiverRole.chain i : ReceiverRole hcode hseed c)) ReceiverRole.move
    (fun _ => rfl), rows_move, List.range_succ,
    List.flatMap_append, rows_range c c.height le_rfl]
  unfold Tile.Construction.Probe.TailSchedule.completeScheduleS
  rw [height_val c, entry_eq, List.map_append, List.map_append, ← chain_eq c]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rowMoves,
    lt_self_iff_false, if_false, List.append_assoc, ReceiverContext.probeWord]

/-- A P5 site is the lane point of a numeric complete-schedule cell. -/
theorem p5_local (c : ReceiverContext code) {r : ReceiverRole hcode hseed c}
    (hr : r ∈ p5Roles hcode hseed c) :
    ∃ pl ∈ Tile.Construction.Probe.RowsRegionalComplete.completeSchedule refP5 c.C c.M c.fields.ds,
      r.move.1 = c.place pl.position := by
  have hm : r.move ∈ (p5Roles hcode hseed c).map ReceiverRole.move := List.mem_map_of_mem hr
  rw [p5_move] at hm
  obtain ⟨pl, hpl, he⟩ := List.mem_map.mp hm
  have hp := List.mem_map_of_mem (f := fun pl : (simulator code hcode hseed).Placement =>
    pl.position) hpl
  rw [Tile.Construction.Probe.TailSchedule.completeScheduleS_positions _ refP5] at hp
  obtain ⟨pl0, hpl0, hpos⟩ := List.mem_map.mp hp
  refine ⟨pl0, hpl0, ?_⟩
  rw [← he]
  show c.place pl.position = c.place pl0.position
  rw [hpos]

/-- A Q6 site is the lane point of a cell of the Q6SER schedule on the delivered word. -/
theorem q6_local (c : ReceiverContext code) (column : Fin c.original.bits.length)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove} (hm : m ∈ c.q6Moves column) :
    ∃ pl ∈ Tile.Construction.Prefix.ReaderChainMaterial.qSchedule refP5
        (receiverC code.tiles.length) c.original.bits,
      m.1 = c.place pl.position := by
  unfold ReceiverContext.q6Moves at hm
  dsimp only at hm
  obtain ⟨mv,hmv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨pl, hpl, hplpos⟩ := Tile.Construction.Intake.OwnIntakeRet.q6_hit refP5
      (receiverC code.tiles.length)
    c.original.bits c.word_eq c.fields.fields_length column.val column.isLt hmv
  obtain ⟨c0,c1,c2⟩ := q6_station_coords c.original.bits.length column.val column.isLt mv.1
  have hlen : c.original.bits.length = receiverC code.tiles.length + 2 := by
    rw [c.word_eq]
    exact c.fields.full_length
  have hcol := column.isLt
  refine ⟨pl, hpl, ?_⟩
  show c.place _ = _
  congr 1
  rw [hplpos]
  have hsub : ((c.original.bits.length - (column.val + 1) : ℕ) : ℤ) =
      (receiverC code.tiles.length : ℤ) + 1 - column.val := by
    rw [Nat.cast_sub (by omega)]; push_cast; omega
  have e0 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((c.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 0 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        c.original.bits.length column.val) mv.1 0 := by
    rw [c0, hsub]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
    ring
  have e1 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((c.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 1 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        c.original.bits.length column.val) mv.1 1 := by
    rw [c1]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
  have e2 : Tile.Construction.Chain.Chain.cp ((receiverC code.tiles.length : ℤ) + 1 -
      ((c.original.bits.length - (column.val + 1) : ℕ) : ℤ))
          (Tile.Construction.Probe.RowReset.posCell mv.1) 2 =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.stationOrigin
          Tile.Construction.Prefix.PrefixReader.q6serDriver
        c.original.bits.length column.val) mv.1 2 := by
    rw [c2]
    simp [Tile.Construction.Chain.Chain.cp, Tile.Construction.Chain.Chain.addCell,
        Tile.Construction.Chain.Chain.col, Tile.Construction.Probe.RowReset.posCell]
  funext i
  fin_cases i
  · exact e0.symm
  · exact e1.symm
  · exact e2.symm

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Apex

theorem q6_ne_p5 (c : ReceiverContext code) {r r' : ReceiverRole hcode hseed c}
    (hr : r ∈ q6Roles hcode hseed c) (hr' : r' ∈ p5Roles hcode hseed c) :
    r.move.1 ≠ r'.move.1 := by
  obtain ⟨column, index, rfl⟩ := mem_q6Roles hr
  obtain ⟨pl, hpl, hpos⟩ := q6_local c column (List.get_mem (c.q6Moves column) index)
  obtain ⟨pl', hpl', hpos'⟩ := p5_local c hr'
  intro h
  change ((c.q6Moves column).get index).1 = _ at h
  rw [hpos, hpos'] at h
  have hx := place_inj c h
  have hdis := Tile.Construction.Prefix.ReaderChainVacancy.delivered_misses_initialVacNeed refP5
    (receiverC code.tiles.length) (receiverM code.tiles.length)
    c.fields.d0 c.fields.d1 c.fields.mark c.fields.counter0 c.fields.fields c.fields.body
    c.fields.ds c.fields.fields_length c.fields.full_length c.fields.probe_length
  have hq : pl.position ∈ Tile.Construction.Prefix.ReaderChainMaterial.qCells refP5
      (receiverC code.tiles.length)
      c.fields.word := by
    rw [← c.word_eq]
    unfold Tile.Construction.Prefix.ReaderChainMaterial.qCells
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hpl)
  have hv := Tile.Construction.Prefix.ProbeTailSchedVacNeed.completeSchedule_mem_initialVacNeed
      refP5 c.C c.M c.fields.ds pl' hpl'
  rw [← hx] at hv
  exact Finset.disjoint_left.mp hdis hq hv

theorem ne_claim (c : ReceiverContext code) (r : ReceiverRole hcode hseed c) (hi : IsIntake r)
    (hnc : ¬IsClaim r) :
    r.move.1 ≠ (ReceiverRole.claim : ReceiverRole hcode hseed c).move.1 := by
  intro hmove
  obtain ⟨u, hu, hp⟩ := Tile.Construction.Intake.Bands.intake_band c r hi hnc
  rw [Tile.Construction.Intake.Bands.claim_at, hp] at hmove
  exact Tile.Construction.Intake.Bands.centre_not_band (opp c.side) u hu
    (Tile.Construction.Intake.Bands.at_inj _ _ hmove).symm

theorem apex_nodup (c : ReceiverContext code) :
    ((apexRoles hcode hseed c).map (fun r => r.move.1)).Nodup := by
  unfold apexRoles
  rw [List.map_map]
  refine List.Nodup.map (fun k l h => ?_) (List.nodup_finRange 55)
  change (ReceiverRole.apex k : ReceiverRole hcode hseed c).move.1 =
    (ReceiverRole.apex l : ReceiverRole hcode hseed c).move.1 at h
  rw [Tile.Construction.Intake.OwnIntakeRet.apex_lane,
      Tile.Construction.Intake.OwnIntakeRet.apex_lane] at h
  have hq := place_inj c h
  apply Tile.Construction.Intake.Functional.apex_index_inj
  have hk2 : Tile.Construction.Intake.TailConcrete.apexOff k 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  have hl2 : Tile.Construction.Intake.TailConcrete.apexOff l 2 = 0 := by
    unfold Tile.Construction.Intake.TailConcrete.apexOff; split_ifs <;> rfl
  have h0 := congrFun hq 0
  have h1 := congrFun hq 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1
  funext i
  fin_cases i
  · show Tile.Construction.Intake.TailConcrete.apexOff k 0 =
      Tile.Construction.Intake.TailConcrete.apexOff l 0
    omega
  · show Tile.Construction.Intake.TailConcrete.apexOff k 1 =
      Tile.Construction.Intake.TailConcrete.apexOff l 1
    omega
  · show Tile.Construction.Intake.TailConcrete.apexOff k 2 =
      Tile.Construction.Intake.TailConcrete.apexOff l 2
    rw [hk2, hl2]

/-- **The sites of `I(c)` are pairwise distinct.** -/
theorem sites_nodup (c : ReceiverContext code) :
    ((intakeRoles hcode hseed c).map (fun r => r.move.1)).Nodup := by
  have hin : ∀ r ∈ p5Roles hcode hseed c, IsIntake r := fun r hr =>
    Tile.Construction.Intake.Bands.isIntake_of_mem c r (by
      rw [intakeRoles_eq]
      exact List.mem_append_right _ (List.mem_append_left _ hr))
  rw [intakeRoles_eq]
  simp only [List.map_append]
  refine List.nodup_append.mpr ⟨q6_nodup c, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨p5_nodup c, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨apex_nodup c, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      unfold apexRoles at hr
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr
      exact Tile.Construction.Intake.Functional.apex_ne_claim c k
    · intro a ha b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
      rw [← List.map_append] at hb
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
      rcases List.mem_append.mp hr' with hr' | hr'
      · unfold apexRoles at hr'
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr'
        exact p5_ne_apex c hr k
      · rw [List.mem_singleton] at hr'
        subst hr'
        exact ne_claim c r (hin r hr) (p5_not_claim hr)
  · intro a ha b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rw [← List.map_append, ← List.map_append] at hb
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact q6_ne_p5 c hr hr'
    · obtain ⟨column, index, rfl⟩ := mem_q6Roles hr
      rcases List.mem_append.mp hr' with hr' | hr'
      · unfold apexRoles at hr'
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hr'
        exact Tile.Construction.Intake.Functional.q6_ne_apex c column index k
      · rw [List.mem_singleton] at hr'
        subst hr'
        exact Tile.Construction.Intake.Functional.q6_ne_claim c column index

/-- Two intake roles at one site are the same role. -/
theorem role_eq_of_site (c : ReceiverContext code) {r r' : ReceiverRole hcode hseed c}
    (hr : r ∈ intakeRoles hcode hseed c) (hr' : r' ∈ intakeRoles hcode hseed c)
    (h : r.move.1 = r'.move.1) : r = r' :=
  List.inj_on_of_nodup_map (sites_nodup c) hr hr' h

/-- **`IntakeFunctional`**: one prescribed tile per intake site. -/
theorem intakeFunctional : IntakeFunctional code hcode hseed := by
  intro _ _ _ _ _ _ _ c _ _ _ _ _ r hr r' hr' h
  rw [role_eq_of_site c hr hr' h]

end

end Tile.Construction.Intake.Sites



end

-- source: Tile.Construction.Progress.CaseAssembly
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseAssembly

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Invariant.RootOwnership Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.CaseHeadNoClaim

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem caseHeadNoClaim_reduced (h1 : code.temperature = 1)
    (out : Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode hseed)
    (roots : Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed)
    (stock : IntakeStock code hcode hseed) (functional : IntakeFunctional code hcode hseed)
    (parents : IntakeParents code hcode hseed)
    (seedR : SeedIntake code hcode hseed) (exportR : ForeignExportIntake code hcode hseed) :
    CaseHeadNoClaim code hcode hseed :=
  caseHeadNoClaim_of h1 (Tile.Construction.Dispatch.Cube.registrationEnvelope_of_outgoing out roots)
      stock
    functional Tile.Construction.Intake.Static.claimSiteUnique parents
        Tile.Construction.Intake.Bands.sidesDisjoint seedR
    exportR

end Tile.Construction.Progress.CaseAssembly



end

-- source: Tile.Construction.Intake.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.ForwardBoundaries

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Chain.Render

open Tile.Construction.Chain.ProbeTailRouteChain (walkMovesT headA exitT)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Labels.Inventory.r5Inventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2}

end

end Tile.Construction.Intake.ForwardBoundaries

namespace Tile.Construction.Intake.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Intake.Chain

open Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Prefix.ProbeState (State step)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem context_word_length (c : ReceiverContext code) :
    c.original.bits.length = c.C + 2 := by
  rw [c.word_eq]
  exact c.fields.full_length

theorem finRange_first {n : Nat} (hn : 0 < n) :
    ∃ (i : Fin n) (rest : List (Fin n)), List.finRange n = i :: rest ∧ i.val = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  subst n
  exact ⟨0, (List.finRange m).map Fin.succ, List.finRange_succ, rfl⟩

/-- The first intake role is the original HEAD, for every actual context. -/
theorem intake_first_role (c : ReceiverContext code)
    (i : Fin (intakeRoles hcode hseed c).length) (hi : i.val = 0) :
    IsHeadRole ((intakeRoles hcode hseed c).get i) := by
  have hn : 0 < c.original.bits.length := by rw [context_word_length]; omega
  obtain ⟨col, cols, hcols, hcol⟩ := finRange_first hn
  have hh := congrArg List.head? (q6Moves_eq (hcode := hcode) (hseed := hseed) c col)
  rw [List.head?_map, Tile.Construction.Passes.Lift.SemanticWord.station_head] at hh
  have hpos : 0 < (c.q6Moves col).length := by
    cases he : c.q6Moves col with
    | nil => simp only [he, List.head?_nil] at hh; cases hh
    | cons a rest => simp only [he, List.length_cons]; omega
  obtain ⟨idx, idxs, hidxs, hidx⟩ := finRange_first hpos
  have hlist : ∃ rest, intakeRoles hcode hseed c =
      (ReceiverRole.q6 col idx) :: rest := by
    simp only [intakeRoles, hcols, List.flatMap_cons, hidxs, List.map_cons,
      List.cons_append]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hlist⟩ := hlist
  have he : (intakeRoles hcode hseed c).get i = .q6 col idx := by
    simp only [List.get_eq_getElem, hi, hlist, List.getElem_cons_zero]
  rw [he]
  exact ⟨hcol, hidx⟩

/-- An installed serial intake supplies the prescribed predecessor at every non-HEAD index. -/
theorem parents_of_chain (c : ReceiverContext code)
    (hc : List.IsChain (Link hcode hseed) (intakeScript hcode hseed c)) :
    ∀ i : Fin (intakeRoles hcode hseed c).length,
      IsHeadRole ((intakeRoles hcode hseed c).get i) ∨
      ∃ (e : Direction 3) (j : Fin (intakeRoles hcode hseed c).length), j.val < i.val ∧
        ((intakeRoles hcode hseed c).get j).move.1 =
          Position.translate e.step ((intakeRoles hcode hseed c).get i).move.1 ∧
        0 < bondStrength (simulator code hcode hseed).glue.interactionLaw
          ((intakeRoles hcode hseed c).get i).move.2
          ((intakeRoles hcode hseed c).get j).move.2 e := by
  intro i
  by_cases hi : i.val = 0
  · exact Or.inl (intake_first_role c i hi)
  · right
    have hpos : 0 < i.val := by omega
    have hp : i.val - 1 + 1 = i.val := by omega
    have hlt : i.val - 1 < i.val := by omega
    have hc' : List.IsChain (fun a b : ReceiverRole hcode hseed c =>
        Link hcode hseed a.move b.move) (intakeRoles hcode hseed c) :=
      (List.isChain_map _).mp hc
    obtain ⟨e, he, hb⟩ := List.isChain_iff_getElem.mp hc' (i.val - 1) (by omega)
    refine ⟨e, ⟨i.val - 1, by omega⟩, hlt, ?_, ?_⟩
    · simpa only [List.get_eq_getElem, hp] using he.symm
    · simpa only [List.get_eq_getElem, hp] using hb

/-- Every non-HEAD intake entry has its earlier prescribed positive parent. -/
theorem intakeParents : IntakeParents code hcode hseed := by
  unfold IntakeParents Setting
  intro st placements run raw ancestry materials child c role hreg hclaim hselect hund
  exact parents_of_chain c (intake_chain c)

end

end Tile.Construction.Intake.Parents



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

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Invariant.ReceiverInput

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

-- source: Tile.Construction.Progress.CaseHeadNoClaimClosed
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseHeadNoClaimClosed

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The actual HEAD/no-claim case, with no remaining intake or exporter
premises and the original simulator and prime representation unchanged. -/
theorem caseHeadNoClaim_proof (h1 : code.temperature=1) :
    Tile.Construction.Progress.FiniteEnvelope.CaseHeadNoClaim code hcode hseed :=
  Tile.Construction.Progress.CaseAssembly.caseHeadNoClaim_reduced h1
    Tile.Construction.Passes.Out.OutgoingEnvelope.outgoingFromDispatch
    (Tile.Construction.Transport.SenderPrime.rootsCanonical
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))
    Tile.Construction.Intake.Stock.intakeStock Tile.Construction.Intake.Sites.intakeFunctional
    Tile.Construction.Intake.Parents.intakeParents Tile.Construction.Seed.Intake.seedIntake
    Tile.Construction.Labels.ForeignIntakeSeed.foreignExportIntake

end Tile.Construction.Progress.CaseHeadNoClaimClosed





end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Progress in
open Tile.Construction.Progress.CaseHeadNoClaimClosed in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} (h1 : code.temperature=1),
    Tile.Construction.Progress.FiniteEnvelope.CaseHeadNoClaim code hcode hseed :=
  @Tile.Construction.Progress.CaseHeadNoClaimClosed.caseHeadNoClaim_proof
end
