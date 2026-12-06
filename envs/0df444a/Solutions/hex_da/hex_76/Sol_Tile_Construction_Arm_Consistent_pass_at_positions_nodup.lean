-- Prove2me | solution 1 for Tile.Construction.Arm.Consistent.pass_at_positions_nodup
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:56:14.25027+00:00
-- url     : https://prove2.me/submissions/b9553669-618e-47da-abfd-27993a036633

import Definitions.hex_34.hex_72.Def_Tile_Construction_Passes_Out_Consistent
import Theorems.hex_8e.hex_49.Thm_Tile_Construction_Passes_Lift_Lift1J_allShapes
import Theorems.hex_cc.hex_6f.Thm_Tile_Construction_Travel_J_allShapesT
import Theorems.hex_03.hex_73.Thm_Tile_Construction_Passes_Lift_PaintLiftGeom_copy_pass_cells
import Theorems.hex_d2.hex_84.Thm_Tile_Construction_Passes_Cbp_Level_cbpLevel_ok
import Theorems.hex_4c.hex_f7.Thm_Tile_Construction_Passes_Tdn_StructJ_allShapesN
import Theorems.hex_cc.hex_89.Thm_Tile_Construction_Passes_Lift_Lift1RouteJ_off_facts
import Definitions.hex_bd.hex_bf.Def_Tile_Construction_Passes_Out_LiftConsistent
import Theorems.hex_44.hex_62.Thm_Tile_Construction_Passes_Delay_CrossConsistent_delay_at_positions_nodup
import Theorems.hex_bc.hex_d3.Thm_Tile_Construction_Passes_Lift_PaintLiftGeom_lift1_pass_cells
import Theorems.hex_e0.hex_23.Thm_Tile_Construction_Passes_Tdn_RouteJ_offN_facts
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Data.List.Chain
import Aesop.Search.Queue
import Init.Classical
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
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
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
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
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.IntervalCases
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Util
import Init.WFExtrinsicFix
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.List.Monad
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Multiset.Range
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Batteries.Data.Fin.Lemmas
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Tactics
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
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
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Cbp.GridNodup
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.GridNodup

theorem boxB_mem {A : List Pt} (h : boxB A = true) {p : Pt} (hp : p ∈ A) : InBox p := by
  have := List.all_eq_true.mp h p hp
  simpa using this

theorem disjB_sound {A B : List Pt} {v : Pt} (hA : boxB A = true) (hB : boxB B = true)
    (h : disjB A B v = true) {a b : Pt} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b + v := by
  intro hab
  have ha' : InBox (a - v) := by
    have e : a - v = b := by rw [hab]; exact add_sub_cancel_right b v
    rw [e]; exact boxB_mem hB hb
  have hb' : InBox (b + v) := by rw [← hab]; exact boxB_mem hA ha
  have h1 := List.all_eq_true.mp h a (List.mem_filter.mpr ⟨ha, by simpa using ha'⟩)
  have h2 := List.all_eq_true.mp h1 b (List.mem_filter.mpr ⟨hb, by simpa using hb'⟩)
  simp only [decide_eq_true_eq] at h2
  exact h2 hab

@[simp] theorem X_zero : X 0 = 0 := by simp [X]

theorem mem_fam {as : List ℕ} {C : ℕ → List Pt} {p : Pt} :
    p ∈ fam as C ↔ ∃ a ∈ as, ∃ q ∈ C a, p = q + X a := by
  simp only [fam, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨a, ha, q, hq, rfl⟩; exact ⟨a, ha, q, hq, rfl⟩
  · rintro ⟨a, ha, q, hq, rfl⟩; exact ⟨a, ha, q, hq, rfl⟩

/-- Coordinates of an equation between two anchored points. -/
theorem coords {q q' w : Pt} {a b : ℕ} (e : q + X a = q' + X b + w) :
    q.1 + 32 * (a : ℤ) = q'.1 + 32 * (b : ℤ) + w.1 ∧ q.2.1 = q'.2.1 + w.2.1 ∧
      q.2.2 = q'.2.2 + w.2.2 := by
  obtain ⟨x, y, z⟩ := q
  obtain ⟨x', y', z'⟩ := q'
  obtain ⟨u, t, r⟩ := w
  simp only [X, Prod.mk_add_mk, Prod.mk.injEq] at e
  simp only
  omega

/-- Two boxed points at anchors more than one column apart are apart (any shift `w` with no
`x` component). -/
theorem near {q q' w : Pt} {a b : ℕ} (hq : InBox q) (hq' : InBox q') (hw : w.1 = 0)
    (e : q + X a = q' + X b + w) : a = b ∨ a = b + 1 ∨ b = a + 1 := by
  obtain ⟨e1, -, -⟩ := coords e
  obtain ⟨h1, h2, -⟩ := hq
  obtain ⟨h1', h2', -⟩ := hq'
  omega

theorem LevelData.part_box {D : LevelData} (hD : D.OK) {β : ℕ → Bits} (hβ : ∀ a, β a ∈ D.dom)
    (c : Part) (a : ℕ) : boxB (D.part β c a) = true := by
  cases c
  · exact hD.bS _ (hβ a)
  · exact hD.bL
  · exact hD.bN
  · exact hD.bF

/-- **Two parts of a level meet only as the same part at the same column.** -/
theorem close0 {A B : List Pt} {v q q' : Pt} {a b : ℕ} (hA : boxB A = true) (hB : boxB B = true)
    (h : disjB A B v = true) (hq : q ∈ A) (hq' : q' ∈ B)
    (hv : v = (32 * ((b : ℤ) - a), 0, 0)) (e : q + X a = q' + X b) : False := by
  apply disjB_sound hA hB h hq hq'
  subst hv
  obtain ⟨x, y, z⟩ := q
  obtain ⟨x', y', z'⟩ := q'
  simp only [X, Prod.mk_add_mk, Prod.mk.injEq] at e ⊢
  omega

theorem LevelData.part_apart {D : LevelData} (hD : D.OK) {β : ℕ → Bits} (hβ : ∀ a, β a ∈ D.dom)
    {L : ℕ} {c c' : Part} {a a' : ℕ} (hc : c.Occ L a) (hc' : c'.Occ L a') {q q' : Pt}
    (hq : q ∈ D.part β c a) (hq' : q' ∈ D.part β c' a') (e : q + X a = q' + X a') :
    c = c' ∧ a = a' := by
  have hb := D.part_box hD hβ
  have hn := near (w := 0) (boxB_mem (hb c a) hq) (boxB_mem (hb c' a') hq') rfl
    (by rw [add_zero]; exact e)
  have hbS := fun a => hD.bS _ (hβ a)
  have hSL := fun a => hD.SL _ (hβ a)
  have hSN := fun a => hD.SN _ (hβ a)
  have hSF := fun a => hD.SF _ (hβ a)
  have hSL1 := fun a => hD.SL1 _ (hβ a)
  have hSN1 := fun a => hD.SN1 _ (hβ a)
  have hNS1 := fun a => hD.NS1 _ (hβ a)
  have hFS1 := fun a => hD.FS1 _ (hβ a)
  have hSS1 := fun a b => hD.SS1 _ (hβ a) _ (hβ b)
  rcases hn with h | h | h
  · subst h
    have e' := e.symm
    have hv0 : (0 : Pt) = (32 * ((a : ℤ) - a), 0, 0) := by
      rw [sub_self, mul_zero]; rfl
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' hq hq' <;>
      first
      | exact ⟨rfl, rfl⟩
      | omega
      | (exfalso; first
          | exact close0 (hbS _) hD.bL (hSL _) hq hq' hv0 e
          | exact close0 (hbS _) hD.bN (hSN _) hq hq' hv0 e
          | exact close0 (hbS _) hD.bF (hSF _) hq hq' hv0 e
          | exact close0 hD.bL hD.bF hD.LF hq hq' hv0 e
          | exact close0 hD.bN hD.bF hD.NF hq hq' hv0 e
          | exact close0 (hbS _) hD.bL (hSL _) hq' hq hv0 e'
          | exact close0 (hbS _) hD.bN (hSN _) hq' hq hv0 e'
          | exact close0 (hbS _) hD.bF (hSF _) hq' hq hv0 e'
          | exact close0 hD.bL hD.bF hD.LF hq' hq hv0 e'
          | exact close0 hD.bN hD.bF hD.NF hq' hq hv0 e')
  · -- `a = a' + 1`: the primed part is the left one
    subst h
    have e' := e.symm
    have hv : X1 = (32 * (((a' + 1 : ℕ) : ℤ) - (a' : ℤ)), 0, 0) := by
      refine Prod.ext ?_ rfl
      show (32 : ℤ) = 32 * (((a' + 1 : ℕ) : ℤ) - (a' : ℤ))
      omega
    exfalso
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' hq hq' <;>
      first
      | omega
      | exact close0 (hbS _) (hbS _) (hSS1 _ _) hq' hq hv e'
      | exact close0 (hbS _) hD.bL (hSL1 _) hq' hq hv e'
      | exact close0 (hbS _) hD.bN (hSN1 _) hq' hq hv e'
      | exact close0 hD.bN (hbS _) (hNS1 _) hq' hq hv e'
      | exact close0 hD.bF (hbS _) (hFS1 _) hq' hq hv e'
      | exact close0 hD.bN hD.bN hD.NN1 hq' hq hv e'
      | exact close0 hD.bN hD.bL hD.NL1 hq' hq hv e'
      | exact close0 hD.bF hD.bN hD.FN1 hq' hq hv e'
      | exact close0 hD.bF hD.bL hD.FL1 hq' hq hv e'
  · -- `a' = a + 1`
    subst h
    have hv : X1 = (32 * (((a + 1 : ℕ) : ℤ) - (a : ℤ)), 0, 0) := by
      refine Prod.ext ?_ rfl
      show (32 : ℤ) = 32 * (((a + 1 : ℕ) : ℤ) - (a : ℤ))
      omega
    exfalso
    cases c <;> cases c' <;> simp only [Part.Occ, LevelData.part] at hc hc' hq hq' <;>
      first
      | omega
      | exact close0 (hbS _) (hbS _) (hSS1 _ _) hq hq' hv e
      | exact close0 (hbS _) hD.bL (hSL1 _) hq hq' hv e
      | exact close0 (hbS _) hD.bN (hSN1 _) hq hq' hv e
      | exact close0 hD.bN (hbS _) (hNS1 _) hq hq' hv e
      | exact close0 hD.bF (hbS _) (hFS1 _) hq hq' hv e
      | exact close0 hD.bN hD.bN hD.NN1 hq hq' hv e
      | exact close0 hD.bN hD.bL hD.NL1 hq hq' hv e
      | exact close0 hD.bF hD.bN hD.FN1 hq hq' hv e
      | exact close0 hD.bF hD.bL hD.FL1 hq hq' hv e

theorem fam_nodup {as : List ℕ} {C : ℕ → List Pt} (has : as.Nodup) (hC : ∀ a ∈ as, (C a).Nodup)
    (hdis : ∀ a ∈ as, ∀ b ∈ as, ∀ q ∈ C a, ∀ q' ∈ C b, q + X a = q' + X b → a = b) :
    (fam as C).Nodup := by
  unfold fam
  rw [List.nodup_flatMap]
  refine ⟨fun a ha => (hC a ha).map (add_left_injective _), ?_⟩
  refine has.pairwise_of_forall_ne fun a ha b hb hab => ?_
  intro p hpa hpb
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpa
  obtain ⟨q', hq', e⟩ := List.mem_map.mp hpb
  exact hab (hdis a ha b hb q hq q' hq' e.symm)

/-- **The cells of one level are pairwise distinct.** -/
theorem LevelData.cells_nodup {D : LevelData} (hD : D.OK) {β : ℕ → Bits}
    (hβ : ∀ a, β a ∈ D.dom) (L : ℕ) : (D.cells β L).Nodup := by
  have ap := fun {c c' : Part} {a a' : ℕ} (hc : c.Occ L a) (hc' : c'.Occ L a') {q q' : Pt}
    (hq : q ∈ D.part β c a) (hq' : q' ∈ D.part β c' a') (e : q + X a = q' + X a') =>
    D.part_apart hD hβ hc hc' hq hq' e
  unfold LevelData.cells
  have hSt : (fam (List.range L) fun a => D.S (β a)).Nodup :=
    fam_nodup (List.nodup_range ..) (fun a _ => hD.nS _ (hβ a))
      (fun a ha b hb q hq q' hq' e =>
        (ap (c := .st) (c' := .st) (List.mem_range.mp ha) (List.mem_range.mp hb) hq hq' e).2)
  have hNL : (fam (List.range (L - 1)).reverse fun _ => D.NL).Nodup :=
    fam_nodup (List.nodup_reverse.mpr (List.nodup_range ..)) (fun _ _ => hD.nN)
      (fun a ha b hb q hq q' hq' e =>
        (ap (c := .nl) (c' := .nl) (a := a) (a' := b)
          (by have := List.mem_range.mp (List.mem_reverse.mp ha); show a + 1 < L; omega)
          (by have := List.mem_range.mp (List.mem_reverse.mp hb); show b + 1 < L; omega)
          hq hq' e).2)
  have hLst : (D.Lst.map (· + X (L - 1))).Nodup := hD.nL.map (add_left_injective _)
  -- membership in the four blocks as parts
  have mSt : ∀ p ∈ fam (List.range L) (fun a => D.S (β a)),
      ∃ a, Part.Occ L .st a ∧ ∃ q ∈ D.part β .st a, p = q + X a := by
    intro p hp
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_fam.mp hp
    exact ⟨a, List.mem_range.mp ha, q, hq, rfl⟩
  have mL : ∀ p ∈ D.Lst.map (· + X (L - 1)),
      ∃ a, Part.Occ L .lst a ∧ ∃ q ∈ D.part β .lst a, p = q + X a := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨L - 1, rfl, q, hq, rfl⟩
  have mN : ∀ p ∈ fam (List.range (L - 1)).reverse (fun _ => D.NL),
      ∃ a, Part.Occ L .nl a ∧ ∃ q ∈ D.part β .nl a, p = q + X a := by
    intro p hp
    obtain ⟨a, ha, q, hq, rfl⟩ := mem_fam.mp hp
    exact ⟨a, (by have := List.mem_range.mp (List.mem_reverse.mp ha); show a + 1 < L; omega),
      q, hq, rfl⟩
  have mF : ∀ p ∈ D.Fst, ∃ a, Part.Occ L .fst a ∧ ∃ q ∈ D.part β .fst a, p = q + X a :=
    fun p hp => ⟨0, rfl, p, hp, by rw [X_zero, add_zero]⟩
  have dis : ∀ {c c' : Part}, c ≠ c' → ∀ {A B : List Pt},
      (∀ p ∈ A, ∃ a, Part.Occ L c a ∧ ∃ q ∈ D.part β c a, p = q + X a) →
      (∀ p ∈ B, ∃ a, Part.Occ L c' a ∧ ∃ q ∈ D.part β c' a, p = q + X a) → List.Disjoint A B := by
    intro c c' hcc A B hA hB p hpA hpB
    obtain ⟨a, ha, q, hq, rfl⟩ := hA p hpA
    obtain ⟨a', ha', q', hq', e⟩ := hB _ hpB
    exact hcc (ap ha ha' hq hq' e).1
  refine List.Nodup.append hSt (List.Nodup.append hLst (List.Nodup.append hNL hD.nF ?_) ?_) ?_
  · exact dis (c := .nl) (c' := .fst) (by decide) mN mF
  · intro p hp hp'
    rcases List.mem_append.mp hp' with h | h
    · exact dis (c := .lst) (c' := .nl) (by decide) mL mN hp h
    · exact dis (c := .lst) (c' := .fst) (by decide) mL mF hp h
  · intro p hp hp'
    rcases List.mem_append.mp hp' with h | h
    · exact dis (c := .st) (c' := .lst) (by decide) mSt mL hp h
    rcases List.mem_append.mp h with h | h
    · exact dis (c := .st) (c' := .nl) (by decide) mSt mN hp h
    · exact dis (c := .st) (c' := .fst) (by decide) mSt mF hp h

end Tile.Construction.Passes.Cbp.GridNodup



end

-- source: Tile.Construction.Passes.Tdm.ForkFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.ForkFamily

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Tdm.North

theorem incomingDir_eq_xm : incomingDir = xm := by decide

end Tile.Construction.Passes.Tdm.ForkFamily



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem P_injective : Function.Injective P := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [P] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1JBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Reader (Role readerPos)

end Mirror

section Store

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

end Store

section Station

open Tile.Construction.Passes.Lift.Lft1Store (storeX sourceStartY sourceStoreY northRunCount)

open Tile.Construction.Passes.Lift.Lft1Return (returnPoints returnPoint predecessor successor)

open Tile.Construction.Passes.Lift.Lft1Station (northShift crossesDown crossesIn)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

end Station

section Shear

variable (base : LL → String)

end Shear

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P P_injective)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

theorem P_P3 (q : Position 3) : P (P3 q) = q := by
  funext i
  fin_cases i <;> rfl

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteShear
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt)

open Tile.Geometry.Segments (pieceBoxes Covers InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

theorem geo_nT : cT.Nodup := by decide +kernel

theorem geo_nS : ∀ f, (cS f).Nodup := by decide +kernel

theorem geo_nH : cH.Nodup := by decide +kernel

theorem geo_T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6) := by
  decide +kernel

theorem geo_S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6) := by decide +kernel

theorem geo_H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧
    c ≠ (-1, 8, 4) := by decide +kernel

theorem geo : Geo := ⟨geo_nT, geo_nS, geo_nH, geo_T, geo_S, geo_H⟩

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

end Good

theorem tail_geom : tailC.Nodup ∧ (∀ c ∈ tailC, 0 ≤ c.1 ∧ c.1 ≤ 1) ∧
    ((0, 2, 0) : Pt) ∉ tailC ∧ ((0, 8, 6) : Pt) ∉ tailC ∧ ∀ c ∈ segC .first, c ∉ tailC := by
  decide

theorem seg_geom (ph : Phase) : (segC ph).Nodup ∧
    (∀ c ∈ segC ph, -32 ≤ c.1 ∧ c.1 ≤ 1 ∧ (c.1 ≤ -30 → c.2 = (8, 5)) ∧
      (0 ≤ c.1 → c.2 ≠ (8, 5))) ∧
    ((0, 8, 6) : Pt) ∉ segC ph ∧ ((0, 2, 0) : Pt) ∉ segC ph := by
  cases ph <;> decide +kernel

theorem head_geom : headC.Nodup ∧ (∀ c ∈ headC, -2 ≤ c.1 ∧ c.1 ≤ 2 ∧ c.2 ≠ (8, 5)) ∧
    ((0, 8, 4) : Pt) ∉ headC := by
  decide

theorem map_fst_toMove (s : Pt) (l : List (Pt × RT)) :
    (l.map (toMove s)).map Prod.fst = (l.map Prod.fst).map (fun c => P (c + s)) := by
  simp [toMove, List.map_map, Function.comp_def]

theorem segsM_fst : ∀ k, (segsM k).map Prod.fst = (segsC k).map P
  | 0 => rfl
  | k + 1 => by
    rw [segsM, segsC, List.map_append, List.map_append, segsM_fst k, map_fst_toMove,
      List.map_map]
    rfl

theorem routeM_fst (m : ℕ) : (routeM m).map Prod.fst = (cellsM m).map P := by
  simp only [routeM, cellsM, headM, List.map_append, segsM_fst, List.map_map]
  rfl

theorem mem_segsC {c : Pt} : ∀ {k : ℕ}, c ∈ segsC k →
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ c0 ∈ segC .middle, c = c0 + sh j
  | 0, h => by simp [segsC] at h
  | k + 1, h => by
    rw [segsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨c0, hc0, rfl⟩ | h
    · exact ⟨k + 1, by omega, le_rfl, c0, hc0, rfl⟩
    · obtain ⟨j, h1, h2, c0, hc0, rfl⟩ := mem_segsC h
      exact ⟨j, h1, by omega, c0, hc0, rfl⟩

theorem eq_add_sh (c c' : Pt) (k k' : ℕ) :
    c + sh k = c' + sh k' ↔ c.1 + 32 * (k : ℤ) = c'.1 + 32 * (k' : ℤ) ∧ c.2 = c'.2 := by
  obtain ⟨a, b, z⟩ := c
  obtain ⟨a', b', z'⟩ := c'
  simp only [sh, Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩

/-- Two segment cells at shifts `k > j` never meet: the bands overlap only in
the fork/west corner of `k` (`y, z = 8, 5`) and the lower-path corner of `j`
(never `8, 5`). -/
theorem seg_sep {ph ph' : Phase} {c c' : Pt} (hc : c ∈ segC ph) (hc' : c' ∈ segC ph')
    {j k : ℕ} (hjk : j < k) : c + sh k ≠ c' + sh j := by
  intro h
  rw [eq_add_sh] at h
  obtain ⟨b1, b2, b3, -⟩ := (seg_geom ph).2.1 c hc
  obtain ⟨b1', b2', -, b4'⟩ := (seg_geom ph').2.1 c' hc'
  have hjk' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk
  have e1 := b3 (by omega)
  exact b4' (by omega) (h.2 ▸ e1)

/-- A segment cell at shift `k ≥ 1` never meets a head cell. -/
theorem seg_head_sep {ph : Phase} {c h : Pt} (hc : c ∈ segC ph) (hh : h ∈ headC)
    {k : ℕ} (hk : 1 ≤ k) : c + sh k ≠ h + sh 0 := by
  intro he
  rw [eq_add_sh] at he
  obtain ⟨b1, b2, b3, -⟩ := (seg_geom ph).2.1 c hc
  obtain ⟨h1, h2, h3⟩ := head_geom.2.1 h hh
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  exact h3 (he.2 ▸ b3 (by omega))

theorem nodup_shift (l : List Pt) (s : Pt) (h : l.Nodup) : (l.map (· + s)).Nodup :=
  h.map (add_left_injective s)

theorem segsC_nodup : ∀ k, (segsC k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [segsC]
    refine (nodup_shift _ _ (seg_geom .middle).1).append (segsC_nodup k) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, -, hj, c', hc', he⟩ := mem_segsC hb
    exact seg_sep hc hc' (Nat.lt_succ_of_le hj) he

theorem cellsM_nodup (m : ℕ) : (cellsM m).Nodup := by
  have hT := nodup_shift _ (sh (m + 1)) tail_geom.1
  have hF := nodup_shift _ (sh (m + 1)) (seg_geom .first).1
  have hH := nodup_shift _ (sh 0) head_geom.1
  have hSH : (segsC m ++ headC.map (· + sh 0)).Nodup := by
    refine (segsC_nodup m).append hH ?_
    intro a ha hb
    obtain ⟨j, hj, -, c, hc, rfl⟩ := mem_segsC ha
    obtain ⟨h, hh, he⟩ := List.mem_map.mp hb
    exact seg_head_sep hc hh hj he.symm
  have hFSH : ((segC .first).map (· + sh (m + 1)) ++ (segsC m ++ headC.map (· + sh 0))).Nodup := by
    refine hF.append hSH ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨j, -, hj, c', hc', he⟩ := mem_segsC hb
      exact seg_sep hc hc' (Nat.lt_succ_of_le hj) he
    · obtain ⟨h, hh, he⟩ := List.mem_map.mp hb
      exact seg_head_sep hc hh (by omega) he.symm
  refine hT.append hFSH ?_
  intro a ha hb
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  obtain ⟨tb1, tb2⟩ := tail_geom.2.1 t ht
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨c, hc, he⟩ := List.mem_map.mp hb
    have := add_right_cancel he
    subst this
    exact tail_geom.2.2.2.2 c hc ht
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨j, -, hj, c', hc', he⟩ := mem_segsC hb
    rw [eq_add_sh] at he
    obtain ⟨-, b2, -⟩ := (seg_geom .middle).2.1 c' hc'
    have hj' : (j : ℤ) ≤ m := by exact_mod_cast hj
    push_cast at he
    omega
  · obtain ⟨h, hh, he⟩ := List.mem_map.mp hb
    rw [eq_add_sh] at he
    obtain ⟨-, h2, -⟩ := head_geom.2.1 h hh
    push_cast at he
    omega

/-- A segment cell at shift `k ≥ 1` is no blocker. -/
theorem seg_not_blocker {ph : Phase} {c : Pt} (hc : c ∈ segC ph) (m k : ℕ) (hk : 1 ≤ k)
    (hkm : k ≤ m + 1) (hfirst : k = m + 1 → ph = .first) : c + sh k ∉ blockersL m := by
  obtain ⟨b1, b2, b3, -⟩ := (seg_geom ph).2.1 c hc
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℤ) ≤ m + 1 := by exact_mod_cast hkm
  simp only [blockersL, headCell, List.mem_cons, List.mem_map, List.mem_range, not_or,
    not_exists, not_and]
  refine ⟨fun he => ?_, fun he => ?_, fun j hj he => ?_⟩
  · rw [eq_add_sh] at he
    push_cast at he
    have hkm1 : k = m + 1 := by omega
    have hc0 : c = (0, 2, 0) := Prod.ext (by simp; omega) he.2
    subst hc0
    exact (seg_geom ph).2.2.2 (hfirst hkm1 ▸ hc)
  · rw [eq_add_sh] at he
    push_cast at he
    have := b3 (by omega)
    rw [this] at he
    simp at he
  · rw [eq_add_sh] at he
    push_cast at he
    have hj' : (j : ℤ) < m + 1 := by exact_mod_cast hj
    by_cases hjk : (j : ℤ) + 1 = k
    · have hc0 : c = (0, 8, 6) := Prod.ext (by simp; omega) he.2.symm
      subst hc0
      exact (seg_geom ph).2.2.1 hc
    · have := b3 (by omega)
      rw [this] at he
      simp at he

theorem cellsM_off (m : ℕ) : ∀ c ∈ cellsM m, c ∉ blockersL m := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    obtain ⟨tb1, tb2⟩ := tail_geom.2.1 t ht
    simp only [blockersL, headCell, List.mem_cons, List.mem_map, List.mem_range, not_or,
      not_exists, not_and]
    refine ⟨fun he => ?_, fun he => ?_, fun j hj he => ?_⟩
    · exact tail_geom.2.2.1 (add_right_cancel he ▸ ht)
    · rw [eq_add_sh] at he; push_cast at he; omega
    · rw [eq_add_sh] at he
      push_cast at he
      have hj' : (j : ℤ) < m + 1 := by exact_mod_cast hj
      have hjm : (j : ℤ) = m := by omega
      have hc0 : t = (0, 8, 6) := Prod.ext (by simp; omega) he.2.symm
      subst hc0
      exact tail_geom.2.2.2.1 ht
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
    exact seg_not_blocker hc0 m (m + 1) (by omega) le_rfl (fun _ => rfl)
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, hj1, hj2, c0, hc0, rfl⟩ := mem_segsC hc
    exact seg_not_blocker hc0 m j hj1 (by omega) (fun h => by omega)
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h1, h2, h3⟩ := head_geom.2.1 h hh
    simp only [blockersL, headCell, List.mem_cons, List.mem_map, List.mem_range, not_or,
      not_exists, not_and]
    refine ⟨fun he => ?_, fun he => ?_, fun j hj he => ?_⟩
    · rw [eq_add_sh] at he; push_cast at he; omega
    · exact head_geom.2.2 (add_right_cancel he ▸ hh)
    · rw [eq_add_sh] at he; push_cast at he; omega

section Joint

variable {L' : Type} [DecidableEq L']

theorem routeM_eq (m : ℕ) : routeM m = bodyM m ++ [toMove (sh 0) luEntry] := by
  simp [routeM, bodyM, headM]

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Cbp.Level
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

/-- **The slot points do not depend on the side.** -/
theorem slotPts_side (side : Fin 4) (odd b bp : Bool) :
    slotPts side odd b bp = slotPts 0 odd b bp := by
  fin_cases side <;> cases odd <;> cases b <;> cases bp <;> decide +kernel

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Checker.SegmentBoxes (Box Cover cornerBoxes polyline)

open Tile.Geometry.Segments (axisSegment polyFrom)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level

namespace Tile.Construction.Passes.Cbp.Level.Boxes

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level.Boxes

namespace Tile.Construction.Passes.Cbp.Level

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Cbp.GridNodup

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Level



end

-- source: Tile.Construction.Passes.Lift.Lift1J
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P P_injective)

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint)

attribute [local irreducible] stockG

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Route

variable {L' : Type} [DecidableEq L']

end Route

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

theorem annotate_map : ∀ (pr : Pt) (L : List MoveL),
    (annotate pr L).map (fun en => (P en.c, en.t)) = L
  | _, [] => rfl
  | pr, m :: rest => by simp [annotate, P_P3, annotate_map]

theorem ents_map (p : Parity) (b w : Bool) :
    (ents p b w).map (fun en => (P en.c, en.t)) = stationL p b w := annotate_map _ _

section SourcePass

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown crossedGlue beforeBridge afterBridge bridgeMoves stationAt stationRun shearedPass orderedPass)

end SourcePass

section Seam

open Tile.Construction.Labels.StringReplaceCertificate

end Seam

end Tile.Construction.Passes.Lift.Lift1J



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove tx lastOf)

section Translate

open Tile.Construction.Passes.Fan.StructuralGuide (toward axisSegment polyline)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints lowerCorners)

end Translate

section Blocks

open Tile.Construction.Passes.Lift.Lft1Shear (shearGo shearMoves shifted crossesUp crossesDown)

variable (p : Parity) (k : RouteKey)

end Blocks

section LocalRoute

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves)

end LocalRoute

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

theorem routeM_fst {L' : Type} [DecidableEq L'] (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (n : ℕ) :
    (routeM M n).map Prod.fst = (cellsR n).map P := by
  simp [routeM, cellsR, segG, headM, cT, cS, cH, mvS, List.map_map, Function.comp_def,
    List.map_flatMap]

attribute [local irreducible] cT cS cH

theorem shift_eq (a b : Pt) (i j : ℤ) (h : a + sh32 i = b + sh32 j) :
    a.1 + 32 * i = b.1 + 32 * j ∧ a.2 = b.2 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem mem_segC {n m : ℕ} {c : Pt}
    (h : c ∈ (List.range m).reverse.flatMap (fun i => (cS (decide (i + 1 = n))).map
        (· + sh32 (i : ℤ)))) :
    ∃ i, i < m ∧ ∃ c0 ∈ cS (decide (i + 1 = n)), c = c0 + sh32 (i : ℤ) := by
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map] at h
  obtain ⟨i, hi, c0, hc0, rfl⟩ := h
  exact ⟨i, hi, c0, hc0, rfl⟩

theorem segC_nodup (n : ℕ) : ∀ m, ((List.range m).reverse.flatMap
    (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ)))).Nodup
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons]
    refine List.Nodup.append ((geo.nS _).map (add_left_injective _)) (segC_nodup n m) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (geo.S _ c hc).1
    have g0 := (geo.S _ c0 hc0).1
    have hi' : (i : ℤ) + 1 ≤ m := by exact_mod_cast hi
    have hc1 : c.1 ≤ 0 := by push_cast at h1; omega
    have hc01 : 31 ≤ c0.1 := by push_cast at h1; omega
    exact g0.2.2.2.1 hc01 (h2 ▸ g.2.2.1 hc1)

/-- **The route cells are distinct.** -/
theorem cellsR_nodup (n : ℕ) (hn : 1 ≤ n) : (cellsR n).Nodup := by
  have G := geo
  refine List.Nodup.append (G.nT.map (add_left_injective _)) ?_ ?_
  · refine List.Nodup.append (segC_nodup n n) (G.nH.map (add_left_injective _)) ?_
    intro a ha hb
    obtain ⟨i, hi, c0, hc0, rfl⟩ := mem_segC ha
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (G.H c hc)
    have g0 := (G.S _ c0 hc0).1
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Nat.cast_zero, mul_zero, add_zero] at h1
      have : c = c0 := Prod.ext (by omega) h2
      exact g.2.1 _ (this ▸ hc0)
    · have : (1 : ℤ) ≤ i := by exact_mod_cast hi0
      omega
  · intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    have g := G.T c hc
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
      obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
      have g0 := (G.S _ c0 hc0).1
      have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
      by_cases hin : i + 1 = n
      · subst hin
        simp only [decide_true] at hc0
        have : c = c0 := Prod.ext (by push_cast at h1; omega) h2
        exact g.2.1 (this ▸ hc0)
      · have hi2 : (i : ℤ) + 2 ≤ n := by have := Nat.lt_of_le_of_ne hi hin; omega
        omega
    · obtain ⟨c0, hc0, he⟩ := List.mem_map.mp hb
      obtain ⟨h1, -⟩ := shift_eq _ _ _ _ he
      have g0 := G.H c0 hc0
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      omega

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Source

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (P3 P_P3)

theorem annotateR_mvS {L' : Type} (M : PhysicalTile 3 LR → PhysicalTile 3 L') (i : ℤ) :
    ∀ (pr : Pt) (L : List MoveR), (annotateR pr L).map (mvS M (sh32 i)) =
      (L.map (txR (32 * i))).map fun m => (m.1, M m.2)
  | _, [] => rfl
  | pr, m :: L => by
    simp only [annotateR, List.map_cons, annotateR_mvS M i _ L, List.cons.injEq, and_true]
    simp only [mvS, txR, Prod.mk.injEq, and_true]
    funext a
    fin_cases a <;> simp [P, P3, sh32, pos]

end Source

section Run

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

open Tile.Construction.Passes.Lift.Lift1J (ents Ent liftDriver t0Tile exitTile exitCell allShapes GLab tag)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Geometry.Segments (pieceBoxes Covers ClipApart InBox)

open Tile.Geometry.Shear (shear shearBoxes)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerCorners lowerPoints headCorners headPoints)

open Tile.Construction.Passes.Lift.Lift1J (P3)

theorem memA {en : EntR} (h : en ∈ eT ++ eLo true ++ eLo false ++ eW ++ eH ++ [luE]) :
    en.c ∈ cRoute :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))

theorem memB {en : EntR} (h : en ∈ eLo true ++ eLo false ++ eW) :
    (en.c.1 - 32, en.c.2) ∈ cRoute :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨en, h, rfl⟩))

theorem memC {en : EntR} (h : en ∈ eLo true ++ eLo false ++ eW) :
    (en.c.1 + 32, en.c.2) ∈ cRoute :=
  List.mem_append_right _ (List.mem_map.mpr ⟨en, h, rfl⟩)

theorem sub_cRoute :
    (∀ c ∈ cT, c ∈ cRoute) ∧ (∀ f, ∀ c ∈ cS f, c ∈ cRoute ∧ (c.1 - 32, c.2) ∈ cRoute ∧
      (c.1 + 32, c.2) ∈ cRoute) ∧ (∀ c ∈ cH, c ∈ cRoute) := by
  refine ⟨fun c hc => ?_, fun f c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
    exact memA (by simp [hen])
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
    have h' : en ∈ eLo true ++ eLo false ++ eW := by
      rcases List.mem_append.mp hen with h | h
      · cases f <;> simp [h]
      · simp [h]
    exact ⟨memA (by
      rcases List.mem_append.mp hen with h | h
      · cases f <;> simp [h]
      · simp [h]), memB h', memC h'⟩
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hen with h | h
    · exact memA (by simp [h])
    · exact memA (by simp at h; simp [h])

/-- **Station cells never meet route cells**: a cell of station `i < n`
(source frame `x + 32 i`) is never a cell of the keyed route over `n`
stations. -/
theorem station_route_disjoint (p : Parity) (b w : Bool) (en : Ent) (hen : en ∈ ents p b w)
    (n i : ℕ) (hi : i < n) (r : Pt) (hr : r ∈ cellsR n) : en.c + sh32 (i : ℤ) ≠ r := by
  have G := geo
  obtain ⟨sT, sS, sH⟩ := sub_cRoute
  have hoff := (off_facts p b w).1 en hen
  obtain ⟨⟨x1, x2⟩, -, -⟩ := (allShapes p b w).slab en hen
  have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℤ) ≤ i := by positivity
  intro he
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    obtain ⟨⟨c1, c2, -⟩, -, -⟩ := G.T c hc
    have : en.c = c := Prod.ext (by omega) h2
    exact hoff (this ▸ sT c hc)
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj, c, hc, rfl⟩ := mem_segC hr
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    obtain ⟨⟨c1, c2, -⟩, -⟩ := G.S _ c hc
    obtain ⟨m0, mm, mp⟩ := sS _ c hc
    have hj0 : (0 : ℤ) ≤ j := by positivity
    rcases lt_trichotomy (i : ℤ) j with hij | hij | hij
    · have : en.c = (c.1 + 32, c.2) := Prod.ext (by simp; omega) h2
      exact hoff (this ▸ mp)
    · have : en.c = c := Prod.ext (by omega) h2
      exact hoff (this ▸ m0)
    · have : en.c = (c.1 - 32, c.2) := Prod.ext (by simp; omega) h2
      exact hoff (this ▸ mm)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    obtain ⟨⟨c1, c2, -⟩, -, -⟩ := G.H c hc
    have : en.c = c := Prod.ext (by simp at h1; omega) h2
    exact hoff (this ▸ sH c hc)

variable {L' : Type} [DecidableEq L']

end Run

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

-- source: Tile.Construction.Travel.J
section

set_option autoImplicit false

namespace Tile.Construction.Travel.J

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvSpelling (StoreEdge GuidePort northPortSpell guidePortSpell paritySpell resetStartSpell transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (LL relabel relabelMove spellW tile2L readerTileL readerPieceL startTileL startSecondTileL bridgeStartTileL northCornerTileL northRunTileL evenTerminalL oddTerminalL rawStorePieceL storeBridgeL changedStoreTileL nativeStorePieceL returnTileL returnBridgeL changedReturnTileL nativeReturnPathL evenLoTailL oddLoTailL changedLoTileL loPieceL nativeReturnPieceL nativeStationPieceL guideTileL guidePieceL forkTileL stationPieceL)

section Mirror

open Tile.Construction.Travel.TrvReader (Role readerPos)

theorem readerTile_eqT (p : Parity) (s : State) (b : Bool) (r : Role) :
    Tile.Construction.Travel.TrvReader.readerTile p s b r =
      relabel (spellT p s b) (readerTileL b (roleL r)) := by
  funext e
  cases r <;> cases b <;>
    simp only [Tile.Construction.Travel.TrvReader.readerTile, readerTileL, relabel, roleL] <;>
    split_ifs <;> rfl

theorem readerPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvReader.readerPiece p s b =
      (readerPieceL b).map (relabelMove (spellT p s b)) := by
  simp only [Tile.Construction.Travel.TrvReader.readerPiece, readerPieceL, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, relabelMove, readerTile_eqT]
  cases b <;> rfl

theorem relabel_tile2T (g : LL → String) (d₁ : Direction 3) (g₁ : LL) (d₂ : Direction 3)
    (g₂ : LL) :
    relabel g (tile2L d₁ g₁ d₂ g₂) =
      Tile.Construction.Travel.TrvStore.tile2 d₁ (g g₁) d₂ (g g₂) := by
  funext e
  simp only [relabel, tile2L, Tile.Construction.Travel.TrvStore.tile2]
  split_ifs <;> rfl

theorem rawStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStore.rawStorePiece p s b =
      (rawStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  cases p <;>
  simp [Tile.Construction.Travel.TrvStore.rawStorePiece, rawStorePieceL, relabelMove,
    Tile.Construction.Travel.TrvStore.startTile, startTileL,
    Tile.Construction.Travel.TrvStore.startSecondTile, startSecondTileL,
    Tile.Construction.Travel.TrvStore.bridgeStartTile, bridgeStartTileL,
    Tile.Construction.Travel.TrvStore.northCornerTile, northCornerTileL,
    Tile.Construction.Travel.TrvStore.northRunTile, northRunTileL,
    Tile.Construction.Travel.TrvStore.evenTerminal, evenTerminalL,
    Tile.Construction.Travel.TrvStore.oddTerminal, oddTerminalL,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX,
    relabel_tile2T, spellT, spellW, baseT, baseT.storeEdgeT, Function.comp_def]

end Mirror

section Station

open Tile.Construction.Passes.Fan.StructuralGuide (toward thisPoint prevPoint nextPoint)

theorem northShift_eqT : Tile.Construction.Travel.TrvStation.northShift =
    Tile.Construction.Passes.Lift.Lft1Station.northShift := rfl

theorem sourceStoreY_eqT : Tile.Construction.Travel.TrvStore.sourceStoreY =
    Tile.Construction.Passes.Lift.Lft1Store.sourceStoreY := rfl

theorem storeX_eqT : Tile.Construction.Travel.TrvStore.storeX =
    Tile.Construction.Passes.Lift.Lft1Store.storeX := rfl

theorem changedStoreTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedStoreTileL p (written s b) q t) =
      Tile.Construction.Travel.TrvStation.changedStoreTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedStoreTileL, Tile.Construction.Travel.TrvStation.changedStoreTile,
    Tile.Construction.Travel.TrvStore.storeX, Tile.Construction.Passes.Lift.Lft1Store.storeX]
  split_ifs <;> rfl

theorem storeBridge_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.storeBridge p s b =
      relabelMove (spellT p s b) (storeBridgeL p (written s b)) := by
  simp only [Tile.Construction.Travel.TrvStation.storeBridge, storeBridgeL, relabelMove,
    relabel_tile2T, Tile.Construction.Travel.TrvStore.storeX,
    Tile.Construction.Passes.Lift.Lft1Store.storeX]
  rfl

theorem nativeStorePiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeStorePiece p s b =
      (nativeStorePieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeStorePiece, rawStorePiece_eqT, nativeStorePieceL,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  simp only [relabelMove, storeX_eqT, sourceStoreY_eqT, northShift_eqT]
  split_ifs with h <;>
    simp_all [relabelMove, changedStoreTile_eqT, storeBridge_eqT]

/-- The TRAVEL return path, re-indexed over the LIFT_1 return geometry.  This
is a definitional restatement: the TRAVEL and LIFT_1 return helpers have the
same bodies over the same `Tile.Construction.Passes.Delay.Return` list. -/
theorem nativeReturnPath_liftForm (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (List.finRange
          (Tile.Construction.Passes.Lift.Lft1Return.returnPoints p (written s b)).length).flatMap
        fun i =>
          let q := Tile.Construction.Passes.Lift.Lft1Return.returnPoint p (written s b) i
          let translated :=
            (Tile.Construction.Travel.TrvStation.northShift
                (Tile.Construction.Travel.TrvStore.sourceStoreY (written s b))
                (pos q.1 q.2.1 q.2.2),
              trvChangedReturnTileL p s b i)
          if Tile.Construction.Passes.Lift.Lft1Station.crossesDown p (written s b) i then
            [translated, Tile.Construction.Travel.TrvStation.returnBridge p s b]
          else [translated] := rfl

theorem nativeReturnPath_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPath p s b =
      (nativeReturnPathL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [nativeReturnPath_liftForm, nativeReturnPathL, List.map_flatMap]
  congr 1
  funext i
  have ht : relabel (spellT p s b) (changedReturnTileL p (written s b) i) =
      trvChangedReturnTileL p s b i := by
    funext e
    simp only [relabel, changedReturnTileL, returnTileL, trvChangedReturnTileL]
    split_ifs <;> rfl
  simp only [northShift_eqT, sourceStoreY_eqT]
  split_ifs with h
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht, returnBridgeL,
      Tile.Construction.Travel.TrvStation.returnBridge, relabel_tile2T,
      spellT, spellW, baseT]
  · simp_all [List.map_cons, List.map_nil, relabelMove, ht]

theorem changedLoTile_eqT (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 LL) :
    relabel (spellT p s b) (changedLoTileL q t) =
      Tile.Construction.Travel.TrvStation.changedLoTile p s b q (relabel (spellT p s b) t) := by
  funext e
  simp only [relabel, changedLoTileL, Tile.Construction.Travel.TrvStation.changedLoTile]
  split_ifs <;> rfl

theorem loTail_eqT (p : Parity) (s : State) (b : Bool) :
    (if p = .odd then Tile.Construction.Travel.TrvReturn.oddLoTail p s b
      else Tile.Construction.Travel.TrvReturn.evenLoTail p s b) =
      (if p = .odd then oddLoTailL else evenLoTailL).map (relabelMove (spellT p s b)) := by
  cases p <;>
    simp only [Tile.Construction.Travel.TrvReturn.oddLoTail, oddLoTailL,
      Tile.Construction.Travel.TrvReturn.evenLoTail, evenLoTailL, List.map_cons, List.map_nil,
      relabelMove, relabel_tile2T, reduceCtorEq, if_true, if_false] <;> rfl

theorem nativeReturnPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.nativeReturnPiece p s b =
      (nativeReturnPieceL p (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.nativeReturnPiece, nativeReturnPieceL, List.map_append,
    nativeReturnPath_eqT, loTail_eqT, loPieceL, List.map_map, List.map_map]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply, relabelMove, changedLoTile_eqT]

/-- **The source TRAVEL station is the unsheared LIFT_1 local station**:
`Tile.Construction.Travel.TrvStation.stationPiece p s b` is
`Tile.Construction.Passes.Lift.Lift1J.stationPieceL` of shape `(p, b, written s b)` spelled in the
TRAVEL context `(p, s, b)`. -/
theorem stationPiece_eqT (p : Parity) (s : State) (b : Bool) :
    Tile.Construction.Travel.TrvStation.stationPiece p s b =
      (stationPieceL p b (written s b)).map (relabelMove (spellT p s b)) := by
  rw [Tile.Construction.Travel.TrvStation.stationPiece, stationPieceL,
    Tile.Construction.Travel.TrvStation.nativeStationPiece, nativeStationPieceL]
  simp only [List.map_append, readerPiece_eqT, nativeStorePiece_eqT, nativeReturnPiece_eqT]
  congr 1
  · congr 1
    simp only [Tile.Construction.Travel.TrvGuide.guidePiece, guidePieceL, List.map_map]
    congr 1
    funext i
    simp only [Function.comp_apply, relabelMove, Prod.mk.injEq, true_and]
    funext e
    simp only [relabel, guideTileL, Tile.Construction.Travel.TrvGuide.guideTile]
    split_ifs <;> simp_all [spellT, spellW, baseT, baseT.guidePortT,
      Tile.Construction.Travel.TrvGuide.incoming, Tile.Construction.Travel.TrvGuide.outgoing,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming,
          Tile.Construction.Passes.Lift.Lft1Guide.outgoing] <;>
      split_ifs <;> rfl
  · simp only [List.map_cons, List.map_nil, relabelMove, List.cons.injEq, Prod.mk.injEq,
      true_and, and_true]
    funext e
    simp only [relabel, forkTileL, Tile.Construction.Travel.TrvStation.forkTile]
    split_ifs <;> rfl

end Station

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P P_injective)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

attribute [local irreducible] stockG

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map)

theorem entsT_map (p : Parity) (b w : Bool) :
    (entsT p b w).map (fun en => (P en.c, en.t)) = stationPieceL p b w := annotate_map _ _

section Route

open Tile.Construction.Travel.TrvRoute (point prior)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Family.SelectKeyedRoute (Port Phase Role sourceFaces)

end Route

section RouteJ

open Tile.Construction.Family.SelectKeyedRoute (Port Role sourceFaces)

open Tile.Construction.Passes.Out.BtermLiftJ (blockersL cellsM luTile luEntry toMove sh bodyM headCell)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Seams

open Tile.Construction.Travel.TrvKey (Key Mode receiver)

open Tile.Construction.Travel.TrvRoute (nextLaunch trvLaunch tdnLaunch resetStart)

end Seams

end Tile.Construction.Travel.J



end

-- source: Tile.Construction.Passes.Lift.PaintLiftRoute
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearMoves finalRouteKey)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routePieceN resetStart nextLaunch)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel relabelMove tx t0Tile spellG)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR MoveR spellWR baseR spellR spellGR tagR routeSys luTileR luE eT eLo eW eH headE allE routeM mvS sh32 segG headM annotateR_mvS routeR txR TR LoR WR HR BR)

open Tile.Construction.Passes.Lift.PaintChain

noncomputable section

/-- A zero `x`-shift is the identity on local moves. -/
theorem txR_zero (m : MoveR) : txR (32 * (0 : ℤ)) m = m := by
  obtain ⟨q, t⟩ := m
  simp only [txR, mul_zero, add_zero]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The spelled local route is the spelled sheared blocks, then the LU stand-in. -/
theorem routeM_relabel (g : LR → String) (n : ℕ) :
    routeM (relabel g) n =
      (routeR n).map (relabelMove g) ++ [(P (-1, 18, 8), relabel g luTileR)] := by
  have hrm : ∀ (L : List MoveR), (L.map fun m => (m.1, relabel g m.2)) = L.map (relabelMove g) :=
    fun L => rfl
  have hT : eT.map (mvS (relabel g) (sh32 ((n : ℤ) - 1))) =
      (TR.map (txR (32 * (n : ℤ) - 32))).map (relabelMove g) := by
    rw [show (32 * (n : ℤ) - 32) = 32 * ((n : ℤ) - 1) by ring,
      show eT = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (31, 1, 0) TR from rfl,
          annotateR_mvS, hrm]
  have hS : segG eLo eW (relabel g) n n =
      ((List.range n).reverse.flatMap fun i =>
        (LoR (decide (i + 1 = n)) ++ WR).map (txR (32 * (i : ℤ)))).map (relabelMove g) := by
    rw [List.map_flatMap]
    simp only [segG]
    congr 1
    funext i
    rw [List.map_append, List.map_append,
      show eLo (decide (i + 1 = n)) = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (31, 8, 5)
          (LoR (decide (i + 1 = n)))
        from rfl,
      show eW = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (30, 8, 5) WR from rfl,
          annotateR_mvS, annotateR_mvS,
      hrm, hrm, List.map_append]
  have hH : headM (relabel g) =
      HR.map (relabelMove g) ++ [(P (-1, 18, 8), relabel g luTileR)] := by
    simp only [headM, List.map_append, List.map_cons, List.map_nil]
    rw [show eH = Tile.Construction.Passes.Lift.Lift1RouteJ.annotateR (-1, 8, 5) HR from rfl,
        annotateR_mvS, hrm,
      List.map_congr_left (fun m _ => txR_zero m), List.map_id']
    rfl
  rw [routeM, hT, hS, hH, routeR, List.map_append, List.map_append]
  simp only [List.append_assoc]

end

end Tile.Construction.Passes.Lift.PaintLiftRoute



end

-- source: Tile.Construction.Passes.Lift.PaintLiftGeom
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.PaintLiftGeom

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State step written initial)

open Tile.Construction.Passes.Lift.Lft1Shear (shearedPass)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.CopyFamily (Pass Mode identityState)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Lift.Lift1J (Parity P3 stationL tx relabelMove ents_map)

open Tile.Construction.Passes.Lift.Lift1RouteJ (routeR TR LoR WR HR txR MoveR)

open Tile.Construction.Chain.LiftOutBox (stations route sx liftSt liftPre liftSegE liftSegW liftHead liftPass)

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Construction.Passes.Lift.PaintLiftStation (stationsAt)

open Tile.Construction.Passes.Lift.PaintLiftCopy (copyStationsAt)

noncomputable section

/-- **The sheared local station sits on the generated station template.** -/
theorem station_cells (p : Parity) (b w : Bool) :
    (stationL p b w).map cellOf = liftSt (tabOdd p) b w := by
  cases p <;> cases b <;> cases w <;> decide +kernel

theorem shapes_length (p : Parity) : ∀ (bits : List Bool) (s : State),
    (shapes p s bits).length = bits.length
  | [], _ => rfl
  | b :: w, s => by simp [shapes, shapes_length p w (step s b)]

theorem tb_cells (odd : Bool) : TR.map cellOf = (liftPre odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem segE_cells (odd : Bool) : (LoR true ++ WR).map cellOf = (liftSegE odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem segW_cells (odd : Bool) : (LoR false ++ WR).map cellOf = (liftSegW odd).map (sx 31) := by
  cases odd <;> decide +kernel

theorem head_cells (odd : Bool) : HR.map cellOf = (liftHead odd).map (sx (-1)) := by
  cases odd <;> decide +kernel

theorem txR_cells (d : ℤ) (X : List MoveR) :
    (X.map (txR d)).map cellOf = (X.map cellOf).map (sx d) := by
  simp only [List.map_map]
  rfl

theorem sx_sx (d d' : ℤ) (c : Tile.Construction.Model.Scale.Pt) : sx d (sx d' c) =
    sx (d' + d) c := by
  simp only [sx]
  refine Prod.ext ?_ rfl
  simp only
  ring

theorem flatMap_congr_mem {α β : Type} (L : List α) (f g : α → List β)
    (h : ∀ a ∈ L, f a = g a) : L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
      simp only [List.flatMap_cons, h a (by simp)]
      rw [ih (fun x hx => h x (by simp [hx]))]

theorem sx_shift (L : List Tile.Construction.Model.Scale.Pt) (d d' e : ℤ) (h : d' + d = e) :
    (L.map (sx d')).map (sx d) = L.map (sx e) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, sx_sx, h]

theorem blk_true_cells (odd : Bool) (i : ℕ) :
    (blk true i).map cellOf = (liftSegE odd).map (sx (32 * ((i + 1 : ℕ) : ℤ) - 1)) := by
  rw [blk, txR_cells, segE_cells, sx_shift]
  push_cast
  ring

theorem blk_false_cells (odd : Bool) (i : ℕ) :
    (blk false i).map cellOf = (liftSegW odd).map (sx (32 * ((i : ℤ) + 1) - 1)) := by
  rw [blk, txR_cells, segW_cells, sx_shift]
  ring

/-- **The sheared local route over `n ≥ 1` stations sits on the generated route.** -/
theorem route_cells (odd : Bool) (n : ℕ) (hn : 1 ≤ n) :
    (routeR n).map cellOf = route (liftPre odd) (liftSegE odd) (liftSegW odd) (liftHead odd) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hr : (List.range (m + 1)).reverse = m :: (List.range m).reverse := by
    rw [List.range_succ, List.reverse_append]
    rfl
  have hT : (TR.map (txR (32 * ((m + 1 : ℕ) : ℤ) - 32))).map cellOf =
      (liftPre odd).map (sx (32 * ((m + 1 : ℕ) : ℤ) - 1)) := by
    rw [txR_cells, tb_cells, sx_shift]
    ring
  have hW : ((List.range m).reverse.flatMap fun i => blk (decide (i + 1 = m + 1)) i).map cellOf =
      (List.range (m + 1 - 1)).reverse.flatMap fun (k : ℕ) =>
        (liftSegW odd).map (sx (32 * ((k : ℤ) + 1) - 1)) := by
    rw [Nat.add_sub_cancel, List.map_flatMap]
    apply flatMap_congr_mem
    intro i hi
    have hi' : i < m := List.mem_range.mp (List.mem_reverse.mp hi)
    have hne : decide (i + 1 = m + 1) = false := decide_eq_false (by omega)
    rw [hne, blk_false_cells]
  have hE : (blk (decide (m + 1 = m + 1)) m).map cellOf =
      (liftSegE odd).map (sx (32 * ((m + 1 : ℕ) : ℤ) - 1)) := by
    rw [decide_eq_true rfl, blk_true_cells]
  have hR : routeR (m + 1) = TR.map (txR (32 * ((m + 1 : ℕ) : ℤ) - 32)) ++
      (blk (decide (m + 1 = m + 1)) m ++
        (List.range m).reverse.flatMap fun i => blk (decide (i + 1 = m + 1)) i) ++ HR := by
    rw [routeR, hr, List.flatMap_cons]
    rfl
  rw [hR, List.map_append, List.map_append, List.map_append, hT, hE, hW, head_cells odd, route]
  simp only [List.append_assoc]

end

end Tile.Construction.Passes.Lift.PaintLiftGeom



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

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P P_injective)

open Tile.Construction.Passes.Lift.Lift1J (Ent P3 dirTo annotate parentC inLab isPriv isCur isNxt guideInDir dirF loTileL recvF tileEqB allLab inOK faceOK readGuardC exitGuardC exitCell exitDir exitLab stepOK stationCk privLabs FaceF guardSet)

open Tile.Construction.Passes.Out.BtermLiftJ (GoodStep GoodRoute)

section Joint

variable {L' : Type} [DecidableEq L']

end Joint

section Driver

open Tile.Construction.Passes.Driver (Driver)

variable {L' : Type} [DecidableEq L']

end Driver

open Tile.Construction.Passes.Lift.Lift1J (P_P3 annotate_map)

theorem entsN_map (p b : Bool) :
    (entsN p b).map (fun en => (P en.c, en.t)) = stationN p b := annotate_map _ _

open Tile.Construction.Native.KeyParams (keySourceCell)

end Tile.Construction.Passes.Tdn.StructJ



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P P_injective)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo P_P3)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

theorem routeM_fst {L' : Type} [DecidableEq L'] (M : PhysicalTile 3 LR → PhysicalTile 3 L')
    (n : ℕ) :
    (routeM M n).map Prod.fst = (cellsR n).map P := by
  simp [routeM, cellsR, segG, headM, cT, cS, cH, mvS, List.map_map, Function.comp_def,
    List.map_flatMap]

theorem geo_nT : cT.Nodup := by decide +kernel

theorem geo_nS : ∀ f, (cS f).Nodup := by decide +kernel

theorem geo_nH : cH.Nodup := by decide +kernel

theorem geo_T : ∀ c ∈ cT, (31 ≤ c.1 ∧ c.1 ≤ 32 ∧ 2 ≤ c.2.1) ∧ c ∉ cS true ∧ c ≠ (31, 8, 6) := by
  decide +kernel

theorem geo_S : ∀ f, ∀ c ∈ cS f, (-1 ≤ c.1 ∧ c.1 ≤ 32 ∧ (c.1 ≤ 0 → c.2 = (8, 5)) ∧
    (31 ≤ c.1 → c.2 ≠ (8, 5)) ∧ 8 ≤ c.2.1) ∧ c ≠ (31, 8, 6) := by decide +kernel

theorem geo_H : ∀ c ∈ cH, (-3 ≤ c.1 ∧ c.1 ≤ 1 ∧ 8 ≤ c.2.1) ∧ (∀ f, c ∉ cS f) ∧
    c ≠ (-1, 8, 4) := by decide +kernel

theorem geo : Geo := ⟨geo_nT, geo_nS, geo_nH, geo_T, geo_S, geo_H⟩

attribute [local irreducible] cT cS cH

theorem shift_eq (a b : Pt) (i j : ℤ) (h : a + sh32 i = b + sh32 j) :
    a.1 + 32 * i = b.1 + 32 * j ∧ a.2 = b.2 := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  simp only [sh32, Prod.mk_add_mk, Prod.mk.injEq, add_zero] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem mem_segC {n m : ℕ} {c : Pt}
    (h : c ∈ (List.range m).reverse.flatMap (fun i => (cS (decide (i + 1 = n))).map
        (· + sh32 (i : ℤ)))) :
    ∃ i, i < m ∧ ∃ c0 ∈ cS (decide (i + 1 = n)), c = c0 + sh32 (i : ℤ) := by
  simp only [List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map] at h
  obtain ⟨i, hi, c0, hc0, rfl⟩ := h
  exact ⟨i, hi, c0, hc0, rfl⟩

theorem segC_nodup (n : ℕ) : ∀ m, ((List.range m).reverse.flatMap
    (fun i => (cS (decide (i + 1 = n))).map (· + sh32 (i : ℤ)))).Nodup
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons]
    refine List.Nodup.append ((geo.nS _).map (add_left_injective _)) (segC_nodup n m) ?_
    intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (geo.S _ c hc).1
    have g0 := (geo.S _ c0 hc0).1
    have hi' : (i : ℤ) + 1 ≤ m := by exact_mod_cast hi
    have hc1 : c.1 ≤ 0 := by push_cast at h1; omega
    have hc01 : 31 ≤ c0.1 := by push_cast at h1; omega
    exact g0.2.2.2.1 hc01 (h2 ▸ g.2.2.1 hc1)

/-- **The route cells are distinct.** -/
theorem cellsR_nodup (n : ℕ) (hn : 1 ≤ n) : (cellsR n).Nodup := by
  have G := geo
  refine List.Nodup.append (G.nT.map (add_left_injective _)) ?_ ?_
  · refine List.Nodup.append (segC_nodup n n) (G.nH.map (add_left_injective _)) ?_
    intro a ha hb
    obtain ⟨i, hi, c0, hc0, rfl⟩ := mem_segC ha
    obtain ⟨c, hc, he⟩ := List.mem_map.mp hb
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    have g := (G.H c hc)
    have g0 := (G.S _ c0 hc0).1
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [Nat.cast_zero, mul_zero, add_zero] at h1
      have : c = c0 := Prod.ext (by omega) h2
      exact g.2.1 _ (this ▸ hc0)
    · have : (1 : ℤ) ≤ i := by exact_mod_cast hi0
      omega
  · intro a ha hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    have g := G.T c hc
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨i, hi, c0, hc0, he⟩ := mem_segC hb
      obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
      have g0 := (G.S _ c0 hc0).1
      have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
      by_cases hin : i + 1 = n
      · subst hin
        simp only [decide_true] at hc0
        have : c = c0 := Prod.ext (by push_cast at h1; omega) h2
        exact g.2.1 (this ▸ hc0)
      · have hi2 : (i : ℤ) + 2 ≤ n := by have := Nat.lt_of_le_of_ne hi hin; omega
        omega
    · obtain ⟨c0, hc0, he⟩ := List.mem_map.mp hb
      obtain ⟨h1, -⟩ := shift_eq _ _ _ _ he
      have g0 := G.H c0 hc0
      have : (1 : ℤ) ≤ n := by exact_mod_cast hn
      omega

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs)

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

theorem routeM_split (M : PhysicalTile 3 LR → PhysicalTile 3 L') (n : ℕ) :
    routeM M n = routeBody M n ++ [mvS M (sh32 0) luE] := by
  simp [routeM, routeBody, headM, List.map_append, List.append_assoc]

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS allShapesN globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

theorem memA {en : EntR} (h : en ∈ eT ++ eLo true ++ eLo false ++ eW ++ eH ++ [luE]) :
    en.c ∈ cRoute :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h))

theorem memB {en : EntR} (h : en ∈ eLo true ++ eLo false ++ eW) :
    (en.c.1 - 32, en.c.2) ∈ cRoute :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨en, h, rfl⟩))

theorem memC {en : EntR} (h : en ∈ eLo true ++ eLo false ++ eW) :
    (en.c.1 + 32, en.c.2) ∈ cRoute :=
  List.mem_append_right _ (List.mem_map.mpr ⟨en, h, rfl⟩)

theorem sub_cRoute :
    (∀ c ∈ cT, c ∈ cRoute) ∧ (∀ f, ∀ c ∈ cS f, c ∈ cRoute ∧ (c.1 - 32, c.2) ∈ cRoute ∧
      (c.1 + 32, c.2) ∈ cRoute) ∧ (∀ c ∈ cH, c ∈ cRoute) := by
  refine ⟨fun c hc => ?_, fun f c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
    exact memA (by simp [hen])
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
    have h' : en ∈ eLo true ++ eLo false ++ eW := by
      rcases List.mem_append.mp hen with h | h
      · cases f <;> simp [h]
      · simp [h]
    exact ⟨memA (by
      rcases List.mem_append.mp hen with h | h
      · cases f <;> simp [h]
      · simp [h]), memB h', memC h'⟩
  · obtain ⟨en, hen, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hen with h | h
    · exact memA (by simp [h])
    · exact memA (by simp at h; simp [h])

/-- **Station cells never meet route cells**: a cell of station `i < n` is
never a cell of the keyed route over `n` stations. -/
theorem station_route_disjoint (p b : Bool) (en : Tile.Construction.Passes.Lift.Lift1J.Ent)
    (hen : en ∈ entsN p b) (n i : ℕ) (hi : i < n) (r : Pt) (hr : r ∈ cellsR n) :
    en.c + sh32 (i : ℤ) ≠ r := by
  have G := geo
  obtain ⟨sT, sS, sH⟩ := sub_cRoute
  have hoff := (offN_facts p b).1 en hen
  obtain ⟨⟨x1, x2⟩, -, -⟩ := (allShapesN p b).slab en hen
  have hi' : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℤ) ≤ i := by positivity
  intro he
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    obtain ⟨⟨c1, c2, -⟩, -, -⟩ := G.T c hc
    have : en.c = c := Prod.ext (by omega) h2
    exact hoff (this ▸ sT c hc)
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨j, hj, c, hc, rfl⟩ := mem_segC hr
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    obtain ⟨⟨c1, c2, -⟩, -⟩ := G.S _ c hc
    obtain ⟨m0, mm, mp⟩ := sS _ c hc
    have hj0 : (0 : ℤ) ≤ j := by positivity
    rcases lt_trichotomy (i : ℤ) j with hij | hij | hij
    · have : en.c = (c.1 + 32, c.2) := Prod.ext (by simp; omega) h2
      exact hoff (this ▸ mp)
    · have : en.c = c := Prod.ext (by omega) h2
      exact hoff (this ▸ m0)
    · have : en.c = (c.1 - 32, c.2) := Prod.ext (by simp; omega) h2
      exact hoff (this ▸ mm)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := shift_eq _ _ _ _ he
    obtain ⟨⟨c1, c2, -⟩, -, -⟩ := G.H c hc
    have : en.c = c := Prod.ext (by simp at h1; omega) h2
    exact hoff (this ▸ sH c hc)

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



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

-- source: Tile.Construction.Passes.Tdm.StationParents
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationParents

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

theorem tdm_reader (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.reader j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.readerN b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases b <;>
    simp [Tile.Construction.Passes.Tdm.North.reader, Tile.Construction.Passes.Tdn.StructJ.readerN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile3N, tdmSpell, tdmBase,
      Tile.Construction.Passes.Tdm.North.sa] <;> rfl

theorem tdm_store (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.store j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.storeN p b).map
          (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.store, Tile.Construction.Passes.Tdn.StructJ.storeN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase, Tile.Construction.Passes.Tdm.North.sa,
      Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell, Function.comp_def] <;> rfl

theorem tdm_returning (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.returning j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.returningN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Tdm.North.returning,
      Tile.Construction.Passes.Tdn.StructJ.returningN, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq,
      true_and]
  simp only [Tile.Construction.Passes.Tdm.North.returnTile,
      Tile.Construction.Passes.Tdn.StructJ.returnTileN,
    Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N]
  congr 1
  split_ifs <;> rfl

theorem tdm_loTail (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.loTail j mu p =
      (Tile.Construction.Passes.Tdn.StructJ.loTailN p).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  cases p <;>
    simp [Tile.Construction.Passes.Tdm.North.loTail, Tile.Construction.Passes.Tdn.StructJ.loTailN,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N,
      tdmSpell, tdmBase] <;> rfl

theorem tdm_raw (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.rawNative j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.rawNativeN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.rawNative, Tile.Construction.Passes.Tdn.StructJ.rawNativeN,
    tdm_reader j mu p b, tdm_store j mu p b, tdm_returning j mu p b, tdm_loTail j mu p b]
  simp only [List.map_append]

theorem tdm_patch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.patchLo3N q t) := by
  unfold Tile.Construction.Passes.Tdm.North.patchLo3 Tile.Construction.Passes.Tdn.StructJ.patchLo3N
  split_ifs
  · rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace,
      Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    rfl
  · rfl

theorem tdm_withFace_bridge (j : Pass) (mu p b : Bool)
    (t : PhysicalTile 3 LL) (d : Direction 3)
    (k : Fin 2) (o : Bool) :
    Tile.Construction.Family.F0Tdm.withFace
      (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) d
      (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b k o)) =
    Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (Tile.Construction.Passes.Lift.Lift1J.setFaceL t d (some (.bridge k o))) := by
  rw [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
  rfl

theorem tdm_nativePatch (j : Pass) (mu p b : Bool)
    (q : Position 3) (t : PhysicalTile 3 LL) :
    (let y := Tile.Construction.Passes.Tdm.North.sourceStoreY b
     let x0 := Tile.Construction.Passes.Tdm.North.storeX p
     let x1 : Int := if p then 5 else 3
     if q = pos x0 (y-1) 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
     else if q = pos x0 y 2 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
     else if q = pos x1 y 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) ym
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
     else if q = pos x1 (y-1) 3 then Tile.Construction.Family.F0Tdm.withFace
       (Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t) yp
           (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
     else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) (nativePatchN p b q t) := by
  dsimp only [nativePatchN]
  split_ifs <;> simp only [tdm_withFace_bridge]

theorem tdm_native (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.North.nativeStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.nativeStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [Tile.Construction.Passes.Tdm.North.nativeStation, tdm_raw,
    Tile.Construction.Passes.Tdn.StructJ.nativeStationN, List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  obtain ⟨q, t⟩ := m
  let patched :=
    if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 false))
    else if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 0 true))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) ym
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 false))
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b-1) 3
            then
      Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
          (tdmSpell j mu p b) t) yp
        (some (Tile.Construction.Passes.Tdm.North.bridgeLab j mu p b 1 true))
    else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t
  have hp : patched=Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
      (nativePatchN p b q t) :=
    tdm_nativePatch j mu p b q t
  change
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdm.North.bridge0 j mu p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched),
              Tile.Construction.Passes.Tdm.North.bridge1 j mu p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdm.North.patchLo3 j mu p q patched)])=
    (if q = pos (Tile.Construction.Passes.Tdm.North.storeX p)
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2 then
      [Tile.Construction.Passes.Tdn.StructJ.bridge0N p b,
        (Tile.Construction.Passes.Tdm.North.northShift
            (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]
    else if q = pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3 then
      [(Tile.Construction.Passes.Tdm.North.northShift
          (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
          Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t)),
              Tile.Construction.Passes.Tdn.StructJ.bridge1N p b]
    else [(Tile.Construction.Passes.Tdm.North.northShift
        (Tile.Construction.Passes.Tdm.North.sourceStoreY b) q,
      Tile.Construction.Passes.Tdn.StructJ.patchLo3N q (nativePatchN p b q t))]).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b))
  simp_rw [hp,tdm_patch j mu p b q (nativePatchN p b q t)]
  by_cases h0 : q=pos (Tile.Construction.Passes.Tdm.North.storeX p)
      (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 2
  · simp only [if_pos h0,List.map_cons,List.map_nil,
      Tile.Construction.Passes.Lift.Lift1J.relabelMove,
      Tile.Construction.Passes.Tdm.North.bridge0,Tile.Construction.Passes.Tdn.StructJ.bridge0N,
          Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
  · by_cases h1 : q=pos (if p then 5 else 3) (Tile.Construction.Passes.Tdm.North.sourceStoreY b) 3
    · simp only [if_neg h0,if_pos h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove,
        Tile.Construction.Passes.Tdm.North.bridge1,Tile.Construction.Passes.Tdn.StructJ.bridge1N,
            Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl
    · simp only [if_neg h0,if_neg h1,List.map_cons,List.map_nil,
        Tile.Construction.Passes.Lift.Lift1J.relabelMove] <;> rfl

theorem tdm_outer (j : Pass) (mu p b : Bool) (m : MoveL) :
    Tile.Construction.Passes.Tdm.StationShear.outerBaseMove j mu p b
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m) =
    Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)
      (Tile.Construction.Passes.Tdn.StructJ.outerBaseMoveN p b m) := by
  obtain ⟨q, t⟩ := m
  apply Prod.ext
  · rfl
  · change
      (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) yp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) ym none) zp
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.northCrossed j mu p b) 7))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
        Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
            (tdmSpell j mu p b) t) ym
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 0))
      else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
        Tile.Construction.Family.F0Tdm.withFace
          (Tile.Construction.Family.F0Tdm.withFace (Tile.Construction.Passes.Lift.Lift1J.relabel
              (tdmSpell j mu p b) t) yp none) zm
          (some (Tile.Construction.Family.F0Tdm.shearSpelling
              (Tile.Construction.Passes.Tdm.StationShear.returnCrossed j mu p b) 7))
      else Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b) t)=
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (if q = Tile.Construction.Passes.Tdm.StationShear.northBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.northAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym none) zp
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.northCrossedN b) 7))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnBefore p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL t ym
              (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 0))
        else if q = Tile.Construction.Passes.Tdm.StationShear.returnAfter p then
          Tile.Construction.Passes.Lift.Lift1J.setFaceL
              (Tile.Construction.Passes.Lift.Lift1J.setFaceL t yp none) zm
            (some (.shear (Tile.Construction.Passes.Tdn.StructJ.returnCrossedN p b) 7))
        else t)
    split_ifs <;> try simp only [Tile.Construction.Passes.Tdn.StructJ.relabel_setFace]
    all_goals rfl

theorem tdm_bridgeTile (j : Pass) (mu p b : Bool)
    (cross : Tile.Construction.Passes.Tdm.StationShear.Crossing) (k : Fin 7) :
    Tile.Construction.Passes.Tdm.StationShear.bridgeTile j mu p b cross k =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
        (Tile.Construction.Passes.Tdn.StructJ.bridgeTileN p b (asTdnCrossing cross) k) := by
  cases cross <;>
    simp only [asTdnCrossing, Tile.Construction.Passes.Tdm.StationShear.bridgeTile,
      Tile.Construction.Passes.Tdm.StationShear.crossed,
          Tile.Construction.Passes.Tdn.StructJ.bridgeTileN] <;>
    split_ifs <;>
    simp only [Tile.Construction.Passes.Tdn.StructJ.shearBridgeTileN,
      Tile.Construction.Family.F0Tdm.shearBridgeTile,
      Tile.Construction.Passes.Tdn.StructJ.relabel_tile2N] <;> rfl

theorem tdm_northBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmNorthBridge,
      Tile.Construction.Passes.Tdn.StructJ.northBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .north k)

theorem tdm_returnBridges (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge j mu p b=
      (Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.tdmReturnBridge,
      Tile.Construction.Passes.Tdn.StructJ.returnBridgeMovesN,List.map_ofFn]
  congr 1
  funext k
  exact Prod.ext rfl (tdm_bridgeTile j mu p b .returning k)

theorem tdm_ordered (j : Pass) (mu p b : Bool) :
    ordered j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.orderedStationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  rw [ordered, tdm_native, Tile.Construction.Passes.Tdn.StructJ.orderedStationN,
    List.flatMap_map, List.map_flatMap]
  congr 1
  funext m
  simp only [Function.comp_apply, tdm_outer]
  have hpos : (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b) m).1 = m.1 :=
      rfl
  rw [hpos]
  have hn : Tile.Construction.Passes.Tdn.Station.northAfter
      p=Tile.Construction.Passes.Tdm.StationShear.northAfter p := rfl
  have hr : Tile.Construction.Passes.Tdn.Station.returnAfter
      p=Tile.Construction.Passes.Tdm.StationShear.returnAfter p := rfl
  rw [hn,hr]
  split_ifs <;> simp only [tdm_northBridges j mu p b,tdm_returnBridges j mu p b,
    List.map_append,List.map_cons,List.map_nil]

theorem tdm_guide (j : Pass) (mu p b : Bool) :
    guide j mu p =
      Tile.Construction.Passes.Lift.Lift1J.guidePieceL.map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  simp only [guide, Tile.Construction.Passes.Lift.Lift1J.guidePieceL, List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply, Tile.Construction.Passes.Lift.Lift1J.relabelMove, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  funext e
  simp only [GlueLift.liftTile_apply, Tile.Construction.Passes.Tdm.GuideFamily.baseTile,
    Tile.Construction.Passes.Lift.Lift1J.relabel, Tile.Construction.Passes.Lift.Lift1J.guideTileL]
  split_ifs
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.inputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.incoming, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · simp [Tile.Construction.Passes.Tdm.PassFamily.Guide.relabel,
      Tile.Construction.Passes.Tdm.GuideFamily.outputPort,
      Tile.Construction.Passes.Lift.Lft1Guide.outgoing, tdmSpell, tdmBase]
    split_ifs <;> rfl
  · rfl

theorem tdm_fork (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p =
      Tile.Construction.Passes.Lift.Lift1J.relabel (tdmSpell j mu p b)
          Tile.Construction.Passes.Lift.Lift1J.forkTileL := by
  funext e
  simp only [Tile.Construction.Passes.Tdm.ForkFamily.forkTile,
    Tile.Construction.Passes.Tdm.ForkFamily.incomingDir_eq_xm,
    Tile.Construction.Passes.Tdm.North.tile3, Tile.Construction.Passes.Lift.Lift1J.relabel,
        Tile.Construction.Passes.Lift.Lift1J.forkTileL]
  split_ifs <;> rfl

/-- Exact full position-and-six-face identity with the ORIGINAL TDM order. -/
theorem actual_tdmStation_eq (j : Pass) (mu p b : Bool) :
    Tile.Construction.Passes.Out.OutgoingSource.tdmStation j mu p b =
      (Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove (tdmSpell j mu p b)) := by
  change ordered j mu p b ++ guide j mu p ++
    [(Tile.Checker.TreeStock.pos 31 1 0,
      Tile.Construction.Passes.Tdm.ForkFamily.forkTile j mu p)] = _
  rw [Tile.Construction.Passes.Tdn.StructJ.stationN, List.map_append, List.map_append,
    tdm_ordered j mu p b, tdm_guide j mu p b, tdm_fork j mu p b]
  simp [List.map_singleton, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

end Tile.Construction.Passes.Tdm.StationParents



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

-- source: Tile.Construction.Passes.Lift.CopyConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent ents P3 parentC allShapes)

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

open Tile.Construction.Chain.LiftOutBox (sx stations liftSt liftPass)

open Tile.Construction.Passes.Lift.PaintLiftGeom (tabOdd cellOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

noncomputable section

theorem P3_P (c : Pt) : P3 (P c) = c := rfl

theorem sx_injective (d : Int) : Function.Injective (sx d) := by
  intro a b h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    simp only [sx] at hx
    omega
  · have hs := congrArg (fun q : Pt => q.2) h
    exact hs

/-- Generated station cells are exactly the checked annotated shape cells. -/
theorem station_template (p : Parity) (b w : Bool) :
    liftSt (tabOdd p) b w = (ents p b w).map Ent.c := by
  have h := congrArg (List.map cellOf) (Tile.Construction.Passes.Lift.Lift1J.ents_map p b w)
  rw [Tile.Construction.Passes.Lift.PaintLiftGeom.station_cells] at h
  simpa only [List.map_map,Function.comp_def,cellOf,P3_P] using h.symm

/-- Distinct columns cannot share a station cell, including their only
possible common slab boundary. -/
theorem station_columns_disjoint (p : Parity) (b w c v : Bool)
    (a z : Ent) (ha : a ∈ ents p b w) (hz : z ∈ ents p c v)
    (i j : Nat) (hij : i < j) :
    sx (32*(i : Int)) a.c ≠ sx (32*(j : Int)) z.c := by
  obtain ⟨hax,hal,har⟩ := (allShapes p b w).slab a ha
  obtain ⟨hzx,hzl,hzr⟩ := (allShapes p c v).slab z hz
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg (fun q : Pt => q.2.1) he
  have hh := congrArg (fun q : Pt => q.2.2) he
  simp only [sx] at hx hy hh
  have hij' : (i : Int) < j := by exact_mod_cast hij
  have hright : a.c.1=31 := by omega
  have hleft : z.c.1= -1 := by omega
  obtain ⟨hboundary,hnot⟩ := hzl hleft
  rcases har hright with haend | haband
  · apply hnot
    apply Prod.ext hleft
    apply Prod.ext
    · have heq : a.c.2.1 = 1 := congrArg (fun q : Pt => q.2.1) haend
      simp only [parentC]
      omega
    · have heq : a.c.2.2 = 0 := congrArg (fun q : Pt => q.2.2) haend
      simp only [parentC]
      omega
  · rcases hboundary with hhigh | hlow <;> omega

/-- Arbitrary station shapes form a list without repeated cells. -/
theorem stations_nodup (p : Parity) (sh : List (Bool × Bool)) (i : Nat) :
    (stations (liftSt (tabOdd p)) i sh).Nodup := by
  induction sh generalizing i with
  | nil => exact List.nodup_nil
  | cons a sh ih =>
    rw [stations]
    apply List.nodup_append.mpr
    refine ⟨?_,ih (i+1),?_⟩
    · rw [station_template]
      exact ((allShapes p a.1 a.2).cells).map (sx_injective _)
    · intro x hx y hy he
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      rw [station_template] at hu
      obtain ⟨en,hen,rfl⟩ := List.mem_map.mp hu
      obtain ⟨k,hik,-,b,w,z,hz,rfl⟩ := Tile.Construction.Chain.LiftOutBox.mem_stations _ _ _ hy
      rw [station_template] at hz
      obtain ⟨zn,hzn,rfl⟩ := List.mem_map.mp hz
      exact station_columns_disjoint p a.1 a.2 b w en zn hen hzn i k (by omega) he

/-- The emitted source route has exactly the reference cells with its
terminal next-pass LU stand-in removed. -/
theorem route_cells_with_lu (n : Nat) :
    (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map cellOf ++ [(-1,18,8)] =
        Tile.Construction.Passes.Lift.Lift1RouteJ.cellsR n := by
  have h := congrArg (List.map P3)
    (Tile.Construction.Passes.Lift.Lift1RouteJ.routeM_fst
        (Tile.Construction.Passes.Lift.Lift1J.relabel (fun _ => "")) n)
  rw [Tile.Construction.Passes.Lift.PaintLiftRoute.routeM_relabel] at h
  change (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map (fun m => P3 m.1) ++ [(-1,18,8)] =
      _
  simp only [List.map_append,List.map_map,List.map_singleton,Function.comp_def,
    Tile.Construction.Passes.Lift.Lift1J.relabelMove,P3_P] at h
  change (Tile.Construction.Passes.Lift.Lift1RouteJ.routeR n).map (fun m => P3 m.1) ++ [(-1,18,8)] =
    (Tile.Construction.Passes.Lift.Lift1RouteJ.cellsR n).map id at h
  rw [List.map_id] at h
  exact h

/-- All cells of a full pass are distinct for any nonempty list of shapes. -/
theorem liftPass_nodup (p : Parity) (sh : List (Bool × Bool)) (hn : 1 ≤ sh.length) :
    (liftPass (tabOdd p) sh).Nodup := by
  have hR := Tile.Construction.Passes.Lift.Lift1RouteJ.cellsR_nodup sh.length hn
  rw [←route_cells_with_lu] at hR
  have hroute := (List.nodup_append.mp hR).1
  rw [liftPass,←Tile.Construction.Passes.Lift.PaintLiftGeom.route_cells (tabOdd p) sh.length hn]
  apply List.nodup_append.mpr
  refine ⟨stations_nodup p sh 0,hroute,?_⟩
  intro a ha r hr he
  obtain ⟨k,-,hkn,b,w,c,hc,rfl⟩ := Tile.Construction.Chain.LiftOutBox.mem_stations _ _ _ ha
  rw [station_template] at hc
  obtain ⟨en,hen,rfl⟩ := List.mem_map.mp hc
  have hrc : r ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.cellsR sh.length := by
    rw [←route_cells_with_lu]
    exact List.mem_append_left _ hr
  apply Tile.Construction.Passes.Lift.Lift1RouteJ.station_route_disjoint p b w en hen sh.length k
      (by omega) r hrc
  have hs : sx (32*(k : Int)) en.c = en.c + Tile.Construction.Passes.Lift.Lift1RouteJ.sh32
      (k : Int) := by
    rcases en.c with ⟨x,y,z⟩
    simp only [sx,Tile.Construction.Passes.Lift.Lift1RouteJ.sh32,Prod.mk_add_mk,add_zero]
  rw [←hs]
  exact he

/-- The emitted LIFT1 whole pass has distinct source positions, on its
original nonempty word and selected native key. -/
theorem lift1_positions_nodup (w : WordVersion) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits)=some key)
    (j : Fin 4) (hw : w.bits ≠ []) :
    (((SourcePiece.lift1 w p key live).moves j).map Prod.fst).Nodup := by
  have h := liftPass_nodup p (Tile.Construction.Passes.Lift.PaintLiftGeom.shapes p
      Tile.Construction.Passes.Lift.Lft1Control.initial w.bits)
    (by rw [Tile.Construction.Passes.Lift.PaintLiftGeom.shapes_length]; exact
            List.length_pos_of_ne_nil hw)
  rw [←Tile.Construction.Passes.Lift.PaintLiftGeom.lift1_pass_cells p key w.bits hw] at h
  have hp : ((Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits).map
      Prod.fst).Nodup := by
    apply List.Nodup.of_map P3
    change ((Tile.Construction.Passes.Lift.Lft1Shear.shearedPass p key w.bits).map
        (fun m => P3 m.1)).Nodup at h
    simpa only [List.map_map,Function.comp_def] using h
  simpa only [SourcePiece.moves,List.map_map,Function.comp_def] using hp

/-- Each emitted COPY whole pass has distinct source positions on its exact
word, parity, pass and mode. -/
theorem copy_positions_nodup (w : WordVersion) (p : Parity)
    (pass : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mode : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (j : Fin 4) (hw : w.bits ≠ []) :
    (((SourcePiece.copy w p pass mode).moves j).map Prod.fst).Nodup := by
  have h := liftPass_nodup p (w.bits.map fun b => (b,b))
    (by rw [List.length_map]; exact List.length_pos_of_ne_nil hw)
  rw [←Tile.Construction.Passes.Lift.PaintLiftGeom.copy_pass_cells p pass mode w.bits hw] at h
  have hp : ((Tile.Construction.Passes.Lift.CopyFamily.shearedPass p pass mode w.bits).map
      Prod.fst).Nodup := by
    apply List.Nodup.of_map P3
    change ((Tile.Construction.Passes.Lift.CopyFamily.shearedPass p pass mode w.bits).map
        (fun m => P3 m.1)).Nodup at h
    simpa only [List.map_map,Function.comp_def] using h
  simpa only [SourcePiece.moves,List.map_map,Function.comp_def] using hp

/-- Native placement preserves distinct source positions. -/
theorem placed_positions_nodup (f : NativeFrame) (ms :
    List Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (h : (ms.map Prod.fst).Nodup) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f ms).map Prod.fst).Nodup := by
  have hf : Function.Injective f.place := by
    intro u v h
    apply QuarterTurn.rotatePosition_injective (Tile.Construction.Native.QT.rhoPow f.turn.val)
    exact add_left_cancel h
  simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.map_map,Function.comp_def] using
      h.map hf

/-- The fully rendered and placed LIFT1 source pass has distinct positions. -/
theorem lift1_placed_positions_nodup (w : WordVersion) (p : Parity)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
      (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1 w.bits)=some key)
    (f : NativeFrame) (hw : w.bits ≠ []) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.lift1 w p key live).moves f.turn)).map Prod.fst).Nodup :=
  placed_positions_nodup f _ (lift1_positions_nodup w p key live f.turn hw)

/-- The fully rendered and placed COPY source pass has distinct positions. -/
theorem copy_placed_positions_nodup (w : WordVersion) (p : Parity)
    (pass : Tile.Construction.Passes.Lift.CopyFamily.Pass)
        (mode : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (f : NativeFrame) (hw : w.bits ≠ []) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f
      ((SourcePiece.copy w p pass mode).moves f.turn)).map Prod.fst).Nodup :=
  placed_positions_nodup f _ (copy_positions_nodup w p pass mode f.turn hw)

end

end Tile.Construction.Passes.Lift.CopyConsistent



end

-- source: Tile.Construction.Arm.Passes
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Arm.Passes

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage outMarks digVal sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind DelayRun NativeFrame SourcePiece Occurrence Engine WordVersion HandoffTarget travelReceiver OutExit OutColumn EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segs segAt legAt chainLegAt len tdnOff)

open Tile.Construction.Passes.Out.OutgoingFrames (legFrame)

open Tile.Construction.Passes.Out.OutgoingParity (runBit oddB)

open Tile.Construction.Travel.Word (stageWord stageVal chainVals slot)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainDigits chainId)

open Tile.Construction.Passes.Out.OutgoingEnvelope

section Handoff

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {frame frame' : NativeFrame}
  {ctx' : RunContext}

end Handoff

section Pass

variable {n : ℕ} {ρ : Root} {bay : Fin 3} {s idx i : ℕ} {f : NativeFrame}

/-- Under `At`, a DELAY context is its run's context. -/
theorem at_delay {ctx : RunContext} (hA : At n ρ bay s idx i ctx f) (run : DelayRun)
    (hk : ctx.kind = .delay run) : ctx = ⟨run.word, .delay run⟩ := by
  obtain ⟨-, -, -, -, hcl⟩ := hA
  cases hseg : segAt bay idx with
  | dly j =>
      rw [hseg] at hcl
      obtain ⟨run', hctx, -⟩ := hcl
      subst hctx
      have : run' = run := by simpa using hk
      rw [this]
  | out => rw [hseg] at hcl; rw [hcl.2.2.1] at hk; cases hk
  | lift =>
      rw [hseg] at hcl
      rcases hcl.2 with ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ | ⟨-, ⟨p, hp⟩, -⟩ <;>
        rw [hp] at hk <;> cases hk
  | trv j => rw [hseg] at hcl; obtain ⟨-, -, ⟨p, hp⟩, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdm j => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk
  | tdn => rw [hseg] at hcl; obtain ⟨-, h3, p, hp, -⟩ := hcl; rw [hp] at hk; cases hk

end Pass

section Root

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end Root

end Tile.Construction.Arm.Passes



end

end

-- source: Tile.Construction.Travel.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Travel.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt Ent P3 parentC)

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame Engine)

noncomputable section

/-- Every source TRAVEL station retains exactly the annotated native cells. -/
theorem native_station_positions (p : Parity) (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) :
    (Tile.Construction.Travel.TrvStation.stationPiece p s b).map Prod.fst =
    (Tile.Construction.Travel.J.entsT p b (Tile.Construction.Travel.TrvControl.written s b)).map
        (fun en => P en.c) := by
  rw [Tile.Construction.Travel.J.stationPiece_eqT,←Tile.Construction.Travel.J.entsT_map]
  simp only [List.map_map,Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-- Each actual local station has distinct positions. -/
theorem native_station_positions_nodup (p : Parity) (s : Tile.Construction.Travel.TrvControl.State)
    (b : Bool) :
    ((Tile.Construction.Travel.TrvStation.stationPiece p s b).map Prod.fst).Nodup := by
  rw [native_station_positions]
  simpa only [List.map_map,Function.comp_def] using
    ((Tile.Construction.Travel.J.allShapesT p b (Tile.Construction.Travel.TrvControl.written s
        b)).cells).map P_injective

/-- The actual reset-tail head is not in the emitted body; the whole
source return, with that head retained, has distinct positions. -/
theorem native_route_positions_nodup (p : Parity) (k : Tile.Construction.Travel.TrvKey.Key)
    (m : Nat) :
    ((Tile.Construction.Travel.J.trvRoute p k m).map Prod.fst).Nodup := by
  have hfull : ((Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map Prod.fst).Nodup := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst]
    exact (Tile.Construction.Passes.Out.BtermLiftJ.cellsM_nodup m).map P_injective
  have hbody : ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map Prod.fst).Nodup := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.map_append] at hfull
    exact (List.nodup_append.mp hfull).1
  have hhead : P (Tile.Construction.Passes.Out.BtermLiftJ.headCell m) ∉
      ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).map Prod.fst) := by
    intro hm
    have hf : P (Tile.Construction.Passes.Out.BtermLiftJ.headCell m) ∈
        ((Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map Prod.fst) := by
      rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq,List.map_append]
      exact List.mem_append_left _ hm
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hf
    obtain ⟨c,hc,he⟩ := List.mem_map.mp hf
    have he' := P_injective he
    subst c
    exact Tile.Construction.Passes.Out.BtermLiftJ.cellsM_off m _ hc
        (by simp [Tile.Construction.Passes.Out.BtermLiftJ.blockersL])
  have hsrc := List.nodup_cons.mpr ⟨hhead,hbody⟩
  simpa only [Tile.Construction.Travel.J.trvRoute,Tile.Construction.Travel.J.outRouteRL,
      List.map_map,List.map_cons,
    Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove] using hsrc

/-- The native station slabs separate distinct positive source columns. -/
theorem native_station_columns_disjoint (p : Parity) (b w c v : Bool)
    (a z : Ent) (ha : a ∈ Tile.Construction.Travel.J.entsT p b w)
        (hz : z ∈ Tile.Construction.Travel.J.entsT p c v)
    (i j : Nat) (hij : i < j) :
    sx (32*(i : Int)) a.c ≠ sx (32*(j : Int)) z.c := by
  obtain ⟨hax,hal,har⟩ := (Tile.Construction.Travel.J.allShapesT p b w).slab a ha
  obtain ⟨hzx,hzl,hzr⟩ := (Tile.Construction.Travel.J.allShapesT p c v).slab z hz
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg (fun q : Pt => q.2.1) he
  have hh := congrArg (fun q : Pt => q.2.2) he
  simp only [sx] at hx hy hh
  have hij' : (i : Int) < j := by exact_mod_cast hij
  have hright : a.c.1=31 := by omega
  have hleft : z.c.1= -1 := by omega
  obtain ⟨hboundary,hnot⟩ := hzl hleft
  rcases har hright with haend | haband
  · apply hnot
    apply Prod.ext hleft
    apply Prod.ext
    · have heq : a.c.2.1 = 1 := congrArg (fun q : Pt => q.2.1) haend
      simp only [parentC]
      omega
    · have heq : a.c.2.2 = 0 := congrArg (fun q : Pt => q.2.2) haend
      simp only [parentC]
      omega
  · rcases hboundary with hhigh | hlow <;> omega

/-- The actual source station uses the positive column index, its actual prefix
control state and its actual read bit. -/
theorem station_positions (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Fin w.bits.length) (turn : Fin 4) :
    ((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst =
    (Tile.Construction.Travel.J.entsT p (w.bits[c.val])
      (Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
        (w.bits[c.val]))).map (fun en => P (sx (32*(c.val : Int)) en.c)) := by
  simp only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,List.map_map,
      Function.comp_def]
  change (Tile.Construction.Travel.TrvStation.stationPiece p
      (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val])).map
      (fun m => Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin
          w.bits.length c.val) m.1) = _
  have h := congrArg (List.map (Position.translate
    (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val)))
    (native_station_positions p (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val]))
  simp only [List.map_map,Function.comp_def] at h
  rw [h]
  apply List.map_congr_left
  intro en hen
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt]
  funext q
  fin_cases q <;> simp [P,sx,Position.translate,add_comm]

/-- Distinct actual station columns share no source position. -/
theorem station_positions_disjoint (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c d : Fin w.bits.length) (hcd : c ≠ d) (turn : Fin 4) :
    List.Disjoint (((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst)
      (((SourcePiece.travelStation w p mode d).moves turn).map Prod.fst) := by
  intro q hqc hqd
  rw [station_positions] at hqc hqd
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hqc
  obtain ⟨z,hz,he⟩ := List.mem_map.mp hqd
  have hh := P_injective he
  rcases lt_or_gt_of_ne (show c.val ≠ d.val from fun h => hcd (Fin.ext h)) with hlt | hgt
  · exact native_station_columns_disjoint p _ _ _ _ a z ha hz c.val d.val hlt hh.symm
  · exact native_station_columns_disjoint p _ _ _ _ z a hz ha d.val c.val hgt hh

/-- Every actual source station has distinct positions after its column shift. -/
theorem station_positions_nodup (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (c : Fin w.bits.length) (turn : Fin 4) :
    (((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst).Nodup := by
  have h := native_station_positions_nodup p
    (Engine.stateAt (.travel mode) w.bits c.val) (w.bits[c.val])
  have hs := h.map (Position.translate_injective
    (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val))
  simpa only [SourcePiece.moves,Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,List.map_map,
    Function.comp_def] using hs

/-- All actual stations together have distinct source positions. -/
theorem stations_positions_nodup (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) :
    (((List.finRange w.bits.length).flatMap fun c =>
      (SourcePiece.travelStation w p mode c).moves turn).map Prod.fst).Nodup := by
  rw [List.map_flatMap,List.nodup_flatMap]
  refine ⟨fun c hc => station_positions_nodup w p mode c turn,?_⟩
  exact (List.nodup_finRange _).pairwise_of_forall_ne
    (fun c hc d hd hcd => station_positions_disjoint w p mode c d hcd turn)

/-- The actual rendered return retains its reset-tail head and has distinct
positions for the original word and actual live key. -/
theorem route_positions_nodup (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live key))
    (turn : Fin 4) :
    (((SourcePiece.travelRoute w p mode key live).moves turn).map Prod.fst).Nodup := by
  simpa only [SourcePiece.moves,List.map_map,Function.comp_def] using
    native_route_positions_nodup p key (w.bits.length-1)

/-- The shear leaves x translations independent of the y threshold. -/
theorem shearCell_sx (d : Int) (c : Pt) :
    shearCell (sx d c) = sx d (shearCell c) := rfl

/-- Even when its faces are repaired, the pending previous move is emitted
at its retained position. -/
theorem shearGoL_previous_mem (old shifted : Tile.Construction.Passes.Lift.Lift1J.MoveL)
    (rest : List Tile.Construction.Passes.Lift.Lift1J.MoveL) :
    shifted.1 ∈ (Tile.Construction.Passes.Lift.Lift1J.shearGoL old shifted rest).map Prod.fst := by
  cases rest with
  | nil => exact List.mem_singleton_self _
  | cons cur rest =>
    simp only [Tile.Construction.Passes.Lift.Lift1J.shearGoL]
    split_ifs <;> exact List.mem_cons_self

/-- Every original tail vertex occurs at its shifted position. Bridge
insertion and face edits do not remove original vertices. -/
theorem shearGoL_tail_mem (rest : List Tile.Construction.Passes.Lift.Lift1J.MoveL) :
    ∀ (old shifted m : Tile.Construction.Passes.Lift.Lift1J.MoveL), m ∈ rest →
      (Tile.Construction.Passes.Lift.Lift1J.shiftedL m).1 ∈
          (Tile.Construction.Passes.Lift.Lift1J.shearGoL old shifted rest).map Prod.fst := by
  induction rest with
  | nil => intro old shifted m hm; cases hm
  | cons cur rest ih =>
    intro old shifted m hm
    have hrec (next : Tile.Construction.Passes.Lift.Lift1J.MoveL)
        (hn : next.1=(Tile.Construction.Passes.Lift.Lift1J.shiftedL cur).1) :
        (Tile.Construction.Passes.Lift.Lift1J.shiftedL m).1 ∈
            (Tile.Construction.Passes.Lift.Lift1J.shearGoL cur next rest).map Prod.fst := by
      rcases List.mem_cons.mp hm with he | hm
      · subst m
        rw [←hn]
        exact shearGoL_previous_mem cur next rest
      · exact ih cur next m hm
    simp only [Tile.Construction.Passes.Lift.Lift1J.shearGoL]
    split_ifs
    · simp only [List.map_cons,List.map_append]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (hrec _ rfl))
    · simp only [List.map_cons,List.map_append]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ (hrec _ rfl))
    · simp only [List.map_cons]
      exact List.mem_cons_of_mem _ (hrec _ rfl)

/-- Every vertex of the exact original move list has an actual emitted
sheared vertex; no equality of its possibly repaired tile is asserted. -/
theorem shearMovesL_position_mem (ms : List Tile.Construction.Passes.Lift.Lift1J.MoveL)
    (m : Tile.Construction.Passes.Lift.Lift1J.MoveL)
    (hm : m ∈ ms) :
    (Tile.Construction.Passes.Lift.Lift1J.shiftedL m).1 ∈
        (Tile.Construction.Passes.Lift.Lift1J.shearMovesL ms).map Prod.fst := by
  cases ms with
  | nil => cases hm
  | cons first rest =>
    rcases List.mem_cons.mp hm with he | hm
    · subst m
      exact shearGoL_previous_mem first (Tile.Construction.Passes.Lift.Lift1J.shiftedL first) rest
    · exact shearGoL_tail_mem rest first (Tile.Construction.Passes.Lift.Lift1J.shiftedL first) m hm

/-- An original unsheared station move has a genuinely emitted annotated
sheared station entry at its shifted position. -/
theorem stationPieceL_shifted_mem (p : Parity) (b v : Bool)
    (m : Tile.Construction.Passes.Lift.Lift1J.MoveL)
    (hm : m ∈ Tile.Construction.Passes.Lift.Lift1J.stationPieceL p b v) :
    ∃ en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p b v, en.c = shearCell (P3 m.1) := by
  have hs := shearMovesL_position_mem _ m hm
  change (Tile.Construction.Passes.Lift.Lift1J.shiftedL m).1 ∈
      (Tile.Construction.Passes.Lift.Lift1J.stationL p b v).map Prod.fst at hs
  rw [←Tile.Construction.Passes.Lift.Lift1J.ents_map,List.map_map] at hs
  obtain ⟨en,hen,he⟩ := List.mem_map.mp hs
  have hc := congrArg P3 he
  change en.c = shearCell (P3 m.1) at hc
  exact ⟨en,hen,hc⟩

/-- A vertex of an actual positioned source station maps into its actual
column of the checked sheared shape, with the same threshold shear. -/
theorem actual_station_shifted_mem (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length) (turn : Fin 4)
    (a : Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (ha : a ∈ (SourcePiece.travelStation w p mode c).moves turn) :
    ∃ en ∈ Tile.Construction.Passes.Lift.Lift1J.ents p (w.bits[c.val])
        (Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
            (w.bits[c.val])),
      shearCell (P3 a.1) = sx (32*(c.val : Int)) en.c := by
  have hp : a.1 ∈ ((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst :=
    List.mem_map.mpr ⟨a,ha,rfl⟩
  rw [station_positions] at hp
  obtain ⟨enT,henT,he⟩ := List.mem_map.mp hp
  have hm : (P enT.c,enT.t) ∈ Tile.Construction.Passes.Lift.Lift1J.stationPieceL p (w.bits[c.val])
      (Tile.Construction.Travel.TrvControl.written (Engine.stateAt (.travel mode) w.bits c.val)
          (w.bits[c.val])) := by
    rw [←Tile.Construction.Travel.J.entsT_map]
    exact List.mem_map.mpr ⟨enT,henT,rfl⟩
  obtain ⟨en,hen,hcell⟩ := stationPieceL_shifted_mem _ _ _ _ hm
  refine ⟨en,hen,?_⟩
  rw [←he]
  change shearCell (sx (32*(c.val : Int)) enT.c) = sx (32*(c.val : Int)) en.c
  rw [shearCell_sx]
  change en.c = shearCell enT.c at hcell
  rw [hcell]

/-- Every actual station avoids the emitted reset-tail head. This uses the
right station slab face, not a coarse box or the non-emitted next LU. -/
theorem actual_station_ne_head (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (c : Fin w.bits.length) (turn : Fin 4)
    (a : Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (ha : a ∈ (SourcePiece.travelStation w p mode c).moves turn) :
    a.1 ≠ P (Tile.Construction.Passes.Out.BtermLiftJ.headCell (w.bits.length-1)) := by
  have hp : a.1 ∈ ((SourcePiece.travelStation w p mode c).moves turn).map Prod.fst :=
    List.mem_map.mpr ⟨a,ha,rfl⟩
  rw [station_positions] at hp
  obtain ⟨en,hen,he⟩ := List.mem_map.mp hp
  obtain ⟨hslab,-,hright⟩ := (Tile.Construction.Travel.J.allShapesT p _ _).slab en hen
  intro hh
  have hcell := P_injective (he.trans hh)
  have hx := congrArg Prod.fst hcell
  have hy := congrArg (fun q : Pt => q.2.1) hcell
  have hz := congrArg (fun q : Pt => q.2.2) hcell
  have hlen : w.bits.length-1+1=w.bits.length := by have := c.isLt;omega
  simp only [sx,Tile.Construction.Passes.Out.BtermLiftJ.headCell,hlen,
      Tile.Construction.Passes.Out.BtermLiftJ.sh,
    Prod.fst_add,Prod.snd_add,zero_add,add_zero] at hx hy hz
  have hx31 : en.c.1=31 := by have := c.isLt;omega
  rcases hright hx31 with hend | hhigh
  · have hy1 : en.c.2.1=1 := congrArg (fun q : Pt => q.2.1) hend
    omega
  · omega

open Tile.Checker.FiniteSingletonTrace (PhysicalMove)

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headC cellsM mem_segsC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)

theorem sigma_shift (c : Pt) (k : Nat) :
    shearCell (c + sh k) =
      shearCell (c + sh 1) + sh32 ((k : Int) - 1) := by
  rcases c with ⟨x, y, z⟩
  apply Prod.ext
  · simp [shearCell, sh, sh32]
    ring
  · simp [shearCell, sh, sh32]

theorem tailPath_check :
    (tailC.all fun c =>
      decide (shearCell (c + sh 1) ∈ cT)) = true := by
  decide +kernel

theorem firstPath_check :
    ((segC .first).all fun c =>
      decide (shearCell (c + sh 1) ∈ cS true)) = true := by
  decide +kernel

theorem middlePath_check :
    ((segC .middle).all fun c =>
      decide (shearCell (c + sh 1) ∈ cS false)) = true := by
  decide +kernel

theorem headPath_check :
    (headC.all fun c =>
      decide (shearCell (c + sh 0) ∈ cH)) = true := by
  decide +kernel

theorem tailPath_mem {c : Pt} (h : c ∈ tailC) :
    shearCell (c + sh 1) ∈ cT :=
  of_decide_eq_true ((List.all_eq_true.mp tailPath_check) c h)

theorem firstPath_mem {c : Pt} (h : c ∈ segC .first) :
    shearCell (c + sh 1) ∈ cS true :=
  of_decide_eq_true ((List.all_eq_true.mp firstPath_check) c h)

theorem middlePath_mem {c : Pt} (h : c ∈ segC .middle) :
    shearCell (c + sh 1) ∈ cS false :=
  of_decide_eq_true ((List.all_eq_true.mp middlePath_check) c h)

theorem headPath_mem {c : Pt} (h : c ∈ headC) :
    shearCell (c + sh 0) ∈ cH :=
  of_decide_eq_true ((List.all_eq_true.mp headPath_check) c h)

/--
Structural membership for EVERY number m of return segments. Importantly,
the source's mem_segsC is an induction over arbitrary repetitions; nothing
is enumerated as m varies.
-/
theorem cellsM_sigma_mem (m : Nat) {q : Pt} (hq : q ∈ cellsM m) :
    shearCell q ∈ cellsR (m + 1) := by
  simp only [cellsM, List.mem_append] at hq
  rcases hq with ht | hf | hm | hh
  · -- Tail at sh (m+1); it is a subset of the sheared LIFT tail cT.
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    unfold cellsR
    apply List.mem_append.mpr
    left
    exact List.mem_map.mpr
      ⟨shearCell (u + sh 1), tailPath_mem hu,
        (sigma_shift u (m + 1)).symm⟩
  · -- First (east-most) segment; source index m in the LIFT list.
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hf
    unfold cellsR
    apply List.mem_append.mpr
    right
    apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    refine ⟨m, ?_, ?_⟩
    · exact List.mem_reverse.mpr
        (List.mem_range.mpr (by omega))
    · have hfirst : decide (m + 1 = m + 1) = true := by simp
      simp only [hfirst]
      apply List.mem_map.mpr
      refine ⟨shearCell (u + sh 1), firstPath_mem hu, ?_⟩
      have hindex : (((m + 1 : Nat) : Int) - 1) = (m : Int) := by
        push_cast
        omega
      simpa only [hindex] using (sigma_shift u (m + 1)).symm
  · -- Arbitrarily many middle segments, decomposed by mem_segsC.
    obtain ⟨k, hk1, hkm, u, hu, rfl⟩ := mem_segsC hm
    unfold cellsR
    apply List.mem_append.mpr
    right
    apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    refine ⟨k - 1, ?_, ?_⟩
    · exact List.mem_reverse.mpr
        (List.mem_range.mpr (by omega))
    · have hnotfirst : decide ((k - 1) + 1 = m + 1) = false :=
        decide_eq_false (by omega)
      simp only [hnotfirst]
      apply List.mem_map.mpr
      refine ⟨shearCell (u + sh 1), middlePath_mem hu, ?_⟩
      have hindex : (((k - 1 : Nat) : Int)) = (k : Int) - 1 := by
        omega
      simpa only [hindex] using (sigma_shift u k).symm
  · -- The terminal head and (unemitted) LU in cellsM.
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hh
    unfold cellsR
    apply List.mem_append.mpr
    right
    apply List.mem_append.mpr
    right
    exact List.mem_map.mpr
      ⟨shearCell (u + sh 0), headPath_mem hu,
        by simp [sh32]⟩

/--
REQUESTED EXACT SOURCE LEMMA.
Here r is a real element of Tile.Construction.Passes.Out.BtermLiftJ.bodyM m, with its original Port
tile intact. The predicate refers only to its position, sheared by sigmaPos.
No key, mode, live witness, or new disjointness assumption is required.
-/
theorem bodyM_sigma_mem (m : Nat)
    (r : PhysicalMove 3 Tile.Construction.Family.SelectKeyedRoute.Port)
    (hr : r ∈ Tile.Construction.Passes.Out.BtermLiftJ.bodyM m) :
    shearCell (P3 r.1) ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.cellsR (m + 1) := by
  have hroute : r ∈ Tile.Construction.Passes.Out.BtermLiftJ.routeM m := by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq]
    exact List.mem_append.mpr (Or.inl hr)
  have hpos : r.1 ∈
      ((Tile.Construction.Passes.Out.BtermLiftJ.routeM m).map Prod.fst) :=
    List.mem_map_of_mem hroute
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_fst] at hpos
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp hpos
  rw [← heq]
  change shearCell q ∈ Tile.Construction.Passes.Lift.Lift1RouteJ.cellsR (m+1)
  exact cellsM_sigma_mem m hq

/-- Exact positions of the actually emitted return, retaining its reset
head and its original body and excluding the reference successor LU. -/
theorem route_positions (w : WordVersion) (p : Parity) (mode : Tile.Construction.Travel.TrvKey.Mode)
    (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live key))
    (turn : Fin 4) :
    ((SourcePiece.travelRoute w p mode key live).moves turn).map Prod.fst =
      P (Tile.Construction.Passes.Out.BtermLiftJ.headCell (w.bits.length-1)) ::
        (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (w.bits.length-1)).map Prod.fst := by
  simp only [SourcePiece.moves,Tile.Construction.Travel.J.trvRoute,
      Tile.Construction.Travel.J.outRouteRL,
    List.map_map,List.map_cons,Function.comp_def,Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-- An actual source station and the actual keyed return share no position.
The body case transfers a hypothetical collision through the same shear
into the checked sheared LIFT station/route separation theorem. -/
theorem station_route_positions_disjoint (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (key : Tile.Construction.Travel.TrvKey.Key)
    (live : Tile.Construction.Travel.TrvControl.finalKey
        (Engine.finalState (.travel mode) w.bits)=some (.live key))
    (c : Fin w.bits.length) (turn : Fin 4)
        (a b : Tile.Construction.Passes.Out.OutgoingSource.StringMove)
    (ha : a ∈ (SourcePiece.travelStation w p mode c).moves turn)
    (hb : b ∈ (SourcePiece.travelRoute w p mode key live).moves turn) : a.1 ≠ b.1 := by
  have hp : b.1 ∈ ((SourcePiece.travelRoute w p mode key live).moves turn).map Prod.fst :=
    List.mem_map.mpr ⟨b,hb,rfl⟩
  rw [route_positions] at hp
  intro heq
  rcases List.mem_cons.mp hp with hhead | hbody
  · exact actual_station_ne_head w p mode c turn a ha (heq.trans hhead)
  · obtain ⟨r,hr,hrpos⟩ := List.mem_map.mp hbody
    obtain ⟨en,hen,hshift⟩ := actual_station_shifted_mem w p mode c turn a ha
    have hroute := bodyM_sigma_mem (w.bits.length-1) r hr
    have hlen : w.bits.length-1+1=w.bits.length := by have := c.isLt;omega
    rw [hlen] at hroute
    apply Tile.Construction.Passes.Lift.Lift1RouteJ.station_route_disjoint p _ _ en hen
        w.bits.length c.val c.isLt
      (shearCell (P3 r.1)) hroute
    have hs : en.c + sh32 (c.val : Int) = sx (32*(c.val : Int)) en.c := by
      rcases en.c with ⟨x,y,z⟩
      simp only [sx,sh32,Prod.mk_add_mk,add_zero]
    exact hs.trans (hshift.symm.trans
      (congrArg (fun q => shearCell (P3 q)) (heq.trans hrpos.symm)))

/-- All positions in the exact emitted TRAVEL pass are distinct, on every
original word and mode. The optional return uses its own actual live key. -/
theorem travel_positions_nodup (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (turn : Fin 4) :
    (((Tile.Construction.Arm.Passes.travelPieces w p mode).flatMap
      (fun piece => piece.moves turn)).map Prod.fst).Nodup := by
  simp only [Tile.Construction.Arm.Passes.travelPieces,List.flatMap_append,List.flatMap_map,
    Function.comp_def,List.map_append]
  split_ifs with hkey
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append]
    apply List.nodup_append.mpr
    refine ⟨stations_positions_nodup w p mode turn,
      route_positions_nodup w p mode hkey.choose hkey.choose_spec turn,?_⟩
    intro x hx y hy he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨c,hc,hac⟩ := List.mem_flatMap.mp ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact station_route_positions_disjoint w p mode hkey.choose hkey.choose_spec c turn a b hac hb
        he
  · simpa only [List.flatMap_nil,List.map_nil,List.append_nil] using
      stations_positions_nodup w p mode turn

/-- Native placement preserves the full emitted TRAVEL pass's distinct
positions, including the actual route head and complete original body. -/
theorem travel_placed_positions_nodup (w : WordVersion) (p : Parity)
    (mode : Tile.Construction.Travel.TrvKey.Mode) (f : NativeFrame) :
    ((Tile.Construction.Intake.DeliveryMoves.placed f ((Tile.Construction.Arm.Passes.travelPieces w
        p mode).flatMap
      (fun piece => piece.moves f.turn))).map Prod.fst).Nodup :=
  Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup f _
      (travel_positions_nodup w p mode f.turn)

end

end Tile.Construction.Travel.Consistent



end

-- source: Tile.Construction.Arm.Parents
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.Tail

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

/-- Every scheduled source word has the protocol's positive word length. -/
theorem at_bits_nonempty {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    {ctx : Tile.Construction.Passes.Out.OutgoingSource.RunContext} {frame : NativeFrame}
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ctx frame) :
        ctx.word.bits ≠ [] := by
  intro hz
  have hlen := hA.2.2.1
  have hpos := Tile.Construction.Model.PayloadScale.two_le_wordLengthR5 n
  rw [hz] at hlen
  simp only [List.length_nil] at hlen
  omega

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

end Travel

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

end

end Tile.Construction.Arm.Parents



end

-- source: Tile.Construction.Passes.Tdm.TdnConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.TdnConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece WordVersion NativeFrame)

open Tile.Construction.Passes.Out.BtermLiftJ (P P_injective)

open Tile.Construction.Chain.LiftOutBox (sx)

open Tile.Construction.Passes.Lift.Lift1J (Pt Ent LL)

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

theorem sx_injective (d : Int) :
    Function.Injective (sx d) := by
  intro a b h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    simp only [sx] at hx
    omega
  · simpa only [sx] using congrArg (fun q : Pt => q.2) h

/-- The same full local station geometry is used in both families.
    Only position is projected; there is NO identification of tiles. -/
theorem relabelled_shape_positions (p b : Bool) (g : LL → String) :
    (((Tile.Construction.Passes.Tdn.StructJ.stationN p b).map
      (Tile.Construction.Passes.Lift.Lift1J.relabelMove g)).map Prod.fst) =
      (Tile.Construction.Passes.Tdn.StructJ.entsN p b).map (fun en => P en.c) := by
  rw [← Tile.Construction.Passes.Tdn.StructJ.entsN_map]
  simp only [List.map_map, Function.comp_def, Tile.Construction.Passes.Lift.Lift1J.relabelMove]

/-- The exact column shift, arbitrary source spelling and unchanged
    renderer yield the common shape positions. -/
theorem shifted_shape_positions (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) (g : LL → String) (turn : Fin 4) :
    (((Tile.Construction.Passes.Out.OutgoingSource.shiftMoves
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length c.val)
      ((Tile.Construction.Passes.Tdn.StructJ.stationN p (w.bits[c.val]'c.isLt)).map
        (Tile.Construction.Passes.Lift.Lift1J.relabelMove g))).map
      (fun m => (m.1,Tile.Construction.Passes.Out.OutgoingSource.plainTile turn m.2))).map
          Prod.fst) =
    (Tile.Construction.Passes.Tdn.StructJ.entsN p (w.bits[c.val]'c.isLt)).map
      (fun en => P (sx (32 * (c.val : Int)) en.c)) := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.shiftMoves,List.map_map,Function.comp_def]
  have hp := congrArg (List.map
      (Position.translate (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin w.bits.length
          c.val)))
    (relabelled_shape_positions p (w.bits[c.val]'c.isLt) g)
  simp only [List.map_map,Function.comp_def] at hp
  rw [hp]
  apply List.map_congr_left
  intro en hen
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ c.isLt]
  funext q
  fin_cases q <;> simp [P,sx,Position.translate,add_comm]

/-- TDN's original source, including bridges and full source spelling. -/
theorem tdnStation_positions (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass)
    (p : Bool) (c : Fin w.bits.length) (turn : Fin 4) :
    (((SourcePiece.tdnStation w j p c).moves turn).map Prod.fst) =
      stationSites w p c := by
  simpa only [SourcePiece.moves,Tile.Construction.Passes.Tdn.StructJ.srcStation_eq,
    stationSites] using
    shifted_shape_positions w p c
      (Tile.Construction.Passes.Tdn.StructJ.spellN j p (w.bits[c.val]'c.isLt)) turn

/-- TDM's different real source tile at *exactly* the same shape sites. -/
theorem tdmStation_positions (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu p : Bool) (c : Fin w.bits.length) (turn : Fin 4) :
    (((SourcePiece.tdmStation w j mu p c).moves turn).map Prod.fst) =
      stationSites w p c := by
  simpa only [SourcePiece.moves,
    Tile.Construction.Passes.Tdm.StationParents.actual_tdmStation_eq,stationSites] using
    shifted_shape_positions w p c
      (Tile.Construction.Passes.Tdm.StationParents.tdmSpell j mu p (w.bits[c.val]'c.isLt)) turn

/-- Slab separation for any two of the four source shapes.
    The only possible x overlap for i<j is 31 against -1. -/
theorem shape_columns_disjoint (p b b' : Bool)
    (a z : Ent) (ha : a ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b)
    (hz : z ∈ Tile.Construction.Passes.Tdn.StructJ.entsN p b')
    (i j : Nat) (hij : i < j) :
    sx (32 * (i : Int)) a.c ≠ sx (32 * (j : Int)) z.c := by
  obtain ⟨hax,hal,har⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b).slab a ha
  obtain ⟨hzx,hzl,hzr⟩ := (Tile.Construction.Passes.Tdn.StructJ.allShapesN p b').slab z hz
  intro he
  have hx := congrArg Prod.fst he
  have hy := congrArg (fun q : Pt => q.2.1) he
  have hh := congrArg (fun q : Pt => q.2.2) he
  simp only [sx] at hx hy hh
  have hij' : (i : Int) < j := by exact_mod_cast hij
  have hright : a.c.1 = 31 := by omega
  have hleft : z.c.1 = -1 := by omega
  obtain ⟨hboundary,hnot⟩ := hzl hleft
  rcases har hright with haend | haband
  · apply hnot
    apply Prod.ext hleft
    apply Prod.ext
    · have heq : a.c.2.1 = 1 :=
        congrArg (fun q : Pt => q.2.1) haend
      simp only [Tile.Construction.Passes.Lift.Lift1J.parentC]
      omega
    · have heq : a.c.2.2 = 0 :=
        congrArg (fun q : Pt => q.2.2) haend
      simp only [Tile.Construction.Passes.Lift.Lift1J.parentC]
      omega
  · rcases hboundary with hhigh | hlow <;> omega

theorem stationSites_nodup (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length) :
    (stationSites w p c).Nodup := by
  unfold stationSites
  have h := ((Tile.Construction.Passes.Tdn.StructJ.allShapesN p (w.bits[c.val]'c.isLt)).cells).map
    (sx_injective (32 * (c.val : Int)))
  simpa only [List.map_map,Function.comp_def] using h.map P_injective

theorem stationSites_disjoint (w : WordVersion) (p : Bool)
    (c d : Fin w.bits.length) (hcd : c ≠ d) :
    List.Disjoint (stationSites w p c) (stationSites w p d) := by
  intro q hqc hqd
  unfold stationSites at hqc hqd
  obtain ⟨a,ha,he⟩ := List.mem_map.mp hqc
  obtain ⟨z,hz,he'⟩ := List.mem_map.mp hqd
  have hh := P_injective (he.trans he'.symm)
  rcases lt_or_gt_of_ne
    (show c.val ≠ d.val from fun h => hcd (Fin.ext h)) with hlt | hgt
  · exact shape_columns_disjoint p _ _ a z ha hz c.val d.val hlt hh
  · exact shape_columns_disjoint p _ _ z a hz ha d.val c.val hgt hh.symm

/-- Any word's entire station row, arbitrary bits, has no repeated site. -/
theorem allStationSites_nodup (w : WordVersion) (p : Bool) :
    (allStationSites w p).Nodup := by
  unfold allStationSites
  rw [List.nodup_flatMap]
  refine ⟨fun c hc => stationSites_nodup w p c,?_⟩
  exact (List.nodup_finRange _).pairwise_of_forall_ne
    (fun c hc d hd hcd => stationSites_disjoint w p c d hcd)

/-- Every route *body* position belongs to the original routeM's full
    cellsR set; the nonemitted LU is the only deleted source move. -/
theorem routeBody_cells (n : Nat)
    {L' : Type} [DecidableEq L']
    (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 L')
    {q : Position 3}
    (hq : q ∈ ((Tile.Construction.Passes.Tdn.RouteJ.routeBody M n).map Prod.fst)) :
    q ∈ (Tile.Construction.Passes.Tdn.RouteJ.cellsR n).map P := by
  have hf := Tile.Construction.Passes.Tdn.RouteJ.routeM_fst M n
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,List.map_append] at hf
  rw [←hf]
  exact List.mem_append_left _ hq

theorem routeBody_nodup (n : Nat) (hn : 1 ≤ n)
    {L' : Type} [DecidableEq L']
    (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 L') :
    ((Tile.Construction.Passes.Tdn.RouteJ.routeBody M n).map Prod.fst).Nodup := by
  have hfull : ((Tile.Construction.Passes.Tdn.RouteJ.routeM M n).map Prod.fst).Nodup := by
    rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_fst]
    exact (Tile.Construction.Passes.Tdn.RouteJ.cellsR_nodup n hn).map P_injective
  rw [Tile.Construction.Passes.Tdn.RouteJ.routeM_split,List.map_append] at hfull
  exact (List.nodup_append.mp hfull).1

theorem site_route_disjoint (w : WordVersion) (p : Bool)
    (c : Fin w.bits.length)
    {L' : Type} [DecidableEq L']
    (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 L')
    {q : Position 3}
    (hs : q ∈ stationSites w p c)
    (hr : q ∈ ((Tile.Construction.Passes.Tdn.RouteJ.routeBody M w.bits.length).map Prod.fst)) :
    False := by
  unfold stationSites at hs
  obtain ⟨en,hen,he⟩ := List.mem_map.mp hs
  obtain ⟨r,hr,her⟩ := List.mem_map.mp (routeBody_cells _ M hr)
  have hp : sx (32 * (c.val : Int)) en.c = r :=
    P_injective (he.trans her.symm)
  have hshift : en.c + Tile.Construction.Passes.Tdn.RouteJ.sh32 (c.val : Int) =
      sx (32 * (c.val : Int)) en.c := by
    rcases en.c with ⟨x,y,z⟩
    simp [Tile.Construction.Passes.Tdn.RouteJ.sh32,sx]
  have hbad := Tile.Construction.Passes.Tdn.RouteJ.station_route_disjoint p
    (w.bits[c.val]'c.isLt) en hen w.bits.length c.val c.isLt r hr
  exact hbad (hshift.trans hp)

theorem shape_pass_nodup (w : WordVersion) (p : Bool)
    (M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 String)
    (hn : 1 ≤ w.bits.length) :
    (allStationSites w p ++
      (Tile.Construction.Passes.Tdn.RouteJ.routeBody M w.bits.length).map Prod.fst).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨allStationSites_nodup w p,
    routeBody_nodup w.bits.length hn M,?_⟩
  intro a ha b hb he
  unfold allStationSites at ha
  obtain ⟨c,hc,has⟩ := List.mem_flatMap.mp ha
  exact site_route_disjoint w p c M has (he.symm ▸ hb)

/-- The real TDN pass, with every station and the *emitted* original
    route including its actual final gate, has distinct source sites. -/
theorem tdn_positions_nodup (w : WordVersion)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (turn : Fin 4)
    (hn : 1 ≤ w.bits.length) :
    (((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j p⟩).flatMap
      (fun Q => Q.moves turn)).map Prod.fst).Nodup := by
  let M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 String :=
      GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT j p)
  have hs :
      (((List.finRange w.bits.length).flatMap
        (fun c => (SourcePiece.tdnStation w j p c).moves turn)).map Prod.fst) =
      allStationSites w p := by
    simp only [List.map_flatMap]
    unfold allStationSites
    apply congrArg (fun g : Fin w.bits.length → List (Position 3) =>
      (List.finRange w.bits.length).flatMap g)
    funext c
    exact tdnStation_positions w j p c turn
  have hr :
      (((SourcePiece.tdnRoute w j p).moves turn).map Prod.fst) =
      ((Tile.Construction.Passes.Tdn.RouteJ.routeBody M w.bits.length).map Prod.fst) := by
    simp only [SourcePiece.moves,List.map_map,Function.comp_def]
    rfl
  simp only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_append,
    List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_append]
  rw [hs,hr]
  exact shape_pass_nodup w p M hn

/-- TDM uses the *same checked sites*, but distinct original mode-specific
    tiles and its own original route spelling. -/
theorem tdm_positions_nodup (w : WordVersion)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (turn : Fin 4)
    (hn : 1 ≤ w.bits.length) :
    (((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j mu p⟩).flatMap
      (fun Q => Q.moves turn)).map Prod.fst).Nodup := by
  let M : PhysicalTile 3 Tile.Construction.Passes.Lift.Lift1RouteJ.LR → PhysicalTile 3 String :=
      GlueLift.liftTile (Tile.Construction.Passes.Out.OutgoingSource.tdmRouteSpell j mu p)
  have hs :
      (((List.finRange w.bits.length).flatMap
        (fun c => (SourcePiece.tdmStation w j mu p c).moves turn)).map Prod.fst) =
      allStationSites w p := by
    simp only [List.map_flatMap]
    unfold allStationSites
    apply congrArg (fun g : Fin w.bits.length → List (Position 3) =>
      (List.finRange w.bits.length).flatMap g)
    funext c
    exact tdmStation_positions w j mu p c turn
  have hr :
      (((SourcePiece.tdmRoute w j mu p).moves turn).map Prod.fst) =
      ((Tile.Construction.Passes.Tdn.RouteJ.routeBody M w.bits.length).map Prod.fst) := by
    simp only [SourcePiece.moves,List.map_map,Function.comp_def]
    rfl
  simp only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_append,
    List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.map_append]
  rw [hs,hr]
  exact shape_pass_nodup w p M hn

/-- Moving and rendering *all* full source moves preserves their positions,
    including the original order and the route's final gate. -/
theorem placed_flatMap_positions (f : NativeFrame)
    (ps : List SourcePiece) :
    ((ps.flatMap fun P => placed f (P.moves f.turn)).map Prod.fst) =
      ((placed f (ps.flatMap fun P => P.moves f.turn)).map Prod.fst) := by
  simp only [placed,List.map_flatMap,List.map_map,Function.comp_def]

theorem tdn_placed_positions_nodup (w : WordVersion)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool) (f : NativeFrame)
    (hn : 1 ≤ w.bits.length) :
    (((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j p⟩).flatMap
      (fun P => placed f (P.moves f.turn))).map Prod.fst).Nodup := by
  rw [placed_flatMap_positions]
  exact Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup f _
    (tdn_positions_nodup w j p f.turn hn)

theorem tdm_placed_positions_nodup (w : WordVersion)
    (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool) (f : NativeFrame)
    (hn : 1 ≤ w.bits.length) :
    (((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j mu p⟩).flatMap
      (fun P => placed f (P.moves f.turn))).map Prod.fst).Nodup := by
  rw [placed_flatMap_positions]
  exact Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup f _
    (tdm_positions_nodup w j mu p f.turn hn)

/-- The exact scheduled contexts; word positivity is from At, not a
    newly postulated header/shape/route property. -/
theorem tdn_at_positions_nodup
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨w,.tdn j p⟩ f) :
    (((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdn j p⟩).flatMap
      (fun P => placed f (P.moves f.turn))).map Prod.fst).Nodup := by
  have hw : w.bits ≠ [] := Tile.Construction.Arm.Parents.at_bits_nonempty hA
  exact tdn_placed_positions_nodup w j p f
    (List.length_pos_of_ne_nil hw)

theorem tdm_at_positions_nodup
    {n : Nat} {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mu p : Bool)
    (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i
      ⟨w,.tdm j mu p⟩ f) :
    (((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j mu p⟩).flatMap
      (fun P => placed f (P.moves f.turn))).map Prod.fst).Nodup := by
  have hw : w.bits ≠ [] := Tile.Construction.Arm.Parents.at_bits_nonempty hA
  exact tdm_placed_positions_nodup w j mu p f
    (List.length_pos_of_ne_nil hw)

end

end Tile.Construction.Passes.Tdm.TdnConsistent



end

-- source: Tile.Construction.Passes.Out.LiftConsistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Chain.LiftOutBox

end Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P sh tailC segC headC cellsM mem_segsC)

open Tile.Construction.Passes.Lift.Lift1RouteJ (cT cS cH sh32 cellsR)

open Tile.Checker.TreeStock (pos)

end Tile.Construction.Passes.Out.LiftConsistent.BtermRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.BtermStations

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

open Tile.Construction.Passes.Out.BtermLiftJ

theorem P3_P (c : Pt) : Tile.Construction.Passes.Lift.Lift1J.P3 (P c) = c := rfl

theorem bodyM_positions (m : Nat) :
    (bodyM m).map (fun a => Tile.Construction.Passes.Lift.Lift1J.P3 a.1) = bodyCells m := by
  have h : ((bodyM m).map Prod.fst).map Tile.Construction.Passes.Lift.Lift1J.P3 = bodyCells m := by
    simp only [bodyM,bodyCells,List.map_append,map_fst_toMove,segsM_fst,
      List.map_map,Function.comp_def,P3_P,tailC,segC]
    simp only [toMove,P3_P]
    have hid : (segsC m).map (fun x => x) = segsC m := by
      change (segsC m).map id = segsC m
      exact List.map_id _
    rw [hid]
  simpa only [List.map_map,Function.comp_def] using h

end Tile.Construction.Passes.Out.LiftConsistent.BtermStations

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Lift.CopyConsistent

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

end Tile.Construction.Passes.Out.LiftConsistent



end

-- source: Tile.Construction.Passes.Out.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P sh tailC segC headPiece segsC segsM bodyM)

open Tile.Construction.Passes.Cbp.GridNodup (Bits X fam LevelData)

open Tile.Construction.Passes.Lift.Lift1J (P3)

noncomputable section

/-- The already checked CBP level is exactly this original OUT geometry.
Side independence changes only the projected positions, never a full tile. -/
theorem outGrid_eq (side : Fin 4) (odd : Bool) :
    outGrid side odd = Tile.Construction.Passes.Cbp.Level.cbpLevel odd := by
  have hS : (fun bb : Bits => localStation side odd bb.1 bb.2.1) =
      (fun bb : Bits => Tile.Construction.Passes.Cbp.Level.slotPts 0 odd bb.1 bb.2.1) := by
    funext bb
    change Tile.Construction.Passes.Cbp.Level.slotPts side odd bb.1 bb.2.1 = _
    exact Tile.Construction.Passes.Cbp.Level.slotPts_side side odd bb.1 bb.2.1
  unfold outGrid Tile.Construction.Passes.Cbp.Level.cbpLevel
  rw [hS]
  simp only [eastLocal,middleLocal,westLocal,Tile.Construction.Passes.Cbp.Level.cbpDom,
    Tile.Construction.Passes.Cbp.Level.cbpLst,Tile.Construction.Passes.Cbp.Level.cbpNL,
        Tile.Construction.Passes.Cbp.Level.cbpFst,
    Tile.Construction.Passes.Cbp.Level.retShift,List.map_append]

/-- Reuse the checked original-source geometry, with no new finite check. -/
theorem outGrid_ok (side : Fin 4) (odd : Bool) : (outGrid side odd).OK := by
  rw [outGrid_eq]
  exact Tile.Construction.Passes.Cbp.Level.cbpLevel_ok odd

theorem beta_in_dom {w : WordVersion} {side : Fin 4} {odd : Bool}
    (ex : OutExit w side odd) : ∀ i, beta ex i ∈ (outGrid side odd).dom := by
  intro i
  by_cases hi : i < w.bits.length
  · simp only [beta,dif_pos hi,outGrid]
    cases (Tile.Construction.Arm.Passes.outTrace ex ⟨i,hi⟩).row.b <;>
      cases (Tile.Construction.Arm.Passes.outTrace ex ⟨i,hi⟩).row.bp <;> simp
  · simp [beta,hi,outGrid]

theorem origin_cell (side : Fin 4) (odd : Bool)
    (L c : Nat) (hc : c < L) (q : Position 3) :
    P3 (Position.translate (cbpStationOrigin side odd L c) q) = P3 q + X c := by
  rw [cbpStationOrigin_eq,Tile.Construction.Dispatch.Cube.columnOrigin_coords L c hc]
  apply Prod.ext
  · simp [P3,X,Position.translate_apply,add_comm]
  · apply Prod.ext <;> simp [P3,X,Position.translate_apply,add_comm]

theorem pos_coord0 (x y z : ℤ) : Tile.Checker.TreeStock.pos x y z 0 = x := rfl
theorem pos_coord1 (x y z : ℤ) : Tile.Checker.TreeStock.pos x y z 1 = y := rfl
theorem pos_coord2 (x y z : ℤ) : Tile.Checker.TreeStock.pos x y z 2 = z := rfl

theorem station_cells (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (c : Fin w.bits.length) (turn : Fin 4) :
    cells ((SourcePiece.outStation w side odd c (Tile.Construction.Arm.Passes.outTrace ex c)).moves
        turn) =
      ((outGrid side odd).S (beta ex c.val)).map (· + X c.val) := by
  have hb : beta ex c.val =
      ((Tile.Construction.Arm.Passes.outTrace ex c).row.b,
       (Tile.Construction.Arm.Passes.outTrace ex c).row.bp,(0 : Fin 3)) := by
    simp [beta,dif_pos c.isLt]
  rw [hb]
  simp only [cells,SourcePiece.moves,outGrid,localStation,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro sl hsl
  exact origin_cell side odd w.bits.length c.val c.isLt sl.1

theorem extra_cells (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (turn : Fin 4) :
    cells ((SourcePiece.outExtra w side odd ex).moves turn) =
      [((31,2,0) : Pt) + X (w.bits.length-1)] := by
  have hlast : w.bits.length-1 < w.bits.length := by have := ex.column.isLt; omega
  simp only [cells,SourcePiece.moves,List.map_singleton]
  rw [Tile.Construction.Dispatch.Cube.columnOrigin_coords _ _ hlast]
  congr 1
  apply Prod.ext
  · simp [P3,X,Position.translate_apply,add_comm,pos_coord0,pos_coord1,pos_coord2]
  · apply Prod.ext <;> simp [P3,X,Position.translate_apply,add_comm,pos_coord0,pos_coord1,pos_coord2]

theorem shift_last (q : Pt) (m : Nat) :
    q + sh (m+1) = (q + ((31,0,0) : Pt)) + X m := by
  rcases q with ⟨x,y,z⟩
  simp [sh,X,Prod.mk_add_mk]
  omega

theorem middle_cells : ∀ m : Nat,
    segsC m = fam (List.range m).reverse (fun _ => middleLocal)
  | 0 => rfl
  | m+1 => by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.segsC,middle_cells m]
    simp only [fam,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.flatMap_cons]
    congr 1
    · simp only [middleLocal,List.map_map,Function.comp_def]
      apply List.map_congr_left
      intro q hq
      exact shift_last q m

/-- Reuse the checked exact body projection; the reference LU stays absent. -/
theorem body_cells (m : Nat) :
    cells (bodyM m) = eastLocal.map (· + X m) ++
      (fam (List.range m).reverse (fun _ => middleLocal) ++ westLocal) := by
  rw [show cells (bodyM m) = Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells m
      from
    Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyM_positions m]
  simp only [Tile.Construction.Passes.Out.LiftConsistent.BtermStations.bodyCells,middle_cells,
    eastLocal,westLocal,List.map_append,List.map_map,Function.comp_def]
  simp only [shift_last,show sh 0 = ((-1,0,0) : Pt) from rfl,List.append_assoc]

theorem finRange_flatMap {K : Type} : ∀ (L : Nat) (F : Nat → List K),
    (List.finRange L).flatMap (fun i => F i.val) = (List.range L).flatMap F
  | 0, F => by simp
  | L+1, F => by
    rw [List.finRange_succ,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_cons,
      List.flatMap_map,List.flatMap_map]
    exact congrArg (F 0 ++ ·) (finRange_flatMap L (fun k => F (k+1)))

theorem station_family_cells (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (turn : Fin 4) :
    cells ((List.finRange w.bits.length).flatMap fun c =>
      (SourcePiece.outStation w side odd c (Tile.Construction.Arm.Passes.outTrace ex c)).moves
          turn) =
      fam (List.range w.bits.length) (fun a => (outGrid side odd).S (beta ex a)) := by
  simp only [cells,List.map_flatMap]
  change (List.finRange w.bits.length).flatMap (fun c =>
    cells ((SourcePiece.outStation w side odd c (Tile.Construction.Arm.Passes.outTrace ex c)).moves
        turn)) = _
  simp_rw [station_cells]
  exact finRange_flatMap w.bits.length
    (fun a => ((outGrid side odd).S (beta ex a)).map (· + X a))

theorem bterm_cells (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (turn : Fin 4) :
    cells ((SourcePiece.bterm w side odd ex).moves turn) =
      eastLocal.map (· + X (w.bits.length-1)) ++
        (fam (List.range (w.bits.length-1)).reverse (fun _ => middleLocal) ++ westLocal) := by
  simpa only [cells,SourcePiece.moves,List.map_map,Function.comp_def] using
    body_cells (w.bits.length-1)

theorem cells_append {K : Type}
    (xs ys : List (Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 K)) :
    cells (xs ++ ys) = cells xs ++ cells ys := List.map_append

/-- Exact original source order, with its one selected exit and all full
String tiles retained until position projection. No reference LU appears. -/
theorem outMoves_cells (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (turn : Fin 4) :
    cells (outMoves w side odd ex turn) =
      (outGrid side odd).cells (beta ex) w.bits.length := by
  rw [outMoves,cells_append,cells_append,station_family_cells,extra_cells,bterm_cells]
  simp only [LevelData.cells,outGrid,List.map_cons,List.append_assoc,List.singleton_append,
      List.cons_append,List.nil_append]

/-- Uniqueness for the actual full OUT list using its single chosen exit.
The arbitrary-length induction is the existing checked grid theorem. -/
theorem actual_out_positions_nodup (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (turn : Fin 4) :
    ((outMoves w side odd ex turn).map Prod.fst).Nodup := by
  have hc : (cells (outMoves w side odd ex turn)).Nodup := by
    rw [outMoves_cells]
    exact LevelData.cells_nodup (outGrid_ok side odd) (beta_in_dom ex) w.bits.length
  have hp : (((outMoves w side odd ex turn).map Prod.fst).map P3).Nodup := by
    simpa only [cells,List.map_map,Function.comp_def] using hc
  exact hp.of_map

/-- The original outPieces either chooses exactly one exit for all source
parts or is empty. No independently chosen row sequence is introduced. -/
theorem original_out_pass_positions_nodup (w : WordVersion) (side : Fin 4)
    (odd : Bool) (turn : Fin 4) :
    (((Tile.Construction.Arm.Passes.outPieces w side odd).flatMap fun P => P.moves turn).map
        Prod.fst).Nodup := by
  classical
  by_cases h : Nonempty (OutExit w side odd)
  · have hh := actual_out_positions_nodup w side odd (Classical.choice h) turn
    simpa only [Tile.Construction.Arm.Passes.outPieces,dif_pos h,List.flatMap_append,
        List.flatMap_map,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,outMoves,List.append_assoc] using hh
  · simp [Tile.Construction.Arm.Passes.outPieces,h]

/-- Native-frame transport retains the actual complete physical tiles. -/
theorem out_pass_placed_positions_nodup (w : WordVersion) (side : Fin 4)
    (odd : Bool) (f : NativeFrame) :
    (((Tile.Construction.Arm.Passes.passPieces ⟨w,.out side odd⟩).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by
  rw [Tile.Construction.Arm.Passes.passPieces]
  have h := original_out_pass_positions_nodup w side odd f.turn
  have hp := Tile.Construction.Passes.Lift.CopyConsistent.placed_positions_nodup f
    ((Tile.Construction.Arm.Passes.outPieces w side odd).flatMap fun P => P.moves f.turn) h
  simpa only [Tile.Construction.Intake.DeliveryMoves.placed,List.flatMap_map,List.map_flatMap,
    List.map_map,Function.comp_def] using hp

end

end Tile.Construction.Passes.Out.Consistent



end

-- source: Tile.Construction.Arm.Consistent
section

set_option autoImplicit false

namespace Tile.Construction.Arm.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext RunKind DelayRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf legFrame)

/-- Every one of the seven actual pass families has unique placed sites.
No live key is added: liftPieces retains its own existing choice or is empty. -/
theorem pass_at_positions_nodup_proof {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (ctx : RunContext) (f : NativeFrame) (hA : At n root bay s idx i ctx f) :
    (((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup := by
  obtain ⟨w,k⟩ := ctx
  cases k with
  | out side odd => exact Tile.Construction.Passes.Out.Consistent.out_pass_placed_positions_nodup w
                      side odd f
  | lift1 p =>
    change (((Tile.Construction.Arm.Passes.liftPieces w p).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup
    unfold Tile.Construction.Arm.Passes.liftPieces
    split_ifs with hk
    · simpa only [List.flatMap_singleton] using
        Tile.Construction.Passes.Lift.CopyConsistent.lift1_placed_positions_nodup w p hk.choose
            hk.choose_spec f
          (Tile.Construction.Arm.Parents.at_bits_nonempty hA)
    · simp only [List.flatMap_nil,List.map_nil,List.nodup_nil]
  | copy p pass mode =>
    simpa only [Tile.Construction.Arm.Passes.passPieces,List.flatMap_singleton] using
      Tile.Construction.Passes.Lift.CopyConsistent.copy_placed_positions_nodup w p pass mode f
        (Tile.Construction.Arm.Parents.at_bits_nonempty hA)
  | travel p mode =>
    simpa only [Tile.Construction.Arm.Passes.passPieces,
        Tile.Construction.Intake.DeliveryMoves.placed,List.map_flatMap,
      List.flatMap_map,List.map_map,Function.comp_def] using
      Tile.Construction.Travel.Consistent.travel_placed_positions_nodup w p mode f
  | delay run =>
    have he := Tile.Construction.Arm.Passes.at_delay hA run rfl
    have hw : w = run.word := congrArg RunContext.word he
    subst w
    exact Tile.Construction.Passes.Delay.CrossConsistent.delay_at_positions_nodup run f hA
  | tdm j mode p => exact Tile.Construction.Passes.Tdm.TdnConsistent.tdm_at_positions_nodup w j mode
                      p f hA
  | tdn j p => exact Tile.Construction.Passes.Tdm.TdnConsistent.tdn_at_positions_nodup w j p f hA

end Tile.Construction.Arm.Consistent



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Arm in
open Tile.Construction.Arm.Consistent in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext RunKind DelayRun) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root) in
open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt) in
open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr) in
open Tile.Construction.Passes.Out.OutgoingFrames (ptOf legFrame) in
theorem solution :
    ∀ {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (ctx : RunContext) (f : NativeFrame) (hA : At n root bay s idx i ctx f),
    (((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P =>
      Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst).Nodup :=
  @Tile.Construction.Arm.Consistent.pass_at_positions_nodup_proof
end
