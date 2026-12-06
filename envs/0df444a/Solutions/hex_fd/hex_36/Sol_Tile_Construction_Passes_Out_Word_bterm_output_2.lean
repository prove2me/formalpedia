-- Prove2me | solution 2 for Tile.Construction.Passes.Out.Word.bterm_output
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:27:10.873733+00:00
-- url     : https://prove2.me/submissions/70541792-fbf5-4274-9b86-ecd4732aac93

import Definitions.hex_f2.hex_53.Def_Tile_Construction_Passes_Out_Word_grp
import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
import Theorems.hex_28.hex_4f.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_2o
import Theorems.hex_aa.hex_79.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_2e
import Theorems.hex_19.hex_87.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_0o
import Theorems.hex_9d.hex_e1.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_3o
import Theorems.hex_41.hex_cc.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_0e
import Theorems.hex_38.hex_3a.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_3e
import Theorems.hex_a8.hex_17.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_1o
import Theorems.hex_d0.hex_c9.Thm_Tile_Construction_Passes_Out_PrefixEffectBF_fact_1e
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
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
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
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
import Mathlib.Data.Countable.Basic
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
import Mathlib.Data.Fintype.Card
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
import Mathlib.Tactic.DeriveFintype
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
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Out.CarriedWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Scan

variable {σ : Type} (f : σ → Sym → Sym × σ)

end Scan

theorem out_cnts (d : Fin 4) (q : OState) (l : List (Bool × Bool)) :
    scan (outStep d) q (l.map fun x => Sym.cnt x.1 x.2) = (l.map fun x => Sym.cnt x.1 x.2, q) :=
  scan_id _ fun x hx => by
    simp only [List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    rfl

/-- OUT on `CB`: every counter copied, every `S` unstarred, state unchanged. -/
theorem out_cb (d : Fin 4) (q : OState) (ss : Option ℕ) :
    ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
      scan (outStep d) q (cbSyms ss i cb) = (cbSyms none i cb, q)
  | i, [] => by simp [cbSyms]
  | i, x :: cs => by
      simp only [cbSyms]
      exact scan_cons_eq _ (q1 := q) (by simp [outStep])
        (scan_append_eq _ (out_cnts d _ x) (out_cb d q ss (i + 1) cs))

theorem out_flags (d : Fin 4) (K : ℕ) (ins : Bool) (sg : ℕ) (tg : Bool) (L L' : Bool)
    (em t : Option ℕ) : ∀ (i : ℕ) (ms : List Mark) (ok : Bool),
      scan (outStep d) ⟨K, ins, sg, tg, ok⟩ (flagSyms L em t i ms) =
        (flagSyms L' none none i ms,
          ⟨K, ins, sg, tg, ok || (tg && ms.any fun x => decide (x ≠ Mark.n))⟩)
  | i, [], ok => by simp [flagSyms]
  | i, x :: ms, ok => by
      simp only [flagSyms]
      have h1 : outStep d ⟨K, ins, sg, tg, ok⟩
          (Sym.flag x (L && decide (em = some i)) (L && decide (t = some i))) =
          (Sym.flag x (L' && decide ((none : Option ℕ) = some i))
            (L' && decide ((none : Option ℕ) = some i)),
            ⟨K, ins, sg, tg, ok || (tg && decide (x ≠ Mark.n))⟩) := by
        simp [outStep]
      rw [scan_cons_eq _ h1 (out_flags d K ins sg tg L L' em t (i + 1) ms _)]
      simp only [List.any_cons, Prod.mk.injEq, OState.mk.injEq, true_and]
      cases ok <;> cases tg <;> simp

theorem out_seg (c : Content) (d : Fin 4) (K a r : ℕ) (live : Option (ℕ × Fin 4))
    (em t : Option ℕ) (s : Fin 4) (i : ℕ) (hi : i = s.val) (tg ok : Bool) :
    scan (outStep d) ⟨K, decide (a = r), i, tg, ok⟩ (segSyms c live em t r s) =
      (segSyms c (some (a, outSide d K)) none none r s,
        ⟨K, decide (a = r), i + 1, decide (some (a, outSide d K) = some (r, s)),
          ok || (decide (some (a, outSide d K) = some (r, s)) &&
            (c.tab r s).any fun x => decide (x ≠ Mark.n))⟩) := by
  have hT : (decide (a = r) && decide (i = turnSeg d K)) =
      decide (some (a, outSide d K) = some (r, s)) := by
    subst hi
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, outSide]
    by_cases h1 : a = r <;> by_cases h2 : s.val = turnSeg d K <;> simp [h1, h2, eq_comm]
  simp only [segSyms]
  refine scan_cons_eq _ ?_ (out_flags d K (decide (a = r)) (i + 1)
    (decide (some (a, outSide d K) = some (r, s))) (decide (live = some (r, s)))
    (decide (some (a, outSide d K) = some (r, s))) em t 0 (c.tab r s) ok)
  simp [outStep, hT]

theorem out_rec (c : Content) (d : Fin 4) (K a r : ℕ) (mk : Marks) (hdag : mk.bdag = some a)
    (ins : Bool) (sg : ℕ) (tg ok : Bool) :
    ∃ q' : OState,
      scan (outStep d) ⟨K, ins, sg, tg, ok⟩ (recSyms c mk r) =
        (recSyms c (outMarksK d K a) r, q') ∧ q'.dig = K ∧
        q'.ok = (ok || (decide (a = r) && (c.tab a (outSide d K)).any fun x =>
            decide (x ≠ Mark.n))) := by
  have hB : outStep d ⟨K, ins, sg, tg, ok⟩
      (Sym.B (decide (mk.bstar = some r)) (decide (mk.bdag = some r))) =
      (Sym.B (decide ((none : Option ℕ) = some r)) (decide ((none : Option ℕ) = some r)),
        ⟨K, decide (a = r), 0, false, ok⟩) := by
    simp [outStep, hdag]
  have S0 := out_seg c d K a r mk.live mk.em mk.t 0 0 rfl false ok
  refine ⟨_, scan_cons_eq _ hB (scan_append_eq _ (scan_append_eq _ (scan_append_eq _ S0
    (out_seg c d K a r mk.live mk.em mk.t 1 (0 + 1) rfl _ _))
    (out_seg c d K a r mk.live mk.em mk.t 2 (0 + 1 + 1) rfl _ _))
    (out_seg c d K a r mk.live mk.em mk.t 3 (0 + 1 + 1 + 1) rfl _ _)),
    rfl, ?_⟩
  simp only
  generalize outSide d K = sd
  by_cases har : a = r
  · subst har
    fin_cases sd <;> cases ok <;> simp
  · simp [har]

theorem out_recs (c : Content) (d : Fin 4) (K a : ℕ) (mk : Marks) (hdag : mk.bdag = some a) :
    ∀ (k r : ℕ) (ins : Bool) (sg : ℕ) (tg ok : Bool), ∃ q' : OState,
      scan (outStep d) ⟨K, ins, sg, tg, ok⟩ (recsFrom c mk r k) =
        (recsFrom c (outMarksK d K a) r k, q') ∧ q'.dig = K ∧
        q'.ok = (ok || (decide (r ≤ a ∧ a < r + k) &&
          (c.tab a (outSide d K)).any fun x => decide (x ≠ Mark.n)))
  | 0, r, ins, sg, tg, ok => by
      refine ⟨⟨K, ins, sg, tg, ok⟩, by simp [recsFrom], rfl, ?_⟩
      rw [decide_eq_false (show ¬ (r ≤ a ∧ a < r + 0) by omega)]
      simp
  | k + 1, r, ins, sg, tg, ok => by
      obtain ⟨q1, h1, hd1, ho1⟩ := out_rec c d K a r mk hdag ins sg tg ok
      obtain ⟨q2, h2, hd2, ho2⟩ := out_recs c d K a mk hdag k (r + 1) q1.insel q1.seg
        q1.tgt q1.ok
      refine ⟨q2, ?_, hd2, ?_⟩
      · have hq1 : q1 = ⟨K, q1.insel, q1.seg, q1.tgt, q1.ok⟩ := by
          cases q1; simp_all
        rw [hq1] at h1
        simp only [recsFrom]
        exact scan_append_eq _ h1 h2
      · rw [ho2, ho1]
        by_cases h1 : a = r
        · subst h1; simp
        · by_cases h2 : r + 1 ≤ a ∧ a < r + 1 + k
          · simp [h1, h2.1, h2.2, show r ≤ a ∧ a < r + (k + 1) from ⟨by omega, by omega⟩]
          · simp only [h1, decide_false, Bool.false_and, Bool.or_false]
            have h3 : ¬ (r ≤ a ∧ a < r + (k + 1)) := by omega
            first
              | (simp only [decide_eq_false h2, decide_eq_false h3, Bool.false_and, Bool.or_false]; done)
              | (rw [decide_eq_false h2, decide_eq_false h3]; done)
              | (simp [h2, h3]; done)

/-- **One OUT_k pass** (ROUND3 6.10 as amended by R4 X-5; `b2.py` `out`).  On
any word whose `B†` is on record `a` (`1 ≤ a ≤ n`), whatever its other marks,
the OUT pass of the driver for winner side `d` produces the word with `LIVE` on
segment `turnSeg d k` of record `a`, `SEG` on every other segment, and no
`S*`, `B*`, `B†`, EM or T; it exposes `LIFT` exactly when that segment has a
takeable flag and `HALT` otherwise.  The star of `CB_k` is placed afterwards by
`LIFT_1` (`lift1_pass`). -/
theorem out_pass (c : Content) (d : Fin 4) (mk : Marks) (a : ℕ) (ha1 : 1 ≤ a) (han : a ≤ c.n)
    (hdag : mk.bdag = some a) :
    outPass d (render c mk) =
      (render c (outMarks d c a),
        if (c.tab a (outSide d (digVal c.dig))).any (fun x => decide (x ≠ Mark.n))
        then Key.LIFT else Key.HALT) := by
  set K := digVal c.dig with hK
  set A := (c.tab a (outSide d K)).any (fun x => decide (x ≠ Mark.n)) with hA
  have hD : scan (outStep d) ⟨0, false, 0, false, false⟩ [Sym.D c.dig.1, Sym.D c.dig.2] =
      ([Sym.D c.dig.1, Sym.D c.dig.2], ⟨K, false, 0, false, false⟩) := by
    simp [scan, outStep, hK, digVal]
  have hcbS := out_cb d ⟨K, false, 0, false, false⟩ mk.sstar 0 c.cb
  have hS1 : scan (outStep d) ⟨K, false, 0, false, false⟩ [Sym.S false] =
      ([Sym.S false], ⟨K, false, 0, false, false⟩) := by
    simp [scan, outStep]
  have hB0 : outStep d ⟨K, false, 0, false, false⟩
      (Sym.B (decide (mk.bstar = some 0)) (decide (mk.bdag = some 0))) =
      (Sym.B (decide ((none : Option ℕ) = some 0)) (decide ((none : Option ℕ) = some 0)),
        ⟨K, false, 0, false, false⟩) := by
    simp [outStep, hdag, show a ≠ 0 by omega]
  obtain ⟨q', hrecs, hd', ho'⟩ := out_recs c d K a mk hdag c.n 1 false 0 false false
  have hq' : q' = ⟨K, q'.insel, q'.seg, q'.tgt, A⟩ := by
    cases q'
    simp only at hd' ho'
    simp [hd', ho', hA, show 1 ≤ a ∧ a < 1 + c.n from ⟨ha1, by omega⟩]
  rw [hq'] at hrecs
  have hpost : scan (outStep d) ⟨K, q'.insel, q'.seg, q'.tgt, A⟩ (postSyms c) =
      (postSyms c, ⟨K, q'.insel, q'.seg, q'.tgt, A⟩) :=
    scan_id _ fun x hx => by
      simp only [postSyms, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | ⟨y, _, rfl⟩ | rfl | rfl <;> rfl
  have hall := scan_append_eq _ (scan_append_eq _ (scan_append_eq _ (scan_append_eq _ hD hcbS) hS1)
    (scan_cons_eq _ hB0 hrecs)) hpost
  have hall' : scan (outStep d) ⟨0, false, 0, false, false⟩ (render c mk) =
      (render c (outMarks d c a), ⟨K, q'.insel, q'.seg, q'.tgt, A⟩) := hall
  simp only [outPass, hall', outKey]

section ScanO

variable {σ : Type} (f : σ → Sym → Option (Sym × σ))

end ScanO

end Tile.Construction.Passes.Out.CarriedWord



end

-- source: Tile.Construction.Select.OutTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem turnSeg_lt (d : Fin 4) (k : ℕ) : turnSeg d k < 4 := Nat.mod_lt _ (by norm_num)

/-- The clamp is a bisimulation of `outStep`: same output symbol. -/
theorem outStep_normO_fst (d : Fin 4) (q : OState) (s : Sym) :
    (outStep d (normO q) s).1 = (outStep d q s).1 := by
  obtain ⟨dig, insel, seg, tgt, ok⟩ := q
  have ht := turnSeg_lt d dig
  cases s with
  | SEG l =>
      rcases Nat.lt_or_ge seg 4 with h | h
      · have hm : min seg 4 = seg := Nat.min_eq_left h.le
        simp only [normO, hm]
      · have hm : min seg 4 = 4 := Nat.min_eq_right h
        have h4 : (4 : ℕ) ≠ turnSeg d dig := by omega
        have hs : seg ≠ turnSeg d dig := by omega
        simp [outStep, normO, hm, h4, hs]
  | _ => simp [outStep, normO]

/-- The clamp is a bisimulation of `outStep`: same clamped state. -/
theorem outStep_normO_snd (d : Fin 4) (q : OState) (s : Sym) :
    normO (outStep d (normO q) s).2 = normO (outStep d q s).2 := by
  obtain ⟨dig, insel, seg, tgt, ok⟩ := q
  have ht := turnSeg_lt d dig
  cases s with
  | SEG l =>
      rcases Nat.lt_or_ge seg 4 with h | h
      · have hm : min seg 4 = seg := Nat.min_eq_left h.le
        simp only [normO, hm]
      · have hm : min seg 4 = 4 := Nat.min_eq_right h
        have h4 : (4 : ℕ) ≠ turnSeg d dig := by omega
        have hs : seg ≠ turnSeg d dig := by omega
        simp only [outStep, normO, hm, h4, hs, OState.mk.injEq, decide_false, Bool.and_false,
          true_and, and_true]
        omega
  | B st dg => simp [outStep, normO]
  | _ => simp only [outStep, normO, OState.mk.injEq, true_and, and_true]; omega

theorem outStepN_eq (d : Fin 4) (n : ℕ) (q : OState) (s : Sym) :
    outStepN d (n, normO q) s =
      ((outStep d q s).1, (n + (if isD s then 1 else 0), normO (outStep d q s).2)) := by
  cases s with
  | E => simp [outStepN, outStep, isD]
  | _ => simp only [outStepN]; rw [outStep_normO_fst, outStep_normO_snd]

/-- **The finite scan computes `outStep`**: output, digit count, and the
clamped state. -/
theorem scan_outStepN (d : Fin 4) : ∀ (w : List Sym) (n : ℕ) (q : OState),
    scan (outStepN d) (n, normO q) w =
      ((scan (outStep d) q w).1, (n + w.countP isD, normO (scan (outStep d) q w).2))
  | [], n, q => by simp [scan]
  | s :: w, n, q => by
      have ih := scan_outStepN d w (n + (if isD s then 1 else 0)) (outStep d q s).2
      rw [scan_cons_eq (outStepN d) (outStepN_eq d n q s) ih]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show n + (if isD s then 1 else 0) + w.countP isD = n + (s :: w).countP isD
      rw [List.countP_cons]
      generalize (if isD s = true then 1 else 0) = k
      omega

theorem normO_oq0 : normO oq0 = oq0 := rfl

/-- **At most two digits make an admissible OUT run.** -/
theorem admRun_out (d : Fin 4) : ∀ (w : List Sym) (g : ℕ × OState),
    g.1 + w.countP isD ≤ 2 → AdmRun (outStepN d) outAdm g w
  | [], _, _ => trivial
  | s :: w, g, h => by
      simp only [List.countP_cons] at h
      cases s with
      | D x =>
          simp only [isD, if_true] at h
          exact ⟨by simp [outAdm]; omega, admRun_out d w _ (by simp [outStepN, isD]; omega)⟩
      | E => exact ⟨rfl, admRun_out d w _ (by simpa [outStepN, isD] using h)⟩
      | _ => exact ⟨rfl, admRun_out d w _ (by simpa [outStepN, isD] using h)⟩

theorem isD_cbSyms (ss : Option ℕ) : ∀ (i : ℕ) (cb : List (List (Bool × Bool))),
    (cbSyms ss i cb).countP isD = 0
  | _, [] => by simp [cbSyms]
  | i, c :: cs => by
      simp only [cbSyms, List.countP_cons, List.countP_append, isD_cbSyms ss (i + 1) cs]
      simp [isD, List.countP_map, Function.comp_def]

theorem isD_recsFrom (c : Content) (mk : Marks) : ∀ (k r : ℕ), (recsFrom c mk r k).countP isD = 0
  | 0, r => by simp [recsFrom]
  | k + 1, r => by
      simp only [recsFrom, recSyms, List.countP_append, List.countP_cons,
          isD_recsFrom c mk k (r + 1)]
      have : (segsOf c mk.live mk.em mk.t r).countP isD = 0 :=
        List.countP_eq_zero.mpr fun x hx => by
          have := inSeg_segsOf c _ _ _ r x hx
          cases x <;> simp_all [InSeg, isD]
      simp [this, isD]

/-- **A carried word has exactly two digits.** -/
theorem countP_isD_render (c : Content) (mk : Marks) : (rowF c mk).countP isD = 2 := by
  simp only [rowF, preSyms, List.countP_append, List.countP_cons, isD_cbSyms, isD_recsFrom,
    List.countP_nil]
  simp [isD, List.countP_map, Function.comp_def]

/-- **Every carried word is an admissible OUT run.** -/
theorem admRun_rowF_out (d : Fin 4) (c : Content) (mk : Marks) :
    AdmRun (outStepN d) outAdm oq0N (rowF c mk) :=
  admRun_out d _ _ (by rw [countP_isD_render]; rfl)

/-- Every symbol of a carried word without `S*` is in the OUT alphabet. -/
theorem rowF_out (c : Content) (mk : Marks) (hs : mk.sstar = none) :
    ∀ x ∈ rowF c mk, x ∈ outAlphabet := by
  apply rowF_mem outAlphabet c mk hs
  · intro x; cases x <;> simp [outAlphabet]
  · intro x hx; simp [outAlphabet, hx]
  · intro st r; cases st <;> cases decide (mk.bdag = some r) <;> simp [outAlphabet]
  · intro x hx
    cases x with
    | SEG l => cases l <;> simp [outAlphabet]
    | flag m e t => simp [outAlphabet, flag_mem m e t]
    | _ => simp [InSeg] at hx

namespace BFOutTable

variable (T : BFOutTable)

/-- **The table computes `outPass`** on the whole carried word: the written
bits, and the reset key matched against `kidOut`. -/
theorem out_table (c : Content) (hc : Framed c) (mk : Marks) (hs : mk.sstar = none) :
    (T.base.data.tableScan T.outStart ((true, false) :: bitsF (render c mk))).2 =
        true :: (outPass T.side (render c mk)).1.flatMap encF ∧
      T.base.data.keyOK (kidOut T.keyBterm) (outPass T.side (render c mk)).2
        (T.base.data.keyOf (Data.tableRun T.base.data T.outStart
          ((true, false) :: bitsF (render c mk)))) = true := by
  rw [render_eq_rowF]
  obtain ⟨hph, hfin⟩ := render_phRun c hc mk hs
  obtain ⟨hw, hk⟩ := Data.wrapped_pass T.base.data (outStepN T.side) outAdm outAlphabet
    T.out_scan T.out_end T.out_header (fun _ => rfl) (rowF c mk) (rowF_out c mk hs) hph hfin
    (admRun_rowF_out T.side c mk)
  have hsc := scan_outStepN T.side (rowF c mk ++ [Sym.E]) 0 oq0
  rw [normO_oq0] at hsc
  have hsc' : scan (outStepN T.side) oq0N (rowF c mk ++ [Sym.E]) = _ := hsc
  rw [hsc'] at hw hk
  exact ⟨hw, hk⟩

end BFOutTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Passes.Out.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

end Tile.Construction.Passes.Out.PrefixEffect

namespace Tile.Construction.Passes.Out.PrefixEffect.SameMachine

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

variable {D D' : Data}

end Tile.Construction.Passes.Out.PrefixEffect.SameMachine

namespace Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.TraceTable (Rec recTree recAt keyT optsT TreeOK keyT_eq optsT_eq)

theorem activeRun_append (D : Data) :
    ∀ (l₁ l₂ : List Bool) (s : Nat), ActiveRun D s (l₁ ++ l₂) ↔
      ActiveRun D s l₁ ∧ ActiveRun D (D.tableScan s (lift l₁)).1 l₂
  | [], l₂, s => by simp [ActiveRun, Data.tableScan]
  | b :: l₁, l₂, s => by
    simp only [List.cons_append, ActiveRun, lift_cons, Data.tableScan,
      activeRun_append D l₁ l₂, and_assoc]

section Generic

variable {σ : Type} [DecidableEq σ] (step : σ → Sym → Sym × σ) (adm : σ → Sym → Bool)
  (alpha : List Sym)

end Generic

end Tile.Construction.Passes.Out.PrefixEffect



end

-- source: Tile.Construction.Passes.Out.Word
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.Word

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData OutExit WordVersion SourcePiece)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem outTable_fact (side : Fin 4) (odd : Bool) : OutPrefixEffectFact (outTable side odd) := by
  fin_cases side <;> cases odd
  exacts [Tile.Construction.Passes.Out.PrefixEffectBF.fact_0e,
      Tile.Construction.Passes.Out.PrefixEffectBF.fact_0o,
      Tile.Construction.Passes.Out.PrefixEffectBF.fact_1e,
    Tile.Construction.Passes.Out.PrefixEffectBF.fact_1o,
        Tile.Construction.Passes.Out.PrefixEffectBF.fact_2e,
        Tile.Construction.Passes.Out.PrefixEffectBF.fact_2o,
    Tile.Construction.Passes.Out.PrefixEffectBF.fact_3e,
        Tile.Construction.Passes.Out.PrefixEffectBF.fact_3o]

theorem outTable_side (side : Fin 4) (odd : Bool) : (outTable side odd).side = side := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_start (side : Fin 4) (odd : Bool) : (outTable side odd).outStart = 1 := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_key (side : Fin 4) (odd : Bool) : (outTable side odd).keyBterm = 3 := by
  fin_cases side <;> cases odd <;> rfl

theorem outTable_machine (side : Fin 4) (odd : Bool) :
    SameMachine (cbpData side odd) (outTable side odd).base.data := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

theorem split_last (W : List Bool) (col : Nat) (h : col + 1 = W.length) :
    W = W.take col ++ [W[col]'(by omega)] := by
  conv_lhs => rw [← List.take_append_drop col W]
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

/-- **Every installed OUT exit is the deterministic table scan** of its whole word, provided
the scan stays active along the word: final row target and written bits. -/
theorem exit_scan {side : Fin 4} {odd : Bool} {w : WordVersion} (exit : OutExit w side odd)
    (hact : ActiveRun (outTable side odd).base.data 1 w.bits) :
    (outTable side odd).base.data.tableScan 1 (lift w.bits) =
      (exit.trace.row.t, exit.trace.writtenPrefix ++ [exit.trace.row.bp]) := by
  set B := outTable side odd
  have M := outTable_machine side odd
  have hps := (outTable_fact side odd).path_scan
  have hrd := (outTable_fact side odd).row_det
  rw [outTable_start] at hps hrd
  have hcol : exit.column.val + 1 = w.bits.length := exit.final
  have hW := split_last w.bits exit.column.val hcol
  have p := M.outputPath exit.trace.path
  have hscan := hps _ _ _ p
  rw [hW, activeRun_append, hscan] at hact
  have hk : 4 ≤ B.base.data.keyOf exit.trace.state := hact.2.1
  have hr : exit.trace.row ∈ B.base.data.rows := M.rows_eq ▸ exit.trace.row_mem
  have hrow := hrd _ _ _ p hk _ hr exit.trace.source_eq
  have hread : exit.trace.row.b = w.bits[exit.column.val]'exit.column.isLt := exit.trace.read_eq
  have hl : lift w.bits = lift (w.bits.take exit.column.val) ++
      lift [w.bits[exit.column.val]'exit.column.isLt] := by
    rw [← lift_append]; exact congrArg lift hW
  have hrow' : B.base.data.pick exit.trace.state (w.bits[exit.column.val]'exit.column.isLt) false =
      (exit.trace.row.bp, exit.trace.row.t) := by
    rw [← hread]; exact hrow.symm
  rw [hl, Data.tableScan_append, hscan]
  simp only [lift_cons, lift_nil, Data.tableScan, hrow']

/-- The deterministic scan of a carried word is active from `H.out`. -/
theorem word_active (side : Fin 4) (odd : Bool) (c : Content) (hc : Framed c) (mk : Marks)
    (hs : mk.sstar = none) :
    ActiveRun (outTable side odd).base.data 1 (true :: bits (render c mk)) := by
  have h := (outTable_fact side odd).word_active c hc mk hs
  rw [outTable_start] at h
  exact h

/-- The deterministic scan of a carried word: `outPass side` and its key. -/
theorem word_table (side : Fin 4) (odd : Bool) (c : Content) (hc : Framed c) (mk : Marks)
    (hs : mk.sstar = none) :
    ((outTable side odd).base.data.tableScan 1 (lift (true :: bits (render c mk)))).2 =
        true :: (outPass side (render c mk)).1.flatMap encF ∧
      (outTable side odd).base.data.keyOK (kidOut 3) (outPass side (render c mk)).2
        ((outTable side odd).base.data.keyOf
          ((outTable side odd).base.data.tableScan 1 (lift (true :: bits (render c mk)))).1) =
        true := by
  obtain ⟨hw, hk⟩ := (outTable side odd).out_table c hc mk hs
  rw [outTable_start, outTable_side, bitsF_eq_lift] at hw
  rw [outTable_start, outTable_side, outTable_key, bitsF_eq_lift] at hk
  rw [← Data.tableScan_fst] at hk
  exact ⟨hw, hk⟩

/-- **W2-out.** Every installed OUT exit on the stage word writes the header bit and
`render c (outMarks side c a)`: `LIVE` on segment `outSide side (digVal c.dig)` of record
`a`, no other mark. -/
theorem outExit_output {side : Fin 4} {odd : Bool} (w : WordVersion) (c : Content) (mk : Marks)
    (a : ℕ) (hw : w.bits = true :: bits (render c mk)) (hc : Framed c) (hs : mk.sstar = none)
    (hdag : mk.bdag = some a) (h1 : 1 ≤ a) (han : a ≤ c.n) (exit : OutExit w side odd) :
    exit.trace.writtenPrefix ++ [exit.trace.row.bp] = true ::
        bits (render c (outMarks side c a)) := by
  have hact := word_active side odd c hc mk hs
  rw [← hw] at hact
  have he := exit_scan exit hact
  have ht := (word_table side odd c hc mk hs).1
  rw [← hw, he, out_pass c side mk a h1 han hdag] at ht
  exact ht

/-- W2-out for the `bterm` piece (`SourcePiece.output`). -/
theorem bterm_output_proof {side : Fin 4} {odd : Bool} (w : WordVersion) (c : Content) (mk : Marks)
    (a : ℕ) (hw : w.bits = true :: bits (render c mk)) (hc : Framed c) (hs : mk.sstar = none)
    (hdag : mk.bdag = some a) (h1 : 1 ≤ a) (han : a ≤ c.n) (exit : OutExit w side odd) :
    (SourcePiece.bterm w side odd exit).output = true :: bits (render c (outMarks side c a)) :=
  outExit_output w c mk a hw hc hs hdag h1 han exit

end Tile.Construction.Passes.Out.Word



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Out in
open Tile.Construction.Passes.Out.Word in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
open Tile.Construction.Passes.Out.PrefixEffect in
open Tile.Construction.Select.PrefixEffect (OutputPath) in
open Tile.Construction.Passes.Out.OutgoingSource (cbpData OutExit WordVersion SourcePiece) in
open Tile.Construction.Select.SiteIndex (bits) in
open Tile.Construction.Encoding.SideEncoder (Mark) in
theorem solution :
    ∀ {side : Fin 4} {odd : Bool} (w : WordVersion) (c : Content) (mk : Marks)
    (a : ℕ) (hw : w.bits = true :: bits (render c mk)) (hc : Framed c) (hs : mk.sstar = none)
    (hdag : mk.bdag = some a) (h1 : 1 ≤ a) (han : a ≤ c.n) (exit : OutExit w side odd),
    (SourcePiece.bterm w side odd exit).output = true :: bits (render c (outMarks side c a)) :=
  @Tile.Construction.Passes.Out.Word.bterm_output_proof
end
