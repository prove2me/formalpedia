-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.shared_input_shape
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:26:39.207947+00:00
-- url     : https://prove2.me/submissions/ba2d81b9-1eae-47dd-b975-0ac5f76d6f27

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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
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
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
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
import Mathlib.Logic.Relation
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
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Definitions.hex_29.hex_08.Def_Tile_Construction_Passes_Fup_StockCodes_grp
import Definitions.hex_33.hex_a0.Def_Tile_Construction_Passes_Cbp_RawCbp_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

/-- Digit prefixes followed by non-digit delimiters split uniquely. -/
theorem split_delim : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, a.isDigit = true) → (∀ a ∈ y, a.isDigit = true) →
    c.isDigit = false → c'.isDigit = false →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      have hb := hy b (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [h.1] at hc
        simp [hc] at hb
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      have ha := hx a (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [← h.1] at hc'
        simp [hc'] at ha
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_delim (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := String.toList_inj.mp (by simpa using h)
  simpa using h'

/-- **The last comma before a trailing numeral and `]` splits uniquely.** -/
theorem rsplit_comma {x y : List Char} (i j : ℕ)
    (h : x ++ ',' :: (Nat.toDigits 10 i ++ [']']) = y ++ ',' :: (Nat.toDigits 10 j ++ [']'])) :
    x = y ∧ i = j := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc, List.singleton_append, List.cons_append] at hr
  simp only [List.cons.injEq, true_and] at hr
  have hd : ∀ i : ℕ, ∀ a ∈ (Nat.toDigits 10 i).reverse, a.isDigit = true :=
    fun i a ha => digits_isDigit i a (List.mem_reverse.mp ha)
  have := (split_delim (r := x.reverse) (r' := y.reverse) (c := ',') (c' := ',') (hd i) (hd j)
      (by decide) (by decide)).mp
    (by simpa [List.append_assoc] using hr)
  refine ⟨List.reverse_injective this.2.2, toDigits_inj (List.reverse_injective this.1)⟩

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

/-- **Separation by literal heads.**  If a list of literal tags is pairwise prefix-incomparable,
two tagged lists that agree are headed by the same tag. -/
theorem sep_of_pairwise {tags : List (List Char)}
    (hpw : tags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a)
    {i j : ℕ} (hi : i < tags.length) (hj : j < tags.length) {r r' : List Char}
    (h : tags[i] ++ r = tags[j] ++ r') : i = j := by
  by_cases hne : i = j
  · exact hne
  exfalso
  have h1 : tags[i] <+: tags[j] ++ r' := h ▸ List.prefix_append _ _
  have h2 : tags[j] <+: tags[j] ++ r' := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).1 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).2 h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).2 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).1 h3

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

/-- The twenty-one heads are pairwise incomparable (210 literal prefix checks). -/
theorem tagsN_pairwise : tagsN.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeL_lt (l : LL) : codeL l < tagsN.length := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [codeL, tagsN]; decide)

theorem codeG_lt (a : GLab) : codeG a < tagsN.length := by
  cases a <;> exact codeL_lt _

/-- **Every local spelling starts with the head of its constructor** (any label, any context;
the shear and `missing` spellings included). -/
theorem spellN_head (j : Pass) (p b : Bool) (l : LL) :
    ∃ r, (spellN j p b l).toList = tagsN[codeL l]'(codeL_lt l) ++ r := by
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  (dsimp only [spellN, spellBase, tagsN, codeL,
     Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
     Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
     Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
     Tile.Construction.Passes.Tdn.Core.shearSpelling,
     Tile.Construction.Passes.Tdn.Station.localLab,
         Tile.Construction.Passes.Tdn.Station.transitionLab,
     Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
     Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab]
   simp) <;> exact ⟨_, rfl⟩

/-- **Every station spelling starts with the head of its constructor.** -/
theorem spellG_head (a : GLab) : ∃ r, (spellG a).toList = tagsN[codeG a]'(codeG_lt a) ++ r := by
  cases a <;> exact spellN_head _ _ _ _

/-- A canonical non-shear label has the shape of its code. -/
theorem shp_of_code (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : Shp (codeG a) a := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) |
    _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [Shp, codeG, codeL]
     first
     | exact ⟨_, _, rfl⟩
     | exact ⟨_, _, _, rfl⟩
     | exact ⟨_, _, _, _, rfl⟩
     | exact ⟨_, _, _, _, _, rfl⟩)

theorem shearN_form {a : GLab} (hs : NSN a = false) :
    ∃ j p b l k, a = .prv j p b (.shear l k) := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · exact absurd hs (by simp [NSN])
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first
      | exact ⟨j, p, b, l, k, rfl⟩
      | exact absurd hs (Bool.eq_true_iff_ne_false.mp rfl)
      | (simp [NSN] at hs)

theorem shearN_toList (j : Pass) (p b : Bool) (l : LL) (k : ℕ) :
    (spellG (.prv j p b (.shear l k))).toList =
      "c43-r1-shear[tdn,".toList ++ ((spellG (.prv j p b l)).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellG, spellN, Tile.Construction.Passes.Tdn.Core.shearSpelling]
  simp

/-- The shear code is the code of a shear label only (a reader shear is not canonical, a
private shear is excluded by `NSN`). -/
theorem code_ne_shear (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : codeG a ≠ 19 := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [codeG, codeL]; omega)

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (spellT headE eT)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Checker.TreeStock (ym zp)

open Tile.Construction.Native.KeyParams (frameTile)

/-- **A tagged list never agrees with a list headed by a tag incomparable with every tag.** -/
theorem ne_of_all_incomp {tags : List (List Char)} {X : List Char}
    (hX : ∀ t ∈ tags, ¬ t <+: X ∧ ¬ X <+: t) {i : ℕ} (hi : i < tags.length) {r r' : List Char} :
    tags[i] ++ r ≠ X ++ r' := by
  intro h
  have h1 : tags[i] <+: X ++ r' := h ▸ List.prefix_append _ _
  have h2 : X <+: X ++ r' := List.prefix_append _ _
  have hm := hX tags[i] (List.getElem_mem hi)
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
  · exact hm.1 h3
  · exact hm.2 h3

theorem codeT_ltR (l : LR) : codeT l < tagsR.length := by
  cases l <;> (dsimp only [codeT, tagsR]; decide)

/-- **Every TDN route spelling starts with the head of its constructor** (any label). -/
theorem spellT_head (j : Pass) (p : Bool) (l : LR) :
    ∃ r, (spellT j p l).toList = tagsR[codeT l]'(codeT_ltR l) ++ r := by
  cases l <;>
  (dsimp only [spellT, tagsR, codeT, Tile.Construction.Passes.Tdn.Core.resetStart,
     Tile.Construction.Passes.Tdn.Route.tailEdge, Tile.Construction.Passes.Tdn.Route.tailFork,
     Tile.Construction.Passes.Tdn.Route.lowerStart, Tile.Construction.Passes.Tdn.Route.lowerEdge,
     Tile.Construction.Passes.Tdn.Route.westIn, Tile.Construction.Passes.Tdn.Route.westEdge,
     Tile.Construction.Passes.Tdn.Route.westArrive, Tile.Construction.Passes.Tdn.Route.upperStart,
     Tile.Construction.Passes.Tdn.Route.headEdge, Tile.Construction.Passes.Tdn.Route.routeLabel,
     Tile.Construction.Passes.Tdn.Route.keyed, Tile.Construction.Passes.Tdn.Core.shearSpelling,
     Tile.Construction.Passes.Tdn.Core.nextLaunch, Tile.Construction.Passes.Tdn.Core.lo,
     Tile.Construction.Passes.Tdn.Core.q6serLaunch, Tile.Construction.Passes.Tdn.Core.northBase,
     intercalate1, intercalate2, intercalate3, intercalate4]
   (try split) <;> simp) <;> exact ⟨_, rfl⟩

end PatchTdn

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)

open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Family.SelectKeyedRoute (Port zm)

end PatchTrvRoute

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Transfer

end Tile.Construction.Probe.SpellFaithful3



end

-- source: Tile.Construction.Passes.Tdn.ComponentOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.ComponentOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (relabel LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdn.RouteJ (EntR allE inLabR spellT)

open Tile.Construction.Probe.SpellFaithful3 (tagsN tagsR codeG codeL codeG_lt codeT_ltR spellG_head spellT_head tagsN_pairwise shp_of_code Shp code_ne_shear shearN_form shearN_toList CanonN NSN ne_of_all_incomp)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT sep_of_pairwise)

open Tile.Construction.Passes.Tdn.StationOrient (RecvN)

open Tile.Construction.Passes.Tdn.RouteOrient (RecvTR)

/-- A route head is incomparable with every station head, or it is the station head of the
reset start (18), of `lo` (0) or of the shear (19). -/
theorem route_head_cases : ∀ (c : ℕ) (hc : c < 13), c ≠ 12 →
    (∀ t ∈ tagsN, ¬ t <+: tagsR[c]'hc ∧ ¬ tagsR[c]'hc <+: t) ∨
    (c = 0 ∧ tagsR[c]'hc = tagsN[18]'(by decide)) ∨
    (c = 10 ∧ tagsR[c]'hc = tagsN[0]'(by decide)) ∨
    (c = 11 ∧ tagsR[c]'hc = tagsN[19]'(by decide)) := by
  decide

theorem code_of_head {γ : GLab} {k : ℕ} (hk : k < tagsN.length) {r : List Char}
    (h : (spellG γ).toList = tagsN[k]'hk ++ r) : codeG γ = k := by
  obtain ⟨r0, hr0⟩ := spellG_head γ
  exact sep_of_pairwise tagsN_pairwise (codeG_lt γ) hk (hr0.symm.trans h)

theorem not_incomp {γ : GLab} {c : ℕ} (hc : c < tagsR.length) {r : List Char}
    (hX : ∀ t ∈ tagsN, ¬ t <+: tagsR[c]'hc ∧ ¬ tagsR[c]'hc <+: t)
    (h : (spellG γ).toList = tagsR[c]'hc ++ r) : False := by
  obtain ⟨r0, hr0⟩ := spellG_head γ
  exact ne_of_all_incomp hX (codeG_lt γ) (hr0.symm.trans h)

theorem nsn_of_code {γ : GLab} (hγ : CanonN γ = true) (hc : codeG γ ≠ 19) : NSN γ = true := by
  cases hs : NSN γ
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    exact absurd rfl hc
  · rfl

theorem priv_code (l : LL) (h : Tile.Construction.Passes.Delay.SpellFaithful2.privBase l = true) :
    codeL l ≠ 0 ∧ codeL l ≠ 18 := by
  cases l <;> simp_all [Tile.Construction.Passes.Delay.SpellFaithful2.privBase, codeL]

theorem shearT_toList (j : Pass) (p : Bool) (l : LR) (k : ℕ) :
    (spellT j p (.shear l k)).toList =
      "c43-r1-shear[tdn,".toList ++ ((spellT j p l).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellT, Tile.Construction.Passes.Tdn.Core.shearSpelling]
  simp

end Tile.Construction.Passes.Tdn.ComponentOrient



end

-- source: Tile.Construction.Passes.Tdm.StationRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace StationNamespace

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamRet

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL StemInL)

namespace Z10B

end Z10B

end StationNamespace

namespace NativeReceiver

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN shearN_form)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE)

open Tile.Construction.Probe.SpellFaithful3 (tagsN codeG codeG_lt spellG_head spellT_head codeT_ltR Shp shp_of_code code_ne_shear shearN_toList)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

open Tile.Construction.Passes.Tdn.ComponentOrient (route_head_cases code_of_head nsn_of_code not_incomp priv_code)

/-- The exact shared station/route heads, before discarding the constructor
information to retain only a direction. -/
theorem shared_input_shape_proof (g : GLab) (hg : CanonN g = true)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
        (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (equal : Tile.Construction.Passes.Tdn.StructJ.spellG g =
        Tile.Construction.Passes.Tdn.RouteJ.spellT j p l) :
    (∃ j' p', g = .rdr j' p' .reset ∧ l = .resetStart) ∨
    (∃ j' p' n, g = .rdr j' p' (.lo false n) ∧ l = .launch) := by
  have lists := congrArg String.toList equal
  obtain ⟨tail,head⟩ := spellT_head j p l
  have notMissing : codeT l ≠ 12 := by
    cases l <;> first | exact (shallow : False).elim | (dsimp only [codeT]; decide)
  rcases route_head_cases (codeT l) (codeT_ltR l) notMissing with
    disjoint | ⟨code,headEq⟩ | ⟨code,headEq⟩ | ⟨code,headEq⟩
  · exact (not_incomp (codeT_ltR l) disjoint (lists.trans head)).elim
  · have gc := code_of_head (by decide) (headEq ▸ lists.trans head)
    have ordinary := nsn_of_code hg (by rw [gc]; decide)
    have shape : Shp 18 g := gc ▸ shp_of_code g hg ordinary
    obtain ⟨j',p',rfl⟩ := shape
    have port : l = .resetStart := by
      cases l <;> first | rfl | exact absurd code (by dsimp only [codeT]; decide)
    exact Or.inl ⟨j',p',rfl,port⟩
  · have gc := code_of_head (by decide) (headEq ▸ lists.trans head)
    have ordinary := nsn_of_code hg (by rw [gc]; decide)
    have shape : Shp 0 g := gc ▸ shp_of_code g hg ordinary
    obtain ⟨j',p',n,rfl⟩ := shape
    have port : l = .launch := by
      cases l <;> first | rfl | exact absurd code (by dsimp only [codeT]; decide)
    exact Or.inr ⟨j',p',n,rfl,port⟩
  · exfalso
    have gc := code_of_head (by decide) (headEq ▸ lists.trans head)
    have crossed : NSN g = false := by
      cases normal : NSN g
      · rfl
      · exact absurd gc (code_ne_shear g hg normal)
    obtain ⟨j',p',b',a,n,rfl⟩ := shearN_form crossed
    have privateBase : Tile.Construction.Passes.Delay.SpellFaithful2.privBase a = true := by
        simpa [CanonN] using hg
    obtain ⟨a',n',rfl⟩ : ∃ a' n', l = .shear a' n' := by
      cases l <;> first | exact ⟨_,_,rfl⟩ | exact absurd code (by dsimp only [codeT]; decide)
    rw [shearN_toList,Tile.Construction.Passes.Tdn.ComponentOrient.shearT_toList] at lists
    have inner := (List.append_cancel_left_eq _ _ _).mp lists
    obtain ⟨labels,_⟩ := Tile.Construction.Passes.Lift.SpellFaithful.rsplit_comma n n' inner
    have noMissing : codeT a' ≠ 12 := by
      cases a' <;> first | exact (shallow : False).elim | (dsimp only [codeT]; decide)
    obtain ⟨tail',head'⟩ := spellT_head j p a'
    have parsed := labels.trans head'
    rcases route_head_cases (codeT a') (codeT_ltR a') noMissing with
      disjoint | ⟨_,headEq⟩ | ⟨_,headEq⟩ | ⟨code,_⟩
    · exact not_incomp (codeT_ltR a') disjoint parsed
    · have index : codeG (.prv j' p' b' a) = 18 :=
        code_of_head (by decide) (headEq ▸ parsed)
      exact (priv_code a privateBase).2 index
    · have index : codeG (.prv j' p' b' a) = 0 :=
        code_of_head (by decide) (headEq ▸ parsed)
      exact (priv_code a privateBase).1 index
    · cases a' <;> first | exact (shallow : False).elim |
        exact absurd code (by dsimp only [codeT]; decide)

end NativeReceiver

namespace SourceRoute

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab stepOK stationCk readGuardC exitGuardC exitDir exitCell exitLab)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P mv dirs)

open Tile.Simulation

open Tile.Construction.Passes.Tdn.StructJ (entsN)

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

end

end SourceRoute

end Tile.Construction.Passes.Tdm.StationRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.StationRegistration in
open Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedFamRet in
open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems) in
open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL StemInL) in
open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab) in
open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN) in
open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP) in
open Tile.Construction.Passes.Tdm.StationRef (strTileM) in
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN) in
open Tile.Construction.Passes.Tdm.SpellInj (castP) in
open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE) in
open Tile.Construction.Probe.SpellFaithful3 (tagsN codeG Shp) in
open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT) in
theorem solution :
    ∀ (g : GLab) (hg : CanonN g = true)
    (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
        (l : Tile.Construction.Passes.Lift.Lift1RouteJ.LR)
    (shallow : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
    (equal : Tile.Construction.Passes.Tdn.StructJ.spellG g =
        Tile.Construction.Passes.Tdn.RouteJ.spellT j p l),
    (∃ j' p', g = .rdr j' p' .reset ∧ l = .resetStart) ∨
    (∃ j' p' n, g = .rdr j' p' (.lo false n) ∧ l = .launch) :=
  @Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.shared_input_shape_proof
end
