-- Prove2me | solution 1 for Tile.Construction.Odd.SlotReceiver.Grammar.Form.entry_ok
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:09:19.706979+00:00
-- url     : https://prove2.me/submissions/3b745eb3-ed18-4971-a35f-39963866615e

import Definitions.hex_14.hex_32.Def_Tile_Construction_Odd_SlotReceiver
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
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
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.Lemmas
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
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
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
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
import Init.PropLemmas
import Init.SizeOf
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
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
import Mathlib.Algebra.Group.Hom.Basic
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
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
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
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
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
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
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
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem h0FUP : 0 < "FUP0".toByteArray.size := by decide

theorem hbFUP : "FUP0".toByteArray[0]'h0FUP = 70 := by decide

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Odd.SlotReceiver
section

set_option autoImplicit false

namespace Tile.Construction.Odd.SlotReceiver

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

namespace Grammar

open Tile.Checker.CBPDescriptor

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

open Tile.Construction.Select.StoreSpelling

theorem one_ok (P Q : String)
    (hp0 : 0 < P.utf8ByteSize) (hp123 : NoByte 123 P) (hp66 : NoByte 66 P) (hp70 : NoByte 70 P)
    (hq123 : NoByte 123 Q) (hq66 : NoByte 66 Q) (hq70 : NoByte 70 Q)
    (hsep : sepHead Q.toList = true) (hq0 : 0 < Q.utf8ByteSize) :
    EntryOK (oneEntry false P Q) := by
  dsimp only [oneEntry,EntryOK]
  simp only [String.ofList_toList]
  refine ⟨by decide,fun _ => trivial,?_,hp0,hp123,by decide,hq123,hp66,by decide,hq66,
    by decide,hq70,?_,?_,fun _ => ⟨hsep,hq0⟩,?_,?_⟩
  · intro impossible; omega
  · intro impossible; omega
  · intro _
    exact noStartIn_of_noByte' 70 h0FUP hbFUP hp70
  · intro impossible; omega
  · intro impossible; cases impossible

theorem two_ok (P M Q : String)
    (hp0 : 0 < P.utf8ByteSize) (hp123 : NoByte 123 P) (hp66 : NoByte 66 P) (hp70 : NoByte 70 P)
    (hm123 : NoByte 123 M) (hm66 : NoByte 66 M) (hm70 : NoByte 70 M)
    (hq123 : NoByte 123 Q) (hq66 : NoByte 66 Q) (hq70 : NoByte 70 Q)
    (hsepM : sepHead M.toList = true) (hsepQ : sepHead Q.toList = true)
    (hq0 : 0 < Q.utf8ByteSize) : EntryOK (twoEntry P M Q) := by
  dsimp only [twoEntry,EntryOK]
  simp only [String.ofList_toList]
  refine ⟨by decide,?_,?_,hp0,hp123,hm123,hq123,hp66,hm66,hq66,hm70,hq70,?_,?_,
    fun _ => ⟨hsepQ,hq0⟩,fun _ => hsepM,?_⟩
  · intro impossible; omega
  · intro impossible; omega
  · intro impossible; omega
  · intro _
    exact noStartIn_of_noByte' 70 h0FUP hbFUP hp70
  · intro impossible; cases impossible

/-- Decimal fields are checked by the original digit-list induction.  The
leading comma supplies the delimiter and positive length independently of n. -/
theorem decimal_suffix (n : Nat) (S : String)
    (h123 : NoByte 123 S) (h66 : NoByte 66 S) (h70 : NoByte 70 S) :
    NoByte 123 ("," ++ toString n ++ S) ∧
    NoByte 66 ("," ++ toString n ++ S) ∧
    NoByte 70 ("," ++ toString n ++ S) ∧
    sepHead ("," ++ toString n ++ S).toList = true ∧
    0 < ("," ++ toString n ++ S).utf8ByteSize := by
  refine ⟨NoByte.append (NoByte.append (by decide) (noByte_toString 123 (by decide) n)) h123,
    NoByte.append (NoByte.append (by decide) (noByte_toString 66 (by decide) n)) h66,
    NoByte.append (NoByte.append (by decide) (noByte_toString 70 (by decide) n)) h70,?_,?_⟩
  · simp only [String.toList_append,List.append_assoc]
    rfl
  · exact Tile.Construction.Select.StoreSpelling.pos_append_left _
      (Tile.Construction.Select.StoreSpelling.pos_append_left _ (by decide))

/-- The two source bit fields contain no placeholder or namespace bytes. -/
theorem pair_mid_ok (b bp : Bool) :
    NoByte 123 (pairMid b bp) ∧ NoByte 66 (pairMid b bp) ∧ NoByte 70 (pairMid b bp) ∧
    sepHead (pairMid b bp).toList = true := by
  cases b <;> cases bp <;> decide

/-- Reuse the same source bit and decimal grammar for all three path heads. -/
theorem path_entry_ok (P : String) (hp0 : 0 < P.utf8ByteSize)
    (hp123 : NoByte 123 P) (hp66 : NoByte 66 P) (hp70 : NoByte 70 P)
    (b bp : Bool) (n : Nat) : EntryOK (twoEntry P (pairMid b bp) (endIndex n)) := by
  obtain ⟨hm123,hm66,hm70,hmsep⟩ := pair_mid_ok b bp
  obtain ⟨hq123,hq66,hq70,hqsep,hqpos⟩ := decimal_suffix n "]]]" (by decide) (by decide) (by decide)
  exact two_ok P _ _ hp0 hp123 hp66 hp70 hm123 hm66 hm70 hq123 hq66 hq70 hmsep hqsep hqpos

theorem bridge_entry_ok (b bp : Bool) (n : Nat) (out : Bool) :
    EntryOK (Form.bridge b bp n out).asEntry := by
  obtain ⟨hm123,hm66,hm70,hmsep⟩ := pair_mid_ok b bp
  have hQ := decimal_suffix n ("," ++ (if out then "out" else "in") ++ "]]")
    (by cases out <;> decide) (by cases out <;> decide) (by cases out <;> decide)
  obtain ⟨hq123,hq66,hq70,hqsep,hqpos⟩ := hQ
  have h := two_ok ":north[north17[bridge,o,o:k" (pairMid b bp)
    ("," ++ toString n ++ ("," ++ (if out then "out" else "in") ++ "]]"))
    (by decide) (by decide) (by decide) (by decide)
    hm123 hm66 hm70 hq123 hq66 hq70 hmsep hqsep hqpos
  simpa only [Form.asEntry,String.append_assoc] using h

/-- The twelve original store constructors have only literal fields. -/
theorem store_entry_ok (role : CBPDescriptor.StoreRole true) :
    EntryOK (Form.store role).asEntry := by
  cases role <;> decide

/-- Generic decimal fields use the original digit-list induction.  All
other literal pieces are checked at their source grammar constructors. -/
theorem Form.entry_ok_proof (form : Form) : EntryOK form.asEntry := by
  cases form with
  | tail key => fin_cases key <;> decide
  | ln n => fin_cases n <;> decide
  | guide b | lo b | branch b | q b | d b | sa b => cases b <;> decide
  | reset | bi | cp => decide
  | store role => exact store_entry_ok role
  | edge n =>
      obtain ⟨h123,h66,h70,hsep,hpos⟩ := decimal_suffix n "]" (by decide) (by decide) (by decide)
      exact one_ok _ _ (by decide) (by decide) (by decide) (by decide) h123 h66 h70 hsep hpos
  | np b bp n | repair b bp n | ret b bp n =>
      exact path_entry_ok _ (by decide) (by decide) (by decide) (by decide) b bp n
  | bridge b bp n out => exact bridge_entry_ok b bp n out

end Grammar

section NativeForm

open Tile.Construction.Select.SpellInj

end NativeForm

namespace Grammar

open Tile.Checker.CBPDescriptor Tile.Construction.Select.StoreSpelling

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

end Grammar

end Tile.Construction.Odd.SlotReceiver



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Odd in
open Tile.Construction.Odd.SlotReceiver in
open Tile.Construction.Odd.SlotReceiver.Grammar in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker in
open Tile.Construction.Family.SelectSpelling in
open Tile.Construction.Select.StoreSpelling in
open Tile.Construction.Select.Select in
open Tile.Checker.CBPDescriptor in
open Tile.Construction.Select.SpellInj in
open Tile.Construction.Select.StoreSpelling in
theorem solution :
    ∀ (form : Form),
    EntryOK form.asEntry :=
  @Tile.Construction.Odd.SlotReceiver.Grammar.Form.entry_ok_proof
end
