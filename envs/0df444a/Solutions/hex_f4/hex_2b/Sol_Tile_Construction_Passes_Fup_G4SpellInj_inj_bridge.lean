-- Prove2me | solution 1 for Tile.Construction.Passes.Fup.G4SpellInj.inj_bridge
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:53:06.392501+00:00
-- url     : https://prove2.me/submissions/122edd48-7521-45d4-a333-d66d8ca7dd19

import Definitions.hex_aa.hex_d1.Def_Tile_Construction_Passes_Fan_SpellInj
import Definitions.hex_f4.hex_66.Def_Tile_Construction_Passes_Fup_G4SpellInj
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Core
import Init.Data.Char.Basic
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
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
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Fan.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellInj

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

theorem apartL_ne {p q : List Char} (h : apartL p q = true) (a b : List Char) :
    p ++ a ≠ q ++ b := by
  induction p generalizing q with
  | nil => cases q <;> simp [apartL] at h
  | cons c cs ih =>
    cases q with
    | nil => simp [apartL] at h
    | cons d ds =>
      simp only [apartL, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      intro he
      simp only [List.cons_append, List.cons.injEq] at he
      rcases h with h | h
      · exact h he.1
      · exact ih h he.2

theorem apart_ne {P Q : String} (h : Apart P Q) (a b : String) (he : P ++ a = Q ++ b) : False := by
  have ht := congrArg String.toList he
  simp only [String.toList_append] at ht
  exact apartL_ne h _ _ ht

theorem list_fld_split {a c r r' : List Char} (ha : ∀ x ∈ a, x ∉ sepChars)
    (hc : ∀ x ∈ c, x ∉ sepChars) (hr : sepHeadB r = true) (hr' : sepHeadB r' = true)
    (h : a ++ r = c ++ r') : a = c ∧ r = r' := by
  induction a generalizing c with
  | nil =>
    cases c with
    | nil => exact ⟨rfl, h⟩
    | cons y ys =>
      exfalso
      simp only [List.nil_append, List.cons_append] at h
      subst h
      simp only [sepHeadB, List.contains_iff_mem] at hr
      exact hc y (by simp) (by simpa using hr)
  | cons x xs ih =>
    cases c with
    | nil =>
      exfalso
      simp only [List.nil_append, List.cons_append] at h
      subst h
      simp only [sepHeadB, List.contains_iff_mem] at hr'
      exact ha x (by simp) (by simpa using hr')
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, ht⟩ := h
      obtain ⟨h1, h2⟩ := ih (fun z hz => ha z (by simp [hz])) (fun z hz => hc z (by simp [hz])) ht
      exact ⟨by rw [h1], h2⟩

theorem fld_lit {s : String} (h : (s.toList.all fun c => !sepChars.contains c) = true) : Fld s := by
  intro c hc hm
  have := List.all_eq_true.mp h c hc
  simp [List.contains_iff_mem, hm] at this

theorem fld_nat (n : Nat) : Fld (toString n) := by
  intro c hc hm
  have hd : c.isDigit := Nat.isDigit_of_mem_toDigits (b := 10) (by omega) (by omega)
    (by simpa using hc)
  simp only [sepChars, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hd

theorem fld_ite (c : Prop) [Decidable c] {a b : String} (ha : Fld a) (hb : Fld b) :
    Fld (if c then a else b) := by
  split <;> assumption

theorem nat_inj {m n : Nat} (h : toString m = toString n) : m = n := Nat.repr_injective h

theorem ite_inj {a b : String} (hab : a ≠ b) {c c' : Bool}
    (h : (if c = true then a else b) = (if c' = true then a else b)) : c = c' := by
  cases c <;> cases c' <;> simp_all

section Peel

/-- `fld_split` with the remainders as character lists. -/
theorem fld_split_l {a c : String} {r r' : List Char} (ha : Fld a) (hc : Fld c)
    (hr : sepHeadB r = true) (hr' : sepHeadB r' = true) (h : a.toList ++ r = c.toList ++ r') :
    a = c ∧ r = r' :=
  have ⟨h1, h2⟩ := list_fld_split ha hc hr hr' h
  ⟨String.toList_injective h1, h2⟩

/-- A remainder that starts with a separator character. -/
theorem sh_comma (r : List Char) : sepHeadB (',' :: r) = true := rfl

theorem sh_rbrack (r : List Char) : sepHeadB (']' :: r) = true := rfl

end Peel

end Tile.Construction.Passes.Fan.SpellInj



end

-- source: Tile.Construction.Passes.Fup.G4SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4SpellInj

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab bodyL bodyR nb tup stTok stName keyName rl fm fanBody fanLnBody)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Fan.SpellInj (Fld Apart sepChars fld_lit fld_nat fld_ite apart_ne nat_inj ite_inj)

theorem fld_par (p : Parity) : Fld (paritySpell p) := by
  cases p <;> exact fld_lit (by decide)

theorem fld_bit (b : Bool) : Fld (bitSpell b) := by
  cases b <;> exact fld_lit (by decide)

theorem par_inj {p q : Parity} (h : paritySpell p = paritySpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

theorem bit_inj {p q : Bool} (h : bitSpell p = bitSpell q) : p = q := by
  cases p <;> cases q <;> first | rfl | exact absurd h (by decide)

section Peel

/-- Equal shifted index numbers name the same index. -/
theorem fin_add_inj {m c : Nat} {i j : Fin m} (h : toString (i.val + c) = toString (j.val + c)) :
    i = j :=
  Fin.ext (Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj h))

end Peel

theorem inj_bridge_proof (j : Fin 9) (p : Parity) (b : Bool) (k : Fin 2) (o : Bool) (g : Fam)
    (h : spellFam (.bridge j p b k o) = spellFam g) :
    Fam.bridge j p b k o = g := by
  replace h := congrArg (fun s => s ++ "#") h
  cases g <;> ((
                  (
                      dsimp only [spellFam, toLab, tailT, tailLL, tailLR, bodyL, bodyR, nb, tup, stTok, stName, keyName,
                          rl, fm,
                        fanLnBody] at h
                      simp only [String.intercalate_cons_cons, String.intercalate_singleton, ← String.append_assoc, String.reduceAppend] at h <;>
                      try simp only [String.append_assoc, String.reduceAppend] at h))) <;> ((
                                    first
                                        | exact (Tile.Construction.Passes.Fan.SpellInj.apart_ne (by decide +kernel) _ _ h).elim
                                        | exact absurd h (by decide +kernel)
                                        | (replace h := congrArg String.toList h
                                           (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                               try
                                                   simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                     List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                     and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at (h)))
                                           repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                      (
                                                          obtain ⟨hx, (h)⟩ := Tile.Construction.Passes.Fan.SpellInj.fld_split_l (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                               with_reducible first
                                                   | (first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                   | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                     | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                     | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fup Tile.Construction.Passes.Fup.G4SpellInj Tile.Construction.Passes.Lift.Lift1J Tile.Construction.Passes.Lift.Lift1RouteJ Tile.Construction.Passes.Fup.TemplateTables Tile.Construction.Passes.Fup.TypedFamily Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Fan.SpellInj in (
                                                             with_reducible first
                                                                 | (first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))
                                                                 | (apply Tile.Construction.Passes.Fan.SpellInj.fld_ite <;> first
                                                                   | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_par _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_bit _ | exact Tile.Construction.Passes.Fup.G4SpellInj.fld_edge _
                                                                   | exact Tile.Construction.Passes.Fan.SpellInj.fld_nat _ | exact Tile.Construction.Passes.Fan.SpellInj.fld_lit (by decide))))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                           with_reducible first
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                               | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (by (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                                                       with_reducible first
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_comma _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_rbrack _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_colon _
                                                                                           | exact Tile.Construction.Passes.Fan.SpellInj.sh_dot _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_hash _ | exact Tile.Construction.Passes.Fan.SpellInj.sh_lbrack _))) (h)
                                                          with_reducible first
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.fin_add_inj hx; subst hx')
                                                            | (have hx' := Nat.add_right_cancel (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Fin.ext (Tile.Construction.Passes.Fan.SpellInj.nat_inj hx); subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.nat_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.par_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.bit_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fup.G4SpellInj.edge_inj hx; subst hx')
                                                            | (have hx' := Tile.Construction.Passes.Fan.SpellInj.ite_inj (by decide) hx; subst hx')
                                                          (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellInj Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling in (
                                                              try
                                                                  simp only [String.toList_append, String.reduceToList, List.cons_append, List.nil_append,
                                                                    List.append_assoc, List.append_nil, List.cons.injEq, Char.reduceEq, true_and, false_and,
                                                                    and_false, and_true, List.append_cancel_left_eq, String.toList_inj] at ((h)))))))))) <;> rfl

end Tile.Construction.Passes.Fup.G4SpellInj



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fup in
open Tile.Construction.Passes.Fup.G4SpellInj in
open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Passes.Fup.TemplateTables (FLab idS) in
open Tile.Construction.Passes.Fup.TypedFamily (FupLab bodyL bodyR nb tup stTok stName keyName rl fm fanBody fanLnBody) in
open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell) in
open Tile.Construction.Passes.Fan.SpellInj (Fld Apart sepChars) in
theorem solution :
    ∀ (j : Fin 9) (p : Parity) (b : Bool) (k : Fin 2) (o : Bool) (g : Fam)
    (h : spellFam (.bridge j p b k o) = spellFam g),
    Fam.bridge j p b k o = g :=
  @Tile.Construction.Passes.Fup.G4SpellInj.inj_bridge_proof
end
