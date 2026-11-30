-- Prove2me | solution 1 for APSCounting893.Main.aps_rational_in_counting_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T15:11:07.435711+00:00
-- url     : https://prove2.me/submissions/cab55582-4657-4a67-96f3-2adeda323e03

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_f6.hex_ad.Def_APSCounting893_Main_RationalAffineSparse
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Nat.Size
import Theorems.hex_db.hex_1d.Thm_APSCounting893_Main_active_variable_native_reduction
import Theorems.hex_4a.hex_48.Thm_APSCounting893_Main_aps_dimension_boundary_cases
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_cc.hex_3f.Thm_APSCounting893_Main_bounded_modular_dimension_certificates
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_13.hex_e4.Thm_APSCounting893_Main_bounded_rational_projection_reduction
import Theorems.hex_82.hex_84.Thm_APSCounting893_Main_circuit_constant_term_zero_in_ch
import Theorems.hex_5a.hex_03.Thm_APSCounting893_Main_compose_circuit_correctness
import Theorems.hex_6d.hex_51.Thm_APSCounting893_Main_counting_hierarchy_intersection
import Theorems.hex_aa.hex_f4.Thm_APSCounting893_Main_division_to_polynomial_native_reduction
import Theorems.hex_0e.hex_e1.Thm_APSCounting893_Main_modular_jacobian_threshold_language_in_ch
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_47.hex_a5.Thm_APSCounting893_Main_sparse_circuit_correctness
import Theorems.hex_f5.hex_1c.Thm_APSCounting893_Main_sparse_to_circuit_native_reduction
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_14.hex_f2.Thm_APSCounting893_Main_uniform_circuit_composition_encoding
import Theorems.hex_98.hex_79.Thm_APSCounting893_Main_uniform_sparse_circuit_encoding
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n<w.length then some (n,w.drop (n+1)) else none

lemma fastUnaryPrefix_eq_readUnary (w : Word) : fastUnaryPrefix w=readUnary w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [fastUnaryPrefix,readUnary]
    | true =>
      unfold fastUnaryPrefix at ih ⊢
      simp only [List.idxOf_cons_ne w (show (true:Bool)≠false by decide),List.length_cons]
      rw [readUnary,←ih]
      by_cases h : w.idxOf false<w.length
      · simp [h,List.drop_succ_cons]
      · simp [h,List.drop_succ_cons]

lemma native_fastUnaryPrefix :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime fastUnaryPrefix Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlist := bitsToList
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hidx : ComputableTidilyInPolyTime (fun w : Word=>w.idxOf false) encBits encUnary :=
    (idxOf encBool).comp (hlist.prod (const false))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlen : ComputableTidilyInPolyTime (fun w : Word=>w.length) encBits encUnary:=length_bits
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hnext := unary_add.comp (hidx.prod (const 1))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hrest := bitsDropWithInput (id' (encIn:=encBits)) hnext
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hguard := binary_lt' (unary_to_binary.comp hidx) (unary_to_binary.comp hlen)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hsome := (optionSome (encPair encUnary encBits)).comp (hidx.prod hrest)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact hguard.ite_decide hsome (const none)

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma apsCanonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w++[b])=b := by
  induction w with
  | nil => rfl
  | cons a w ih => cases w with
    | nil => rfl
    | cons c w => exact ih

lemma apsCanonicalBits_reverse_getD (w : Word) : canonicalBits w=w.reverse.getD 0 true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [apsCanonicalBits_append_singleton]

lemma native_apsCanonicalBits : ComputableTidilyInPolyTime canonicalBits encBits encBool := by
  have hh:=bitsGetDWithInput bitsReverse (const 0) true
  apply hh.of_enc_eq
  intro w
  rw [apsCanonicalBits_reverse_getD]


def fastBinaryPayload (p : ℕ × Word) : Option (ℕ × Word):=
  if p.1≤p.2.length then
    if canonicalBits (p.2.take p.1) then some (ofBits (p.2.take p.1),p.2.drop p.1) else none
  else none

lemma native_fastBinaryPayload : ComputableTidilyInPolyTime fastBinaryPayload
    (encPair encUnary encBits) (encOption (encPair encNat encBits)) := by
  have hn:=fst encUnary encBits
  have hw:=snd encUnary encBits
  have hlength:=length_bits.comp hw
  have hguard:=binary_le' (unary_to_binary.comp hn) (unary_to_binary.comp hlength)
  have htake:=bitsTakeWithInput hw hn
  have hdrop:=bitsDropWithInput hw hn
  have hvalue:=bitsToNat.comp htake
  have hcanon:=native_apsCanonicalBits.comp htake
  have hsome:=(optionSome (encPair encNat encBits)).comp (hvalue.prod hdrop)
  have hinner:=hcanon.cond hsome (const none)
  exact hguard.ite_decide hinner (const none)

lemma fastBinaryPayload_eq (p : ℕ × Word) : fastBinaryPayload p=
    if p.1≤p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeNat : ComputableTidilyInPolyTime decodeNat encBits
    (encOption (encPair encNat encBits)) := by
  have hbody:=native_fastBinaryPayload.comp (snd encBits (encPair encUnary encBits))
  have hh:=optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>fastBinaryPayload p)
    native_fastUnaryPrefix (const (none : Option (ℕ × Word))) hbody
  apply hh.of_enc_eq
  intro w
  rw [fastUnaryPrefix_eq_readUnary]
  unfold decodeNat
  cases hp : readUnary w with
  | none => rfl
  | some p =>
    simp only [Option.elim_some,fastBinaryPayload_eq]
    rfl

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 4000000

section CodecPart_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma unaryPrefix_append_injective (a b : ℕ) (u v : Word)
    (h : List.replicate a true ++ false :: u = List.replicate b true ++ false :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simpa using h
      | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨hab, huv⟩ := ih b h
          exact ⟨congrArg Nat.succ hab, huv⟩

lemma nat_bits_fold (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => simp only [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

lemma encodeNat_append_injective (a b : ℕ) (u v : Word)
    (h : encodeNat a ++ u = encodeNat b ++ v) : a = b ∧ u = v := by
  have hh : List.replicate a.bits.length true ++ false :: (a.bits ++ u) =
      List.replicate b.bits.length true ++ false :: (b.bits ++ v) := by
    simpa only [encodeNat, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  obtain ⟨hlen, hsuffix⟩ := unaryPrefix_append_injective _ _ _ _ hh
  have hbits : a.bits = b.bits := by
    have ht := congrArg (List.take a.bits.length) hsuffix
    rw [List.take_left] at ht
    rwa [hlen, List.take_left] at ht
  have hab : a = b := by
    have ht := congrArg (List.foldr Nat.bit 0) hbits
    simpa only [nat_bits_fold] using ht
  subst b
  exact ⟨rfl, List.append_cancel_left hsuffix⟩

lemma encodeNatList_append_injective (l l' : List ℕ) (u v : Word)
    (h : encodeList encodeNat l ++ u = encodeList encodeNat l' ++ v) : l = l' ∧ u = v := by
  have hh : encodeNat l.length ++ (l.flatMap encodeNat ++ u) =
      encodeNat l'.length ++ (l'.flatMap encodeNat ++ v) := by simpa only [encodeList, List.append_assoc] using h
  obtain ⟨hlen, hsuffix⟩ := encodeNat_append_injective _ _ _ _ hh
  clear h hh
  induction l generalizing l' with
  | nil =>
      have hl' : l' = [] := List.length_eq_zero_iff.mp hlen.symm
      subst l'
      exact ⟨rfl, hsuffix⟩
  | cons a l ih =>
      cases l' with
      | nil => simp at hlen
      | cons b l' =>
          have hh : encodeNat a ++ (l.flatMap encodeNat ++ u) =
              encodeNat b ++ (l'.flatMap encodeNat ++ v) := by
            simpa only [List.flatMap_cons, List.append_assoc] using hsuffix
          obtain ⟨hab, hs⟩ := encodeNat_append_injective _ _ _ _ hh
          obtain ⟨hll, huv⟩ := ih l' (Nat.succ.inj hlen) hs
          exact ⟨congrArg₂ List.cons hab hll, huv⟩

lemma coefficientPart_append_injective (p p' : CoefficientPart) (u v : Word)
    (h : p.encode ++ u = p'.encode ++ v) : p = p' ∧ u = v := by
  cases p <;> cases p' <;> simp_all [CoefficientPart.encode]

lemma coefficientQuery_injective {k : ℕ}
    (x x' : Word) (e e' : Fin (k + 1) →₀ ℕ) (part part' : CoefficientPart) (q q' : ℕ)
    (h : coefficientQuery x e part q = coefficientQuery x' e' part' q') :
    x = x' ∧ e = e' ∧ part = part' ∧ q = q' := by
  have hh := encodeNat_append_injective x.length x'.length
    (x ++ encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q)
    (x' ++ encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q')
    (by simpa only [coefficientQuery, List.append_assoc] using h)
  have hx : x = x' := by
    have ht := congrArg (List.take x.length) hh.2
    simp only [List.append_assoc] at ht
    rw [List.take_left] at ht
    rwa [hh.1, List.take_left] at ht
  subst x'
  have hs := List.append_cancel_left (show
    x ++ (encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q) =
    x ++ (encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q') from
      by simpa only [List.append_assoc] using hh.2)
  obtain ⟨helist, hs⟩ := encodeNatList_append_injective _ _
    (part.encode ++ encodeNat q) (part'.encode ++ encodeNat q')
    (by simpa only [List.append_assoc] using hs)
  have he : e = e' := by
    apply Finsupp.ext
    intro i
    exact congrFun (List.ofFn_injective helist) i
  obtain ⟨hpart, hq⟩ := coefficientPart_append_injective _ _ _ _ hs
  have hq' : q = q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl, he, hpart, hq'⟩

lemma coefficientBitLanguage_query_iff {k : ℕ} (rho : CoefficientRepresentation k)
    (x : Word) (e : Fin (k + 1) →₀ ℕ) (part : CoefficientPart) (q : ℕ) :
    CoefficientBitLanguage rho (coefficientQuery x e part q) ↔ representationBit (rho x e) part q = true := by
  constructor
  · rintro ⟨x', e', part', q', h, hb⟩
    obtain ⟨hx, he, hp, hq⟩ := coefficientQuery_injective _ _ _ _ _ _ _ _ h
    subst x'; subst e'; subst part'; subst q'
    exact hb
  · intro h
    exact ⟨x, e, part, q, rfl, h⟩

end APSCounting893.Main
end CodecPart_0

section CodecPart_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

def incrementBits : Word → Word
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: incrementBits w

lemma incrementBits_length_le (w : Word) : (incrementBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [incrementBits] <;> omega

lemma incrementBits_nat_bits (n : ℕ) : incrementBits n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      cases b with
      | false =>
          rw [Nat.bits_append_bit n false hn]
          have heq : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
          rw [heq, Nat.bits_append_bit n true (by intro; rfl)]
          rfl
      | true =>
          rw [Nat.bits_append_bit n true hn]
          change false :: incrementBits n.bits = _
          rw [ih]
          have heq : Nat.bit true n + 1 = Nat.bit false (n + 1) := by simp [Nat.bit_val]; omega
          rw [heq, Nat.bits_append_bit (n + 1) false (by intro h; omega)]

lemma incrementBits_ne_nil (w : Word) : incrementBits w ≠ [] := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [incrementBits]

lemma canonicalBits_tail (b : Bool) (w : Word) (h : canonicalBits (b :: w) = true) :
    canonicalBits w = true := by
  cases w <;> simpa [canonicalBits] using h

lemma bitsValue_pos_of_canonical {w : Word} (h : canonicalBits w = true) (hne : w ≠ []) :
    0 < bitsValue w := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons b w ih =>
      cases w with
      | nil =>
          have hb : b = true := h
          subst b
          decide
      | cons c w =>
          have ht : 0 < bitsValue (c :: w) := ih (canonicalBits_tail b _ h) (by simp)
          cases b <;> simp only [bitsValue, List.foldr_cons, Nat.bit_val] at ht ⊢ <;> omega

lemma bitsValue_bits_of_canonical (w : Word) (h : canonicalBits w = true) :
    (bitsValue w).bits = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      have hw := canonicalBits_tail b w h
      change (Nat.bit b (bitsValue w)).bits = b :: w
      rw [Nat.bits_append_bit (bitsValue w) b]
      · rw [ih hw]
      · intro hn
        by_cases hz : w = []
        · subst w
          exact h
        · exact ((bitsValue_pos_of_canonical hw hz).ne' hn).elim

lemma canonicalBits_nat_bits (n : ℕ) : canonicalBits n.bits = true := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      by_cases hz : n = 0
      · subst n
        exact hn rfl
      · have hnil : n.bits ≠ [] := by
          intro heq
          have hv := nat_bits_fold n
          rw [heq] at hv
          exact hz hv.symm
        cases hw : n.bits with
        | nil => exact (hnil hw).elim
        | cons c w => simpa [canonicalBits, hw] using ih

lemma canonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w ++ [b]) = b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons c w => exact ih

lemma canonicalBits_eq_reverse_headD (w : Word) : canonicalBits w = w.reverse.headD true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [canonicalBits_append_singleton]

lemma nat_bits_reverse_head (n : ℕ) : n.bits.reverse.headD true = true := by
  rw [← canonicalBits_eq_reverse_headD, canonicalBits_nat_bits]

end APSCounting893.Main
end CodecPart_1

section CodecPart_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

lemma readUnary_code (k : ℕ) (rest : Word) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, readUnary, ih, Option.map_some]

lemma readUnary_inverse (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w = List.replicate k true ++ false :: rest := by
  induction w generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b w ih =>
      cases b with
      | false =>
          have heq : (0, w) = (k, rest) := by simpa [readUnary] using h
          cases heq
          rfl
      | true =>
          cases hw : readUnary w with
          | none => simp [readUnary, hw] at h
          | some p =>
              have heq : (p.1 + 1, p.2) = (k, rest) := by simpa [readUnary, hw] using h
              obtain ⟨hk, hr⟩ := Prod.mk.inj heq
              subst k
              rw [← hr, ih p.1 p.2 hw]
              simp [List.replicate_succ]

lemma decodeNat_code (n : ℕ) (rest : Word) : decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  have hw : encodeNat n ++ rest = List.replicate n.bits.length true ++ false :: (n.bits ++ rest) := by
    simp [encodeNat, List.append_assoc]
  rw [hw]
  simp [decodeNat, readUnary_code, List.take_left, canonicalBits_nat_bits, bitsValue, nat_bits_fold]

lemma decodeNat_inverse (w : Word) (n : ℕ) (rest : Word) (h : decodeNat w = some (n, rest)) :
    w = encodeNat n ++ rest := by
  cases hu : readUnary w with
  | none => simp [decodeNat, hu] at h
  | some p =>
      have hw := readUnary_inverse w p.1 p.2 hu
      by_cases hlen : p.1 ≤ p.2.length
      · by_cases hc : canonicalBits (p.2.take p.1) = true
        · have heq : (bitsValue (p.2.take p.1), p.2.drop p.1) = (n, rest) := by
            simpa [decodeNat, hu, hlen, hc] using h
          obtain ⟨hn, hr⟩ := Prod.mk.inj heq
          have hb : n.bits = p.2.take p.1 := by rw [← hn]; exact bitsValue_bits_of_canonical _ hc
          have hk : n.bits.length = p.1 := by rw [hb, List.length_take, Nat.min_eq_left hlen]
          rw [hw]
          simp only [encodeNat, hk]
          rw [hb, ← hr]
          simp [List.append_assoc]
        · simp [decodeNat, hu, hlen, hc] at h
      · simp [decodeNat, hu, hlen] at h

lemma readUnary_none_iff (w : Word) : readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
      cases b with
      | false => simp [readUnary, List.replicate_succ]
      | true => simpa [readUnary, List.replicate_succ] using ih

lemma readUnary_length (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w.length = k + 1 + rest.length := by
  rw [readUnary_inverse w k rest h]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end APSCounting893.Main
end CodecPart_2
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeSignedNat : ComputableTidilyInPolyTime decodeSignedNat encBits
    (encOption (encPair (encPair encBool encNat) encBits)) := by
  have htail:=bitsDropWithInput (id' (encIn:=encBits)) (const 1)
  have hvalue:=native_decodeNat.comp htail
  have hword:=fst encBits (encPair encNat encBits)
  have hparsed:=snd encBits (encPair encNat encBits)
  have hsign:=bitsGetDWithInput hword (const 0) false
  have hnumber:=(fst encNat encBits).comp hparsed
  have hrest:=(snd encNat encBits).comp hparsed
  have hbody:=(optionSome (encPair (encPair encBool encNat) encBits)).comp ((hsign.prod hnumber).prod hrest)
  have hh:=optionElimWithInput (body:=fun (w : Word) (p : ℕ × Word)=>some ((w.getD 0 false,p.1),p.2))
    hvalue (const (none : Option ((Bool × ℕ) × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decodeSignedNat
  dsimp only [Function.comp_apply]
  cases decodeNat (w.drop 1) <;> rfl

lemma decodeSignedNat_encodeInt (z : ℤ) (rest : Word) :
    decodeSignedNat (encodeInt z++rest)=some ((decide (z<0),z.natAbs),rest) := by
  simp [decodeSignedNat,encodeInt,decodeNat_code]

end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderBind {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : α → Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime (fun p : α × Word=>db p.1 p.2)
      (encPair encA encBits) (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderBind da db) encBits (encOption (encPair encB encBits)) := by
  have hbody:=hb.comp (snd encBits (encPair encA encBits))
  exact optionElimWithInput (body:=fun (_ : Word) (p : α × Word)=>db p.1 p.2)
    ha (const (none : Option (β × Word))) hbody


lemma native_decoderPair {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime db encBits (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderPair da db) encBits (encOption (encPair (encPair encA encB) encBits)) := by
  have hvalue:=hb.comp (snd encA encBits)
  have hsaved:=fst (encPair encA encBits) (encPair encB encBits)
  have hparsed:=snd (encPair encA encBits) (encPair encB encBits)
  have hleft:=(fst encA encBits).comp hsaved
  have hright:=(fst encB encBits).comp hparsed
  have hrest:=(snd encB encBits).comp hparsed
  have hsome:=(optionSome (encPair (encPair encA encB) encBits)).comp ((hleft.prod hright).prod hrest)
  have hinner:=optionElimWithInput
    (body:=fun (saved : α × Word) (p : β × Word)=>some ((saved.1,p.1),p.2))
    hvalue (const (none : Option ((α × β) × Word))) hsome
  exact native_decoderBind encA (encPair encA encB) da _ ha hinner

lemma decoderPair_success {α β : Type} (da : Word → Option (α × Word))
    (db : Word → Option (β × Word)) (w rest rest' : Word) (a : α) (b : β)
    (ha : da w=some (a,rest)) (hb : db rest=some (b,rest')) :
    decoderPair da db w=some ((a,b),rest') := by
  simp [decoderPair,decoderBind,ha,hb]

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeRawRational : ComputableTidilyInPolyTime decodeRawRational encBits
    (encOption (encPair (encPair (encPair encBool encNat) encNat) encBits)) :=
  native_decoderPair (encPair encBool encNat) encNat decodeSignedNat decodeNat native_decodeSignedNat native_decodeNat

lemma decodeRawRational_encodeRat (q : ℚ) (rest : Word) :
    decodeRawRational (encodeRat q++rest)=some (((decide (q.num<0),q.num.natAbs),q.den),rest) := by
  apply decoderPair_success decodeSignedNat decodeNat _ (encodeNat q.den++rest) rest _ _
  · simpa [encodeRat,List.append_assoc] using decodeSignedNat_encodeInt q.num (encodeNat q.den++rest)
  · exact decodeNat_code q.den rest

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderManyStep {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime
      (fun p : (ℕ × Word) × ManyState α => decoderManyStep da p.1 p.2)
      (encPair (encPair encNat encBits) (encOption (encPair (encList encA) encBits)))
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := (fst (encPair encI (encOption encS)) encS).fst'
  have hs := snd (encPair encI (encOption encS)) encS
  have hacc := hs.fst'
  have hcursor := hs.snd'
  have hcount := hi.fst'
  have hlimit := length_bits.comp hi.snd'
  have hparse := ha.comp (bitsTakeWithInput hcursor hlimit)
  have hsaved := fst (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hparsed := snd (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hnewacc := cons' hparsed.fst' (hacc.comp hsaved)
  have hnew := (optionSome encS).comp (hnewacc.prod hparsed.snd')
  have hbody := optionElimWithInput
    (body := fun (saved : ((ℕ × Word) × ManyState α) × (List α × Word))
      (p : α × Word) => some (p.1 :: saved.2.1,p.2))
    hparse (const (none : ManyState α)) hnew
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hacc)) hcount
  have hkeep := (optionSome encS).comp hs
  have hinner := hguard.ite_decide hkeep hbody
  exact optionElimWithInput
    (body := fun (p : (ℕ × Word) × ManyState α) (s : List α × Word) =>
      if s.1.length = p.1.1 then some s
      else (da (s.2.take p.1.2.length)).elim none fun q => some (q.1 :: s.1,q.2))
    (snd encI (encOption encS)) (const (none : ManyState α)) hinner

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma decoderManyStep_growth {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word)) (c d : ℕ)
    (hsize : ∀ w, (encOption (encPair encA encBits) (da w)).length ≤ c*(w.length+1)^d)
    (input : ℕ × Word) (state : ManyState α) :
    (encOption (encPair (encList encA) encBits) (decoderManyStep da input state)).length ≤
      (encOption (encPair (encList encA) encBits) state).length +
        2*c*(input.2.length+1)^d := by
  cases state with
  | none => simp [decoderManyStep]
  | some s =>
    unfold decoderManyStep
    simp only [Option.elim_some]
    split
    · omega
    · have h := hsize (s.2.take input.2.length)
      have hlen : (s.2.take input.2.length).length+1 ≤ input.2.length+1 := by
        simp only [List.length_take]; omega
      have hp : c*((s.2.take input.2.length).length+1)^d ≤ c*(input.2.length+1)^d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
      cases hd : da (s.2.take input.2.length) with
      | none => simp
      | some p =>
        rw [hd] at h
        simp only [Option.elim_some,encOption_some,List.length_cons,length_encPair,
          encList_cons,List.length_append,length_frame,encBits_apply] at h ⊢
        simp only [Nat.mul_assoc] at *
        omega

lemma native_decoderManyLoop {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderManyLoop da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  obtain ⟨c,d,hsize⟩ := ha.polyBounded_length.exists_le
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hcount := length_bits.comp (snd encNat encBits)
  have hinit := (optionSome encS).comp ((const ([] : List α)).prod (snd encNat encBits))
  apply iterateWithInput_of_bounded_growth hcount hinit (native_decoderManyStep encA da ha)
  refine ⟨PolyBounded.of_forall_le (2*c) d ?_,decoderManyStep_growth encA da c d ?_⟩
  · intro input
    have hlen := length_le_encPair_right encNat encBits input
    simp only [encBits_apply] at hlen
    exact Nat.mul_le_mul_left (2*c) (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
  · simpa only [encBits_apply] using hsize

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderMany {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderMany da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := fst encI encS
  have hs := snd encI encS
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hs.fst')) hi.fst'
  have hreverse := (listReverse encA).comp hs.fst'
  have hsome := (optionSome encS).comp (hreverse.prod hs.snd')
  have hbody := hguard.ite_decide hsome (const (none : ManyState α))
  exact optionElimWithInput
    (body := fun (p : ℕ × Word) (s : List α × Word) =>
      if s.1.length = p.1 then some (s.1.reverse,s.2) else none)
    (native_decoderManyLoop encA da ha) (const (none : ManyState α)) hbody

lemma native_decoderMap {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (f : α → β) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hf : ComputableTidilyInPolyTime f encA encB) :
    ComputableTidilyInPolyTime (decoderMap f da) encBits (encOption (encPair encB encBits)) := by
  have hp := snd encBits (encPair encA encBits)
  have hbody := (optionSome (encPair encB encBits)).comp ((hf.comp hp.fst').prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (_ : Word) (p : α × Word) => some (f p.1,p.2))
    ha (const (none : Option (β × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decoderMap
  cases da w <;> rfl

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderWith {α β γ : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (encC : γ ↪ Word) (da : Word → Option (β × Word)) (f : α → β → γ)
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encB encBits)))
    (hf : ComputableTidilyInPolyTime (fun p : α × β => f p.1 p.2) (encPair encA encB) encC) :
    ComputableTidilyInPolyTime (decoderWith da f) (encPair encA encBits)
      (encOption (encPair encC encBits)) := by
  have hparse := ha.comp (snd encA encBits)
  have hs := fst (encPair encA encBits) (encPair encB encBits)
  have hp := snd (encPair encA encBits) (encPair encB encBits)
  have hv := hf.comp (hs.fst'.prod hp.fst')
  have hsome := (optionSome (encPair encC encBits)).comp (hv.prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (saved : α × Word) (q : β × Word) => some (f saved.1 q.1,q.2))
    hparse (const (none : Option (γ × Word))) hsome
  apply hh.of_enc_eq
  intro p
  unfold decoderWith
  dsimp only [Function.comp_apply]
  cases da p.2 <;> rfl

lemma native_decoderList {α : Type} (encA : α ↪ Word) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderList da) encBits
      (encOption (encPair (encList encA) encBits)) :=
  native_decoderBind encNat (encList encA) decodeNat _ native_decodeNat (native_decoderMany encA da ha)

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_rawVariable : ComputableTidilyInPolyTime rawVariable encNat encRawGate := by
  exact (const 0).prod ((id' (encIn:=encNat)).prod ((const 0).prod (const false)))

lemma native_rawConstant : ComputableTidilyInPolyTime rawConstant
    (encPair (encPair encBool encNat) encNat) encRawGate := by
  have hi := id' (encIn:=encPair (encPair encBool encNat) encNat)
  exact (const 1).prod (hi.fst'.snd'.prod (hi.snd'.prod hi.fst'.fst'))

lemma native_rawOperation : ComputableTidilyInPolyTime
    (fun p : ℕ × (ℕ × ℕ) => rawOperation p.1 p.2)
    (encPair encNat (encPair encNat encNat)) encRawGate := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact hi.fst'.prod (hi.snd'.fst'.prod (hi.snd'.snd'.prod (const false)))

lemma native_decodeRawConstantBody : ComputableTidilyInPolyTime decodeRawConstantBody
    (encPair encNat encBits) (encOption (encPair encRawGate encBits)) := by
  have hn := fst encNat encBits
  have hw := snd encNat encBits
  have hzero := decide_eq' hn (const 0)
  have hone := decide_eq' hn (const 1)
  have hz := (optionSome (encPair encRawGate encBits)).comp
    ((const (rawConstant ((false,0),1))).prod hw)
  have hr := (native_decoderMap _ _ rawConstant decodeRawRational
    native_decodeRawRational native_rawConstant).comp hw
  exact hzero.ite_decide hz (hone.ite_decide hr (const none))

lemma native_decodeRawConstant : ComputableTidilyInPolyTime decodeRawConstant encBits
    (encOption (encPair encRawGate encBits)) :=
  native_decoderBind encNat encRawGate decodeNat _ native_decodeNat native_decodeRawConstantBody

lemma native_decodeRawGateBody : ComputableTidilyInPolyTime decodeRawGateBody
    (encPair encNat encBits) (encOption (encPair encRawGate encBits)) := by
  have hn := fst encNat encBits
  have hw := snd encNat encBits
  have hzero := decide_eq' hn (const 0)
  have hone := decide_eq' hn (const 1)
  have hsmall := binary_le' hn (const 5)
  have hv := (native_decoderMap encNat encRawGate rawVariable decodeNat
    native_decodeNat native_rawVariable).comp hw
  have hc := native_decodeRawConstant.comp hw
  have hop := native_decoderWith encNat (encPair encNat encNat) encRawGate
    (decoderPair decodeNat decodeNat) rawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_rawOperation
  exact hzero.ite_decide hv (hone.ite_decide hc (hsmall.ite_decide hop (const none)))

lemma native_decodeRawGate : ComputableTidilyInPolyTime decodeRawGate encBits
    (encOption (encPair encRawGate encBits)) :=
  native_decoderBind encNat encRawGate decodeNat _ native_decodeNat native_decodeRawGateBody

lemma native_decodeRawCircuit : ComputableTidilyInPolyTime decodeRawCircuit encBits
    (encOption (encPair encRawCircuit encBits)) :=
  native_decoderPair encNat (encPair (encList encRawGate) (encList encNat)) decodeNat _
    native_decodeNat
    (native_decoderPair (encList encRawGate) (encList encNat) _ _
      (native_decoderList encRawGate decodeRawGate native_decodeRawGate)
      (native_decoderList encNat decodeNat native_decodeNat))

end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decoderManyStep_idle {α : Type} (da : Word → Option (α × Word)) (input : ℕ × Word)
    (acc : List α) (rest : Word) (h : acc.length = input.1) :
    decoderManyStep da input (some (acc,rest)) = some (acc,rest) := by
  simp [decoderManyStep,h]

lemma decoderManyStep_steps {α : Type} (da : Word → Option (α × Word))
    (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length)
    (xs acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]

lemma decoderMany_code {α : Type} (da : Word → Option (α × Word)) (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length) (xs : List α) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs,rest) := by
  let w := xs.flatMap encode ++ rest
  have hxlen : xs.length ≤ w.length := by
    have hh : ∀ ys : List α, ys.length ≤ (ys.flatMap encode).length := by
      intro ys
      induction ys with
      | nil => simp
      | cons a ys ih =>
        have := hpos a
        simp only [List.length_cons,List.flatMap_cons,List.length_append]
        omega
    have := hh xs
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_steps da encode hparse hpos xs [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) xs.reverse rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop]

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decodeRawConstant_empty (rest : Word) :
    decodeRawConstant (encodeList encodeRat [] ++ rest) =
      some (rawConstant ((false,0),1),rest) := by
  simp [decodeRawConstant,decoderBind,encodeList,decodeNat_code,decodeRawConstantBody]

lemma decodeRawConstant_singleton (q : ℚ) (rest : Word) :
    decodeRawConstant (encodeList encodeRat [q] ++ rest) =
      some (rawConstant ((decide (q.num<0),q.num.natAbs),q.den),rest) := by
  simp [decodeRawConstant,decoderBind,encodeList,List.append_assoc,decodeNat_code,
    decodeRawConstantBody,decoderMap,decodeRawRational_encodeRat]

lemma decodeRawGate_code {n : ℕ} (g : ArithmeticGate n)
    (hvalid : match g with | .constant cs => cs.length ≤ 1 | _ => True)
    (rest : Word) :
    decodeRawGate (g.encode ++ rest) = some (g.raw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeRawGateBody,decoderMap]
  | constant cs =>
    have hc : cs=[] ∨ ∃ q, cs=[q] := by
      cases cs with
      | nil => exact Or.inl rfl
      | cons q cs =>
        cases cs with
        | nil => exact Or.inr ⟨q,rfl⟩
        | cons q' cs => simp at hvalid
    rcases hc with rfl | ⟨q,rfl⟩
    · simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
        List.append_assoc,decodeNat_code,decodeRawGateBody,decodeRawConstant_empty]
    · simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
        List.append_assoc,decodeNat_code,decodeRawGateBody,decodeRawConstant_singleton]
  | add a b | sub a b | mul a b | div a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.raw,decodeRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeRawGateBody,decoderWith,decoderPair]

lemma arithmeticGate_encode_pos {n : ℕ} (g : ArithmeticGate n) : 0 < g.encode.length := by
  have h (k : ℕ) : 0 < (encodeNat k).length := by
    simp [encodeNat]
  cases g <;> simp only [ArithmeticGate.encode,List.length_append] <;> have := h 0 <;>
    simp only [encodeNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil] <;> omega

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace APSCounting893.Main

lemma decoderManyStep_mapped_steps {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α)
    (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse.map value ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (value a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse a (by simp)]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(value a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (fun b hb => hparse b (by simp [hb])) (fun b hb => hpos b (by simp [hb])) (value a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]


lemma decoderMany_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs.map value,rest) := by
  let w := xs.flatMap encode ++ rest
  have hh : ∀ (ys : List β), (∀ a ∈ ys, 0 < (encode a).length) →
      ys.length ≤ (ys.flatMap encode).length := by
    intro ys hy
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have hi := ih (fun b hb => hy b (by simp [hb]))
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have hxlen : xs.length ≤ w.length := by
    have := hh xs hpos
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_mapped_steps da encode value xs hparse hpos [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) (xs.reverse.map value) rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse.map value,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop,List.map_reverse]

lemma decoderList_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderList da (encodeList encode xs ++ rest) = some (xs.map value,rest) := by
  simp only [decoderList,decoderBind,encodeList,List.append_assoc,decodeNat_code,Option.elim_some]
  exact decoderMany_mapped_code da encode value xs hparse hpos rest

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace APSCounting893.Main

lemma decodeRawCircuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (hvalid : ValidCircuit .rational C) (rest : Word) :
    decodeRawCircuit (C.encode ++ rest) = some (C.raw,rest) := by
  have hgate : ∀ g ∈ C.gates, ∀ rest, decodeRawGate (g.encode++rest)=some (g.raw,rest) := by
    intro g hg rest
    apply decodeRawGate_code
    have hh := hvalid.1 g hg
    cases g with
    | constant cs => exact hh.1
    | «variable» i | add a b | sub a b | mul a b | div a b => trivial
  have hgs : ∀ rest, decoderList decodeRawGate (encodeList ArithmeticGate.encode C.gates++rest)=
      some (C.gates.map ArithmeticGate.raw,rest) := by
    intro rest
    exact decoderList_mapped_code decodeRawGate ArithmeticGate.encode ArithmeticGate.raw C.gates
      hgate (fun g _ => arithmeticGate_encode_pos g) rest
  have hos : ∀ rest, decoderList decodeNat (encodeList encodeNat C.outputs++rest)=
      some (C.outputs,rest) := by
    intro rest
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ rest => decodeNat_code a rest)
      (fun a _ => by simp [encodeNat]) rest
  unfold decodeRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.raw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates ++ encodeList encodeNat C.outputs ++ rest) rest n (C.gates.map ArithmeticGate.raw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.raw) C.outputs
    · simpa [List.append_assoc] using hgs (encodeList encodeNat C.outputs++rest)
    · exact hos rest

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

lemma native_encodeList {α : Type} (encA : α ↪ Word) (f : α → Word)
    (hf : ComputableTidilyInPolyTime f encA encBits) :
    ComputableTidilyInPolyTime (encodeList f) (encList encA) encBits := by
  have hcount := native_encodeNat.comp (unary_to_binary.comp (length_list encA))
  have hwords := map hf
  have hflat := bitsFlatten hwords
  have hh := bitsAppend hcount hflat
  apply hh.of_enc_eq
  intro xs
  simp only [encodeList,Function.comp_def,List.flatMap_def]

def encodeRawSigned (z : Bool × ℕ) : Word := z.1::encodeNat z.2

lemma native_encodeRawSigned : ComputableTidilyInPolyTime encodeRawSigned
    (encPair encBool encNat) encBits := by
  have hi := id' (encIn:=encPair encBool encNat)
  exact bitsCons hi.fst' (native_encodeNat.comp hi.snd')

def encodeRawAssignment (a : RawAssignment) : Word :=
  encodeList (fun e => encodeNat e.1++encodeRawSigned e.2) a

lemma native_encodeRawAssignment : ComputableTidilyInPolyTime encodeRawAssignment
    encRawAssignment encBits := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  exact native_encodeList _ _ (bitsAppend (native_encodeNat.comp hi.fst')
    (native_encodeRawSigned.comp hi.snd'))

lemma decodeSignedNat_raw_code (z : Bool × ℕ) (rest : Word) :
    decodeSignedNat (encodeRawSigned z++rest)=some (z,rest) := by
  rcases z with ⟨b,a⟩
  simp [decodeSignedNat,encodeRawSigned,decodeNat_code]

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
def rawSignedInteger (r : Bool × ℕ) : ℤ:=if r.1 then -(r.2 : ℤ) else (r.2 : ℤ)
def rawSignedCanonical (r : Bool × ℕ) : Prop:=r.1=true → r.2≠0
def rawRationalCanonical (r : RawRational) : Prop:=
  0<r.2 ∧ Nat.Coprime r.1.2 r.2 ∧ rawSignedCanonical r.1
lemma raw_signed_integer_natAbs (r : Bool × ℕ) : (rawSignedInteger r).natAbs=r.2:=by
  rcases r with ⟨b,a⟩
  cases b <;> simp [rawSignedInteger]
lemma raw_signed_integer_sign (r : Bool × ℕ) (h : rawSignedCanonical r) :
    decide (rawSignedInteger r<0)=r.1 := by
  rcases r with ⟨b,a⟩
  cases b
  · simp [rawSignedInteger]
  · have ha : a≠0:=h rfl
    change decide (-(a : ℤ)<0)=true
    exact decide_eq_true (neg_neg_of_pos (by exact_mod_cast Nat.pos_of_ne_zero ha))
lemma raw_signed_integer_encode (r : Bool × ℕ) (h : rawSignedCanonical r) :
    encodeInt (rawSignedInteger r)=encodeRawSigned r := by
  simp only [encodeInt,encodeRawSigned,raw_signed_integer_natAbs,raw_signed_integer_sign r h]
lemma raw_signed_data_canonical (z : ℤ) : rawSignedCanonical (decide (z<0),z.natAbs) := by
  intro hz
  have hNeg : z<0:=of_decide_eq_true hz
  exact Int.natAbs_ne_zero.mpr hNeg.ne
lemma raw_rational_data_canonical (q : ℚ) :
    rawRationalCanonical ((decide (q.num<0),q.num.natAbs),q.den):=
  ⟨q.den_pos,q.reduced,raw_signed_data_canonical q.num⟩
def canonicalRawRationalValue (r : RawRational) (h : rawRationalCanonical r) : ℚ:=
  Rat.mk' (rawSignedInteger r.1) r.2 h.1.ne' (by rw [raw_signed_integer_natAbs];exact h.2.1)
lemma canonical_raw_rational_value_code (r : RawRational) (h : rawRationalCanonical r) :
    encodeRat (canonicalRawRationalValue r h)=encodeRawSigned r.1++encodeNat r.2 := by
  change encodeInt (rawSignedInteger r.1)++encodeNat r.2=_
  rw [raw_signed_integer_encode r.1 h.2.2]
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev FullRawGate:=ℕ × (ℕ × (ℕ × List RawRational))
def encFullRawRational : RawRational ↪ Word:=encPair (encPair encBool encNat) encNat
def encFullRawGate : FullRawGate ↪ Word:=
  encPair encNat (encPair encNat (encPair encNat (encList encFullRawRational)))
def fullRawVariable (i : ℕ) : FullRawGate:=(0,(i,(0,[])))
def fullRawConstant (cs : List RawRational) : FullRawGate:=(1,(0,(0,cs)))
def fullRawOperation (tag : ℕ) (ab : ℕ × ℕ) : FullRawGate:=(tag,(ab.1,(ab.2,[])))
def fullRawRationalWord (r : RawRational) : Word:=encodeRawSigned r.1++encodeNat r.2
def fullRawGateWord (g : FullRawGate) : Word:=
  encodeNat g.1++if g.1=0 then encodeNat g.2.1 else
    if g.1=1 then encodeList fullRawRationalWord g.2.2.2 else encodeNat g.2.1++encodeNat g.2.2.1
abbrev FullRawCircuit:=ℕ × (List FullRawGate × List ℕ)
def encFullRawCircuit : FullRawCircuit ↪ Word:=
  encPair encNat (encPair (encList encFullRawGate) (encList encNat))
def fullRawCircuitWord (C : FullRawCircuit) : Word:=
  encodeNat C.1++encodeList fullRawGateWord C.2.1++encodeList encodeNat C.2.2
abbrev FullRawSample:=FullRawCircuit × List (Bool × ℕ)
def encFullRawSample : FullRawSample ↪ Word:=encPair encFullRawCircuit (encList (encPair encBool encNat))
def fullRawSampleWord (s : FullRawSample) : Word:=
  fullRawCircuitWord s.1++encodeList encodeRawSigned s.2

def decodeFullRawGateBody (p : ℕ × Word) : Option (FullRawGate × Word):=
  if p.1=0 then decoderMap fullRawVariable decodeNat p.2 else
    if p.1=1 then decoderMap fullRawConstant (decoderList decodeRawRational) p.2 else
      if p.1≤4 then decoderWith (decoderPair decodeNat decodeNat) fullRawOperation p else none
def decodeFullRawGate : Word → Option (FullRawGate × Word):=
  decoderBind decodeNat (fun tag w=>decodeFullRawGateBody (tag,w))
def decodeFullRawCircuit : Word → Option (FullRawCircuit × Word):=
  decoderPair decodeNat (decoderPair (decoderList decodeFullRawGate) (decoderList decodeNat))
def decodeFullRawSample : Word → Option (FullRawSample × Word):=
  decoderPair decodeFullRawCircuit (decoderList decodeSignedNat)
def fullRawSampleData (w : Word) : FullRawSample:=
  ((decodeFullRawSample w).getD (((0,([],[])),[]),[])).1
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_full_raw_rational_word :
    ComputableTidilyInPolyTime fullRawRationalWord encFullRawRational encBits:=by
  have hi:=id' (encIn:=encFullRawRational)
  exact bitsAppend (native_encodeRawSigned.comp hi.fst') (native_encodeNat.comp hi.snd')
lemma native_full_raw_gate_word :
    ComputableTidilyInPolyTime fullRawGateWord encFullRawGate encBits:=by
  have hi:=id' (encIn:=encFullRawGate)
  have hTag:=hi.fst'
  have hA:=native_encodeNat.comp hi.snd'.fst'
  have hB:=native_encodeNat.comp hi.snd'.snd'.fst'
  have hCS:=(native_encodeList encFullRawRational fullRawRationalWord native_full_raw_rational_word).comp hi.snd'.snd'.snd'
  exact bitsAppend (native_encodeNat.comp hTag)
    (ite_decide (decide_eq' hTag (const 0)) hA
      (ite_decide (decide_eq' hTag (const 1)) hCS (bitsAppend hA hB)))
lemma native_full_raw_circuit_word :
    ComputableTidilyInPolyTime fullRawCircuitWord encFullRawCircuit encBits:=by
  have hi:=id' (encIn:=encFullRawCircuit)
  exact bitsAppend (bitsAppend (native_encodeNat.comp hi.fst')
    ((native_encodeList encFullRawGate fullRawGateWord native_full_raw_gate_word).comp hi.snd'.fst'))
    ((native_encodeList encNat encodeNat native_encodeNat).comp hi.snd'.snd')
lemma native_full_raw_sample_word :
    ComputableTidilyInPolyTime fullRawSampleWord encFullRawSample encBits:=by
  have hi:=id' (encIn:=encFullRawSample)
  exact bitsAppend (native_full_raw_circuit_word.comp hi.fst')
    ((native_encodeList (encPair encBool encNat) encodeRawSigned native_encodeRawSigned).comp hi.snd')
lemma native_full_raw_variable :
    ComputableTidilyInPolyTime fullRawVariable encNat encFullRawGate:=
  (const 0).prod ((id' (encIn:=encNat)).prod ((const 0).prod (const ([] : List RawRational))))
lemma native_full_raw_constant :
    ComputableTidilyInPolyTime fullRawConstant (encList encFullRawRational) encFullRawGate:=
  (const 1).prod ((const 0).prod ((const 0).prod (id' (encIn:=encList encFullRawRational))))
lemma native_full_raw_operation :
    ComputableTidilyInPolyTime (fun p : ℕ × (ℕ × ℕ)=>fullRawOperation p.1 p.2)
      (encPair encNat (encPair encNat encNat)) encFullRawGate:=by
  have hi:=id' (encIn:=encPair encNat (encPair encNat encNat))
  exact hi.fst'.prod (hi.snd'.fst'.prod (hi.snd'.snd'.prod (const ([] : List RawRational))))
lemma native_decode_full_raw_gate_body :
    ComputableTidilyInPolyTime decodeFullRawGateBody (encPair encNat encBits)
      (encOption (encPair encFullRawGate encBits)):=by
  have hTag:=fst encNat encBits
  have hw:=snd encNat encBits
  have hVariable:=(native_decoderMap encNat encFullRawGate fullRawVariable decodeNat
    native_decodeNat native_full_raw_variable).comp hw
  have hConstant:=(native_decoderMap (encList encFullRawRational) encFullRawGate fullRawConstant
    (decoderList decodeRawRational)
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    native_full_raw_constant).comp hw
  have hOperation:=native_decoderWith encNat (encPair encNat encNat) encFullRawGate
    (decoderPair decodeNat decodeNat) fullRawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_full_raw_operation
  exact ite_decide (decide_eq' hTag (const 0)) hVariable
    (ite_decide (decide_eq' hTag (const 1)) hConstant
      (ite_decide (binary_le' hTag (const 4)) hOperation (const none)))
lemma native_decode_full_raw_gate :
    ComputableTidilyInPolyTime decodeFullRawGate encBits (encOption (encPair encFullRawGate encBits)):=
  native_decoderBind encNat encFullRawGate decodeNat _ native_decodeNat native_decode_full_raw_gate_body
lemma native_decode_full_raw_circuit :
    ComputableTidilyInPolyTime decodeFullRawCircuit encBits (encOption (encPair encFullRawCircuit encBits)):=
  native_decoderPair encNat _ decodeNat _ native_decodeNat
    (native_decoderPair (encList encFullRawGate) (encList encNat) _ _
      (native_decoderList encFullRawGate decodeFullRawGate native_decode_full_raw_gate)
      (native_decoderList encNat decodeNat native_decodeNat))
lemma native_decode_full_raw_sample :
    ComputableTidilyInPolyTime decodeFullRawSample encBits (encOption (encPair encFullRawSample encBits)):=
  native_decoderPair encFullRawCircuit (encList (encPair encBool encNat)) _ _ native_decode_full_raw_circuit
    (native_decoderList (encPair encBool encNat) decodeSignedNat native_decodeSignedNat)
lemma native_full_raw_sample_data : ComputableTidilyInPolyTime fullRawSampleData encBits encFullRawSample:=
  (optionGetDWithInput native_decode_full_raw_sample (const (((0,([],[])),[]),[]))).fst'
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientPresentationRest (w : Word) : Word :=
  if w.headD false then
    let characteristic := (decodeNat (w.drop 1)).getD (0,[])
    ((decoderList decodeNat characteristic.2).getD ([],[])).2
  else if (w.drop 1).headD false then
    ((decoderList decodeRawRational (w.drop 2)).getD ([],[])).2
  else w.drop 2
lemma native_coefficient_presentation_rest :
    ComputableTidilyInPolyTime coefficientPresentationRest encBits encBits := by
  have hi := id' (encIn:=encBits)
  have hDrop1 := bitsDropWithInput hi (const (1 : ℕ))
  have hDrop2 := bitsDropWithInput hi (const (2 : ℕ))
  have hHead := headD (encA:=encBool) (encL:=encBits) false
  have hCharacteristic := optionGetDWithInput (native_decodeNat.comp hDrop1) (const (0,[]))
  have hNatList := native_decoderList encNat decodeNat native_decodeNat
  have hFinite := (optionGetDWithInput (hNatList.comp hCharacteristic.snd') (const ([],[]))).snd'
  have hRatList := native_decoderList encFullRawRational decodeRawRational native_decodeRawRational
  have hNumber := (optionGetDWithInput (hRatList.comp hDrop2) (const ([],[]))).snd'
  have h := hHead.cond hFinite ((hHead.comp hDrop1).cond hNumber hDrop2)
  exact h
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
def circuitGateReferencesBelow {n : ℕ} (bound : ℕ) : ArithmeticGate n → Prop
  | .add a b | .sub a b | .mul a b | .div a b=>a < bound ∧ b < bound
  | _=>True
def circuitGateNoDivision {n : ℕ} : ArithmeticGate n → Prop
  | .div _ _=>False
  | _=>True
lemma division_free_gate_polynomial_value {n : ℕ} (P : CoefficientPresentation)
    (prior : List (CircuitFunctionField P n)) (g : ArithmeticGate n)
    (hBound : circuitGateReferencesBelow prior.length g) (hNoDiv : circuitGateNoDivision g)
    (hPrior : ∀ v∈prior,∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v) :
    ∃ v,gateValue P prior g=some v ∧ ∃ p : MvPolynomial (Fin n) P.Field,
      algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n) p=v := by
  classical
  cases g with
  | «variable» i => exact ⟨_,rfl,MvPolynomial.X i,rfl⟩
  | constant cs => exact ⟨_,rfl,MvPolynomial.C (P.scalar cs),rfl⟩
  | add a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]+prior[b],?_,pa+pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_add,hpa,hpb]
  | sub a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]-prior[b],?_,pa-pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_sub,hpa,hpb]
  | mul a b =>
    obtain ⟨ha,hb⟩:=hBound
    obtain ⟨pa,hpa⟩:=hPrior _ (List.getElem_mem ha)
    obtain ⟨pb,hpb⟩:=hPrior _ (List.getElem_mem hb)
    refine ⟨prior[a]*prior[b],?_,pa*pb,?_⟩
    · simp [gateValue,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb]
    · rw [map_mul,hpa,hpb]
  | div a b => cases hNoDiv
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
def rationalEncodingData (q : ℚ) : RawRational:=((decide (q.num < 0),q.num.natAbs),q.den)
def ArithmeticGate.fullRaw {n : ℕ} : ArithmeticGate n → FullRawGate
  | .variable i=>fullRawVariable i.val
  | .constant cs=>fullRawConstant (cs.map rationalEncodingData)
  | .add a b=>fullRawOperation 2 (a,b)
  | .sub a b=>fullRawOperation 3 (a,b)
  | .mul a b=>fullRawOperation 4 (a,b)
  | .div a b=>fullRawOperation 5 (a,b)
def ArithmeticCircuit.fullRaw {n : ℕ} (C : ArithmeticCircuit n) : FullRawCircuit:=
  (n,(C.gates.map ArithmeticGate.fullRaw,C.outputs))
lemma full_raw_gate_word_typed {n : ℕ} (g : ArithmeticGate n) :
    fullRawGateWord g.fullRaw=g.encode := by
  cases g <;> simp [ArithmeticGate.fullRaw,fullRawGateWord,fullRawVariable,fullRawConstant,
    fullRawOperation,ArithmeticGate.encode,encodeList,List.flatMap_map,Function.comp_def,
    fullRawRationalWord,rationalEncodingData,encodeRawSigned,encodeRat,encodeInt]
  rename_i cs
  apply congrArg (fun f : ℚ → Word=>cs.flatMap f)
  funext q
  simp [encodeRat,encodeInt]
lemma full_raw_circuit_word_typed {n : ℕ} (C : ArithmeticCircuit n) :
    fullRawCircuitWord C.fullRaw=C.encode := by
  have hFunction : (fun g : ArithmeticGate n=>fullRawGateWord g.fullRaw)=ArithmeticGate.encode:=
    funext full_raw_gate_word_typed
  simp only [fullRawCircuitWord,ArithmeticCircuit.fullRaw,ArithmeticCircuit.encode,encodeList,
    List.length_map,List.flatMap_map,hFunction]
lemma decode_full_raw_gate_code {n : ℕ} (g : ArithmeticGate n) (hNoDiv : circuitGateNoDivision g)
    (rest : Word) :
    decodeFullRawGate (g.encode++rest)=some (g.fullRaw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderMap]
  | constant cs =>
    have hParsed : decoderList decodeRawRational (encodeList encodeRat cs++rest)=
        some (cs.map rationalEncodingData,rest) := by
      apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData cs
      · intro q hq tail
        exact decodeRawRational_encodeRat q tail
      · intro q hq
        simp only [encodeRat,encodeInt,List.length_append,List.length_cons]
        omega
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderMap,hParsed]
  | add a b | sub a b | mul a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeFullRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeFullRawGateBody,decoderWith,decoderPair]
  | div a b => cases hNoDiv
lemma decode_full_raw_circuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (hNoDiv : ∀ g∈C.gates,circuitGateNoDivision g) (rest : Word) :
    decodeFullRawCircuit (C.encode++rest)=some (C.fullRaw,rest) := by
  have hGates : ∀ tail,decoderList decodeFullRawGate
      (encodeList ArithmeticGate.encode C.gates++tail)=some (C.gates.map ArithmeticGate.fullRaw,tail):=by
    intro tail
    exact decoderList_mapped_code decodeFullRawGate ArithmeticGate.encode ArithmeticGate.fullRaw C.gates
      (fun g hg tail=>decode_full_raw_gate_code g (hNoDiv g hg) tail)
      (fun g _=>arithmeticGate_encode_pos g) tail
  have hOutputs : ∀ tail,decoderList decodeNat (encodeList encodeNat C.outputs++tail)=some (C.outputs,tail):=by
    intro tail
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ tail=>decodeNat_code a tail) (fun a _=>by simp [encodeNat]) tail
  unfold decodeFullRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.fullRaw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates++encodeList encodeNat C.outputs++rest) rest n
    (C.gates.map ArithmeticGate.fullRaw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeFullRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.fullRaw) C.outputs
    · simpa [List.append_assoc] using hGates (encodeList encodeNat C.outputs++rest)
    · exact hOutputs rest
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma decode_nat_list_code (xs : List ℕ) (rest : Word) :
    decoderList decodeNat (encodeList encodeNat xs++rest)=some (xs,rest) := by
  have h := decoderList_mapped_code decodeNat encodeNat id xs
    (fun a _ tail => decodeNat_code a tail) (fun a _ => by simp [encodeNat]) rest
  simpa only [List.map_id] using h
lemma decode_full_rational_list_code (xs : List ℚ) (rest : Word) :
    decoderList decodeRawRational (encodeList encodeRat xs++rest)=
      some (xs.map rationalEncodingData,rest) := by
  apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData xs
  · intro q _ tail
    exact decodeRawRational_encodeRat q tail
  · intro q _
    have hn : 0 < (encodeNat q.den).length := by simp [encodeNat]
    simp only [encodeRat,List.length_append]
    omega
lemma coefficient_presentation_rest_code (P : CoefficientPresentation) (rest : Word) :
    coefficientPresentationRest (P.encode++rest)=rest := by
  cases P with
  | rational =>
    simp [CoefficientPresentation.encode,coefficientPresentationRest]
  | number f hf =>
    simp only [CoefficientPresentation.encode,coefficientPresentationRest,List.cons_append,
      List.nil_append,List.headD_cons,Bool.false_eq_true,if_false,List.drop_succ_cons,
      List.drop_zero,if_true,List.append_assoc]
    rw [decode_full_rational_list_code]
    rfl
  | finite p hp f hf =>
    simp only [CoefficientPresentation.encode,coefficientPresentationRest,List.cons_append,
      List.nil_append,List.headD_cons,if_true,List.drop_succ_cons,List.drop_zero,List.append_assoc]
    rw [decodeNat_code,Option.getD_some,decode_nat_list_code]
    rfl
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
abbrev RawSparseTerm := List RawRational × List ℕ
abbrev RawSparseSystem := List (List RawSparseTerm)
def encRawSparseTerm : RawSparseTerm ↪ Word :=
  encPair (encList encFullRawRational) (encList encNat)
def encRawSparseSystem : RawSparseSystem ↪ Word := encList (encList encRawSparseTerm)
def decodeRawSparseTerm : Word → Option (RawSparseTerm × Word) :=
  decoderPair (decoderList decodeRawRational) (decoderList decodeNat)
def decodeRawSparseSystem : Word → Option ((ℕ × RawSparseSystem) × Word) :=
  decoderPair decodeNat (decoderList (decoderList decodeRawSparseTerm))
lemma native_decode_raw_sparse_term :
    ComputableTidilyInPolyTime decodeRawSparseTerm encBits
      (encOption (encPair encRawSparseTerm encBits)) :=
  native_decoderPair (encList encFullRawRational) (encList encNat) _ _
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    (native_decoderList encNat decodeNat native_decodeNat)
lemma native_decode_raw_sparse_system :
    ComputableTidilyInPolyTime decodeRawSparseSystem encBits
      (encOption (encPair (encPair encNat encRawSparseSystem) encBits)) :=
  native_decoderPair encNat encRawSparseSystem _ _ native_decodeNat
    (native_decoderList (encList encRawSparseTerm) _
      (native_decoderList encRawSparseTerm decodeRawSparseTerm native_decode_raw_sparse_term))
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
def sparseTermWord {n : ℕ} (t : SparseTerm n) : Word :=
  encodeList encodeRat t.coefficient++encodeList encodeNat (List.ofFn t.exponent)
def rawSparseTermOfTyped {n : ℕ} (t : SparseTerm n) : RawSparseTerm :=
  (t.coefficient.map rationalEncodingData,List.ofFn t.exponent)
def rawSparseSystemOfTyped {n : ℕ} (S : SparseSystem n) : RawSparseSystem :=
  S.map (List.map rawSparseTermOfTyped)
lemma encode_list_length_pos {α : Type} (f : α → Word) (xs : List α) :
    0 < (encodeList f xs).length := by
  have h : 0 < (encodeNat xs.length).length := by simp [encodeNat]
  simp only [encodeList,List.length_append]
  omega
lemma decode_raw_sparse_term_code {n : ℕ} (t : SparseTerm n) (rest : Word) :
    decodeRawSparseTerm (sparseTermWord t++rest)=some (rawSparseTermOfTyped t,rest) := by
  simp only [decodeRawSparseTerm,sparseTermWord,decoderPair,decoderBind,List.append_assoc,
    decode_full_rational_list_code,Option.elim_some,decode_nat_list_code]
  rfl
lemma decode_raw_sparse_output_code {n : ℕ} (terms : List (SparseTerm n)) (rest : Word) :
    decoderList decodeRawSparseTerm (encodeList sparseTermWord terms++rest)=
      some (terms.map rawSparseTermOfTyped,rest) := by
  apply decoderList_mapped_code decodeRawSparseTerm sparseTermWord rawSparseTermOfTyped terms
  · intro t _ tail
    exact decode_raw_sparse_term_code t tail
  · intro t _
    have h := encode_list_length_pos encodeRat t.coefficient
    simp only [sparseTermWord,List.length_append]
    omega
lemma decode_raw_sparse_system_code {n : ℕ} (S : SparseSystem n) (rest : Word) :
    decodeRawSparseSystem (encodeSparse S++rest)=some ((n,rawSparseSystemOfTyped S),rest) := by
  have hAll : decoderList (decoderList decodeRawSparseTerm)
      (encodeList (encodeList sparseTermWord) S++rest)=some (rawSparseSystemOfTyped S,rest) := by
    apply decoderList_mapped_code _ (encodeList sparseTermWord) (List.map rawSparseTermOfTyped) S
    · intro terms _ tail
      exact decode_raw_sparse_output_code terms tail
    · intro terms _
      exact encode_list_length_pos _ _
  change decoderPair decodeNat (decoderList (decoderList decodeRawSparseTerm))
    ((encodeNat n++encodeList (encodeList sparseTermWord) S)++rest)=_
  simp only [decoderPair,decoderBind,List.append_assoc,decodeNat_code,Option.elim_some]
  rw [hAll]
  rfl
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev NatMatrixData := List (List ℕ)
def encNatMatrixData : NatMatrixData ↪ Word := encList (encList encNat)
def decodeNatMatrixData : Word → Option (NatMatrixData × Word) :=
  decoderList (decoderList decodeNat)
def rawReductionChoice (w : Word) : ℕ × NatMatrixData :=
  ((decoderPair decodeNat decodeNatMatrixData w).getD ((0,[]),[])).1
def rawProjectionChoice (w : Word) : NatMatrixData :=
  ((decodeNatMatrixData w).getD ([],[])).1
lemma native_decode_nat_matrix_data :
    ComputableTidilyInPolyTime decodeNatMatrixData encBits
      (encOption (encPair encNatMatrixData encBits)) :=
  native_decoderList (encList encNat) (decoderList decodeNat)
    (native_decoderList encNat decodeNat native_decodeNat)
lemma native_raw_reduction_choice :
    ComputableTidilyInPolyTime rawReductionChoice encBits (encPair encNat encNatMatrixData) :=
  (optionGetDWithInput (native_decoderPair encNat encNatMatrixData decodeNat decodeNatMatrixData
    native_decodeNat native_decode_nat_matrix_data) (const (((0,[]),[]) : (ℕ × NatMatrixData) × Word))).fst'
lemma native_raw_projection_choice :
    ComputableTidilyInPolyTime rawProjectionChoice encBits encNatMatrixData :=
  (optionGetDWithInput native_decode_nat_matrix_data (const (([],[]) : NatMatrixData × Word))).fst'
lemma decode_nat_matrix_data_code (xs : NatMatrixData) (rest : Word) :
    decodeNatMatrixData (encodeList (encodeList encodeNat) xs++rest)=some (xs,rest) := by
  have h := decoderList_mapped_code (decoderList decodeNat) (encodeList encodeNat) id xs
    (fun row _ tail => decode_nat_list_code row tail)
    (fun row _ => encode_list_length_pos encodeNat row) rest
  simpa only [decodeNatMatrixData,List.map_id] using h
lemma raw_reduction_choice_code (r : ℕ) (xs : NatMatrixData) (rest : Word) :
    rawReductionChoice (encodeNat r++encodeList (encodeList encodeNat) xs++rest)=(r,xs) := by
  have hDecode : decoderPair decodeNat decodeNatMatrixData
      (encodeNat r++encodeList (encodeList encodeNat) xs++rest)=some ((r,xs),rest) := by
    apply decoderPair_success decodeNat decodeNatMatrixData _
      (encodeList (encodeList encodeNat) xs++rest) rest r xs
    · simp only [List.append_assoc,decodeNat_code]
    · exact decode_nat_matrix_data_code xs rest
  rw [rawReductionChoice,hDecode]
  rfl
lemma raw_projection_choice_code (xs : NatMatrixData) (rest : Word) :
    rawProjectionChoice (encodeList (encodeList encodeNat) xs++rest)=xs := by
  rw [rawProjectionChoice,decode_nat_matrix_data_code]
  rfl
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rawAffineBasis (r i : ℕ) : List ℕ :=
  (List.range r).map (fun j => if j=i then 1 else 0)
def rawAffineLinearTerm (r : ℕ) (p : RawRational × ℕ) : RawSparseTerm :=
  ([p.1],rawAffineBasis r p.2)
def rawAffineRow (r : ℕ) (cs : List RawRational) : List RawSparseTerm :=
  ([cs.headD ((false,0),1)],List.replicate r 0)::
    cs.tail.zipIdx.map (rawAffineLinearTerm r)
def rawAffineSparseSystem (x : ℕ × List (List RawRational)) : RawSparseSystem :=
  x.2.map (rawAffineRow x.1)
def encRawAffineSparseInput : (ℕ × List (List RawRational)) ↪ Word :=
  encPair encUnary (encList (encList encFullRawRational))
def rawSparseTermWord (t : RawSparseTerm) : Word :=
  encodeList fullRawRationalWord t.1++encodeList encodeNat t.2
def rawAffineSparseWord (x : ℕ × List (List RawRational)) : Word :=
  encodeNat x.1++encodeList (encodeList rawSparseTermWord) (rawAffineSparseSystem x)
lemma native_raw_affine_basis :
    ComputableTidilyInPolyTime (fun x : ℕ × ℕ => rawAffineBasis x.1 x.2)
      (encPair encUnary encUnary) (encList encNat) := by
  have hi := id' (encIn := encPair encUnary encUnary)
  have hTest : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => if p.2=p.1 then 1 else 0)
      (encPair encUnary encUnary) encNat :=
    ite_decide (decide_eq' (snd encUnary encUnary) (fst encUnary encUnary)) (const 1) (const 0)
  exact mapWith hTest hi.snd' (range.comp hi.fst')
lemma native_raw_affine_linear_term :
    ComputableTidilyInPolyTime (fun x : ℕ × (RawRational × ℕ) => rawAffineLinearTerm x.1 x.2)
      (encPair encUnary (encPair encFullRawRational encUnary)) encRawSparseTerm := by
  have hi := id' (encIn := encPair encUnary (encPair encFullRawRational encUnary))
  exact (cons' hi.snd'.fst' (const [])).prod
    (native_raw_affine_basis.comp (hi.fst'.prod hi.snd'.snd'))
lemma native_raw_affine_row :
    ComputableTidilyInPolyTime (fun x : ℕ × List RawRational => rawAffineRow x.1 x.2)
      (encPair encUnary (encList encFullRawRational)) (encList encRawSparseTerm) := by
  have hi := id' (encIn := encPair encUnary (encList encFullRawRational))
  have hHead := (headD (encA := encFullRawRational) (encL := encList encFullRawRational)
    (((false,0),1) : RawRational)).comp hi.snd'
  have hTail := (tail (encA := encFullRawRational) (encL := encList encFullRawRational)).comp hi.snd'
  have hZip := (zipIdx encFullRawRational).comp hTail
  have hTerms := mapWith native_raw_affine_linear_term hi.fst' hZip
  have hZeros := replicate hi.fst' (const (encMid := encNat) (0 : ℕ))
  exact cons' ((cons' hHead (const [])).prod hZeros) hTerms
lemma native_raw_affine_sparse_system :
    ComputableTidilyInPolyTime rawAffineSparseSystem encRawAffineSparseInput encRawSparseSystem := by
  have hi := id' (encIn := encRawAffineSparseInput)
  exact mapWith native_raw_affine_row hi.fst' hi.snd'
lemma native_raw_sparse_term_word :
    ComputableTidilyInPolyTime rawSparseTermWord encRawSparseTerm encBits := by
  have hi := id' (encIn := encRawSparseTerm)
  exact bitsAppend
    ((native_encodeList encFullRawRational fullRawRationalWord native_full_raw_rational_word).comp hi.fst')
    ((native_encodeList encNat encodeNat native_encodeNat).comp hi.snd')
lemma native_raw_affine_sparse_word :
    ComputableTidilyInPolyTime rawAffineSparseWord encRawAffineSparseInput encBits := by
  have hArity := unary_to_binary.comp (fst encUnary (encList (encList encFullRawRational)))
  have hRows := native_encodeList encRawSparseTerm rawSparseTermWord native_raw_sparse_term_word
  have hSystem := native_encodeList (encList encRawSparseTerm) (encodeList rawSparseTermWord) hRows
  exact bitsAppend (native_encodeNat.comp hArity) (hSystem.comp native_raw_affine_sparse_system)
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def natMatrixShape (x : NatMatrixData × (ℕ × ℕ)) : Bool :=
  decide (x.1.length=x.2.1) && x.1.all (fun row => decide (row.length=x.2.2))
def natMatrixBound (x : NatMatrixData × ℕ) : Bool :=
  x.1.all (fun row => row.all (fun a => decide (a≤x.2)))
def natMatrixEntry (rows : NatMatrixData) (i j : ℕ) : ℕ :=
  ((rows[i]?).getD [])[j]?.getD 0
def natRawRational (a : ℕ) : RawRational := ((false,a),1)
lemma native_nat_matrix_shape :
    ComputableTidilyInPolyTime natMatrixShape (encPair encNatMatrixData (encPair encNat encNat)) encBool := by
  have hi := id' (encIn := encPair encNatMatrixData (encPair encNat encNat))
  have hRows := unary_to_binary.comp ((length_list (encList encNat)).comp hi.fst')
  have hr := id' (encIn := encPair encNat (encList encNat))
  have hCols := decide_eq' (unary_to_binary.comp ((length_list encNat).comp hr.snd')) hr.fst'
  exact bool_and' (decide_eq' hRows hi.snd'.fst') (allWith hCols hi.snd'.snd' hi.fst')
lemma native_nat_matrix_bound :
    ComputableTidilyInPolyTime natMatrixBound (encPair encNatMatrixData encNat) encBool := by
  have hi := id' (encIn := encPair encNatMatrixData encNat)
  have hr := id' (encIn := encPair encNat (encList encNat))
  have hEntry := binary_le' (snd encNat encNat) (fst encNat encNat)
  have hRow := allWith hEntry hr.fst' hr.snd'
  exact allWith hRow hi.snd' hi.fst'
lemma nat_matrix_shape_iff (rows : NatMatrixData) (n k : ℕ) :
    natMatrixShape (rows,(n,k))=true ↔ rows.length=n ∧ ∀ row∈rows,row.length=k := by
  simp [natMatrixShape]
lemma nat_matrix_bound_iff (rows : NatMatrixData) (B : ℕ) :
    natMatrixBound (rows,B)=true ↔ ∀ row∈rows,∀ a∈row,a≤B := by
  simp [natMatrixBound]
lemma list_eq_of_fn_getD {α : Type} (xs : List α) (n : ℕ) (d : α) (h : xs.length=n) :
    xs=List.ofFn (fun i : Fin n => xs[i.val]?.getD d) := by
  subst n
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [List.getElem?_eq_getElem hi]
lemma nat_matrix_reconstruction (rows : NatMatrixData) (n k : ℕ)
    (hRows : rows.length=n) (hCols : ∀ row∈rows,row.length=k) :
    rows=List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin k => natMatrixEntry rows i.val j.val)) := by
  calc
    rows=List.ofFn (fun i : Fin n => rows[i.val]?.getD []) := list_eq_of_fn_getD rows n [] hRows
    _=_ := by
      apply congrArg List.ofFn
      funext i
      have hi : i.val < rows.length := by rw [hRows];exact i.isLt
      have hLen : (rows[i.val]?.getD []).length=k := by
        rw [List.getElem?_eq_getElem hi]
        exact hCols rows[i.val] (List.getElem_mem hi)
      exact list_eq_of_fn_getD _ k 0 hLen
lemma native_nat_raw_rational :
    ComputableTidilyInPolyTime natRawRational encNat encFullRawRational :=
  ((const false).prod (id' (encIn := encNat))).prod (const 1)
lemma nat_raw_rational_typed (a : ℕ) :
    natRawRational a=rationalEncodingData (a : ℚ) := by
  have h : ¬ ((a : ℤ)<0) := by omega
  simp [natRawRational,rationalEncodingData,h]
lemma native_nat_matrix_raw :
    ComputableTidilyInPolyTime (fun rows : NatMatrixData => rows.map (List.map natRawRational))
      encNatMatrixData (encList (encList encFullRawRational)) :=
  map (map native_nat_raw_rational)
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
lemma zip_idx_of_fn {α : Type} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).zipIdx=List.ofFn (fun i : Fin n => (f i,i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp
lemma raw_affine_basis_typed {r : ℕ} (i : Fin r) :
    rawAffineBasis r i.val=List.ofFn (fun k : Fin r => if k=i then 1 else 0) := by
  apply List.ext_getElem
  · simp [rawAffineBasis]
  · intro k hk hk'
    simp [rawAffineBasis,Fin.ext_iff]
lemma raw_affine_linear_term_typed {r : ℕ} (a : ℚ) (i : Fin r) :
    rawAffineLinearTerm r (rationalEncodingData a,i.val)=
      rawSparseTermOfTyped
        ({coefficient := [a],exponent := fun k : Fin r => if k=i then 1 else 0} : SparseTerm r) := by
  simp only [rawAffineLinearTerm,rawSparseTermOfTyped,List.map_cons,List.map_nil,
    raw_affine_basis_typed]
lemma raw_affine_row_typed {r : ℕ} (a : Fin r → ℚ) (b : ℚ) :
    rawAffineRow r (rationalEncodingData b::List.ofFn (fun i => rationalEncodingData (a i)))=
      (({coefficient := [b],exponent := fun _ => 0} : SparseTerm r)::
        List.ofFn (fun i : Fin r =>
          ({coefficient := [a i],exponent := fun k => if k=i then 1 else 0} : SparseTerm r))).map
            rawSparseTermOfTyped := by
  simp only [rawAffineRow,List.headD_cons,List.tail_cons,zip_idx_of_fn,List.map_cons,
    List.map_ofFn,Function.comp_def,raw_affine_linear_term_typed,rawSparseTermOfTyped,
    List.map_nil,List.ofFn_const]
lemma raw_affine_sparse_system_typed {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    rawAffineSparseSystem (n,List.ofFn (fun j : Fin m =>
      rationalEncodingData (b j)::List.ofFn (fun i : Fin n => rationalEncodingData (a (j,i)))))=
      rawSparseSystemOfTyped (rationalAffineSparse a b) := by
  simp only [rawAffineSparseSystem,rawSparseSystemOfTyped,rationalAffineSparse,List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  exact raw_affine_row_typed (fun i => a (j,i)) (b j)
lemma full_raw_rational_word_typed (q : ℚ) :
    fullRawRationalWord (rationalEncodingData q)=encodeRat q := by
  simp [fullRawRationalWord,rationalEncodingData,encodeRawSigned,encodeRat,encodeInt]
lemma raw_sparse_term_word_typed {n : ℕ} (t : SparseTerm n) :
    rawSparseTermWord (rawSparseTermOfTyped t)=sparseTermWord t := by
  simp only [rawSparseTermWord,rawSparseTermOfTyped,sparseTermWord,encodeList,
    List.length_map,List.flatMap_map,Function.comp_def,full_raw_rational_word_typed]
lemma raw_affine_sparse_word_typed {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    rawAffineSparseWord (n,List.ofFn (fun j : Fin m =>
      rationalEncodingData (b j)::List.ofFn (fun i : Fin n => rationalEncodingData (a (j,i)))))=
      encodeSparse (rationalAffineSparse a b) := by
  unfold rawAffineSparseWord
  rw [raw_affine_sparse_system_typed]
  simp only [encodeSparse,rawSparseSystemOfTyped,encodeList,List.length_map,
    List.flatMap_map,Function.comp_def,raw_sparse_term_word_typed]
  rfl
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rationalAffineRawData {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    ℕ × List (List RawRational) :=
  (n,List.ofFn (fun j : Fin m =>
    rationalEncodingData (b j)::List.ofFn (fun i : Fin n => rationalEncodingData (a (j,i)))))
lemma native_rational_affine_circuit_queries :
    ∃ input output : Word × (ℕ × List (List RawRational)) → Word,
      ComputableTidilyInPolyTime input (encPair encBits encRawAffineSparseInput) encBits ∧
      ComputableTidilyInPolyTime output (encPair encBits encRawAffineSparseInput) encBits ∧
      (∀ (n r : ℕ) (C : ArithmeticCircuit n) (a : Fin n × Fin r → ℚ) (b : Fin n → ℚ),
        input (C.encode,rationalAffineRawData a b)=(rationalAffineInputCircuit C a b).encode) ∧
      (∀ (n q : ℕ) (C : ArithmeticCircuit n) (a : Fin q × Fin C.outputs.length → ℚ),
        output (C.encode,rationalAffineRawData a (fun _ => 0))=(rationalLinearOutputCircuit C a).encode) := by
  obtain ⟨sparse,hSparse,hSparseCode⟩ := uniform_sparse_circuit_encoding
  obtain ⟨compose,hCompose,hComposeCode⟩ := uniform_circuit_composition_encoding
  let tag : Word → Word := fun w => [false,false,false]++w
  let compiled : (ℕ × List (List RawRational)) → Word :=
    fun x => sparse ([true,false,false]++rawAffineSparseWord x)
  let input : Word × (ℕ × List (List RawRational)) → Word :=
    fun x => (compose (pairWord (tag x.1) (compiled x.2))).drop 3
  let output : Word × (ℕ × List (List RawRational)) → Word :=
    fun x => (compose (pairWord (compiled x.2) (tag x.1))).drop 3
  have hi := id' (encIn := encPair encBits encRawAffineSparseInput)
  have hTag := bitsAppend (const [false,false,false]) hi.fst'
  have hCompiled := hSparse.comp
    (bitsAppend (const [true,false,false]) (native_raw_affine_sparse_word.comp hi.snd'))
  have hInPair := bitsAppend ((bitsFrame encBits).comp hTag) hCompiled
  have hOutPair := bitsAppend ((bitsFrame encBits).comp hCompiled) hTag
  have hInput : ComputableTidilyInPolyTime input (encPair encBits encRawAffineSparseInput) encBits :=
    bitsDropWithInput (hCompose.comp hInPair) (const (3 : ℕ))
  have hOutput : ComputableTidilyInPolyTime output (encPair encBits encRawAffineSparseInput) encBits :=
    bitsDropWithInput (hCompose.comp hOutPair) (const (3 : ℕ))
  have hSparseRat (n : ℕ) (S : SparseSystem n) :
      sparse ([true,false,false]++encodeSparse S)=
        [false,false,false]++(sparseToArithmeticCircuit S).encode := by
    simpa only [CoefficientPresentation.encode,List.cons_append,List.nil_append] using
      hSparseCode .rational n S
  have hComposeRat (n r : ℕ) (C : ArithmeticCircuit n) (B : ArithmeticCircuit r) :
      compose (pairWord ([false,false,false]++C.encode) ([false,false,false]++B.encode))=
        [false,false,false]++(composeCircuit C B).encode := by
    simpa only [CoefficientPresentation.encode,List.cons_append,List.nil_append] using
      hComposeCode .rational n r C B
  refine ⟨input,output,hInput,hOutput,?_,?_⟩
  · intro n r C a b
    dsimp only [input,tag,compiled,rationalAffineRawData]
    rw [raw_affine_sparse_word_typed,hSparseRat,hComposeRat]
    simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    rfl
  · intro n q C a
    dsimp only [output,tag,compiled,rationalAffineRawData]
    rw [raw_affine_sparse_word_typed,hSparseRat,hComposeRat]
    simp only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
    rfl
end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
def natAffineRows {n m : ℕ} (a : Fin m × Fin n → ℕ) (b : Fin m → ℕ) : NatMatrixData :=
  List.ofFn (fun i : Fin m => b i::List.ofFn (fun j : Fin n => a (i,j)))
def natLinearRows {n m : ℕ} (a : Fin m × Fin n → ℕ) : NatMatrixData :=
  List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin n => a (i,j)))
lemma nat_affine_rows_raw {n m : ℕ} (a : Fin m × Fin n → ℕ) (b : Fin m → ℕ) :
    (natAffineRows a b).map (List.map natRawRational)=
      (rationalAffineRawData (fun x => (a x : ℚ)) (fun i => (b i : ℚ))).2 := by
  simp only [natAffineRows,rationalAffineRawData,List.map_ofFn,List.map_cons,
    Function.comp_def,nat_raw_rational_typed]
lemma nat_linear_rows_raw {n m : ℕ} (a : Fin m × Fin n → ℕ) :
    (natLinearRows a).map (fun row => natRawRational 0::row.map natRawRational)=
      (rationalAffineRawData (fun x => (a x : ℚ)) (fun _ => 0)).2 := by
  simp only [natLinearRows,rationalAffineRawData,List.map_ofFn,Function.comp_def,nat_raw_rational_typed,
    Nat.cast_zero]
lemma list_of_fn_cast {α : Type} {n m : ℕ} (h : n=m) (f : Fin m → α) :
    List.ofFn (fun i : Fin n => f (Fin.cast h i))=List.ofFn f := by
  subst m
  rfl
end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
namespace APSCounting893.Main
def decodeAllRawGateBody (p : ℕ × Word) : Option (FullRawGate × Word):=
  if p.1=0 then decoderMap fullRawVariable decodeNat p.2 else
    if p.1=1 then decoderMap fullRawConstant (decoderList decodeRawRational) p.2 else
      if p.1≤5 then decoderWith (decoderPair decodeNat decodeNat) fullRawOperation p else none
def decodeAllRawGate : Word → Option (FullRawGate × Word):=
  decoderBind decodeNat (fun tag w=>decodeAllRawGateBody (tag,w))
def decodeAllRawCircuit : Word → Option (FullRawCircuit × Word):=
  decoderPair decodeNat (decoderPair (decoderList decodeAllRawGate) (decoderList decodeNat))
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_decode_all_raw_gate_body :
    ComputableTidilyInPolyTime decodeAllRawGateBody (encPair encNat encBits)
      (encOption (encPair encFullRawGate encBits)):=by
  have hTag:=fst encNat encBits
  have hw:=snd encNat encBits
  have hVariable:=(native_decoderMap encNat encFullRawGate fullRawVariable decodeNat
    native_decodeNat native_full_raw_variable).comp hw
  have hConstant:=(native_decoderMap (encList encFullRawRational) encFullRawGate fullRawConstant
    (decoderList decodeRawRational)
    (native_decoderList encFullRawRational decodeRawRational native_decodeRawRational)
    native_full_raw_constant).comp hw
  have hOperation:=native_decoderWith encNat (encPair encNat encNat) encFullRawGate
    (decoderPair decodeNat decodeNat) fullRawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_full_raw_operation
  exact ite_decide (decide_eq' hTag (const 0)) hVariable
    (ite_decide (decide_eq' hTag (const 1)) hConstant
      (ite_decide (binary_le' hTag (const 5)) hOperation (const none)))
lemma native_decode_all_raw_gate :
    ComputableTidilyInPolyTime decodeAllRawGate encBits (encOption (encPair encFullRawGate encBits)):=
  native_decoderBind encNat encFullRawGate decodeNat _ native_decodeNat native_decode_all_raw_gate_body
lemma native_decode_all_raw_circuit :
    ComputableTidilyInPolyTime decodeAllRawCircuit encBits (encOption (encPair encFullRawCircuit encBits)):=
  native_decoderPair encNat _ decodeNat _ native_decodeNat
    (native_decoderPair (encList encFullRawGate) (encList encNat) _ _
      (native_decoderList encFullRawGate decodeAllRawGate native_decode_all_raw_gate)
      (native_decoderList encNat decodeNat native_decodeNat))
end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
namespace APSCounting893.Main
lemma decode_all_raw_gate_code {n : ℕ} (g : ArithmeticGate n)
    (rest : Word) :
    decodeAllRawGate (g.encode++rest)=some (g.fullRaw,rest) := by
  cases g with
  | «variable» i =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeAllRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeAllRawGateBody,decoderMap]
  | constant cs =>
    have hParsed : decoderList decodeRawRational (encodeList encodeRat cs++rest)=
        some (cs.map rationalEncodingData,rest) := by
      apply decoderList_mapped_code decodeRawRational encodeRat rationalEncodingData cs
      · intro q hq tail
        exact decodeRawRational_encodeRat q tail
      · intro q hq
        simp only [encodeRat,encodeInt,List.length_append,List.length_cons]
        omega
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeAllRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeAllRawGateBody,decoderMap,hParsed]
  | add a b | sub a b | mul a b | div a b =>
    simp [ArithmeticGate.encode,ArithmeticGate.fullRaw,decodeAllRawGate,decoderBind,
      List.append_assoc,decodeNat_code,decodeAllRawGateBody,decoderWith,decoderPair]
lemma decode_all_raw_circuit_code {n : ℕ} (C : ArithmeticCircuit n)
    (rest : Word) :
    decodeAllRawCircuit (C.encode++rest)=some (C.fullRaw,rest) := by
  have hGates : ∀ tail,decoderList decodeAllRawGate
      (encodeList ArithmeticGate.encode C.gates++tail)=some (C.gates.map ArithmeticGate.fullRaw,tail):=by
    intro tail
    exact decoderList_mapped_code decodeAllRawGate ArithmeticGate.encode ArithmeticGate.fullRaw C.gates
      (fun g hg tail=>decode_all_raw_gate_code g tail)
      (fun g _=>arithmeticGate_encode_pos g) tail
  have hOutputs : ∀ tail,decoderList decodeNat (encodeList encodeNat C.outputs++tail)=some (C.outputs,tail):=by
    intro tail
    simpa using decoderList_mapped_code decodeNat encodeNat id C.outputs
      (fun a _ tail=>decodeNat_code a tail) (fun a _=>by simp [encodeNat]) tail
  unfold decodeAllRawCircuit ArithmeticCircuit.encode ArithmeticCircuit.fullRaw
  apply decoderPair_success decodeNat _ _
    (encodeList ArithmeticGate.encode C.gates++encodeList encodeNat C.outputs++rest) rest n
    (C.gates.map ArithmeticGate.fullRaw,C.outputs)
  · simp [List.append_assoc,decodeNat_code]
  · apply decoderPair_success (decoderList decodeAllRawGate) (decoderList decodeNat) _
      (encodeList encodeNat C.outputs++rest) rest
      (C.gates.map ArithmeticGate.fullRaw) C.outputs
    · simpa [List.append_assoc] using hGates (encodeList encodeNat C.outputs++rest)
    · exact hOutputs rest
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).sum
lemma native_bounded_sum_range :
    ComputableTidilyInPolyTime List.range encUnary (encList encNat) := by
  have h:=(map unary_to_binary).comp range
  apply h.of_enc_eq
  intro n
  congr 1
  exact (List.map_id (List.range n)).symm
lemma native_boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinarySum n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact binary_sum.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma boundedBinarySum_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinarySum n term x=∑ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinarySum
  rw [min_eq_left hn]
  have h (m : ℕ) : ((List.range m).map (fun i=>term (x,i))).sum=
      ∑ i∈Finset.range m,term (x,i) := by
    induction m with
    | zero=>simp
    | succ m hm=>
      simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
        List.sum_nil,add_zero,Finset.sum_range_succ,hm]
  rw [h]
  exact (Fin.sum_univ_eq_sum_range (fun i=>term (x,i)) (n x)).symm
end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedKroneckerPower (q : Word × (ℕ × ℕ)) : ℕ := q.2.1^(min q.2.2 q.1.length)
lemma native_boundedKroneckerPower :
    ComputableTidilyInPolyTime boundedKroneckerPower (encPair encBits (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  have hlen := length_bits.comp hi.fst'
  have hindex := hi.snd'.snd'
  have hlength := unary_to_binary.comp hlen
  have hclamp := ite_decide (binary_le' hindex hlength) hindex hlength
  have hclamp' : ComputableTidilyInPolyTime (fun q : Word × (ℕ × ℕ)=>min q.2.2 q.1.length)
      (encPair encBits (encPair encNat encNat)) encNat := by
    apply hclamp.of_enc_eq
    intro q
    by_cases hq : q.2.2≤q.1.length
    · simp only [Function.comp_apply,hq,ite_true,min_eq_left hq]
    · simp only [Function.comp_apply,hq,ite_false,min_eq_right (by omega : q.1.length≤q.2.2)]
  have he := binary_to_unary_bounded hclamp' hlen (fun q=>Nat.min_le_right _ _)
  exact (binary_pow' hi.snd'.fst' he).of_enc_eq (fun _=>rfl)
lemma boundedKroneckerPower_of_le (x : Word) (B i : ℕ) (hi : i≤x.length) :
    boundedKroneckerPower (x,(B,i))=B^i := by simp only [boundedKroneckerPower,min_eq_left hi]
end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedBoxDigitList (n B t : Word → ℕ) (x : Word) : List ℕ:=
  (List.range (min (n x) x.length)).map
    (fun i=>t x/boundedKroneckerPower (x,(B x,i))%B x)
lemma native_boundedBoxDigitList (n B t : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ht : ComputableTidilyInPolyTime t encBits encNat) :
    ComputableTidilyInPolyTime (boundedBoxDigitList n B t) encBits (encList encNat) := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat:=by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,if_pos hx,min_eq_left hx]
    · simp only [Function.comp_apply,if_neg hx,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  have hx:=fst encBits encNat
  have hi:=snd encBits encNat
  have hDigit:=binary_mod' (binary_div' (ht.comp hx)
    (native_boundedKroneckerPower.comp (hx.prod ((hB.comp hx).prod hi)))) (hB.comp hx)
  exact mapWithInput (native_bounded_sum_range.comp hUnary) hDigit
lemma boundedBoxDigitList_correct (n B t : Word → ℕ) (x : Word) (hn : n x ≤ x.length) :
    boundedBoxDigitList n B t x=List.ofFn (fun i : Fin (n x)=>t x/(B x)^i.val%B x) := by
  unfold boundedBoxDigitList
  rw [min_eq_left hn]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_map,List.length_range] at hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rw [boundedKroneckerPower_of_le x (B x) i (by omega)]
end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev CircuitCoefficientSourceQuery:=Word × (ℕ × ℕ)
def coefficientSourceWorkWord (q : CircuitCoefficientSourceQuery) : Word:=
  frame (frame q.1++q.2.1.bits)++q.2.2.bits
def coefficientSourceRoot (w : Word) : Word:=unframe (unframe w)
def coefficientSourceRow (w : Word) : ℕ:=ofBits (dropFrame (unframe w))
def coefficientSourceIndex (w : Word) : ℕ:=ofBits (dropFrame w)
lemma native_coefficientSourceWorkWord : ComputableTidilyInPolyTime coefficientSourceWorkWord
    (encPair encBits (encPair encNat encNat)) encBits := by
  have hq:=id' (encIn:=encPair encBits (encPair encNat encNat))
  have hFirst:=bitsAppend ((bitsFrame encBits).comp hq.fst') (natBits.comp hq.snd'.fst')
  exact bitsAppend ((bitsFrame encBits).comp hFirst) (natBits.comp hq.snd'.snd')
lemma native_coefficientSourceRoot : ComputableTidilyInPolyTime coefficientSourceRoot encBits encBits:=
  ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
lemma native_coefficientSourceRow : ComputableTidilyInPolyTime coefficientSourceRow encBits encNat:=
  bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe)
lemma native_coefficientSourceIndex : ComputableTidilyInPolyTime coefficientSourceIndex encBits encNat:=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame

lemma native_circuit_coefficient_source (n B : Word → ℕ) (code : Word → Word)
    (wire : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hCode : ComputableTidilyInPolyTime code encBits encBits)
    (hWire : ComputableTidilyInPolyTime wire (encPair encBits encNat) encNat) :
    ∃ source : CircuitCoefficientSourceQuery → Word,
      ComputableTidilyInPolyTime source (encPair encBits (encPair encNat encNat)) encBits ∧
      ∀ (x : Word) (k t : ℕ),n x ≤ x.length →
        source (x,(k,t))=frame (code x++(wire (x,k)).bits)++
          encodeList encodeNat (List.ofFn (fun i : Fin (n x)=>t/(B x)^i.val%B x)) := by
  let nw : Word → ℕ:=fun w=>n (coefficientSourceRoot w)
  let Bw : Word → ℕ:=fun w=>B (coefficientSourceRoot w)
  let values : Word → List ℕ:=boundedBoxDigitList nw Bw coefficientSourceIndex
  let output : Word → Word:=fun w=>
    frame (code (coefficientSourceRoot w)++(wire (coefficientSourceRoot w,coefficientSourceRow w)).bits)++
      encodeList encodeNat (values w)
  have hValues : ComputableTidilyInPolyTime values encBits (encList encNat):=
    native_boundedBoxDigitList nw Bw coefficientSourceIndex
      (hn.comp native_coefficientSourceRoot) (hB.comp native_coefficientSourceRoot) native_coefficientSourceIndex
  have hOutput : ComputableTidilyInPolyTime output encBits encBits:=
    bitsAppend ((bitsFrame encBits).comp (bitsAppend (hCode.comp native_coefficientSourceRoot)
      (natBits.comp (hWire.comp (native_coefficientSourceRoot.prod native_coefficientSourceRow)))))
      ((native_encodeList encNat encodeNat native_encodeNat).comp hValues)
  refine ⟨fun q=>output (coefficientSourceWorkWord q),hOutput.comp native_coefficientSourceWorkWord,?_⟩
  intro x k t hLength
  let w:=coefficientSourceWorkWord (x,(k,t))
  have hRoot : coefficientSourceRoot w=x:=by
    simp only [w,coefficientSourceWorkWord,coefficientSourceRoot,unframe_frame_append]
  have hRow : coefficientSourceRow w=k:=by
    simp only [w,coefficientSourceWorkWord,coefficientSourceRow,unframe_frame_append,
      dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  have hIndex : coefficientSourceIndex w=t:=by
    simp only [w,coefficientSourceWorkWord,coefficientSourceIndex,dropFrame_frame_append,
      ofBits,Nat.foldr_bit_bits]
  have hWorkLength : x.length ≤ w.length:=by
    simp only [w,coefficientSourceWorkWord,List.length_append,length_frame]
    omega
  have hDigits:=boundedBoxDigitList_correct nw Bw coefficientSourceIndex w (by
    change n (coefficientSourceRoot w) ≤ w.length
    rw [hRoot]
    exact hLength.trans hWorkLength)
  have hValuesCorrect : values w=List.ofFn (fun i : Fin (n x)=>t/(B x)^i.val%B x) := by
    dsimp only [nw,Bw] at hDigits
    rw [hRoot,hIndex] at hDigits
    exact hDigits
  change output w=_
  dsimp only [output]
  rw [hRoot,hRow,hValuesCorrect]
end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def untaggedCircuitData (w : Word) : FullRawCircuit :=
  ((decodeAllRawCircuit w).getD ((0,([],[])),[])).1
lemma native_untagged_circuit_data :
    ComputableTidilyInPolyTime untaggedCircuitData encBits encFullRawCircuit :=
  (optionGetDWithInput native_decode_all_raw_circuit
    (const (((0,([],[])),[]) : FullRawCircuit × Word))).fst'
lemma untagged_circuit_data_code {n : ℕ} (C : ArithmeticCircuit n) :
    untaggedCircuitData C.encode=C.fullRaw := by
  have hDecode : decodeAllRawCircuit C.encode=some (C.fullRaw,[]) := by
    simpa only [List.append_nil] using decode_all_raw_circuit_code C []
  rw [untaggedCircuitData,hDecode]
  rfl
lemma native_circuit_origin_coefficient_query :
    ∃ u : Word → Word,ComputableTidilyInPolyTime u encBits encBits ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (o : Fin C.outputs.length),
        n≤C.encode.length →
        u (pairWord C.encode o.val.bits)=
          frame (C.encode++(C.outputs[o]).bits)++
            encodeList encodeNat (List.ofFn (fun _ : Fin n => 0)) := by
  let arity : Word → ℕ := fun w => (untaggedCircuitData w).1
  let wire : Word × ℕ → ℕ := fun z => (untaggedCircuitData z.1).2.2[z.2]?.getD 0
  have hArity := native_untagged_circuit_data.fst'
  have hWire : ComputableTidilyInPolyTime wire (encPair encBits encNat) encNat :=
    listGetD_binary (encA := encNat) 0
      (native_untagged_circuit_data.comp (fst encBits encNat)).snd'.snd' (snd encBits encNat)
  obtain ⟨source,hSource,hCorrect⟩ := native_circuit_coefficient_source arity (fun _ => 2) id wire
    hArity (const 2) (id' (encIn := encBits)) hWire
  let u : Word → Word := fun z => source (Turing.MultiTapeTM.unframe z,
    (ofBits (Turing.MultiTapeTM.dropFrame z),0))
  have hU : ComputableTidilyInPolyTime u encBits encBits :=
    hSource.comp (ComputableTidilyInPolyTime.unframe.prod
      ((bitsToNat.comp ComputableTidilyInPolyTime.dropFrame).prod (const 0)))
  refine ⟨u,hU,?_⟩
  intro n C o hN
  have hArityCode : arity C.encode=n := by
    simp only [arity,untagged_circuit_data_code,ArithmeticCircuit.fullRaw]
  have hWireCode : wire (C.encode,o.val)=C.outputs[o] := by
    simp only [wire,untagged_circuit_data_code,ArithmeticCircuit.fullRaw,
      List.getElem?_eq_getElem o.isLt,Option.getD_some,Fin.getElem_fin]
  have h := hCorrect C.encode o.val 0 (by simpa only [hArityCode] using hN)
  dsimp only [u]
  simp only [unframe_pairWord,dropFrame_pairWord,ofBits,Nat.foldr_bit_bits]
  simpa only [hArityCode,hWireCode,id_eq,Nat.zero_div,Nat.zero_mod] using h
end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rational_reduction_circuit_functions :
    ∃ restricted projected : Word → Word,
      ComputableTidilyInPolyTime restricted encBits encBits ∧
      ComputableTidilyInPolyTime projected encBits encBits ∧
      (∀ (n r : ℕ) (C : ArithmeticCircuit n) (a : Fin n × Fin r → ℕ) (b : Fin n → ℕ)
        (rest : Word), r≤C.encode.length →
        restricted (pairWord C.encode
          (encodeNat r++encodeList (encodeList encodeNat) (natAffineRows a b)++rest))=
          (rationalAffineInputCircuit C (fun x => (a x : ℚ)) (fun i => (b i : ℚ))).encode) ∧
      (∀ (n q : ℕ) (C : ArithmeticCircuit n) (a : Fin q × Fin C.outputs.length → ℕ) (rest : Word),
        projected (pairWord C.encode
          (encodeList (encodeList encodeNat) (natLinearRows a)++rest))=
          (rationalLinearOutputCircuit C (fun x => (a x : ℚ))).encode) := by
  obtain ⟨input,output,hInput,hOutput,hInputCode,hOutputCode⟩ := native_rational_affine_circuit_queries
  let restricted : Word → Word := fun z =>
    let root := Turing.MultiTapeTM.unframe z
    let choice := rawReductionChoice (Turing.MultiTapeTM.dropFrame z)
    input (root,(min choice.1 root.length,choice.2.map (List.map natRawRational)))
  let projected : Word → Word := fun z =>
    let root := Turing.MultiTapeTM.unframe z
    let rows := rawProjectionChoice (Turing.MultiTapeTM.dropFrame z)
    output (root,((untaggedCircuitData root).2.2.length,
      rows.map (fun row => natRawRational 0::row.map natRawRational)))
  have hRoot := ComputableTidilyInPolyTime.unframe
  have hChoice := native_raw_reduction_choice.comp ComputableTidilyInPolyTime.dropFrame
  have hLength := length_bits.comp hRoot
  have hLengthB := unary_to_binary.comp hLength
  have hRank := hChoice.fst'
  have hMin := ite_decide (binary_le' hRank hLengthB) hRank hLengthB
  have hClamp : ComputableTidilyInPolyTime
      (fun z : Word => min (rawReductionChoice (Turing.MultiTapeTM.dropFrame z)).1
        (Turing.MultiTapeTM.unframe z).length) encBits encNat := by
    apply hMin.of_enc_eq
    intro z
    by_cases h : (rawReductionChoice (Turing.MultiTapeTM.dropFrame z)).1≤
        (Turing.MultiTapeTM.unframe z).length
    · simp only [Function.comp_apply,if_pos h,min_eq_left h]
    · have hle : (Turing.MultiTapeTM.unframe z).length≤
          (rawReductionChoice (Turing.MultiTapeTM.dropFrame z)).1 := by omega
      simp only [Function.comp_apply,if_neg h,min_eq_right hle]
  have hUnary := binary_to_unary_bounded hClamp hLength (fun _ => Nat.min_le_right _ _)
  have hRows := native_nat_matrix_raw.comp hChoice.snd'
  have hRestricted : ComputableTidilyInPolyTime restricted encBits encBits :=
    hInput.comp (hRoot.prod (hUnary.prod hRows))
  have hCircuit := native_untagged_circuit_data.comp hRoot
  have hArity := (length_list encNat).comp hCircuit.snd'.snd'
  have hProjectionRows := native_raw_projection_choice.comp ComputableTidilyInPolyTime.dropFrame
  have hRow : ComputableTidilyInPolyTime
      (fun row : List ℕ => natRawRational 0::row.map natRawRational)
      (encList encNat) (encList encFullRawRational) :=
    cons' (const (natRawRational 0)) (map native_nat_raw_rational)
  have hProjected : ComputableTidilyInPolyTime projected encBits encBits :=
    hOutput.comp (hRoot.prod (hArity.prod ((map hRow).comp hProjectionRows)))
  refine ⟨restricted,projected,hRestricted,hProjected,?_,?_⟩
  · intro n r C a b rest hR
    dsimp only [restricted]
    rw [unframe_pairWord,dropFrame_pairWord,raw_reduction_choice_code,min_eq_left hR,nat_affine_rows_raw]
    change input (C.encode,rationalAffineRawData (fun x => (a x : ℚ)) (fun i => (b i : ℚ)))=_
    exact hInputCode n r C (fun x => (a x : ℚ)) (fun i => (b i : ℚ))
  · intro n q C a rest
    dsimp only [projected]
    rw [unframe_pairWord,dropFrame_pairWord,raw_projection_choice_code,untagged_circuit_data_code,
      nat_linear_rows_raw]
    change output (C.encode,rationalAffineRawData (fun x => (a x : ℚ)) (fun _ => 0))=_
    exact hOutputCode n q C (fun x => (a x : ℚ))
end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def natMatrixWord (rows : NatMatrixData) : Word := encodeList (encodeList encodeNat) rows
def reductionChoiceWord (x : ℕ × NatMatrixData) : Word := encodeNat x.1++natMatrixWord x.2
lemma native_nat_matrix_word :
    ComputableTidilyInPolyTime natMatrixWord encNatMatrixData encBits :=
  native_encodeList (encList encNat) (encodeList encodeNat)
    (native_encodeList encNat encodeNat native_encodeNat)
lemma native_reduction_choice_word :
    ComputableTidilyInPolyTime reductionChoiceWord (encPair encNat encNatMatrixData) encBits := by
  have hi := id' (encIn := encPair encNat encNatMatrixData)
  exact bitsAppend (native_encodeNat.comp hi.fst') (native_nat_matrix_word.comp hi.snd')
lemma native_reduction_queries_from_data :
    ∃ restricted projected : Word → Word,
      ComputableTidilyInPolyTime restricted encBits encBits ∧
      ComputableTidilyInPolyTime projected encBits encBits ∧
      (∀ (z : Word) (n r : ℕ) (C : ArithmeticCircuit n)
        (a : Fin n × Fin r → ℕ) (b : Fin n → ℕ),
        Turing.MultiTapeTM.unframe z=C.encode →
        rawReductionChoice (Turing.MultiTapeTM.dropFrame z)=(r,natAffineRows a b) →
        r≤C.encode.length →
        restricted z=(rationalAffineInputCircuit C (fun x => (a x : ℚ)) (fun i => (b i : ℚ))).encode) ∧
      (∀ (z : Word) (n q : ℕ) (C : ArithmeticCircuit n)
        (a : Fin q × Fin C.outputs.length → ℕ),
        Turing.MultiTapeTM.unframe z=C.encode →
        rawProjectionChoice (Turing.MultiTapeTM.dropFrame z)=natLinearRows a →
        projected z=(rationalLinearOutputCircuit C (fun x => (a x : ℚ))).encode) := by
  obtain ⟨oldR,oldP,hOldR,hOldP,hRCode,hPCode⟩ := native_rational_reduction_circuit_functions
  let restricted : Word → Word := fun z => oldR (pairWord (Turing.MultiTapeTM.unframe z)
    (reductionChoiceWord (rawReductionChoice (Turing.MultiTapeTM.dropFrame z))))
  let projected : Word → Word := fun z => oldP (pairWord (Turing.MultiTapeTM.unframe z)
    (natMatrixWord (rawProjectionChoice (Turing.MultiTapeTM.dropFrame z))))
  have hRoot := ComputableTidilyInPolyTime.unframe
  have hRData := native_reduction_choice_word.comp
    (native_raw_reduction_choice.comp ComputableTidilyInPolyTime.dropFrame)
  have hPData := native_nat_matrix_word.comp
    (native_raw_projection_choice.comp ComputableTidilyInPolyTime.dropFrame)
  have hRestricted : ComputableTidilyInPolyTime restricted encBits encBits :=
    hOldR.comp (bitsAppend ((bitsFrame encBits).comp hRoot) hRData)
  have hProjected : ComputableTidilyInPolyTime projected encBits encBits :=
    hOldP.comp (bitsAppend ((bitsFrame encBits).comp hRoot) hPData)
  refine ⟨restricted,projected,hRestricted,hProjected,?_,?_⟩
  · intro z n r C a b hRootCode hDataCode hBound
    dsimp only [restricted]
    rw [hRootCode,hDataCode]
    change oldR (pairWord C.encode
      (encodeNat r++encodeList (encodeList encodeNat) (natAffineRows a b)))=_
    simpa only [List.append_nil] using hRCode n r C a b [] hBound
  · intro z n q C a hRootCode hDataCode
    dsimp only [projected]
    rw [hRootCode,hDataCode]
    change oldP (pairWord C.encode (encodeList (encodeList encodeNat) (natLinearRows a)))=_
    simpa only [List.append_nil] using hPCode n q C a []
end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
open Turing.MultiTapeTM
structure RationalReductionCircuitInterface where
  restricted : Word → Word
  projected : Word → Word
  nativeRestricted : ComputableTidilyInPolyTime restricted encBits encBits
  nativeProjected : ComputableTidilyInPolyTime projected encBits encBits
  restrictedCode : ∀ (z : Word) (n r : ℕ) (C : ArithmeticCircuit n)
    (a : Fin n × Fin r → ℕ) (b : Fin n → ℕ),
    Turing.MultiTapeTM.unframe z=C.encode →
    rawReductionChoice (Turing.MultiTapeTM.dropFrame z)=(r,natAffineRows a b) →
    r ≤ C.encode.length →
    restricted z=(rationalAffineInputCircuit C (fun x => (a x : ℚ)) (fun i => (b i : ℚ))).encode
  projectedCode : ∀ (z : Word) (n q : ℕ) (C : ArithmeticCircuit n)
    (a : Fin q × Fin C.outputs.length → ℕ),
    Turing.MultiTapeTM.unframe z=C.encode →
    rawProjectionChoice (Turing.MultiTapeTM.dropFrame z)=natLinearRows a →
    projected z=(rationalLinearOutputCircuit C (fun x => (a x : ℚ))).encode
lemma exists_rational_reduction_circuit_interface : Nonempty RationalReductionCircuitInterface := by
  obtain ⟨f,g,hf,hg,hfc,hgc⟩ := native_reduction_queries_from_data
  exact ⟨⟨f,g,hf,hg,hfc,hgc⟩⟩
end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_clamped_count {α : Type} {encIn : α ↪ Word} (count : α → ℕ) (word : α → Word)
    (hCount : ComputableTidilyInPolyTime count encIn encNat)
    (hWord : ComputableTidilyInPolyTime word encIn encBits) :
    ComputableTidilyInPolyTime (fun x => min (count x) (word x).length) encIn encUnary := by
  have hLength := length_bits.comp hWord
  have hLengthB := unary_to_binary.comp hLength
  have hChoice := ite_decide (binary_le' hCount hLengthB) hCount hLengthB
  have hClamp : ComputableTidilyInPolyTime (fun x => min (count x) (word x).length) encIn encNat := by
    apply hChoice.of_enc_eq
    intro x
    by_cases h : count x ≤ (word x).length
    · simp only [Function.comp_apply,if_pos h,min_eq_left h]
    · have hle : (word x).length ≤ count x := by omega
      simp only [Function.comp_apply,if_neg h,min_eq_right hle]
  exact binary_to_unary_bounded hClamp hLength (fun _ => Nat.min_le_right _ _)
end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main.RationalReduction
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def original (x : Word) : Word := Turing.MultiTapeTM.unframe (Turing.MultiTapeTM.unframe x)
def choice (x : Word) : ℕ × NatMatrixData :=
  rawReductionChoice (Turing.MultiTapeTM.dropFrame (Turing.MultiTapeTM.unframe x))
def rank (x : Word) : ℕ := (choice x).1
def sourceRows (x : Word) : NatMatrixData := (choice x).2
def projectionRows (x : Word) : NatMatrixData := rawProjectionChoice (Turing.MultiTapeTM.dropFrame x)
def circuit (x : Word) : FullRawCircuit := untaggedCircuitData (original x)
def outputCount (x : Word) : ℕ := (circuit x).2.2.length
def degree (x : Word) : ℕ := 2^(circuit x).2.1.length
def index (x : Word) : ℕ := ((decodeNat (Turing.MultiTapeTM.dropFrame x)).getD (0,[])).1
def sourceCap (x : Word) : ℕ := rank x*degree x
def projectionCap (x : Word) : ℕ := (rank x+1)*(degree x)^min (rank x) (original x).length
def restricted (O : RationalReductionCircuitInterface) (x : Word) : Word :=
  O.restricted (Turing.MultiTapeTM.unframe x)
def projected (O : RationalReductionCircuitInterface) (x : Word) : Word :=
  O.projected (pairWord (restricted O x) (Turing.MultiTapeTM.dropFrame x))
def dimensionQuery (code : Word → Word) (x : Word) : Word := pairWord (code x) (encodeNat (rank x))
def originQuery (x : Word) : Word := pairWord (original x) (index x).bits
lemma native_original : ComputableTidilyInPolyTime original encBits encBits :=
  ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
lemma native_choice : ComputableTidilyInPolyTime choice encBits (encPair encNat encNatMatrixData) :=
  native_raw_reduction_choice.comp
    (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe)
lemma native_rank : ComputableTidilyInPolyTime rank encBits encNat := native_choice.fst'
lemma native_source_rows : ComputableTidilyInPolyTime sourceRows encBits encNatMatrixData := native_choice.snd'
lemma native_projection_rows : ComputableTidilyInPolyTime projectionRows encBits encNatMatrixData :=
  native_raw_projection_choice.comp ComputableTidilyInPolyTime.dropFrame
lemma native_circuit : ComputableTidilyInPolyTime circuit encBits encFullRawCircuit :=
  native_untagged_circuit_data.comp native_original
lemma native_output_count : ComputableTidilyInPolyTime outputCount encBits encNat :=
  unary_to_binary.comp ((length_list encNat).comp native_circuit.snd'.snd')
lemma native_degree : ComputableTidilyInPolyTime degree encBits encNat :=
  binary_two_pow.comp ((length_list encFullRawGate).comp native_circuit.snd'.fst')
lemma native_index : ComputableTidilyInPolyTime index encBits encNat :=
  (optionGetDWithInput (native_decodeNat.comp ComputableTidilyInPolyTime.dropFrame)
    (const ((0,[]) : ℕ × Word))).fst'
lemma native_source_cap : ComputableTidilyInPolyTime sourceCap encBits encNat :=
  binary_mul' native_rank native_degree
lemma native_projection_cap : ComputableTidilyInPolyTime projectionCap encBits encNat :=
  binary_mul' (binary_add' native_rank (const 1))
    (binary_pow' native_degree (native_clamped_count rank original native_rank native_original))
lemma native_restricted (O : RationalReductionCircuitInterface) :
    ComputableTidilyInPolyTime (restricted O) encBits encBits :=
  O.nativeRestricted.comp ComputableTidilyInPolyTime.unframe
lemma native_projected (O : RationalReductionCircuitInterface) :
    ComputableTidilyInPolyTime (projected O) encBits encBits :=
  O.nativeProjected.comp
    (bitsAppend ((bitsFrame encBits).comp (native_restricted O)) ComputableTidilyInPolyTime.dropFrame)
lemma native_dimension_query (code : Word → Word)
    (hCode : ComputableTidilyInPolyTime code encBits encBits) :
    ComputableTidilyInPolyTime (dimensionQuery code) encBits encBits :=
  bitsAppend ((bitsFrame encBits).comp hCode) (native_encodeNat.comp native_rank)
lemma native_origin_query : ComputableTidilyInPolyTime originQuery encBits encBits :=
  bitsAppend ((bitsFrame encBits).comp native_original) (natBits.comp native_index)
@[simp] lemma original_pair (c w v : Word) :
    original (pairWord (pairWord c w) v)=c := by simp [original,unframe_pairWord]
@[simp] lemma choice_pair (c w v : Word) :
    choice (pairWord (pairWord c w) v)=rawReductionChoice w := by
  simp [choice,unframe_pairWord,dropFrame_pairWord]
@[simp] lemma projection_rows_pair (s v : Word) :
    projectionRows (pairWord s v)=rawProjectionChoice v := by
  simp [projectionRows,dropFrame_pairWord]
@[simp] lemma circuit_pair {n : ℕ} (C : ArithmeticCircuit n) (w v : Word) :
    circuit (pairWord (pairWord C.encode w) v)=C.fullRaw := by
  simp [circuit,untagged_circuit_data_code]
lemma index_code (s rest : Word) (o : ℕ) :
    index (pairWord s (encodeNat o++rest))=o := by
  simp only [index,dropFrame_pairWord,decodeNat_code,Option.getD_some]
end APSCounting893.Main.RationalReduction
end Component_46

section Component_47
set_option autoImplicit false
namespace APSCounting893.Main.RationalReduction
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rankGuard (x : Word) : Bool := decide (rank x ≤ (original x).length)
def fullRank (x : Word) : Bool := decide (rank x=outputCount x)
def zeroRank (x : Word) : Bool := decide (rank x=0)
def zeroRange (x : Word) : Bool := decide (index x < outputCount x)
def sourceGood (x : Word) : Bool :=
  decide (0 < rank x) && decide (rank x < outputCount x) &&
  natMatrixShape (sourceRows x,((circuit x).1,rank x+1)) &&
  natMatrixBound (sourceRows x,sourceCap x)
def projectionGood (x : Word) : Bool :=
  natMatrixShape (projectionRows x,(rank x+1,outputCount x)) &&
  natMatrixBound (projectionRows x,projectionCap x)
lemma native_rank_guard : ComputableTidilyInPolyTime rankGuard encBits encBool :=
  binary_le' native_rank (unary_to_binary.comp (length_bits.comp native_original))
lemma native_full_rank : ComputableTidilyInPolyTime fullRank encBits encBool :=
  decide_eq' native_rank native_output_count
lemma native_zero_rank : ComputableTidilyInPolyTime zeroRank encBits encBool :=
  decide_eq' native_rank (const 0)
lemma native_zero_range : ComputableTidilyInPolyTime zeroRange encBits encBool :=
  binary_lt' native_index native_output_count
lemma native_source_good : ComputableTidilyInPolyTime sourceGood encBits encBool :=
  bool_and'
    (bool_and'
      (bool_and' (binary_lt' (const 0) native_rank) (binary_lt' native_rank native_output_count))
      (native_nat_matrix_shape.comp
        (native_source_rows.prod (native_circuit.fst'.prod (binary_add' native_rank (const 1))))))
    (native_nat_matrix_bound.comp (native_source_rows.prod native_source_cap))
lemma native_projection_good : ComputableTidilyInPolyTime projectionGood encBits encBool :=
  bool_and'
    (native_nat_matrix_shape.comp
      (native_projection_rows.prod ((binary_add' native_rank (const 1)).prod native_output_count)))
    (native_nat_matrix_bound.comp (native_projection_rows.prod native_projection_cap))
lemma projection_cap_of_guard (x : Word) (h : rankGuard x=true) :
    projectionCap x=(rank x+1)*(degree x)^rank x := by
  have he : rank x ≤ (original x).length := of_decide_eq_true h
  simp [projectionCap,min_eq_left he]
lemma source_good_iff (x : Word) :
    sourceGood x=true ↔ 0 < rank x ∧ rank x < outputCount x ∧
      (sourceRows x).length=(circuit x).1 ∧
      (∀ row∈sourceRows x,row.length=rank x+1) ∧
      (∀ row∈sourceRows x,∀ a∈row,a ≤ sourceCap x) := by
  simp only [sourceGood,Bool.and_eq_true,decide_eq_true_eq,nat_matrix_shape_iff,
    nat_matrix_bound_iff]
  tauto
lemma projection_good_iff (x : Word) :
    projectionGood x=true ↔
      (projectionRows x).length=rank x+1 ∧
      (∀ row∈projectionRows x,row.length=outputCount x) ∧
      (∀ row∈projectionRows x,∀ a∈row,a ≤ projectionCap x) := by
  simp only [projectionGood,Bool.and_eq_true,nat_matrix_shape_iff,nat_matrix_bound_iff]
  tauto
end APSCounting893.Main.RationalReduction
end Component_47

section Component_48

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

noncomputable def haltMachine (b : Bool) : OracleMachine where
  states := 1
  alphabet := 0
  tapes := 4
  inputTape := 0
  randomTape := 1
  queryTape := 2
  outputTape := 3
  distinctTapes := by decide
  initial := 0
  transition := fun _ _ => .halt b

lemma haltMachine_answer_one (b : Bool) (A : Language) (x w : Word) :
    (machineRun (haltMachine b) A x w 1).answer = some b := rfl

lemma constant_inOracleP (A : Language) (b : Bool) : InOracleP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, ?_⟩
  intro x
  exact ⟨b, haltMachine_answer_one b A x [], Iff.rfl⟩

lemma constant_inOraclePP (A : Language) (b : Bool) : InOraclePP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, 0, 0, ?_, ?_⟩
  · intro x w hw
    rw [show polyBound 1 0 x.length = 1 by simp [polyBound], haltMachine_answer_one]
    rfl
  · intro x
    simp only [polyBound, pow_zero, mul_one, zero_mul, pow_zero, haltMachine_answer_one]
    cases b <;> simp

lemma constant_inCountingHierarchy (b : Bool) : InCountingHierarchy (fun _ => b = true) := by
  exact ⟨0, constant_inOracleP (fun _ => False) b⟩

lemma constant_atCHLevel (j : ℕ) (b : Bool) : AtCHLevel j (fun _ => b = true) := by
  induction j with
  | zero => exact constant_inOracleP _ b
  | succ j ih => exact ⟨fun _ => b = true, ih, constant_inOraclePP _ b⟩

lemma machineStep_halted (M : OracleMachine) (A : Language) (cfg : MachineConfig M)
    (h : cfg.answer.isSome) : machineStep M A cfg = cfg := by
  simp only [machineStep, if_pos h]

lemma machineRun_succ (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun M A x w (t + 1) = machineStep M A (machineRun M A x w t) := by
  exact Function.iterate_succ_apply' _ _ _

lemma machineRun_halted_persistent (M : OracleMachine) (A : Language) (x w : Word)
    (t s : ℕ) (h : (machineRun M A x w t).answer.isSome) :
    machineRun M A x w (t + s) = machineRun M A x w t := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.add_succ]
      rw [machineRun_succ]
      rw [ih, machineStep_halted M A _ h]

end APSCounting893.Main
end Component_48

section Component_49

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def negateMachine (M : OracleMachine) : OracleMachine :=
  { M with transition := fun q symbols => match M.transition q symbols with
    | .step q write move => .step q write move
    | .query yes no => .query yes no
    | .halt b => .halt (!b) }

def negateConfig (M : OracleMachine) (cfg : MachineConfig M) : MachineConfig (negateMachine M) where
  state := cfg.state
  tapes := cfg.tapes
  answer := cfg.answer.map Bool.not

lemma negateMachine_step (M : OracleMachine) (A : Language) (cfg : MachineConfig M) :
    machineStep (negateMachine M) A (negateConfig M cfg) = negateConfig M (machineStep M A cfg) := by
  classical
  rcases cfg with ⟨q, tapes, answer⟩
  cases answer with
  | some b => rfl
  | none =>
      cases h : M.transition q (fun j => (tapes j).read (tapes j).head) with
      | step q' write move => simp [machineStep, negateMachine, negateConfig, h]
      | query yes no => simp [machineStep, negateMachine, negateConfig, h]
      | halt b => simp [machineStep, negateMachine, negateConfig, h]

lemma negateMachine_initial (M : OracleMachine) (x w : Word) :
    initialConfig (negateMachine M) x w = negateConfig M (initialConfig M x w) := rfl

lemma negateMachine_run (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun (negateMachine M) A x w t = negateConfig M (machineRun M A x w t) := by
  induction t with
  | zero => exact negateMachine_initial M x w
  | succ t ih =>
      rw [machineRun_succ, machineRun_succ, ih, negateMachine_step]

lemma InOracleP.compl {A L : Language} (hL : InOracleP A L) : InOracleP A (fun x => ¬ L x) := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨negateMachine M, c, d, ?_⟩
  intro x
  obtain ⟨b, hb, hbx⟩ := hM x
  refine ⟨!b, ?_, ?_⟩
  · rw [negateMachine_run]
    change (machineRun M A x [] (polyBound c d x.length)).answer.map Bool.not = some (!b)
    rw [hb]
    rfl
  · cases b <;> simp_all

lemma InOracleP.inOraclePP {A L : Language} (hL : InOracleP A L) : InOraclePP A L := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨M, c, d, 0, 0, ?_, ?_⟩
  · intro x w hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa [polyBound] using hw)
    subst w
    obtain ⟨b, hb, _⟩ := hM x
    rw [hb]
    rfl
  · intro x
    obtain ⟨b, hb, hbx⟩ := hM x
    have hset : {w : Word | w.length = polyBound 0 0 x.length ∧
        (machineRun M A x w (polyBound c d x.length)).answer = some true} =
        if b then {[]} else ∅ := by
      ext w
      simp only [polyBound, zero_mul, List.length_eq_zero_iff, Set.mem_setOf_eq]
      by_cases hw : w = []
      · subst w
        dsimp [polyBound] at hb
        cases b <;> simp [hb]
      · simp [hw]
    rw [hset]
    cases b <;> simp_all [polyBound]

end APSCounting893.Main
end Component_49

section Component_50
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def taggedOracle (A : Language) : Language
  | false::false::rest => A rest
  | false::true::rest => ¬ A rest
  | true::b::_ => b=true
  | _ => False

def taggedOracleProgram : StackProgram (Fin 7) 0 where
  initial:=0
  transition:=fun q =>
    if q=0 then .pop 0 1 2 6
    else if q=1 then .pop 0 3 4 6
    else if q=2 then .pop 0 6 5 6
    else if q=3 then .query 0 5 6
    else if q=4 then .query 0 6 5
    else .halt (decide (q=5))

lemma taggedOracleProgram_answer (A : Language) (x : Word) :
    (taggedOracleProgram.run A x [] 4).answer=
      some (@decide (taggedOracle A x) (Classical.propDecidable _)) := by
  classical
  cases x with
  | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
      StackProgram.initialConfig,Function.iterate_succ_apply']
  | cons b rest =>
    cases b with
    | false =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons mode rest =>
        cases mode <;> by_cases ha : A rest <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply',ha]
    | true =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons b rest => cases b <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply']

lemma taggedOracle_inOracleP (A : Language) : InOracleP A (taggedOracle A) := by
  apply stack_program_polynomial_simulation taggedOracleProgram A (taggedOracle A) 4 0
  intro x
  refine ⟨@decide (taggedOracle A x) (Classical.propDecidable _),?_,by simp⟩
  simpa only [polyBound,pow_zero,mul_one] using taggedOracleProgram_answer A x

lemma AtCHLevel.tagged {j : ℕ} {A : Language} (hA : AtCHLevel j A) :
    AtCHLevel (j+1) (taggedOracle A) := ⟨A,hA,(taggedOracle_inOracleP A).inOraclePP⟩

end APSCounting893.Main
end Component_50

section Component_51
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_preimage {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    AtCHLevel (j+2) (fun x => taggedOracle A (f x)) := by
  exact ⟨taggedOracle A,hA.tagged,(native_polynomial_oracle_preimage f hf (taggedOracle A)).inOraclePP⟩

lemma AtCHLevel.native_tagged_majority {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) :
    AtCHLevel (j+3) (fun x => 2^polyBound a b x.length <
      2*Set.ncard {w : Word | w.length=polyBound a b x.length ∧ taggedOracle A (f (pairWord x w))}) := by
  exact ⟨fun z => taggedOracle A (f z),hA.native_tagged_preimage f hf,
    bounded_majority_oracle_pp _ a b⟩

end APSCounting893.Main
end Component_51

section Component_52
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma InCountingHierarchy.native_preimage_general {A : Language} (hA : InCountingHierarchy A)
    (f : Word → Word) (hf : ComputableTidilyInPolyTime f encBits encBits) :
    InCountingHierarchy (fun x => A (f x)) := by
  obtain ⟨j,hj⟩ := hA
  have h := hj.native_tagged_preimage (fun x => [false,false]++f x)
    (bitsAppend (const [false,false]) hf).computableInPolyTime
  have he : (fun x => taggedOracle A ([false,false]++f x)) = (fun x => A (f x)) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

lemma InCountingHierarchy.complement_general {A : Language} (hA : InCountingHierarchy A) :
    InCountingHierarchy (fun x => ¬ A x) := by
  obtain ⟨j,hj⟩ := hA
  have h := hj.native_tagged_preimage (fun x : Word => [false,true]++x)
    (bitsAppend (const [false,true]) (id' (encIn:=encBits))).computableInPolyTime
  have he : (fun x => taggedOracle A ([false,true]++x)) = (fun x => ¬ A x) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

lemma InCountingHierarchy.union_general {A B : Language}
    (hA : InCountingHierarchy A) (hB : InCountingHierarchy B) :
    InCountingHierarchy (fun x => A x ∨ B x) := by
  have h := (counting_hierarchy_intersection _ _
    hA.complement_general hB.complement_general).complement_general
  have he : (fun x => ¬ (¬ A x ∧ ¬ B x)) = (fun x => A x ∨ B x) := by
    funext x
    apply propext
    tauto
  rw [he] at h
  exact h

lemma native_bool_language_in_ch (f : Word → Bool)
    (hf : ComputableTidilyInPolyTime f encBits encBool) :
    InCountingHierarchy (fun x => f x = true) := by
  have hFalse : AtCHLevel 0 (fun _ : Word => False) := by
    simpa only [Bool.false_eq_true] using constant_atCHLevel 0 false
  have h := hFalse.native_tagged_preimage (fun x => [true,f x])
    (bitsCons (const true) (bitsCons hf (const []))).computableInPolyTime
  have he : (fun x => taggedOracle (fun _ => False) [true,f x]) =
      (fun x => f x = true) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

end APSCounting893.Main
end Component_52

section Component_53
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma InCountingHierarchy.native_cond {A B : Language}
    (hA : InCountingHierarchy A) (hB : InCountingHierarchy B)
    (f : Word → Bool) (hf : ComputableTidilyInPolyTime f encBits encBool) :
    InCountingHierarchy (fun x => if f x=true then A x else B x) := by
  have hc := native_bool_language_in_ch f hf
  have ht := counting_hierarchy_intersection _ _ hc hA
  have he := counting_hierarchy_intersection _ _ hc.complement_general hB
  have hu := ht.union_general he
  have hEq : (fun x => (f x=true ∧ A x) ∨ (¬f x=true ∧ B x))=
      (fun x => if f x=true then A x else B x) := by
    funext x
    apply propext
    split_ifs <;> tauto
  rw [hEq] at hu
  exact hu
lemma counting_hierarchy_true : InCountingHierarchy (fun _ : Word => True) := by
  exact ⟨0, by simpa using constant_atCHLevel 0 true⟩
lemma counting_hierarchy_false : InCountingHierarchy (fun _ : Word => False) := by
  exact ⟨0, by simpa using constant_atCHLevel 0 false⟩
end APSCounting893.Main
end Component_53

section Component_54
set_option autoImplicit false
namespace APSCounting893.Main.RationalReduction
def predicate (O : RationalReductionCircuitInterface) (D Z L : Language) (x : Word) : Prop :=
  D (dimensionQuery original x) ∧ rankGuard x=true ∧
  (if fullRank x=true then True
   else if zeroRank x=true then (if zeroRange x=true then Z (originQuery x) else True)
   else if sourceGood x=true then
     D (dimensionQuery (restricted O) x) ∧
     (if projectionGood x=true then
       (¬D (dimensionQuery (projected O) x) ∨ L (projected O x))
      else True)
   else False)
def language (O : RationalReductionCircuitInterface) (D Z L : Language) (c : Word) : Prop :=
  ∃ w : Word,w.length=polyBound 16 4 c.length ∧
    ∀ v : Word,v.length=polyBound 16 4 (pairWord c w).length →
      predicate O D Z L (pairWord (pairWord c w) v)
lemma predicate_in_ch (O : RationalReductionCircuitInterface) (D Z L : Language)
    (hD : InCountingHierarchy D) (hZ : InCountingHierarchy Z) (hL : InCountingHierarchy L) :
    InCountingHierarchy (predicate O D Z L) := by
  have hOriginal := hD.native_preimage_general _ (native_dimension_query original native_original)
  have hRestricted := hD.native_preimage_general _
    (native_dimension_query (restricted O) (native_restricted O))
  have hProjected := hD.native_preimage_general _
    (native_dimension_query (projected O) (native_projected O))
  have hAnswer := hL.native_preimage_general _ (native_projected O)
  have hImp := hProjected.complement_general.union_general hAnswer
  have hProjection := hImp.native_cond counting_hierarchy_true _ native_projection_good
  have hSource := (counting_hierarchy_intersection _ _ hRestricted hProjection).native_cond
    counting_hierarchy_false _ native_source_good
  have hOrigin := (hZ.native_preimage_general _ native_origin_query).native_cond
    counting_hierarchy_true _ native_zero_range
  have hZero := hOrigin.native_cond hSource _ native_zero_rank
  have hFull := counting_hierarchy_true.native_cond hZero _ native_full_rank
  exact counting_hierarchy_intersection _ _ hOriginal
    (counting_hierarchy_intersection _ _
      (native_bool_language_in_ch _ native_rank_guard) hFull)
lemma language_in_ch (O : RationalReductionCircuitInterface) (D Z L : Language)
    (hD : InCountingHierarchy D) (hZ : InCountingHierarchy Z) (hL : InCountingHierarchy L) :
    InCountingHierarchy (language O D Z L) := by
  obtain ⟨j,hj⟩ := predicate_in_ch O D Z L hD hZ hL
  have hForall := (bounded_quantification_oracle_pp (predicate O D Z L) 16 4 (by omega)).2
  have hUniversal : AtCHLevel (j+1) (fun s => ∀ v : Word,
      v.length=polyBound 16 4 s.length → predicate O D Z L (pairWord s v)) :=
    ⟨_,hj,hForall⟩
  have hExists := (bounded_quantification_oracle_pp (fun s => ∀ v : Word,
      v.length=polyBound 16 4 s.length → predicate O D Z L (pairWord s v)) 16 4 (by omega)).1
  exact ⟨j+2,_,hUniversal,hExists⟩
end APSCounting893.Main.RationalReduction
end Component_54

section Component_55
set_option autoImplicit false
namespace APSCounting893.Main.RationalReduction
lemma predicate_full_intro (O : RationalReductionCircuitInterface) (D Z L : Language)
    (x : Word) (hD : D (dimensionQuery original x)) (hG : rankGuard x=true)
    (hF : fullRank x=true) : predicate O D Z L x := by
  refine ⟨hD,hG,?_⟩
  rw [if_pos hF]
  trivial
lemma predicate_zero_intro (O : RationalReductionCircuitInterface) (D Z L : Language)
    (x : Word) (hD : D (dimensionQuery original x)) (hG : rankGuard x=true)
    (hF : ¬fullRank x=true) (hZ : zeroRank x=true)
    (hOrigin : zeroRange x=true → Z (originQuery x)) : predicate O D Z L x := by
  refine ⟨hD,hG,?_⟩
  rw [if_neg hF,if_pos hZ]
  split_ifs with h
  exact hOrigin h
lemma predicate_zero_answer (O : RationalReductionCircuitInterface) (D Z L : Language)
    (x : Word) (h : predicate O D Z L x)
    (hF : ¬fullRank x=true) (hZ : zeroRank x=true) (hR : zeroRange x=true) :
    Z (originQuery x) := by
  have hb := h.2.2
  rwa [if_neg hF,if_pos hZ,if_pos hR] at hb
lemma projection_guard_of_not (O : RationalReductionCircuitInterface) (D L : Language)
    (x : Word) (h : ¬projectionGood x=true) :
    (if projectionGood x=true then
      (¬D (dimensionQuery (projected O) x) ∨ L (projected O x)) else True) := by
  rw [if_neg h]
  trivial
lemma predicate_intermediate_intro (O : RationalReductionCircuitInterface) (D Z L : Language)
    (x : Word) (hD : D (dimensionQuery original x)) (hG : rankGuard x=true)
    (hF : ¬fullRank x=true) (hZ : ¬zeroRank x=true) (hS : sourceGood x=true)
    (hR : D (dimensionQuery (restricted O) x))
    (hProjection : projectionGood x=true →
      (¬D (dimensionQuery (projected O) x) ∨ L (projected O x))) :
    predicate O D Z L x := by
  refine ⟨hD,hG,?_⟩
  rw [if_neg hF,if_neg hZ,if_pos hS]
  refine ⟨hR,?_⟩
  split_ifs with h
  exact hProjection h
end APSCounting893.Main.RationalReduction
end Component_55

section Component_56
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
lemma nat_matrix_entry_bound (rows : NatMatrixData) (B : ℕ)
    (hBound : ∀ row∈rows,∀ a∈row,a ≤ B) (i j : ℕ) :
    natMatrixEntry rows i j ≤ B := by
  cases hRow : rows[i]? with
  | none => simp [natMatrixEntry,hRow]
  | some row =>
    have hr : row∈rows := List.mem_of_getElem? hRow
    cases hEntry : row[j]? with
    | none => simp [natMatrixEntry,hRow,hEntry]
    | some a =>
      simpa only [natMatrixEntry,hRow,Option.getD_some,hEntry] using
        hBound row hr a (List.mem_of_getElem? hEntry)
lemma nat_affine_rows_reconstruction (rows : NatMatrixData) (n r : ℕ)
    (hRows : rows.length=n) (hCols : ∀ row∈rows,row.length=r+1) :
    rows=natAffineRows
      (fun x : Fin n × Fin r => natMatrixEntry rows x.1.val (x.2.val+1))
      (fun i : Fin n => natMatrixEntry rows i.val 0) := by
  apply (nat_matrix_reconstruction rows n (r+1) hRows hCols).trans
  unfold natAffineRows
  apply congrArg List.ofFn
  funext i
  rw [List.ofFn_succ]
  rfl
lemma nat_linear_rows_reconstruction (rows : NatMatrixData) (n m : ℕ)
    (hRows : rows.length=n) (hCols : ∀ row∈rows,row.length=m) :
    rows=natLinearRows (fun x : Fin n × Fin m => natMatrixEntry rows x.1.val x.2.val) :=
  nat_matrix_reconstruction rows n m hRows hCols
def affineParameterOfRows (rows : NatMatrixData) (n r : ℕ) : Fin n × Fin (r+1) → ℕ :=
  fun x => Fin.lastCases (natMatrixEntry rows x.1.val 0)
    (fun j : Fin r => natMatrixEntry rows x.1.val (j.val+1)) x.2
lemma affine_parameter_rows_reconstruction (rows : NatMatrixData) (n r : ℕ)
    (hRows : rows.length=n) (hCols : ∀ row∈rows,row.length=r+1) :
    rows=natAffineRows
      (fun x : Fin n × Fin r => affineParameterOfRows rows n r (x.1,x.2.castSucc))
      (fun i : Fin n => affineParameterOfRows rows n r (i,Fin.last r)) := by
  simp only [affineParameterOfRows,Fin.lastCases_castSucc,Fin.lastCases_last]
  exact nat_affine_rows_reconstruction rows n r hRows hCols
lemma affine_parameter_rows_bound (rows : NatMatrixData) (n r B : ℕ)
    (hBound : ∀ row∈rows,∀ a∈row,a ≤ B) :
    ∀ x,affineParameterOfRows rows n r x ≤ B := by
  rintro ⟨i,j⟩
  dsimp only [affineParameterOfRows]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simpa only [Fin.lastCases_last] using nat_matrix_entry_bound rows B hBound i.val 0
  · simpa only [Fin.lastCases_castSucc] using nat_matrix_entry_bound rows B hBound i.val (k.val+1)
end APSCounting893.Main
end Component_56

section Component_57
set_option autoImplicit false
namespace APSCounting893.Main.RationalReduction
@[simp] lemma rank_pair_general (c w v : Word) :
    rank (pairWord (pairWord c w) v)=(rawReductionChoice w).1 := by
  simp only [rank,choice_pair]
@[simp] lemma source_rows_pair_general (c w v : Word) :
    sourceRows (pairWord (pairWord c w) v)=(rawReductionChoice w).2 := by
  simp only [sourceRows,choice_pair]
lemma rank_code (c v rest : Word) (r : ℕ) (rows : NatMatrixData) :
    rank (pairWord (pairWord c (encodeNat r++encodeList (encodeList encodeNat) rows++rest)) v)=r := by
  simpa only [rank,choice_pair] using congrArg Prod.fst (raw_reduction_choice_code r rows rest)
lemma source_rows_code (c v rest : Word) (r : ℕ) (rows : NatMatrixData) :
    sourceRows (pairWord (pairWord c (encodeNat r++encodeList (encodeList encodeNat) rows++rest)) v)=rows := by
  simpa only [sourceRows,choice_pair] using congrArg Prod.snd (raw_reduction_choice_code r rows rest)
lemma output_count_code {n : ℕ} (C : ArithmeticCircuit n) (w v : Word) :
    outputCount (pairWord (pairWord C.encode w) v)=C.outputs.length := by
  simp [outputCount,ArithmeticCircuit.fullRaw]
lemma degree_code {n : ℕ} (C : ArithmeticCircuit n) (w v : Word) :
    degree (pairWord (pairWord C.encode w) v)=2^C.gates.length := by
  simp [degree,ArithmeticCircuit.fullRaw]
lemma circuit_arity_code {n : ℕ} (C : ArithmeticCircuit n) (w v : Word) :
    (circuit (pairWord (pairWord C.encode w) v)).1=n := by
  simp [ArithmeticCircuit.fullRaw]
lemma restricted_code (O : RationalReductionCircuitInterface) {n r : ℕ}
    (C : ArithmeticCircuit n) (a : Fin n × Fin r → ℕ) (b : Fin n → ℕ)
    (w v : Word) (h : rawReductionChoice w=(r,natAffineRows a b))
    (hr : r ≤ C.encode.length) :
    restricted O (pairWord (pairWord C.encode w) v)=
      (rationalAffineInputCircuit C (fun x => (a x : ℚ)) (fun i => (b i : ℚ))).encode := by
  apply O.restrictedCode _ n r C a b
  · simp [unframe_pairWord]
  · simpa [unframe_pairWord,dropFrame_pairWord]
  · exact hr
lemma projected_code (O : RationalReductionCircuitInterface) {n q p : ℕ}
    (C : ArithmeticCircuit n) (w v : Word)
    (B : ArithmeticCircuit q) (a : Fin p ×
      Fin B.outputs.length → ℕ)
    (hR : restricted O (pairWord (pairWord C.encode w) v)=B.encode)
    (hA : projectionRows (pairWord (pairWord C.encode w) v)=natLinearRows a) :
    projected O (pairWord (pairWord C.encode w) v)=
      (rationalLinearOutputCircuit B (fun x => (a x : ℚ))).encode := by
  unfold projected
  rw [hR,dropFrame_pairWord]
  apply O.projectedCode _ q _ B a
  · exact unframe_pairWord ..
  · simpa only [dropFrame_pairWord] using
      (show rawProjectionChoice v=natLinearRows a from by
        simpa only [projection_rows_pair] using hA)
end APSCounting893.Main.RationalReduction
end Component_57

section Component_58
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
lemma natural_bits_length_le_value (a : ℕ) : a.bits.length ≤ a := by
  simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr (Nat.lt_two_pow_self (n := a))
lemma encode_nat_word_length (a : ℕ) : (encodeNat a).length=2*a.bits.length+1 := by
  simp only [encodeNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega
lemma flatmap_word_length_bound {α : Type} (f : α → Word) (xs : List α) (B : ℕ)
    (hBound : ∀ a∈xs,(f a).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length*B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hBound a (by simp)
    have ht := ih (fun b hb => hBound b (by simp [hb]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega
lemma encode_list_word_length_bound {α : Type} (f : α → Word) (xs : List α) (t B : ℕ)
    (hLength : xs.length ≤ t) (hBound : ∀ a∈xs,(f a).length ≤ B) :
    (encodeList f xs).length ≤ 2*t+1+t*B := by
  have hb := natural_bits_length_le_value xs.length
  have hf := (flatmap_word_length_bound f xs B hBound).trans (Nat.mul_le_mul_right B hLength)
  simp only [encodeList,List.length_append,encode_nat_word_length]
  omega
lemma nat_matrix_word_length_bound (rows : NatMatrixData) (t : ℕ) (ht : 1 ≤ t)
    (hRows : rows.length ≤ t) (hCols : ∀ row∈rows,row.length ≤ t)
    (hBits : ∀ row∈rows,∀ a∈row,a.bits.length ≤ t^2) :
    (encodeList (encodeList encodeNat) rows).length ≤ 9*t^4 := by
  have hRow (row : List ℕ) (hr : row∈rows) :
      (encodeList encodeNat row).length ≤ 2*t+1+t*(2*t^2+1) := by
    apply encode_list_word_length_bound encodeNat row t (2*t^2+1) (hCols row hr)
    intro a ha
    rw [encode_nat_word_length]
    have h := hBits row hr a ha
    omega
  have h := encode_list_word_length_bound (encodeList encodeNat) rows t
    (2*t+1+t*(2*t^2+1)) hRows hRow
  have h1 : t ≤ t^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 4 by decide)
  have h2 : t^2 ≤ t^4 := Nat.pow_le_pow_right ht (by decide)
  have h0 : 1 ≤ t^4 := Nat.one_le_pow _ _ ht
  calc
    _ ≤ 2*t+1+t*(2*t+1+t*(2*t^2+1)) := h
    _ = 2*t^4+3*t^2+3*t+1 := by ring
    _ ≤ 9*t^4 := by omega
lemma reduction_choice_word_length_bound (r : ℕ) (rows : NatMatrixData) (t : ℕ) (ht : 1 ≤ t)
    (hr : r ≤ t) (hRows : rows.length ≤ t) (hCols : ∀ row∈rows,row.length ≤ t)
    (hBits : ∀ row∈rows,∀ a∈row,a.bits.length ≤ t^2) :
    (encodeNat r++encodeList (encodeList encodeNat) rows).length ≤ 12*t^4 := by
  have hm := nat_matrix_word_length_bound rows t ht hRows hCols hBits
  have hb := (natural_bits_length_le_value r).trans hr
  have h1 : t ≤ t^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right ht (show 1 ≤ 4 by decide)
  simp only [List.length_append,encode_nat_word_length]
  omega
lemma padded_word_length (w : Word) (L : ℕ) (h : w.length ≤ L) :
    (w++List.replicate (L-w.length) false).length=L := by
  simp only [List.length_append,List.length_replicate]
  omega
end APSCounting893.Main
end Component_58

section Component_59
set_option autoImplicit false
namespace APSCounting893.Main
lemma dimension_eq_iff_adjacent_thresholds {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C) (k : ℕ) :
    RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
      ((k : ℕ∞) : WithBot ℕ∞) ↔
      ModularJacobianCertificate C k ∧ ¬ModularJacobianCertificate C (k+1) := by
  obtain ⟨r,hDimension,hCertificates⟩:=bounded_modular_dimension_certificates C hValid
  rw [hDimension,←hCertificates k,←hCertificates (k+1)]
  constructor
  · intro h
    have hr : r=k := by exact_mod_cast h
    omega
  · intro h
    have hr : r=k := by omega
    rw [hr]
end APSCounting893.Main
end Component_59

section Component_60
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma encodeNat_length_pos (n : ℕ) : 0<(encodeNat n).length := by
  simp [encodeNat]

lemma arithmeticGate_encode_length_pos {n : ℕ} (g : ArithmeticGate n) : 0<g.encode.length := by
  cases g <;> simp [ArithmeticGate.encode,encodeNat]

lemma gates_length_le_flatMap_encode {n : ℕ} (gs : List (ArithmeticGate n)) :
    gs.length≤(gs.flatMap ArithmeticGate.encode).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg:=arithmeticGate_encode_length_pos g
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

lemma circuit_gates_length_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.gates.length≤C.encode.length := by
  have hh:=gates_length_le_flatMap_encode C.gates
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma output_count_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.outputs.length≤C.encode.length := by
  have hh : C.outputs.length≤(C.outputs.flatMap encodeNat).length := by
    induction C.outputs with
    | nil => rfl
    | cons o os ih =>
      have ho:=encodeNat_length_pos o
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma ReducedCircuit.dimension_le_encode (I : ReducedCircuit) : I.n+1≤I.C.encode.length := by
  rw [←I.outputCount]
  exact output_count_le_encode I.C

end APSCounting893.Main
end Component_60

section Component_61
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
lemma affine_reduction_box_bits (N r g : ℕ) (hr : r ≤ N) (hg : g ≤ N) :
    (r*2^g).bits.length ≤ (N+1)^2 := by
  have hR : r < 2^N := hr.trans_lt (Nat.lt_two_pow_self (n := N))
  have hG : 2^g ≤ 2^N := Nat.pow_le_pow_right (by decide) hg
  have hStrict : r*2^g < 2^(N+N) := by
    calc
      _ ≤ r*2^N := Nat.mul_le_mul_left r hG
      _ < 2^N*2^N := Nat.mul_lt_mul_of_pos_right hR (pow_pos (by decide) _)
      _ = _ := (pow_add 2 N N).symm
  have hBits : (r*2^g).bits.length ≤ N+N := by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hStrict
  exact hBits.trans (by nlinarith)
lemma projection_reduction_box_bits (N r g : ℕ) (hr : r ≤ N) (hg : g ≤ N) :
    ((r+1)*(2^g)^r).bits.length ≤ (N+1)^2 := by
  have hR : r+1 < 2^(N+1) :=
    (Nat.add_le_add_right hr 1).trans_lt (Nat.lt_two_pow_self (n := N+1))
  have hG : (2^g)^r ≤ 2^(N*N) := by
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hg hr)
  have hStrict : (r+1)*(2^g)^r < 2^(N+1+N*N) := by
    calc
      _ ≤ (r+1)*2^(N*N) := Nat.mul_le_mul_left (r+1) hG
      _ < 2^(N+1)*2^(N*N) := Nat.mul_lt_mul_of_pos_right hR (pow_pos (by decide) _)
      _ = _ := (pow_add 2 (N+1) (N*N)).symm
  have hBits : ((r+1)*(2^g)^r).bits.length ≤ N+1+N*N := by
    simpa only [Nat.size_eq_bits_len] using Nat.size_le.mpr hStrict
  exact hBits.trans (by nlinarith)
lemma natural_bits_mono {a B : ℕ} (h : a ≤ B) : a.bits.length ≤ B.bits.length := by
  simpa only [Nat.size_eq_bits_len] using Nat.size_le_size h
lemma circuit_gates_plus_one_le_encode {n : ℕ} (C : ArithmeticCircuit n) :
    C.gates.length+1 ≤ C.encode.length := by
  have hG := gates_length_le_flatMap_encode C.gates
  have hN := encodeNat_length_pos n
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega
lemma compact_circuit_arity_le_encode {n : ℕ} (C : ArithmeticCircuit n)
    (h : n ≤ C.gates.length+1) : n ≤ C.encode.length :=
  h.trans (circuit_gates_plus_one_le_encode C)
lemma rational_image_dimension_bounds {n r : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hDim : RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
      ((r : ℕ∞) : WithBot ℕ∞)) :
    r ≤ n ∧ r ≤ C.outputs.length := by
  have hCert := ((dimension_eq_iff_adjacent_thresholds C hValid r).mp hDim).1
  obtain ⟨o,v,ho,hv,hRest⟩ := hCert
  exact ⟨by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective v hv,
    by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective o ho⟩
end APSCounting893.Main
end Component_61

section Component_62
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main
lemma nat_affine_rows_lengths {n m : ℕ} (a : Fin m × Fin n → ℕ) (b : Fin m → ℕ) :
    (natAffineRows a b).length=m ∧ ∀ row∈natAffineRows a b,row.length=n+1 := by
  constructor
  · exact List.length_ofFn ..
  · intro row h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp
lemma nat_linear_rows_lengths {n m : ℕ} (a : Fin m × Fin n → ℕ) :
    (natLinearRows a).length=m ∧ ∀ row∈natLinearRows a,row.length=n := by
  constructor
  · exact List.length_ofFn ..
  · intro row h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp
lemma nat_affine_rows_entry_bound {n m : ℕ} (a : Fin m × Fin n → ℕ) (b : Fin m → ℕ)
    (B : ℕ) (ha : ∀ x,a x ≤ B) (hb : ∀ i,b i ≤ B) :
    ∀ row∈natAffineRows a b,∀ x∈row,x ≤ B := by
  intro row hRow x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hRow
  rcases List.mem_cons.mp hx with rfl|hx
  · exact hb i
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact ha (i,j)
lemma nat_linear_rows_entry_bound {n m : ℕ} (a : Fin m × Fin n → ℕ)
    (B : ℕ) (ha : ∀ x,a x ≤ B) :
    ∀ row∈natLinearRows a,∀ x∈row,x ≤ B := by
  intro row hRow x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hRow
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  exact ha (i,j)
lemma affine_reduction_parameter_padding {n r : ℕ} (a : Fin n × Fin r → ℕ) (b : Fin n → ℕ)
    (N g : ℕ) (hn : n ≤ N) (hr : r ≤ N) (hg : g ≤ N)
    (ha : ∀ x,a x ≤ r*2^g) (hb : ∀ i,b i ≤ r*2^g) :
    ∃ rest : Word,
      (encodeNat r++encodeList (encodeList encodeNat) (natAffineRows a b)++rest).length=
        polyBound 16 4 N := by
  obtain ⟨hRows,hCols⟩ := nat_affine_rows_lengths a b
  have hEntry := nat_affine_rows_entry_bound a b (r*2^g) ha hb
  have hBits := affine_reduction_box_bits N r g hr hg
  have hLen := reduction_choice_word_length_bound r (natAffineRows a b) (N+1) (by omega)
    (by omega) (by omega) (fun row hrow => by rw [hCols row hrow];omega)
    (fun row hrow x hx => (natural_bits_mono (hEntry row hrow x hx)).trans hBits)
  have hBound : (encodeNat r++encodeList (encodeList encodeNat) (natAffineRows a b)).length≤
      polyBound 16 4 N := hLen.trans (Nat.mul_le_mul_right _ (by decide : 12 ≤ 16))
  refine ⟨List.replicate (polyBound 16 4 N-
    (encodeNat r++encodeList (encodeList encodeNat) (natAffineRows a b)).length) false,?_⟩
  simp only [List.length_append,List.length_replicate] at *
  omega
lemma projection_reduction_parameter_padding {r m : ℕ}
    (a : Fin (r+1) × Fin m → ℕ) (N M g : ℕ)
    (hr : r ≤ N) (hm : m ≤ N) (hg : g ≤ N) (hNM : N ≤ M)
    (ha : ∀ x,a x ≤ (r+1)*(2^g)^r) :
    ∃ rest : Word,
      (encodeList (encodeList encodeNat) (natLinearRows a)++rest).length=polyBound 16 4 M := by
  obtain ⟨hRows,hCols⟩ := nat_linear_rows_lengths a
  have hEntry := nat_linear_rows_entry_bound a ((r+1)*(2^g)^r) ha
  have hBits := projection_reduction_box_bits N r g hr hg
  have hLen := nat_matrix_word_length_bound (natLinearRows a) (N+1) (by omega)
    (by omega) (fun row hrow => by rw [hCols row hrow];omega)
    (fun row hrow x hx => (natural_bits_mono (hEntry row hrow x hx)).trans hBits)
  have hClock : polyBound 16 4 N ≤ polyBound 16 4 M :=
    Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 4)
  have hBound : (encodeList (encodeList encodeNat) (natLinearRows a)).length≤polyBound 16 4 M :=
    (hLen.trans (Nat.mul_le_mul_right _ (by decide : 9 ≤ 16))).trans hClock
  exact ⟨List.replicate (polyBound 16 4 M-
    (encodeList (encodeList encodeNat) (natLinearRows a)).length) false,padded_word_length _ _ hBound⟩
end APSCounting893.Main
end Component_62

section Component_63
set_option autoImplicit false
namespace APSCounting893.Main
lemma reduction_index_padding (i N M : ℕ) (hi : i ≤ N) (hNM : N ≤ M) :
    ∃ rest : Word,(encodeNat i++rest).length=polyBound 16 4 M := by
  have hBits : i.bits.length ≤ N := (natural_bits_length_le_value i).trans hi
  have hLen : (encodeNat i).length ≤ 16*(M+1)^4 := by
    rw [encode_nat_word_length]
    have hPos : 1 ≤ M+1 := by omega
    have hPow : M+1 ≤ (M+1)^4 := Nat.le_self_pow (by omega) _
    omega
  exact ⟨List.replicate (polyBound 16 4 M-(encodeNat i).length) false,
    padded_word_length _ _ hLen⟩
lemma reduction_empty_source_padding (r N : ℕ) (hr : r ≤ N) :
    ∃ rest : Word,
      (encodeNat r++encodeList (encodeList encodeNat) []++rest).length=polyBound 16 4 N := by
  have h := affine_reduction_parameter_padding
    (n:=0) (r:=r) (fun x => Fin.elim0 x.1) (fun i => Fin.elim0 i)
    N 0 (by omega) hr (by omega) (fun x => Fin.elim0 x.1) (fun i => Fin.elim0 i)
  simpa [natAffineRows] using h
end APSCounting893.Main
end Component_63

section Component_64

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma evaluation_substitution {K : Type} [Field K] {n m : ℕ}
    (F : PolynomialMap K n m) (p : Polynomials K m) (x : Affine K n) :
    eval x (eval₂Hom MvPolynomial.C F p) = eval (evaluate F x) p := by
  have heq : (eval x).comp (eval₂Hom MvPolynomial.C F) = eval (evaluate F x) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp [evaluate]
  exact RingHom.congr_fun heq p

lemma image_vanishingIdeal_eq_kernel {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    vanishingIdeal K (Set.range (evaluate F)) = RingHom.ker (eval₂Hom MvPolynomial.C F) := by
  ext p
  constructor
  · intro hp
    rw [RingHom.mem_ker]
    apply MvPolynomial.funext
    intro x
    rw [evaluation_substitution]
    simpa only [map_zero, aeval_def, Algebra.algebraMap_self, eval₂_id] using
      hp (evaluate F x) (Set.mem_range_self x)
  · intro hp y hy
    obtain ⟨x, rfl⟩ := hy
    rw [RingHom.mem_ker] at hp
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id, ← evaluation_substitution, hp, map_zero]

lemma hasAPS_iff_annihilator {n m : ℕ} (F : PolynomialMap ℂ n m) :
    hasAPS F ↔ ∀ p ∈ annihilator F, eval (0 : Affine ℂ m) p = 0 := by
  unfold hasAPS imageClosure RSCapacity.zClosure
  rw [image_vanishingIdeal_eq_kernel]
  rfl

lemma isAlgSet_zeroLocus {K : Type} [Field K] {n : ℕ}
    (I : Ideal (Polynomials K n)) : RSCapacity.IsAlgSet (zeroLocus K I) := by
  refine ⟨I, ?_⟩
  ext x
  simp only [mem_zeroLocus_iff, RSCapacity.zeroSet, Set.mem_setOf_eq,
    aeval_def, Algebra.algebraMap_self, eval₂_id, SetLike.mem_coe]

lemma isAlgSet_eq_zeroLocus {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : RSCapacity.IsAlgSet X) :
    X = zeroLocus K (vanishingIdeal K X) := by
  apply Set.Subset.antisymm (zeroLocus_vanishingIdeal_le X)
  obtain ⟨S, rfl⟩ := hX
  intro x hx p hp
  have hv : p ∈ vanishingIdeal K (RSCapacity.zeroSet S) := by
    intro y hy
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hy p hp
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hx p hv

lemma irreducibleAffine_ideal_prime {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hX : IrreducibleAffine X) :
    (vanishingIdeal K X).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro htop
    obtain ⟨x, hx⟩ := hX.1
    have hone : (1 : Polynomials K n) ∈ vanishingIdeal K X := by rw [htop]; trivial
    have := hone x hx
    simpa using this
  · intro p q hpq
    let A := RSCapacity.zeroSet ({p} : Set (Polynomials K n))
    let B := RSCapacity.zeroSet ({q} : Set (Polynomials K n))
    have hAB : X ⊆ A ∪ B := by
      intro x hx
      have hprod : eval x p * eval x q = 0 := by
        simpa only [map_mul, aeval_def, Algebra.algebraMap_self, eval₂_id] using hpq x hx
      rcases mul_eq_zero.mp hprod with hp | hq
      · left; simpa [A, RSCapacity.zeroSet] using hp
      · right; simpa [B, RSCapacity.zeroSet] using hq
    rcases hX.2.2 A B ⟨{p}, rfl⟩ ⟨{q}, rfl⟩ hAB with hA | hB
    · left
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hA hx) p (Set.mem_singleton p)
    · right
      intro x hx
      simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using (hB hx) q (Set.mem_singleton q)

lemma prime_ideal_irreducibleAffine {K : Type} [Field K] {n : ℕ}
    {X : Set (Affine K n)} (hne : X.Nonempty) (hclosed : RSCapacity.IsAlgSet X)
    (hprime : (vanishingIdeal K X).IsPrime) : IrreducibleAffine X := by
  classical
  refine ⟨hne, hclosed, ?_⟩
  intro A B hA hB hAB
  by_cases hXA : X ⊆ A
  · exact Or.inl hXA
  by_cases hXB : X ⊆ B
  · exact Or.inr hXB
  obtain ⟨x, hx, hxA⟩ := Set.not_subset.mp hXA
  obtain ⟨y, hy, hyB⟩ := Set.not_subset.mp hXB
  rw [isAlgSet_eq_zeroLocus hA] at hxA
  rw [isAlgSet_eq_zeroLocus hB] at hyB
  simp only [mem_zeroLocus_iff, not_forall, exists_prop] at hxA hyB
  obtain ⟨p, hpA, hpx⟩ := hxA
  obtain ⟨q, hqB, hqy⟩ := hyB
  have hpq : p * q ∈ vanishingIdeal K X := by
    intro z hz
    rcases hAB hz with hzA | hzB
    · simp only [map_mul, hpA z hzA, zero_mul]
    · simp only [map_mul, hqB z hzB, mul_zero]
  rcases hprime.mem_or_mem hpq with hpX | hqX
  · exact (hpx (hpX x hx)).elim
  · exact (hqy (hqX y hy)).elim

lemma vanishingIdeal_zClosure {K : Type} [Field K] {n : ℕ} (X : Set (Affine K n)) :
    vanishingIdeal K (RSCapacity.zClosure X) = vanishingIdeal K X := by
  apply le_antisymm
  · exact vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X)
  · intro p hp x hx
    exact hx p hp

lemma irreducibleAffine_imageClosure {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) : IrreducibleAffine (imageClosure F) := by
  apply prime_ideal_irreducibleAffine
  · exact ⟨evaluate F 0, zeroLocus_vanishingIdeal_le _ (Set.mem_range_self 0)⟩
  · exact isAlgSet_zeroLocus _
  · unfold imageClosure
    rw [vanishingIdeal_zClosure, image_vanishingIdeal_eq_kernel]
    exact RingHom.ker_isPrime _

noncomputable def coordinatePullback {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Polynomials K m →+* CoordinateRing X :=
  (Ideal.Quotient.mk (vanishingIdeal K X)).comp (eval₂Hom MvPolynomial.C F)

noncomputable def coordinatePullbackAlgebra {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) :
    Algebra (Polynomials K m) (CoordinateRing X) := (coordinatePullback X F).toAlgebra

lemma finiteMorphism_module_finite {K : Type} [Field K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m) (hfinite : FiniteMorphism X F) :
    letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
    Module.Finite (Polynomials K m) (CoordinateRing X) := by
  classical
  letI : Algebra (Polynomials K m) (CoordinateRing X) := coordinatePullbackAlgebra X F
  have halg : algebraMap (Polynomials K m) (CoordinateRing X) = coordinatePullback X F := rfl
  obtain ⟨s, generators, hgen⟩ := hfinite
  let g : Fin s → CoordinateRing X := fun i => Ideal.Quotient.mk _ (generators i)
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range g, Set.finite_range g, ?_⟩
  rw [Submodule.eq_top_iff']
  intro b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨coefficients, hcoeff⟩ := hgen p
  have hz : p - ∑ i : Fin s, (eval₂Hom MvPolynomial.C F (coefficients i)) * generators i ∈
      vanishingIdeal K X := by
    intro x hx
    simp only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_sub, map_sum, map_mul,
      evaluation_substitution, sub_eq_zero]
    exact hcoeff x hx
  have heq : Ideal.Quotient.mk (vanishingIdeal K X) p =
      ∑ i : Fin s, coefficients i • g i := by
    apply sub_eq_zero.mp
    have h := (Ideal.Quotient.eq_zero_iff_mem).mpr hz
    simpa only [map_sub, map_sum, map_mul, Algebra.smul_def,
      halg, coordinatePullback, RingHom.comp_apply, g] using h
  rw [heq]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma coordinatePullback_injective_of_dominant {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (X : Set (Affine K n)) (F : PolynomialMap K n m)
    (hdom : RSCapacity.zClosure (evaluate F '' X) = Set.univ) :
    Function.Injective (coordinatePullback X F) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  apply le_antisymm ?_ bot_le
  intro p hp
  have hz : eval₂Hom MvPolynomial.C F p ∈ vanishingIdeal K X :=
    Ideal.Quotient.eq_zero_iff_mem.mp hp
  have hpI : p ∈ vanishingIdeal K (evaluate F '' X) := by
    rintro y ⟨x, hx, rfl⟩
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, evaluation_substitution] using hz x hx
  rw [Ideal.mem_bot]
  apply MvPolynomial.funext
  intro y
  have hy : y ∈ RSCapacity.zClosure (evaluate F '' X) := by rw [hdom]; trivial
  simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, map_zero] using hy p hpI

noncomputable def hahnValuationRing : ValuationSubring PuiseuxAmbient :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ ℂ)).valuationSubring

lemma constant_in_hahnValuationRing (c : ℂ) : HahnSeries.C c ∈ hahnValuationRing := by
  change 0 ≤ (HahnSeries.single (0 : ℚ) c).orderTop
  exact HahnSeries.orderTop_single_le

lemma positive_series_relation {m : ℕ} (p : Polynomials ℂ m)
    (y : Affine PuiseuxAmbient m) (hy : ∀ i, 0 < (y i).orderTop)
    (hrel : MvPolynomial.eval₂ HahnSeries.C y p = 0) :
    eval (0 : Affine ℂ m) p = 0 := by
  classical
  let V := hahnValuationRing
  let c0 : ℂ →+* V :=
    { toFun := fun c => ⟨HahnSeries.C c, constant_in_hahnValuationRing c⟩
      map_zero' := Subtype.ext (HahnSeries.C.map_zero)
      map_one' := Subtype.ext (HahnSeries.C.map_one)
      map_add' := fun a b => Subtype.ext (HahnSeries.C.map_add a b)
      map_mul' := fun a b => Subtype.ext (HahnSeries.C.map_mul a b) }
  let z : Fin m → V := fun i => ⟨y i, le_of_lt (hy i)⟩
  have hz : MvPolynomial.eval₂ c0 z p = 0 := by
    apply Subtype.val_injective
    change V.subtype (MvPolynomial.eval₂ c0 z p) = 0
    rw [MvPolynomial.hom_eval₂]
    exact hrel
  let res := IsLocalRing.residue V
  have hzi (i : Fin m) : res (z i) = 0 := by
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply (Valuation.mem_maximalIdeal_iff (v := AddValuation.toValuation (HahnSeries.addVal ℚ ℂ))).mpr
    exact hy i
  let phi : ℂ →+* IsLocalRing.ResidueField V := res.comp c0
  have heq : MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p = 0 := by
    have h := congrArg res hz
    rw [MvPolynomial.hom_eval₂] at h
    simpa only [hzi, map_zero] using h
  apply phi.injective
  rw [map_zero]
  have hmap : phi (eval (0 : Affine ℂ m) p) = MvPolynomial.eval₂ phi (fun _ : Fin m => 0) p := by
    simpa only [RingHom.comp_id, Pi.zero_apply, map_zero, eval₂_id] using
      (MvPolynomial.hom_eval₂ p (RingHom.id ℂ) phi (0 : Affine ℂ m))
  exact hmap.trans heq

lemma approximateVanishing_implies_hasAPS {n m : ℕ} (F : PolynomialMap ℂ n m)
    (hF : (approximateVanishing F).Nonempty) : hasAPS F := by
  rw [hasAPS_iff_annihilator]
  obtain ⟨x, hx⟩ := hF
  intro p hp
  apply positive_series_relation p (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) hx.2
  have heq : (MvPolynomial.eval₂Hom HahnSeries.C x).comp (MvPolynomial.eval₂Hom MvPolynomial.C F) =
      MvPolynomial.eval₂Hom HahnSeries.C (fun j => MvPolynomial.eval₂ HahnSeries.C x (F j)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simp
  have hp0 : MvPolynomial.eval₂Hom MvPolynomial.C F p = 0 := hp
  have h := RingHom.congr_fun heq p
  rw [RingHom.comp_apply, hp0, map_zero] at h
  exact h.symm

end APSCounting893.Main
end Component_64

section Component_65
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def coefficientFunctional {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) : MvPolynomial σ K :=
  AddMonoidAlgebra.map φ.toAddMonoidHom p

lemma coefficientFunctional_coeff {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) (e : σ →₀ ℕ) :
    (coefficientFunctional φ p).coeff e = φ (p.coeff e) := rfl

lemma coefficientFunctional_degree_le {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) :
    (coefficientFunctional φ p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  apply MvPolynomial.le_totalDegree
  apply MvPolynomial.mem_support_iff.mpr
  intro h
  have hq := MvPolynomial.mem_support_iff.mp he
  rw [coefficientFunctional_coeff,h,map_zero] at hq
  exact hq rfl

lemma coefficientFunctional_sum_monomials {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) :
    coefficientFunctional φ p = ∑ e ∈ p.support, MvPolynomial.monomial e (φ (p.coeff e)) := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [coefficientFunctional_coeff,MvPolynomial.coeff_sum]
  by_cases he : e ∈ p.support
  · simp [MvPolynomial.coeff_monomial,he]
  · have hzero := MvPolynomial.notMem_support_iff.mp he
    simp [MvPolynomial.coeff_monomial,he,hzero]

lemma coefficientFunctional_eval {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) (x : σ → K) :
    MvPolynomial.eval x (coefficientFunctional φ p) =
      φ (MvPolynomial.eval (fun j => algebraMap K E (x j)) p) := by
  classical
  rw [coefficientFunctional_sum_monomials]
  conv_rhs => rw [MvPolynomial.eval_eq]
  simp only [MvPolynomial.eval_sum,MvPolynomial.eval_monomial,map_sum]
  apply Finset.sum_congr rfl
  intro e he
  have hmul : p.coeff e * e.prod (fun j k => algebraMap K E (x j)^k) =
      (e.prod (fun j k => x j^k)) • p.coeff e := by
    rw [Algebra.smul_def,map_finsuppProd]
    simp only [map_pow]
    exact mul_comm _ _
  change φ (p.coeff e) * e.prod (fun j k => x j^k) =
    φ (p.coeff e * e.prod (fun j k => algebraMap K E (x j)^k))
  rw [hmul,map_smul,smul_eq_mul,mul_comm]

lemma exists_base_coefficient_certificate {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (p : MvPolynomial σ E) (hp : p ≠ 0) :
    ∃ q : MvPolynomial σ K, q ≠ 0 ∧ q.totalDegree ≤ p.totalDegree ∧
      ∀ x : σ → K, MvPolynomial.eval x q ≠ 0 →
        MvPolynomial.eval (fun j => algebraMap K E (x j)) p ≠ 0 := by
  classical
  have hex : ∃ e, p.coeff e ≠ 0 := by
    by_contra hh
    push_neg at hh
    apply hp
    ext e
    exact hh e
  obtain ⟨e,he⟩ := hex
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K he
  refine ⟨coefficientFunctional φ p,?_,coefficientFunctional_degree_le φ p,?_⟩
  · intro h
    have hh := congrArg (MvPolynomial.coeff e) h
    rw [coefficientFunctional_coeff,hφ,MvPolynomial.coeff_zero] at hh
    exact one_ne_zero hh
  · intro x hx hpx
    rw [coefficientFunctional_eval,hpx,map_zero] at hx
    exact hx rfl

lemma exists_base_point_eval_ne_zero {K E σ : Type} [Field K] [Infinite K] [Field E] [Algebra K E]
    (p : MvPolynomial σ E) (hp : p ≠ 0) :
    ∃ x : σ → K, MvPolynomial.eval (fun j => algebraMap K E (x j)) p ≠ 0 := by
  classical
  obtain ⟨q,hq,hdegree,hgood⟩ := exists_base_coefficient_certificate (K := K) p hp
  have hex : ∃ x : σ → K, MvPolynomial.eval x q ≠ 0 := by
    by_contra hh
    push Not at hh
    apply hq
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using hh x
  obtain ⟨x,hx⟩ := hex
  exact ⟨x,hgood x hx⟩

end APSCounting893.Main
end Component_65

section Component_66
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
open MvPolynomial
lemma coefficientFunctional_add {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p q : MvPolynomial σ E) :
    coefficientFunctional φ (p+q)=coefficientFunctional φ p+coefficientFunctional φ q := by
  ext d
  simp only [coefficientFunctional_coeff,coeff_add,map_add]
lemma coefficientFunctional_monomial {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (d : σ →₀ ℕ) (c : E) :
    coefficientFunctional φ (monomial d c)=monomial d (φ c) := by
  classical
  ext e
  simp only [coefficientFunctional_coeff,coeff_monomial]
  split_ifs <;> simp only [map_zero]
lemma coefficientFunctional_mul_map {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (p : MvPolynomial σ E) (q : MvPolynomial σ K) :
    coefficientFunctional φ (p*MvPolynomial.map (algebraMap K E) q)=
      coefficientFunctional φ p*q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    simp only [add_mul,coefficientFunctional_add,h₁,h₂]
  | monomial d c =>
    induction q using MvPolynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      simp only [map_add,mul_add,coefficientFunctional_add,h₁,h₂]
    | monomial e a =>
      simp only [MvPolynomial.map_monomial,monomial_mul,coefficientFunctional_monomial]
      congr 1
      have h := φ.map_smul a c
      simpa only [Algebra.smul_def,smul_eq_mul,mul_comm,Algebra.algebraMap_self,RingHom.id_apply] using h
lemma coefficientFunctional_C {K E σ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (c : E) :
    coefficientFunctional φ (MvPolynomial.C c : MvPolynomial σ E)=MvPolynomial.C (φ c) := by
  exact coefficientFunctional_monomial φ 0 c
lemma coefficientFunctional_substitution {K E σ τ : Type} [Field K] [Field E] [Algebra K E]
    (φ : E →ₗ[K] K) (F : σ → MvPolynomial τ K) (p : MvPolynomial σ E) :
    coefficientFunctional φ
      (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.map (algebraMap K E) (F i)) p)=
      MvPolynomial.eval₂Hom MvPolynomial.C F (coefficientFunctional φ p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval₂Hom_C,coefficientFunctional_C]
  | add p q hp hq => simp only [map_add,coefficientFunctional_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,eval₂Hom_X',coefficientFunctional_mul_map,hp]
    rw [show p*X i=p*MvPolynomial.map (algebraMap K E) (X i) by rw [map_X],
      coefficientFunctional_mul_map,map_mul,eval₂Hom_X']
end APSCounting893.Main
end Component_66

section Component_67
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma origin_image_closure_iff_relations {K : Type} [Field K] [Infinite K] {n m : ℕ}
    (F : PolynomialMap K n m) :
    (0 : Affine K m) ∈ imageClosure F ↔
      ∀ p : Polynomials K m, MvPolynomial.eval₂Hom MvPolynomial.C F p=0 →
        MvPolynomial.eval (0 : Affine K m) p=0 := by
  unfold imageClosure RSCapacity.zClosure
  rw [image_vanishingIdeal_eq_kernel]
  rfl

lemma polynomial_image_evaluate_base_change {K E : Type} [Field K] [Field E]
    (f : K →+* E) {n m : ℕ} (F : PolynomialMap K n m) (x : Affine K n) :
    evaluate (fun i => MvPolynomial.map f (F i)) (fun j => f (x j))=
      fun i => f (evaluate F x i) := by
  funext i
  simp only [evaluate,MvPolynomial.eval_map]
  exact (MvPolynomial.eval₂_comp f x (F i)).symm

lemma origin_image_closure_over_extension_iff_base_relations {K E : Type}
    [Field K] [Field E] [Infinite E] [Algebra K E] {n m : ℕ}
    (F : PolynomialMap K n m) :
    (0 : Affine E m) ∈ imageClosure (fun i => MvPolynomial.map (algebraMap K E) (F i)) ↔
      ∀ p : Polynomials K m, MvPolynomial.eval₂Hom MvPolynomial.C F p=0 →
        MvPolynomial.eval (0 : Affine K m) p=0 := by
  classical
  let f := algebraMap K E
  let G : PolynomialMap E n m := fun i => MvPolynomial.map f (F i)
  rw [origin_image_closure_iff_relations]
  constructor
  · intro h p hp
    have hMapped : MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.map f p)=0 := by
      have he := MvPolynomial.map_eval₂ f F p
      change MvPolynomial.map f (MvPolynomial.eval₂Hom MvPolynomial.C F p)=
        MvPolynomial.eval₂Hom MvPolynomial.C G (MvPolynomial.map f p) at he
      rw [←he,hp,map_zero]
    have hz := h (MvPolynomial.map f p) hMapped
    apply f.injective
    have he := MvPolynomial.eval₂_comp f (0 : Affine K m) p
    have hfZero : f ∘ (0 : Affine K m)=(0 : Affine E m) := by
      funext j
      exact map_zero f
    rw [hfZero] at he
    rw [MvPolynomial.eval_map,←he] at hz
    simpa only [map_zero] using hz
  · intro h p hp
    by_contra hz
    obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one K hz
    let q : Polynomials K m := coefficientFunctional φ p
    have hSub : MvPolynomial.eval₂Hom MvPolynomial.C F q=0 := by
      have he := coefficientFunctional_substitution φ F p
      rw [hp] at he
      rw [←he]
      ext d
      simp only [coefficientFunctional_coeff,coeff_zero,map_zero]
    have hq := h q hSub
    have hZero : (fun j : Fin m => algebraMap K E ((0 : Affine K m) j))=(0 : Affine E m) := by
      funext j
      exact map_zero _
    rw [show q=coefficientFunctional φ p from rfl,coefficientFunctional_eval,hZero,hφ] at hq
    exact one_ne_zero hq

lemma origin_image_closure_base_extension {K E : Type} [Field K] [Infinite K]
    [Field E] [Infinite E] [Algebra K E] {n m : ℕ} (F : PolynomialMap K n m) :
    (0 : Affine E m) ∈ imageClosure (fun i => MvPolynomial.map (algebraMap K E) (F i)) ↔
      (0 : Affine K m) ∈ imageClosure F :=
  (origin_image_closure_over_extension_iff_base_relations F).trans
    (origin_image_closure_iff_relations F).symm
end APSCounting893.Main
end Component_67

section Component_68
set_option autoImplicit false
namespace APSCounting893.Main
lemma rational_polynomial_aps_iff_complex {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) ℚ) :
    PolynomialAPS CoefficientPresentation.rational F ↔
      hasAPS (fun i => MvPolynomial.map (algebraMap ℚ ℂ) (F i)) := by
  have hAlg := origin_image_closure_base_extension (E:=AlgebraicClosure ℚ) F
  have hComplex := origin_image_closure_base_extension (E:=ℂ) F
  have hModel : PolynomialAPS CoefficientPresentation.rational F ↔
      (0 : Affine (AlgebraicClosure ℚ) m) ∈ imageClosure
        (fun i => MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (F i)) := by
    change (0 : Affine (AlgebraicClosure ℚ) m) ∈ RSCapacity.zClosure
      (Set.range (fun x i => MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) x (F i))) ↔
      (0 : Affine (AlgebraicClosure ℚ) m) ∈ imageClosure _
    have he : evaluate (fun i => MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) (F i))=
        (fun x i => MvPolynomial.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) x (F i)) := by
      funext x i
      exact MvPolynomial.eval_map _ _ _
    rw [imageClosure,he]
  exact hModel.trans (hAlg.trans hComplex.symm)
end APSCounting893.Main
end Component_68

section Component_69
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma empty_output_hasAPS {n : ℕ} (F : PolynomialMap ℂ n 0) : hasAPS F := by
  apply MvPolynomial.zeroLocus_vanishingIdeal_le (Set.range (evaluate F))
  refine ⟨0,?_⟩
  exact Subsingleton.elim _ _
lemma full_dimension_hasAPS_general {n m : ℕ} (F : PolynomialMap ℂ n m)
    (h : RSCapacity.algDim (imageClosure F)=((m : ℕ∞) : WithBot ℕ∞)) : hasAPS F := by
  cases m with
  | zero => exact empty_output_hasAPS F
  | succ m => exact (aps_dimension_boundary_cases F).2 h
lemma zero_dimension_hasAPS_general {n m : ℕ} (F : PolynomialMap ℂ n m)
    (h : RSCapacity.algDim (imageClosure F)=0) :
    hasAPS F ↔ ∀ i,MvPolynomial.eval (0 : Affine ℂ n) (F i)=0 := by
  cases m with
  | zero =>
    constructor
    · intro _ i;exact Fin.elim0 i
    · intro _;exact empty_output_hasAPS F
  | succ m => exact (aps_dimension_boundary_cases F).1 h
lemma rational_origin_evaluation_zero {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    MvPolynomial.eval (0 : Affine ℂ n) (MvPolynomial.map (algebraMap ℚ ℂ) p)=0 ↔
      p.coeff 0=0 := by
  rw [MvPolynomial.eval_map,MvPolynomial.eval₂_zero_apply]
  change algebraMap ℚ ℂ (p.coeff 0)=0 ↔ p.coeff 0=0
  exact (map_eq_zero_iff (algebraMap ℚ ℂ) (FaithfulSMul.algebraMap_injective ℚ ℂ))
lemma rational_dimension_boundary_proof {n : ℕ} (C : ArithmeticCircuit n) :
    (RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=0 →
      (PolynomialAPS .rational (circuitPolynomials .rational C) ↔
        ∀ o,(circuitPolynomials .rational C o).coeff 0=0)) ∧
    (RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
      ((C.outputs.length : ℕ∞) : WithBot ℕ∞) →
      PolynomialAPS .rational (circuitPolynomials .rational C)) := by
  have hBridge := rational_polynomial_aps_iff_complex (circuitPolynomials .rational C)
  constructor
  · intro hDim
    apply hBridge.trans
    change hasAPS (rationalComplexPolynomials C) ↔ _
    apply (zero_dimension_hasAPS_general (rationalComplexPolynomials C) hDim).trans
    exact forall_congr' (fun o => rational_origin_evaluation_zero _)
  · intro hDim
    exact hBridge.mpr (full_dimension_hasAPS_general _ hDim)
end APSCounting893.Main
end Component_69

section Component_70
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.RationalReduction
lemma original_length_le_pair (c w : Word) : c.length ≤ (pairWord c w).length := by
  change c.length ≤ (Turing.MultiTapeTM.frame c++w).length
  rw [List.length_append,Turing.MultiTapeTM.length_frame]
  omega
lemma predicate_rank_eq (O : RationalReductionCircuitInterface) (D Z L : Language)
    {n r : ℕ} (C : ArithmeticCircuit n) (w v : Word)
    (hD : ∀ k,D (pairWord C.encode (encodeNat k)) ↔
      RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
        ((k : ℕ∞) : WithBot ℕ∞))
    (hDim : RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
      ((r : ℕ∞) : WithBot ℕ∞))
    (h : predicate O D Z L (pairWord (pairWord C.encode w) v)) :
    rank (pairWord (pairWord C.encode w) v)=r := by
  have hCode := h.1
  simp only [dimensionQuery,original_pair] at hCode
  have he := ((hD _).mp hCode).symm.trans hDim
  exact_mod_cast he
lemma full_dimension_language (O : RationalReductionCircuitInterface) (D Z L : Language)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hD : D (pairWord C.encode (encodeNat C.outputs.length)))
    (hm : C.outputs.length ≤ C.encode.length) :
    language O D Z L C.encode := by
  obtain ⟨rest,hLength⟩ := reduction_empty_source_padding C.outputs.length C.encode.length hm
  let w := encodeNat C.outputs.length++encodeList (encodeList encodeNat) []++rest
  refine ⟨w,hLength,?_⟩
  intro v hv
  have hr := rank_code C.encode v rest C.outputs.length []
  have ho := output_count_code C w v
  change predicate O D Z L (pairWord (pairWord C.encode w) v)
  have hr' : rank (pairWord (pairWord C.encode w) v)=C.outputs.length := hr
  apply predicate_full_intro O D Z L _
  · simpa only [dimensionQuery,original_pair,hr'] using hD
  · simpa only [rankGuard,original_pair,hr',decide_eq_true_eq] using hm
  · change decide (rank (pairWord (pairWord C.encode w) v)=outputCount (pairWord (pairWord C.encode w) v))=true
    apply decide_eq_true
    exact hr'.trans ho.symm
lemma zero_dimension_language_forward (O : RationalReductionCircuitInterface) (D Z L : Language)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hD : D (pairWord C.encode (encodeNat 0)))
    (hZ : ∀ o : Fin C.outputs.length,Z (pairWord C.encode o.val.bits) ↔
      (circuitPolynomials .rational C o).coeff 0=0)
    (hCoefficients : ∀ o,(circuitPolynomials .rational C o).coeff 0=0) :
    language O D Z L C.encode := by
  obtain ⟨rest,hLength⟩ := reduction_empty_source_padding 0 C.encode.length (by omega)
  let w := encodeNat 0++encodeList (encodeList encodeNat) []++rest
  refine ⟨w,hLength,?_⟩
  intro v hv
  have hr : rank (pairWord (pairWord C.encode w) v)=0 := rank_code C.encode v rest 0 []
  have ho := output_count_code C w v
  have hOriginal : D (dimensionQuery original (pairWord (pairWord C.encode w) v)) := by
    simpa only [dimensionQuery,original_pair,hr] using hD
  have hGuard : rankGuard (pairWord (pairWord C.encode w) v)=true := by
    change decide (rank (pairWord (pairWord C.encode w) v) ≤
      (original (pairWord (pairWord C.encode w) v)).length)=true
    rw [hr,original_pair]
    exact decide_eq_true (Nat.zero_le _)
  by_cases hF : fullRank (pairWord (pairWord C.encode w) v)=true
  · exact predicate_full_intro O D Z L _ hOriginal hGuard hF
  · apply predicate_zero_intro O D Z L _ hOriginal hGuard hF
    · change decide (rank (pairWord (pairWord C.encode w) v)=0)=true
      exact decide_eq_true hr
    · intro hi
      have hi' : index (pairWord (pairWord C.encode w) v) < C.outputs.length := by
        change decide (index (pairWord (pairWord C.encode w) v) <
          outputCount (pairWord (pairWord C.encode w) v))=true at hi
        rw [ho] at hi
        exact of_decide_eq_true hi
      have hz := (hZ ⟨index (pairWord (pairWord C.encode w) v),hi'⟩).mpr
        (hCoefficients ⟨index (pairWord (pairWord C.encode w) v),hi'⟩)
      simpa only [originQuery,original_pair] using hz
lemma zero_dimension_language_reverse (O : RationalReductionCircuitInterface) (D Z L : Language)
    {n : ℕ} (C : ArithmeticCircuit n)
    (hDim : RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=0)
    (hD : ∀ k,D (pairWord C.encode (encodeNat k)) ↔
      RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
        ((k : ℕ∞) : WithBot ℕ∞))
    (hZ : ∀ o : Fin C.outputs.length,Z (pairWord C.encode o.val.bits) ↔
      (circuitPolynomials .rational C o).coeff 0=0)
    (hLanguage : language O D Z L C.encode) :
    ∀ o,(circuitPolynomials .rational C o).coeff 0=0 := by
  obtain ⟨w,hw,hAll⟩ := hLanguage
  intro o
  have hm : C.outputs.length ≤ C.encode.length := output_count_le_encode C
  obtain ⟨rest,hRest⟩ := reduction_index_padding o.val C.encode.length (pairWord C.encode w).length
    (by omega) (original_length_le_pair C.encode w)
  let v := encodeNat o.val++rest
  have h := hAll v hRest
  have hr : rank (pairWord (pairWord C.encode w) v)=0 :=
    predicate_rank_eq O D Z L C w v hD (by simpa using hDim) h
  have ho := output_count_code C w v
  have hi : index (pairWord (pairWord C.encode w) v)=o.val := index_code _ rest o.val
  have hm0 : ¬C.outputs.length=0 := by have := o.isLt;omega
  have hNotFull : ¬fullRank (pairWord (pairWord C.encode w) v)=true := by
    intro he
    have heq : rank (pairWord (pairWord C.encode w) v)=outputCount (pairWord (pairWord C.encode w) v) := of_decide_eq_true he
    rw [hr,ho] at heq
    exact hm0 heq.symm
  have hZero : zeroRank (pairWord (pairWord C.encode w) v)=true := by
    simp only [zeroRank,hr,decide_true]
  have hRange : zeroRange (pairWord (pairWord C.encode w) v)=true := by
    simpa only [zeroRange,hi,ho,decide_eq_true_eq] using o.isLt
  have hz := predicate_zero_answer O D Z L _ h hNotFull hZero hRange
  simp only [originQuery,original_pair,hi] at hz
  exact (hZ o).mp hz
end APSCounting893.Main.RationalReduction
end Component_70

section Component_71
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma rational_scalar_eq_head (cs : List ℚ) : CoefficientPresentation.rational.scalar cs=cs.headD 0 := by
  cases cs with
  | nil => rfl
  | cons q qs =>
    unfold CoefficientPresentation.scalar CoefficientPresentation.generator
    rw [Finset.sum_eq_single 0]
    · change (q.num : ℚ)/(q.den : ℚ)*1=q
      rw [mul_one,Rat.num_div_den]
    · intro i hi hi0
      simp only [zero_pow hi0,mul_zero]
    · intro h
      exact (h (Finset.mem_range.mpr (by simp))).elim

end APSCounting893.Main
end Component_71

section Component_72
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma foldl_add_mapped_sum {α R : Type} [AddMonoid R] (f : α → R) (l : List α) (x : R) :
    l.foldl (fun s a => s+f a) x=x+(l.map f).sum := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons,add_assoc]
lemma variable_basis_product {n : ℕ} (j : Fin n) :
    (∏ i : Fin n,(MvPolynomial.X i : MvPolynomial (Fin n) ℚ)^(if i=j then 1 else 0))=
      MvPolynomial.X j := by
  classical
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp
lemma rational_affine_sparse_valid {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ) :
    validSparse .rational (rationalAffineSparse a b) := by
  intro terms hTerms term hTerm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hTerms
  rcases List.mem_cons.mp hTerm with rfl|hTerm
  · simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hTerm
    simp [CoefficientPresentation.ValidScalar,CoefficientPresentation.degree]
lemma rational_affine_sparse_polynomials {n m : ℕ} (a : Fin m × Fin n → ℚ) (b : Fin m → ℚ)
    (j : Fin m) :
    sparsePolynomials .rational (rationalAffineSparse a b)
      (Fin.cast (rational_affine_sparse_length a b).symm j)=
      MvPolynomial.C (b j)+∑ i : Fin n,MvPolynomial.C (a (j,i))*MvPolynomial.X i := by
  have hGet : (rationalAffineSparse a b)[Fin.cast (rational_affine_sparse_length a b).symm j]=
      ({coefficient := [b j],exponent := fun _ => 0} : SparseTerm n)::
        List.ofFn (fun i : Fin n =>
          ({coefficient := [a (j,i)],exponent := fun k => if k=i then 1 else 0} : SparseTerm n)) := by
    simp only [rationalAffineSparse,Fin.getElem_fin,List.getElem_ofFn]
    rfl
  unfold sparsePolynomials
  rw [hGet,foldl_add_mapped_sum]
  simp only [List.map_cons,List.sum_cons,List.map_ofFn,List.sum_ofFn,rational_scalar_eq_head,
    List.headD_cons,pow_zero,Finset.prod_const_one,mul_one,zero_add,Function.comp_def]
  change MvPolynomial.C (b j)+
    ∑ i : Fin n,MvPolynomial.C (a (j,i))*
      (∏ k : Fin n,(MvPolynomial.X k : MvPolynomial (Fin n) ℚ)^(if k=i then 1 else 0))=_
  simp only [variable_basis_product]
  rfl
end APSCounting893.Main
end Component_72

section Component_73
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rational_affine_input_circuit_correctness {n r : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (a : Fin n × Fin r → ℚ) (b : Fin n → ℚ) :
    ValidCircuit .rational (rationalAffineInputCircuit C a b) ∧
      (∀ g∈(rationalAffineInputCircuit C a b).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hOutCount : (rationalAffineInputCircuit C a b).outputs.length=C.outputs.length,
        ∀ j : Fin C.outputs.length,
          circuitPolynomials .rational (rationalAffineInputCircuit C a b) (Fin.cast hOutCount.symm j)=
            MvPolynomial.eval₂Hom MvPolynomial.C
              (fun i : Fin n => MvPolynomial.C (b i)+
                ∑ k : Fin r,MvPolynomial.C (a (i,k))*MvPolynomial.X k)
              (circuitPolynomials .rational C j) := by
  let S := rationalAffineSparse a b
  let B := sparseToArithmeticCircuit S
  obtain ⟨hB,hBNoDiv,hAPS,hBCount,hBPolys⟩ :=
    sparse_circuit_correctness .rational S (rational_affine_sparse_valid a b)
  have hCount : B.outputs.length=n := hBCount.trans (rational_affine_sparse_length a b)
  obtain ⟨hD,hDNoDiv,hDCount,hDPolys⟩ :=
    compose_circuit_correctness .rational C B hValid hB hNoDiv hBNoDiv hCount
  have hU : (fun i : Fin n => circuitPolynomials .rational B (Fin.cast hCount.symm i))=
      fun i : Fin n => MvPolynomial.C (b i)+
        ∑ k : Fin r,MvPolynomial.C (a (i,k))*MvPolynomial.X k := by
    funext i
    have h := hBPolys (Fin.cast (rational_affine_sparse_length a b).symm i)
    rw [rational_affine_sparse_polynomials] at h
    have hIdx : Fin.cast hBCount.symm (Fin.cast (rational_affine_sparse_length a b).symm i)=
        Fin.cast hCount.symm i := Fin.ext rfl
    change circuitPolynomials .rational B
      (Fin.cast hBCount.symm (Fin.cast (rational_affine_sparse_length a b).symm i))=_ at h
    rw [hIdx] at h
    exact h
  refine ⟨hD,?_,hDCount,?_⟩
  · intro g hg
    have h := hDNoDiv g hg
    cases g <;> first | trivial | exact h
  · intro j
    have h := hDPolys j
    rw [hU] at h
    convert h using 1 <;> congr 1
end APSCounting893.Main
end Component_73

section Component_74
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main
lemma polynomial_linear_substitution {K : Type} [CommSemiring K] {m n : ℕ}
    (U : Fin m → MvPolynomial (Fin n) K) (a : Fin m → K) :
    MvPolynomial.eval₂Hom MvPolynomial.C U
      (∑ k : Fin m,MvPolynomial.C (a k)*MvPolynomial.X k)=
      ∑ k : Fin m,MvPolynomial.C (a k)*U k := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']
lemma coefficient_map_substitution {K L : Type} [CommSemiring K] [CommSemiring L] {m n : ℕ}
    (f : K →+* L) (U : Fin m → MvPolynomial (Fin n) K) (p : MvPolynomial (Fin m) K) :
    MvPolynomial.map f (MvPolynomial.eval₂Hom MvPolynomial.C U p)=
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.map f (U i)) (MvPolynomial.map f p) := by
  change MvPolynomial.map f ((MvPolynomial.bind₁ U) p)=
    (MvPolynomial.bind₁ (fun i => MvPolynomial.map f (U i))) (MvPolynomial.map f p)
  exact MvPolynomial.map_bind₁ f U p
lemma coefficient_map_linear_sum {K L : Type} [CommSemiring K] [CommSemiring L] {m n : ℕ}
    (f : K →+* L) (U : Fin m → MvPolynomial (Fin n) K) (a : Fin m → K) :
    MvPolynomial.map f (∑ i : Fin m,MvPolynomial.C (a i)*U i)=
      ∑ i : Fin m,MvPolynomial.C (f (a i))*MvPolynomial.map f (U i) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,MvPolynomial.map_C]
end APSCounting893.Main
end Component_74

section Component_75
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma rational_linear_output_circuit_correctness {n q : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (a : Fin q × Fin C.outputs.length → ℚ) :
    ValidCircuit .rational (rationalLinearOutputCircuit C a) ∧
      (∀ g∈(rationalLinearOutputCircuit C a).gates,match g with | .div _ _ => False | _ => True) ∧
      ∃ hOutCount : (rationalLinearOutputCircuit C a).outputs.length=q,
        ∀ j : Fin q,
          circuitPolynomials .rational (rationalLinearOutputCircuit C a) (Fin.cast hOutCount.symm j)=
            ∑ k : Fin C.outputs.length,MvPolynomial.C (a (j,k))*circuitPolynomials .rational C k := by
  let S := rationalAffineSparse a (fun _ => 0)
  let T := sparseToArithmeticCircuit S
  obtain ⟨hT,hTNoDiv,hAPS,hTCount,hTPolys⟩ :=
    sparse_circuit_correctness .rational S (rational_affine_sparse_valid a (fun _ => 0))
  have hCount : T.outputs.length=q := hTCount.trans (rational_affine_sparse_length a (fun _ => 0))
  obtain ⟨hD,hDNoDiv,hDCount,hDPolys⟩ :=
    compose_circuit_correctness .rational T C hT hValid hTNoDiv hNoDiv rfl
  have hOutCount : (rationalLinearOutputCircuit C a).outputs.length=q := hDCount.trans hCount
  have hTFormula (j : Fin q) :
      circuitPolynomials .rational T (Fin.cast hCount.symm j)=
        ∑ k : Fin C.outputs.length,MvPolynomial.C (a (j,k))*MvPolynomial.X k := by
    have h := hTPolys (Fin.cast (rational_affine_sparse_length a (fun _ => 0)).symm j)
    rw [rational_affine_sparse_polynomials] at h
    have hIdx : Fin.cast hTCount.symm
        (Fin.cast (rational_affine_sparse_length a (fun _ => 0)).symm j)=
        Fin.cast hCount.symm j := Fin.ext rfl
    change circuitPolynomials .rational T
      (Fin.cast hTCount.symm (Fin.cast (rational_affine_sparse_length a (fun _ => 0)).symm j))=_ at h
    rw [hIdx] at h
    have h0 : (MvPolynomial.C (0 : ℚ) : MvPolynomial (Fin C.outputs.length) ℚ)+
        (∑ k : Fin C.outputs.length,MvPolynomial.C (a (j,k))*MvPolynomial.X k)=
        ∑ k : Fin C.outputs.length,MvPolynomial.C (a (j,k))*MvPolynomial.X k := by
      rw [map_zero,zero_add]
    exact h.trans h0
  refine ⟨hD,?_,hOutCount,?_⟩
  · intro g hg
    have h := hDNoDiv g hg
    cases g <;> first | trivial | exact h
  · intro j
    have h := hDPolys (Fin.cast hCount.symm j)
    rw [hTFormula] at h
    have hIdx : Fin.cast hDCount.symm (Fin.cast hCount.symm j)=
        Fin.cast hOutCount.symm j := Fin.ext rfl
    rw [hIdx] at h
    have hEval := polynomial_linear_substitution
      (fun i : Fin C.outputs.length => circuitPolynomials .rational C (Fin.cast rfl i))
      (fun k : Fin C.outputs.length => (a (j,k) : CoefficientPresentation.rational.Field))
    convert h.trans hEval using 1 <;> congr 1
end APSCounting893.Main
end Component_75

section Component_76
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.RationalReduction
lemma intermediate_language_forward (O : RationalReductionCircuitInterface) (D Z L : Language)
    (hD : ∀ (k : ℕ) (B : ArithmeticCircuit k),ValidCircuit .rational B →
      ∀ r,D (pairWord B.encode (encodeNat r)) ↔
        RSCapacity.algDim (imageClosure (rationalComplexPolynomials B))=
          ((r : ℕ∞) : WithBot ℕ∞))
    {n r : ℕ} (C : ArithmeticCircuit n) (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (hn : n ≤ C.encode.length) (hr : r ≤ C.encode.length)
    (hrPos : 0 < r) (hrm : r < C.outputs.length)
    (hDim : RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
      ((r : ℕ∞) : WithBot ℕ∞))
    (s : Fin n × Fin (r+1) → ℕ) (hs : ∀ x,s x ≤ r*2^C.gates.length)
    (hSourceDim : RSCapacity.algDim (imageClosure (rationalComplexPolynomials
      (rationalAffineInputCircuit C (fun x => (s (x.1,x.2.castSucc) : ℚ))
        (fun i => (s (i,Fin.last r) : ℚ)))) )=((r : ℕ∞) : WithBot ℕ∞))
    (hAll : ∀ A : Fin (r+1) × Fin (rationalAffineInputCircuit C
        (fun x => (s (x.1,x.2.castSucc) : ℚ)) (fun i => (s (i,Fin.last r) : ℚ))).outputs.length → ℕ,
      (∀ x,A x ≤ (r+1)*(2^C.gates.length)^r) →
      RSCapacity.algDim (imageClosure (rationalComplexPolynomials
        (rationalLinearOutputCircuit
          (rationalAffineInputCircuit C (fun x => (s (x.1,x.2.castSucc) : ℚ))
            (fun i => (s (i,Fin.last r) : ℚ))) (fun x => (A x : ℚ)))))=
          ((r : ℕ∞) : WithBot ℕ∞) →
      L (rationalLinearOutputCircuit
        (rationalAffineInputCircuit C (fun x => (s (x.1,x.2.castSucc) : ℚ))
          (fun i => (s (i,Fin.last r) : ℚ))) (fun x => (A x : ℚ))).encode) :
    language O D Z L C.encode := by
  let a : Fin n × Fin r → ℕ := fun x => s (x.1,x.2.castSucc)
  let b : Fin n → ℕ := fun i => s (i,Fin.last r)
  let R := rationalAffineInputCircuit C (fun x => (a x : ℚ)) (fun i => (b i : ℚ))
  obtain ⟨hRValid,hRNoDiv,hRCount,hRPolys⟩ :=
    rational_affine_input_circuit_correctness C hValid hNoDiv
      (fun x => (a x : ℚ)) (fun i => (b i : ℚ))
  have hg : C.gates.length ≤ C.encode.length := by
    have := circuit_gates_plus_one_le_encode C;omega
  obtain ⟨rest,hLength⟩ := affine_reduction_parameter_padding a b C.encode.length
    C.gates.length hn hr hg (fun x => hs _) (fun i => hs _)
  let w := encodeNat r++encodeList (encodeList encodeNat) (natAffineRows a b)++rest
  refine ⟨w,hLength,?_⟩
  intro v hv
  let x := pairWord (pairWord C.encode w) v
  change predicate O D Z L x
  have hOriginal : original x=C.encode := original_pair C.encode w v
  have hRank : rank x=r := rank_code C.encode v rest r _
  have hRows : sourceRows x=natAffineRows a b := source_rows_code C.encode v rest r _
  have hOut : outputCount x=C.outputs.length := output_count_code C w v
  have hArity : (circuit x).1=n := circuit_arity_code C w v
  have hDegree : degree x=2^C.gates.length := degree_code C w v
  have hGuard : rankGuard x=true := by
    change decide (rank x ≤ (original x).length)=true
    apply decide_eq_true
    rw [hRank,hOriginal]
    exact hr
  have hSource : sourceGood x=true := by
    rw [source_good_iff,hRank,hOut,hRows,hArity]
    refine ⟨hrPos,hrm,(nat_affine_rows_lengths a b).1,(nat_affine_rows_lengths a b).2,?_⟩
    have hc : sourceCap x=r*2^C.gates.length := by rw [sourceCap,hRank,hDegree]
    rw [hc]
    exact nat_affine_rows_entry_bound a b _ (fun z => hs _) (fun i => hs _)
  have hRestricted : restricted O x=R.encode :=
    restricted_code O C a b w v (raw_reduction_choice_code r _ rest) hr
  have hSourceAnswer : D (dimensionQuery (restricted O) x) := by
    rw [dimensionQuery,hRank,hRestricted]
    exact (hD r R hRValid r).mpr hSourceDim
  have hOriginalAnswer : D (dimensionQuery original x) := by
    rw [dimensionQuery,hRank,hOriginal]
    exact (hD n C hValid r).mpr hDim
  have hNotFull : ¬fullRank x=true := by
    intro he
    have heq : rank x=outputCount x := of_decide_eq_true he
    rw [hRank,hOut] at heq
    omega
  have hNotZero : ¬zeroRank x=true := by
    intro he
    have heq : rank x=0 := of_decide_eq_true he
    omega
  apply predicate_intermediate_intro O D Z L x hOriginalAnswer hGuard hNotFull hNotZero hSource hSourceAnswer
  intro hProjection
  obtain ⟨hRowsLen,hCols,hEntries⟩ := (projection_good_iff x).mp hProjection
  let A : Fin (r+1) × Fin R.outputs.length → ℕ :=
    fun z => natMatrixEntry (projectionRows x) z.1.val z.2.val
  have hShapeRows : projectionRows x=natLinearRows A := by
    apply nat_linear_rows_reconstruction
    · simpa only [hRank] using hRowsLen
    · intro row hrow
      rw [hRCount]
      simpa only [hOut] using hCols row hrow
  have hABound : ∀ z,A z ≤ (r+1)*(2^C.gates.length)^r := by
    intro z
    have he := nat_matrix_entry_bound _ _ hEntries z.1.val z.2.val
    have hc : projectionCap x=(r+1)*(2^C.gates.length)^r := by
      rw [projection_cap_of_guard x hGuard,hRank,hDegree]
    simpa only [hc] using he
  let E := rationalLinearOutputCircuit R (fun z => (A z : ℚ))
  obtain ⟨hEValid,hENoDiv,hECount,hEPolys⟩ :=
    rational_linear_output_circuit_correctness R hRValid hRNoDiv (fun z => (A z : ℚ))
  have hProjected : projected O x=E.encode :=
    projected_code O C w v R A hRestricted hShapeRows
  apply Classical.byCases (p := D (dimensionQuery (projected O) x))
  · intro he
    right
    rw [hProjected]
    apply hAll A hABound
    apply (hD r E hEValid r).mp
    simpa only [dimensionQuery,hRank,hProjected] using he
  · intro he
    exact Or.inl he
end APSCounting893.Main.RationalReduction
end Component_76

section Component_77
set_option autoImplicit false
namespace APSCounting893.Main.RationalReduction
lemma intermediate_body (O : RationalReductionCircuitInterface) (D Z L : Language)
    (x : Word) (hPos : 0 < rank x) (hProper : rank x < outputCount x)
    (h : predicate O D Z L x) :
    sourceGood x=true ∧ D (dimensionQuery (restricted O) x) ∧
      (if projectionGood x=true then
        (¬D (dimensionQuery (projected O) x) ∨ L (projected O x)) else True) := by
  have hNF : ¬fullRank x=true := by
    intro he
    have : rank x=outputCount x := of_decide_eq_true he
    omega
  have hNZ : ¬zeroRank x=true := by
    intro he
    have : rank x=0 := of_decide_eq_true he
    omega
  have hb := h.2.2
  simp only [if_neg hNF,if_neg hNZ] at hb
  by_cases hs : sourceGood x=true
  · exact ⟨hs,by simpa only [if_pos hs] using hb⟩
  · simp only [if_neg hs] at hb
lemma intermediate_projection_answer (O : RationalReductionCircuitInterface) (D Z L : Language)
    (x : Word) (hPos : 0 < rank x) (hProper : rank x < outputCount x)
    (h : predicate O D Z L x) (hProjection : projectionGood x=true)
    (hDimension : D (dimensionQuery (projected O) x)) : L (projected O x) := by
  have hBody := intermediate_body O D Z L x hPos hProper h
  have hImp := hBody.2.2
  rw [if_pos hProjection] at hImp
  exact hImp.resolve_left (not_not.mpr hDimension)
end APSCounting893.Main.RationalReduction
end Component_77

section Component_78
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.RationalReduction
lemma intermediate_language_reverse (O : RationalReductionCircuitInterface) (D Z L : Language)
    (hD : ∀ (k : ℕ) (B : ArithmeticCircuit k),ValidCircuit .rational B →
      ∀ r,D (pairWord B.encode (encodeNat r)) ↔
        RSCapacity.algDim (imageClosure (rationalComplexPolynomials B))=
          ((r : ℕ∞) : WithBot ℕ∞))
    {n r : ℕ} (C : ArithmeticCircuit n) (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (hrPos : 0 < r) (hrm : r < C.outputs.length)
    (hDim : RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
      ((r : ℕ∞) : WithBot ℕ∞))
    (hLanguage : language O D Z L C.encode) :
    ∃ s : Fin n × Fin (r+1) → ℕ,
      (∀ x,s x ≤ r*2^C.gates.length) ∧
      RSCapacity.algDim (imageClosure (rationalComplexPolynomials
        (rationalAffineInputCircuit C (fun x => (s (x.1,x.2.castSucc) : ℚ))
          (fun i => (s (i,Fin.last r) : ℚ)))) )=((r : ℕ∞) : WithBot ℕ∞) ∧
      ∀ A : Fin (r+1) × Fin (rationalAffineInputCircuit C
          (fun x => (s (x.1,x.2.castSucc) : ℚ)) (fun i => (s (i,Fin.last r) : ℚ))).outputs.length → ℕ,
        (∀ x,A x ≤ (r+1)*(2^C.gates.length)^r) →
        RSCapacity.algDim (imageClosure (rationalComplexPolynomials
          (rationalLinearOutputCircuit
            (rationalAffineInputCircuit C (fun x => (s (x.1,x.2.castSucc) : ℚ))
              (fun i => (s (i,Fin.last r) : ℚ))) (fun x => (A x : ℚ)))))=
            ((r : ℕ∞) : WithBot ℕ∞) →
        L (rationalLinearOutputCircuit
          (rationalAffineInputCircuit C (fun x => (s (x.1,x.2.castSucc) : ℚ))
            (fun i => (s (i,Fin.last r) : ℚ))) (fun x => (A x : ℚ))).encode := by
  obtain ⟨w,hw,hAll⟩ := hLanguage
  let v0 := List.replicate (polyBound 16 4 (pairWord C.encode w).length) false
  let x0 := pairWord (pairWord C.encode w) v0
  have h0 : predicate O D Z L x0 := hAll v0 (List.length_replicate ..)
  have hRank0 : rank x0=r := predicate_rank_eq O D Z L C w v0 (hD n C hValid) hDim h0
  have hOut0 : outputCount x0=C.outputs.length := output_count_code C w v0
  have hBody0 := intermediate_body O D Z L x0 (by omega) (by omega) h0
  obtain ⟨hRowsLen,hCols,hEntries⟩ :=
    (source_good_iff x0).mp hBody0.1 |>.2.2
  let rows := (rawReductionChoice w).2
  have hRows0 : sourceRows x0=rows := source_rows_pair_general C.encode w v0
  have hArity0 : (circuit x0).1=n := circuit_arity_code C w v0
  have hDegree0 : degree x0=2^C.gates.length := degree_code C w v0
  have hCap0 : sourceCap x0=r*2^C.gates.length := by rw [sourceCap,hRank0,hDegree0]
  let s := affineParameterOfRows rows n r
  let a : Fin n × Fin r → ℕ := fun x => s (x.1,x.2.castSucc)
  let b : Fin n → ℕ := fun i => s (i,Fin.last r)
  have hRows : rows=natAffineRows a b :=
    affine_parameter_rows_reconstruction rows n r
      (by simpa only [hRows0,hArity0] using hRowsLen)
      (by simpa only [hRows0,hRank0] using hCols)
  have hChoice : rawReductionChoice w=(r,natAffineRows a b) := by
    apply Prod.ext
    · simpa only [x0,rank_pair_general] using hRank0
    · exact hRows
  have hr : r ≤ C.encode.length := by
    simpa only [rankGuard,x0,original_pair,hRank0,decide_eq_true_eq] using h0.2.1
  let R := rationalAffineInputCircuit C (fun x => (a x : ℚ)) (fun i => (b i : ℚ))
  obtain ⟨hRValid,hRNoDiv,hRCount,hRPolys⟩ :=
    rational_affine_input_circuit_correctness C hValid hNoDiv
      (fun x => (a x : ℚ)) (fun i => (b i : ℚ))
  have hRestricted0 : restricted O x0=R.encode := restricted_code O C a b w v0 hChoice hr
  have hSourceDim : RSCapacity.algDim (imageClosure (rationalComplexPolynomials R))=
      ((r : ℕ∞) : WithBot ℕ∞) := by
    apply (hD r R hRValid r).mp
    simpa only [dimensionQuery,hRestricted0,hRank0] using hBody0.2.1
  refine ⟨s,?_,hSourceDim,?_⟩
  · apply affine_parameter_rows_bound rows n r _
    simpa only [hRows0,hCap0] using hEntries
  · intro A hABound hEDim
    have hm : R.outputs.length ≤ C.encode.length := by rw [hRCount];exact output_count_le_encode C
    have hg : C.gates.length ≤ C.encode.length := by
      have := circuit_gates_plus_one_le_encode C;omega
    obtain ⟨rest,hVLength⟩ := projection_reduction_parameter_padding A C.encode.length
      (pairWord C.encode w).length C.gates.length hr hm hg (original_length_le_pair C.encode w) hABound
    let v := encodeList (encodeList encodeNat) (natLinearRows A)++rest
    let x := pairWord (pairWord C.encode w) v
    have hBase : predicate O D Z L x := hAll v hVLength
    have hRank : rank x=r := predicate_rank_eq O D Z L C w v (hD n C hValid) hDim hBase
    have hOut : outputCount x=C.outputs.length := output_count_code C w v
    have hBody := intermediate_body O D Z L x (by omega) (by omega) hBase
    have hRestricted : restricted O x=R.encode := restricted_code O C a b w v hChoice hr
    have hProjRows : projectionRows x=natLinearRows A := by
      simpa only [x,projection_rows_pair] using raw_projection_choice_code (natLinearRows A) rest
    have hDegree : degree x=2^C.gates.length := degree_code C w v
    have hProjection : projectionGood x=true := by
      rw [projection_good_iff,hProjRows,hRank]
      refine ⟨(nat_linear_rows_lengths A).1,?_,?_⟩
      · intro row hrow
        rw [hOut,←hRCount]
        exact (nat_linear_rows_lengths A).2 row hrow
      · have hc : projectionCap x=(r+1)*(2^C.gates.length)^r := by
          rw [projection_cap_of_guard x hBase.2.1,hRank,hDegree]
        rw [hc]
        exact nat_linear_rows_entry_bound A _ hABound
    let E := rationalLinearOutputCircuit R (fun z => (A z : ℚ))
    obtain ⟨hEValid,hENoDiv,hECount,hEPolys⟩ :=
      rational_linear_output_circuit_correctness R hRValid hRNoDiv (fun z => (A z : ℚ))
    have hProjected : projected O x=E.encode :=
      projected_code O C w v R A hRestricted hProjRows
    have hED : D (dimensionQuery (projected O) x) := by
      rw [dimensionQuery,hProjected,hRank]
      exact (hD r E hEValid r).mpr hEDim
    have hAnswer := intermediate_projection_answer O D Z L x
      (by omega) (by omega) hBase hProjection hED
    simpa only [hProjected] using hAnswer
end APSCounting893.Main.RationalReduction
end Component_78

section Component_79
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def nextDimensionQuery (z : Word) : Word :=
  pairWord (Turing.MultiTapeTM.unframe z)
    (encodeNat (((decodeNat (Turing.MultiTapeTM.dropFrame z)).getD (0,[])).1+1))
lemma native_next_dimension_query :
    ComputableTidilyInPolyTime nextDimensionQuery encBits encBits := by
  have hRank := (optionGetDWithInput (native_decodeNat.comp ComputableTidilyInPolyTime.dropFrame)
    (const ((0,[]) : ℕ × Word))).fst'
  have hCode := native_encodeNat.comp (binary_add' hRank (const 1))
  exact bitsAppend ((bitsFrame encBits).comp ComputableTidilyInPolyTime.unframe) hCode
lemma next_dimension_query_code (x : Word) (r : ℕ) :
    nextDimensionQuery (pairWord x (encodeNat r))=pairWord x (encodeNat (r+1)) := by
  have hDecode : decodeNat (encodeNat r)=some (r,[]) := by simpa using decodeNat_code r []
  simp only [nextDimensionQuery,unframe_pairWord,dropFrame_pairWord,hDecode,Option.getD_some]
lemma rational_image_dimension_equality_in_ch :
    ∃ A : Language,InCountingHierarchy A ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),ValidCircuit .rational C →
        ∀ r : ℕ,A (pairWord C.encode (encodeNat r)) ↔
          RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
            ((r : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨B,hB,hThreshold⟩ := modular_jacobian_threshold_language_in_ch
  have hNext := (hB.native_preimage_general nextDimensionQuery native_next_dimension_query).complement_general
  refine ⟨fun z => B z ∧ ¬B (nextDimensionQuery z),
    counting_hierarchy_intersection _ _ hB hNext,?_⟩
  intro n C hValid r
  change (B (pairWord C.encode (encodeNat r)) ∧ ¬B (nextDimensionQuery (pairWord C.encode (encodeNat r)))) ↔ _
  rw [next_dimension_query_code,hThreshold n C hValid r,hThreshold n C hValid (r+1)]
  exact (dimension_eq_iff_adjacent_thresholds C hValid r).symm
end APSCounting893.Main
end Component_79

section Component_80
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma uniform_compact_rational_division_free_aps_in_ch_proof :
    ∃ A : Language,InCountingHierarchy A ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),n ≤ C.gates.length+1 →
        ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        (A C.encode ↔ PolynomialAPS .rational (circuitPolynomials .rational C)) := by
  classical
  obtain ⟨D,hDCH,hD⟩ := rational_image_dimension_equality_in_ch
  obtain ⟨Z,hZCH,hZ⟩ := circuit_constant_term_zero_in_ch
  obtain ⟨L,hLCH,hL⟩ := bounded_rational_projection_reduction
  obtain ⟨O⟩ := exists_rational_reduction_circuit_interface
  refine ⟨RationalReduction.language O D Z L,
    RationalReduction.language_in_ch O D Z L hDCH hZCH hLCH,?_⟩
  intro n C hn hValid hNoDiv
  have hnCode := compact_circuit_arity_le_encode C hn
  have hz := fun o => hZ n C o hnCode hValid hNoDiv
  obtain ⟨r,hDim,hCertificates⟩ := bounded_modular_dimension_certificates C hValid
  obtain ⟨hrn,hrm⟩ := rational_image_dimension_bounds C hValid hDim
  have hrCode := hrn.trans hnCode
  by_cases hFull : r=C.outputs.length
  · have hDimFull : RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=
        ((C.outputs.length : ℕ∞) : WithBot ℕ∞) := by simpa only [hFull] using hDim
    have hAPS := (rational_dimension_boundary_proof C).2 hDimFull
    have hLanguage := RationalReduction.full_dimension_language O D Z L C
      ((hD n C hValid _).mpr hDimFull) (output_count_le_encode C)
    exact ⟨fun _ => hAPS,fun _ => hLanguage⟩
  · by_cases hZero : r=0
    · have hDimZero : RSCapacity.algDim (imageClosure (rationalComplexPolynomials C))=0 := by
        simpa only [hZero,Nat.cast_zero,ENat.coe_zero,WithBot.coe_zero] using hDim
      have hBoundary := (rational_dimension_boundary_proof C).1 hDimZero
      constructor
      · intro hLanguage
        apply hBoundary.mpr
        exact RationalReduction.zero_dimension_language_reverse O D Z L C hDimZero
          (hD n C hValid) hz hLanguage
      · intro hAPS
        apply RationalReduction.zero_dimension_language_forward O D Z L C
          ((hD n C hValid 0).mpr (by simpa using hDimZero)) hz
        exact hBoundary.mp hAPS
    · have hrPos : 0 < r := by omega
      have hrProper : r < C.outputs.length := by omega
      have hCriterion := hL n C hValid hNoDiv r hrPos hrProper hDim
      dsimp only at hCriterion
      constructor
      · intro hLanguage
        apply hCriterion.mpr
        exact RationalReduction.intermediate_language_reverse O D Z L hD C hValid hNoDiv
          hrPos hrProper hDim hLanguage
      · intro hAPS
        obtain ⟨s,hs,hSourceDim,hAll⟩ := hCriterion.mp hAPS
        exact RationalReduction.intermediate_language_forward O D Z L hD C hValid hNoDiv
          hnCode hrCode hrPos hrProper hDim s hs hSourceDim hAll
end APSCounting893.Main
end Component_80

section Component_81
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_division_free_aps_in_ch :
    ∃ A : Language,InCountingHierarchy A ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),ValidCircuit .rational C →
        (∀ g∈C.gates,match g with | .div _ _ => False | _ => True) →
        (A ([false]++CoefficientPresentation.rational.encode++C.encode) ↔
          PolynomialAPS .rational (circuitPolynomials .rational C)) := by
  obtain ⟨A,hACH,hCompact⟩ := uniform_compact_rational_division_free_aps_in_ch_proof
  let strip : Word → Word := fun x => x.drop 3
  have hStrip : ComputableTidilyInPolyTime strip encBits encBits :=
    bitsDropWithInput (id' (encIn:=encBits)) (const (3 : ℕ))
  have hBase := hACH.native_preimage_general strip hStrip
  obtain ⟨f,hf,hActive⟩ := active_variable_native_reduction
  refine ⟨fun x => A (strip (f x)),hBase.native_preimage_general f hf,?_⟩
  intro n C hValid hNoDiv
  obtain ⟨k,D,hBound,hGates,hD,hDNoDiv,hCode,hAPS⟩ :=
    hActive .rational n C hValid hNoDiv
  change A (strip (f ([false]++CoefficientPresentation.rational.encode++C.encode))) ↔ _
  rw [hCode]
  change A D.encode ↔ _
  apply Iff.trans (hCompact k D ?_ hD ?_) hAPS
  · simpa only [hGates] using hBound
  · intro g hg
    have h := hDNoDiv g hg
    cases g <;> first | trivial | exact h
lemma uniform_rational_circuit_aps_in_ch :
    ∃ A : Language,InCountingHierarchy A ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n),ValidCircuit .rational C →
        (A ([false]++CoefficientPresentation.rational.encode++C.encode) ↔
          PolynomialAPS .rational (circuitPolynomials .rational C)) := by
  obtain ⟨A,hACH,hDivisionFree⟩ := uniform_rational_division_free_aps_in_ch
  obtain ⟨f,hf,hDivision⟩ := division_to_polynomial_native_reduction
  refine ⟨fun x => A (f x),hACH.native_preimage_general f hf,?_⟩
  intro n C hValid
  obtain ⟨D,hD,hNoDiv,hCode,hAPS⟩ := hDivision .rational n C hValid
  change A (f ([false]++CoefficientPresentation.rational.encode++C.encode)) ↔ _
  rw [hCode]
  apply Iff.trans (hDivisionFree (n+1) D hD ?_) hAPS
  intro g hg
  have h := hNoDiv g hg
  cases g <;> first | trivial | exact h
lemma aps_rational_in_counting_hierarchy_proof :
    ∃ L : Language,InCountingHierarchy L ∧
      (∀ (n : ℕ) (C : ArithmeticCircuit n),ValidCircuit .rational C →
        (L ([false]++CoefficientPresentation.rational.encode++C.encode) ↔
          PolynomialAPS .rational (circuitPolynomials .rational C))) ∧
      (∀ (n : ℕ) (S : SparseSystem n),validSparse .rational S →
        (L ([true]++CoefficientPresentation.rational.encode++encodeSparse S) ↔
          PolynomialAPS .rational (sparsePolynomials .rational S))) := by
  obtain ⟨A,hA,hCircuit⟩ := uniform_rational_circuit_aps_in_ch
  obtain ⟨f,hf,hSparse⟩ := sparse_to_circuit_native_reduction
  let q : Word → Word := fun x => if x.headD false then f x else x
  have hq : ComputableTidilyInPolyTime q encBits encBits :=
    (headD (encA:=encBool) (encL:=encBits) false).cond hf (id' (encIn:=encBits))
  refine ⟨fun x => A (q x),hA.native_preimage_general q hq,?_,?_⟩
  · intro n C hC
    simpa only [q,List.singleton_append,List.cons_append,List.nil_append,List.headD_cons,
      Bool.false_eq_true,if_false] using hCircuit n C hC
  · intro n S hS
    obtain ⟨C,hC,hDiv,hCode,hAPS⟩ := hSparse .rational n S hS
    change A (q ([true]++CoefficientPresentation.rational.encode++encodeSparse S)) ↔ _
    simp only [q,List.singleton_append,List.cons_append,List.nil_append,List.headD_cons,if_true]
    change A (f ([true]++CoefficientPresentation.rational.encode++encodeSparse S)) ↔ _
    rw [hCode]
    exact (hCircuit n C hC).trans hAPS
end APSCounting893.Main
end Component_81

open APSCounting893.Main
theorem solution :
    ∃ L : Language,InCountingHierarchy L ∧
      (∀ (n : ℕ) (C : ArithmeticCircuit n),ValidCircuit .rational C →
        (L ([false]++CoefficientPresentation.rational.encode++C.encode) ↔
          PolynomialAPS .rational (circuitPolynomials .rational C))) ∧
      (∀ (n : ℕ) (S : SparseSystem n),validSparse .rational S →
        (L ([true]++CoefficientPresentation.rational.encode++encodeSparse S) ↔
          PolynomialAPS .rational (sparsePolynomials .rational S))) := by
  exact APSCounting893.Main.aps_rational_in_counting_hierarchy_proof
