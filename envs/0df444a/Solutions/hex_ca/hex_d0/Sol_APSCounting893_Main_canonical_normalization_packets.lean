-- Prove2me | solution 1 for APSCounting893.Main.canonical_normalization_packets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T02:36:03.587259+00:00
-- url     : https://prove2.me/submissions/3afb9ce5-76ed-453d-8d94-25eefade66e2

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_06.hex_99.Thm_APSCounting893_Main_canonical_initial_shifted_evaluation
import Theorems.hex_df.hex_0d.Thm_APSCounting893_Main_canonical_target_shifted_evaluation
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_6f.hex_d3.Thm_APSCounting893_Main_uniform_initial_system_data
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
lemma native_rationalNodePayload : ComputableTidilyInPolyTime rationalNodePayload encBits encBits :=
  ((headD (encA:=encBool) (encL:=encBits) false).comp bitsTail).cond
    (bitsTail.comp (bitsTail.comp bitsTail)) (bitsTail.comp bitsTail)
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n < w.length then some (n,w.drop (n+1)) else none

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
      by_cases h : w.idxOf false < w.length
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
end Component_1

section Component_2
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
  if p.1 ≤ p.2.length then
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
    if p.1 ≤ p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_2

section Component_3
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
end Component_3

section Component_4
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
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace APSCounting893.Main
open Cslib.BitString
open Turing.MultiTapeTM

lemma ofBits_eq_lsbValue (w : Word) : ofBits w=lsbValue w := by
  exact (lsbValue_eq_foldr_bit w).symm

lemma words_below_threshold_ncard (s t : ℕ) (ht : t ≤ 2^s) :
    Set.ncard {w : Word | w.length=s ∧ ofBits w < t}=t := by
  have he : {w : Word | w.length=s ∧ ofBits w < t}=
      lowBits s '' {n : ℕ | n < t} := by
    ext w
    constructor
    · rintro ⟨hlen,hval⟩
      refine ⟨ofBits w,hval,?_⟩
      rw [ofBits_eq_lsbValue,←hlen,lowBits_lsbValue]
    · rintro ⟨n,hn,rfl⟩
      refine ⟨length_lowBits _ _,?_⟩
      rw [ofBits_eq_lsbValue,lsbValue_lowBits (hn.trans_le ht)]
      exact hn
  have hi : Set.InjOn (lowBits s) {n : ℕ | n < t} := by
    intro n hn m hm he
    have hv := congrArg lsbValue he
    simpa only [lsbValue_lowBits (hn.trans_le ht),lsbValue_lowBits (hm.trans_le ht)] using hv
  rw [he,hi.ncard_image]
  have hr : {n : ℕ | n < t}=(Finset.range t : Set ℕ) := by ext n;simp
  rw [hr]
  simp

lemma words_fixed_length_ncard (s : ℕ) : Set.ncard {w : Word | w.length=s}=2^s := by
  have he : {w : Word | w.length=s}={w : Word | w.length=s ∧ ofBits w < 2^s} := by
    ext w
    constructor
    · intro h
      have hlen : w.length=s := h
      exact ⟨h,by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w⟩
    · exact And.left
  rw [he,words_below_threshold_ncard s (2^s) le_rfl]

lemma words_at_least_threshold_ncard (s t : ℕ) :
    Set.ncard {w : Word | w.length=s ∧ t ≤ ofBits w}=2^s-t := by
  classical
  let U : Set Word := {w | w.length=s}
  let V : Set Word := {w | w.length=s ∧ ofBits w < t}
  have hu : U.Finite := by
    apply Set.finite_of_ncard_ne_zero
    apply Nat.ne_of_gt
    rw [show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    positivity
  have hv : V ⊆ U := fun _ h => h.1
  have he : {w : Word | w.length=s ∧ t ≤ ofBits w}=U\V := by ext w;simp [U,V];omega
  rw [he,Set.ncard_sdiff hv (hu.subset hv),show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
  by_cases ht : t ≤ 2^s
  · rw [show V={w : Word | w.length=s ∧ ofBits w < t} by rfl,words_below_threshold_ncard s t ht]
  · have hV : V=U := by
      ext w
      constructor
      · exact fun h => h.1
      · intro h;refine ⟨h,?_⟩
        have hlen : w.length=s := h
        have hb : ofBits w < 2^s := by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w
        omega
    rw [hV,show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    omega

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma naturalBitQuery_correct (F : Word → ℕ) (x : Word) (q : ℕ) :
    NaturalBitLanguage F (naturalBitQuery x q) ↔ (F x).testBit q=true := by
  constructor
  · rintro ⟨y,r,he,hbit⟩
    have hframe := Turing.MultiTapeTM.frame_append_inj he
    have hy : x=y := hframe.1
    have hq : q=r := (encodeNat_append_injective q r [] [] (by simpa only [List.append_nil] using hframe.2)).1
    simpa only [hy,hq] using hbit
  · intro h;exact ⟨x,q,rfl,h⟩

end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def parseNaturalBitQuery (z : Word) : Option (Word × ℕ) :=
  (decodeNat (Turing.MultiTapeTM.dropFrame z)).bind fun qr =>
    if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
      then some (Turing.MultiTapeTM.unframe z,qr.1) else none

lemma native_parseNaturalBitQuery : ComputableTidilyInPolyTime parseNaturalBitQuery encBits
    (encOption (encPair encBits encNat)) := by
  have hdecode := native_decodeNat.comp ComputableTidilyInPolyTime.dropFrame
  have hs := fst encBits (encPair encNat encBits)
  have hqr := snd encBits (encPair encNat encBits)
  have htail := decide_eq' hqr.snd' (const [])
  have hcode := bitsAppend ((bitsFrame encBits).comp (ComputableTidilyInPolyTime.unframe.comp hs))
    (ComputableTidilyInPolyTime.dropFrame.comp hs)
  have hguard := decide_and htail (decide_eq' hs hcode)
  have hresult := (optionSome (encPair encBits encNat)).comp
    ((ComputableTidilyInPolyTime.unframe.comp hs).prod hqr.fst')
  have hbody := ite_decide hguard hresult (const (none : Option (Word × ℕ)))
  have hh := optionElimWithInput
    (body:=fun (z : Word) (qr : ℕ × Word) =>
      if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
        then some (Turing.MultiTapeTM.unframe z,qr.1) else none)
    hdecode (const (none : Option (Word × ℕ))) hbody
  apply hh.of_enc_eq
  intro z
  unfold parseNaturalBitQuery
  dsimp only [Function.comp_apply]
  cases decodeNat (Turing.MultiTapeTM.dropFrame z) <;> rfl

lemma parseNaturalBitQuery_code (x : Word) (q : ℕ) :
    parseNaturalBitQuery (naturalBitQuery x q)=some (x,q) := by
  simp only [parseNaturalBitQuery,naturalBitQuery,unframe_frame_append,dropFrame_frame_append]
  have hd : decodeNat (encodeNat q)=some (q,[]) := by simpa only [List.append_nil] using decodeNat_code q []
  rw [hd]
  simp

lemma parseNaturalBitQuery_inverse (z x : Word) (q : ℕ)
    (hp : parseNaturalBitQuery z=some (x,q)) : z=naturalBitQuery x q := by
  unfold parseNaturalBitQuery at hp
  cases hd : decodeNat (Turing.MultiTapeTM.dropFrame z) with
  | none => simp only [hd,Option.bind_none] at hp;cases hp
  | some qr =>
    simp only [hd,Option.bind_some] at hp
    by_cases h : qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
    · rw [if_pos h] at hp
      have heq : (Turing.MultiTapeTM.unframe z,qr.1)=(x,q) := Option.some.inj hp
      have hx : Turing.MultiTapeTM.unframe z=x := congrArg Prod.fst heq
      have hq : qr.1=q := congrArg Prod.snd heq
      have ht := decodeNat_inverse _ _ _ hd
      rw [h.1,List.append_nil] at ht
      unfold naturalBitQuery
      calc
        z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z := h.2
        _=Turing.MultiTapeTM.frame x++encodeNat q := by rw [hx,ht,hq]
    · rw [if_neg h] at hp
      cases hp


end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_binary_bit_read : ComputableTidilyInPolyTime
    (fun x : ℕ × ℕ => x.1.testBit x.2) (encPair encNat encNat) encBool := by
  have hs := Turing.MultiTapeTM.ComputableInPolyTime.binary_shiftRight.tidy
  have hm := binary_mod' hs (const 2)
  have hh := decide_eq' hm (const 1)
  apply hh.of_enc_eq
  intro x
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,Function.comp_apply]

end APSCounting893.Main
end Component_8

section Component_9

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
end Component_9

section Component_10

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
end Component_10

section Component_11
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
end Component_11

section Component_12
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
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_exists {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∃ w : Word,w.length=polyBound a b x.length ∧
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).1⟩

lemma AtCHLevel.native_tagged_forall {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∀ w : Word,w.length=polyBound a b x.length →
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).2⟩

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_graph_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

def naturalGraphQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe whole
  let v := ofBits (Turing.MultiTapeTM.dropFrame whole)
  let q := ofBits (Turing.MultiTapeTM.dropFrame z)
  [false,!(v.testBit q)]++naturalBitQuery x q

lemma native_naturalGraphQuery : ComputableTidilyInPolyTime naturalGraphQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hwhole
  have hv := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hq := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hb := native_binary_bit_read.comp (hv.prod hq)
  have hmode := bool_not.comp hb
  have hquery := bitsAppend ((bitsFrame encBits).comp hx) (native_graph_encodeNat.comp hq)
  have hh := bitsCons (const false) (bitsCons hmode hquery)
  exact hh.of_enc_eq (fun z => rfl)

lemma naturalGraphQuery_semantics (F : Word → ℕ) (z w : Word) :
    taggedOracle (NaturalBitLanguage F) (naturalGraphQuery (pairWord z w)) ↔
      (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w)=
        (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalGraphQuery,unframe_frame_append,dropFrame_frame_append]
  cases hf : (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w) <;>
    cases hv : (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) <;>
    simp [taggedOracle,naturalBitQuery_correct,hf,hv]

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def mappedNaturalBitQuery (phi : Word × ℕ → Option (Word × ℕ)) (z : Word) : Word :=
  (parseNaturalBitQuery z).elim [true,false] fun u =>
    (phi u).elim [true,false] fun v => [false,false]++naturalBitQuery v.1 v.2

lemma native_mappedNaturalBitQuery (phi : Word × ℕ → Option (Word × ℕ))
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat)
      (encOption (encPair encBits encNat))) :
    ComputableTidilyInPolyTime (mappedNaturalBitQuery phi) encBits encBits := by
  let encI := encPair encBits encNat
  have hv := snd encI encI
  have htarget := bitsAppend (const [false,false]) (bitsAppend
    ((bitsFrame encBits).comp hv.fst') (native_graph_encodeNat.comp hv.snd'))
  have hinner := optionElimWithInput
    (body:=fun (_ : Word × ℕ) (v : Word × ℕ) => [false,false]++naturalBitQuery v.1 v.2)
    hphi (const [true,false]) htarget
  have hbody := hinner.comp (snd encBits encI)
  exact optionElimWithInput
    (body:=fun (_ : Word) (u : Word × ℕ) => (phi u).elim [true,false]
      (fun v => [false,false]++naturalBitQuery v.1 v.2))
    native_parseNaturalBitQuery (const [true,false]) hbody

lemma mappedNaturalBitQuery_correct (F G : Word → ℕ)
    (phi : Word × ℕ → Option (Word × ℕ))
    (hbits : ∀ x q,(G x).testBit q=(phi (x,q)).elim false (fun v => (F v.1).testBit v.2))
    (z : Word) :
    NaturalBitLanguage G z ↔ taggedOracle (NaturalBitLanguage F) (mappedNaturalBitQuery phi z) := by
  have hi (u : Word × ℕ) :
      taggedOracle (NaturalBitLanguage F)
        ((phi u).elim [true,false] (fun v => [false,false]++naturalBitQuery v.1 v.2)) ↔
          (G u.1).testBit u.2=true := by
    rw [hbits]
    cases hm : phi u with
    | none => simp [taggedOracle]
    | some v => simp only [Option.elim_some,List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]
  unfold mappedNaturalBitQuery
  cases hp : parseNaturalBitQuery z with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,iff_false]
    rintro ⟨x,q,hz,hbit⟩
    rw [hz,parseNaturalBitQuery_code] at hp
    cases hp
  | some u =>
    simp only [Option.elim_some]
    rw [hi u]
    have hz := parseNaturalBitQuery_inverse z u.1 u.2 hp
    rw [hz,naturalBitQuery_correct]

lemma AtCHLevel.natural_bit_map {F G : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (phi : Word × ℕ → Option (Word × ℕ))
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat)
      (encOption (encPair encBits encNat)))
    (hbits : ∀ x q,(G x).testBit q=(phi (x,q)).elim false (fun v => (F v.1).testBit v.2)) :
    AtCHLevel (j+2) (NaturalBitLanguage G) := by
  have hh := hF.native_tagged_preimage (mappedNaturalBitQuery phi)
    (native_mappedNaturalBitQuery phi hphi).computableInPolyTime
  have he : (fun z => taggedOracle (NaturalBitLanguage F) (mappedNaturalBitQuery phi z))=
      NaturalBitLanguage G := by
    funext z
    exact propext (mappedNaturalBitQuery_correct F G phi hbits z).symm
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma AtCHLevel.natural_bit_native_precomposition {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (source : Word → Word)
    (hs : ComputableTidilyInPolyTime source encBits encBits) :
    AtCHLevel (j+2) (NaturalBitLanguage (fun x => F (source x))) := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hm := (optionSome (encPair encBits encNat)).comp ((hs.comp hi.fst').prod hi.snd')
  exact hF.natural_bit_map (fun q => some (source q.1,q.2)) hm (fun _ _ => rfl)
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma native_precomposition_exponential_height (F : Word → ℕ) (source : Word → Word) (c d : ℕ)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∃ e f,∀ x,(F (source x)).bits.length ≤ 2^polyBound e f x.length := by
  obtain ⟨u,v,hlen⟩ := hs.polyBounded_length.exists_le
  have hlen' : ∀ x,(source x).length ≤ polyBound u v x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x
  have hslen : (source x).length+1 ≤ (u+1)*(x.length+1)^v := by
    have hh := hlen' x
    have hp : 1 ≤ (x.length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hclock : polyBound c d (source x).length ≤ polyBound (c*(u+1)^d) (v*d) x.length := by
    have hh := Nat.pow_le_pow_left hslen d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  exact (hF _).trans (Nat.pow_le_pow_right (by decide) hclock)
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def carriedNodeFieldSource (mag sign den : Word → Word) (z : Word) : Word :=
  if z.headD false then z.tail
  else if z.tail.headD false then
    if z.tail.tail.headD false then den (rationalNodePayload z) else sign (rationalNodePayload z)
  else mag (rationalNodePayload z)
def carriedRationalNodeCopy (F : Word → ℕ) (mag sign den : Word → Word) : Word → ℕ :=
  F ∘ carriedNodeFieldSource mag sign den
lemma native_carriedNodeFieldSource (mag sign den : Word → Word)
    (hm : ComputableTidilyInPolyTime mag encBits encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hd : ComputableTidilyInPolyTime den encBits encBits) :
    ComputableTidilyInPolyTime (carriedNodeFieldSource mag sign den) encBits encBits := by
  have hHead:=headD (encA:=encBool) (encL:=encBits) false
  exact (hHead.cond bitsTail
    ((hHead.comp bitsTail).cond
      ((hHead.comp (bitsTail.comp bitsTail)).cond
        (hd.comp native_rationalNodePayload) (hs.comp native_rationalNodePayload))
      (hm.comp native_rationalNodePayload))).of_enc_eq (fun _=>rfl)
lemma AtCHLevel.carried_rational_node_copy {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (mag sign den : Word → Word)
    (hm : ComputableTidilyInPolyTime mag encBits encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hd : ComputableTidilyInPolyTime den encBits encBits) :
    AtCHLevel (j+2) (NaturalBitLanguage (carriedRationalNodeCopy F mag sign den)) :=
  hF.natural_bit_native_precomposition _ (native_carriedNodeFieldSource mag sign den hm hs hd)
lemma carriedRationalNodeCopy_carry (F : Word → ℕ) (mag sign den : Word → Word) (x : Word) :
    carriedRationalNodeCopy F mag sign den (true::x)=F x := rfl
lemma carriedRationalNodeCopy_value (F : Word → ℕ) (mag sign den : Word → Word) (x : Word) :
    rationalNodeValue (carriedRationalNodeCopy F mag sign den) x=
      (if (F (sign x)).testBit 0 then -(F (mag x) : ℚ) else (F (mag x) : ℚ))/
        (F (den x) : ℚ) := rfl
lemma carriedRationalNodeCopy_positive (F : Word → ℕ) (mag sign den : Word → Word)
    (hDen : ∀ x,0 < F (den x)) :
    RationalNodeDenominatorsPositive (carriedRationalNodeCopy F mag sign den) := hDen
lemma carriedRationalNodeCopy_height (F : Word → ℕ) (mag sign den : Word → Word) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hm : ComputableTidilyInPolyTime mag encBits encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hd : ComputableTidilyInPolyTime den encBits encBits) :
    ∃ C E : ℕ,∀ z,(carriedRationalNodeCopy F mag sign den z).bits.length ≤
      2^polyBound C E z.length :=
  native_precomposition_exponential_height F _ c d (native_carriedNodeFieldSource mag sign den hm hs hd) hF
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def mergeRetainedNodeField (k : ℕ) (field : Word → Word) (u : Word) : Word :=
  if u.headD false then List.replicate k true++field u.tail else field u.tail
lemma native_mergeRetainedNodeField (k : ℕ) (field : Word → Word)
    (hf : ComputableTidilyInPolyTime field encBits encBits) :
    ComputableTidilyInPolyTime (mergeRetainedNodeField k field) encBits encBits :=
  (headD (encA:=encBool) (encL:=encBits) false).cond
    (bitsAppend (const (List.replicate k true)) (hf.comp bitsTail)) (hf.comp bitsTail)
lemma merge_retained_rational_nodes
    (F J : Word → ℕ) (k j c d : ℕ)
    (hJ : AtCHLevel j (NaturalBitLanguage J))
    (hHeight : ∀ z,(J z).bits.length ≤ 2^polyBound c d z.length)
    (hFPositive : RationalNodeDenominatorsPositive F)
    (hJPositive : RationalNodeDenominatorsPositive J)
    (hCarry : ∀ x,J (List.replicate k true++x)=F x) :
    ∃ (K : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+2) (NaturalBitLanguage K) ∧
      (∀ z,(K z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive K ∧
      (∀ x,K (true::x)=J x) ∧
      (∀ u,rationalNodeValue K (true::u)=rationalNodeValue F u) ∧
      (∀ u,rationalNodeValue K (false::u)=rationalNodeValue J u) := by
  let mag:=mergeRetainedNodeField k rationalNodeMagnitude
  let sign:=mergeRetainedNodeField k rationalNodeSign
  let den:=mergeRetainedNodeField k rationalNodeDenominator
  have hm:=native_mergeRetainedNodeField k rationalNodeMagnitude native_rationalNodeMagnitude
  have hs:=native_mergeRetainedNodeField k rationalNodeSign native_rationalNodeSign
  have hd:=native_mergeRetainedNodeField k rationalNodeDenominator native_rationalNodeDenominator
  let K:=carriedRationalNodeCopy J mag sign den
  obtain ⟨C,D,hKHeight⟩:=carriedRationalNodeCopy_height J mag sign den c d hHeight hm hs hd
  refine ⟨K,C,D,hJ.carried_rational_node_copy mag sign den hm hs hd,hKHeight,?_,?_,?_,?_⟩
  · apply carriedRationalNodeCopy_positive
    intro u
    dsimp only [den,mergeRetainedNodeField]
    split_ifs
    · rw [hCarry]
      exact hFPositive _
    · exact hJPositive _
  · intro x
    rfl
  · intro u
    rw [carriedRationalNodeCopy_value]
    simp only [mag,sign,den,mergeRetainedNodeField,List.headD_cons,List.tail_cons,ite_true,hCarry]
    rfl
  · intro u
    rw [carriedRationalNodeCopy_value]
    simp only [mag,sign,den,mergeRetainedNodeField,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false]
    rfl
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_getElem_binary {α γ : Type} (encA : α ↪ Word) (encI : γ ↪ Word)
    (list : γ → List α) (index : γ → ℕ) (fallback : α)
    (hl : ComputableTidilyInPolyTime list encI (encList encA))
    (hi : ComputableTidilyInPolyTime index encI encNat) :
    ComputableTidilyInPolyTime (fun x => (list x)[index x]?) encI (encOption encA) := by
  have hlen := unary_to_binary.comp ((length_list encA).comp hl)
  have hguard := binary_lt' hi hlen
  have hget := (optionSome encA).comp (listGetD_binary fallback hl hi)
  have hh := hguard.ite_decide hget (const (none : Option α))
  apply hh.of_enc_eq
  intro x
  by_cases h : index x < (list x).length
  · simp [h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  · simp [h,List.getElem?_eq_none (by omega : (list x).length ≤ index x)]

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev FormulaDescriptor := ℕ × (ℕ × Word)
def encFormulaDescriptor : FormulaDescriptor ↪ Word := encPair encNat (encPair encNat encBits)
def fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor) (path : List ℕ) : FormulaDescriptor :=
  if path.isEmpty then root else
    ((List.ofFn (fun i=>children i path.tail))[path.headD 0]?).getD (0,(0,[]))
lemma native_fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor)
    (hChildren : ∀ i,ComputableTidilyInPolyTime (children i) (encList encNat) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (fixedDescriptorDispatch m root children)
      (encList encNat) encFormulaDescriptor := by
  have hcs:=mapConst (List.finRange m) (fun i _=>(hChildren i).comp (tail (encA:=encNat)))
  have hget:=native_getElem_binary encFormulaDescriptor _ _ _ (0,(0,[])) hcs (headD (encA:=encNat) 0)
  have hval:=optionGetDWithInput hget (const (0,(0,[])))
  have hh:=(listIsEmpty (encA:=encNat)).cond (const root) hval
  exact hh.of_enc_eq (fun path=>by simp only [fixedDescriptorDispatch,List.ofFn_eq_map];rfl)
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (q : Word × List ℕ) : ℕ × (ℕ × Word) :=
  if q.2.isEmpty then (tag,(N q.1,[]))
  else if q.2.headD 0 < N q.1 then describe (source (q.1,q.2.headD 0),q.2.tail)
    else (0,(0,[]))
lemma native_aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (aggregationFormulaDescriptor N tag source describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hn:=hN.comp hx
  have hi:=(headD (encA:=encNat) (encL:=encList encNat) 0).comp hp
  have ht:=(tail (encA:=encNat) (encL:=encList encNat)).comp hp
  have hz:=((listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp)
  have hRoot:=(const (encMid:=encNat) tag).prod (hn.prod (const (encMid:=encBits) ([] : Word)))
  have hChild:=hDescribe.comp ((hSource.comp (hx.prod hi)).prod ht)
  exact (hz.cond hRoot ((ite_decide (binary_lt' hi hn) hChild
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))))).of_enc_eq (fun _=>rfl)
lemma uniform_rational_formula_sum (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.sum (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 5 source describe,
    (native_aggregationFormulaDescriptor N 5 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
lemma uniform_rational_formula_prod (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.prod (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 6 source describe,
    (native_aggregationFormulaDescriptor N 6 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
lemma uniform_rational_formula_one : UniformRationalFormulaFamily (fun _ : Word=>.one) := by
  let describe : Word × List ℕ → FormulaDescriptor:=fun q=>
    if q.2.isEmpty then (2,(0,[])) else (0,(0,[]))
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp (snd encBits (encList encNat))
  refine ⟨describe,(hNil.cond (const (encMid:=encFormulaDescriptor) (2,(0,([] : Word))))
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))).computableInPolyTime,?_⟩
  intro x path
  cases path <;> simp [describe,atPath,descriptor,child]
def unaryFormulaDescriptor (tag : ℕ)
    (describe : Word × List ℕ → FormulaDescriptor) (q : Word × List ℕ) : FormulaDescriptor :=
  aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1) describe q
lemma native_unaryFormulaDescriptor (tag : ℕ) (describe : Word × List ℕ → FormulaDescriptor)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (unaryFormulaDescriptor tag describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor :=
  native_aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1)
    describe (const 1) (fst encBits encNat) hDescribe
lemma uniform_rational_formula_neg (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.neg (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 3 describe,
    (native_unaryFormulaDescriptor 3 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
lemma uniform_rational_formula_inv (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.inv (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 4 describe,
    (native_unaryFormulaDescriptor 4 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_native_conditional (flag : Word → Bool)
    (hFlag : ComputableTidilyInPolyTime flag encBits encBool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (fun x=>if flag x then f x else g x) := by
  obtain ⟨df,hdf,hdf_spec⟩:=hF
  obtain ⟨dg,hdg,hdg_spec⟩:=hG
  refine ⟨fun q=>if flag q.1 then df q else dg q,?_,?_⟩
  · exact ((hFlag.comp (fst encBits (encList encNat))).cond hdf.tidy hdg.tidy).computableInPolyTime
  · intro x path
    by_cases h : flag x=true
    · simp only [h,ite_true,hdf_spec]
    · simp only [if_neg h,hdg_spec]
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_precompose
    (f : Word → ConstantFreeRationalFormula Word) (g : Word → Word)
    (hF : UniformRationalFormulaFamily f) (hG : ComputableTidilyInPolyTime g encBits encBits) :
    UniformRationalFormulaFamily (fun x=>f (g x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨fun q=>describe (g q.1,q.2),?_,?_⟩
  · exact (hd.tidy.comp ((hG.comp (fst encBits (encList encNat))).prod
      (snd encBits (encList encNat)))).computableInPolyTime
  · intro x path
    exact hSpec (g x) path
end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def differenceIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_differenceIndexWord :
    ComputableTidilyInPolyTime differenceIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
noncomputable def naturalConstantFormula (N : Word → ℕ) (x : Word) : ConstantFreeRationalFormula Word:=
  .sum (N x) (fun _=>.one)
lemma natural_constant_formula_uniform (N : Word → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat) :
    UniformRationalFormulaFamily (naturalConstantFormula N) :=
  uniform_rational_formula_sum N (fun q : Word × ℕ=>q.1) (fun _=>.one)
    hN (fst encBits encNat) uniform_rational_formula_one
lemma natural_constant_formula_value (N : Word → ℕ) (x : Word) (values : Word → ℚ) :
    (naturalConstantFormula N x).eval values=(N x : ℚ) := by
  simp [naturalConstantFormula,eval]
lemma natural_constant_formula_depth (N : Word → ℕ) (x : Word) :
    (naturalConstantFormula N x).depth ≤ 1 := by
  simp [naturalConstantFormula,ConstantFreeRationalFormula.depth]
end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma retained_native_rational_constant
    (F a : Word → ℕ) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (ha : ComputableTidilyInPolyTime a encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+4443) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 3 true++x)=F x) ∧
      ∀ x,rationalNodeValue G (formulaNodeCode x [])=(a x : ℚ) := by
  obtain ⟨G,C,D,hG,hGHeight,hGPositive,hCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle F (naturalConstantFormula a)
      (fun p : Word × Word=>rationalNodeMagnitude p.2)
      (fun p : Word × Word=>rationalNodeSign p.2)
      (fun p : Word × Word=>rationalNodeDenominator p.2)
      1 j c h hBits hHeight (fun _ i=>hPositive i)
      (native_rationalNodeMagnitude.comp (snd encBits encBits))
      (native_rationalNodeSign.comp (snd encBits encBits))
      (native_rationalNodeDenominator.comp (snd encBits encBits))
      (natural_constant_formula_uniform a ha) (natural_constant_formula_depth a)
  refine ⟨G,C,D,?_,hGHeight,hGPositive,hCarry,?_⟩
  · have hLevel : j+4+4439*1=j+4443:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    have hh:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at hh
    rw [hh,natural_constant_formula_value]
end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def canonicalRootNode (q : Word × ℕ) : Word:=true::(frame q.1++q.2.bits)
lemma native_canonicalRootNode :
    ComputableTidilyInPolyTime canonicalRootNode (encPair encBits encNat) encBits :=
  bitsAppend (const [true])
    (bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat)))
def canonicalGridNode (q : Word × ℕ) : Word:=formulaNodeCode (frame q.1++q.2.bits) []
lemma native_canonicalGridNode :
    ComputableTidilyInPolyTime canonicalGridNode (encPair encBits encNat) encBits :=
  native_formulaNodeCode.comp
    ((bitsAppend ((bitsFrame encBits).comp (fst encBits encNat))
      (natBits.comp (snd encBits encNat))).prod (const (encMid:=encList encNat) []))
end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def normalizationSource (w : Word) : Word:=unframe (unframe w)
def normalizationRow (w : Word) : ℕ:=ofBits (dropFrame w)
def normalizationPoint (w : Word) : ℕ:=ofBits (dropFrame (unframe w))+1
lemma native_normalizationSource : ComputableTidilyInPolyTime normalizationSource encBits encBits:=
  ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
lemma native_normalizationRow : ComputableTidilyInPolyTime normalizationRow encBits encNat:=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
lemma native_normalizationPoint : ComputableTidilyInPolyTime normalizationPoint encBits encNat:=
  binary_add' (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe)) (const 1)
def normalizationCoefficient (coeff : Word × (ℕ × ℕ) → Word) (q : Word × ℕ) : Word:=
  coeff (normalizationSource q.1,(normalizationRow q.1,q.2))
lemma native_normalizationCoefficient (coeff : Word × (ℕ × ℕ) → Word)
    (hc : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ComputableTidilyInPolyTime (normalizationCoefficient coeff) (encPair encBits encNat) encBits:=
  hc.comp ((native_normalizationSource.comp (fst encBits encNat)).prod
    ((native_normalizationRow.comp (fst encBits encNat)).prod (snd encBits encNat)))
lemma canonical_normalization_packets_proof
    (F m T I d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffPositive : ∀ x k t,0 < F (coeffDen (x,(k,t)))) :
    ∃ (G : Word → ℕ) (inverse initial target : Word × ℕ → Word) (time : Word → Word) (C D : ℕ),
      AtCHLevel (j+144079) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 71 true++x)=F x) ∧
      ComputableTidilyInPolyTime inverse (encPair encBits encNat) encBits ∧
      ComputableTidilyInPolyTime initial (encPair encBits encNat) encBits ∧
      ComputableTidilyInPolyTime target (encPair encBits encNat) encBits ∧
      ComputableTidilyInPolyTime time encBits encBits ∧
      ∀ (x : Word) (hLength : m x+1 ≤ x.length)
        (hPositiveDegrees : ∀ k : Fin (m x+1),0 < degree (x,k.val))
        (hTuple : T x < ∏ k : Fin (m x+1),degree (x,k.val))
        (V : Fin (m x+1) → MvPolynomial (Fin (m x+1)) ℚ)
        (i : Fin (m x+1)),I x=i.val →
        (∀ k e,e ∈ (V k).support → ∀ l,e l < d x+2) →
        (∀ (k : Fin (m x+1)) (t : Fin ((d x+2)^(m x+1))),
          (if (F (coeffSign (x,(k.val,t.val)))).testBit 0 then
            -(F (coeffMag (x,(k.val,t.val))) : ℚ) else (F (coeffMag (x,(k.val,t.val))) : ℚ))/
            (F (coeffDen (x,(k.val,t.val))) : ℚ)=
              (V k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
        let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
          ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
        let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun k l=>
          MvPolynomial.eval r (MvPolynomial.pderiv l (initialAffineSystemEquation (A k))))
        ∀ v : ℕ,
          let y:=frame x++v.bits
          let z : Fin (m x+1) → ℚ:=fun k=>((v : ℚ)+1)^((d x+2)^(k.val+1))
          (∀ k : Fin (m x+1),rationalNodeValue G (inverse (y,k.val))=J⁻¹ i k) ∧
          (∀ k : Fin (m x+1),rationalNodeValue G (initial (y,k.val))=
            MvPolynomial.eval (fun l=>z l+r l) (initialAffineSystemEquation (A k))) ∧
          (∀ k : Fin (m x+1),rationalNodeValue G (target (y,k.val))=
            MvPolynomial.eval (fun l=>z l+r l) (V k)) ∧
          rationalNodeValue G (time y)=(v : ℚ)+1 := by
  let mw:=fun w=>m (normalizationSource w)
  let Tw:=fun w=>T (normalizationSource w)
  let Bw:=fun w=>d (normalizationSource w)+2
  let Iw:=fun w=>I (normalizationSource w)
  let dw:=fun q : Word × ℕ=>degree (normalizationSource q.1,q.2)
  have hmw:=hm.comp native_normalizationSource
  have hTw:=hT.comp native_normalizationSource
  have hBw:=binary_add' (hd.comp native_normalizationSource) (const 2)
  have hIw:=hI.comp native_normalizationSource
  have hdw:=hDegree.comp ((native_normalizationSource.comp (fst encBits encNat)).prod (snd encBits encNat))
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hInitialValue⟩:=
    canonical_initial_shifted_evaluation F mw Tw normalizationRow Bw normalizationPoint dw
      j c h hBits hHeight hmw hTw native_normalizationRow hBw native_normalizationPoint hdw
  let oldMag:=fun q : Word × ℕ=>List.replicate 27 true++normalizationCoefficient coeffMag q
  let oldSign:=fun q : Word × ℕ=>List.replicate 27 true++normalizationCoefficient coeffSign q
  let oldDen:=fun q : Word × ℕ=>List.replicate 27 true++normalizationCoefficient coeffDen q
  obtain ⟨L,cl,dl,hL,hLHeight,hLPos,hLCarry,hTargetValue⟩:=
    canonical_target_shifted_evaluation J mw Tw Bw normalizationPoint dw oldMag oldSign oldDen
      (j+59865) cj dj hJ hJHeight hmw hTw hBw native_normalizationPoint hdw
      (bitsAppend (const (List.replicate 27 true)) (native_normalizationCoefficient coeffMag hCoeffMag))
      (bitsAppend (const (List.replicate 27 true)) (native_normalizationCoefficient coeffSign hCoeffSign))
      (bitsAppend (const (List.replicate 27 true)) (native_normalizationCoefficient coeffDen hCoeffDen))
      (by intro x t;dsimp only [oldDen,normalizationCoefficient];rw [hJCarry];exact hCoeffPositive _ _ _)
  obtain ⟨M,cm,dm,hM,hMHeight,hMPos,hMRaw,hMInitial,hMTarget⟩:=
    merge_retained_rational_nodes J L 25 (j+59865+50987) cl dl hL hLHeight hJPos hLPos hLCarry
  obtain ⟨N,count,cn,dn,hN,hNHeight,hNPos,hNCarry,hCount,hCountValue,hInverseValue⟩:=
    uniform_initial_system_data M mw Tw Iw normalizationRow dw
      (j+59865+50987+2) cm dm hM hMHeight hmw hTw hIw native_normalizationRow hdw
  obtain ⟨O,co,do_,hO,hOHeight,hOPos,hORaw,hOOld,hONew⟩:=
    merge_retained_rational_nodes M N 13 (j+59865+50987+2+28778) cn dn
      hN hNHeight hMPos hNPos hNCarry
  let point : Word → ℕ:=fun w=>ofBits (dropFrame w)+1
  have hPoint : ComputableTidilyInPolyTime point encBits encNat:=
    binary_add' native_normalizationRow (const 1)
  obtain ⟨P,cp,dp,hP,hPHeight,hPPos,hPCarry,hTimeValue⟩:=
    retained_native_rational_constant O point (j+59865+50987+2+28778+2) co do_
      hO hOHeight hOPos hPoint
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGRaw,hGOld,hGTime⟩:=
    merge_retained_rational_nodes O P 3 (j+59865+50987+2+28778+2+4443) cp dp
      hP hPHeight hOPos hPPos hPCarry
  let initial : Word × ℕ → Word:=fun q=>[true,true,true]++canonicalGridNode q
  let target : Word × ℕ → Word:=fun q=>[true,true,false]++canonicalGridNode q
  let inverse : Word × ℕ → Word:=fun q=>[true,false,false]++(frame q.1++q.2.bits)
  let time : Word → Word:=fun w=>false::formulaNodeCode w []
  have hInitial : ComputableTidilyInPolyTime initial (encPair encBits encNat) encBits:=
    bitsAppend (const [true,true,true]) native_canonicalGridNode
  have hTarget : ComputableTidilyInPolyTime target (encPair encBits encNat) encBits:=
    bitsAppend (const [true,true,false]) native_canonicalGridNode
  have hInverse : ComputableTidilyInPolyTime inverse (encPair encBits encNat) encBits:=
    bitsAppend (const [true,false,false])
      (bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat)))
  have hTime : ComputableTidilyInPolyTime time encBits encBits:=
    bitsAppend (const [false]) (native_formulaNodeCode.comp ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) [])))
  have hInitialPacket (q : Word × ℕ) : rationalNodeValue G (initial q)=
      rationalNodeValue J (canonicalGridNode q) := by
    change rationalNodeValue G (true::true::true::canonicalGridNode q)=_
    rw [hGOld,hOOld,hMInitial]
  have hTargetPacket (q : Word × ℕ) : rationalNodeValue G (target q)=
      rationalNodeValue L (canonicalGridNode q) := by
    change rationalNodeValue G (true::true::false::canonicalGridNode q)=_
    rw [hGOld,hOOld,hMTarget]
  have hInversePacket (q : Word × ℕ) : rationalNodeValue G (inverse q)=
      rationalNodeValue N (false::(frame q.1++q.2.bits)) := by
    change rationalNodeValue G (true::false::false::(frame q.1++q.2.bits))=_
    rw [hGOld,hONew]
  have hTimePacket (w : Word) : rationalNodeValue G (time w)=(point w : ℚ) := by
    change rationalNodeValue G (false::formulaNodeCode w [])=_
    rw [hGTime,hTimeValue]
  refine ⟨G,inverse,initial,target,time,C,D,?_,hGHeight,hGPos,?_,hInverse,hInitial,hTarget,hTime,?_⟩
  · have hLevel : j+59865+50987+2+28778+2+4443+2=j+144079:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGRaw (List.replicate 70 true++x)).trans
      ((hPCarry (List.replicate 67 true++x)).trans
        ((hORaw (List.replicate 66 true++x)).trans
          ((hNCarry (List.replicate 53 true++x)).trans
            ((hMRaw (List.replicate 52 true++x)).trans
              ((hLCarry (List.replicate 27 true++x)).trans (hJCarry x))))))
  · intro x hLength hPositiveDegrees hTuple V i hIValue hSupport hCoefficients
    dsimp only
    let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
    let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
      ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
    let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
    let B : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun k l=>
      MvPolynomial.eval r (MvPolynomial.pderiv l (initialAffineSystemEquation (A k))))
    intro v
    let y:=frame x++v.bits
    let z : Fin (m x+1) → ℚ:=fun k=>((v : ℚ)+1)^((d x+2)^(k.val+1))
    have hSource (k : ℕ) : normalizationSource (frame y++k.bits)=x := by
      simp only [normalizationSource,y,unframe_frame_append]
    have hRowDecoded (k : ℕ) : normalizationRow (frame y++k.bits)=k := by
      simp only [normalizationRow,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
    have hPointDecoded (k : ℕ) : normalizationPoint (frame y++k.bits)=v+1 := by
      simp only [normalizationPoint,y,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
    have hWorkLength (k : ℕ) : m x+1 ≤ (frame y++k.bits).length := by
      have hy : x.length ≤ y.length := by simp only [y,List.length_append,length_frame];omega
      have hw : y.length ≤ (frame y++k.bits).length := by simp only [List.length_append,length_frame];omega
      omega
    refine ⟨?_,?_,?_,?_⟩
    · intro k
      rw [hInversePacket]
      let w:=frame y++k.val.bits
      let Spec (root : Word) : Prop :=
        ∀ (hLen : m root+1 ≤ w.length)
          (hPos : ∀ a : Fin (m root+1),0 < degree (root,a.val))
          (hTup : T root < ∏ a : Fin (m root+1),degree (root,a.val))
          (a b : Fin (m root+1)),
          I root=a.val → normalizationRow w=b.val →
          let u:=(finPiFinEquiv (n:=fun a : Fin (m root+1)=>degree (root,a.val))).symm ⟨T root,hTup⟩
          let r:=initialRootCoordinates (fun a : Fin (m root+1)=>
            ((degreeOffset (fun l=>degree (root,l)) a.val+(u a).val+1 : ℕ) : ℚ))
          let A : Fin (m root+1) → Finset ℚ:=fun a=>degreeInitialSet (fun l=>degree (root,l)) a.val
          let J : Matrix (Fin (m root+1)) (Fin (m root+1)) ℚ:=Matrix.of (fun a b=>
            MvPolynomial.eval r (MvPolynomial.pderiv b (initialAffineSystemEquation (A a))))
          rationalNodeValue N (false::w)=J⁻¹ a b
      have hSpec : Spec (normalizationSource w):=fun hLen hPos hTup=>
        (hInverseValue w hLen hPos hTup).2
      have hRoot : normalizationSource w=x:=hSource k.val
      have hDecoded : Spec x:=Eq.mp (congrArg Spec hRoot) hSpec
      exact hDecoded (hWorkLength k.val) hPositiveDegrees hTuple i k hIValue (hRowDecoded k.val)
    · intro k
      rw [hInitialPacket]
      let w:=frame y++k.val.bits
      let Spec (root : Word) : Prop :=
        ∀ (hLen : m root+1 ≤ w.length)
          (hPos : ∀ a : Fin (m root+1),0 < degree (root,a.val))
          (hTup : T root < ∏ a : Fin (m root+1),degree (root,a.val))
          (a : Fin (m root+1)),normalizationRow w=a.val →
          let u:=(finPiFinEquiv (n:=fun a : Fin (m root+1)=>degree (root,a.val))).symm ⟨T root,hTup⟩
          let r:=initialRootCoordinates (fun a : Fin (m root+1)=>
            ((degreeOffset (fun l=>degree (root,l)) a.val+(u a).val+1 : ℕ) : ℚ))
          rationalNodeValue J (encPair encBits (encList encNat) (w,[]))=
            MvPolynomial.eval (fun l : Fin (m root+1)=>(normalizationPoint w : ℚ)^((d root+2)^(l.val+1))+r l)
              (initialAffineSystemEquation (degreeInitialSet (fun l=>degree (root,l)) a.val))
      have hSpec : Spec (normalizationSource w):=hInitialValue w
      have hRoot : normalizationSource w=x:=hSource k.val
      have hDecoded : Spec x:=Eq.mp (congrArg Spec hRoot) hSpec
      have hh:=hDecoded (hWorkLength k.val) hPositiveDegrees hTuple k (hRowDecoded k.val)
      have hp : normalizationPoint w=v+1:=hPointDecoded k.val
      rw [hp] at hh
      simpa only [canonicalGridNode,formulaNodeCode,w,y,Nat.cast_add,Nat.cast_one] using hh
    · intro k
      rw [hTargetPacket]
      let w:=frame y++k.val.bits
      let Spec (root : Word) : Prop :=
        ∀ (hLen : m root+1 ≤ w.length)
          (hPos : ∀ a : Fin (m root+1),0 < degree (root,a.val))
          (hTup : T root < ∏ a : Fin (m root+1),degree (root,a.val))
          (p : MvPolynomial (Fin (m root+1)) ℚ),
          (∀ e∈p.support,∀ a,e a < d root+2) →
          (∀ t : Fin ((d root+2)^(m root+1)),
            (if (J (oldSign (w,t.val))).testBit 0 then -(J (oldMag (w,t.val)) : ℚ)
              else (J (oldMag (w,t.val)) : ℚ))/(J (oldDen (w,t.val)) : ℚ)=
              p.coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d root+2)^l.val%(d root+2)))) →
          let u:=(finPiFinEquiv (n:=fun a : Fin (m root+1)=>degree (root,a.val))).symm ⟨T root,hTup⟩
          let r:=initialRootCoordinates (fun a : Fin (m root+1)=>
            ((degreeOffset (fun l=>degree (root,l)) a.val+(u a).val+1 : ℕ) : ℚ))
          rationalNodeValue L (encPair encBits (encList encNat) (w,[]))=
            MvPolynomial.eval (fun l : Fin (m root+1)=>(normalizationPoint w : ℚ)^((d root+2)^(l.val+1))+r l) p
      have hSpec : Spec (normalizationSource w):=hTargetValue w
      have hRoot : normalizationSource w=x:=hSource k.val
      have hDecoded : Spec x:=Eq.mp (congrArg Spec hRoot) hSpec
      have hCoeffs : ∀ t : Fin ((d x+2)^(m x+1)),
          (if (J (oldSign (w,t.val))).testBit 0 then -(J (oldMag (w,t.val)) : ℚ)
            else (J (oldMag (w,t.val)) : ℚ))/(J (oldDen (w,t.val)) : ℚ)=
            (V k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2))) := by
        intro t
        have hr : normalizationRow w=k.val:=hRowDecoded k.val
        simpa only [oldSign,oldMag,oldDen,normalizationCoefficient,hJCarry,hRoot,hr] using
          hCoefficients k t
      have hh:=hDecoded (hWorkLength k.val) hPositiveDegrees hTuple (V k) (hSupport k) hCoeffs
      have hp : normalizationPoint w=v+1:=hPointDecoded k.val
      rw [hp] at hh
      simpa only [canonicalGridNode,formulaNodeCode,w,y,Nat.cast_add,Nat.cast_one] using hh
    · rw [hTimePacket]
      simp only [point,y,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,Nat.cast_add,Nat.cast_one]
end APSCounting893.Main
end Component_30

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F m T I d : Word → ℕ) (degree : Word × ℕ → ℕ)
    (coeffMag coeffSign coeffDen : Word × (ℕ × ℕ) → Word) (j c h : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c h x.length)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hT : ComputableTidilyInPolyTime T encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hd : ComputableTidilyInPolyTime d encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat)
    (hCoeffMag : ComputableTidilyInPolyTime coeffMag (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffSign : ComputableTidilyInPolyTime coeffSign (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffDen : ComputableTidilyInPolyTime coeffDen (encPair encBits (encPair encNat encNat)) encBits)
    (hCoeffPositive : ∀ x k t,0 < F (coeffDen (x,(k,t)))) :
    ∃ (G : Word → ℕ) (inverse initial target : Word × ℕ → Word) (time : Word → Word) (C D : ℕ),
      AtCHLevel (j+144079) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 71 true++x)=F x) ∧
      ComputableTidilyInPolyTime inverse (encPair encBits encNat) encBits ∧
      ComputableTidilyInPolyTime initial (encPair encBits encNat) encBits ∧
      ComputableTidilyInPolyTime target (encPair encBits encNat) encBits ∧
      ComputableTidilyInPolyTime time encBits encBits ∧
      ∀ (x : Word) (hLength : m x+1 ≤ x.length)
        (hPositiveDegrees : ∀ k : Fin (m x+1),0 < degree (x,k.val))
        (hTuple : T x < ∏ k : Fin (m x+1),degree (x,k.val))
        (V : Fin (m x+1) → MvPolynomial (Fin (m x+1)) ℚ)
        (i : Fin (m x+1)),I x=i.val →
        (∀ k e,e ∈ (V k).support → ∀ l,e l < d x+2) →
        (∀ (k : Fin (m x+1)) (t : Fin ((d x+2)^(m x+1))),
          (if (F (coeffSign (x,(k.val,t.val)))).testBit 0 then
            -(F (coeffMag (x,(k.val,t.val))) : ℚ) else (F (coeffMag (x,(k.val,t.val))) : ℚ))/
            (F (coeffDen (x,(k.val,t.val))) : ℚ)=
              (V k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(d x+2)^l.val%(d x+2)))) →
        let u:=(finPiFinEquiv (n:=fun k : Fin (m x+1)=>degree (x,k.val))).symm ⟨T x,hTuple⟩
        let r:=initialRootCoordinates (fun k : Fin (m x+1)=>
          ((degreeOffset (fun l=>degree (x,l)) k.val+(u k).val+1 : ℕ) : ℚ))
        let A : Fin (m x+1) → Finset ℚ:=fun k=>degreeInitialSet (fun l=>degree (x,l)) k.val
        let J : Matrix (Fin (m x+1)) (Fin (m x+1)) ℚ:=Matrix.of (fun k l=>
          MvPolynomial.eval r (MvPolynomial.pderiv l (initialAffineSystemEquation (A k))))
        ∀ v : ℕ,
          let y:=frame x++v.bits
          let z : Fin (m x+1) → ℚ:=fun k=>((v : ℚ)+1)^((d x+2)^(k.val+1))
          (∀ k : Fin (m x+1),rationalNodeValue G (inverse (y,k.val))=J⁻¹ i k) ∧
          (∀ k : Fin (m x+1),rationalNodeValue G (initial (y,k.val))=
            MvPolynomial.eval (fun l=>z l+r l) (initialAffineSystemEquation (A k))) ∧
          (∀ k : Fin (m x+1),rationalNodeValue G (target (y,k.val))=
            MvPolynomial.eval (fun l=>z l+r l) (V k)) ∧
          rationalNodeValue G (time y)=(v : ℚ)+1 := by
  exact canonical_normalization_packets_proof F m T I d degree coeffMag coeffSign coeffDen j c h hBits hHeight hm hT hI hd hDegree hCoeffMag hCoeffSign hCoeffDen hCoeffPositive
