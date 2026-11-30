-- Prove2me | solution 1 for APSCounting893.Main.uniform_prime_ranks
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:10:52.353968+00:00
-- url     : https://prove2.me/submissions/3102af46-3b54-4731-b4f6-74d68edc5da0

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_18.hex_3f.Def_APSCounting893_Main_ImplicitCountingArithmetic
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Theorems.hex_33.hex_ab.Thm_APSCounting893_Main_bounded_least_witness_graph_in_ch
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_73.hex_0f.Thm_APSCounting893_Main_polynomial_odd_prime_supply
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace APSCounting893.Main
open Cslib.BitString
open Turing.MultiTapeTM

lemma ofBits_eq_lsbValue (w : Word) : ofBits w=lsbValue w := by
  exact (lsbValue_eq_foldr_bit w).symm

lemma words_below_threshold_ncard (s t : ℕ) (ht : t ≤ 2^s) :
    Set.ncard {w : Word | w.length=s ∧ ofBits w<t}=t := by
  have he : {w : Word | w.length=s ∧ ofBits w<t}=
      lowBits s '' {n : ℕ | n<t} := by
    ext w
    constructor
    · rintro ⟨hlen,hval⟩
      refine ⟨ofBits w,hval,?_⟩
      rw [ofBits_eq_lsbValue,←hlen,lowBits_lsbValue]
    · rintro ⟨n,hn,rfl⟩
      refine ⟨length_lowBits _ _,?_⟩
      rw [ofBits_eq_lsbValue,lsbValue_lowBits (hn.trans_le ht)]
      exact hn
  have hi : Set.InjOn (lowBits s) {n : ℕ | n<t} := by
    intro n hn m hm he
    have hv := congrArg lsbValue he
    simpa only [lsbValue_lowBits (hn.trans_le ht),lsbValue_lowBits (hm.trans_le ht)] using hv
  rw [he,hi.ncard_image]
  have hr : {n : ℕ | n<t}=(Finset.range t : Set ℕ) := by ext n;simp
  rw [hr]
  simp

lemma words_fixed_length_ncard (s : ℕ) : Set.ncard {w : Word | w.length=s}=2^s := by
  have he : {w : Word | w.length=s}={w : Word | w.length=s ∧ ofBits w<2^s} := by
    ext w
    constructor
    · intro h
      have hlen : w.length=s := h
      exact ⟨h,by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w⟩
    · exact And.left
  rw [he,words_below_threshold_ncard s (2^s) le_rfl]

lemma words_at_least_threshold_ncard (s t : ℕ) :
    Set.ncard {w : Word | w.length=s ∧ t≤ofBits w}=2^s-t := by
  classical
  let U : Set Word := {w | w.length=s}
  let V : Set Word := {w | w.length=s ∧ ofBits w<t}
  have hu : U.Finite := by
    apply Set.finite_of_ncard_ne_zero
    apply Nat.ne_of_gt
    rw [show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    positivity
  have hv : V ⊆ U := fun _ h => h.1
  have he : {w : Word | w.length=s ∧ t≤ofBits w}=U\V := by ext w;simp [U,V];omega
  rw [he,Set.ncard_sdiff hv (hu.subset hv),show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
  by_cases ht : t≤2^s
  · rw [show V={w : Word | w.length=s ∧ ofBits w<t} by rfl,words_below_threshold_ncard s t ht]
  · have hV : V=U := by
      ext w
      constructor
      · exact fun h => h.1
      · intro h;refine ⟨h,?_⟩
        have hlen : w.length=s := h
        have hb : ofBits w<2^s := by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w
        omega
    rw [hV,show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    omega

end APSCounting893.Main
end Component_1

section Component_2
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
end Component_2

section Component_3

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
end Component_3

section Component_4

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
end Component_4

section Component_5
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
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def naturalLessQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let witnessWord := Turing.MultiTapeTM.dropFrame z
  if ofBits (Turing.MultiTapeTM.dropFrame whole)<ofBits witnessWord then
    [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe whole)++witnessWord
  else [true,false]

lemma native_naturalLessQuery : ComputableTidilyInPolyTime naturalLessQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hw := ComputableTidilyInPolyTime.dropFrame
  have ht := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hv := bitsToNat.comp hw
  have hcmp := binary_lt' ht hv
  have hdomain := ComputableTidilyInPolyTime.unframe.comp hwhole
  have hyes := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hdomain) hw)
  have hh := ite_decide hcmp hyes (const [true,false])
  exact hh.of_enc_eq (fun z => rfl)

lemma naturalLessQuery_semantics (F : Word → ℕ) (z w : Word) :
    taggedOracle (NaturalGraphLanguage F) (naturalLessQuery (pairWord z w)) ↔
      ofBits (Turing.MultiTapeTM.dropFrame z)<ofBits w ∧
        F (Turing.MultiTapeTM.unframe z)=ofBits w := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalLessQuery,unframe_frame_append,dropFrame_frame_append]
  by_cases h : ofBits (Turing.MultiTapeTM.dropFrame z)<ofBits w
  · simp [h,taggedOracle,NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,List.append_assoc]
  · simp [h,taggedOracle]

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def graphFromLessQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let v := ofBits (Turing.MultiTapeTM.dropFrame whole)
  if (Turing.MultiTapeTM.dropFrame z).headD false then [false,true]++whole
  else if v=0 then [true,true]
  else [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe whole)++(v-1).bits

lemma native_graphFromLessQuery : ComputableTidilyInPolyTime graphFromLessQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hv := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hhead := (headD (encA:=encBool) (encL:=encBits) false).comp ComputableTidilyInPolyTime.dropFrame
  have hupper := bitsAppend (const [false,true]) hwhole
  have hlowerWord := bitsAppend ((bitsFrame encBits).comp (ComputableTidilyInPolyTime.unframe.comp hwhole))
    (natBits.comp (binary_sub' hv (const 1)))
  have hlower := ite_decide (decide_eq' hv (const 0)) (const [true,true])
    (bitsAppend (const [false,false]) hlowerWord)
  have hh := hhead.cond hupper hlower
  exact hh.of_enc_eq (fun z => rfl)

lemma graphFromLessQuery_semantics (F : Word → ℕ) (z : Word) (b : Bool) :
    taggedOracle (NaturalLessLanguage F) (graphFromLessQuery (pairWord z [b])) ↔
      if b then ¬ ofBits (Turing.MultiTapeTM.dropFrame z)<F (Turing.MultiTapeTM.unframe z)
      else ofBits (Turing.MultiTapeTM.dropFrame z)=0 ∨
        ofBits (Turing.MultiTapeTM.dropFrame z)-1<F (Turing.MultiTapeTM.unframe z) := by
  have he : pairWord z [b]=Turing.MultiTapeTM.frame z++[b] := rfl
  rw [he]
  simp only [graphFromLessQuery,unframe_frame_append,dropFrame_frame_append,List.headD_cons]
  cases b with
  | true => simp [taggedOracle,NaturalLessLanguage]
  | false =>
    by_cases hv : ofBits (Turing.MultiTapeTM.dropFrame z)=0
    · simp [hv,taggedOracle]
    · have hbits (n : ℕ) : ofBits n.bits=n := Nat.foldr_bit_bits n
      simp [hv,taggedOracle,NaturalLessLanguage,unframe_frame_append,dropFrame_frame_append,
        hbits,List.append_assoc]

lemma forall_one_bit_word (P : Word → Prop) :
    (∀ w : Word,w.length=1 → P w) ↔ P [false] ∧ P [true] := by
  constructor
  · intro h;exact ⟨h [false] rfl,h [true] rfl⟩
  · rintro ⟨hf,ht⟩ w hw
    cases w with
    | nil => simp at hw
    | cons b w =>
      have hnil : w=[] := List.length_eq_zero_iff.mp (by simpa using hw)
      subst w
      cases b <;> assumption

lemma AtCHLevel.graph_from_less {F : Word → ℕ} {j : ℕ}
    (hless : AtCHLevel j (NaturalLessLanguage F)) :
    AtCHLevel (j+3) (NaturalGraphLanguage F) := by
  have hh := hless.native_tagged_forall graphFromLessQuery
    native_graphFromLessQuery.computableInPolyTime 1 0 (by decide)
  have he : (fun z => ∀ w : Word,w.length=polyBound 1 0 z.length →
      taggedOracle (NaturalLessLanguage F) (graphFromLessQuery (pairWord z w)))=NaturalGraphLanguage F := by
    funext z
    apply propext
    simp only [polyBound,pow_zero,mul_one,forall_one_bit_word,graphFromLessQuery_semantics,
      Bool.false_eq_true,ite_false,ite_true]
    change (ofBits (Turing.MultiTapeTM.dropFrame z)=0 ∨
      ofBits (Turing.MultiTapeTM.dropFrame z)-1<F (Turing.MultiTapeTM.unframe z)) ∧
      ¬ ofBits (Turing.MultiTapeTM.dropFrame z)<F (Turing.MultiTapeTM.unframe z) ↔
      F (Turing.MultiTapeTM.unframe z)=ofBits (Turing.MultiTapeTM.dropFrame z)
    omega
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_polyBound_unary (a b : ℕ) : ComputableTidilyInPolyTime
    (polyBound a b) encUnary encUnary := by
  have hi := id' (encIn:=encUnary)
  have hplus := unary_add.comp (hi.prod (const 1))
  have hp := (unary_pow b).comp hplus
  have hh := unary_mul.comp ((const a).prod hp)
  exact hh.of_enc_eq (fun n => rfl)

def smallSumQuery (a b c d : ℕ) (z : Word) : Word :=
  let countInput := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe countInput
  let w := Turing.MultiTapeTM.dropFrame z
  let r := polyBound a b x.length
  let s := polyBound c d x.length
  if r+s≤w.length ∧ (w.drop (r+s)).all (!·)=true then
    [false,false]++Turing.MultiTapeTM.frame (Turing.MultiTapeTM.frame x++w.take r)++
      (w.drop r).take s
  else [true,false]

lemma native_smallSumQuery (a b c d : ℕ) : ComputableTidilyInPolyTime
    (smallSumQuery a b c d) encBits encBits := by
  have hx := ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.unframe
  have hw := ComputableTidilyInPolyTime.dropFrame
  have hn := length_bits.comp hx
  have hr := (native_polyBound_unary a b).comp hn
  have hs := (native_polyBound_unary c d).comp hn
  have htotal := unary_add.comp (hr.prod hs)
  have hlength := length_bits.comp hw
  have hlengthok := unary_le' htotal hlength
  have hpad := bitsDropWithInput hw htotal
  have hbitsok := allWithEncoding (encA:=encBool) (encL:=encBits)
    (bool_not.comp (snd encBits encBool)) (id' (encIn:=encBits)) hpad
  have hguard := decide_and hlengthok (decide_eq' hbitsok (const true))
  have hindex := bitsTakeWithInput hw hr
  have hvalue := bitsTakeWithInput (bitsDropWithInput hw hr) hs
  have hterm := bitsAppend ((bitsFrame encBits).comp hx) hindex
  have hquery := bitsAppend (const [false,false]) (bitsAppend ((bitsFrame encBits).comp hterm) hvalue)
  have hh := ite_decide hguard hquery (const [true,false])
  exact hh.of_enc_eq (fun z => rfl)

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
def crtPrimeBound (B : ℕ) : ℕ := 4*((B+1)*(8*((B+1)+1))+1)
def primeSupplyExponent (k : ℕ) : ℕ := (k+10)^4
def primeSupplyBound (k : ℕ) : ℕ := crtPrimeBound (primeSupplyExponent k)


lemma odd_prime_supply (k : ℕ) : k ≤ oddPrimeCount (primeSupplyBound k) := by
  simpa only [primeSupplyBound,primeSupplyExponent,crtPrimeBound] using polynomial_odd_prime_supply k
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main

lemma oddPrimeCount_zero : oddPrimeCount 0=0 := by simp [oddPrimeCount,show ¬Nat.Prime 0 by decide]

lemma oddPrimeCount_step (p : ℕ) :
    oddPrimeCount (p+1)=
      if (p+1).Prime ∧ p+1≠2 then oddPrimeCount p+1 else oddPrimeCount p := by
  classical
  unfold oddPrimeCount
  rw [Finset.range_add_one,Finset.filter_insert]
  by_cases h : (p+1).Prime ∧ p+1≠2
  · have hnot : p+1 ∉ (Finset.range (p+1)).filter (fun q => q.Prime ∧ q≠2) := by simp
    simp only [if_pos h,Finset.card_insert_of_notMem hnot]
  · rw [if_neg h,if_neg h]

lemma oddPrimeCount_mono {p q : ℕ} (h : p ≤ q) :
    oddPrimeCount p ≤ oddPrimeCount q := by
  unfold oddPrimeCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

lemma oddPrimeCount_previous (p : ℕ) (hp : 0 < p) :
    oddPrimeCount p=
      if p.Prime ∧ p≠2 then oddPrimeCount (p-1)+1 else oddPrimeCount (p-1) := by
  have hs := oddPrimeCount_step (p-1)
  simpa only [Nat.sub_add_cancel hp] using hs

lemma odd_prime_rank_witness (k : ℕ) (hk : 0 < k) :
    ∃ p : ℕ,p ≤ primeSupplyBound k ∧ p.Prime ∧ p≠2 ∧
      oddPrimeCount p=k ∧ oddPrimeCount (p-1)+1=k := by
  classical
  have hex : ∃ p : ℕ,k ≤ oddPrimeCount p := ⟨primeSupplyBound k,odd_prime_supply k⟩
  let p := Nat.find hex
  have hkp : k ≤ oddPrimeCount p := Nat.find_spec hex
  have hp : 0 < p := by
    by_contra hn
    have he : p=0 := by omega
    rw [he,oddPrimeCount_zero] at hkp
    omega
  have hprev : oddPrimeCount (p-1) < k := by
    have hh := Nat.find_min hex (by change p-1 < p;omega)
    omega
  have hs := oddPrimeCount_previous p hp
  have hprime : p.Prime ∧ p≠2 := by
    by_contra hn
    rw [if_neg hn] at hs
    omega
  rw [if_pos hprime] at hs
  refine ⟨p,Nat.find_min' hex (odd_prime_supply k),hprime.1,hprime.2,?_,?_⟩ <;> omega

lemma odd_prime_rank_unique (k p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (hpk : oddPrimeCount p=k) (hpm : oddPrimeCount (p-1)+1=k)
    (hqk : oddPrimeCount q=k) (hqm : oddPrimeCount (q-1)+1=k) : p=q := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hm := oddPrimeCount_mono (by omega : p ≤ q-1)
    omega
  · have hm := oddPrimeCount_mono (by omega : q ≤ p-1)
    omega

lemma odd_prime_of_rank_increment (p k : ℕ) (hp : 0 < p)
    (hpk : oddPrimeCount p=k) (hpm : oddPrimeCount (p-1)+1=k) :
    p.Prime ∧ p≠2 := by
  have hs := oddPrimeCount_previous p hp
  by_contra hn
  rw [if_neg hn] at hs
  omega

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def primeRankQuery (z : Word) : Word :=
  let root := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe root
  let p := ofBits (Turing.MultiTapeTM.dropFrame root)
  let k := ofBits x.tail
  if x.headD false then
    [false,false]++Turing.MultiTapeTM.frame x.tail++p.bits
  else if k=0 then [true,decide (p=0)]
  else if p=0 then [true,false]
  else if (Turing.MultiTapeTM.dropFrame z).headD false then
    [false,false]++Turing.MultiTapeTM.frame (false::(p-1).bits)++(k-1).bits
  else [false,false]++Turing.MultiTapeTM.frame (false::p.bits)++k.bits

def primeRankPredicate (C : Word → ℕ) : Language := fun root =>
  let x := Turing.MultiTapeTM.unframe root
  let p := ofBits (Turing.MultiTapeTM.dropFrame root)
  let k := ofBits x.tail
  if x.headD false then C x.tail=p
  else if k=0 then p=0
  else p≠0 ∧ C (false::p.bits)=k ∧ C (false::(p-1).bits)=k-1

attribute [local irreducible] primeRankQuery primeRankPredicate

lemma native_primeRankQuery : ComputableTidilyInPolyTime primeRankQuery encBits encBits := by
  have hr := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hr
  have ht := bitsTail.comp hx
  have hp := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hr)
  have hk := bitsToNat.comp ht
  have hmode := (headD (encA:=encBool) (encL:=encBits) false).comp hx
  have hsel := (headD (encA:=encBool) (encL:=encBits) false).comp
    ComputableTidilyInPolyTime.dropFrame
  have hpb := natBits.comp hp
  have hkb := natBits.comp hk
  have hpm := natBits.comp (binary_sub' hp (const 1))
  have hkm := natBits.comp (binary_sub' hk (const 1))
  have hcarry := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp ht) hpb)
  have hpos := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp (bitsCons (const false) hpb)) hkb)
  have hprev := bitsAppend (const [false,false])
    (bitsAppend ((bitsFrame encBits).comp (bitsCons (const false) hpm)) hkm)
  have hzero := bitsCons (const true)
    (bitsCons (decide_eq' hp (const 0)) (const []))
  have hh := hmode.cond hcarry
    (ite_decide (decide_eq' hk (const 0)) hzero
      (ite_decide (decide_eq' hp (const 0)) (const [true,false])
        (hsel.cond hprev hpos)))
  exact hh.of_enc_eq (fun z => by unfold primeRankQuery;rfl)

lemma primeRankQuery_quantified (C : Word → ℕ) (root : Word) :
    (∀ sel : Word,sel.length=1 →
      taggedOracle (NaturalGraphLanguage C) (primeRankQuery (pairWord root sel))) ↔
      primeRankPredicate C root := by
  rw [forall_one_bit_word]
  unfold primeRankQuery primeRankPredicate
  simp only [unframe_pairWord,dropFrame_pairWord,List.headD_cons]
  split_ifs <;>
    simp only [List.append_assoc,List.cons_append,List.nil_append,taggedOracle,
      NaturalGraphLanguage,unframe_frame_append,dropFrame_frame_append,ofBits,
      Nat.foldr_bit_bits,decide_eq_true_eq] <;> tauto

lemma AtCHLevel.prime_rank_predicate {C : Word → ℕ} {j : ℕ}
    (hC : AtCHLevel j (NaturalGraphLanguage C)) :
    AtCHLevel (j+3) (primeRankPredicate C) := by
  have hh := hC.native_tagged_forall primeRankQuery native_primeRankQuery.computableInPolyTime
    1 0 (by decide)
  convert hh using 1
  funext root
  apply propext
  simpa only [polyBound,pow_zero,mul_one] using (primeRankQuery_quantified C root).symm

def primeRankUpper (x : Word) : ℕ := primeSupplyBound (ofBits x.tail)

lemma native_primeRankUpper : ComputableTidilyInPolyTime primeRankUpper encBits encNat := by
  have hk := bitsToNat.comp bitsTail
  have ht := binary_add' hk (const 10)
  have hs := binary_mul' ht ht
  have hH := binary_mul' hs hs
  have h1 := binary_add' hH (const 1)
  have h2 := binary_add' hH (const 2)
  have hq := binary_mul' (const 4)
    (binary_add' (binary_mul' h1 (binary_mul' (const 8) h2)) (const 1))
  exact hq.of_enc_eq (fun x => by
    unfold primeRankUpper primeSupplyBound primeSupplyExponent crtPrimeBound
    simp only [Function.comp_apply]
    congr 1
    ring)

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
namespace APSCounting893.Main
lemma boundedLeastValue_lt (A : Language) (a b : ℕ) (x : Word) :
    boundedLeastValue A a b x < 2^polyBound a b x.length := by
  classical
  unfold boundedLeastValue
  split_ifs with h
  · exact (Nat.find_spec h).1
  · positivity

lemma AtCHLevel.bounded_least_graph {A : Language} {j : ℕ} (hA : AtCHLevel j A) (a b : ℕ) :
    AtCHLevel (j+8) (NaturalGraphLanguage (boundedLeastValue A a b)) :=
  bounded_least_witness_graph_in_ch A j a b hA
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

noncomputable def primeRankSelection (C : Word → ℕ) (a b : ℕ) : Word → ℕ :=
  boundedLeastValue (primeRankPredicate C) a b

attribute [local irreducible] primeRankSelection boundedLeastValue Nat.find

lemma boundedLeastValue_unique (A : Language) (a b : ℕ) (x : Word) (v : ℕ)
    (hv : v < 2^polyBound a b x.length)
    (hA : A (Turing.MultiTapeTM.frame x++v.bits))
    (huniq : ∀ n : ℕ,A (Turing.MultiTapeTM.frame x++n.bits) → n=v) :
    boundedLeastValue A a b x=v := by
  classical
  have hex : ∃ n : ℕ,n < 2^polyBound a b x.length ∧
      A (Turing.MultiTapeTM.frame x++n.bits) := ⟨v,hv,hA⟩
  unfold boundedLeastValue
  rw [dif_pos hex]
  exact huniq _ (Nat.find_spec hex).2

lemma primeRankPredicate_carry (C : Word → ℕ) (x : Word) (n : ℕ) :
    primeRankPredicate C (Turing.MultiTapeTM.frame (true::x)++n.bits) ↔ C x=n := by
  simp only [primeRankPredicate,unframe_frame_append,dropFrame_frame_append,
    List.headD_cons,List.tail_cons,ite_true,ofBits,Nat.foldr_bit_bits]

lemma primeRankPredicate_compute (C : Word → ℕ) (k n : ℕ) (hk : 0 < k) :
    primeRankPredicate C (Turing.MultiTapeTM.frame (false::k.bits)++n.bits) ↔
      n≠0 ∧ C (false::n.bits)=k ∧ C (false::(n-1).bits)=k-1 := by
  simp only [primeRankPredicate,unframe_frame_append,dropFrame_frame_append,
    List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,ofBits,Nat.foldr_bit_bits,
    if_neg (by omega : k≠0)]

lemma primeRankSelection_bits (C : Word → ℕ) (a b : ℕ) (x : Word) :
    (primeRankSelection C a b x).bits.length ≤ polyBound a b x.length := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  simpa only [primeRankSelection] using boundedLeastValue_lt (primeRankPredicate C) a b x

lemma AtCHLevel.prime_rank_selection {C : Word → ℕ} {j : ℕ}
    (hC : AtCHLevel j (NaturalGraphLanguage C)) (a b : ℕ) :
    AtCHLevel (j+11) (NaturalGraphLanguage (primeRankSelection C a b)) := by
  have hh := hC.prime_rank_predicate.bounded_least_graph a b
  simpa only [primeRankSelection,Nat.add_assoc] using hh

lemma primeRankSelection_carry (C : Word → ℕ) (a b : ℕ)
    (hC : ∀ x,(C x).bits.length ≤ polyBound a b (true::x).length) (x : Word) :
    primeRankSelection C a b (true::x)=C x := by
  unfold primeRankSelection
  apply boundedLeastValue_unique
  · exact Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hC x)
  · exact (primeRankPredicate_carry C x _).mpr rfl
  · intro n hn
    exact ((primeRankPredicate_carry C x n).mp hn).symm

lemma primeRankSelection_zero (C : Word → ℕ) (a b : ℕ) :
    primeRankSelection C a b (false::(0 : ℕ).bits)=0 := by
  unfold primeRankSelection
  apply boundedLeastValue_unique
  · positivity
  · simp only [primeRankPredicate,unframe_frame_append,dropFrame_frame_append,
      List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,ofBits,Nat.foldr_bit_bits,ite_true]
  · intro n hn
    simpa only [primeRankPredicate,unframe_frame_append,dropFrame_frame_append,
      List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false,ofBits,Nat.foldr_bit_bits,ite_true] using hn

lemma primeRankSelection_compute (C : Word → ℕ) (a b : ℕ)
    (hCount : ∀ B : Word,C (false::B)=oddPrimeCount (ofBits B))
    (hUpper : ∀ x,(primeRankUpper x).bits.length ≤ polyBound a b x.length)
    (k : ℕ) (hk : 0 < k) :
    let p := primeRankSelection C a b (false::k.bits)
    p.Prime ∧ p≠2 ∧ oddPrimeCount p=k ∧ p ≤ primeSupplyBound k := by
  dsimp only
  obtain ⟨p,hpB,hp,hp2,hpk,hpm⟩ := odd_prime_rank_witness k hk
  have hsize : p.bits.length ≤ polyBound a b (false::k.bits).length := by
    have hs := Nat.size_le_size hpB
    have hU := hUpper (false::k.bits)
    have he : primeRankUpper (false::k.bits)=primeSupplyBound k := by
      simp only [primeRankUpper,List.tail_cons,ofBits,Nat.foldr_bit_bits]
    rw [he] at hU
    have hs' : p.bits.length ≤ (primeSupplyBound k).bits.length := by
      simpa only [Nat.size_eq_bits_len] using hs
    exact hs'.trans hU
  have hmem : primeRankPredicate C (Turing.MultiTapeTM.frame (false::k.bits)++p.bits) := by
    apply (primeRankPredicate_compute C k p hk).mpr
    refine ⟨hp.ne_zero,?_,?_⟩
    · rw [hCount]
      simpa only [ofBits,Nat.foldr_bit_bits] using hpk
    · rw [hCount]
      simp only [ofBits,Nat.foldr_bit_bits]
      omega
  have huniq : ∀ n : ℕ,primeRankPredicate C
      (Turing.MultiTapeTM.frame (false::k.bits)++n.bits) → n=p := by
    intro n hn
    obtain ⟨hn0,hnk,hnm⟩ := (primeRankPredicate_compute C k n hk).mp hn
    rw [hCount] at hnk hnm
    simp only [ofBits,Nat.foldr_bit_bits] at hnk hnm
    exact odd_prime_rank_unique k n p (by omega) hp.pos hnk (by omega) hpk hpm
  have he : primeRankSelection C a b (false::k.bits)=p := by
    unfold primeRankSelection
    exact boundedLeastValue_unique _ a b _ p
      (Nat.size_le.mp (by simpa only [Nat.size_eq_bits_len] using hsize)) hmem huniq
  rw [he]
  exact ⟨hp,hp2,hpk,hpB⟩

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma uniform_prime_ranks_proof (C : Word → ℕ) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage C))
    (hC : ∀ x,(C x).bits.length ≤ polyBound c d x.length)
    (hCount : ∀ B : Word,C (false::B)=oddPrimeCount (ofBits B)) :
    ∃ (E : Word → ℕ) (a b : ℕ),
      AtCHLevel (j+11) (NaturalGraphLanguage E) ∧
      (∀ x,(E x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,E (true::x)=C x) ∧
      E (false::(0 : ℕ).bits)=0 ∧
      (∀ k : ℕ,0 < k →
        (E (false::k.bits)).Prime ∧ E (false::k.bits)≠2 ∧
          oddPrimeCount (E (false::k.bits))=k ∧
          E (false::k.bits) ≤ 4*(((k+10)^4+1)*(8*((k+10)^4+2))+1)) := by
  obtain ⟨u,v,hlen⟩ := native_primeRankUpper.polyBounded_length.exists_le
  have hU : ∀ x,(primeRankUpper x).bits.length ≤ polyBound u v x.length := by
    simpa only [encBits_apply,encNat_apply,polyBound] using hlen
  let a := c+u+1
  let b := max d v
  have hCU : ∀ x,(C x).bits.length ≤ polyBound a b (true::x).length := by
    intro x
    apply (hC x).trans
    apply Nat.mul_le_mul (by dsimp [a];omega)
    exact (Nat.pow_le_pow_left (by simp : x.length+1 ≤ (true::x).length+1) d).trans
      (Nat.pow_le_pow_right (by simp) (le_max_left d v))
  have hUU : ∀ x,(primeRankUpper x).bits.length ≤ polyBound a b x.length := by
    intro x
    apply (hU x).trans
    exact Nat.mul_le_mul (by dsimp [a];omega)
      (Nat.pow_le_pow_right (by omega) (le_max_right d v))
  refine ⟨primeRankSelection C a b,a,b,hG.prime_rank_selection a b,
    primeRankSelection_bits C a b,primeRankSelection_carry C a b hCU,
    primeRankSelection_zero C a b,?_⟩
  intro k hk
  simpa only [primeSupplyBound,primeSupplyExponent,crtPrimeBound] using
    primeRankSelection_compute C a b hCount hUU k hk

end APSCounting893.Main
end Component_17

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (C : Word → ℕ) (j c d : ℕ)
    (hG : AtCHLevel j (NaturalGraphLanguage C))
    (hC : ∀ x,(C x).bits.length ≤ polyBound c d x.length)
    (hCount : ∀ B : Word,C (false::B)=oddPrimeCount (ofBits B)) :
    ∃ (E : Word → ℕ) (a b : ℕ),
      AtCHLevel (j+11) (NaturalGraphLanguage E) ∧
      (∀ x,(E x).bits.length ≤ polyBound a b x.length) ∧
      (∀ x,E (true::x)=C x) ∧
      E (false::(0 : ℕ).bits)=0 ∧
      (∀ k : ℕ,0 < k →
        (E (false::k.bits)).Prime ∧ E (false::k.bits)≠2 ∧
          oddPrimeCount (E (false::k.bits))=k ∧
          E (false::k.bits) ≤ 4*(((k+10)^4+1)*(8*((k+10)^4+2))+1)) := by
  exact uniform_prime_ranks_proof C j c d hG hC hCount
