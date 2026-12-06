-- Prove2me | solution 1 for PvsNP.delayed_write_track_has_exact_netlist
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T22:16:40.526579+00:00
-- url     : https://prove2.me/submissions/7729c7a5-2408-42fd-b6d7-618fb020562a

import Mathlib

set_option autoImplicit false

namespace PvsNP.DelayedWriteTrack

abbrev Str := List Bool

/-- Opcode and two operand addresses. -/
abbrev Gate := ℕ × ℕ × ℕ

/-- Constants, NOT, AND, OR, and copy. Out-of-range reads are total. -/
def gateValue (g : Gate) (w : Str) : Bool :=
  let a := w[g.2.1]?.getD false
  let b := w[g.2.2]?.getD false
  if g.1 = 0 then false
  else if g.1 = 1 then true
  else if g.1 = 2 then !a
  else if g.1 = 3 then a && b
  else if g.1 = 4 then a || b
  else a

private def appendGate (x : Str × Gate) : Str := gateValue x.2 x.1 :: x.1

/-- All inputs and derived wires, with the most recent result first. -/
def evalRegisters (g : List Gate) (w : Str) : Str :=
  g.foldl (fun bits next => appendGate (bits, next)) w

/-- The newest wire is the default single circuit output. -/
def eval (g : List Gate) (w : Str) : Bool := (evalRegisters g w).head?.getD false

/-- Every actual operand refers to an input or a previously emitted gate. -/
def Valid : ℕ → List Gate → Prop
  | _, [] => True
  | available, gate :: rest =>
    (if gate.1 < 2 then True
      else gate.2.1 < available ∧ (3 ≤ gate.1 ∧ gate.1 ≤ 4 → gate.2.2 < available)) ∧
      Valid (available + 1) rest

/-- Each stage waits at least this many steps before emitting an answer. -/
def clock (k : ℕ) : ℕ := (k + 2) ^ (k + 2).log2

/-- The permanent location of the descriptor answer in stage `k`. -/
def address (k j : ℕ) : ℕ := (k + 2) ^ 2 + j

def stageCap (h : ℕ) : ℕ := h.log2.sqrt

def lengthCap (h : ℕ) : ℕ := 2 ^ (stageCap h + 1)

/-- One timed final write per stage and descriptor, with index and delay constraints. -/
structure Schedule where
  stamp : ℕ × ℕ → Option (ℕ × Bool)
  fitted : ∀ key τ b, stamp key = some (τ, b) → clock key.1 ≤ τ ∧ key.2 ≤ (key.1 + 2).log2

def answerAt (sched : Schedule) (t site : ℕ) : Prop :=
  ∃ key τ, sched.stamp key = some (τ, true) ∧ τ ≤ t ∧ address key.1 key.2 = site

/-- Give time and site indices the same fixed width. Time is encoded as remaining time. -/
def width (h : ℕ) : ℕ := h.log2 + 1

def word (h n : ℕ) : Str := n.bits ++ List.replicate (width h - n.bits.length) false

end PvsNP.DelayedWriteTrack

open PvsNP.DelayedWriteTrack

namespace PvsNP.DelayedWriteTrack

theorem evalRegisters_append (g h : List Gate) (w : Str) :
    evalRegisters (g ++ h) w = evalRegisters h (evalRegisters g w) :=
  List.foldl_append

theorem evalRegisters_single (g : Gate) (w : Str) :
    evalRegisters [g] w = gateValue g w :: w := rfl

theorem evalRegisters_suffix (gs : List Gate) (w : Str) :
    ∃ fresh : Str, fresh.length = gs.length ∧ evalRegisters gs w = fresh ++ w := by
  induction gs generalizing w with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨fresh, hsize, hout⟩ := ih (gateValue g w :: w)
    refine ⟨fresh ++ [gateValue g w], by simp [hsize], ?_⟩
    change evalRegisters gs (gateValue g w :: w) = _
    rw [hout, List.append_assoc]
    rfl

def wireAt (w : Str) (i : ℕ) : Bool := w[i]?.getD false

theorem wireAt_shift (gs : List Gate) (w : Str) (i : ℕ) :
    wireAt (evalRegisters gs w) (gs.length + i) = wireAt w i := by
  obtain ⟨fresh, hsize, hout⟩ := evalRegisters_suffix gs w
  unfold wireAt
  rw [hout, List.getElem?_append_right (by omega)]
  congr 2
  omega

private theorem wireAt_zero (w : Str) : wireAt w 0 = w.head?.getD false := by
  cases w <;> rfl

inductive AddGate | conjoin | disjoin

def AddGate.opcode : AddGate → ℕ
  | .conjoin => 3
  | .disjoin => 4

def AddGate.value : AddGate → Bool → Bool → Bool
  | .conjoin => (· && ·)
  | .disjoin => (· || ·)

inductive Formula
  | lit (b : Bool)
  | input (i : ℕ)
  | neg (f : Formula)
  | combine (op : AddGate) (f g : Formula)

def Formula.eval : Formula → Str → Bool
  | .lit b, _ => b
  | .input i, w => wireAt w i
  | .neg f, w => !(f.eval w)
  | .combine op f g, w => op.value (f.eval w) (g.eval w)

def Formula.compile : Formula → ℕ → List Gate
  | .lit b, _ => [(b.toNat, 0, 0)]
  | .input i, before => [(5, before + i, 0)]
  | .neg f, before => f.compile before ++ [(2, 0, 0)]
  | .combine op f g, before =>
    let left := f.compile before
    let right := g.compile (left.length + before)
    left ++ right ++ [(op.opcode, right.length, 0)]

private theorem gate_comb (op : AddGate) (a b : ℕ) (w : Str) :
    gateValue (op.opcode, a, b) w = op.value (wireAt w a) (wireAt w b) := by
  cases op <;> rfl

theorem Formula.compile_correct (f : Formula) (previous input : Str) :
    wireAt (evalRegisters (f.compile previous.length) (previous ++ input)) 0 =
      f.eval input := by
  induction f generalizing previous with
  | lit b =>
    cases b <;> rfl
  | input i =>
    simp only [Formula.compile, evalRegisters_single, wireAt, List.getElem?_cons_zero, Option.getD_some,
      Formula.eval, gateValue, show ¬ (5 : ℕ) = 0 by decide, show ¬ (5 : ℕ) = 1 by decide,
      show ¬ (5 : ℕ) = 2 by decide, show ¬ (5 : ℕ) = 3 by decide, show ¬ (5 : ℕ) = 4 by decide,
      if_false]
    rw [List.getElem?_append_right (by omega)]
    simp
  | neg f ih =>
    simp only [Formula.compile, evalRegisters_append, evalRegisters_single,
      Formula.eval, wireAt_zero, List.head?_cons, Option.getD_some]
    change (!(wireAt (evalRegisters (f.compile previous.length) (previous ++ input)) 0)) =
      !(f.eval input)
    rw [ih]
  | combine op f g ihf ihg =>
    let left := f.compile previous.length
    let right := g.compile (left.length + previous.length)
    let lreg := evalRegisters left (previous ++ input)
    let rreg := evalRegisters right lreg
    have hl : wireAt lreg 0 = f.eval input := ihf previous
    obtain ⟨block, hsize, hblock⟩ := evalRegisters_suffix left (previous ++ input)
    have split : lreg = (block ++ previous) ++ input := by
      rw [List.append_assoc]
      exact hblock
    have hr : wireAt rreg 0 = g.eval input := by
      simpa [rreg, right, hsize, ← split] using ihg (block ++ previous)
    simp only [Formula.compile, Formula.eval, evalRegisters_append, evalRegisters_single]
    change gateValue (op.opcode, right.length, 0) rreg =
      op.value (f.eval input) (g.eval input)
    have hleft : wireAt rreg right.length = wireAt lreg 0 := by
      simpa only [Nat.add_zero] using wireAt_shift right lreg 0
    rw [gate_comb, hleft, hl, hr]


/-- The number of gates used by the stock formula compiler. -/
def Formula.size : Formula → ℕ
  | .lit _ | .input _ => 1
  | .neg f => f.size + 1
  | .combine _ f g => f.size + g.size + 1

/-- Only the first `width` input registers are used. -/
def Formula.inputsBelow (width : ℕ) : Formula → Prop
  | .lit _ => True
  | .input i => i < width
  | .neg f => f.inputsBelow width
  | .combine _ f g => f.inputsBelow width ∧ g.inputsBelow width

@[simp] theorem Formula.compile_length (f : Formula) (before : ℕ) :
    (f.compile before).length = f.size := by
  induction f generalizing before <;> simp [Formula.compile, Formula.size, Nat.add_assoc, *]

private theorem valid_append (n : ℕ) (a b : List Gate) :
    Valid n (a ++ b) ↔ Valid n a ∧ Valid (a.length + n) b := by
  induction a generalizing n with
  | nil => simp [Valid]
  | cons x a ih =>
    simp only [List.cons_append, Valid, ih, List.length_cons]
    rw [show a.length + (n + 1) = a.length + 1 + n by omega, and_assoc]

private theorem Formula.compile_valid (f : Formula) (w before : ℕ) (hf : f.inputsBelow w) :
    Valid (before + w) (f.compile before) := by
  induction f generalizing before with
  | lit b => cases b <;> simp [Formula.compile, Valid]
  | input i =>
    change i < w at hf
    simp [Formula.compile, Valid]
    omega
  | neg f ih =>
    have haveBody := ih before hf
    rw [Formula.compile, valid_append]
    refine ⟨haveBody, ?_⟩
    have hsize : 0 < (f.compile before).length := by
      cases f <;> simp [Formula.compile]
    change (0 < (f.compile before).length + (before + w) ∧
      (3 ≤ (2 : ℕ) ∧ (2 : ℕ) ≤ 4 → 0 < (f.compile before).length + (before + w))) ∧ True
    have hpositive : 0 < (f.compile before).length + (before + w) := by omega
    exact ⟨⟨hpositive, fun _ => hpositive⟩, trivial⟩
  | combine op f g ihf ihg =>
    let left := f.compile before
    let right := g.compile (left.length + before)
    change Valid (before + w) (left ++ right ++ [(op.opcode, right.length, 0)])
    rw [valid_append, valid_append]
    refine ⟨⟨ihf before hf.1, ?_⟩, ?_⟩
    · simpa only [Nat.add_assoc] using ihg (left.length + before) hf.2
    · have hsize : 0 < left.length := by
        cases f <;> simp [left, Formula.compile]
      cases op <;> simp [Valid, AddGate.opcode] <;> omega

private theorem Formula.inputsBelow_mono (f : Formula) {a b : ℕ} (h : a ≤ b)
    (hf : f.inputsBelow a) : f.inputsBelow b := by
  induction f with
  | lit bit => trivial
  | input i => exact lt_of_lt_of_le hf h
  | neg x ih => exact ih hf
  | combine op x y ihx ihy => exact ⟨ihx hf.1, ihy hf.2⟩

namespace Word

def value : List Bool → ℕ
  | [] => 0
  | b::bs => b.toNat+2*value bs

@[simp] theorem value_nil : value []=0 := rfl
@[simp] theorem value_cons (b : Bool) (xs : List Bool) : value (b::xs)=b.toNat+2*value xs := rfl

 theorem value_bits (n : ℕ) : value n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => rw [Nat.bits_append_bit n b hn,value_cons,ih,Nat.bit_val]; omega

 theorem value_zero (xs : List Bool) : value xs=0 ↔ ∀ b∈xs,b=false := by
  induction xs with
  | nil => simp
  | cons b xs ih => simp only [value_cons,Nat.add_eq_zero_iff,Nat.mul_eq_zero,OfNat.ofNat_ne_zero,false_or,Bool.toNat_eq_zero,ih,List.forall_mem_cons]

end Word

/-- Fold a little-endian comparison from the least to most significant bit.
On equality of the compared bits, leave the incoming predicate unchanged. -/
private def compareFrom (i : ℕ) (old : Formula) : Str → Formula
  | [] => old
  | bit :: bs => compareFrom (i+1)
      (.combine (if bit then .disjoin else .conjoin) (.neg (.input i)) old) bs

private theorem compareFrom_eval (pre input target : Str) (old : Formula)
    (len : input.length = target.length) :
    (compareFrom pre.length old target).eval (pre ++ input) =
      decide (Word.value input < Word.value target ∨
        Word.value input = Word.value target ∧ old.eval (pre ++ input) = true) := by
  induction target generalizing pre input old with
  | nil =>
    have h : input = [] := List.length_eq_zero_iff.mp len
    rw [h]
    simp only [List.append_nil]
    cases hval : old.eval pre <;> simp [compareFrom, hval]
  | cons b bs ih =>
    cases input with
    | nil => simp at len
    | cons a as =>
      have hlen : as.length = bs.length := by simpa using len
      let next := Formula.combine (if b then .disjoin else .conjoin)
        (.neg (.input pre.length)) old
      have recur := ih (pre++[a]) as next hlen
      simp only [List.length_append,List.length_cons,List.length_nil,List.append_assoc,
        List.singleton_append] at recur
      change (compareFrom (pre.length+1) next bs).eval (pre ++ a::as) = _
      rw [recur]
      have bitRead : wireAt (pre++a::as) pre.length = a := by simp [wireAt]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, next, Word.value_cons, Formula.eval, bitRead]
      generalize h : old.eval (pre++a::as) = low
      cases a <;> cases b <;> cases low <;>
        simp [AddGate.value] <;> omega

private theorem compareFrom_size (i : ℕ) (old : Formula) (target : Str) :
    (compareFrom i old target).size = old.size + 3*target.length := by
  induction target generalizing i old with
  | nil => simp [compareFrom]
  | cons b bs ih =>
    simp only [compareFrom, ih, Formula.size,List.length_cons]
    omega

private theorem compareFrom_inputs (i width : ℕ) (old : Formula) (target : Str)
    (ht : i + target.length ≤ width) (ho : old.inputsBelow width) :
    (compareFrom i old target).inputsBelow width := by
  induction target generalizing i old with
  | nil => exact ho
  | cons b bs ih =>
    simp only [compareFrom]
    apply ih
    · simp only [List.length_cons] at ht
      omega
    · refine ⟨?_,ho⟩
      change i < width
      simp only [List.length_cons] at ht
      omega

/-- Compare a binary input against a fixed width-matched word. -/
def leWord (target : Str) : Formula := compareFrom 0 (.lit true) target

theorem leWord_eval (input target : Str) (hlen : input.length = target.length) :
    (leWord target).eval input = decide (Word.value input ≤ Word.value target) := by
  have h := compareFrom_eval [] input target (.lit true) hlen
  simp only [List.length_nil, List.nil_append, Formula.eval, eq_self, and_true] at h
  unfold leWord
  exact h.trans (decide_eq_decide.mpr (show
    (Word.value input < Word.value target ∨ Word.value input = Word.value target) ↔
      Word.value input ≤ Word.value target by omega))

theorem leWord_size (target : Str) : (leWord target).size = 3*target.length+1 := by
  unfold leWord
  rw [compareFrom_size]
  simp [Formula.size, Nat.add_comm]

theorem leWord_inputsBelow (target : Str) : (leWord target).inputsBelow target.length :=
  compareFrom_inputs 0 target.length (.lit true) target (by omega) trivial

theorem fitted_stage_bounds (k h : ℕ) (delay : clock k ≤ h) :
    (k + 2).log2 ≤ stageCap h ∧ k < lengthCap h := by
  have hlog : 2 ^ (k + 2).log2 ≤ k + 2 := Nat.log2_self_le (by omega)
  have hsquare : 2 ^ ((k + 2).log2 * (k + 2).log2) ≤ h := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hlog _).trans delay
  have hpos : 0 < h := (by positivity : 0 < 2 ^ ((k + 2).log2 * (k + 2).log2)).trans_le hsquare
  have hcap : (k + 2).log2 ≤ stageCap h :=
    Nat.le_sqrt.mpr ((Nat.le_log2 (Nat.ne_of_gt hpos)).mpr hsquare)
  have hexp := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.add_le_add_right hcap 1)
  have hlt := Nat.lt_log2_self (n := k + 2)
  exact ⟨hcap, (show k < k + 2 by omega).trans (hlt.trans_le hexp)⟩

private def possibleKeys (h : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (lengthCap h)).product (Finset.range (stageCap h + 1))

private theorem mem_possibleKeys {key : ℕ × ℕ} {h : ℕ}
    (delay : clock key.1 ≤ h) (fit : key.2 ≤ (key.1 + 2).log2) :
    key ∈ possibleKeys h := by
  obtain ⟨idx, len⟩ := fitted_stage_bounds key.1 h delay
  simp [possibleKeys, len, show key.2 < stageCap h + 1 by omega]

private def positiveRecord (sched : Schedule) (h : ℕ) (key : ℕ × ℕ) : Option (ℕ × ℕ) :=
  match sched.stamp key with
  | some (τ, true) => if τ ≤ h ∧ address key.1 key.2 ≤ h then some (τ, address key.1 key.2) else none
  | _ => none

private noncomputable def records (sched : Schedule) (h : ℕ) : List (ℕ × ℕ) :=
  (possibleKeys h).toList.filterMap (positiveRecord sched h)

private theorem some_positiveRecord {sched : Schedule} {h : ℕ} {key record : ℕ × ℕ} :
    positiveRecord sched h key = some record ↔
      sched.stamp key = some (record.1, true) ∧ address key.1 key.2 = record.2 ∧
        record.1 ≤ h ∧ record.2 ≤ h := by
  obtain ⟨rt, rs⟩ := record
  unfold positiveRecord
  cases hs : sched.stamp key with
  | none => simp
  | some entry =>
    obtain ⟨τ, b⟩ := entry
    cases b
    · simp
    · by_cases hb : τ ≤ h ∧ address key.1 key.2 ≤ h
      · simp [hb]
        aesop
      · simp [hb]
        aesop

private theorem records_length (sched : Schedule) (h : ℕ) :
    (records sched h).length ≤ lengthCap h * (stageCap h + 1) := by
  unfold records
  refine (List.length_filterMap_le ..).trans ?_
  simp [possibleKeys]

private theorem records_correct (sched : Schedule) (h t site : ℕ) (ht : t ≤ h) (hs : site ≤ h) :
    (∃ record ∈ records sched h, record.1 ≤ t ∧ record.2 = site) ↔ answerAt sched t site := by
  constructor
  · rintro ⟨record, hr, htime, hsite⟩
    unfold records at hr
    obtain ⟨key, _, hpos⟩ := List.mem_filterMap.mp hr
    obtain ⟨hstamp, ha, _, _⟩ := some_positiveRecord.mp hpos
    exact ⟨key, record.1, hstamp, htime, ha.trans hsite⟩
  · rintro ⟨key, τ, hstamp, htime, hsite⟩
    obtain ⟨delay, fit⟩ := sched.fitted key τ true hstamp
    refine ⟨(τ, site), List.mem_filterMap.mpr ⟨key, ?_, ?_⟩, htime, rfl⟩
    · simpa using mem_possibleKeys (delay.trans (htime.trans ht)) fit
    · exact some_positiveRecord.mpr ⟨hstamp, hsite, htime.trans ht, hs⟩

private theorem record_bounds (sched : Schedule) (h : ℕ) {record : ℕ × ℕ}
    (hr : record ∈ records sched h) : record.1 ≤ h ∧ record.2 ≤ h := by
  obtain ⟨key, _, hpos⟩ := List.mem_filterMap.mp hr
  exact (some_positiveRecord (key := key)).mp hpos |>.2.2

private theorem word_length (h n : ℕ) (hn : n ≤ h) : (word h n).length = width h := by
  have hbits : n.bits.length ≤ width h := by
    rw [Nat.size_eq_bits_len, Nat.size_le]
    exact hn.trans_lt (Nat.lt_log2_self (n := h))
  simp [word]
  omega

private theorem value_append_false (x : Str) (zeros : ℕ) :
    Word.value (x ++ List.replicate zeros false) = Word.value x := by
  induction x with
  | nil =>
    simp only [List.nil_append, Word.value_nil, Word.value_zero]
    exact fun b hb => List.eq_of_mem_replicate hb
  | cons b bs ih => simp [ih]

theorem word_value (h n : ℕ) : Word.value (word h n) = n := by
  simp [word, value_append_false, Word.value_bits]

private theorem eval_append_pre (f : Formula) (a b : Str) (hf : f.inputsBelow a.length) :
    f.eval (a ++ b) = f.eval a := by
  induction f with
  | lit bit => rfl
  | input i => exact congrArg (·.getD false) (List.getElem?_append_left hf)
  | neg g ih => exact congrArg (!·) (ih hf)
  | combine op g r ihg ihr => exact congrArg₂ op.value (ihg hf.1) (ihr hf.2)

private def equalFrom (start : ℕ) : Str → Formula
  | [] => .lit true
  | bit :: bits =>
    let read := Formula.input start
    .combine .conjoin (if bit then read else .neg read) (equalFrom (start+1) bits)

private theorem equalFrom_correct (pre actual target : Str) (hlen : actual.length = target.length) :
    (equalFrom pre.length target).eval (pre ++ actual) = decide (actual = target) := by
  induction target generalizing pre actual with
  | nil => rw [List.length_eq_zero_iff.mp hlen]; rfl
  | cons bit bits ih =>
    cases actual with
    | nil => simp at hlen
    | cons a tail =>
      have htail : tail.length = bits.length := by simpa using hlen
      have hrec := ih (pre ++ [a]) tail htail
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
        List.singleton_append] at hrec
      have hbit : wireAt (pre ++ a::tail) pre.length = a := by simp [wireAt]
      change (Formula.combine .conjoin
        (if bit then .input pre.length else .neg (.input pre.length))
        (equalFrom (pre.length + 1) bits)).eval (pre ++ a::tail) = _
      simp only [Formula.eval, hrec]
      cases a <;> cases bit <;> simp [Formula.eval, hbit, AddGate.value]

private theorem equalFrom_size (start : ℕ) (target : Str) :
    (equalFrom start target).size ≤ 3 * target.length + 1 := by
  induction target generalizing start with
  | nil => simp [equalFrom, Formula.size]
  | cons bit bits ih =>
    have h := ih (start+1)
    cases bit <;> simp only [equalFrom, if_true, if_false, Bool.false_eq_true,
      Formula.size, List.length_cons] <;> omega

private def recordFormula (h : ℕ) (record : ℕ × ℕ) : Formula :=
  .combine .conjoin (leWord (word h (h - record.1))) (equalFrom (width h) (word h record.2))

private theorem recordFormula_correct (h t site : ℕ) (record : ℕ × ℕ)
    (ht : t ≤ h) (hs : site ≤ h) (hr : record.1 ≤ h ∧ record.2 ≤ h) :
    (recordFormula h record).eval (word h (h-t) ++ word h site) =
      decide (record.1 ≤ t ∧ record.2 = site) := by
  let timeWord := word h (h-t)
  let timeCut := word h (h-record.1)
  have htimeLen : timeWord.length = width h := word_length h _ (Nat.sub_le ..)
  have hcutLen : timeCut.length = width h := word_length h _ (Nat.sub_le ..)
  have hsiteLen := word_length h site hs
  have hrecordLen := word_length h record.2 hr.2
  have hbelow : (leWord timeCut).inputsBelow timeWord.length := by
    rw [htimeLen, ← hcutLen]
    exact leWord_inputsBelow _
  have htime : (leWord timeCut).eval timeWord = decide (record.1 ≤ t) := by
    rw [leWord_eval _ _ (htimeLen.trans hcutLen.symm)]
    simp only [timeWord, timeCut, word_value]
    exact decide_eq_decide.mpr (by omega)
  have haddress : word h site = word h record.2 ↔ record.2 = site := by
    constructor
    · intro hwords
      have hv := congrArg Word.value hwords
      simpa [word_value] using hv.symm
    · rintro rfl
      rfl
  unfold recordFormula
  change ((leWord timeCut).eval (timeWord ++ word h site) &&
    (equalFrom (width h) (word h record.2)).eval (timeWord ++ word h site)) = _
  rw [eval_append_pre _ _ _ hbelow, htime, ← htimeLen,
    equalFrom_correct _ _ _ (hsiteLen.trans hrecordLen.symm)]
  simp [haddress]

private theorem recordFormula_size (h : ℕ) (record : ℕ × ℕ) (hr : record.2 ≤ h) :
    (recordFormula h record).size ≤ 6 * width h + 3 := by
  have hEq := equalFrom_size (width h) (word h record.2)
  rw [word_length _ _ hr] at hEq
  simp only [recordFormula, Formula.size, leWord_size, word_length _ _ (Nat.sub_le ..)]
  omega

private def trackFormula (h : ℕ) : List (ℕ × ℕ) → Formula
  | [] => .lit false
  | record :: rest => .combine .disjoin (recordFormula h record) (trackFormula h rest)

private theorem trackFormula_correct (h t site : ℕ) (rs : List (ℕ × ℕ)) (ht : t ≤ h) (hs : site ≤ h)
    (hr : ∀ r ∈ rs, r.1 ≤ h ∧ r.2 ≤ h) :
    (trackFormula h rs).eval (word h (h-t) ++ word h site) = true ↔
      ∃ r ∈ rs, r.1 ≤ t ∧ r.2 = site := by
  induction rs with
  | nil => simp [trackFormula, Formula.eval]
  | cons record rest ih =>
    simp only [trackFormula, Formula.eval, AddGate.value, Bool.or_eq_true]
    rw [recordFormula_correct _ _ _ _ ht hs (hr record (by simp)),
      ih (fun r h => hr r (List.mem_cons_of_mem _ h))]
    simp only [decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (hh | ⟨r, hm, hp⟩)
      · exact ⟨record, Or.inl rfl, hh⟩
      · exact ⟨r, Or.inr hm, hp⟩
    · rintro ⟨r, (rfl | hm), hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨r, hm, hp⟩

private theorem trackFormula_size (h : ℕ) (rs : List (ℕ × ℕ)) (hr : ∀ r ∈ rs, r.2 ≤ h) :
    (trackFormula h rs).size ≤ (6 * width h + 4) * rs.length + 1 := by
  induction rs with
  | nil => simp [trackFormula, Formula.size]
  | cons record rest ih =>
    have hh := recordFormula_size h record (hr record (by simp))
    have hind := ih (fun r hm => hr r (List.mem_cons_of_mem _ hm))
    simp only [trackFormula, Formula.size, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem equalFrom_inputs (start count : ℕ) (target : Str)
    (h : start + target.length ≤ count) : (equalFrom start target).inputsBelow count := by
  induction target generalizing start with
  | nil => trivial
  | cons bit bits ih =>
    have hstart : start < count := by simp only [List.length_cons] at h; omega
    have htail : start + 1 + bits.length ≤ count := by simp only [List.length_cons] at h; omega
    cases bit <;> exact ⟨hstart, ih (start+1) htail⟩

private theorem recordFormula_inputs (h : ℕ) (record : ℕ × ℕ) (hr : record.2 ≤ h) :
    (recordFormula h record).inputsBelow (2 * width h) := by
  have hTimeLen := word_length h (h-record.1) (Nat.sub_le ..)
  have hSiteLen := word_length h record.2 hr
  have htime := leWord_inputsBelow (word h (h-record.1))
  rw [hTimeLen] at htime
  refine ⟨Formula.inputsBelow_mono _ (by omega) htime, ?_⟩
  apply equalFrom_inputs
  rw [hSiteLen]
  omega

private theorem trackFormula_inputs (h : ℕ) (rs : List (ℕ × ℕ)) (hr : ∀ r ∈ rs, r.2 ≤ h) :
    (trackFormula h rs).inputsBelow (2 * width h) := by
  induction rs with
  | nil => trivial
  | cons record rest ih =>
    exact ⟨recordFormula_inputs h record (hr record (by simp)),
      ih (fun r hm => hr r (List.mem_cons_of_mem _ hm))⟩

end PvsNP.DelayedWriteTrack

/-- One bounded-fan-in Boolean circuit answers every time/site query in a horizon. -/
private theorem circuit_exists (sched : Schedule) (h : ℕ) :
    ∃ gates : List Gate,
      Valid (2 * width h) gates ∧
      gates.length ≤ (6 * width h + 4) * (lengthCap h * (stageCap h + 1)) + 1 ∧
      ∀ t ≤ h, ∀ site ≤ h,
        PvsNP.DelayedWriteTrack.eval gates (word h (h-t) ++ word h site) = true ↔ answerAt sched t site := by
  let f := trackFormula h (records sched h)
  have hf : f.inputsBelow (2 * width h) :=
    trackFormula_inputs h _ (fun _ hm => (record_bounds _ _ hm).2)
  refine ⟨f.compile 0, ?_, ?_, ?_⟩
  · simpa using Formula.compile_valid f (2 * width h) 0 hf
  · rw [Formula.compile_length]
    refine (trackFormula_size h _ (fun _ hm => (record_bounds _ _ hm).2)).trans ?_
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (records_length sched h)) _
  · intro t ht site hs
    let input := word h (h-t) ++ word h site
    have hc := Formula.compile_correct f [] input
    simp only [List.length_nil, List.nil_append] at hc
    have he : PvsNP.DelayedWriteTrack.eval (f.compile 0) input = f.eval input := by
      unfold PvsNP.DelayedWriteTrack.eval
      rw [← hc]
      generalize PvsNP.DelayedWriteTrack.evalRegisters (f.compile 0) input = w
      cases w <;> rfl
    rw [he, trackFormula_correct _ _ _ _ ht hs (fun _ hm => record_bounds _ _ hm)]
    exact records_correct sched h t site ht hs

private theorem valid_at (available : ℕ) (gates : List Gate) (h : Valid available gates)
    (i : ℕ) (hi : i < gates.length) :
    let g := gates[i]
    if g.1 < 2 then True
    else g.2.1 < available + i ∧ (3 ≤ g.1 ∧ g.1 ≤ 4 → g.2.2 < available + i) := by
  induction gates generalizing available i with
  | nil => simp at hi
  | cons g gs ih =>
    have hhead := h.1
    have htail := h.2
    cases i with
    | zero => simpa only [Nat.add_zero, List.getElem_cons_zero] using hhead
    | succ i =>
      have htaili : i < gs.length := by simpa using hi
      have hrec := ih (available+1) htail i htaili
      simp only [List.getElem_cons_succ]
      rw [show available + (i + 1) = available + 1 + i by omega]
      exact hrec

theorem solution (stamp : ℕ × ℕ → Option (ℕ × Bool))
    (fit : ∀ (key : ℕ × ℕ) (τ : ℕ) (bit : Bool), stamp key = some (τ, bit) →
      (key.1 + 2) ^ (key.1 + 2).log2 ≤ τ ∧ key.2 ≤ (key.1 + 2).log2)
    (h : ℕ) :
    let w := h.log2 + 1
    let j := h.log2.sqrt
    let word := fun n : ℕ => n.bits ++ List.replicate (w - n.bits.length) false
    let gateValue := fun (g : ℕ × ℕ × ℕ) (registers : List Bool) =>
      let a := registers[g.2.1]?.getD false
      let b := registers[g.2.2]?.getD false
      if g.1 = 0 then false
      else if g.1 = 1 then true
      else if g.1 = 2 then !a
      else if g.1 = 3 then a && b
      else if g.1 = 4 then a || b
      else a
    ∃ gates : List (ℕ × ℕ × ℕ),
      (∀ i, (hi : i < gates.length) →
        let g := gates[i]
        if g.1 < 2 then True
        else g.2.1 < 2 * w + i ∧ (3 ≤ g.1 ∧ g.1 ≤ 4 → g.2.2 < 2 * w + i)) ∧
      gates.length ≤ (6 * w + 4) * (2 ^ (j + 1) * (j + 1)) + 1 ∧
      ∀ t ≤ h, ∀ site ≤ h,
        ((gates.foldl (fun bits g => gateValue g bits :: bits) (word (h - t) ++ word site)).head?
          |>.getD false) = true ↔
          ∃ (key : ℕ × ℕ) (τ : ℕ), stamp key = some (τ, true) ∧
            τ ≤ t ∧ (key.1 + 2) ^ 2 + key.2 = site := by
  let sched : Schedule := ⟨stamp, fit⟩
  obtain ⟨gates, valid, length, exactReadout⟩ := circuit_exists sched h
  refine ⟨gates, ?_, length, ?_⟩
  · intro i hi
    exact valid_at _ _ valid i hi
  · exact exactReadout
