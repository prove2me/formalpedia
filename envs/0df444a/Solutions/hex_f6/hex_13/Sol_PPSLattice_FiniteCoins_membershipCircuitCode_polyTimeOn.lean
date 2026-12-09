-- Prove2me | solution 1 for PPSLattice.FiniteCoins.membershipCircuitCode_polyTimeOn
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:52:34.360031+00:00
-- url     : https://prove2.me/submissions/9e5adaf9-4155-4c5c-99b6-9bc08d0b21eb

import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_61.hex_e3.Def_PPSLattice_memCircuit
import Definitions.hex_f7.hex_b2.Def_PPSLattice_encSet
import Definitions.hex_75.hex_f1.Def_PPSLattice_PolyTimeOn
open QAlgorithms.Complexity
set_option autoImplicit false


set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary

namespace BeyondDS
namespace ExactTupleProgram

private def stageField (w : Str) : Str := w.flatMap (fun b => [true, b])
private def stageTuple (ws : List Str) : Str := ws.flatMap (fun w => stageField w ++ [false, false])

private def stage : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => if a = b then (none, [true, b]) else if b then (none, [false, false]) else (none, [])
  finish _ := []

private def unfinished (cur : Str) : Str → Str
  | a :: b :: rest =>
    if a = b then unfinished (b :: cur) rest else if b then unfinished [] rest else unfinished cur rest
  | _ => cur.reverse

private theorem stage_run (cur w : Str) :
    stageField cur.reverse ++ stage.run none w =
      stageTuple (untupAux cur w) ++ stageField (unfinished cur w) := by
  match w with
  | [] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | [a] => simp [stage, stageTuple, Transducer.run, untupAux, unfinished]
  | a :: b :: rest =>
    cases a <;> cases b
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (false :: cur) rest
    · have h := stage_run [] rest
      simp [stage, Transducer.run, untupAux, unfinished, stageTuple, List.append_assoc]
      simpa [stageField, stage, stageTuple] using h
    · simpa [stage, Transducer.run, untupAux, unfinished] using stage_run cur rest
    · simpa [stage, stageField, Transducer.run, untupAux, unfinished, List.reverse_cons,
        List.flatMap_append, List.append_assoc] using stage_run (true :: cur) rest
termination_by w.length

private def trim : Transducer where
  Q := Option (Option Bool)
  initial := some none
  next s b := match s with
    | none => (none, [b])
    | some none => (some (some b), [])
    | some (some a) => if b then (some none, []) else (none, [a, b])
  finish _ := []

private theorem trim_copy (w : Str) : trim.run none w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

private theorem trim_discard_field (w rest : Str) :
    trim.run (some none) ((stageField w).reverse ++ rest) = trim.run (some none) rest := by
  induction w generalizing rest with
  | nil => rfl
  | cons b w ih =>
    simp only [stageField, List.flatMap_cons, List.reverse_append, List.append_assoc] at ih ⊢
    rw [ih]
    rfl

private theorem trim_stageTuple (ws : List Str) :
    trim.run (some none) (stageTuple ws).reverse = (stageTuple ws).reverse := by
  induction ws using List.reverseRecOn with
  | nil => rfl
  | append_singleton ws w _ =>
    simp only [stageTuple, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.reverse_append, List.append_assoc]
    change trim.run (some none) (false :: false :: _) = _
    change false :: false :: trim.run none _ = _
    rw [trim_copy]
    rfl

private def outputFields : Transducer where
  Q := Option Bool
  initial := none
  next s b := match s with
    | none => (some b, [])
    | some a => (none, if a then [true, b] else [false])
  finish _ := []

private theorem outputFields_stage (w rest : Str) :
    outputFields.run none (stageField w ++ [false, false] ++ rest) = quote w ++ outputFields.run none rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: b :: outputFields.run none (stageField w ++ [false, false] ++ rest) = _
    rw [ih]
    rfl

private theorem outputFields_tuple (ws : List Str) :
    outputFields.run none (stageTuple ws) = encodeList id ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change outputFields.run none ((stageField w ++ [false,false]) ++ stageTuple ws) = _
    rw [outputFields_stage, ih]
    rfl

/-- A concrete finite-stack program implementing the published tuple parser on every raw word. -/
noncomputable def program : PolyProgram id (encodeList id) untup :=
  ((((stage.program.comp PolyProgram.reverse).comp trim.program).comp PolyProgram.reverse).comp
    outputFields.program).of_word (fun w => by
      have hs := stage_run [] w
      simp only [List.reverse_nil, stageField, List.flatMap_nil, List.nil_append] at hs
      change outputFields.run none
        (trim.run (some none) (stage.run none w).reverse).reverse = _
      rw [show stage.run none w = stageTuple (untup w) ++ stageField (unfinished [] w) from hs]
      rw [List.reverse_append, trim_discard_field, trim_stageTuple, List.reverse_reverse,
        outputFields_tuple])

end ExactTupleProgram

/-- The exact tuple parser in the published binary-machine list representation. -/
noncomputable def untupPolyProgram : PolyProgram id (encodeList id) untup :=
  ExactTupleProgram.program

end BeyondDS

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace BeyondDS

private def tupleEncodeTransducer : Transducer where
  Q := Bool
  initial := false
  next pending b := if pending then (false, [b,b]) else if b then (true, []) else (false,[false,true])
  finish _ := []

private theorem run_tupleEncode_quote (w rest : Str) :
    tupleEncodeTransducer.run false (quote w ++ rest) =
      selfDelim w ++ tupleEncodeTransducer.run false rest := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change [b,b] ++ tupleEncodeTransducer.run false (quote w ++ rest) = _
    rw [ih]
    rfl

private theorem run_tupleEncode (ws : List Str) :
    tupleEncodeTransducer.run false (encodeList id ws) = tup ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change tupleEncodeTransducer.run false (quote w ++ encodeList id ws) = _
    exact (run_tupleEncode_quote w _).trans (congrArg (selfDelim w ++ ·) ih)

/-- The stock binary-machine encoder for the published tuple encoding. -/
noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

/-- The published tuple parser in the stock element-wise Boolean list encoding. -/
noncomputable def untupPolyProgramPacked : PolyProgram id
    (encodeList (encodeList encodeBool)) untup :=
  (untupPolyProgram.comp (BooleanLists.packProgram.listMap [])).congr _ (fun w => List.map_id (untup w))

/-- Serialize a tuple held in the stock element-wise Boolean list encoding. -/
noncomputable def tupPolyProgramPacked : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
  ((BooleanLists.unpackProgram.listMap []).comp tupPolyProgram).congr _ (fun w => by simp)

private def unaryScan : Transducer where
  Q := Bool
  initial := true
  next active b := if active && b then (true, [true]) else (false, [])
  finish _ := []

private theorem run_unaryScan_false (w : Str) : unaryScan.run false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem run_unaryScan (w : Str) : unaryScan.run true w = w.takeWhile id := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · exact run_unaryScan_false w
    · exact congrArg (true :: ·) ih

noncomputable def decNatPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decNat :=
  (((BooleanLists.unpackProgram.comp unaryScan.program).comp BooleanLists.packProgram).comp
    (PolyProgram.listLength encodeBool false)).congr _ (fun w => by
      change (unaryScan.run true w).length = _
      rw [run_unaryScan]
      rfl)

@[fun_prop] theorem poly_decNat : Poly decNat := ⟨decNatPolyProgram⟩

end BeyondDS

namespace PPSLattice

private theorem decBin_eq_value (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change Nat.bit b (decBin w) = b.toNat + 2 * Word.value w
    rw [ih, Nat.bit_val, Nat.add_comm]

noncomputable def decBinPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decBin :=
  BooleanLists.valueProgram.congr _ (fun w => (decBin_eq_value w).symm)

@[fun_prop] theorem poly_decBin : Poly decBin := ⟨decBinPolyProgram⟩

theorem clog_two_eq_size_pred (q : ℕ) : Nat.clog 2 q = (q-1).size := by
  by_cases hq : q = 0
  · simp [hq]
  · apply Nat.le_antisymm
    · apply Nat.clog_le_of_le_pow
      have h := Nat.lt_size_self (q-1)
      omega
    · apply Nat.size_le.mpr
      have h := Nat.le_pow_clog (by decide : 1 < 2) q
      omega

@[fun_prop] theorem poly_clog_two : Poly (Nat.clog 2) := by
  refine ⟨(((PolyProgram.identity Nat.bits).fanout (PolyProgram.constant Nat.bits Nat.bits 1)).comp
    PolyProgram.natSub |>.comp PolyProgram.natSize).congr _ ?_⟩
  intro q
  exact (clog_two_eq_size_pred q).symm

end PPSLattice

set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

@[fun_prop] theorem poly_nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem poly_nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩

@[fun_prop] theorem poly_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩

@[fun_prop] theorem poly_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩

@[fun_prop] theorem poly_getD {α : Type} [Coding α] (a : α) :
    Poly (fun x : List α × ℕ => x.1.getD x.2 a) := by
  simpa only [List.getD_eq_getElem?_getD] using Poly.list_getD a

@[fun_prop] theorem poly_nat_testBit : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  refine ⟨((PolyProgram.natAsList.product (PolyProgram.identity Nat.bits)).comp
    (PolyProgram.listGetD encodeBool false)).congr _ ?_⟩
  intro x
  change (x.1.bits[x.2]?).getD false = x.1.testBit x.2
  rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  rfl

/-- A clock can be used to request at most a specified number of list indices. -/
def boundedRange (clock : Str) (n : ℕ) : List ℕ := (List.range clock.length).take n

theorem boundedRange_of_le (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    boundedRange clock n = List.range n := by
  simp [boundedRange, List.take_range, Nat.min_eq_left h]

@[fun_prop] theorem poly_boundedRange : Poly (fun x : Str × ℕ => boundedRange x.1 x.2) := by
  exact Poly.comp poly_take (Poly.pair (Poly.comp Poly.list_indices Poly.fst) Poly.snd)

/-- Use the first `n` positions of a clock to write at most `n` copies of a bit. -/
def boundedReplicate (clock : Str) (n : ℕ) (b : Bool) : Str := (clock.take n).map fun _ => b

theorem boundedReplicate_of_le (clock : Str) (n : ℕ) (b : Bool) (h : n ≤ clock.length) :
    boundedReplicate clock n b = List.replicate n b := by
  simp [boundedReplicate, List.map_const', Nat.min_eq_left h]

@[fun_prop] theorem poly_boundedReplicate :
    Poly (fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2) := by
  unfold boundedReplicate
  refine Poly.list_map (f := fun (x : Str × ℕ × Bool) (_ : Bool) => x.2.2)
    (as := fun (x : Str × ℕ × Bool) => x.1.take x.2.1) ?_ ?_
  · exact Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst)
  · exact Poly.comp poly_take (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd))

/-- Construct a clock with squared length, without any large binary-to-unary expansion. -/
def squareClock (w : Str) : Str := w.flatMap fun _ => w

@[simp] theorem length_squareClock (w : Str) : (squareClock w).length = w.length * w.length := by
  have he (xs : Str) : (xs.flatMap fun _ => w).length = xs.length*w.length := by
    induction xs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  exact he w

@[fun_prop] theorem poly_squareClock : Poly squareClock := by
  unfold squareClock
  fun_prop

def cubeClock (w : Str) : Str := w.flatMap fun _ => squareClock w

@[simp] theorem length_cubeClock (w : Str) : (cubeClock w).length = w.length^3 := by
  have he (xs : Str) : (xs.flatMap fun _ => squareClock w).length = xs.length*(squareClock w).length := by
    induction xs with
    | nil => simp
    | cons b bs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  unfold cubeClock
  rw [he, length_squareClock]
  ring

@[fun_prop] theorem poly_cubeClock : Poly cubeClock := by
  unfold cubeClock
  fun_prop

/-- Write the first test bits of a number, using a clock as the output length bound. -/
def boundedFixedBits (clock : Str) (n x : ℕ) : Str :=
  (boundedRange clock n).map x.testBit

theorem boundedFixedBits_of_le (clock : Str) (n x : ℕ) (h : n ≤ clock.length) :
    boundedFixedBits clock n x = AvoidPlast.fixedBits n x := by
  simp only [boundedFixedBits, boundedRange_of_le _ _ h, AvoidPlast.fixedBits]

@[fun_prop] theorem poly_boundedFixedBits :
    Poly (fun x : Str × ℕ × ℕ => boundedFixedBits x.1 x.2.1 x.2.2) := by
  unfold boundedFixedBits
  fun_prop

end PPSLattice

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

namespace PPSLattice

@[simp] theorem decBin_encBin_checked (n : ℕ) : decBin (encBin n) = n := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl,rfl⟩ := h
      rfl
    · have hb (hn : n = 0) : b = true := by
        cases b <;> simp_all
      change decBin (Nat.bit b n).bits = _
      rw [Nat.bits_append_bit n b hb]
      change Nat.bit b (decBin (encBin n)) = _
      rw [ih]

end PPSLattice

namespace BeyondDS

private theorem selfDelim_length (w : Str) : (selfDelim w).length = 2*w.length+2 := by
  have doubled (xs : Str) :
      (xs.flatMap fun b => [b,b]).length = 2*xs.length := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]
      omega
  simp [selfDelim,doubled]

/-- Each tuple field contributes twice its length and a two-bit separator. -/
theorem tup_length_eq (fields : List Str) :
    (tup fields).length = 2 * ((fields.map List.length).sum + fields.length) := by
  induction fields with
  | nil => rfl
  | cons w ws ih =>
    change (selfDelim w ++ tup ws).length =
      2 * ((w.length :: ws.map List.length).sum + (w :: ws).length)
    simp only [List.length_append,selfDelim_length,ih,List.sum_cons,List.length_cons]
    omega

end BeyondDS

namespace PPSLattice

private theorem decBin_lt_pow_length (w : Str) : decBin w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change Nat.bit b (decBin w) < 2^(w.length+1)
    rw [pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

theorem clog_decBin_le_length (w : Str) : Nat.clog 2 (decBin w) ≤ w.length :=
  Nat.clog_le_of_le_pow (decBin_lt_pow_length w).le

end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
namespace PPSLattice.FiniteCoins
theorem stock_of_listPoly {f : Str → Str} (h : Poly f) : PolyTimeComputable f :=
  ⟨((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).stock⟩

@[fun_prop] theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

@[fun_prop] theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] theorem poly_cons_apply {α β : Type} [Coding α] [Coding β]
    {f : α → β} {as : α → List β} (hf : Poly f) (has : Poly as) : Poly (fun w => f w :: as w) :=
  Poly.comp Poly.list_cons (Poly.pair hf has)

@[fun_prop] theorem poly_getD_apply {α β : Type} [Coding α] [Coding β] {d : β}
    {f : α → List β} {n : α → ℕ} (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).getD (n w) d) :=
  Poly.comp (poly_getD d) (Poly.pair hf hn)

@[fun_prop] theorem poly_take_apply {α : Type} [Coding α] {f : α → Str} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).take (n w)) :=
  Poly.comp poly_take (Poly.pair hf hn)

@[fun_prop] theorem poly_drop_apply {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {f : α → List β} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).drop (n w)) :=
  Poly.comp poly_drop (Poly.pair hf hn)
end PPSLattice.FiniteCoins

set_option autoImplicit false

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

private theorem add_bits_length_le (a b : ℕ) :
    (a + b).bits.length ≤ max a.bits.length b.bits.length + 1 := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  let k := max a.size b.size
  have ha : a < 2 ^ k :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ k :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  change a + b < 2 ^ (k + 1)
  rw [pow_succ]
  omega

/-- Summing a binary-encoded list of natural numbers has a uniform
polynomial-time Boolean-stack implementation. -/
theorem poly_nat_sum : Poly (List.sum : List ℕ → ℕ) := by
  let F := PolyProgram.natAdd.listFoldLinear 0 1 (fun b a => by
    change (b + a).bits.length ≤ b.bits.length + 1 * (2 * a.bits.length + 1)
    have h := add_bits_length_le b a
    omega)
  let Z : PolyProgram (encodeList Nat.bits) Nat.bits (fun _ : List ℕ => 0) :=
    PolyProgram.constant (encodeList Nat.bits) Nat.bits 0
  let I := PolyProgram.identity (encodeList Nat.bits)
  exact ⟨((I.fanout Z).comp F).congr _ (fun _ => List.sum_eq_foldl_nat.symm)⟩

end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

def boundedFoldStep {α β : Type} [Coding β] (f : β × α → β)
    (x : (Str × β) × α) : Str × β :=
  let s := f (x.1.2,x.2)
  (x.1.1,if (enc s).length ≤ x.1.1.length then s else x.1.2)

private theorem boundedFoldStep_poly {α β : Type} [Coding α] [Coding β]
    (f : β × α → β) (hf : Poly f) (hSize : Poly (fun b : β => (enc b).length)) :
    Poly (boundedFoldStep f) := by
  unfold boundedFoldStep
  dsimp only
  have hF : Poly (fun x : (Str × β) × α => f (x.1.2,x.2)) := Poly.comp hf (by fun_prop)
  have hSz : Poly (fun x : (Str × β) × α => (enc (f (x.1.2,x.2))).length) := Poly.comp (f := fun b : β => (enc b).length) hSize hF
  fun_prop

private theorem boundedFold_size {α β : Type} [Coding β] (f : β × α → β)
    (xs : List α) (s : Str × β) :
    let t := xs.foldl (fun t a => boundedFoldStep f (t,a)) s
    t.1 = s.1 ∧ (enc t.2).length ≤ max (enc s.2).length s.1.length := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,le_max_left ..⟩
  | cons a xs ih =>
    let u := boundedFoldStep f (s,a)
    have hu : u.1 = s.1 := rfl
    have hLen : (enc u.2).length ≤ max (enc s.2).length s.1.length := by
      unfold u boundedFoldStep
      dsimp only
      split <;> omega
    obtain ⟨h₁,h₂⟩ := ih u
    refine ⟨h₁.trans hu,h₂.trans ?_⟩
    rw [hu]
    exact max_le hLen (le_max_right ..)

/-- Polynomial-time bounded fold over native-coded objects, with a budget word whose length
bounds each candidate state. The lifted machine is total even when a candidate exceeds
the external state bound. -/
theorem poly_boundedFold {α β : Type} [Coding α] [Coding β] [Inhabited α]
    (f : β × α → β) (hf : Poly f) (hSize : Poly (fun b : β => (enc b).length)) :
    Poly (fun x : List α × Str × β => (x.1.foldl (fun t a => boundedFoldStep f (t,a)) x.2).2) := by
  let p := boundedFoldStep_poly f hf hSize
  have hf' : Poly (fun x : List α × Str × β => x.1.foldl (fun t a => boundedFoldStep f (t,a)) x.2) := by
    refine ⟨p.program.listFold default (2*Polynomial.X+1) ?_⟩
    intro as b pre suf _
    obtain ⟨he,hs⟩ := boundedFold_size f pre b
    let out := pre.foldl (fun t a => boundedFoldStep f (t,a)) b
    have he' : (enc out.1).length = (enc b.1).length := congrArg (fun x : Str => (enc x).length) he
    have hb : b.1.length ≤ (enc b.1).length := EncodedList.length_le encodeBool b.1
    change (encodePair (encodeList encodeBool) enc out).length ≤
      (2*Polynomial.X+1 : Polynomial ℕ).eval
        (encodePair (encodeList enc) (encodePair (encodeList encodeBool) enc) (as,b)).length
    simp only [encodePair_length,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_one,Polynomial.eval_ofNat]
    change 2*(enc out.1).length+1+(enc out.2).length ≤
      2*(2*(encodeList enc as).length+1+(2*(enc b.1).length+1+(enc b.2).length))+1
    rw [he']
    have ht : (enc out.2).length ≤ (enc b.1).length+(enc b.2).length := by
      apply hs.trans
      exact max_le (Nat.le_add_left _ _) (hb.trans (Nat.le_add_right _ _))
    omega
  exact Poly.comp Poly.snd hf'

/-- If all ordinary prefix states fit the supplied budget, the bounded native fold is
pointwise identical to the ordinary left fold. -/
theorem boundedFold_eq {α β : Type} [Coding β] (f : β × α → β)
    (xs : List α) (clock : Str) (s : β)
    (h : ∀ pre suf, xs = pre++suf → (enc (pre.foldl (fun b a => f (b,a)) s)).length ≤ clock.length) :
    (xs.foldl (fun t a => boundedFoldStep f (t,a)) (clock,s)).2 =
      xs.foldl (fun b a => f (b,a)) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    have ht : (enc (f (s,a))).length ≤ clock.length := h [a] xs rfl
    have he : boundedFoldStep f ((clock,s),a) = (clock,f (s,a)) := by
      simp [boundedFoldStep, ht]
    simp only [List.foldl_cons,he]
    apply ih
    intro pre suf hEq
    exact h (a::pre) suf (by simp only [List.cons_append,hEq])

end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace PPSLattice.FiniteCoins

private abbrev GateSeq := List (ℕ × ℕ)

private def arity (op : Bool) : ℕ := if op then 3 else 2

private def block (op : Bool) (w a b : ℕ) : GateSeq :=
  if op then [(a,a),(b,b),(w,w+1)] else [(a,b),(w,w)]

@[fun_prop] private theorem block_poly : Poly (fun s : Bool × ℕ × ℕ × ℕ => block s.1 s.2.1 s.2.2.1 s.2.2.2) := by
  unfold block
  fun_prop

@[fun_prop] private theorem arity_poly : Poly arity := by
  unfold arity
  fun_prop

private theorem block_len (op : Bool) (w a b : ℕ) : (block op w a b).length = arity op := by
  cases op <;> rfl

private def pairAt (ws : List ℕ) (j : ℕ) : ℕ × ℕ :=
  (ws.getD (2*j) 0,ws.getD (2*j+1) 0)

private theorem pairAt_succ (a b : ℕ) (ws : List ℕ) (j : ℕ) :
    pairAt (a::b::ws) (j+1) = pairAt ws j := by
  unfold pairAt
  rw [Nat.mul_add]
  simp only [Nat.mul_one,Nat.add_assoc]
  change ((a::b::ws).getD (2*j+2) 0,(a::b::ws).getD (2*j+3) 0) = _
  rw [show 2*j+2 = (2*j+1)+1 by omega,show 2*j+3 = (2*j+1+1)+1 by omega]
  simp only [List.getD_cons_succ]

private def levelBlocks (op : Bool) (w0 : ℕ) (ws : List ℕ) (idxs : List ℕ) : GateSeq :=
  idxs.flatMap fun j =>
    let p := pairAt ws j
    block op (w0+arity op*j) p.1 p.2

private def levelOut (op : Bool) (w0 : ℕ) (idxs : List ℕ) : List ℕ :=
  idxs.map fun j => w0 + arity op*j + (arity op-1)

private def nativeLevel (ell : ℕ) (op : Bool) (gs : GateSeq) (ws : List ℕ) : GateSeq × List ℕ :=
  let count := ws.length/2
  let idxs := (List.range ws.length).take count
  (gs ++ levelBlocks op (ell+gs.length) ws idxs,
    levelOut op (ell+gs.length) idxs ++ ws.drop (2*count))

@[fun_prop] private theorem pairAt_poly : Poly (fun x : List ℕ × ℕ => pairAt x.1 x.2) := by
  unfold pairAt
  fun_prop

@[fun_prop] private theorem levelBlocks_poly : Poly (fun x : Bool × ℕ × List ℕ × List ℕ =>
    levelBlocks x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold levelBlocks
  dsimp only
  have h {α : Type} [Coding α] {ws : α → List ℕ} {j : α → ℕ} (hw : Poly ws) (hj : Poly j) :
      Poly (fun x => pairAt (ws x) (j x)) := Poly.comp pairAt_poly (Poly.pair hw hj)
  have h₁ : Poly (fun p : (Bool × ℕ × List ℕ × List ℕ) × ℕ => pairAt p.1.2.2.1 p.2) := by
    apply h <;> fun_prop
  fun_prop

@[fun_prop] private theorem levelOut_poly : Poly (fun x : Bool × ℕ × List ℕ => levelOut x.1 x.2.1 x.2.2) := by
  unfold levelOut
  fun_prop

@[fun_prop] private theorem nativeLevel_poly : Poly (fun x : ℕ × Bool × GateSeq × List ℕ =>
    nativeLevel x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold nativeLevel
  dsimp only
  have hp {α β : Type} [Coding α] [Coding β] [Inhabited β] {f : α → List β} {n : α → ℕ}
      (hf : Poly f) (hn : Poly n) : Poly (fun x => (f x).take (n x)) :=
    Poly.comp poly_take (Poly.pair hf hn)
  have hi : Poly (fun p : ℕ × Bool × GateSeq × List ℕ =>
      (List.range p.2.2.2.length).take (p.2.2.2.length/2)) := by
    apply hp (Poly.comp Poly.list_indices (by fun_prop))
    fun_prop
  fun_prop

private theorem levelBlocks_shift (op : Bool) (w : ℕ) (a b : ℕ) (ws : List ℕ) (i : List ℕ) :
    levelBlocks op w (a::b::ws) (i.map Nat.succ) = levelBlocks op (w+arity op) ws i := by
  induction i with
  | nil => rfl
  | cons j js ih =>
    simp only [levelBlocks,List.map_cons,List.flatMap_cons,Nat.succ_eq_add_one,pairAt_succ]
    rw [show w+arity op*(j+1) = w+arity op+arity op*j by ring]
    exact congrArg (_ ++ ·) ih

private theorem levelOut_shift (op : Bool) (w : ℕ) (i : List ℕ) :
    levelOut op w (i.map Nat.succ) = levelOut op (w+arity op) i := by
  unfold levelOut
  rw [List.map_map]
  apply congrArg (fun f => i.map f)
  funext j
  simp only [Function.comp_def,Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one]
  omega

private theorem nativeLevel_eq (ell : ℕ) (op : Bool) (gs : GateSeq) (ws : List ℕ) :
    nativeLevel ell op gs ws = treeLevel ell op gs ws := by
  cases ws with
  | nil => simp [nativeLevel,levelBlocks,levelOut,treeLevel]
  | cons a ws =>
    cases ws with
    | nil => simp [nativeLevel,levelBlocks,levelOut,treeLevel]
    | cons b ws =>
      have hCount : (a::b::ws).length/2 = ws.length/2+1 := by simp only [List.length_cons]; omega
      have hTake (l : List ℕ) : (List.range l.length).take (l.length/2) = List.range (l.length/2) := by
        rw [List.take_range,Nat.min_eq_left (Nat.div_le_self _ _)]
      have hG : (gateOp ell op gs a b).1 = gs++block op (ell+gs.length) a b := by cases op <;> rfl
      have hO : (gateOp ell op gs a b).2 = ell+gs.length+(arity op-1) := by cases op <;> rfl
      let w := ell+gs.length
      let j := List.range (ws.length/2)
      have hb : levelBlocks op w (a::b::ws) (0::j.map Nat.succ) =
          block op w a b ++ levelBlocks op (w+arity op) ws j := by
        change block op (w+arity op*0) (pairAt (a::b::ws) 0).1 (pairAt (a::b::ws) 0).2 ++
          levelBlocks op w (a::b::ws) (j.map Nat.succ) = _
        rw [levelBlocks_shift]
        simp [pairAt]
      have ho : levelOut op w (0::j.map Nat.succ) =
          (w+(arity op-1)) :: levelOut op (w+arity op) j := by
        change (w+arity op*0+(arity op-1)) :: levelOut op w (j.map Nat.succ) = _
        rw [levelOut_shift,Nat.mul_zero,Nat.add_zero]
      have hi : List.range ((a::b::ws).length/2) = 0::j.map Nat.succ := by
        rw [hCount,List.range_succ_eq_map]
      have hd : (a::b::ws).drop (2*((a::b::ws).length/2)) = ws.drop (2*(ws.length/2)) := by
        rw [hCount,show 2*(ws.length/2+1) = 2*(ws.length/2)+1+1 by omega]
        rfl
      rw [treeLevel, ← nativeLevel_eq ell op (gateOp ell op gs a b).1 ws]
      simp only [nativeLevel]
      rw [hTake (a::b::ws),hTake ws,hi,hd]
      change (gs++levelBlocks op w (a::b::ws) (0::j.map Nat.succ),
        levelOut op w (0::j.map Nat.succ) ++ ws.drop (2*(ws.length/2))) = _
      rw [hb,ho,hG,hO]
      have he : ell+(gs++block op w a b).length = w+arity op := by
        simp only [List.length_append,block_len,w,Nat.add_assoc]
      rw [he]
      simp only [List.append_assoc,List.cons_append]
      rfl
termination_by ws.length

private theorem levelBlocks_len (op : Bool) (w : ℕ) (ws : List ℕ) (is : List ℕ) :
    (levelBlocks op w ws is).length = is.length*arity op := by
  induction is with
  | nil => simp [levelBlocks]
  | cons j is ih =>
    simp only [levelBlocks,List.flatMap_cons,List.length_append,block_len,List.length_cons] at ih ⊢
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

private theorem nativeLevel_lengths (ell : ℕ) (op : Bool) (gs : GateSeq) (ws : List ℕ) :
    (nativeLevel ell op gs ws).1.length ≤ gs.length + 3*ws.length ∧
      (nativeLevel ell op gs ws).2.length ≤ ws.length := by
  simp only [nativeLevel,List.length_append,levelBlocks_len,levelOut,List.length_map,List.length_drop,
    List.take_range,Nat.min_eq_left (Nat.div_le_self _ _),List.length_range]
  have ha : arity op ≤ 3 := by cases op <;> decide
  have hM : (ws.length/2)*arity op ≤ 3*ws.length := by
    calc
      _ ≤ ws.length*3 := Nat.mul_le_mul (Nat.div_le_self _ _) ha
      _ = _ := Nat.mul_comm ..
  omega

private def gatesAtMost (M : ℕ) (gs : GateSeq) : Prop := ∀ g ∈ gs, g.1 ≤ M ∧ g.2 ≤ M
private def wiresAtMost (M : ℕ) (ws : List ℕ) : Prop := ∀ j ∈ ws, j ≤ M

private theorem read_le_bound {M : ℕ} {ws : List ℕ} (h : wiresAtMost M ws) (j : ℕ) :
    ws.getD j 0 ≤ M := by
  by_cases hj : j < ws.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    exact Nat.zero_le _

private theorem nativeLevel_bounds (ell : ℕ) (op : Bool) (gs : GateSeq) (ws : List ℕ) (M : ℕ)
    (hG : gatesAtMost M gs) (hW : wiresAtMost M ws) (h : ell+gs.length+3*ws.length+3 ≤ M) :
    gatesAtMost M (nativeLevel ell op gs ws).1 ∧ wiresAtMost M (nativeLevel ell op gs ws).2 := by
  have hTake : (List.range ws.length).take (ws.length/2) = List.range (ws.length/2) := by
    rw [List.take_range,Nat.min_eq_left (Nat.div_le_self _ _)]
  constructor
  · intro g hg
    simp only [nativeLevel,hTake,List.mem_append,levelBlocks,List.mem_flatMap] at hg
    rcases hg with hg|⟨j,hj,hg⟩
    · exact hG g hg
    · have hJ : j ≤ ws.length := (List.mem_range.mp hj).le.trans (Nat.div_le_self _ _)
      have hA := read_le_bound hW (2*j)
      have hB := read_le_bound hW (2*j+1)
      have hd2 : ell+gs.length+2*j+2 ≤ M := by omega
      have hd3 : ell+gs.length+3*j+3 ≤ M := by omega
      cases op
      · simp only [block,Bool.false_eq_true,↓reduceIte,arity,List.mem_cons,List.not_mem_nil,or_false] at hg
        rcases hg with rfl|rfl
        · exact ⟨hA,hB⟩
        · exact ⟨by dsimp <;> omega,by dsimp <;> omega⟩
      · simp only [block,↓reduceIte,arity,List.mem_cons,List.not_mem_nil,or_false] at hg
        rcases hg with rfl|rfl|rfl
        · exact ⟨hA,hA⟩
        · exact ⟨hB,hB⟩
        · exact ⟨by dsimp <;> omega,by dsimp <;> omega⟩
  · intro z hz
    simp only [nativeLevel,hTake,List.mem_append,levelOut,List.mem_map] at hz
    rcases hz with ⟨j,hj,rfl⟩|hz
    · have hJ : j ≤ ws.length := (List.mem_range.mp hj).le.trans (Nat.div_le_self _ _)
      cases op <;> simp [arity] <;> omega
    · exact hW z (List.mem_of_mem_drop hz)

@[fun_prop] private theorem natBits_poly : Poly Nat.bits := ⟨PolyProgram.natAsList⟩

@[fun_prop] private theorem natCodeLength_poly : Poly (fun n : ℕ => (enc n).length) := by
  change Poly (fun n : ℕ => n.bits.length)
  simpa only [Nat.size_eq_bits_len] using (show Poly Nat.size from ⟨PolyProgram.natSize⟩)

private theorem encodeList_size_eq {α : Type} [Coding α] (xs : List α) :
    (enc xs).length = (xs.map fun a => 2*(enc a).length+1).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (encodeList enc (x::xs)).length = 2*(enc x).length+1+(xs.map fun a => 2*(enc a).length+1).sum
    rw [EncodedList.cons_length]
    exact congrArg (_ + ·) ih

private theorem poly_listCodeLength {α : Type} [Coding α] [Inhabited α]
    (h : Poly (fun x : α => (enc x).length)) : Poly (fun xs : List α => (enc xs).length) := by
  have hLen : Poly (fun x : (List α) × α => 2*(enc x.2).length+1) := by
    have hu : Poly (fun x : (List α) × α => (enc x.2).length) :=
      Poly.comp (f := fun a : α => (enc a).length) h Poly.snd
    fun_prop
  have hMap := Poly.list_map (f := fun (_ : List α) (x : α) => 2*(enc x).length+1) hLen Poly.identity
  have hSum := Poly.comp (f := List.sum) poly_nat_sum hMap
  exact ⟨hSum.program.congr _ (fun xs => (encodeList_size_eq xs).symm)⟩

private abbrev Reduction := ℕ × Bool × GateSeq × List ℕ

private theorem gateList_codeSize : Poly (fun g : GateSeq => (enc g).length) := by
  apply poly_listCodeLength
  change Poly (fun g : ℕ × ℕ => (encodePair Nat.bits Nat.bits g).length)
  simp only [encodePair_length]
  have ha : Poly (fun a : ℕ => a.bits.length) := natCodeLength_poly
  fun_prop

private theorem reduceCodeSize : Poly (fun s : Reduction => (enc s).length) := by
  have hv : Poly (fun w : List ℕ => (enc w).length) := poly_listCodeLength natCodeLength_poly
  have hg : Poly (fun x : Reduction => (enc x.2.2.1).length) :=
    Poly.comp (f := fun g : GateSeq => (enc g).length) gateList_codeSize (by fun_prop)
  have hw : Poly (fun x : Reduction => (enc x.2.2.2).length) :=
    Poly.comp (f := fun l : List ℕ => (enc l).length) hv (by fun_prop)
  have hn : Poly (fun x : ℕ => x.bits.length) := natCodeLength_poly
  change Poly (fun s : Reduction =>
    (encodePair Nat.bits (encodePair encodeBool (encodePair (encodeList (encodePair Nat.bits Nat.bits))
      (encodeList Nat.bits))) s).length)
  simp only [encodePair_length]
  have hBool : ∀ b, (encodeBool b).length = 1 := fun b => by cases b <;> rfl
  simp only [hBool]
  fun_prop

private def oneReduction (x : Reduction × Bool) : Reduction :=
  let s := x.1
  (s.1,s.2.1,nativeLevel s.1 s.2.1 s.2.2.1 s.2.2.2)

private theorem oneReduction_poly : Poly oneReduction := by
  unfold oneReduction
  dsimp only
  fun_prop

private def clockedReduction (clock : Str) (s : Reduction) (k : ℕ) : GateSeq × List ℕ :=
  let run := (clock.take k).foldl (fun t b => boundedFoldStep oneReduction (t,b)) (clock,s)
  run.2.2.2

private theorem clockedReduction_poly : Poly (fun x : Str × Reduction × ℕ => clockedReduction x.1 x.2.1 x.2.2) := by
  have hp := poly_boundedFold oneReduction oneReduction_poly reduceCodeSize
  let make (w : Str × Reduction × ℕ) : List Bool × Str × Reduction := (w.1.take w.2.2,w.1,w.2.1)
  have hMake : Poly make := by unfold make; fun_prop
  have h : Poly (fun x : Str × Reduction × ℕ =>
      ((x.1.take x.2.2).foldl (fun t b => boundedFoldStep oneReduction (t,b)) (x.1,x.2.1)).2) :=
    Poly.comp (f := fun x : List Bool × Str × Reduction =>
      (x.1.foldl (fun t b => boundedFoldStep oneReduction (t,b)) x.2).2) (g := make) hp hMake
  exact Poly.comp (f := fun s : Reduction => s.2.2) (by fun_prop) h

private theorem reduceFold_eq (bs : Str) (s : Reduction) :
    (bs.foldl (fun t b => oneReduction (t,b)) s).2.2 =
      treeReduce s.1 s.2.1 bs.length s.2.2.1 s.2.2.2 := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [List.foldl_cons,ih]
    simp only [oneReduction,nativeLevel_eq,List.length_cons,treeReduce]

private theorem clockedReduction_eq (clock : Str) (s : Reduction) (k : ℕ) (hk : k ≤ clock.length)
    (h : ∀ pre suf, clock.take k = pre ++ suf →
       (enc (pre.foldl (fun t b => oneReduction (t,b)) s)).length ≤ clock.length) :
    clockedReduction clock s k = treeReduce s.1 s.2.1 k s.2.2.1 s.2.2.2 := by
  have he := boundedFold_eq oneReduction (clock.take k) clock s h
  change ((clock.take k).foldl (fun t b => boundedFoldStep oneReduction (t,b)) (clock,s)).2.2.2 = _
  rw [he,reduceFold_eq,List.length_take,Nat.min_eq_left hk]

private theorem nativeLevel_charge (ell : ℕ) (op : Bool) (gs : GateSeq) (ws : List ℕ) :
    (nativeLevel ell op gs ws).1.length + 3*(nativeLevel ell op gs ws).2.length ≤ gs.length+3*ws.length := by
  simp only [nativeLevel,List.length_append,levelBlocks_len,levelOut,List.length_map,List.length_drop,
    List.take_range,Nat.min_eq_left (Nat.div_le_self _ _),List.length_range]
  cases op <;> simp only [arity,↓reduceIte,Bool.false_eq_true,Nat.mul_comm] <;> omega

private theorem reduceFold_bound (bs : Str) (s : Reduction) (M : ℕ)
    (hG : gatesAtMost M s.2.2.1) (hW : wiresAtMost M s.2.2.2)
    (hLen : s.1+s.2.2.1.length+3*s.2.2.2.length+3 ≤ M) :
    let t := bs.foldl (fun t b => oneReduction (t,b)) s
    gatesAtMost M t.2.2.1 ∧ wiresAtMost M t.2.2.2 ∧ t.1+t.2.2.1.length+3*t.2.2.2.length+3 ≤ M := by
  induction bs generalizing s with
  | nil => exact ⟨hG,hW,hLen⟩
  | cons b bs ih =>
    obtain ⟨hG',hW'⟩ := nativeLevel_bounds s.1 s.2.1 s.2.2.1 s.2.2.2 M hG hW hLen
    have hD := nativeLevel_charge s.1 s.2.1 s.2.2.1 s.2.2.2
    apply ih (oneReduction (s,b)) hG' hW'
    change s.1+(nativeLevel s.1 s.2.1 s.2.2.1 s.2.2.2).1.length+
      3*(nativeLevel s.1 s.2.1 s.2.2.1 s.2.2.2).2.length+3 ≤ M
    omega

private theorem encodeList_length_bound {α : Type} (f : α → List Bool) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ B) : (encodeList f l).length ≤ l.length*(2*B+1) := by
  induction l with
  | nil => simp [encodeList]
  | cons a l ih =>
    rw [EncodedList.cons_length]
    have ha := h a (by simp)
    have hb := ih (fun j hj => h j (by simp [hj]))
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem natBits_length_le {v M : ℕ} (h : v ≤ M) : v.bits.length ≤ M := by
  rw [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  exact h.trans_lt Nat.lt_two_pow_self

/-- A common quadratic clock covers the native accumulator throughout a bounded
tree reduction, without any dependence on the magnitudes of the represented bits. -/
private def stateCap (M : ℕ) : ℕ := 32*(M+1)^2

private theorem reduction_size_bound (s : Reduction) (M : ℕ)
    (hG : gatesAtMost M s.2.2.1) (hW : wiresAtMost M s.2.2.2)
    (hLen : s.1+s.2.2.1.length+3*s.2.2.2.length+3 ≤ M) :
    (enc s).length ≤ stateCap M := by
  have hg := encodeList_length_bound (encodePair Nat.bits Nat.bits) s.2.2.1 (3*M+1) (by
    intro g hg
    have ⟨h1,h2⟩ := hG g hg
    rw [encodePair_length]
    have h1' := natBits_length_le h1
    have h2' := natBits_length_le h2
    omega)
  have hw := encodeList_length_bound Nat.bits s.2.2.2 M (fun w hw => natBits_length_le (hW w hw))
  have hk := natBits_length_le (show s.1 ≤ M from by omega)
  have hg' := Nat.mul_le_mul_right (2*(3*M+1)+1) (show s.2.2.1.length ≤ M from by omega)
  have hw' := Nat.mul_le_mul_right (2*M+1) (show s.2.2.2.length ≤ M from by omega)
  change (encodePair Nat.bits (encodePair encodeBool (encodePair (encodeList (encodePair Nat.bits Nat.bits))
    (encodeList Nat.bits))) s).length ≤ _
  simp only [encodePair_length,encodeBool,List.length_cons,List.length_nil,stateCap]
  nlinarith [hg.trans hg',hw.trans hw']

private theorem clockedReduction_eq_bounded (clock : Str) (s : Reduction) (k M : ℕ)
    (hk : k ≤ clock.length) (hCap : stateCap M ≤ clock.length)
    (hG : gatesAtMost M s.2.2.1) (hW : wiresAtMost M s.2.2.2)
    (hLen : s.1+s.2.2.1.length+3*s.2.2.2.length+3 ≤ M) :
    clockedReduction clock s k = treeReduce s.1 s.2.1 k s.2.2.1 s.2.2.2 := by
  apply clockedReduction_eq _ _ _ hk
  intro pre _ _
  obtain ⟨hG',hW',hL'⟩ := reduceFold_bound pre s M hG hW hLen
  exact (reduction_size_bound _ _ hG' hW' hL').trans hCap

private abbrev Frontier := GateSeq × List ℕ
private abbrev LiteralTask := ℕ × ℕ × ℕ

private theorem frontier_codeSize : Poly (fun f : Frontier => (enc f).length) := by
  have hg : Poly (fun f : Frontier => (enc f.1).length) :=
    Poly.comp (f := fun g : GateSeq => (enc g).length) gateList_codeSize Poly.fst
  have hw : Poly (fun f : Frontier => (enc f.2).length) :=
    Poly.comp (f := fun w : List ℕ => (enc w).length) (poly_listCodeLength natCodeLength_poly) Poly.snd
  change Poly (fun f : Frontier => (encodePair (encodeList (encodePair Nat.bits Nat.bits))
    (encodeList Nat.bits) f).length)
  simp only [encodePair_length]
  fun_prop

private theorem frontier_size_bound (k M : ℕ) (s : Frontier)
    (hG : gatesAtMost M s.1) (hW : wiresAtMost M s.2)
    (h : k+s.1.length+3*s.2.length+3 ≤ M) : (enc s).length ≤ stateCap M := by
  have ht := reduction_size_bound (k,false,s) M hG hW h
  change (encodePair Nat.bits (encodePair encodeBool (enc : Frontier → Str)) (k,false,s)).length ≤ _ at ht
  simp only [encodePair_length] at ht
  omega

private def oneLiteral (p : Frontier × LiteralTask) : Frontier :=
  let s := p.1
  let (ell,v,j) := p.2
  if (v-1).testBit j then (s.1,s.2++[j])
  else (s.1++[(j,j)],s.2++[ell+s.1.length])

private theorem oneLiteral_poly : Poly oneLiteral := by
  unfold oneLiteral
  dsimp only
  fun_prop

private theorem literalStep_charge (k v j : ℕ) (s : Frontier) :
    let t := oneLiteral (s,k,v,j)
    t.1.length+3*t.2.length ≤ s.1.length+3*s.2.length+4 ∧ t.2.length = s.2.length+1 := by
  unfold oneLiteral
  dsimp only
  split <;> simp <;> omega

private theorem literalStep_bounds (k v j M : ℕ) (s : Frontier) (hj : j < k)
    (hG : gatesAtMost M s.1) (hW : wiresAtMost M s.2) (hLen : k+s.1.length ≤ M) :
    let t := oneLiteral (s,k,v,j)
    gatesAtMost M t.1 ∧ wiresAtMost M t.2 := by
  unfold oneLiteral
  dsimp only
  split
  · refine ⟨hG,?_⟩
    intro a ha
    simp only [List.mem_append,List.mem_singleton] at ha
    rcases ha with ha|rfl
    · exact hW a ha
    · omega
  · constructor
    · intro a ha
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with ha|rfl
      · exact hG a ha
      · exact ⟨by dsimp <;> omega,by dsimp <;> omega⟩
    · intro a ha
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with ha|rfl
      · exact hW a ha
      · omega

private theorem literalFold_bounds (k v M : ℕ) (s : Frontier) (is : List ℕ)
    (hIndices : ∀ i ∈ is, i < k) (hG : gatesAtMost M s.1) (hW : wiresAtMost M s.2)
    (h : k+s.1.length+3*s.2.length+4*is.length+3 ≤ M) :
    let t := (is.map (fun j => (k,v,j))).foldl (fun t j => oneLiteral (t,j)) s
    gatesAtMost M t.1 ∧ wiresAtMost M t.2 ∧ k+t.1.length+3*t.2.length+3 ≤ M ∧
      t.2.length = s.2.length+is.length ∧
      t.1.length+3*t.2.length ≤ s.1.length+3*s.2.length+4*is.length := by
  induction is generalizing s with
  | nil => exact ⟨hG,hW,by simpa using h,by simp,by simp⟩
  | cons j is ih =>
    let state := oneLiteral (s,k,v,j)
    have ⟨hg,hw⟩ := literalStep_bounds k v j M s (hIndices j (by simp)) hG hW (by omega)
    have ⟨hc,hl⟩ := literalStep_charge k v j s
    have hMore : k+state.1.length+3*state.2.length+4*is.length+3 ≤ M := by
      change state.1.length+3*state.2.length ≤ _ at hc
      simp only [List.length_cons] at h
      omega
    obtain ⟨hg',hw',hL,hwl,hGL⟩ := ih state (fun j h => hIndices j (by simp [h])) hg hw hMore
    refine ⟨hg',hw',hL,?_,?_⟩
    · change (List.foldl (fun t j => oneLiteral (t,j)) state
        (is.map (fun j => (k,v,j)))).2.length = s.2.length+is.length+1
      change state.2.length = _ at hl
      omega
    · change (List.foldl (fun t j => oneLiteral (t,j)) state
        (is.map (fun j => (k,v,j)))).1.length +
        3*(List.foldl (fun t j => oneLiteral (t,j)) state
          (is.map (fun j => (k,v,j)))).2.length ≤ _ 
      simp only [List.length_cons]
      change state.1.length+3*state.2.length ≤ _ at hc
      omega

private def literalTasks (clock : Str) (k v : ℕ) : List LiteralTask :=
  (boundedRange clock k).map fun j => (k,v,j)

private def clockedLiterals (clock : Str) (k v : ℕ) (s : Frontier) : Frontier :=
  ((literalTasks clock k v).foldl (fun t a => boundedFoldStep oneLiteral (t,a)) (clock,s)).2

private theorem clockedLiterals_poly : Poly (fun x : Str × ℕ × ℕ × Frontier =>
    clockedLiterals x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hp := poly_boundedFold oneLiteral oneLiteral_poly frontier_codeSize
  let make (x : Str × ℕ × ℕ × Frontier) : List LiteralTask × Str × Frontier :=
    (literalTasks x.1 x.2.1 x.2.2.1,x.1,x.2.2.2)
  have h : Poly make := by unfold make literalTasks; fun_prop
  exact Poly.comp (f := fun x : List LiteralTask × Str × Frontier =>
      (x.1.foldl (fun t a => boundedFoldStep oneLiteral (t,a)) x.2).2) (g := make) hp h

private theorem literalTasks_prefix (k v : ℕ) (p q : List LiteralTask)
    (h : (List.range k).map (fun j => (k,v,j)) = p++q) :
    ∃ js : List ℕ, p = js.map (fun j => (k,v,j)) ∧ js.length ≤ k ∧ ∀ j ∈ js, j < k := by
  let n := p.length
  let js := (List.range k).take n
  have hL : n ≤ k := by
    have h' := congrArg (fun xs : List LiteralTask => xs.length) h
    simp only [List.length_map,List.length_range,List.length_append] at h'
    dsimp [n]
    omega
  refine ⟨js,?_,by simp [js,hL],?_⟩
  · dsimp only [js,n]
    rw [List.map_take,h,List.take_left]
  · intro j hj
    exact List.mem_range.mp (List.mem_of_mem_take hj)

private theorem clockedLiterals_eq_bounded (clock : Str) (k v M : ℕ) (s : Frontier)
    (hk : k ≤ clock.length) (hCap : stateCap M ≤ clock.length)
    (hG : gatesAtMost M s.1) (hW : wiresAtMost M s.2)
    (h : k+s.1.length+3*s.2.length+4*k+3 ≤ M) :
    clockedLiterals clock k v s =
      ((List.range k).map (fun j => (k,v,j))).foldl (fun t a => oneLiteral (t,a)) s := by
  have ht : literalTasks clock k v = (List.range k).map (fun j => (k,v,j)) := by
    simp [literalTasks,boundedRange_of_le _ _ hk]
  unfold clockedLiterals
  rw [ht]
  apply boundedFold_eq
  intro p q hp
  obtain ⟨js,rfl,hjn,hji⟩ := literalTasks_prefix _ _ _ _ hp
  obtain ⟨hg,hw,hl,_,_⟩ := literalFold_bounds k v M s js hji hG hW (by omega)
  exact (frontier_size_bound k M _ hg hw hl).trans hCap

private theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

private theorem le_clock_of_cap {M : ℕ} {clock : Str} (h : stateCap M ≤ clock.length) :
    M ≤ clock.length := by
  unfold stateCap at h
  nlinarith

private theorem treeReduce_bounds (k : ℕ) (op : Bool) (depth M : ℕ) (s : Frontier)
    (hG : gatesAtMost M s.1) (hW : wiresAtMost M s.2)
    (h : k+s.1.length+3*s.2.length+3 ≤ M) :
    let t := treeReduce k op depth s.1 s.2
    gatesAtMost M t.1 ∧ wiresAtMost M t.2 ∧
    t.1.length+3*t.2.length ≤ s.1.length+3*s.2.length := by
  induction depth generalizing s with
  | zero => exact ⟨hG,hW,le_rfl⟩
  | succ d ih =>
    let t := nativeLevel k op s.1 s.2
    have hg : gatesAtMost M t.1 := (nativeLevel_bounds k op s.1 s.2 M hG hW h).1
    have hw : wiresAtMost M t.2 := (nativeLevel_bounds k op s.1 s.2 M hG hW h).2
    have hq : t.1.length+3*t.2.length ≤ s.1.length+3*s.2.length :=
      nativeLevel_charge k op s.1 s.2
    obtain ⟨hg',hw',h'⟩ := ih t hg hw (by omega)
    simp only [treeReduce]
    rw [← nativeLevel_eq]
    exact ⟨hg',hw',h'.trans hq⟩

private def literalFrontier (k v : ℕ) (g : GateSeq) : Frontier :=
  ((List.range k).map (fun j => (k,v,j))).foldl (fun t a => oneLiteral (t,a)) (g,[])

private def emitClause (k : ℕ) (old lits reduced : Frontier) : Frontier :=
  if k = 0 then
    let wire := k+lits.1.length
    (lits.1++[(wire,wire)],old.2++[wire])
  else (reduced.1,old.2++[reduced.2.headD 0])

private def sourceClause (k v : ℕ) (s : Frontier) : Frontier :=
  let l := literalFrontier k v s.1
  emitClause k s l (treeReduce k false (Nat.clog 2 k) l.1 l.2)

private def clockedClause (clock : Str) (k v : ℕ) (s : Frontier) : Frontier :=
  let l := clockedLiterals clock k v (s.1,[])
  emitClause k s l (clockedReduction clock (k,false,l) (Nat.clog 2 k))

private theorem emitClause_poly :
    Poly (fun x : ℕ × Frontier × Frontier × Frontier => emitClause x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold emitClause
  simp only [List.headD_eq_getD]
  fun_prop

private theorem clockedClause_poly :
    Poly (fun x : Str × ℕ × ℕ × Frontier => clockedClause x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  let l (x : Str × ℕ × ℕ × Frontier) := clockedLiterals x.1 x.2.1 x.2.2.1 (x.2.2.2.1,[])
  have hl : Poly l := Poly.comp
    (f := fun x : Str × ℕ × ℕ × Frontier => clockedLiterals x.1 x.2.1 x.2.2.1 x.2.2.2)
    (g := fun x : Str × ℕ × ℕ × Frontier => (x.1,x.2.1,x.2.2.1,(x.2.2.2.1,[])))
    clockedLiterals_poly (by fun_prop)
  have hr : Poly (fun x : Str × ℕ × ℕ × Frontier =>
      clockedReduction x.1 (x.2.1,false,l x) (Nat.clog 2 x.2.1)) :=
    Poly.comp (g := fun x : Str × ℕ × ℕ × Frontier => (x.1,(x.2.1,false,l x),Nat.clog 2 x.2.1))
      clockedReduction_poly (by fun_prop)
  exact Poly.comp (g := fun x : Str × ℕ × ℕ × Frontier => (x.2.1,x.2.2.2,l x,
      clockedReduction x.1 (x.2.1,false,l x) (Nat.clog 2 x.2.1))) emitClause_poly (by fun_prop)

private theorem literalFrontier_bounds (k v M : ℕ) (g : GateSeq)
    (hG : gatesAtMost M g) (h : k+g.length+4*k+3 ≤ M) :
    let l := literalFrontier k v g
    gatesAtMost M l.1 ∧ wiresAtMost M l.2 ∧ k+l.1.length+3*l.2.length+3 ≤ M ∧
      l.1.length+3*l.2.length ≤ g.length+4*k := by
  obtain ⟨hg,hw,ht,_,hl⟩ :=
    literalFold_bounds k v M (g,[]) (List.range k) (fun i hi => List.mem_range.mp hi)
      hG (by simp [wiresAtMost]) (by simpa using h)
  exact ⟨hg,hw,ht,by simpa [literalFrontier] using hl⟩

private theorem sourceClause_bounds (k v M : ℕ) (s : Frontier)
    (hG : gatesAtMost M s.1) (hW : wiresAtMost M s.2)
    (h : k+s.1.length+3*s.2.length+4*k+7 ≤ M) :
    let t := sourceClause k v s
    gatesAtMost M t.1 ∧ wiresAtMost M t.2 ∧
    t.1.length+3*t.2.length ≤ s.1.length+3*s.2.length+(4*k+4) := by
  let l := literalFrontier k v s.1
  obtain ⟨hg,hw,hl,ht⟩ := literalFrontier_bounds k v M s.1 hG (by omega)
  change gatesAtMost M l.1 at hg
  change wiresAtMost M l.2 at hw
  change k+l.1.length+3*l.2.length+3 ≤ M at hl
  change l.1.length+3*l.2.length ≤ s.1.length+4*k at ht
  let r := treeReduce k false (Nat.clog 2 k) l.1 l.2
  obtain ⟨hrg,hrw,hrt⟩ := treeReduce_bounds k false (Nat.clog 2 k) M l hg hw hl
  change gatesAtMost M r.1 at hrg
  change wiresAtMost M r.2 at hrw
  change r.1.length+3*r.2.length ≤ l.1.length+3*l.2.length at hrt
  change gatesAtMost M (emitClause k s l r).1 ∧ wiresAtMost M (emitClause k s l r).2 ∧
    (emitClause k s l r).1.length+3*(emitClause k s l r).2.length ≤
      s.1.length+3*s.2.length+(4*k+4)
  unfold emitClause
  split
  · refine ⟨?_,?_,?_⟩
    · intro g hMem
      simp only [List.mem_append,List.mem_singleton] at hMem
      rcases hMem with hMem|rfl
      · exact hg _ hMem
      · exact ⟨by dsimp; omega,by dsimp; omega⟩
    · intro j hMem
      simp only [List.mem_append,List.mem_singleton] at hMem
      rcases hMem with hMem|rfl
      · exact hW _ hMem
      · omega
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega
  · refine ⟨hrg,?_,?_⟩
    · intro j hMem
      simp only [List.mem_append,List.mem_singleton] at hMem
      rcases hMem with hMem|rfl
      · exact hW _ hMem
      · cases hh : r.2 with
        | nil => simp
        | cons w ws => exact hrw w (by simp [hh])
    · simp only [List.length_append,List.length_cons,List.length_nil]
      omega

private theorem clockedClause_eq (clock : Str) (k v M : ℕ) (s : Frontier)
    (hCap : stateCap M ≤ clock.length) (hG : gatesAtMost M s.1)
    (h : k+s.1.length+4*k+3 ≤ M) :
    clockedClause clock k v s = sourceClause k v s := by
  have hk : k ≤ clock.length := (show k ≤ M by omega).trans (le_clock_of_cap hCap)
  have hg := clockedLiterals_eq_bounded clock k v M (s.1,[]) hk hCap hG
    (by simp [wiresAtMost]) (by simpa using h)
  change clockedLiterals clock k v (s.1,[]) = literalFrontier k v s.1 at hg
  unfold clockedClause sourceClause
  rw [hg]
  dsimp only
  obtain ⟨hlG,hlW,hl,_⟩ := literalFrontier_bounds k v M s.1 hG h
  rw [clockedReduction_eq_bounded clock (k,false,literalFrontier k v s.1)
    (Nat.clog 2 k) M ((clog_le_self _).trans hk) hCap hlG hlW hl]

private abbrev ClauseTask := Str × ℕ × ℕ

private def runClause (x : Frontier × ClauseTask) : Frontier :=
  clockedClause x.2.1 x.2.2.1 x.2.2.2 x.1

private def clockedClauses (clock : Str) (k : ℕ) (vs : List ℕ) : Frontier :=
  let tasks := vs.map fun v => (clock,k,v)
  (tasks.foldl (fun t a => boundedFoldStep runClause (t,a)) (clock,([],[]))).2

private theorem clockedClauses_poly :
    Poly (fun x : Str × ℕ × List ℕ => clockedClauses x.1 x.2.1 x.2.2) := by
  have hOne : Poly runClause := Poly.comp
    (f := fun x : Str × ℕ × ℕ × Frontier => clockedClause x.1 x.2.1 x.2.2.1 x.2.2.2)
    (g := fun x : Frontier × ClauseTask => (x.2.1,x.2.2.1,x.2.2.2,x.1))
    clockedClause_poly (by fun_prop)
  have hp := poly_boundedFold runClause hOne frontier_codeSize
  let make (x : Str × ℕ × List ℕ) : List ClauseTask × Str × Frontier :=
    (x.2.2.map (fun v => (x.1,x.2.1,v)),x.1,([],[]))
  have hMake : Poly make := by unfold make; fun_prop
  exact Poly.comp (f := fun x : List ClauseTask × Str × Frontier =>
    (x.1.foldl (fun t a => boundedFoldStep runClause (t,a)) x.2).2) (g := make) hp hMake

private theorem sourceClauses_bound (k M : ℕ) (vs : List ℕ) (s : Frontier)
    (hg : gatesAtMost M s.1) (hw : wiresAtMost M s.2)
    (hb : k+s.1.length+3*s.2.length+(4*k+4)*vs.length+3 ≤ M) :
    let t := vs.foldl (fun s v => sourceClause k v s) s
    gatesAtMost M t.1 ∧ wiresAtMost M t.2 ∧ k+t.1.length+3*t.2.length+3 ≤ M := by
  induction vs generalizing s with
  | nil => exact ⟨hg,hw,by simpa using hb⟩
  | cons v vs ih =>
    let t := sourceClause k v s
    simp only [List.length_cons,Nat.mul_succ] at hb
    obtain ⟨hG,hW,hT⟩ := sourceClause_bounds k v M s hg hw (by omega)
    change t.1.length+3*t.2.length ≤ _ at hT
    exact ih t hG hW (by omega)

private theorem clockedClauses_eq (clock : Str) (k M : ℕ) (vs : List ℕ)
    (hCap : stateCap M ≤ clock.length) (h : k+(4*k+4)*vs.length+3 ≤ M) :
    clockedClauses clock k vs = vs.foldl (fun s v => sourceClause k v s) ([],[]) := by
  have hfold (ps : List ℕ) (s : Frontier)
      (hg : gatesAtMost M s.1) (hw : wiresAtMost M s.2)
      (hb : k+s.1.length+3*s.2.length+(4*k+4)*ps.length+3 ≤ M) :
      (((ps.map fun v => (clock,k,v)).foldl (fun t a => boundedFoldStep runClause (t,a)) (clock,s)) : Str × Frontier)
        = (clock,ps.foldl (fun s v => sourceClause k v s) s) := by
    induction ps generalizing s with
    | nil => rfl
    | cons v ps ih =>
      simp only [List.length_cons,Nat.mul_succ] at hb
      let t := sourceClause k v s
      have he : runClause (s,clock,k,v) = t := clockedClause_eq clock k v M s hCap hg (by omega)
      obtain ⟨hG,hW,hT⟩ := sourceClause_bounds k v M s hg hw (by omega)
      change t.1.length+3*t.2.length ≤ _ at hT
      have hSize := (frontier_size_bound k M t hG hW (by omega)).trans hCap
      simp only [List.map_cons,List.foldl_cons,boundedFoldStep,he,hSize,if_pos]
      exact ih t hG hW (by omega)
  unfold clockedClauses
  dsimp only
  rw [hfold vs ([],[]) (by simp [gatesAtMost]) (by simp [wiresAtMost]) (by simpa using h)]

private def finishMembership (k : ℕ) (empty : Bool) (s r : Frontier) : Frontier :=
  if empty then (s.1,[k+s.1.length]) else (r.1,[r.2.headD 0])

private theorem finishMembership_poly :
    Poly (fun x : ℕ × Bool × Frontier × Frontier => finishMembership x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold finishMembership
  simp only [List.headD_eq_getD]
  fun_prop

private def clockedMembership (clock : Str) (k : ℕ) (vs : List ℕ) : Frontier :=
  let t := clockedClauses clock k vs
  finishMembership k vs.isEmpty t (clockedReduction clock (k,true,t) (Nat.clog 2 vs.length))

private theorem clockedMembership_poly :
    Poly (fun x : Str × ℕ × List ℕ => clockedMembership x.1 x.2.1 x.2.2) := by
  let t (x : Str × ℕ × List ℕ) := clockedClauses x.1 x.2.1 x.2.2
  have ht : Poly t := clockedClauses_poly
  have he (xs : List ℕ) : xs.isEmpty = decide (xs.length = 0) := by cases xs <;> simp
  have hi : Poly (fun vs : List ℕ => vs.isEmpty) := by simp only [he]; fun_prop
  have hr : Poly (fun x : Str × ℕ × List ℕ =>
      clockedReduction x.1 (x.2.1,true,t x) (Nat.clog 2 x.2.2.length)) :=
    Poly.comp (g := fun x : Str × ℕ × List ℕ => (x.1,(x.2.1,true,t x),Nat.clog 2 x.2.2.length))
      clockedReduction_poly (by fun_prop)
  exact Poly.comp (g := fun x : Str × ℕ × List ℕ => (x.2.1,x.2.2.isEmpty,t x,
    clockedReduction x.1 (x.2.1,true,t x) (Nat.clog 2 x.2.2.length))) finishMembership_poly (by fun_prop)

private def sourceMembership (k : ℕ) (vs : List ℕ) : Frontier :=
  let t := vs.foldl (fun s v => sourceClause k v s) ([],[])
  finishMembership k vs.isEmpty t (treeReduce k true (Nat.clog 2 vs.length) t.1 t.2)

private theorem sourceMembership_eq (N : ℕ) (S : Finset ℕ) :
    sourceMembership (Nat.clog 2 N) (S.sort (· ≤ ·)) = ((memCircuit N S).gates,(memCircuit N S).outs) := by
  let k := Nat.clog 2 N
  have clause_eq (s : Frontier) (v : ℕ) :
      sourceClause k v s =
        (let l := (List.range k).foldl (fun (p : Frontier) j =>
          if (v-1).testBit j then (p.1,p.2++[j])
          else (p.1++[(j,j)],p.2++[k+p.1.length])) (s.1,[])
         let r : GateSeq × ℕ :=
           if k = 0 then (l.1++[(k+l.1.length,k+l.1.length)],k+l.1.length)
           else
             let t := treeReduce k false (Nat.clog 2 k) l.1 l.2
             (t.1,t.2.headD 0)
         (r.1,s.2++[r.2])) := by
    simp only [sourceClause,literalFrontier,List.foldl_map,oneLiteral,emitClause]
    split <;> simp_all
  have hEmpty : (S.sort (· ≤ ·)).isEmpty = decide (S = ∅) := by
    by_cases hS : S = ∅
    · simp [hS]
    · simp only [hS,decide_false]
      cases he : (S.sort (· ≤ ·)).isEmpty
      · rfl
      · exact False.elim (hS (by
          have hz := List.isEmpty_iff_length_eq_zero.mp he
          simpa using hz))
  unfold sourceMembership memCircuit
  dsimp only
  simp only [Finset.length_sort,hEmpty,finishMembership]
  simp only [k] at clause_eq
  simp only [clause_eq]
  split <;> simp_all

private theorem clockedMembership_eq (clock : Str) (k M : ℕ) (vs : List ℕ)
    (hc : stateCap M ≤ clock.length) (h : k+(4*k+4)*vs.length+3 ≤ M) :
    clockedMembership clock k vs = sourceMembership k vs := by
  let t := vs.foldl (fun s v => sourceClause k v s) ([],[])
  obtain ⟨hg,hw,hl⟩ := sourceClauses_bound k M vs ([],[])
    (by simp [gatesAtMost]) (by simp [wiresAtMost]) (by simpa using h)
  have hDepth : Nat.clog 2 vs.length ≤ clock.length := by
    apply (clog_le_self _).trans
    apply le_trans _ (le_clock_of_cap hc)
    have hMul := Nat.mul_le_mul_right vs.length (show 1 ≤ 4*k+4 by omega)
    simp only [Nat.one_mul] at hMul
    omega
  have he := clockedReduction_eq_bounded clock (k,true,t) (Nat.clog 2 vs.length) M hDepth hc hg hw hl
  unfold clockedMembership sourceMembership
  simp only [clockedClauses_eq clock k M vs hc h]
  exact congrArg (finishMembership k vs.isEmpty t) he

private theorem sourceMembership_bounds (k M : ℕ) (vs : List ℕ)
    (h : k+(4*k+4)*vs.length+3 ≤ M) :
    gatesAtMost M (sourceMembership k vs).1 ∧ wiresAtMost M (sourceMembership k vs).2 := by
  let t := vs.foldl (fun s v => sourceClause k v s) ([],[])
  obtain ⟨hg,hw,hl⟩ := sourceClauses_bound k M vs ([],[])
    (by simp [gatesAtMost]) (by simp [wiresAtMost]) (by simpa using h)
  change k+t.1.length+3*t.2.length+3 ≤ M at hl
  let r := treeReduce k true (Nat.clog 2 vs.length) t.1 t.2
  obtain ⟨hRG,hRW,_⟩ := treeReduce_bounds k true (Nat.clog 2 vs.length) M t hg hw hl
  change gatesAtMost M (finishMembership k vs.isEmpty t r).1 ∧
    wiresAtMost M (finishMembership k vs.isEmpty t r).2
  unfold finishMembership
  split
  · exact ⟨hg,by simp [wiresAtMost]; omega⟩
  · refine ⟨hRG,?_⟩
    intro j hJ
    simp only [List.mem_singleton] at hJ
    subst j
    cases hh : r.2 with
    | nil => simp
    | cons w ws =>
      change wiresAtMost M r.2 at hRW
      rw [hh] at hRW
      exact hRW w List.mem_cons_self

@[fun_prop] private theorem poly_tup_native : Poly BeyondDS.tup := poly_tup
@[fun_prop] private theorem poly_untup_native : Poly BeyondDS.untup := poly_untup

private def clockedWire (clock : Str) (n : ℕ) : Str := boundedReplicate clock n true ++ [false]

@[fun_prop] private theorem clockedWire_poly : Poly (fun x : Str × ℕ => clockedWire x.1 x.2) := by
  unfold clockedWire
  fun_prop

private def serializeMembership (clock : Str) (s : Frontier) : Str :=
  BeyondDS.tup [BeyondDS.tup (s.1.map fun g =>
    BeyondDS.tup [clockedWire clock g.1, clockedWire clock g.2]),
    BeyondDS.tup (s.2.map (clockedWire clock))]

private theorem serializeMembership_poly :
    Poly (fun x : Str × Frontier => serializeMembership x.1 x.2) := by
  unfold serializeMembership
  have wire {α : Type} [Coding α] {clk : α → Str} {n : α → ℕ}
      (hCl : Poly clk) (hN : Poly n) : Poly (fun x => clockedWire (clk x) (n x)) :=
    Poly.comp clockedWire_poly (Poly.pair hCl hN)
  have hg : Poly (fun x : (Str × Frontier) × (ℕ × ℕ) =>
      BeyondDS.tup [clockedWire x.1.1 x.2.1,clockedWire x.1.1 x.2.2]) := by
    have ha : Poly (fun x : (Str × Frontier) × (ℕ × ℕ) => clockedWire x.1.1 x.2.1) :=
      wire (by fun_prop) (by fun_prop)
    have hb : Poly (fun x : (Str × Frontier) × (ℕ × ℕ) => clockedWire x.1.1 x.2.2) :=
      wire (by fun_prop) (by fun_prop)
    fun_prop
  have ho : Poly (fun x : (Str × Frontier) × ℕ => clockedWire x.1.1 x.2) :=
    wire (by fun_prop) (by fun_prop)
  fun_prop

private theorem serializeMembership_eq (clock : Str) (s : Frontier) (M : ℕ)
    (hc : M ≤ clock.length) (hg : gatesAtMost M s.1) (hw : wiresAtMost M s.2) :
    serializeMembership clock s = ({gates := s.1,outs := s.2} : RestrictedDec.Circuit).code := by
  have he (n : ℕ) (hn : n ≤ M) : clockedWire clock n = encNat n := by
    simp [clockedWire,boundedReplicate_of_le _ _ _ (hn.trans hc),encNat]
  unfold serializeMembership RestrictedDec.Circuit.code
  congr 1
  have hG :
      (s.1.map fun g => BeyondDS.tup [clockedWire clock g.1,clockedWire clock g.2]) =
      s.1.map (fun g => BeyondDS.tup [encNat g.1,encNat g.2]) := by
    apply List.map_congr_left
    intro g hG
    rw [he _ (hg g hG).1,he _ (hg g hG).2]
  have hW : s.2.map (clockedWire clock) = s.2.map encNat := by
    apply List.map_congr_left
    intro wire hW
    exact he _ (hw wire hW)
  simp only [hG,hW]

private def membershipClock (w : Str) : Str :=
  squareClock (squareClock (squareClock (squareClock (true :: true :: w))))

private theorem membershipClock_poly : Poly membershipClock := by
  unfold membershipClock
  fun_prop

private theorem membershipClock_length (w : Str) : (membershipClock w).length = (w.length+2)^16 := by
  simp [membershipClock]
  ring

private theorem stateCap_le_membershipClock (w : Str) (k t : ℕ) (hk : k ≤ w.length) (ht : t ≤ w.length) :
    stateCap (k+(4*k+4)*t+3) ≤ (membershipClock w).length := by
  let b := w.length+2
  change stateCap (k+(4*k+4)*t+3) ≤ _
  rw [membershipClock_length]
  change stateCap (k+(4*k+4)*t+3) ≤ b^16
  have hb : 2 ≤ b := by dsimp [b]; omega
  have bk : 4*k+4 ≤ 4*b := by dsimp [b]; omega
  have bt : t ≤ b := by dsimp [b]; omega
  have hProd : (4*k+4)*t ≤ 4*b^2 := by
    simpa only [pow_two,Nat.mul_assoc] using Nat.mul_le_mul bk bt
  have hlo : k+4 ≤ b^2 := by
    have h₁ : b ≤ b*b := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right b (show 1 ≤ b by omega)
    have h₂ : 2*b ≤ b*b := Nat.mul_le_mul_right b hb
    dsimp [b] at *
    nlinarith
  have hbM : k+(4*k+4)*t+3+1 ≤ 5*b^2 := by omega
  have hm := Nat.pow_le_pow_left hbM 2
  have hC : stateCap (k+(4*k+4)*t+3) ≤ 800*b^4 := by
    have h := Nat.mul_le_mul_left 32 hm
    unfold stateCap
    nlinarith [h]
  have hc : 800 ≤ b^12 := by
    exact (by decide : 800 ≤ 2^12).trans (Nat.pow_le_pow_left hb 12)
  rw [show (16 : ℕ) = 12+4 by decide,pow_add]
  exact hC.trans (Nat.mul_le_mul_right (b^4) hc)

/-- Run the exact mission membership compiler on canonical `(N,S)` codes.
All intermediate loops and unary wire codes are bounded on arbitrary inputs. -/
def membershipNative (w : Str) : Str :=
  let fields := BeyondDS.untup w
  let clock := membershipClock w
  let k := Nat.clog 2 (decBin (fields.getD 0 []))
  let vs := (BeyondDS.untup (fields.getD 1 [])).map decBin
  serializeMembership clock (clockedMembership clock k vs)

theorem membershipNative_poly : Poly membershipNative := by
  unfold membershipNative
  dsimp only
  let clock := membershipClock
  let k (w : Str) := Nat.clog 2 (decBin ((BeyondDS.untup w).getD 0 []))
  let vs (w : Str) := (BeyondDS.untup ((BeyondDS.untup w).getD 1 [])).map decBin
  have hk : Poly k := by unfold k; fun_prop
  have hvs : Poly vs := by unfold vs; fun_prop
  have hc : Poly clock := membershipClock_poly
  have ht : Poly (fun w => clockedMembership (clock w) (k w) (vs w)) :=
    Poly.comp (g := fun w => (clock w,k w,vs w)) clockedMembership_poly (by fun_prop)
  exact Poly.comp (g := fun w => (clock w,clockedMembership (clock w) (k w) (vs w)))
    serializeMembership_poly (by fun_prop)

theorem membershipNative_eq (N : ℕ) (S : Finset ℕ) :
    membershipNative (BeyondDS.tup [encBin N,encSet S]) = (memCircuit N S).code := by
  let w := BeyondDS.tup [encBin N,encSet S]
  let k := Nat.clog 2 N
  let vs := S.sort (· ≤ ·)
  let M := k+(4*k+4)*vs.length+3
  have hk : k ≤ w.length := by
    have h : k ≤ (encBin N).length := by simpa [k] using clog_decBin_le_length (encBin N)
    simp only [w,BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil]
    omega
  have hvs : vs.length ≤ w.length := by
    have he : vs.length ≤ (encSet S).length := by
      simp only [encSet,vs,BeyondDS.tup_length_eq,List.length_map]
      omega
    simp only [w,BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil]
    omega
  have hCap : stateCap M ≤ (membershipClock w).length := stateCap_le_membershipClock w k vs.length hk hvs
  have h : k+(4*k+4)*vs.length+3 ≤ M := le_rfl
  have hParse : (BeyondDS.untup (encSet S)).map decBin = vs := by
    simp [encSet,vs,List.map_map,Function.comp_def]
  unfold membershipNative
  simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,
    List.getD_cons_succ,decBin_encBin_checked,hParse]
  change serializeMembership (membershipClock w) (clockedMembership (membershipClock w) k vs) = _
  rw [clockedMembership_eq _ k M vs hCap h]
  obtain ⟨hg,hw⟩ := sourceMembership_bounds k M vs h
  rw [serializeMembership_eq _ _ M (le_clock_of_cap hCap) hg hw,sourceMembership_eq N S]

/-- The exact published membership circuit code has a polynomial-time generator
on the canonical binary recipient and set encodings. -/
theorem membershipCircuitCode_polyTimeOn :
    PolyTimeOn (fun a : ℕ × Finset ℕ => BeyondDS.tup [encBin a.1,encSet a.2])
      (fun a => (memCircuit a.1 a.2).code) :=
  ⟨membershipNative,stock_of_listPoly membershipNative_poly,fun a => membershipNative_eq a.1 a.2⟩

end PPSLattice.FiniteCoins

theorem solution :
    PPSLattice.PolyTimeOn (fun a : ℕ × Finset ℕ => BeyondDS.tup [PPSLattice.encBin a.1,PPSLattice.encSet a.2])
      (fun a => (PPSLattice.memCircuit a.1 a.2).code) :=
  PPSLattice.FiniteCoins.membershipCircuitCode_polyTimeOn

