-- Prove2me | solution 1 for PPSLattice.fig_dynamic_part_compiler
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:01:30.408407+00:00
-- url     : https://prove2.me/submissions/59e713be-f981-4007-a92e-86983d79755a

import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Theorems.hex_50.hex_e0.Thm_PPSLattice_uniform_hardwired_compiler

set_option autoImplicit false
open QAlgorithms.Complexity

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

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

theorem take_drop_ofFn_blocks {α : Type} {n : ℕ} (w : ℕ) (v : Fin n → List α)
    (hw : ∀ i, (v i).length = w) (i : Fin n) :
    (((List.ofFn v).flatten.drop (i.val*w)).take w) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((v 0 ++ _).drop (0*w)).take w = v 0
      simp only [Nat.zero_mul, List.drop_zero]
      exact List.take_left' (hw 0)
    · change ((v 0 ++ _).drop ((j.val+1)*w)).take w = v j.succ
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (hw 0)]
      exact ih (fun k => v k.succ) (fun k => hw k.succ) j

@[simp] theorem decVec_encVec_checked (q k : ℕ) [NeZero q] (v : Fin k → ZMod q) :
    decVec q (Nat.clog 2 q) k (encVec q v) = v := by
  funext j
  unfold decVec encVec
  rw [take_drop_ofFn_blocks _ _ (by intro i; simp [AvoidPlast.fixedBits])]
  rw [decBin_fixedBits_of_lt _ _ ((ZMod.val_lt (v j)).trans_le (Nat.le_pow_clog (by decide) _))]
  exact ZMod.natCast_zmod_val _

private theorem encMat_as_encVec (q a b : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encMat q A =
      encVec q (fun t : Fin (a*b) => A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  unfold encMat encVec
  conv_rhs =>
    arg 1
    rw [List.ofFn_mul]
  rw [List.flatten_flatten]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have hj : (⟨i.val * b + j.val, by
      calc
        i.val * b + j.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ a*b := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * b + j.val = j.val + b * i.val
    ac_rfl
  simp [hj]

@[simp] theorem decMat_encMat_checked (q a b : ℕ) [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) : decMat q a b (encMat q A) = A := by
  rw [encMat_as_encVec]
  unfold decMat
  rw [decVec_encVec_checked]
  ext i j
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = A i j
  simp

end PPSLattice

set_option autoImplicit false

open QAlgorithms.Complexity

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

set_option autoImplicit false

open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary

namespace PPSLattice

/-- Binary modular reduction has a uniform polynomial-time implementation. -/
@[fun_prop] theorem poly_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) :=
  ⟨PolyProgram.natMod⟩

/-- Binary modular addition in the order modulus, left operand, right operand. -/
theorem poly_mod_add : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.2.2) % x.1) := by
  fun_prop

/-- Binary modular multiplication in the order modulus, left operand, right operand. -/
theorem poly_mod_mul : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 * x.2.2) % x.1) := by
  fun_prop

/-- Binary modular subtraction for residue inputs smaller than the modulus. -/
theorem poly_mod_sub : Poly (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.1 - x.2.2) % x.1) := by
  fun_prop

end PPSLattice

set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators

private def dotStep (x : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (x.1.1, if x.1.1 = 0 then 0 else (x.1.2 + x.2.1 * x.2.2) % x.1.1)

private theorem dotStep_le (b a : ℕ × ℕ) : (dotStep (b, a)).2 ≤ b.1 := by
  unfold dotStep
  split
  · omega
  · exact (Nat.mod_lt _ (by omega)).le

private theorem dotFold_invariant (xs : List (ℕ × ℕ)) (b : ℕ × ℕ) :
    let r := xs.foldl (fun b a => dotStep (b, a)) b
    r.1 = b.1 ∧ r.2 ≤ max b.1 b.2 := by
  induction xs generalizing b with
  | nil => exact ⟨rfl, le_max_right _ _⟩
  | cons a xs ih =>
    change
      (xs.foldl (fun b a => dotStep (b, a)) (dotStep (b, a))).1 = b.1 ∧
      (xs.foldl (fun b a => dotStep (b, a)) (dotStep (b, a))).2 ≤ max b.1 b.2
    refine ⟨(ih (dotStep (b, a))).1, ((ih (dotStep (b, a))).2).trans ?_⟩
    exact max_le (le_max_left _ _) ((dotStep_le b a).trans (le_max_left _ _))

/-- Evaluate a dot product while reducing each partial sum modulo the modulus.
The total machine returns zero when the modulus is zero. -/
def modularDot (x : ℕ × List (ℕ × ℕ)) : ℕ :=
  (x.2.foldl (fun b a => dotStep (b, a)) (x.1, 0)).2

/-- Row-by-column modular multiplication has a uniform binary polynomial-time implementation. -/
theorem poly_modularDot : Poly modularDot := by
  have hstep : Poly dotStep := by
    unfold dotStep
    fun_prop
  have hfold : Poly (fun p : List (ℕ × ℕ) × (ℕ × ℕ) =>
      p.1.foldl (fun b a => dotStep (b, a)) p.2) := by
    refine ⟨hstep.program.listFold (0,0) (2 * Polynomial.X) ?_⟩
    intro as b pre suf _
    let r := pre.foldl (fun b a => dotStep (b, a)) b
    obtain ⟨hrq, hra⟩ := dotFold_invariant pre b
    change r.1 = b.1 at hrq
    change r.2 ≤ max b.1 b.2 at hra
    have hlength :
        r.2.bits.length ≤ b.1.bits.length + b.2.bits.length := by
      cases le_total b.1 b.2 with
      | inl h =>
        rw [max_eq_right h] at hra
        have hl : r.2.bits.length ≤ b.2.bits.length := by
          simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hra
        omega
      | inr h =>
        rw [max_eq_left h] at hra
        have hl : r.2.bits.length ≤ b.1.bits.length := by
          simpa only [Nat.size_eq_bits_len] using Nat.size_le_size hra
        omega
    change (encodePair Nat.bits Nat.bits r).length ≤
      (2 * Polynomial.X : Polynomial ℕ).eval
        (encodePair (encodeList (encodePair Nat.bits Nat.bits))
          (encodePair Nat.bits Nat.bits) (as, b)).length
    simp only [encodePair_length, hrq, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega
  have hin : Poly (fun x : ℕ × List (ℕ × ℕ) => (x.2, (x.1, (0 : ℕ)))) := by
    fun_prop
  unfold modularDot
  exact Poly.comp Poly.snd (Poly.comp hfold hin)

private theorem dotFold_eq {q : ℕ} [NeZero q] (xs : List (ZMod q × ZMod q))
    (acc : ZMod q) :
    ((xs.map (fun p => (p.1.val, p.2.val))).foldl (fun b a => dotStep (b, a))
        (q, acc.val)).2 =
      (xs.foldl (fun b a => b + a.1 * a.2) acc).val := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p xs ih =>
    have hstep : dotStep ((q, acc.val), (p.1.val, p.2.val)) =
        (q, (acc + p.1 * p.2).val) := by
      simp [dotStep, NeZero.ne q, ZMod.val_add, ZMod.val_mul, Nat.add_mod_mod]
    simp only [List.map_cons, List.foldl_cons, hstep, ih]

/-- Decoding residues after a modular dot product agrees with taking the
canonical representative of the dot product in the finite ring. -/
theorem modularDot_val {q : ℕ} [NeZero q] (xs : List (ZMod q × ZMod q)) :
    modularDot (q, xs.map (fun p => (p.1.val, p.2.val))) =
      (xs.foldl (fun b (a : ZMod q × ZMod q) => b + a.1 * a.2) 0).val := by
  simpa [modularDot] using dotFold_eq xs 0

end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary Turing
set_option autoImplicit false

namespace PPSLattice.DynamicClockNative

private abbrev unaryTransducer : Transducer where
  Q := Fin 3
  initial := 0
  next q _ := if q = 0 then (1, [true]) else if q = 1 then (2, []) else (0, [])
  finish _ := [false]

private theorem run_unaryTransducer (w : Str) :
    unaryTransducer.run 0 (encodeList encodeBool w) = encNat w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change true :: unaryTransducer.run 0 (encodeList encodeBool w) = encNat (w.length + 1)
    rw [ih]
    rfl

/-- Render the length of an input list as unary, using the standard Boolean list encoding. -/
noncomputable def unaryListLength : PolyProgram (encodeList encodeBool) id
    (fun w : Str => encNat w.length) :=
  unaryTransducer.program.of_word run_unaryTransducer

private abbrev tallyTransducer : Transducer where
  Q := Bool
  initial := true
  next active b := let keep := active && b; (keep, if keep then [true] else [])
  finish _ := []

private theorem run_tally_false (w : Str) : tallyTransducer.run false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

private theorem run_tally_true (w : Str) : tallyTransducer.run true w = w.takeWhile id := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => exact run_tally_false w
    | true => exact congrArg (true :: ·) ih

/-- Recover the tally bits from a unary encoding, ignoring any suffix after its first zero. -/
noncomputable def unaryTally : PolyProgram id id (fun w : Str => w.takeWhile id) :=
  tallyTransducer.program.congr _ run_tally_true

/-- Serialize a natural number in unary, capped by an explicit word-length budget. -/
noncomputable def boundedUnary : PolyProgram (encodePair id Nat.bits) id
    (fun x : Str × ℕ => encNat (min x.2 x.1.length)) := by
  let input := PolyProgram.wordAsList.product (PolyProgram.identity Nat.bits)
  let select := PolyProgram.listTake (ea := encodeBool) false
  exact ((input.comp select).comp unaryListLength).congr _ (fun x => by simp [List.length_take])

private theorem repeatedLength (x y : Str) :
    (x.flatMap fun _ => y).length = x.length * y.length := by
  induction x with
  | nil => simp
  | cons a x ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- Multiply two tally counts and emit the product in unary with one terminating zero. -/
noncomputable def unaryTallyMultiply : PolyProgram (encodePair id id) id
    (fun x : Str × Str => encNat (x.1.length * x.2.length)) := by
  let e := encodeList encodeBool
  let prepare := PolyProgram.wordAsList.product PolyProgram.wordAsList
  let step := PolyProgram.fst e encodeBool
  let repeatWord := step.listFlatMapWith false false
  exact ((prepare.comp repeatWord).comp unaryListLength).congr _ (fun x => by
    change encNat ((x.2.flatMap fun _ => x.1).length) = _
    rw [repeatedLength, Nat.mul_comm])


end PPSLattice.DynamicClockNative

open QAlgorithms.Complexity OAI.MetricKMedian.Binary
set_option autoImplicit false

namespace PPSLattice.DynamicClockNative

private noncomputable def padTwo : PolyProgram id id (fun w : Str => w ++ [true, true]) :=
  ((PolyProgram.identity id).fanout (PolyProgram.constant id id [true, true])).comp PolyProgram.append

/-- Given a fixed exponent, compute the corresponding unary power of the padded input length. -/
noncomputable def tallyPower : (c : ℕ) → PolyProgram id id
    (fun w : Str => List.replicate ((w.length + 2) ^ c) true)
  | 0 => PolyProgram.constant id id [true]
  | c + 1 =>
    ((((tallyPower c).fanout padTwo).comp unaryTallyMultiply).comp unaryTally).congr _ (fun w => by
      simp [Function.comp_def, encNat, pow_succ])


end PPSLattice.DynamicClockNative

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice
namespace PackedCircuit

abbrev CircData := List (ℕ × ℕ) × List ℕ

private def data (C : RestrictedDec.Circuit) : CircData := (C.gates, C.outs)

private abbrev CircuitInput := ℕ × CircData × CircData

noncomputable def fieldProgram (i : ℕ) :
    PolyProgram id id (fun s : Str => (BeyondDS.untup s).getD i []) :=
  ((BeyondDS.untupPolyProgram.fanout (PolyProgram.constant id Nat.bits i)).comp
    (PolyProgram.listGetD id [])).congr _ (fun w => by simp [List.getD_eq_getElem?_getD])

private noncomputable def decNatWord : PolyProgram id Nat.bits BeyondDS.decNat :=
  (PolyProgram.wordAsList.comp BeyondDS.decNatPolyProgram).congr _ (fun _ => rfl)

noncomputable def decBinWord : PolyProgram id Nat.bits decBin :=
  (PolyProgram.wordAsList.comp decBinPolyProgram).congr _ (fun _ => rfl)

noncomputable def readWire (i : ℕ) :
    PolyProgram id Nat.bits (fun w : Str => BeyondDS.decNat ((BeyondDS.untup w).getD i [])) :=
  (fieldProgram i).comp decNatWord

/-- The Figure 1 circuit input length can be produced as a binary natural number. -/
noncomputable def figInputLenProgram : PolyProgram id Nat.bits figInputLen := by
  let n := readWire 2
  let logq := (fieldProgram 3).comp decBinWord |>.comp poly_clog_two.program
  let prod := (n.fanout logq).comp PolyProgram.natMul
  exact ((n.fanout prod).comp PolyProgram.natMul |>.fanout logq |>.comp PolyProgram.natMul).congr _
    (fun _ => rfl)


end PackedCircuit
end PPSLattice

open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice
namespace PackedCircuit

private theorem untupAux_length_bound (cur w field : Str) (hm : field ∈ BeyondDS.untupAux cur w) :
    field.length ≤ cur.length + w.length := by
  match w with
  | [] => simp [BeyondDS.untupAux] at hm
  | [_] => simp [BeyondDS.untupAux] at hm
  | a :: b :: bits =>
    simp only [List.length_cons]
    cases a <;> cases b
    · have h := untupAux_length_bound (false :: cur) bits field (by simpa [BeyondDS.untupAux] using hm)
      simp only [List.length_cons] at h
      omega
    · have hh : field = cur.reverse ∨ field ∈ BeyondDS.untupAux [] bits := by
        simpa [BeyondDS.untupAux] using hm
      rcases hh with rfl | ht
      · simp
      · have h := untupAux_length_bound [] bits field ht
        simp only [List.length_nil, Nat.zero_add] at h
        omega
    · have h := untupAux_length_bound cur bits field (by simpa [BeyondDS.untupAux] using hm)
      omega
    · have h := untupAux_length_bound (true :: cur) bits field (by simpa [BeyondDS.untupAux] using hm)
      simp only [List.length_cons] at h
      omega
termination_by w.length

theorem field_length_bound (w : Str) (j : ℕ) :
    ((BeyondDS.untup w).getD j []).length ≤ w.length := by
  by_cases hj : j < (BeyondDS.untup w).length
  · rw [List.getD_eq_getElem _ _ hj]
    simpa using untupAux_length_bound [] w _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hj)]
    simp

private theorem untupAux_count_bound (cur w : Str) :
    (BeyondDS.untupAux cur w).length ≤ w.length := by
  match w with
  | [] => rfl
  | [_] => simp [BeyondDS.untupAux]
  | a :: b :: bits =>
    cases a <;> cases b
    · have h := untupAux_count_bound (false :: cur) bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound [] bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound cur bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
    · have h := untupAux_count_bound (true :: cur) bits
      simp [BeyondDS.untupAux, List.length_cons]
      omega
termination_by w.length

theorem decNat_bound (w : Str) : BeyondDS.decNat w ≤ w.length := by
  unfold BeyondDS.decNat
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [ih]

theorem decBin_lt (w : Str) : decBin w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have h : decBin (b :: w) = 2 * decBin w + b.toNat := by cases b <;> rfl
    cases b <;> simp only [h, Bool.toNat_false, Bool.toNat_true, List.length_cons, pow_succ'] <;> omega

theorem figInputLen_bound (w : Str) : figInputLen w ≤ w.length ^ 4 := by
  let fields := BeyondDS.untup w
  let n := BeyondDS.decNat (fields.getD 2 [])
  let l := Nat.clog 2 (decBin (fields.getD 3 []))
  have hn : n ≤ w.length := (decNat_bound _).trans (field_length_bound _ _)
  have hl : l ≤ w.length := by
    apply le_trans _ (field_length_bound w 3)
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr (decBin_lt _).le
  calc
    figInputLen w = n * (n * l) * l := rfl
    _ ≤ w.length * (w.length * w.length) * w.length :=
      Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.mul_le_mul hn hl)) hl
    _ = w.length ^ 4 := by ring


end PackedCircuit
end PPSLattice

open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice

/-- The tuple which supplies a size function with the four public parameters. -/
def figParameterCode (lam N n q : ℕ) : Str :=
  BeyondDS.tup [encNat lam, encBin N, encNat n, encBin q]

private theorem decBin_lt_two_pow_length (w : Str) : decBin w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    change Nat.bit b (decBin w) < 2^(w.length + 1)
    rw [pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

private theorem clog_le_encBin_length (x : ℕ) : Nat.clog 2 x ≤ (encBin x).length := by
  apply Nat.clog_le_of_le_pow
  simpa only [decBin_encBin_checked] using (decBin_lt_two_pow_length (encBin x)).le

private theorem encBin_length_le_of_lt_pow (x width : ℕ) (h : x < 2 ^ width) :
    (encBin x).length ≤ width := by
  induction x using Nat.binaryRec' generalizing width with
  | zero => simp [encBin]
  | bit b x hb ih =>
    cases width with
    | zero =>
      have hz : x = 0 := by
        rw [Nat.bit_val] at h
        omega
      have he : b = true := hb hz
      subst x
      subst b
      norm_num [Nat.bit] at h
    | succ width =>
      have hx : x < 2 ^ width := by
        rw [Nat.bit_val, pow_succ] at h
        omega
      have hlen := ih width hx
      change (Nat.bit b x).bits.length ≤ _
      rw [Nat.bits_append_bit x b hb, List.length_cons]
      exact Nat.succ_le_succ hlen

private theorem sum_map_le {α : Type} (xs : List α) (f : α → ℕ) (m : ℕ)
    (h : ∀ x ∈ xs, f x ≤ m) : (xs.map f).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := h x (by simp)
    have ht := ih fun y hy => h y (by simp [hy])
    omega

private theorem encVec_length (q k : ℕ) (v : Fin k → ZMod q) :
    (encVec q v).length = k * Nat.clog 2 q := by
  simp [encVec, List.length_flatten, List.map_ofFn, Function.comp_def, AvoidPlast.fixedBits]

private theorem encMat_length (q a b : ℕ) (M : Matrix (Fin a) (Fin b) (ZMod q)) :
    (encMat q M).length = a * b * Nat.clog 2 q := by
  simp [encMat, List.length_flatten, List.map_ofFn, Function.comp_def, encVec_length, Nat.mul_assoc]

/-- A polynomial in just the encoded public parameters bounds the full hardwired description,
uniformly over every valid set of Figure 1 data and encoding coins. -/
theorem figCode_length_le_parameter_pow (lam N n q : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * (n * Nat.clog 2 q))) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * (n * Nat.clog 2 q)) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) (hi : i ∈ Finset.Icc 1 N) (hmu : mu.length = lam)
    (hr : r.length = Nat.clog 2 N * (n * Nat.clog 2 q) + n * lam + lam)
    (hc : ∀ z ∈ r, z < 2 ^ (Nat.clog 2 q + lam) / q) :
    (figCode lam N n q A s e P et tg i mu r).length ≤
      ((figParameterCode lam N n q).length + 2) ^ 20 := by
  let B := (figParameterCode lam N n q).length + 2
  let M := B ^ 5
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hLengths :
      lam + n + (encBin N).length + (encBin q).length + 2 ≤ B := by
    simp only [B, figParameterCode, BeyondDS.tup_length_eq, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, encNat,
      List.length_append, List.length_replicate]
    omega
  have hn : n ≤ B := by omega
  have hlam : lam ≤ B := by omega
  have hlogN : Nat.clog 2 N ≤ B := (clog_le_encBin_length N).trans (by omega)
  have hlogq : Nat.clog 2 q ≤ B := (clog_le_encBin_length q).trans (by omega)
  have hPower (k : ℕ) (hk : k ≤ 5) : B ^ k ≤ M :=
    Nat.pow_le_pow_right (by omega) hk
  have hBM : B ≤ M := by simpa using hPower 1 (by decide)
  have hM : 1 ≤ M := by omega
  have hEncI : (encBin i).length ≤ B := by
    have hN : N ≤ 2 ^ (Nat.clog 2 N) := Nat.le_pow_clog (by decide) _
    have hiN := (Finset.mem_Icc.mp hi).2
    have hpow : 2 ^ (Nat.clog 2 N) < 2 ^ (Nat.clog 2 N + 1) := by
      rw [pow_succ]
      have : 0 < 2 ^ (Nat.clog 2 N) := Nat.two_pow_pos _
      omega
    exact (encBin_length_le_of_lt_pow i _ ((hiN.trans hN).trans_lt hpow)).trans
      (by have := clog_le_encBin_length N; omega)
  have hA : n * (Nat.clog 2 N * (n * Nat.clog 2 q)) * Nat.clog 2 q ≤ M := by
    calc
      _ ≤ B * (B * (B * B)) * B := by gcongr
      _ = M := by dsimp [M]; ring
  have he : Nat.clog 2 N * (n * Nat.clog 2 q) * Nat.clog 2 q ≤ M := by
    calc
      _ ≤ B * (B * B) * B := by gcongr
      _ = B ^ 4 := by ring
      _ ≤ M := hPower 4 (by decide)
  have hP : n * lam * Nat.clog 2 q ≤ M := by
    calc
      _ ≤ B * B * B := by gcongr
      _ = B ^ 3 := by ring
      _ ≤ M := hPower 3 (by decide)
  have hVec (k : ℕ) (hk : k ≤ B) : k * Nat.clog 2 q ≤ M := by
    calc
      _ ≤ B * B := Nat.mul_le_mul hk hlogq
      _ = B ^ 2 := by ring
      _ ≤ M := hPower 2 (by decide)
  have hCount : r.length ≤ 3 * M := by
    have h1 : Nat.clog 2 N * (n * Nat.clog 2 q) ≤ M := by
      calc
        _ ≤ B * (B * B) := by gcongr
        _ = B ^ 3 := by ring
        _ ≤ M := hPower 3 (by decide)
    have h2 : n * lam ≤ M := by
      calc
        _ ≤ B * B := Nat.mul_le_mul hn hlam
        _ = B ^ 2 := by ring
        _ ≤ M := hPower 2 (by decide)
    rw [hr]
    omega
  have hCoinLengths : ∀ z ∈ r, (encBin z).length ≤ 2 * M := by
    intro z hz
    have hdiv := hc z hz
    have hzpow := hdiv.trans_le (Nat.div_le_self _ q)
    exact (encBin_length_le_of_lt_pow z _ hzpow).trans (by omega)
  have hCoins : (BeyondDS.tup (r.map encBin)).length ≤ 18 * (M * M) := by
    rw [BeyondDS.tup_length_eq, List.length_map, List.map_map]
    have hs := sum_map_le r (List.length ∘ encBin) (2 * M) hCoinLengths
    have hr' : r.length ≤ 3 * (M * M) := hCount.trans (by
      have hMM : M ≤ M * M := by simpa using Nat.mul_le_mul_left M hM
      omega)
    have hmul := Nat.mul_le_mul_right (2 * M) hCount
    have hmul' : (List.map (List.length ∘ encBin) r).sum ≤ 6 * (M * M) := by
      calc
        _ ≤ r.length * (2 * M) := hs
        _ ≤ (3 * M) * (2 * M) := hmul
        _ = 6 * (M * M) := by ring
    omega
  have hSmall : (figCode lam N n q A s e P et tg i mu r).length ≤ 86 * (M * M) := by
    have hsn := hVec n hn
    have hsl := hVec lam hlam
    have hMM : M ≤ M * M := by simpa using Nat.mul_le_mul_left M hM
    have hMM1 : 1 ≤ M * M := hM.trans hMM
    simp only [figCode, BeyondDS.tup_length_eq, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, encNat, List.length_append,
      List.length_replicate, hmu, encVec_length, encMat_length]
    rw [BeyondDS.tup_length_eq] at hCoins
    omega
  have hConst : 86 ≤ B ^ 10 := (by decide : 86 ≤ 2 ^ 10).trans (Nat.pow_le_pow_left hB 10)
  calc
    _ ≤ 86 * (M * M) := hSmall
    _ ≤ (B ^ 10) * (M * M) := Nat.mul_le_mul_right _ hConst
    _ = B ^ 20 := by dsimp [M]; ring

end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice

/-- The fixed-width `(d,h)` serialization inferred from the hardwired Figure 1 code. -/
def figDynamicWidth (w : Str) : ℕ :=
  let fs := BeyondDS.untup w
  let lam := BeyondDS.decNat (fs.getD 0 [])
  let lq := Nat.clog 2 (decBin (fs.getD 3 []))
  lam * (lq + lam) + lam

noncomputable def figDynamicWidthProgram : PolyProgram id Nat.bits figDynamicWidth := by
  let lam := PackedCircuit.readWire 0
  let lq := (PackedCircuit.fieldProgram 3).comp PackedCircuit.decBinWord |>.comp poly_clog_two.program
  let width := (lq.fanout lam).comp PolyProgram.natAdd
  let d := (lam.fanout width).comp PolyProgram.natMul
  exact ((d.fanout lam).comp PolyProgram.natAdd).congr _ (fun _ => rfl)

private theorem figDynamicWidth_bound (w : Str) : figDynamicWidth w ≤ (w.length + 2) ^ 4 := by
  let fs := BeyondDS.untup w
  let lam := BeyondDS.decNat (fs.getD 0 [])
  let lq := Nat.clog 2 (decBin (fs.getD 3 []))
  have hlam : lam ≤ w.length := (PackedCircuit.decNat_bound _).trans (PackedCircuit.field_length_bound w 0)
  have hq : lq ≤ w.length := by
    apply le_trans _ (PackedCircuit.field_length_bound w 3)
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr (PackedCircuit.decBin_lt _).le
  calc
    figDynamicWidth w = lam * (lq + lam) + lam := rfl
    _ ≤ w.length * (w.length + w.length) + w.length :=
      Nat.add_le_add (Nat.mul_le_mul hlam (Nat.add_le_add hq hlam)) hlam
    _ ≤ w.length ^ 4 + 8*w.length^3 + 24*w.length^2 + 32*w.length + 16 := by nlinarith
    _ = (w.length + 2) ^ 4 := by ring

private theorem poly_tally_4 {f : Str → ℕ} (P : PolyProgram id Nat.bits f)
    (h : ∀ w, f w ≤ (w.length + 2) ^ 4) : Poly (fun w => List.replicate (f w) true) := by
  let render := ((DynamicClockNative.tallyPower 4).fanout P).comp DynamicClockNative.boundedUnary |>.comp DynamicClockNative.unaryTally
  have final : PolyProgram id id (fun w => List.replicate (f w) true) := render.congr _ (fun w => by
    simp [Function.comp_def, encNat, Nat.min_eq_left (h w)])
  exact ⟨(BooleanLists.unpackProgram.comp final |>.comp BooleanLists.packProgram).congr _ (fun _ => rfl)⟩

theorem poly_figLiveClock : Poly (fun w : Str => List.replicate (figInputLen w) true) :=
  poly_tally_4 PackedCircuit.figInputLenProgram (fun w => (PackedCircuit.figInputLen_bound w).trans
    (Nat.pow_le_pow_left (by omega) _))

theorem poly_figDynamicOutputClock : Poly (fun w : Str => List.replicate (figDynamicWidth w) true) :=
  poly_tally_4 figDynamicWidthProgram figDynamicWidth_bound

theorem poly_selfDelim_physical : Poly BeyondDS.selfDelim := by
  let pack := (((PolyProgram.identity (id : Str → Str)).fanout
    (PolyProgram.constant id (encodeList id) [])).comp (PolyProgram.listCons id)).comp BeyondDS.tupPolyProgram
  refine ⟨((BooleanLists.unpackProgram.comp pack).comp BooleanLists.packProgram).congr _ ?_⟩
  intro w
  simp [Function.comp_def, BeyondDS.tup]

private theorem length_encElems (q lam base : ℕ) (r : List ℕ) (xs : List (ZMod q)) :
    (encElems q lam base r xs).length = xs.length * (Nat.clog 2 q + lam) := by
  have generic {α : Type} (xs : List α) (f : ℕ → α → Str) (n : ℕ) (hf : ∀ i a, (f i a).length = n) :
      (xs.mapIdx f).flatten.length = xs.length * n := by
    induction xs generalizing f with
    | nil => simp
    | cons x xs ih =>
      rw [List.mapIdx_cons, List.flatten_cons, List.length_append, hf, ih _ (fun i a => hf _ _),
        List.length_cons, Nat.succ_mul, Nat.add_comm]
  unfold encElems
  exact generic _ _ _ (fun _ _ => by simp [AvoidPlast.fixedBits])

theorem figDynamicOut_length (q n m N lam : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * m)) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) (b : Str) :
    (figDynamicOut q n m N lam A s e P et tg i mu r b).length = lam * (Nat.clog 2 q + lam) + lam := by
  simp [figDynamicOut, length_encElems]

theorem figDynamicWidth_figCode (lam N n q m : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * m)) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) :
    figDynamicWidth (figCode lam N n q A s e P et tg i mu r) = lam * (Nat.clog 2 q + lam) + lam := by
  simp [figDynamicWidth, figCode]


end PPSLattice

namespace PPSLattice

private theorem figInputLen_figCode (lam N n q m : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * m)) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) :
    figInputLen (figCode lam N n q A s e P et tg i mu r) =
      n * (n * Nat.clog 2 q) * Nat.clog 2 q := by
  simp [figInputLen, figCode]

end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PPSLattice

private structure SizedDynamicInput where
  lam : ℕ
  N : ℕ
  n : ℕ
  q : ℕ
  code : Str
  length_le : code.length ≤ ((figParameterCode lam N n q).length + 2) ^ 20

private theorem gates_le_code_length (C : RestrictedDec.Circuit) : circSize C ≤ C.code.length := by
  simp only [circSize, RestrictedDec.Circuit.code, BeyondDS.tup_length_eq, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, List.length_map]
  omega

/-- A native polynomial-time exact evaluator for the dynamic output gives the full Figure 1
part-compiler contract, with a uniform size bound depending only on its public parameters. -/
theorem fig_dynamic_part_compiler_of_native (F : Str → Str) (P : PolyProgram id id F)
    (hEval : ∀ (lam N n q : ℕ), q.Prime →
      ∀ (A : Matrix (Fin n) (Fin (Nat.clog 2 N * (n * Nat.clog 2 q))) (ZMod q))
        (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * (n * Nat.clog 2 q)) → ZMod q)
        (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q) (i : ℕ)
        (mu : Str) (r : List ℕ),
        i ∈ Finset.Icc 1 N → mu.length = lam →
        r.length = Nat.clog 2 N * (n * Nat.clog 2 q) + n * lam + lam →
        (∀ x ∈ r, x < 2 ^ (Nat.clog 2 q + lam) / q) →
        ∀ b : Str, b.length = n * (n * Nat.clog 2 q) * Nat.clog 2 q →
          F (BeyondDS.selfDelim (figCode lam N n q A s e P et tg i mu r) ++ b) =
            figDynamicOut q n (n * Nat.clog 2 q) N lam A s e P et tg i mu r b) :
    ∃ (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ),
      FigPartCompilerValid figDynamicOut K sC := by
  obtain ⟨K, hK, _, hCore⟩ := uniform_hardwired_compiler F _ _ _ P
    poly_selfDelim_physical poly_figLiveClock poly_figDynamicOutputClock
  let base (x : SizedDynamicInput) := (figParameterCode x.lam x.N x.n x.q).length + 2
  have hMachine : PolyTimeOn (fun x : SizedDynamicInput => x.code) (fun x => (K x.code).code) :=
    ⟨_, hK, fun _ => rfl⟩
  obtain ⟨c, hc⟩ := hMachine.outputLength_le_pow_of_inputLength_le_pow base 20
    (fun _ => by dsimp [base]; omega) (fun x => x.length_le)
  let sC (lam N n q : ℕ) := ((figParameterCode lam N n q).length + 2) ^ c
  refine ⟨K, sC, ⟨_, hK, fun _ => rfl⟩, ?_, ?_⟩
  · exact ⟨_, polyTimeComputable_encNat_padded_length_pow c, fun _ => rfl⟩
  · intro lam N n q hq A s e P et tg i mu r hi hmu hr hcoins
    let w := figCode lam N n q A s e P et tg i mu r
    let data : SizedDynamicInput := ⟨lam, N, n, q, w,
      figCode_length_le_parameter_pow lam N n q A s e P et tg i mu r hi hmu hr hcoins⟩
    refine ⟨(gates_le_code_length _).trans (hc data), ?_⟩
    intro b hb
    have heq := hEval lam N n q hq A s e P et tg i mu r hi hmu hr hcoins b hb
    have hb' : b.length = (List.replicate (figInputLen w) true).length := by
      simp only [List.length_replicate]
      rw [figInputLen_figCode]
      exact hb
    have ho' : (F (BeyondDS.selfDelim w ++ b)).length = (List.replicate (figDynamicWidth w) true).length := by
      rw [heq, List.length_replicate, figDynamicWidth_figCode, figDynamicOut_length]
    exact ((hCore w).2 b hb' ho').trans heq


end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice

/-- Read the self-delimited hardwired field and leave the remaining bits unchanged. -/
def splitFigureInput : Str → Str × Str
  | a :: b :: rest =>
    if a = b then
      let p := splitFigureInput rest
      (b :: p.1, p.2)
    else if b then ([], rest)
    else splitFigureInput rest
  | _ => ([], [])

theorem splitFigureInput_selfDelim (w b : Str) :
    splitFigureInput (BeyondDS.selfDelim w ++ b) = (w, b) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change splitFigureInput (a :: a :: (BeyondDS.selfDelim w ++ b)) = _
    cases a <;> simp [splitFigureInput, ih]

private def splitNative : Transducer where
  Q := Option (Option Bool)
  initial := some none
  next state bit := match state with
    | none => (none, [true, bit, false])
    | some none => (some (some bit), [])
    | some (some a) =>
      if a = bit then (some none, [true, true, true, bit, true, false])
      else if bit then (none, [false])
      else (some none, [])
  finish state := if state.isSome then [false] else []

private theorem splitNative_tail (bits : Str) :
    splitNative.run none bits = encodeList encodeBool bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    change [true,b,false] ++ splitNative.run none bits = _
    rw [ih]
    rfl

private theorem splitNative_prefix (bits : Str) :
    splitNative.run (some none) bits =
      encodePair (encodeList encodeBool) (encodeList encodeBool) (splitFigureInput bits) := by
  match bits with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    cases a <;> cases b
    · change [true,true,true,false,true,false] ++ splitNative.run (some none) rest = _
      rw [splitNative_prefix rest]
      rfl
    · change false :: splitNative.run none rest = _
      rw [splitNative_tail]
      rfl
    · change splitNative.run (some none) rest = _
      exact splitNative_prefix rest
    · change [true,true,true,true,true,false] ++ splitNative.run (some none) rest = _
      rw [splitNative_prefix rest]
      rfl
termination_by bits.length

/-- The prefix splitter is a polynomial-time native program, including on malformed input. -/
theorem poly_splitFigureInput : Poly splitFigureInput := by
  let program : PolyProgram id (encodePair (encodeList encodeBool) (encodeList encodeBool))
      splitFigureInput :=
    splitNative.program.of_word splitNative_prefix
  exact ⟨BooleanLists.unpackProgram.comp program⟩

end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace PPSLattice
namespace NativeSuffix

/-- The native input contains the two public naturals, unary dimension clocks, the
hardwired data fields, and the unframed live input. -/
abbrev Input := (ℕ × ℕ × Str × Str × Str) × (Str × Str × Str × Str × Str × List ℕ × Str)

abbrev modulus (a : Input) : ℕ := a.1.1
abbrev indices (a : Input) : ℕ := a.1.2.1
abbrev rows (a : Input) : Str := a.1.2.2.1
abbrev cols (a : Input) : Str := a.1.2.2.2.1
abbrev outputs (a : Input) : Str := a.1.2.2.2.2
abbrev secrets (a : Input) : Str := a.2.1
abbrev publicMatrix (a : Input) : Str := a.2.2.1
abbrev noises (a : Input) : Str := a.2.2.2.1
abbrev tags (a : Input) : Str := a.2.2.2.2.1
abbrev message (a : Input) : Str := a.2.2.2.2.2.1
abbrev coins (a : Input) : List ℕ := a.2.2.2.2.2.2.1
abbrev bits (a : Input) : Str := a.2.2.2.2.2.2.2

private def wordAt (x : Str × ℕ × ℕ) : ℕ :=
  decBin ((x.1.drop (x.2.2 * x.2.1)).take x.2.1)

@[fun_prop] private theorem poly_wordAt : Poly wordAt := by
  unfold wordAt
  apply Poly.comp (f := decBin) poly_decBin
  apply Poly.comp (f := fun p : Str × ℕ => p.1.take p.2)
    (g := fun x : Str × ℕ × ℕ => (x.1.drop (x.2.2 * x.2.1), x.2.1)) poly_take
  apply Poly.pair _ (by fun_prop)
  apply Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2)
    (g := fun x : Str × ℕ × ℕ => (x.1, x.2.2 * x.2.1)) poly_drop
  fun_prop

private def bitToNat (b : Bool) : ℕ := if b then 1 else 0

@[fun_prop] private theorem poly_bitToNat : Poly bitToNat := by
  exact Poly.ite Poly.identity (Automatic.Poly.const (1 : ℕ)) (Automatic.Poly.const (0 : ℕ))

private def qWidth (a : Input) : ℕ := Nat.clog 2 (modulus a)

@[fun_prop] private theorem poly_qWidth : Poly qWidth := by
  unfold qWidth modulus
  fun_prop

private def matrixEntry (x : Input × ℕ × ℕ) : ℕ :=
  wordAt (publicMatrix x.1, qWidth x.1, x.2.1 * (outputs x.1).length + x.2.2)

@[fun_prop] private theorem poly_matrixEntry : Poly matrixEntry := by
  unfold matrixEntry publicMatrix outputs
  fun_prop

private def inputEntry (x : Input × ℕ × ℕ) : ℕ :=
  wordAt (bits x.1, qWidth x.1, x.2.1 * (cols x.1).length + x.2.2) % modulus x.1

@[fun_prop] private theorem poly_inputEntry : Poly inputEntry := by
  unfold inputEntry bits cols modulus
  fun_prop

private def inverseEntry (x : Input × ℕ × ℕ) : ℕ :=
  bitToNat ((matrixEntry (x.1, x.2.1 / qWidth x.1, x.2.2)).testBit (x.2.1 % qWidth x.1))

@[fun_prop] private theorem poly_inverseEntry : Poly inverseEntry := by
  unfold inverseEntry
  fun_prop

attribute [local fun_prop] poly_modularDot poly_mod_sub poly_mod_add

private def rowInput (x : (Input × ℕ × ℕ) × ℕ) : ℕ × ℕ :=
  (inputEntry (x.1.1, x.1.2.1, x.2), inverseEntry (x.1.1, x.2, x.1.2.2))

@[fun_prop] private theorem poly_rowInput : Poly rowInput := by
  unfold rowInput
  fun_prop

private def rowProduct (x : Input × ℕ × ℕ) : ℕ :=
  modularDot (modulus x.1, (List.range (cols x.1).length).map fun u => rowInput (x, u))

@[fun_prop] private theorem poly_rowProduct : Poly rowProduct := by
  have harg : Poly (fun x : Input × ℕ × ℕ => List.range (cols x.1).length) :=
    Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by unfold cols; fun_prop)
  unfold rowProduct
  apply Poly.comp poly_modularDot
  exact Poly.pair (by unfold modulus; fun_prop) (Poly.list_map poly_rowInput harg)

private def dynamicPair (x : (Input × ℕ) × ℕ) : ℕ × ℕ :=
  (wordAt (secrets x.1.1, qWidth x.1.1, x.2), rowProduct (x.1.1, x.2, x.1.2))

@[fun_prop] private theorem poly_dynamicPair : Poly dynamicPair := by
  unfold dynamicPair secrets
  fun_prop

private def staticPair (x : (Input × ℕ) × ℕ) : ℕ × ℕ :=
  (wordAt (secrets x.1.1, qWidth x.1.1, x.2), matrixEntry (x.1.1, x.2, x.1.2))

@[fun_prop] private theorem poly_staticPair : Poly staticPair := by
  unfold staticPair secrets
  fun_prop

private def dynamicDot (x : Input × ℕ) : ℕ :=
  modularDot (modulus x.1, (List.range (rows x.1).length).map fun t => dynamicPair (x,t))

private def staticDot (x : Input × ℕ) : ℕ :=
  modularDot (modulus x.1, (List.range (rows x.1).length).map fun t => staticPair (x,t))

private theorem poly_rowIndices : Poly (fun x : Input × ℕ => List.range (rows x.1).length) :=
  Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by unfold rows; fun_prop)

@[fun_prop] private theorem poly_dynamicDot : Poly dynamicDot := by
  unfold dynamicDot
  exact Poly.comp poly_modularDot
    (Poly.pair (by unfold modulus; fun_prop) (Poly.list_map poly_dynamicPair poly_rowIndices))

@[fun_prop] private theorem poly_staticDot : Poly staticDot := by
  unfold staticDot
  exact Poly.comp poly_modularDot
    (Poly.pair (by unfold modulus; fun_prop) (Poly.list_map poly_staticPair poly_rowIndices))

private def difference (x : Input × ℕ) : ℕ :=
  (dynamicDot x + modulus x.1 - staticDot x) % modulus x.1

@[fun_prop] private theorem poly_difference : Poly difference := by
  unfold difference
  exact Poly.comp poly_mod_sub (Poly.pair (by fun_prop)
    (Poly.pair poly_dynamicDot poly_staticDot))

private def dValue (x : Input × ℕ) : ℕ :=
  let q := modulus x.1
  let w := qWidth x.1
  ((difference x + wordAt (noises x.1, w, x.2)) % q + wordAt (tags x.1, w, x.2)) % q

@[fun_prop] private theorem poly_dValue : Poly dValue := by
  unfold dValue modulus noises tags
  fun_prop

private def coinIndex (x : Input × ℕ) : ℕ :=
  Nat.clog 2 (indices x.1) * (cols x.1).length +
    (rows x.1).length * (outputs x.1).length + x.2

@[fun_prop] private theorem poly_coinIndex : Poly coinIndex := by
  unfold coinIndex indices cols rows outputs
  fun_prop

private def dBits (x : Input × ℕ) : Str :=
  boundedFixedBits (tags x.1 ++ outputs x.1 ++ cols x.1 ++ rows x.1 ++
    publicMatrix x.1 ++ secrets x.1 ++ noises x.1 ++ message x.1)
    (qWidth x.1 + (outputs x.1).length)
    (dValue x + modulus x.1 * (coins x.1).getD (coinIndex x) 0)

@[fun_prop] private theorem poly_dBits : Poly dBits := by
  unfold dBits tags outputs cols rows publicMatrix secrets noises message modulus coins
  fun_prop

private def hBit (x : Input × ℕ) : Bool :=
  let q := modulus x.1
  let tag := wordAt (tags x.1, qWidth x.1, x.2)
  xor (decide ((4 * tag + q) / (2 * q) % 2 = 1)) ((message x.1).getD x.2 false)

@[fun_prop] private theorem poly_hBit : Poly hBit := by
  unfold hBit modulus tags message
  let f (x : Bool × Bool) := if x.1 then !x.2 else x.2
  have hf : Poly f := Poly.ite Poly.fst (Poly.comp Poly.bool_not Poly.snd) Poly.snd
  have hx : Poly (fun p : Bool × Bool => xor p.1 p.2) :=
    ⟨hf.program.congr _ (fun ⟨l,r⟩ => by cases l <;> cases r <;> rfl)⟩
  exact Poly.comp (f := fun p : Bool × Bool => xor p.1 p.2)
    (g := fun x : Input × ℕ =>
      (decide ((4 * wordAt (tags x.1, qWidth x.1, x.2) + modulus x.1) /
        (2 * modulus x.1) % 2 = 1), (message x.1).getD x.2 false))
    hx (by unfold tags modulus message; fun_prop)

/-- The native computation of the encoded dynamic suffix. -/
def suffix (a : Input) : Str :=
  let js := List.range (outputs a).length
  (js.flatMap fun j => dBits (a,j)) ++ (js.map fun j => hBit (a,j))

private theorem poly_outputIndices : Poly (fun a : Input => List.range (outputs a).length) :=
  Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by unfold outputs; fun_prop)

@[fun_prop] theorem poly_suffix : Poly suffix := by
  unfold suffix
  refine Poly.comp Poly.list_append (Poly.pair ?_ ?_)
  · exact Poly.list_flatMap poly_dBits poly_outputIndices
  · exact Poly.list_map poly_hBit poly_outputIndices

/-- Native representation of valid typed input data. -/
def canonical (q N n m lam : ℕ) (s : Fin n → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (mu : Str) (r : List ℕ) (b : Str) : Input :=
  ((q, N, List.replicate n false, List.replicate m false, List.replicate lam false),
    (encVec q s, encMat q P, encVec q et, encVec q tg, mu, r, b))

private theorem wordAt_vector {q n : ℕ} [NeZero q] (v : Fin n → ZMod q) (i : Fin n) :
    wordAt (encVec q v, Nat.clog 2 q, i.val) = (v i).val := by
  change decBin (List.take (Nat.clog 2 q) (List.drop (i.val * Nat.clog 2 q)
    (List.ofFn fun j => AvoidPlast.fixedBits (Nat.clog 2 q) (v j).val).flatten)) = _
  rw [take_drop_ofFn_blocks _ _ (by intro j; simp [AvoidPlast.fixedBits])]
  exact decBin_fixedBits_of_lt _ _
    ((ZMod.val_lt (v i)).trans_le (Nat.le_pow_clog (by decide) _))

private theorem matrix_eq_vector {q n lam : ℕ}
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) :
    encMat q P =
      encVec q (fun t : Fin (n*lam) => P (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  unfold encMat encVec
  conv_rhs =>
    arg 1
    rw [List.ofFn_mul]
  rw [List.flatten_flatten]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have hj : (⟨i.val * lam + j.val, by
      calc
        i.val * lam + j.val < (i.val + 1) * lam := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ n*lam := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (n*lam)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * lam + j.val = j.val + lam * i.val
    ac_rfl
  simp [hj]

private theorem wordAt_matrix {q n lam : ℕ} [NeZero q]
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (i : Fin n) (j : Fin lam) :
    wordAt (encMat q P, Nat.clog 2 q, i.val * lam + j.val) = (P i j).val := by
  rw [matrix_eq_vector]
  have h := wordAt_vector
    (fun t : Fin (n*lam) => P (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
    (finProdFinEquiv (i,j))
  rw [Equiv.symm_apply_apply] at h
  have hindex : ↑(finProdFinEquiv (i,j)) = i.val * lam + j.val := by
    change j.val + lam * i.val = _
    ac_rfl
  rw [hindex] at h
  exact h

private theorem map_range_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem <;> simp

private theorem dot_val {q n : ℕ} [NeZero q] (f g : Fin n → ZMod q) :
    modularDot (q, List.ofFn (fun k => ((f k).val, (g k).val))) =
      (∑ k, f k * g k).val := by
  have hL : List.ofFn (fun k => ((f k).val, (g k).val)) =
      (List.ofFn fun k => (f k, g k)).map (fun z => (z.1.val, z.2.val)) := by
    rw [List.map_ofFn]
    rfl
  rw [hL, modularDot_val]
  congr 1
  let z (p : ZMod q × ZMod q) := p.1 * p.2
  change (List.ofFn fun k => (f k,g k)).foldl (fun x p => x + z p) 0 = _
  rw [← List.foldl_map (f := z), ← List.sum_eq_foldl, List.map_ofFn]
  exact Fin.sum_ofFn _

private theorem inverseEntry_canonical {q N n lam : ℕ} (hq : q.Prime)
    (s : Fin n → ZMod q) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (et tg : Fin lam → ZMod q) (mu : Str) (r : List ℕ) (b : Str)
    (u : Fin (n * Nat.clog 2 q)) (j : Fin lam) :
    inverseEntry (canonical q N n (n * Nat.clog 2 q) lam s P et tg mu r b, u, j) =
      (gadgetInv q n (n * Nat.clog 2 q) P u j).val := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  have hu : u.val < Nat.clog 2 q * n := u.isLt.trans_le (le_of_eq (Nat.mul_comm _ _))
  let row : Fin n := ⟨u.val / Nat.clog 2 q, Nat.div_lt_of_lt_mul hu⟩
  unfold inverseEntry matrixEntry qWidth modulus outputs publicMatrix canonical
  simp only [List.length_replicate]
  rw [show wordAt (encMat q P, Nat.clog 2 q,
      u.val / Nat.clog 2 q * lam + j.val) = (P row j).val from wordAt_matrix P row j]
  simp only [gadgetInv, Matrix.of_apply, hu, ↓reduceDIte]
  dsimp only [row]
  split <;> simp_all [bitToNat, ZMod.val_one]

private theorem rowProduct_canonical {q N n lam : ℕ} (hq : q.Prime)
    (s : Fin n → ZMod q) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (et tg : Fin lam → ZMod q) (mu : Str) (r : List ℕ) (b : Str)
    (t : Fin n) (j : Fin lam) :
    rowProduct (canonical q N n (n * Nat.clog 2 q) lam s P et tg mu r b, t, j) =
      ((decMat q n (n * Nat.clog 2 q) b * gadgetInv q n (n * Nat.clog 2 q) P) t j).val := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let m := n * Nat.clog 2 q
  let a := canonical q N n m lam s P et tg mu r b
  change modularDot (q, (List.range (cols a).length).map fun u => rowInput ((a, t.val, j.val),u)) = _
  have hcols : (cols a).length = m := by simp [cols,a,canonical]
  rw [hcols, map_range_ofFn, Matrix.mul_apply]
  rw [← dot_val (fun u : Fin m => decMat q n m b t u) (fun u => gadgetInv q n m P u j)]
  apply congrArg (fun w => modularDot (q,w))
  apply congrArg List.ofFn
  funext u
  apply Prod.ext
  · unfold rowInput inputEntry qWidth
    simp only [bits, cols, a, canonical, List.length_replicate, modulus,
      decMat, Matrix.of_apply, decVec, ZMod.val_natCast]
    have hindex : ↑(finProdFinEquiv (t,u)) = t.val * m + u.val := by
      change u.val + m * t.val = _
      ac_rfl
    rw [hindex]
    rfl
  · exact inverseEntry_canonical hq s P et tg mu r b u j

private theorem staticDot_canonical {q N n lam : ℕ} [NeZero q]
    (s : Fin n → ZMod q) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (et tg : Fin lam → ZMod q) (mu : Str) (r : List ℕ) (b : Str) (j : Fin lam) :
    staticDot (canonical q N n (n * Nat.clog 2 q) lam s P et tg mu r b,j) =
      (∑ t, s t * P t j).val := by
  let a := canonical q N n (n * Nat.clog 2 q) lam s P et tg mu r b
  change modularDot (q, (List.range (rows a).length).map fun t => staticPair ((a, j.val), t)) = _
  rw [show (rows a).length = n by simp [rows,a,canonical], map_range_ofFn,
    ← dot_val s (fun t => P t j)]
  apply congrArg (fun w => modularDot (q,w))
  apply congrArg List.ofFn
  funext t
  apply Prod.ext
  · exact wordAt_vector s t
  · simpa only [staticPair, matrixEntry, publicMatrix, qWidth, modulus, outputs, a,
      canonical, List.length_replicate] using wordAt_matrix P t j

private theorem dynamicDot_canonical {q N n lam : ℕ} (hq : q.Prime)
    (s : Fin n → ZMod q) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (et tg : Fin lam → ZMod q) (mu : Str) (r : List ℕ) (b : Str) (j : Fin lam) :
    dynamicDot (canonical q N n (n * Nat.clog 2 q) lam s P et tg mu r b,j) =
      (∑ t, s t * ((decMat q n (n * Nat.clog 2 q) b *
        gadgetInv q n (n * Nat.clog 2 q) P) t j)).val := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let a := canonical q N n (n * Nat.clog 2 q) lam s P et tg mu r b
  change modularDot (q, (List.range (rows a).length).map fun t => dynamicPair ((a, j.val), t)) = _
  rw [show (rows a).length = n by simp [rows,a,canonical], map_range_ofFn,
    ← dot_val s (fun t => ((decMat q n (n * Nat.clog 2 q) b *
      gadgetInv q n (n * Nat.clog 2 q) P) t j))]
  apply congrArg (fun w => modularDot (q,w))
  apply congrArg List.ofFn
  funext t
  apply Prod.ext
  · exact wordAt_vector s t
  · exact rowProduct_canonical hq s P et tg mu r b t j

private theorem val_add_mod {q : ℕ} [NeZero q] (x y : ZMod q) :
    (x.val + y.val) % q = (x+y).val := by
  rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private theorem val_sub_mod {q : ℕ} [NeZero q] (x y : ZMod q) :
    (x.val + q - y.val) % q = (x-y).val := by
  have hy := ZMod.val_lt y
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val,
    ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]

private theorem dValue_canonical {q N n lam : ℕ} (hq : q.Prime)
    (s : Fin n → ZMod q) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (et tg : Fin lam → ZMod q) (mu : Str) (r : List ℕ) (b : Str) (j : Fin lam) :
    dValue (canonical q N n (n * Nat.clog 2 q) lam s P et tg mu r b,j) =
      (figD q n (n * Nat.clog 2 q) lam s P et tg b j).val := by
  have : NeZero q := ⟨hq.ne_zero⟩
  unfold dValue difference
  simp only [modulus,qWidth,noises,tags]
  rw [dynamicDot_canonical hq s P et tg mu r b j, staticDot_canonical s P et tg mu r b j]
  simp only [canonical]
  rw [wordAt_vector et j, wordAt_vector tg j, val_sub_mod, val_add_mod, val_add_mod]
  rfl

private theorem dBits_canonical {q N n lam : ℕ} (hq : q.Prime)
    (s : Fin n → ZMod q) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (et tg : Fin lam → ZMod q) (mu : Str) (r : List ℕ) (b : Str) (j : Fin lam) :
    dBits (canonical q N n (n * Nat.clog 2 q) lam s P et tg mu r b,j) =
      AvoidPlast.fixedBits (Nat.clog 2 q + lam)
        ((figD q n (n * Nat.clog 2 q) lam s P et tg b j).val +
          q * r.getD (Nat.clog 2 N * (n * Nat.clog 2 q) + n * lam + j.val) 0) := by
  unfold dBits
  rw [dValue_canonical hq s P et tg mu r b j]
  simp only [tags, outputs, cols, rows, publicMatrix, secrets, noises, message, qWidth,
    modulus, coins, coinIndex, indices, canonical, List.length_replicate]
  apply boundedFixedBits_of_le
  have htag : (encVec q tg).length = lam * Nat.clog 2 q := by
    simp [encVec, List.length_flatten, List.map_ofFn, Function.comp_def, AvoidPlast.fixedBits]
  have hj := j.isLt
  have hle : Nat.clog 2 q ≤ lam * Nat.clog 2 q := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (Nat.clog 2 q) (by omega : 1 ≤ lam)
  simp only [List.length_append, List.length_replicate, htag]
  omega

private theorem hBit_canonical {q N n lam : ℕ} [NeZero q]
    (s : Fin n → ZMod q) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (et tg : Fin lam → ZMod q) (mu : Str) (r : List ℕ) (b : Str) (j : Fin lam) :
    hBit (canonical q N n (n * Nat.clog 2 q) lam s P et tg mu r b,j) =
      xor (round2 (tg j)) (mu.getD j.val false) := by
  unfold hBit round2
  simp only [modulus, tags, message, qWidth, canonical, wordAt_vector tg j]

/-- The native computation agrees with the exact published dynamic part of Figure 1. -/
theorem suffix_canonical {q N n lam : ℕ} (hq : q.Prime)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * (n * Nat.clog 2 q))) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * (n * Nat.clog 2 q)) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) (b : Str) :
    suffix (canonical q N n (n * Nat.clog 2 q) lam s P et tg mu r b) =
      figDynamicOut q n (n * Nat.clog 2 q) N lam A s e P et tg i mu r b := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let a := canonical q N n (n * Nat.clog 2 q) lam s P et tg mu r b
  have hlen : (outputs a).length = lam := by simp [outputs,a,canonical]
  unfold suffix figDynamicOut encElems
  change ((List.range (outputs a).length).map fun j => dBits (a,j)).flatten ++
    ((List.range (outputs a).length).map fun j => hBit (a,j)) = _
  rw [hlen, map_range_ofFn, map_range_ofFn]
  apply congrArg₂ (· ++ ·)
  · apply congrArg List.flatten
    apply List.ext_getElem
    · simp
    · intro j hj _
      have hj' : j < lam := by simpa using hj
      rw [List.getElem_ofFn, List.getElem_mapIdx, List.getElem_ofFn]
      exact dBits_canonical hq s P et tg mu r b ⟨j,hj'⟩
  · apply congrArg List.ofFn
    funext j
    exact hBit_canonical s P et tg mu r b j

end NativeSuffix
end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PPSLattice
namespace NativeSuffix

private def rawToNative (x : Str × Str) : Input :=
  let fields := BeyondDS.untup x.1
  let n := BeyondDS.decNat (fields.getD 2 [])
  let lam := BeyondDS.decNat (fields.getD 0 [])
  let N := decBin (fields.getD 1 [])
  let q := decBin (fields.getD 3 [])
  let m := n * Nat.clog 2 q
  ((q, N, boundedReplicate x.1 n false, boundedReplicate (squareClock x.1) m false,
    boundedReplicate x.1 lam false),
    (fields.getD 5 [], fields.getD 7 [], fields.getD 8 [], fields.getD 9 [],
      fields.getD 11 [], (BeyondDS.untup (fields.getD 12 [])).map decBin, x.2))

private theorem rawToNative_canonical (q N n lam : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * (n * Nat.clog 2 q))) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * (n * Nat.clog 2 q)) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q) (i : ℕ)
    (mu : Str) (r : List ℕ) (b : Str) :
    rawToNative (figCode lam N n q A s e P et tg i mu r, b) =
      canonical q N n (n * Nat.clog 2 q) lam s P et tg mu r b := by
  let w := figCode lam N n q A s e P et tg i mu r
  let fs := BeyondDS.untup w
  have hJ (j : ℕ) := PackedCircuit.field_length_bound w j
  have hN : n ≤ w.length := by
    calc
      n = BeyondDS.decNat (fs.getD 2 []) := by simp [fs, w, figCode]
      _ ≤ (fs.getD 2 []).length := PackedCircuit.decNat_bound _
      _ ≤ _ := hJ 2
  have hLam : lam ≤ w.length := by
    calc
      lam = BeyondDS.decNat (fs.getD 0 []) := by simp [fs, w, figCode]
      _ ≤ (fs.getD 0 []).length := PackedCircuit.decNat_bound _
      _ ≤ _ := hJ 0
  have hQ : Nat.clog 2 q ≤ w.length := by
    calc
      Nat.clog 2 q = Nat.clog 2 (decBin (fs.getD 3 [])) := by simp [fs, w, figCode]
      _ ≤ (fs.getD 3 []).length := (Nat.clog_le_iff_le_pow (by decide)).mpr (PackedCircuit.decBin_lt _).le
      _ ≤ _ := hJ 3
  have hM : n * Nat.clog 2 q ≤ (squareClock w).length := by
    rw [length_squareClock]
    exact Nat.mul_le_mul hN hQ
  have coin_roundtrip : (r.map encBin).map decBin = r := by
    simp [List.map_map, Function.comp_def]
  unfold rawToNative
  simp only [figCode, BeyondDS.untup_tup_checked, List.getD_cons_zero, List.getD_cons_succ,
    decBin_encBin_checked, BeyondDS.decNat_encNat_checked]
  change ((q, N, boundedReplicate w n false, boundedReplicate (squareClock w) (n * Nat.clog 2 q) false,
    boundedReplicate w lam false), (encVec q s, encMat q P, encVec q et, encVec q tg, mu,
      (r.map encBin).map decBin, b)) = _
  rw [boundedReplicate_of_le _ _ _ hN, boundedReplicate_of_le _ _ _ hM,
    boundedReplicate_of_le _ _ _ hLam, coin_roundtrip]
  rfl

@[fun_prop] private theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

@[fun_prop] private theorem poly_rawCoins : Poly (fun w : Str => (BeyondDS.untup w).map decBin) := by
  exact Poly.list_map (Poly.comp poly_decBin Poly.snd) poly_untup

private theorem poly_rawToNative : Poly rawToNative := by
  unfold rawToNative
  dsimp only
  fun_prop

/-- Evaluate the suffix using a self-delimited hardwired code and unframed live input bits. -/
def rawSuffix (w : Str) : Str := suffix (rawToNative (splitFigureInput w))

/-- Exact native arithmetic machine in the raw bit-string interface of the uniform compiler. -/
noncomputable def rawSuffixProgram : PolyProgram id id rawSuffix := by
  have eval : Poly (fun w : Str => suffix (rawToNative (splitFigureInput w))) :=
    Poly.comp (f := suffix) poly_suffix (Poly.comp (f := rawToNative) poly_rawToNative poly_splitFigureInput)
  exact (BooleanLists.packProgram.comp eval.program).comp BooleanLists.unpackProgram

theorem rawSuffix_figure (q N n lam : ℕ) (hq : q.Prime)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * (n * Nat.clog 2 q))) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * (n * Nat.clog 2 q)) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q) (i : ℕ)
    (mu : Str) (r : List ℕ) (b : Str) :
    rawSuffix (BeyondDS.selfDelim (figCode lam N n q A s e P et tg i mu r) ++ b) =
      figDynamicOut q n (n * Nat.clog 2 q) N lam A s e P et tg i mu r b := by
  unfold rawSuffix
  rw [splitFigureInput_selfDelim, rawToNative_canonical]
  exact suffix_canonical hq A s e P et tg i mu r b

end NativeSuffix

/-- The complete dynamic compiler from the native Figure 1 evaluation and uniform circuit compiler. -/
theorem _root_.solution :
    ∃ (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ),
      FigPartCompilerValid figDynamicOut K sC := by
  apply fig_dynamic_part_compiler_of_native NativeSuffix.rawSuffix NativeSuffix.rawSuffixProgram
  intro lam N n q hq A s e P et tg i mu r _ _ _ _ b _
  exact NativeSuffix.rawSuffix_figure q N n lam hq A s e P et tg i mu r b


end PPSLattice

#print axioms solution
