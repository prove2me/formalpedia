-- Prove2me | solution 1 for PPSLattice.FiniteCoins.construction46_garbled_length_poly_positive
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T00:49:42.993359+00:00
-- url     : https://prove2.me/submissions/a550c6b8-00b5-43a9-97dd-d3c00840fd4f

import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_0c.hex_9c.Def_PPSLattice_construction46
import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
open QAlgorithms.Complexity
set_option autoImplicit false

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false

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

end PPSLattice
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

namespace PPSLattice

@[fun_prop] theorem poly_nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem poly_nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩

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

open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace PPSLattice

/-- Positive input and output widths force positive garbling width. Two
zero-gate circuits differing in a projection cannot both garble to []. -/
theorem blindGarb_glen_pos (G : Garb) (hG : G.IsBlindGarb)
    {lam s ell lo : ℕ} (hl : 1 ≤ lam) (hs : 1 ≤ s) (he : 1 ≤ ell) (ho : 1 ≤ lo) :
    1 ≤ G.glen lam s ell lo := by
  obtain ⟨gk,hk⟩ := (G.setup lam s ell).support_nonempty
  let cTrue : RestrictedDec.Circuit := ⟨[],List.replicate lo 0⟩
  let cFalse : RestrictedDec.Circuit := ⟨[],List.replicate lo ell⟩
  let x : Str := List.replicate ell true
  have hx : x.length = ell := List.length_replicate
  have hCT : circSize cTrue ≤ s := Nat.zero_le _
  have hCF : circSize cFalse ≤ s := Nat.zero_le _
  obtain ⟨t,ht⟩ := (G.circGarb gk cTrue).support_nonempty
  obtain ⟨f,hf⟩ := (G.circGarb gk cFalse).support_nonempty
  have hLT := hG.1 lam s ell hl hs he gk hk cTrue hCT t ht
  have hLF := hG.1 lam s ell hl hs he gk hk cFalse hCF f hf
  have hET := hG.2.1 lam s ell hl hs he gk hk cTrue hCT x hx t ht
  have hEF := hG.2.1 lam s ell hl hs he gk hk cFalse hCF x hx f hf
  have hFirst : (List.replicate ell true).getD 0 false = true :=
    List.getD_replicate true (by omega : 0 < ell)
  have hTrue : cTrue.eval x = List.replicate lo true := by
    simp only [cTrue, x, RestrictedDec.Circuit.eval, List.foldl_nil,List.map_replicate,hFirst]
  have hFalse : cFalse.eval x = List.replicate lo false := by
    simp [cFalse, x, RestrictedDec.Circuit.eval]
  by_contra! hz
  have hz' : G.glen lam s ell lo = 0 := by omega
  have ht' : t = [] := List.length_eq_zero_iff.mp (by simpa [cTrue,hz'] using hLT)
  have hf' : f = [] := List.length_eq_zero_iff.mp (by simpa [cFalse,hz'] using hLF)
  rw [ht', hTrue] at hET
  rw [hf', hFalse] at hEF
  have : (List.replicate lo true).headD false = (List.replicate lo false).headD false :=
    congrArg (fun a : Str => a.headD false) (hET.symm.trans hEF)
  cases lo with
  | zero => omega
  | succ n => simp [List.replicate_succ] at this

/-- A correct Figure 1 compiler allocates at least one gate at positive
security parameter: with all-zero inputs a chosen payload can require true. -/
theorem figCompilerValid_size_pos (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (lam N n q : ℕ) (hl : 1 ≤ lam) (hN : 1 ≤ N) (hq : q.Prime) :
    1 ≤ sC lam N n q := by
  let m := n * Nat.clog 2 q
  let a := Nat.clog 2 N * m
  let ell := n * m * Nat.clog 2 q
  let A : Matrix (Fin n) (Fin a) (ZMod q) := 0
  let s : Fin n → ZMod q := 0
  let e : Fin a → ZMod q := 0
  let P : Matrix (Fin n) (Fin lam) (ZMod q) := 0
  let et : Fin lam → ZMod q := 0
  let tg : Fin lam → ZMod q := 0
  let mu : Str := List.replicate lam true
  let r : List ℕ := List.replicate (a+n*lam+lam) 0
  let x : Str := List.replicate ell false
  have hp : 0 < 2 ^ (Nat.clog 2 q + lam) / q := by
    apply Nat.div_pos _ hq.pos
    exact (Nat.le_pow_clog (by decide) q).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hr : ∀ v ∈ r, v < 2 ^ (Nat.clog 2 q + lam) / q := by
    intro v hv
    have he := List.eq_of_mem_replicate hv
    simpa only [he] using hp
  have hi : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl,hN⟩
  obtain ⟨hSize,hEval⟩ := hK.2.2 lam N n q hq A s e P et tg 1 mu r hi
    (by simp [mu]) (by simp [r,a,m]) hr
  have hE := hEval x (by simp [x,ell,m])
  let C := K (figCode lam N n q A s e P et tg 1 mu r)
  change C.eval x = _ at hE
  have hTail : true ∈ figOut q n m N lam A s e P et tg 1 mu r x := by
    rw [figOut_eq_pre_append_dynamic, List.mem_append]
    right
    unfold figDynamicOut
    rw [List.mem_append]
    right
    rw [List.mem_ofFn]
    refine ⟨⟨0,by omega⟩, ?_⟩
    have hDiv : q / (2*q) = 0 := Nat.div_eq_of_lt (by have := hq.pos; omega)
    unfold round2
    simp [tg, mu, Nat.zero_lt_of_lt hl,hDiv]
  by_contra! hZ
  have hEmpty : C.gates = [] := List.length_eq_zero_iff.mp (by
    change C.gates.length ≤ sC lam N n q at hSize
    omega)
  rw [← hE, RestrictedDec.Circuit.eval, hEmpty] at hTail
  simp [x] at hTail

/-- The challenge width used by the SEPRF reductions is positive for every
admissible population under the exact compiler and garbling interfaces. -/
theorem construction46_garbled_width_pos (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (G : Garb) (hG : G.IsBlindGarb) (lam N : ℕ) (hl : 1 ≤ lam) (hN : 1 ≤ N) :
    1 ≤ c46L P sC G lam N := by
  obtain ⟨hQ,hNum,_⟩ := hP.1 lam N hN
  have hLog : 0 < Nat.clog 2 (P.q lam N) := Nat.clog_pos (by decide) hQ.one_lt
  have hM : 0 < P.m lam N := Nat.mul_pos (by omega) hLog
  have hEll : 1 ≤ c46InLen P lam N := by
    unfold c46InLen
    have h := Nat.mul_pos (Nat.mul_pos (by omega : 0 < P.n lam N) hM) hLog
    omega
  have hOut : 1 ≤ c46OutLen P lam N := by unfold c46OutLen; omega
  unfold c46L
  exact blindGarb_glen_pos G hG hl
    (figCompilerValid_size_pos K sC hK lam N (P.n lam N) (P.q lam N) hl hN hQ)
    hEll hOut

end PPSLattice

set_option autoImplicit false
set_option maxHeartbeats 500000
open Polynomial QAlgorithms.Complexity OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

/-- An exact unary polynomial clock can be generated using only concatenation of
polynomially many fixed bits. This makes an all-zero fair tape available in polynomial time. -/
theorem nativeUnaryClock (p : ℕ[X]) :
    ∃ f : Str → Str, Poly f ∧ ∀ w, f w = List.replicate (p.eval w.length) false := by
  have power (d : ℕ) :
      ∃ f : Str → Str, Poly f ∧ ∀ w, f w = List.replicate (w.length^d) false := by
    induction d with
    | zero =>
      exact ⟨fun _ => [false], OAI.MetricKMedian.Binary.Automatic.Poly.const [false], by simp⟩
    | succ d ih =>
      obtain ⟨g, hg, ge⟩ := ih
      let f := fun w : Str => w.flatMap (fun _ => g w)
      have hf : Poly f := Poly.list_flatMap (f := fun (w : Str) (_ : Bool) => g w)
        (Poly.comp hg Poly.fst) Poly.identity
      refine ⟨f,hf,?_⟩
      intro w
      simp only [f,ge,pow_succ]
      have hd (xs : Str) :
          (xs.flatMap (fun _ => List.replicate (w.length^d) false)) =
            List.replicate (w.length^d*xs.length) false := by
        induction xs with
        | nil => simp
        | cons b bs ih' => simp [List.flatMap_cons, ih', Nat.mul_succ, Nat.add_comm]
      exact hd w
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    obtain ⟨f,hf,he⟩ := ihp
    obtain ⟨g,hg,hd⟩ := ihq
    refine ⟨fun w => f w ++ g w, Poly.comp Poly.list_append (Poly.pair hf hg), ?_⟩
    intro w
    simp only [he,hd,Polynomial.eval_add,List.replicate_add]
  | monomial d a =>
    obtain ⟨f,hf,he⟩ := power d
    let rep := (List.replicate a false : Str)
    let g := fun w : Str => rep.flatMap (fun _ => f w)
    have hg : Poly g := by
      exact Poly.list_flatMap (f := fun w (_ : Bool) => f w)
        (Poly.comp hf Poly.fst) (OAI.MetricKMedian.Binary.Automatic.Poly.const rep)
    refine ⟨g,hg,?_⟩
    intro w
    simp only [g, Polynomial.eval_monomial, he]
    have ht (xs : Str) :
        (xs.flatMap (fun _ => List.replicate (w.length^d) false)) =
          List.replicate (xs.length*w.length^d) false := by
      induction xs with
      | nil => simp
      | cons b bs ih' => simp [List.flatMap_cons, ih', Nat.succ_mul, Nat.add_comm]
    simpa [rep] using ht rep

/-- A deterministic polynomial-time algorithm can choose a supported output of any
exact fair-coin sampler by feeding the sampler its all-zero coin word. -/
theorem PPTSampler.native_supported_output {ι : Type} {code : ι → Str} {law : ι → PMF Str}
    (h : PPTSampler code law) : ∃ f : Str → Str, Poly f ∧ ∀ a, f (code a) ∈ (law a).support := by
  obtain ⟨machine,p,hm,he⟩ := h
  obtain ⟨clock,hClock,heClock⟩ := nativeUnaryClock p
  let f := fun w => machine (BeyondDS.tup [w,clock w])
  have hargs : Poly (fun w : Str => [w,clock w]) :=
    Poly.comp Poly.list_cons (Poly.pair Poly.identity
      (Poly.comp Poly.list_cons (Poly.pair hClock (OAI.MetricKMedian.Binary.Automatic.Poly.const []))))
  have hf : Poly f := Poly.comp (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hm)
    (Poly.comp FiniteCoins.poly_tup hargs)
  refine ⟨f,hf,?_⟩
  intro a
  rw [he a]
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨fun _ => false, by simp, ?_⟩
  simp [f, heClock, List.ofFn_const]

end PPSLattice

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- Positive inputs to blind garbling's length law. Outside this domain the source syntax
imposes no constraints on the numerical length function. -/
structure GarbLengthArgs where
  lam : ℕ
  size : ℕ
  width : ℕ
  outputs : ℕ
  positiveLam : 1 ≤ lam
  positiveSize : 1 ≤ size
  positiveWidth : 1 ≤ width

def GarbLengthArgs.code (a : GarbLengthArgs) : Str :=
  BeyondDS.tup [encNat a.lam,encNat a.size,encNat a.width,encNat a.outputs]

private def probeCircuit (outputs : ℕ) : RestrictedDec.Circuit :=
  ⟨[],List.replicate outputs 0⟩

private def probeCode (w : Str) : Str :=
  BeyondDS.tup [[],BeyondDS.tup ((w.take (BeyondDS.decNat w)).map fun _ => encNat 0)]

private theorem probeCode_honest (outputs : ℕ) : probeCode (encNat outputs) = (probeCircuit outputs).code := by
  unfold probeCode probeCircuit RestrictedDec.Circuit.code
  rw [BeyondDS.decNat_encNat_checked]
  have h : (encNat outputs).take outputs = List.replicate outputs true := by
    unfold encNat
    exact List.take_left' List.length_replicate
  rw [h]
  simp only [List.map_replicate]
  rfl

@[fun_prop] private theorem probeCode_poly : Poly probeCode := by
  unfold probeCode
  fun_prop

private def lengthCode (w : Str) : Str := w.map (fun _ => true) ++ [false]

@[fun_prop] private theorem lengthCode_poly : Poly lengthCode := by
  unfold lengthCode
  fun_prop

private def measureGarb (selectSetup selectCirc : Str → Str) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let gk := selectSetup (BeyondDS.tup [fs.getD 0 [],fs.getD 1 [],fs.getD 2 []])
  let c := probeCode (fs.getD 3 [])
  lengthCode (selectCirc (BeyondDS.tup [gk,c]))

private theorem measureGarb_poly (f g : Str → Str) (hf : Poly f) (hg : Poly g) :
    PolyTimeComputable (measureGarb f g) := by
  apply stock_of_listPoly
  unfold measureGarb
  dsimp only
  fun_prop

/-- The honest garbled length is computable in polynomial time on unary positive parameters.
Choose a supported setup word and then a supported garbling of a projection circuit with
the requested number of outputs. The source length property fixes the result. -/
theorem garb_glen_polyTimeOn (G : Garb) (he : G.Efficient) (hb : G.IsBlindGarb) :
    PolyTimeOn GarbLengthArgs.code (fun a => encNat (G.glen a.lam a.size a.width a.outputs)) := by
  obtain ⟨f,hf,fSupport⟩ := he.1.native_supported_output
  obtain ⟨g,hg,gSupport⟩ := he.2.2.1.native_supported_output
  refine ⟨measureGarb f g,measureGarb_poly f g hf hg,?_⟩
  intro a
  let k := f (BeyondDS.tup [encNat a.lam,encNat a.size,encNat a.width])
  let C := probeCircuit a.outputs
  let garbled := g (BeyondDS.tup [k,C.code])
  have hk : k ∈ (G.setup a.lam a.size a.width).support := fSupport (a.lam,a.size,a.width)
  have hct : garbled ∈ (G.circGarb k C).support := gSupport (k,C)
  have hC : circSize C ≤ a.size := Nat.zero_le _
  have hL := hb.1 a.lam a.size a.width a.positiveLam a.positiveSize a.positiveWidth k hk C hC garbled hct
  have ho : C.outs.length = a.outputs := List.length_replicate
  rw [ho] at hL
  simp only [measureGarb,GarbLengthArgs.code,BeyondDS.untup_tup_checked,List.getD_cons_zero,
    List.getD_cons_succ,probeCode_honest]
  change lengthCode garbled = _
  simpa only [lengthCode,List.map_const',hL,encNat]

end PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- The security and population inputs on the positive domain of the PPS construction. -/
structure C46Input where
  lam : ℕ
  N : ℕ
  hLam : 1 ≤ lam
  hN : 1 ≤ N

def C46Input.code (a : C46Input) : Str := BeyondDS.tup [encNat a.lam,encBin a.N]

private theorem widths_le_power (z lam lgN n lgq : ℕ) (hz : 2 ≤ z)
    (hl : lam ≤ z) (hN : lgN ≤ z) (hn : n ≤ z) (hq : lgq ≤ z) :
    n*(n*lgq)*lgq ≤ z^4 ∧
      (lgN*(n*lgq)+n*lam+lam)*(lgq+lam)+lam ≤ z^8 := by
  constructor
  · calc
      _ ≤ z*(z*z)*z := Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.mul_le_mul hn hq)) hq
      _ = z^4 := by ring
  · have zle (i : ℕ) (hi : 1 ≤ i) : z ≤ z^i := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < z) hi
    have hqL : lgq+lam ≤ z^2 := by
      calc
        _ ≤ 2*z := by omega
        _ ≤ z*z := Nat.mul_le_mul_right _ hz
        _ = _ := by ring
    have hd : lgN*(n*lgq)+n*lam+lam ≤ z^5 := by
      have hz2 : 3 ≤ z^2 := by nlinarith
      have hTriple := Nat.mul_le_mul hN (Nat.mul_le_mul hn hq)
      have hPair := Nat.mul_le_mul hn hl
      have hp : z^2 ≤ z^3 := Nat.pow_le_pow_right (by omega) (by decide)
      calc
        _ ≤ z^3+z^3+z^3 := by
          have hTriple' : lgN*(n*lgq) ≤ z^3 := hTriple.trans_eq (by ring)
          have hPair' : n*lam ≤ z^3 := hPair.trans (by rw [pow_two] at hp; exact hp)
          exact Nat.add_le_add (Nat.add_le_add hTriple' hPair') (hl.trans (zle 3 (by decide)))
        _ = 3*z^3 := by ring
        _ ≤ z^2*z^3 := Nat.mul_le_mul_right _ hz2
        _ = _ := by ring
    calc
      _ ≤ z^5*z^2+z := Nat.add_le_add (Nat.mul_le_mul hd hqL) hl
      _ = z^7+z := by ring
      _ ≤ z^7+z^7 := Nat.add_le_add_left (zle 7 (by decide)) _
      _ = 2*z^7 := by ring
      _ ≤ z*z^7 := Nat.mul_le_mul_right _ hz
      _ = _ := by ring

private def unaryBounded (clock : Str) (n : ℕ) : Str := boundedReplicate clock n true ++ [false]

@[fun_prop] private theorem unaryBounded_poly : Poly (fun x : Str × ℕ => unaryBounded x.1 x.2) := by
  unfold unaryBounded
  have p : Poly (fun v : Str × ℕ => boundedReplicate v.1 v.2 true) :=
    Poly.comp (f := fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2)
      (g := fun v : Str × ℕ => (v.1,v.2,true))
      poly_boundedReplicate (Poly.pair Poly.fst (Poly.pair Poly.snd
        (OAI.MetricKMedian.Binary.Automatic.Poly.const true)))
  fun_prop

@[simp] private theorem unaryBounded_eq (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    unaryBounded clock n = encNat n := by simp [unaryBounded,encNat,boundedReplicate_of_le _ _ _ h]

private def measureDims (fN fQ fSize clock : Str → Str) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let lam := fs.getD 0 []
  let lamNum := BeyondDS.decNat lam
  let N := fs.getD 1 []
  let lgN := Nat.clog 2 (decBin N)
  let n := decBin (fN w)
  let q := fQ w
  let lgq := Nat.clog 2 (decBin q)
  let m := n*lgq
  let c := clock w
  let inLen := n*m*lgq
  let outLen := (lgN*m+n*lamNum+lamNum)*(lgq+lamNum)+lamNum
  let s := fSize (BeyondDS.tup [lam,N,unaryBounded c n,q])
  BeyondDS.tup [lam,s,unaryBounded c inLen,unaryBounded c outLen]

private theorem measureDims_poly (fN fQ fSize clock : Str → Str)
    (hN : PolyTimeComputable fN) (hQ : PolyTimeComputable fQ)
    (hSize : PolyTimeComputable fSize) (hClock : PolyTimeComputable clock) :
    PolyTimeComputable (measureDims fN fQ fSize clock) := by
  have hN' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hN
  have hQ' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hQ
  have hS' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hSize
  have hC' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hClock
  apply stock_of_listPoly
  unfold measureDims
  dsimp only
  fun_prop

theorem construction46_dimension_codes_poly (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC) :
    PolyTimeOn C46Input.code (fun a => BeyondDS.tup [encNat a.lam,
      encNat (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N)),
      encNat (c46InLen P a.lam a.N),encNat (c46OutLen P a.lam a.N)]) := by
  let pairCode (a : ℕ × ℕ) := BeyondDS.tup [encNat a.1,encBin a.2]
  have hN : PolyTimeOn pairCode (fun a => encBin (P.n a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hQ : PolyTimeOn pairCode (fun a => encBin (P.q a.1 a.2)) := hP.2.2.1 _ (by simp)
  obtain ⟨degree,hSize⟩ := hP.2.1
  let base (a : ℕ × ℕ) := (pairCode a).length+2
  obtain ⟨dQ,hDQ⟩ := hQ.outputLength_le_pow_of_inputLength_le_pow base 1
    (fun _ => by dsimp [base]; omega) (fun _ => by simp [base])
  obtain ⟨fN,hfN,eqN⟩ := hN
  obtain ⟨fQ,hfQ,eqQ⟩ := hQ
  obtain ⟨fS,hfS,eqS⟩ := hK.2.1
  let e := 1+degree+dQ
  let clock (w : Str) := encNat ((w.length+2)^(e*8))
  refine ⟨measureDims fN fQ fS clock,measureDims_poly _ _ _ _ hfN hfQ hfS
    (polyTimeComputable_encNat_padded_length_pow _),?_⟩
  intro a
  let x := a.code
  let z := (base (a.lam,a.N))^e
  have hz0 : 2 ≤ base (a.lam,a.N) := by dsimp [base]; omega
  have hz : base (a.lam,a.N) ≤ z := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < base (a.lam,a.N))
      (by dsimp [e]; omega : 1 ≤ e)
  have hLenN : Nat.clog 2 a.N ≤ (encBin a.N).length := by
    simpa using clog_decBin_le_length (encBin a.N)
  have hBaseSize : a.lam + Nat.clog 2 a.N + 2 ≤ base (a.lam,a.N) := by
    simp only [base,pairCode,BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,encNat,List.length_append,List.length_replicate]
    omega
  have hn : P.n a.lam a.N ≤ z := by
    calc
      _ ≤ (a.lam+Nat.clog 2 a.N+2)^degree := (hSize _ _ a.hN).1
      _ ≤ (base (a.lam,a.N))^degree := Nat.pow_le_pow_left hBaseSize _
      _ ≤ z := Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)
  have hq : Nat.clog 2 (P.q a.lam a.N) ≤ z := by
    have h : Nat.clog 2 (P.q a.lam a.N) ≤ (encBin (P.q a.lam a.N)).length := by
      simpa using clog_decBin_le_length (encBin (P.q a.lam a.N))
    exact (h.trans (hDQ (a.lam,a.N))).trans (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega))
  obtain ⟨hIn,hOut⟩ := widths_le_power z a.lam (Nat.clog 2 a.N) (P.n a.lam a.N)
    (Nat.clog 2 (P.q a.lam a.N)) (by omega) (by omega) (by omega) hn hq
  have hClock : z^8 ≤ (clock x).length := by
    simp [clock,encNat,x,z,base,pairCode,C46Input.code,pow_mul]
  have hz8 : z ≤ z^8 := by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < z) (by decide : 1 ≤ 8)
  have h4 : z^4 ≤ z^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn' : P.n a.lam a.N ≤ (clock x).length := hn.trans (hz8.trans hClock)
  have hi' : c46InLen P a.lam a.N ≤ (clock x).length := hIn.trans (h4.trans hClock)
  have ho' : c46OutLen P a.lam a.N ≤ (clock x).length := hOut.trans hClock
  have eqN' : fN a.code = encBin (P.n a.lam a.N) := eqN (a.lam,a.N)
  have eqQ' : fQ a.code = encBin (P.q a.lam a.N) := eqQ (a.lam,a.N)
  have hNUnary := unaryBounded_eq _ _ hn'
  have hIUnary := unaryBounded_eq _ _ hi'
  have hOUnary := unaryBounded_eq _ _ ho'
  simp only [x,c46InLen,c46OutLen,Params.m] at hNUnary hIUnary hOUnary
  have eqS' : fS (BeyondDS.tup [encNat a.lam,encBin a.N,encNat (P.n a.lam a.N),encBin (P.q a.lam a.N)]) =
      encNat (sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N)) :=
    eqS (a.lam,a.N,P.n a.lam a.N,P.q a.lam a.N)
  simp only [measureDims,show BeyondDS.untup a.code = [encNat a.lam,encBin a.N] by simp [C46Input.code],
    List.getD_cons_zero,List.getD_cons_succ,BeyondDS.decNat_encNat_checked,decBin_encBin_checked,
    eqN',eqQ',hNUnary,hIUnary,hOUnary,eqS',c46InLen,c46OutLen,Params.m]

theorem composeConstruction {f g : Str → Str} (hf : PolyTimeComputable f)
    (hg : PolyTimeComputable g) : PolyTimeComputable (fun w => f (g w)) :=
  stock_of_listPoly (Poly.comp (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hf)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hg))

/-- The exact garbled output length used by Construction 4.6 is itself polynomial-time computable
on the positive input domain. -/
theorem construction46_garbled_length_poly (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (G : Garb) (he : G.Efficient) (hb : G.IsBlindGarb) :
    PolyTimeOn C46Input.code (fun a => encNat (c46L P sC G a.lam a.N)) := by
  obtain ⟨dims,hDims,eqDims⟩ := construction46_dimension_codes_poly P c hP K sC hK
  obtain ⟨measure,hMeasure,eqMeasure⟩ := garb_glen_polyTimeOn G he hb
  refine ⟨fun x => measure (dims x),composeConstruction hMeasure hDims,?_⟩
  intro a
  obtain ⟨hq,hn,_⟩ := hP.1 a.lam a.N a.hN
  have hp : 0 < Nat.clog 2 (P.q a.lam a.N) := Nat.clog_pos (by decide) hq.one_lt
  have hi : 1 ≤ c46InLen P a.lam a.N := by
    unfold c46InLen Params.m
    have hNum : 0 < P.n a.lam a.N := by omega
    exact Nat.mul_pos (Nat.mul_pos hNum (Nat.mul_pos hNum hp)) hp
  let v : GarbLengthArgs := ⟨a.lam, sC a.lam a.N (P.n a.lam a.N) (P.q a.lam a.N), c46InLen P a.lam a.N,
    c46OutLen P a.lam a.N,a.hLam,figCompilerValid_size_pos K sC hK _ _ _ _ a.hLam a.hN hq,hi⟩
  change measure (dims a.code) = _
  have hEq : dims a.code = v.code := eqDims a
  rw [hEq,eqMeasure]
  rfl

end PPSLattice.FiniteCoins

open PPSLattice PPSLattice.FiniteCoins
theorem solution (P : PPSLattice.Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hK : PPSLattice.FigCompilerValid K sC) (G : PPSLattice.Garb) (he : G.Efficient) (hb : G.IsBlindGarb) :
    PPSLattice.PolyTimeOn
      (fun a : {v : ℕ × ℕ // 1 ≤ v.1 ∧ 1 ≤ v.2} =>
        BeyondDS.tup [encNat a.val.1,PPSLattice.encBin a.val.2])
      (fun a => encNat (PPSLattice.c46L P sC G a.val.1 a.val.2)) := by
  obtain ⟨machine,hM,eqM⟩ := construction46_garbled_length_poly P c hP K sC hK G he hb
  exact ⟨machine,hM,fun a => eqM ⟨a.val.1,a.val.2,a.property.1,a.property.2⟩⟩

