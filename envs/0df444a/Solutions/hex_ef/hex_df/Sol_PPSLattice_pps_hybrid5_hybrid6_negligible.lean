-- Prove2me | solution 1 for PPSLattice.pps_hybrid5_hybrid6_negligible
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T01:22:45.647268+00:00
-- url     : https://prove2.me/submissions/f83892a1-98d8-44d6-a1f4-900d37caf968

import Definitions.hex_3f.hex_04.Def_PPSLattice_EventApprox
import Definitions.hex_ae.hex_34.Def_PPSLattice_FigCompilerValid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Definitions.hex_0c.hex_a9.Def_PPSLattice_gadget
import Definitions.hex_92.hex_9f.Def_PPSLattice_gadgetInv
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_c9.hex_42.Def_PPSLattice_HomEvalNand
import Definitions.hex_a4.hex_ba.Def_PPSLattice_encMat
import Definitions.hex_75.hex_0b.Def_PPSLattice_Hybrid56PPTAdapter
import Definitions.hex_91.hex_1f.Def_BeyondDS_tup
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Mathlib
import Definitions.hex_8f.hex_96.Def_AvgPHETH_uniformDist
import Definitions.hex_0c.hex_9c.Def_PPSLattice_construction46
import Definitions.hex_47.hex_eb.Def_PPSLattice_PPS_Correct
import Definitions.hex_b0.hex_25.Def_PPSLattice_PPS_PkUniform
import Definitions.hex_da.hex_6e.Def_PPSLattice_PPS_Efficient
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_8f.hex_25.Def_PPSLattice_lweSample
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_ea.hex_c0.Def_PPSLattice_SEPRF_IsSEPRF
import Definitions.hex_a0.hex_77.Def_PPSLattice_SEPRF_Efficient
import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
import Definitions.hex_da.hex_69.Def_PPSLattice_iidVec
import Definitions.hex_58.hex_31.Def_PPSLattice_dGauss
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Definitions.hex_d2.hex_9f.Def_PPSLattice_Hybrid56LWEReduction
import Definitions.hex_7f.hex_28.Def_PPSLattice_tgLaw
import Definitions.hex_af.hex_4c.Def_PPSLattice_uniformZq
import Definitions.hex_07.hex_2f.Def_PPSLattice_round2
import Definitions.hex_4e.hex_1d.Def_PPSLattice_unifInt
import Definitions.hex_61.hex_e3.Def_PPSLattice_memCircuit
import Definitions.hex_18.hex_26.Def_PPSLattice_encvec
import Definitions.hex_f7.hex_b2.Def_PPSLattice_encSet
import Definitions.hex_9e.hex_37.Def_PPSLattice_decMat
import Definitions.hex_25.hex_85.Def_PPSLattice_HomEval_Efficient
import Definitions.hex_e8.hex_49.Def_PPSLattice_ReactiveTapePPS
import Definitions.hex_b6.hex_8a.Def_PPSLattice_NativeReactivePPS
import Definitions.hex_dd.hex_4f.Def_PPSLattice_decSet
import Definitions.hex_5d.hex_3f.Def_NoisyOWMPC_Negligible
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Theorems.hex_71.hex_80.Thm_PPSLattice_hybrid56_negligible_of_reply

section FILE_ExactTupleProgram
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
end FILE_ExactTupleProgram

section FILE_FigureBinaryPrograms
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
end FILE_FigureBinaryPrograms

section FILE_FigureCodecs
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
end FILE_FigureCodecs

section FILE_Hybrid56CanonicalRuntime
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
theorem tupleBits_poly : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

theorem untupleBits_poly : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩


end PPSLattice


section ResidueBitCodec
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

theorem poly_binaryDigits : Poly (Nat.bits : ℕ → List Bool) :=
  ⟨PolyProgram.natAsList⟩

theorem poly_wordValue : Poly (Word.value : List Bool → ℕ) :=
  ⟨BooleanLists.valueProgram⟩

theorem poly_testBit : Poly (fun x : ℕ × ℕ => x.1.testBit x.2) := by
  have h : Poly (fun x : ℕ × ℕ => (x.1.bits[x.2]?).getD false) := by
    exact Poly.list_getD_comp false (Poly.comp poly_binaryDigits Poly.fst) Poly.snd
  exact ⟨h.program.congr _ (fun x => by rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]; rfl)⟩

/-- The fixed-width little-endian encoding of residues has a uniform
polynomial-time binary-machine implementation. -/
theorem poly_residueBits : Poly (fun x : ℕ × ℕ => AvoidPlast.fixedBits (Nat.clog 2 x.1) x.2) := by
  let code : ℕ × ℕ → List Bool := fun x =>
    (List.range (x.1 - 1).bits.length).map (x.2.testBit)
  have h : Poly code := by
    unfold code
    have hbit : Poly (fun x : (ℕ × ℕ) × ℕ => x.1.2.testBit x.2) :=
      Poly.comp (f := fun a : ℕ × ℕ => a.1.testBit a.2)
        (g := fun x : (ℕ × ℕ) × ℕ => (x.1.2, x.2)) poly_testBit (by fun_prop)
    have hbs : Poly (fun x : ℕ × ℕ => (x.1 - 1).bits) :=
      Poly.comp (f := Nat.bits) (g := fun x : ℕ × ℕ => x.1 - 1)
        poly_binaryDigits (by fun_prop)
    have hi : Poly (fun x : ℕ × ℕ => List.range (x.1 - 1).bits.length) :=
      Poly.comp (f := fun xs : List Bool => List.range xs.length) Poly.list_indices hbs
    exact Poly.list_map hbit hi
  exact ⟨h.program.congr _ (fun x => by simp [code, AvoidPlast.fixedBits, clog_two_eq_size_pred,
    Nat.size_eq_bits_len])⟩

theorem wordValue_testBit (xs : List Bool) (i : ℕ) :
    (Word.value xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => simp
  | cons b xs ih =>
    have hvalue : Word.value (b :: xs) = Nat.bit b (Word.value xs) := by
      rw [Word.value_cons, Nat.bit_val]
      omega
    rw [hvalue]
    cases i with
    | zero => simp
    | succ i => simp [Nat.testBit_bit_succ, ih]

/-- Decoding a fixed-width bit string recovers the original number whenever
it fits in the encoded width. -/
theorem wordValue_fixedBits (w v : ℕ) (hfit : v < 2 ^ w) :
    Word.value (AvoidPlast.fixedBits w v) = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [wordValue_testBit]
  by_cases hi : i < w
  · simp [AvoidPlast.fixedBits, hi]
  · have hlt : v < 2 ^ i := hfit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [AvoidPlast.fixedBits, hi, Nat.testBit_eq_false_of_lt hlt]

end PPSLattice
end ResidueBitCodec


section BinaryModularArithmetic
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
end BinaryModularArithmetic


section GadgetMatrixMachine
set_option autoImplicit false

namespace PPSLattice
namespace GadgetMatrixMachine

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open QAlgorithms.Complexity

abbrev Grid α := α × Str × Str

/-- Map a function across a rectangular grid whose dimensions are given as
lengths of two lists. -/
def cells {α β : Type} (f : (Grid α × ℕ) × ℕ → β) (x : Grid α) : List (List β) :=
  (List.range x.2.1.length).map fun i =>
    (List.range x.2.2.length).map fun j => f ((x, i), j)

theorem poly_cells {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {f : (Grid α × ℕ) × ℕ → β} (hf : Poly f) : Poly (cells f) := by
  unfold cells
  apply Poly.list_map
  · apply Poly.list_map
    · exact hf
    · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)
  · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)

private theorem poly_clog_two : Poly (Nat.clog 2) := by
  have h : Poly (fun q : ℕ => ((q - 1).bits).length) :=
    Poly.comp (f := List.length) Poly.list_length
      (Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop))
  exact ⟨h.program.congr _ (fun q => by rw [clog_two_eq_size_pred, Nat.size_eq_bits_len])⟩

private theorem poly_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩

private def widthClock (q : ℕ) : Str := (q - 1).bits

private theorem widthClock_length (q : ℕ) : (widthClock q).length = Nat.clog 2 q := by
  simp [widthClock, Nat.size_eq_bits_len, clog_two_eq_size_pred]

private theorem poly_widthClock : Poly widthClock := by
  unfold widthClock
  exact Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop)

/-- Generate the indicated power of two when its position fits in the modulus
width. The input is binary and the output is capped by that width. -/
private def positionPower (p : ℕ × ℕ) : ℕ :=
  Word.value ((List.range (widthClock p.1).length).map (fun i => decide (i = p.2)))

private theorem poly_positionPower : Poly positionPower := by
  have hw : Poly (fun x : ℕ × ℕ => widthClock x.1) :=
    Poly.comp (f := widthClock) poly_widthClock Poly.fst
  have hidx : Poly (fun x : ℕ × ℕ => List.range (widthClock x.1).length) :=
    Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices hw
  have hbit : Poly (fun x : (ℕ × ℕ) × ℕ => decide (x.2 = x.1.2)) := by fun_prop
  exact Poly.comp (f := Word.value) poly_wordValue (Poly.list_map hbit hidx)

private theorem positionPower_eq {q t : ℕ} (ht : t < Nat.clog 2 q) :
    positionPower (q,t) = 2 ^ t := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (Word.value ((List.range (widthClock q).length).map (fun k => decide (k = t)))).testBit i = _
  rw [wordValue_testBit, widthClock_length, Nat.testBit_two_pow]
  by_cases hi : i < Nat.clog 2 q
  · simp [hi, eq_comm]
  · simp [hi, show t ≠ i by omega]

attribute [local fun_prop] poly_clog_two poly_div poly_positionPower poly_testBit

private def gadgetCell (x : (Grid ℕ × ℕ) × ℕ) : ℕ :=
  let k := Nat.clog 2 x.1.1.1
  if x.2 < k * x.1.1.2.1.length ∧ x.2 / k = x.1.2 then
    positionPower (x.1.1.1, x.2 % k)
  else 0

private theorem poly_gadgetCell : Poly gadgetCell := by
  unfold gadgetCell
  let k : (Grid ℕ × ℕ) × ℕ → ℕ := fun x => Nat.clog 2 x.1.1.1
  have hk : Poly k := Poly.comp (f := Nat.clog 2)
    (g := fun x : (Grid ℕ × ℕ) × ℕ => x.1.1.1) poly_clog_two (by fun_prop)
  have hrow : Poly (fun x : (Grid ℕ × ℕ) × ℕ => x.1.2) := by fun_prop
  have hcol : Poly (fun x : (Grid ℕ × ℕ) × ℕ => x.2) := Poly.snd
  have hdiv : Poly (fun x => x.2 / k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 / p.2) poly_div (Poly.pair hcol hk)
  have hmod : Poly (fun x => x.2 % k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod (Poly.pair hcol hk)
  have hbound : Poly (fun x => k x * x.1.1.2.1.length) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair hk (by fun_prop))
  have hcondition := Poly.comp (f := fun x : Bool × Bool => x.1 && x.2) Poly.bool_and
    (Poly.pair (Poly.nat_lt_comp hcol hbound) (Poly.nat_eq_comp hdiv hrow))
  have hpow := Poly.comp (f := positionPower) poly_positionPower
    (Poly.pair (show Poly (fun x : (Grid ℕ × ℕ) × ℕ => x.1.1.1) by fun_prop) hmod)
  simpa using (Poly.ite_prop (p := fun x => x.2 < k x * x.1.1.2.1.length ∧ x.2 / k x = x.1.2)
    (by simpa using hcondition) hpow (OAI.MetricKMedian.Binary.Automatic.Poly.const (0 : ℕ)))

/-- Generate the gadget matrix by rows in its canonical residue representation. -/
def gadgetRows : Grid ℕ → List (List ℕ) := cells gadgetCell

theorem poly_gadgetRows : Poly gadgetRows := poly_cells poly_gadgetCell

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

theorem gadgetRows_eq {q n m : ℕ} [NeZero q] (rs cs : Str)
    (hrs : rs.length = n) (hcs : cs.length = m) :
    gadgetRows (q,rs,cs) =
      List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin m => (gadget q n m i j).val)) := by
  unfold gadgetRows cells
  simp only [hrs, hcs, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  unfold gadgetCell gadget
  change (if j.val < Nat.clog 2 q * rs.length ∧ j.val / Nat.clog 2 q = i.val then
    positionPower (q, j.val % Nat.clog 2 q) else 0) =
      (if j.val < Nat.clog 2 q * n ∧ j.val / Nat.clog 2 q = i.val
        then (2 : ZMod q) ^ (j.val % Nat.clog 2 q) else 0).val
  rw [hrs]
  split
  · rename_i h
    have hk : 0 < Nat.clog 2 q := by
      have hpos := h.1
      by_contra hz
      have hz' : Nat.clog 2 q = 0 := by omega
      simp [hz'] at hpos
    have ht := Nat.mod_lt j.val hk
    rw [positionPower_eq ht]
    have hcast : (2 : ZMod q) ^ (j.val % Nat.clog 2 q) =
        ((2 ^ (j.val % Nat.clog 2 q) : ℕ) : ZMod q) := by simp
    rw [hcast, ZMod.val_natCast_of_lt (Nat.pow_lt_of_lt_clog ht)]
  · simp

abbrev NativeMatrix := List (List ℕ)

def entry (p : NativeMatrix × ℕ × ℕ) : ℕ :=
  ((p.1[p.2.1]?).getD [])[p.2.2]?.getD 0

theorem poly_entry : Poly entry := by
  unfold entry
  exact Poly.list_getD_comp 0
    (Poly.list_getD_comp [] (by fun_prop) (by fun_prop)) (by fun_prop)

abbrev InvInput := Grid (ℕ × Str × NativeMatrix)

private def inverseCell (x : (InvInput × ℕ) × ℕ) : ℕ :=
  let k := Nat.clog 2 x.1.1.1.1
  if x.1.2 < k * x.1.1.1.2.1.length then
    if (entry (x.1.1.1.2.2, x.1.2 / k, x.2)).testBit (x.1.2 % k) then 1 else 0
  else 0

private theorem poly_inverseCell : Poly inverseCell := by
  unfold inverseCell
  let k : (InvInput × ℕ) × ℕ → ℕ := fun x => Nat.clog 2 x.1.1.1.1
  have hk : Poly k := Poly.comp (f := Nat.clog 2)
    (g := fun x : (InvInput × ℕ) × ℕ => x.1.1.1.1) poly_clog_two (by fun_prop)
  have hrow : Poly (fun x : (InvInput × ℕ) × ℕ => x.1.2) := by fun_prop
  have hdiv : Poly (fun x => x.1.2 / k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 / p.2) poly_div (Poly.pair hrow hk)
  have hmod : Poly (fun x => x.1.2 % k x) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod (Poly.pair hrow hk)
  have hbound : Poly (fun x => k x * x.1.1.1.2.1.length) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair hk (by fun_prop))
  have hentry : Poly (fun x => entry (x.1.1.1.2.2, x.1.2 / k x, x.2)) :=
    Poly.comp (f := entry) poly_entry (Poly.pair (by fun_prop) (Poly.pair hdiv Poly.snd))
  have hbit : Poly (fun x => (entry (x.1.1.1.2.2, x.1.2 / k x, x.2)).testBit (x.1.2 % k x)) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1.testBit p.2) poly_testBit (Poly.pair hentry hmod)
  have hz := OAI.MetricKMedian.Binary.Automatic.Poly.const (α := (InvInput × ℕ) × ℕ) (0 : ℕ)
  have ho := OAI.MetricKMedian.Binary.Automatic.Poly.const (α := (InvInput × ℕ) × ℕ) (1 : ℕ)
  simpa using Poly.ite_prop (Poly.nat_lt_comp hrow hbound) (Poly.ite hbit ho hz) hz

/-- Compute gadget-digit decompositions in the canonical residue representation. -/
def inverseRows : InvInput → NativeMatrix := cells inverseCell

theorem poly_inverseRows : Poly inverseRows := poly_cells poly_inverseCell

theorem inverseRows_eq {q n m c : ℕ} (hq : 1 < q) (A : Matrix (Fin n) (Fin c) (ZMod q))
    (ns ms cs : Str) (hns : ns.length = n) (hms : ms.length = m) (hcs : cs.length = c) :
    inverseRows ((q, ns, List.ofFn (fun i : Fin n => List.ofFn fun j : Fin c => (A i j).val)), ms, cs) =
      List.ofFn (fun i : Fin m => List.ofFn (fun j : Fin c => (gadgetInv q n m A i j).val)) := by
  letI : Fact (1 < q) := ⟨hq⟩
  unfold inverseRows cells
  simp only [hms, hcs, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  unfold inverseCell gadgetInv
  simp only [hns, Matrix.of_apply]
  split
  · rename_i h
    have hi : i.val / Nat.clog 2 q < n := Nat.div_lt_of_lt_mul h
    simp only [entry, List.getElem?_ofFn, hi, j.isLt, dite_true, Option.getD_some]
    split <;> simp [ZMod.val_one]
  · simp

end GadgetMatrixMachine
end PPSLattice
end GadgetMatrixMachine


section ModularDotMachine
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
end ModularDotMachine


section ModularMatrixMachine
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary.Automatic
open scoped BigOperators

/-- Entries of a matrix product, with the left matrix supplied by rows and
the right matrix supplied by columns. The modulus is binary. -/
def modularMatrixMul (x : ℕ × List (List ℕ) × List (List ℕ)) : List (List ℕ) :=
  x.2.1.map fun a => x.2.2.map fun b => modularDot (x.1, a.zip b)

/-- The binary row/column matrix product compiles to a polynomial-time machine. -/
theorem poly_modularMatrixMul : Poly modularMatrixMul := by
  unfold modularMatrixMul
  apply Poly.list_map _ (by fun_prop)
  apply Poly.list_map _ (by fun_prop)
  apply Poly.comp poly_modularDot
  fun_prop

private theorem zip_ofFn {α β : Type} {n : ℕ}
    (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn fun i => (f i, g i) := by
  apply List.ext_getElem <;> simp

private theorem foldl_prod_sum {q n : ℕ} (f : Fin n → ZMod q × ZMod q) :
    (List.ofFn f).foldl (fun b a => b + a.1 * a.2) 0 = ∑ i, (f i).1 * (f i).2 := by
  let g : ZMod q × ZMod q → ZMod q := fun a => a.1 * a.2
  change (List.ofFn f).foldl (fun b a => b + g a) 0 = _
  rw [← List.foldl_map (f := g), ← List.sum_eq_foldl, List.map_ofFn]
  exact Fin.sum_ofFn _

/-- The binary row/column program agrees with finite-ring matrix multiplication. -/
theorem modularMatrixMul_val {q a b c : ℕ} [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) (B : Matrix (Fin b) (Fin c) (ZMod q)) :
    modularMatrixMul
        (q, List.ofFn (fun i : Fin a => List.ofFn (fun j : Fin b => (A i j).val)),
            List.ofFn (fun j : Fin c => List.ofFn (fun i : Fin b => (B i j).val))) =
      List.ofFn (fun i : Fin a => List.ofFn (fun j : Fin c => ((A * B) i j).val)) := by
  simp only [modularMatrixMul, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [zip_ofFn]
  have hl : (List.ofFn fun k : Fin b => ((A i k).val, (B k j).val)) =
      (List.ofFn fun k : Fin b => (A i k, B k j)).map (fun z => (z.1.val, z.2.val)) := by
    rw [List.map_ofFn]
    rfl
  rw [hl, modularDot_val, foldl_prod_sum]
  rfl

end PPSLattice
end ModularMatrixMachine


section NativeNandStepMachine
set_option autoImplicit false

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GadgetMatrixMachine
open scoped BigOperators

namespace PPSLattice
namespace NativeNandMachine

/-- Make the columns of a row-encoded matrix explicit. -/
def columns (p : Grid NativeMatrix) : NativeMatrix :=
  cells (fun x => entry (x.1.1.1, x.2, x.1.2)) p

theorem poly_columns : Poly columns := by
  unfold columns
  exact poly_cells (Poly.comp (f := entry)
    (g := fun x : (Grid NativeMatrix × ℕ) × ℕ => (x.1.1.1, x.2, x.1.2))
    poly_entry (by fun_prop))

/-- The representative of a finite-ring matrix entry in row order. -/
def matRows {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) : NativeMatrix :=
  List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

theorem matRows_entry {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) (i : Fin a) (j : Fin b) :
    entry (matRows A, i.val, j.val) = (A i j).val := by
  simp [entry, matRows, i.isLt, j.isLt]

theorem columns_eq {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q))
    (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    columns (matRows A, bs, as) = matRows A.transpose := by
  unfold columns cells matRows
  simp only [ha, hb, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  exact matRows_entry A j i

abbrev PairOfMatrices := Grid (ℕ × NativeMatrix × NativeMatrix)

def getOperands (x : (PairOfMatrices × ℕ) × ℕ) : ℕ × ℕ × ℕ :=
  (x.1.1.1.1, entry (x.1.1.1.2.1, x.1.2, x.2),
    entry (x.1.1.1.2.2, x.1.2, x.2))

attribute [local fun_prop] poly_entry

private theorem poly_getOperands : Poly getOperands := by
  unfold getOperands
  fun_prop

/-- Pointwise matrix addition, reduced modulo the given nonzero modulus. -/
def add (p : PairOfMatrices) : NativeMatrix :=
  cells (fun x => let a := getOperands x
    if a.1 = 0 then 0 else (a.2.1 + a.2.2) % a.1) p

/-- Pointwise matrix subtraction with canonical residue inputs. -/
def sub (p : PairOfMatrices) : NativeMatrix :=
  cells (fun x => let a := getOperands x
    if a.1 = 0 then 0 else (a.2.1 + a.1 - a.2.2) % a.1) p

theorem poly_add : Poly add := by
  unfold add
  apply poly_cells
  refine Poly.comp (f := fun x : ℕ × ℕ × ℕ => if x.1 = 0 then 0 else (x.2.1 + x.2.2) % x.1)
    ?_ poly_getOperands
  exact Poly.ite_prop (by fun_prop) (by fun_prop) poly_mod_add

theorem poly_sub : Poly sub := by
  unfold sub
  apply poly_cells
  refine Poly.comp
    (f := fun x : ℕ × ℕ × ℕ => if x.1 = 0 then 0 else (x.2.1 + x.1 - x.2.2) % x.1)
    ?_ poly_getOperands
  exact Poly.ite_prop (by fun_prop) (by fun_prop) poly_mod_sub

private theorem cast_modular_sub {q : ℕ} [NeZero q] (a b : ZMod q) :
    (a.val + q - b.val) % q = (a - b).val := by
  have hle : b.val ≤ a.val + q := by
    have hb := ZMod.val_lt b
    omega
  rw [← ZMod.val_natCast]
  congr 1
  rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
    ZMod.natCast_self, add_zero]

theorem add_eq {q a b : ℕ} [NeZero q] (A B : Matrix (Fin a) (Fin b) (ZMod q))
    (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    add ((q, matRows A, matRows B), as, bs) = matRows (A + B) := by
  unfold add cells
  simp only [ha, hb, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  simp [getOperands, entry, NeZero.ne q, matRows, i.isLt, j.isLt, ZMod.val_add]

theorem sub_eq {q a b : ℕ} [NeZero q] (A B : Matrix (Fin a) (Fin b) (ZMod q))
    (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    sub ((q, matRows A, matRows B), as, bs) = matRows (A - B) := by
  unfold sub cells
  simp only [ha, hb, map_range_eq_ofFn]
  congr 1
  funext i
  congr 1
  funext j
  simp [getOperands, entry, NeZero.ne q, matRows, i.isLt, j.isLt, cast_modular_sub]

/-- Clocks for the image rows, gadget width, and expanded input rows. -/
abbrev GateEnv := ℕ × Str × Str × Str
abbrev Wire := NativeMatrix × NativeMatrix × Bool
abbrev State := GateEnv × List Wire

def zeroRows (d : Grid Unit) : NativeMatrix := cells (fun _ => 0) d

theorem poly_zeroRows : Poly zeroRows := by
  unfold zeroRows
  apply poly_cells
  fun_prop

def fallback (env : GateEnv) : Wire :=
  (zeroRows ((), env.2.1, env.2.2.1), zeroRows ((), env.2.2.2, env.2.2.1), false)

attribute [local fun_prop] poly_zeroRows poly_columns poly_add poly_sub poly_gadgetRows
  poly_inverseRows poly_modularMatrixMul

theorem poly_fallback : Poly fallback := by
  unfold fallback
  fun_prop

attribute [local fun_prop] poly_fallback

def nand (p : GateEnv × Wire × Wire) : Wire :=
  let q := p.1.1
  let rows := p.1.2.1
  let cols := p.1.2.2.1
  let expanded := p.1.2.2.2
  let L := p.2.1
  let R := p.2.2
  let G := gadgetRows (q, rows, cols)
  let D := columns (inverseRows ((q, rows, R.1), cols, cols), cols, cols)
  let BH := modularMatrixMul (q, L.1, D)
  let HH := modularMatrixMul (q, L.2.1, D)
  let Z := zeroRows ((), expanded, cols)
  let Hright := if L.2.2 then R.2.1 else Z
  (sub ((q, G, BH), rows, cols), sub ((q, Z, add ((q, HH, Hright), expanded, cols)), expanded, cols),
    !(L.2.2 && R.2.2))

theorem poly_nand : Poly nand := by
  unfold nand
  dsimp
  fun_prop

theorem zeroRows_eq {q a b : ℕ} (as bs : Str) (ha : as.length = a) (hb : bs.length = b) :
    zeroRows ((), as, bs) = matRows (0 : Matrix (Fin a) (Fin b) (ZMod q)) := by
  unfold zeroRows cells matRows
  simp [ha, hb]

theorem mul_eq {q a b c : ℕ} [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) (B : Matrix (Fin b) (Fin c) (ZMod q))
    (bs cs : Str) (hb : bs.length = b) (hc : cs.length = c) :
    modularMatrixMul (q, matRows A, columns (matRows B, cs, bs)) = matRows (A * B) := by
  rw [columns_eq B bs cs hb hc]
  exact modularMatrixMul_val A B

def encodeWire {q n m ell : ℕ} (w : HomEvalNand.EvalWire q n m ell) : Wire :=
  (matRows w.image, matRows w.witness, w.value)

theorem nand_eq {q n m ell : ℕ} [NeZero q] (hq : 1 < q)
    (l r : HomEvalNand.EvalWire q n m ell) (ns ms ws : Str)
    (hn : ns.length = n) (hm : ms.length = m) (hw : ws.length = ell * m) :
    nand ((q, ns, ms, ws), encodeWire l, encodeWire r) = encodeWire (l.nand r) := by
  let D := gadgetInv q n m r.image
  have hg : gadgetRows (q, ns, ms) = matRows (gadget q n m) :=
    gadgetRows_eq ns ms hn hm
  have hd : inverseRows ((q, ns, matRows r.image), ms, ms) = matRows D :=
    inverseRows_eq hq r.image ns ms ms hn hm hm
  have hz : zeroRows ((), ws, ms) = matRows (0 : Matrix (Fin (ell * m)) (Fin m) (ZMod q)) :=
    zeroRows_eq ws ms hw hm
  dsimp only [nand, encodeWire, HomEvalNand.EvalWire.nand, HomEvalNand.imageNand]
  rw [hg, hd, mul_eq l.image D ms ms hm hm, mul_eq l.witness D ms ms hm hm, hz]
  rw [sub_eq _ _ ns ms hn hm]
  cases l.value <;> simp [add_eq _ _ ws ms hw hm, sub_eq _ _ ws ms hw hm,
    D, sub_eq_add_neg, neg_add_rev, add_comm]

end NativeNandMachine
end PPSLattice
end NativeNandStepMachine


section MatrixResidueCodec
set_option autoImplicit false

namespace PPSLattice
namespace MatrixResidueCodec

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev Request := ℕ × Str × Str × Str

private theorem poly_clog_two : Poly (Nat.clog 2) := by
  have h : Poly (fun q : ℕ => ((q - 1).bits).length) :=
    Poly.comp (f := List.length) Poly.list_length
      (Poly.comp (f := Nat.bits) (g := fun q : ℕ => q - 1) poly_binaryDigits (by fun_prop))
  exact ⟨h.program.congr _ (fun q => by rw [clog_two_eq_size_pred, Nat.size_eq_bits_len])⟩

private theorem poly_take : Poly (fun x : Str × ℕ => x.1.take x.2) :=
  ⟨PolyProgram.listTake encodeBool false⟩

private theorem poly_drop : Poly (fun x : Str × ℕ => x.1.drop x.2) :=
  ⟨PolyProgram.listDrop encodeBool false⟩

attribute [local fun_prop] poly_clog_two poly_take poly_drop poly_wordValue poly_residueBits

/-- Read a cell in the row-major fixed-width code. Requests carry the row and
column counts as lengths of unary clock lists. Missing bits read as zero. -/
def readCell (p : (Request × ℕ) × ℕ) : ℕ :=
  let width := Nat.clog 2 p.1.1.1
  let colCount := p.1.1.2.2.1.length
  let data := p.1.1.2.2.2
  let row := (data.drop (p.1.2 * (colCount * width))).take (colCount * width)
  Word.value ((row.drop (p.2 * width)).take width)

theorem poly_readCell : Poly readCell := by
  let width : (Request × ℕ) × ℕ → ℕ := fun p => Nat.clog 2 p.1.1.1
  let cols : (Request × ℕ) × ℕ → ℕ := fun p => p.1.1.2.2.1.length
  have hw : Poly width :=
    Poly.comp (f := Nat.clog 2) (g := fun p : (Request × ℕ) × ℕ => p.1.1.1)
      poly_clog_two (by fun_prop)
  have hc : Poly cols := by
    unfold cols
    fun_prop
  have hd : Poly (fun p : (Request × ℕ) × ℕ => p.1.1.2.2.2) := by fun_prop
  have hi : Poly (fun p : (Request × ℕ) × ℕ => p.1.2) := by fun_prop
  have hj : Poly (fun p : (Request × ℕ) × ℕ => p.2) := Poly.snd
  have hlen : Poly (fun p => cols p * width p) :=
    Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hc hw)
  have hoff : Poly (fun p => p.1.2 * (cols p * width p)) :=
    Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hi hlen)
  have hrow := Poly.comp (f := fun x : Str × ℕ => x.1.take x.2) poly_take
    (Poly.pair (Poly.comp (f := fun x : Str × ℕ => x.1.drop x.2) poly_drop (Poly.pair hd hoff)) hlen)
  have hcell := Poly.comp (f := fun x : Str × ℕ => x.1.drop x.2) poly_drop
    (Poly.pair hrow (Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Poly.nat_mul (Poly.pair hj hw)))
  exact Poly.comp (f := Word.value) poly_wordValue
    (Poly.comp (f := fun x : Str × ℕ => x.1.take x.2) poly_take (Poly.pair hcell hw))

/-- Decode all cells, producing the residue matrix as a list of rows. -/
def decode (p : Request) : List (List ℕ) :=
  (List.range p.2.1.length).map fun i =>
    (List.range p.2.2.1.length).map fun j => readCell ((p, i), j)

theorem poly_decode : Poly decode := by
  unfold decode
  apply Poly.list_map
  · apply Poly.list_map
    · exact poly_readCell
    · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)
  · exact Poly.comp (f := fun xs : Str => List.range xs.length) Poly.list_indices (by fun_prop)

/-- Encode a list of rows as a packed fixed-width bit string. -/
def encode (p : ℕ × List (List ℕ)) : Str :=
  p.2.flatMap fun row => row.flatMap fun x => AvoidPlast.fixedBits (Nat.clog 2 p.1) x

theorem poly_encode : Poly encode := by
  unfold encode
  apply Poly.list_flatMap
  · apply Poly.list_flatMap
    · exact Poly.comp (f := fun x : ℕ × ℕ => AvoidPlast.fixedBits (Nat.clog 2 x.1) x.2)
        (g := fun x : ((ℕ × List (List ℕ)) × List ℕ) × ℕ => (x.1.1.1, x.2))
        poly_residueBits (by fun_prop)
    · fun_prop
  · fun_prop

private theorem flatten_length_fixed {α : Type} {a : ℕ}
    (f : Fin a → List α) (w : ℕ) (hf : ∀ i, (f i).length = w) :
    (List.ofFn f).flatten.length = a * w := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, hf, ih _ (fun _ => hf _)]
    rw [Nat.succ_mul, Nat.add_comm]

private theorem flatten_read_fixed {α : Type} {a : ℕ}
    (f : Fin a → List α) (w : ℕ) (hf : ∀ i, (f i).length = w) (i : Fin a) :
    ((List.ofFn f).flatten.drop (i.val * w)).take w = f i := by
  induction a with
  | zero => exact Fin.elim0 i
  | succ a ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [← hf 0]
    · rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← hf 0,
        List.drop_left, hf 0]
      exact ih _ (fun k => hf k.succ) j

private theorem length_fixedBits (w v : ℕ) : (AvoidPlast.fixedBits w v).length = w := by
  simp [AvoidPlast.fixedBits]

private theorem length_encVec (q b : ℕ) (v : Fin b → ZMod q) :
    (encVec q v).length = b * Nat.clog 2 q := by
  exact flatten_length_fixed _ _ (fun _ => length_fixedBits _ _)

theorem encode_matrix {q a b : ℕ} (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encode (q, List.ofFn (fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val)) =
      encMat q A := by
  unfold encode encMat encVec
  simp [List.flatMap, List.map_ofFn, Function.comp_def]

theorem readCell_matrix {q a b : ℕ} [NeZero q] (A : Matrix (Fin a) (Fin b) (ZMod q))
    (rs cs : Str) (_hrs : rs.length = a) (hcs : cs.length = b) (i : Fin a) (j : Fin b) :
    readCell (((q,rs,cs,encMat q A), i.val), j.val) = (A i j).val := by
  simp only [readCell, hcs, encMat]
  rw [flatten_read_fixed (fun i : Fin a => encVec q (A i)) _ (fun _ => length_encVec q b _) i]
  unfold encVec
  rw [flatten_read_fixed (fun j : Fin b => AvoidPlast.fixedBits (Nat.clog 2 q) (A i j).val)
    _ (fun _ => length_fixedBits _ _) j]
  exact wordValue_fixedBits _ _ ((ZMod.val_lt _).trans_le (Nat.le_pow_clog (show 1 < 2 by decide) q))

/-- Decoding a packed matrix returns its canonical residue representatives. -/
theorem decode_matrix {q a b : ℕ} [NeZero q] (A : Matrix (Fin a) (Fin b) (ZMod q))
    (rs cs : Str) (hrs : rs.length = a) (hcs : cs.length = b) :
    decode (q, rs, cs, encMat q A) =
      List.ofFn fun i : Fin a => List.ofFn fun j : Fin b => (A i j).val := by
  have hRange {α : Type} (n : ℕ) (f : ℕ → α) :
      (List.range n).map f = List.ofFn fun i : Fin n => f i := by
    apply List.ext_getElem <;> simp
  unfold decode
  simp only [hrs, hcs, hRange]
  congr 1
  funext i
  congr 1
  funext j
  exact readCell_matrix A rs cs hrs hcs i j

end MatrixResidueCodec
end PPSLattice
end MatrixResidueCodec


section Hybrid56NativeWire
set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace PPSLattice.Hybrid56NativeWire

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.NativeNandMachine (matRows)
open PPSLattice.GadgetMatrixMachine (NativeMatrix)

abbrev Request := ℕ × Str × Str × Str × Str
abbrev Blocks := NativeMatrix × NativeMatrix × List ℕ × List ℕ

private theorem natTake_poly : Poly (fun p : List ℕ × ℕ => p.1.take p.2) :=
  ⟨PolyProgram.listTake enc (0 : ℕ)⟩

private theorem natDrop_poly : Poly (fun p : List ℕ × ℕ => p.1.drop p.2) :=
  ⟨PolyProgram.listDrop enc (0 : ℕ)⟩

def packedMatrix (p : Request) : NativeMatrix :=
  MatrixResidueCodec.decode (p.1,p.2.1,p.2.2.1++p.2.2.2.1,
    (BeyondDS.untup p.2.2.2.2).getD 0 [])

def packedSyndrome (p : Request) : List ℕ :=
  (MatrixResidueCodec.decode (p.1,[false],p.2.2.1++p.2.2.2.1,
    (BeyondDS.untup p.2.2.2.2).getD 1 [])).getD 0 []

def split (p : Request) : Blocks :=
  let a := p.2.2.1.length
  let M := packedMatrix p
  let c := packedSyndrome p
  (M.map (·.take a),M.map (·.drop a),c.take a,c.drop a)

theorem split_poly : Poly split := by
  let plen (p : Request) := p.2.2.1.length
  have hLen : Poly plen := by unfold plen; fun_prop
  have hCols : Poly (fun p : Request => p.2.2.1++p.2.2.2.1) := by fun_prop
  have hFields : Poly (fun p : Request => BeyondDS.untup p.2.2.2.2) :=
    Poly.comp (f:=BeyondDS.untup) untupleBits_poly (by fun_prop)
  have hField (i : ℕ) := Poly.list_getD_comp [] hFields (Automatic.Poly.const i)
  have hM : Poly packedMatrix := Poly.comp (f:=MatrixResidueCodec.decode) MatrixResidueCodec.poly_decode
    (Poly.pair Poly.fst (Poly.pair (by fun_prop) (Poly.pair hCols (hField 0))))
  have hVec : Poly (fun p : Request => MatrixResidueCodec.decode
      (p.1,[false],p.2.2.1++p.2.2.2.1,(BeyondDS.untup p.2.2.2.2).getD 1 [])) :=
    Poly.comp MatrixResidueCodec.poly_decode
      (Poly.pair Poly.fst (Poly.pair (Automatic.Poly.const [false]) (Poly.pair hCols (hField 1))))
  have hc : Poly packedSyndrome := Poly.list_getD_comp [] hVec (Automatic.Poly.const 0)
  have hT : Poly (fun p : Request × List ℕ => p.2.take (plen p.1)) :=
    Poly.comp natTake_poly (Poly.pair Poly.snd (Poly.comp hLen Poly.fst))
  have hD : Poly (fun p : Request × List ℕ => p.2.drop (plen p.1)) :=
    Poly.comp natDrop_poly (Poly.pair Poly.snd (Poly.comp hLen Poly.fst))
  exact Poly.pair (Poly.list_map hT hM) (Poly.pair (Poly.list_map hD hM)
    (Poly.pair (Poly.comp natTake_poly (Poly.pair hc hLen))
      (Poly.comp natDrop_poly (Poly.pair hc hLen))))

private theorem encMat_one {q a : ℕ} (c : Fin a → ZMod q) :
    encMat q (Matrix.of (fun _ : Fin 1 => c)) = encVec q c := by
  simp [encMat,List.ofFn_succ]
  rfl

private theorem take_ofFn_add {α : Type} {a b : ℕ} (f : Fin (a+b) → α) :
    (List.ofFn f).take a = List.ofFn (fun i : Fin a => f (Fin.castAdd b i)) := by
  rw [List.ofFn_add]
  exact List.take_left' List.length_ofFn

private theorem drop_ofFn_add {α : Type} {a b : ℕ} (f : Fin (a+b) → α) :
    (List.ofFn f).drop a = List.ofFn (fun i : Fin b => f (Fin.natAdd a i)) := by
  rw [List.ofFn_add]
  exact List.drop_left' List.length_ofFn

/-- Split the actual mission wire. Matrix columns and syndrome coordinates
use the same split point, even when either column block has width zero. -/
theorem split_lwe56Wire {q n a b : ℕ} [NeZero q]
    (r A B : Str) (hr : r.length = n) (hA : A.length = a) (hB : B.length = b)
    (z : LWESamplePair q n (a+b)) :
    let w := lweSplit q n a b z
    split (q,r,A,B,lwe56Wire q z) =
      (matRows w.1, matRows w.2.1, List.ofFn (fun i => (w.2.2.1 i).val),
        List.ofFn (fun j => (w.2.2.2 j).val)) := by
  have hAB : (A++B).length = a+b := by simp [hA,hB]
  have hT := BeyondDS.untup_tup_checked [encMat q z.1,encVec q z.2]
  have hm : packedMatrix (q,r,A,B,lwe56Wire q z) =
      List.ofFn (fun i : Fin n => List.ofFn fun j : Fin (a+b) => (z.1 i j).val) := by
    unfold packedMatrix lwe56Wire
    dsimp only
    rw [hT]
    exact MatrixResidueCodec.decode_matrix z.1 r (A++B) hr hAB
  have hc : packedSyndrome (q,r,A,B,lwe56Wire q z) =
      List.ofFn (fun j : Fin (a+b) => (z.2 j).val) := by
    unfold packedSyndrome lwe56Wire
    dsimp only
    rw [hT]
    change (MatrixResidueCodec.decode (q,[false],A++B,encVec q z.2)).getD 0 [] = _
    rw [← encMat_one z.2, MatrixResidueCodec.decode_matrix _ [false] (A++B) rfl hAB]
    simp [List.ofFn_succ]
  dsimp only
  unfold split
  dsimp only
  rw [hm,hc,hA,List.map_ofFn,List.map_ofFn]
  simp only [Function.comp_def,take_ofFn_add,drop_ofFn_add]
  rfl

end PPSLattice.Hybrid56NativeWire
end Hybrid56NativeWire


section Hybrid56NativeShift
set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace PPSLattice.Hybrid56NativeWire

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GadgetMatrixMachine
open PPSLattice.NativeNandMachine (matRows matRows_entry)

abbrev ShiftInput := Grid (ℕ × NativeMatrix × NativeMatrix × Str × Str)

/-- Add the recipient's Kronecker gadget shift directly in the native residue
matrix representation. Widths enter through clock lengths. -/
def shiftCell (p : (ShiftInput × ℕ) × ℕ) : ℕ :=
  let data := p.1.1.1
  let q := data.1
  let M := data.2.1
  let G := data.2.2.1
  let m := data.2.2.2.1.length
  let bits := data.2.2.2.2
  let row := p.1.2
  let col := p.2
  let g := if bits.getD (col / m) false then entry (G,row,col % m) else 0
  (entry (M,row,col)+g) % q

theorem shiftCell_poly : Poly shiftCell := by
  let data (p : (ShiftInput × ℕ) × ℕ) := p.1.1.1
  let col (p : (ShiftInput × ℕ) × ℕ) := p.2
  let row (p : (ShiftInput × ℕ) × ℕ) := p.1.2
  let m (p : (ShiftInput × ℕ) × ℕ) := (data p).2.2.2.1.length
  let bits (p : (ShiftInput × ℕ) × ℕ) := (data p).2.2.2.2
  have hM : Poly (fun p : (ShiftInput × ℕ) × ℕ => entry ((data p).2.1,row p,col p)) :=
    Poly.comp (f:=entry) poly_entry (by dsimp [data,row,col]; fun_prop)
  have hG : Poly (fun p : (ShiftInput × ℕ) × ℕ => entry ((data p).2.2.1,row p,col p % m p)) :=
    Poly.comp (f:=entry) poly_entry (by dsimp [data,row,col,m]; fun_prop)
  have hDiv : Poly (fun x : ℕ × ℕ => x.1/x.2) := ⟨PolyProgram.natDiv⟩
  have hPos := Poly.comp (f:=fun x : ℕ × ℕ => x.1/x.2) hDiv
    (show Poly (fun p : (ShiftInput × ℕ) × ℕ => (col p,m p)) by dsimp [col,m,data]; fun_prop)
  have hBit : Poly (fun p : (ShiftInput × ℕ) × ℕ => (bits p).getD (col p/m p) false) :=
    Poly.list_getD_comp false (by dsimp [bits,data]; fun_prop) hPos
  have hTest : Poly (fun p : (ShiftInput × ℕ) × ℕ => decide ((bits p).getD (col p/m p) false = true)) := by
    simpa using hBit
  have hSel := Poly.ite_prop hTest hG (Automatic.Poly.const (0:ℕ))
  have hSum := Poly.comp Poly.nat_add (Poly.pair hM hSel)
  have hQ : Poly (fun p : (ShiftInput × ℕ) × ℕ => p.1.1.1.1) := by fun_prop
  exact Poly.comp (f:=fun k : ℕ × ℕ => k.1 % k.2) poly_mod (Poly.pair hSum hQ)

def shiftRows : ShiftInput → NativeMatrix := cells shiftCell

theorem shiftRows_poly : Poly shiftRows := poly_cells shiftCell_poly

private theorem split_factors {ell m : ℕ} (j : Fin (ell*m)) :
    j.val / m = (finProdFinEquiv.symm j).1.val ∧ j.val % m = (finProdFinEquiv.symm j).2.val := by
  let p : Fin ell × Fin m := finProdFinEquiv.symm j
  have hm : 0 < m := p.2.isLt.pos
  have hj : j.val = p.2.val+m*p.1.val := by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply j]
    rfl
  constructor
  · change j.val / m = p.1.val
    rw [hj,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt p.2.isLt,zero_add]
  · change j.val % m = p.2.val
    rw [hj,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.isLt]

private theorem range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

theorem shiftRows_eq {q n m ell : ℕ} [NeZero q] (M : Matrix (Fin n) (Fin (ell*m)) (ZMod q))
    (rows cols gadgetWidth bits : Str) (hr : rows.length = n) (hc : cols.length = ell*m)
    (hg : gadgetWidth.length = m) :
    shiftRows ((q,matRows M,matRows (gadget q n m),gadgetWidth,bits),rows,cols) =
      matRows (M + kronG q n m ell bits) := by
  unfold shiftRows cells
  simp only [hr,hc,range_eq_ofFn]
  change List.ofFn _ = List.ofFn _
  congr 1
  funext i
  congr 1
  funext j
  have hSplit := split_factors j
  unfold shiftCell
  dsimp only
  rw [hg,hSplit.1,hSplit.2,matRows_entry,matRows_entry]
  rw [Matrix.add_apply,ZMod.val_add]
  unfold kronG
  simp only [Matrix.of_apply]
  cases bits.getD (finProdFinEquiv.symm j).1.val false <;> simp

abbrev LiftRequest := Request × Str × Str × Bool

/-- Decode an actual LWE wire and build the public CRS and latent responses
in the stock polynomial-time residue format. -/
def liftWire (p : LiftRequest) : Str × NativeMatrix × List ℕ × List ℕ :=
  let blocks := split p.1
  let q := p.1.1
  let row := p.1.2.1
  let col := p.1.2.2.1
  let m := p.2.1
  let bits := p.2.2.1
  let payload := p.2.2.2
  let G := gadgetRows (q,row,m)
  let crs := MatrixResidueCodec.encode (q,shiftRows ((q,blocks.1,G,m,bits),row,col))
  (crs,blocks.2.1,blocks.2.2.1,if payload then blocks.2.2.2 else blocks.2.2.2.map (fun _ => 0))

theorem liftWire_poly : Poly liftWire := by
  have hSplit : Poly (fun p : LiftRequest => split p.1) := Poly.comp (f:=split) split_poly Poly.fst
  have hM := Poly.comp Poly.fst hSplit
  have hPm := Poly.comp (by fun_prop : Poly (fun p : Blocks => p.2.1)) hSplit
  have hc := Poly.comp (by fun_prop : Poly (fun p : Blocks => p.2.2.1)) hSplit
  have hu := Poly.comp (by fun_prop : Poly (fun p : Blocks => p.2.2.2)) hSplit
  have hG := Poly.comp (f:=gadgetRows) poly_gadgetRows
    (show Poly (fun p : LiftRequest => (p.1.1,p.1.2.1,p.2.1)) by fun_prop)
  have hQ : Poly (fun p : LiftRequest => p.1.1) := by fun_prop
  have hBits : Poly (fun p : LiftRequest => (p.2.1,p.2.2.1)) := by fun_prop
  have hDims : Poly (fun p : LiftRequest => (p.1.2.1,p.1.2.2.1)) := by fun_prop
  have hS := Poly.comp (f:=shiftRows) shiftRows_poly
    (Poly.pair (Poly.pair hQ (Poly.pair hM (Poly.pair hG hBits))) hDims)
  have hCrs := Poly.comp (f:=MatrixResidueCodec.encode) MatrixResidueCodec.poly_encode (Poly.pair hQ hS)
  have hZero : Poly (fun p : LiftRequest => (split p.1).2.2.2.map (fun _ => (0:ℕ))) :=
    Poly.list_map (f := fun (_ : LiftRequest) (_ : ℕ) => (0:ℕ)) (Automatic.Poly.const 0) hu
  have hPayload : Poly (fun p : LiftRequest => decide (p.2.2.2 = true)) := by
    simpa using (show Poly (fun p : LiftRequest => p.2.2.2) by fun_prop)
  exact Poly.pair hCrs (Poly.pair hPm (Poly.pair hc (Poly.ite_prop hPayload hu hZero)))

theorem liftWire_lwe56Wire (P : Params) (lam N istar : ℕ) (payload : Bool)
    [NeZero (P.q lam N)] (rn ra rb rm : Str)
    (hn : rn.length = P.n lam N) (ha : ra.length = Nat.clog 2 N * P.m lam N)
    (hb : rb.length = lam) (hm : rm.length = P.m lam N)
    (z : LWESamplePair (P.q lam N) (P.n lam N) (Nat.clog 2 N * P.m lam N+lam)) :
    let w := liftHybrid56Challenge P payload lam N istar (lweSplit _ _ _ _ z)
    liftWire ((P.q lam N,rn,ra,rb,lwe56Wire (P.q lam N) z),rm,encvec N istar,payload) =
      (w.1,matRows w.2.1,List.ofFn (fun j => (w.2.2.1 j).val),List.ofFn (fun j => (w.2.2.2 j).val)) := by
  let d := lweSplit (P.q lam N) (P.n lam N) (Nat.clog 2 N * P.m lam N) lam z
  have hs := split_lwe56Wire rn ra rb hn ha hb z
  have hg := gadgetRows_eq (q:=P.q lam N) rn rm hn hm
  unfold liftWire liftHybrid56Challenge
  dsimp only
  rw [hs,hg]
  change (MatrixResidueCodec.encode (P.q lam N,
    shiftRows ((P.q lam N,matRows d.1,matRows (gadget (P.q lam N) (P.n lam N) (P.m lam N)),rm,
      encvec N istar),rn,ra)),_,_,_) = _
  rw [shiftRows_eq d.1 rn ra rm (encvec N istar) hn ha hm]
  have hc := MatrixResidueCodec.encode_matrix (d.1+kronG (P.q lam N) (P.n lam N) (P.m lam N)
    (Nat.clog 2 N) (encvec N istar))
  change MatrixResidueCodec.encode (P.q lam N,matRows _) = _ at hc
  rw [hc]
  cases payload <;> simp [d,List.map_ofFn,Function.comp_def]

end PPSLattice.Hybrid56NativeWire
end Hybrid56NativeShift


section Hybrid56AffineFinish
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace PPSLattice.Hybrid56NativeWire

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GadgetMatrixMachine
open PPSLattice.NativeNandMachine (matRows matRows_entry)
open scoped BigOperators

private theorem natDiv_poly : Poly (fun x : ℕ × ℕ => x.1/x.2) := ⟨PolyProgram.natDiv⟩

private theorem map_range_eq {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

private theorem valList_getD {q n : ℕ} (a : Fin n → ZMod q) (i : Fin n) :
    (List.ofFn (fun j => (a j).val)).getD i.val 0 = (a i).val := by
  simp [List.getD_eq_getElem?_getD,i.isLt]

def transposeRows : Grid NativeMatrix → NativeMatrix :=
  cells (fun p => entry (p.1.1.1,p.2,p.1.2))

theorem transposeRows_poly : Poly transposeRows :=
  poly_cells (Poly.comp (f:=entry) poly_entry (by fun_prop))

theorem transposeRows_eq {q n m : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q))
    (rn rm : Str) (hn : rn.length = n) (hm : rm.length = m) :
    transposeRows (matRows A,rm,rn) = matRows A.transpose := by
  unfold transposeRows cells
  simp only [hn,hm,map_range_eq]
  change List.ofFn _ = List.ofFn _
  congr 1
  funext j
  congr 1
  funext i
  exact matRows_entry A i j

abbrev ProductInput := ℕ × Str × Str × Str × NativeMatrix × NativeMatrix × List ℕ

/-- Evaluate the bilinear form cᵀH gadgetInv(P) in the residue encoding. -/
def bilinear (p : ProductInput) : List ℕ :=
  let q := p.1
  let rn := p.2.1
  let rm := p.2.2.1
  let rb := p.2.2.2.1
  let H := p.2.2.2.2.1
  let P := p.2.2.2.2.2.1
  let c := p.2.2.2.2.2.2
  let B := inverseRows ((q,rn,P),rm,rb)
  let mid := modularMatrixMul (q,H,transposeRows (B,rb,rm))
  let cols := (List.range rb.length).map fun j =>
    (List.range c.length).map fun i => entry (mid,i,j)
  (modularMatrixMul (q,[c],cols)).getD 0 []

theorem bilinear_poly : Poly bilinear := by
  unfold bilinear
  dsimp only
  have hQ : Poly (fun p : ProductInput => p.1) := Poly.fst
  have hInv := Poly.comp (f:=inverseRows) poly_inverseRows
    (show Poly (fun p : ProductInput =>
      ((p.1,p.2.1,p.2.2.2.2.2.1),p.2.2.1,p.2.2.2.1)) by fun_prop)
  have hB := Poly.comp (f:=transposeRows) transposeRows_poly
    (Poly.pair hInv (show Poly (fun p : ProductInput => (p.2.2.2.1,p.2.2.1)) by fun_prop))
  have hMid := Poly.comp (f:=modularMatrixMul) poly_modularMatrixMul
    (Poly.pair hQ (Poly.pair (show Poly (fun p : ProductInput => p.2.2.2.2.1) by fun_prop) hB))
  let cols (p : ProductInput × NativeMatrix) :=
    (List.range p.1.2.2.2.1.length).map fun j =>
      (List.range p.1.2.2.2.2.2.2.length).map fun i => entry (p.2,i,j)
  have hCols : Poly cols := by
    unfold cols
    apply Poly.list_map
    · apply Poly.list_map
      · exact Poly.comp (f:=entry) poly_entry (by fun_prop)
      · exact Poly.comp (f:=fun w : List ℕ => List.range w.length) Poly.list_indices (by fun_prop)
    · exact Poly.comp (f:=fun w : Str => List.range w.length) Poly.list_indices (by fun_prop)
  have hCols' := Poly.comp (f:=cols) hCols (Poly.pair Poly.identity hMid)
  have hMul := Poly.comp (f:=modularMatrixMul) poly_modularMatrixMul
    (Poly.pair hQ (Poly.pair (show Poly (fun p : ProductInput => [p.2.2.2.2.2.2]) by fun_prop) hCols'))
  exact Poly.list_getD_comp [] hMul (Automatic.Poly.const 0)

theorem bilinear_eq {q n m a b : ℕ} [NeZero q] (hq : 1 < q)
    (rn rm rb : Str) (hn : rn.length = n) (hm : rm.length = m) (hb : rb.length = b)
    (H : Matrix (Fin a) (Fin m) (ZMod q)) (P : Matrix (Fin n) (Fin b) (ZMod q))
    (c : Fin a → ZMod q) :
    bilinear (q,rn,rm,rb,matRows H,matRows P,List.ofFn (fun j => (c j).val)) =
      List.ofFn (fun j : Fin b => (∑ k : Fin a, c k * (H*gadgetInv q n m P) k j).val) := by
  let B := gadgetInv q n m P
  have hInv := inverseRows_eq hq P rn rm rb hn hm hb
  change inverseRows ((q,rn,matRows P),rm,rb) = matRows B at hInv
  unfold bilinear
  dsimp only
  rw [hInv,transposeRows_eq B rm rb hm hb]
  have hMid := modularMatrixMul_val H B
  change modularMatrixMul (q,matRows H,matRows B.transpose) = matRows (H*B) at hMid
  rw [hMid,hb,List.length_ofFn,map_range_eq]
  have hC : (List.ofFn (fun j : Fin b => (List.range a).map fun i =>
      entry (matRows (H*B),i,j.val))) = matRows (H*B).transpose := by
    change List.ofFn _ = List.ofFn _
    congr 1
    funext j
    rw [map_range_eq]
    congr 1
    funext i
    exact matRows_entry (H*B) i j
  rw [hC]
  let C := Matrix.of (fun _ : Fin 1 => c)
  have hOne : matRows C = [List.ofFn (fun j => (c j).val)] := by
    unfold C matRows
    rw [List.ofFn_succ]
    rfl
  have hMul := modularMatrixMul_val C (H*B)
  change modularMatrixMul (q,matRows C,matRows (H*B).transpose) = matRows (C*(H*B)) at hMul
  rw [← hOne,hMul]
  unfold matRows
  rw [List.ofFn_succ]
  rfl

abbrev PadInput := ℕ × Str × List ℕ × List ℕ

def padCell (x : PadInput × ℕ) : Str :=
  let p := x.1
  let j := x.2
  let v := p.2.2.2.getD j 0 + p.1*p.2.2.1.getD j 0
  AvoidPlast.fixedBits (Nat.clog 2 p.1 + p.2.1.length) v

private theorem padCell_poly : Poly padCell := by
  unfold padCell
  dsimp only
  have hw : Poly (fun p : PadInput × ℕ => (p.1.1-1).bits) :=
    Poly.comp (f:=Nat.bits) poly_binaryDigits (by fun_prop)
  have hClock : Poly (fun p : PadInput × ℕ => p.1.2.1) := by fun_prop
  have hV : Poly (fun p : PadInput × ℕ => p.1.2.2.2.getD p.2 0 + p.1.1*p.1.2.2.1.getD p.2 0) := by
    have ha := Poly.list_getD_comp (0:ℕ) (show Poly (fun p : PadInput × ℕ => p.1.2.2.2) by fun_prop) Poly.snd
    have hb := Poly.list_getD_comp (0:ℕ) (show Poly (fun p : PadInput × ℕ => p.1.2.2.1) by fun_prop) Poly.snd
    exact Poly.comp Poly.nat_add (Poly.pair ha (Poly.comp Poly.nat_mul (Poly.pair (by fun_prop) hb)))
  have hRange := Poly.comp (f:=fun w : Str => List.range w.length) Poly.list_indices
    (Poly.comp (f:=fun p : Str × Str => p.1++p.2) Poly.list_append (Poly.pair hw hClock))
  have hBit : Poly (fun p : (PadInput × ℕ) × ℕ =>
      ((p.1.1.2.2.2.getD p.1.2 0)+p.1.1.1*p.1.1.2.2.1.getD p.1.2 0).testBit p.2) :=
    Poly.comp (f:=fun p : ℕ × ℕ => p.1.testBit p.2) poly_testBit (Poly.pair (Poly.comp hV Poly.fst) Poly.snd)
  have hList := Poly.list_map (f:=fun (p : PadInput × ℕ) j =>
    ((p.1.2.2.2.getD p.2 0)+p.1.1*p.1.2.2.1.getD p.2 0).testBit j) hBit hRange
  refine ⟨hList.program.congr _ ?_⟩
  intro p
  simp [AvoidPlast.fixedBits,Nat.size_eq_bits_len,clog_two_eq_size_pred]

def pad (x : PadInput) : Str :=
  (List.range x.2.2.2.length).flatMap fun j => padCell (x,j)

theorem pad_poly : Poly pad := by
  unfold pad
  exact Poly.list_flatMap padCell_poly
    (Poly.comp (f:=fun w : List ℕ => List.range w.length) Poly.list_indices (by fun_prop))

theorem pad_eq {q : ℕ} (clock : Str) (r : List ℕ) (a : List (ZMod q)) :
    pad (q,clock,r,a.map ZMod.val) = encElems q clock.length 0 r a := by
  unfold pad padCell encElems
  rw [List.length_map,List.flatMap]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j hl hr
    have ha : j < a.length := by simpa using hl
    simp [List.getD_eq_getElem?_getD,ha]

end PPSLattice.Hybrid56NativeWire
end Hybrid56AffineFinish


section Hybrid56AffineOutput
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.Hybrid56NativeWire

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GadgetMatrixMachine
open PPSLattice.NativeNandMachine (matRows matRows_entry)
open scoped BigOperators

abbrev ResidualInput := ℕ × Str × List ℕ × List ℕ × List ℕ × List ℕ

def residualCell (x : ResidualInput × ℕ) : ℕ :=
  let (p,j) := x
  let (q,_,bilinear,et,tg,u) := p
  (((bilinear.getD j 0 + et.getD j 0 + tg.getD j 0) % q)+q-u.getD j 0) % q

theorem residualCell_poly : Poly residualCell := by
  unfold residualCell
  dsimp only
  have get {f : ResidualInput × ℕ → List ℕ} (h : Poly f) :
    Poly (fun p : ResidualInput × ℕ => (f p).getD p.2 0) := Poly.list_getD_comp 0 h Poly.snd
  have hd := get (show Poly (fun p : ResidualInput × ℕ => p.1.2.2.1) by fun_prop)
  have he := get (show Poly (fun p : ResidualInput × ℕ => p.1.2.2.2.1) by fun_prop)
  have ht := get (show Poly (fun p : ResidualInput × ℕ => p.1.2.2.2.2.1) by fun_prop)
  have hu := get (show Poly (fun p : ResidualInput × ℕ => p.1.2.2.2.2.2) by fun_prop)
  have hq : Poly (fun p : ResidualInput × ℕ => p.1.1) := by fun_prop
  have ha := Poly.comp Poly.nat_add (Poly.pair (Poly.comp Poly.nat_add (Poly.pair hd he)) ht)
  have hm := Poly.comp poly_mod (Poly.pair ha hq)
  exact Poly.comp (f:=fun p : ℕ × ℕ × ℕ => (p.2.1+p.1-p.2.2)%p.1)
    (by fun_prop) (Poly.pair hq (Poly.pair hm hu))

def residual (p : ResidualInput) : List ℕ :=
  (List.range p.2.1.length).map (fun j => residualCell (p,j))

theorem residual_poly : Poly residual :=
  Poly.list_map residualCell_poly
    (Poly.comp (f:=fun w : Str => List.range w.length) Poly.list_indices (by fun_prop))

private theorem affine_residue_eq {q : ℕ} [NeZero q] (x e t u : ZMod q) :
    (((x.val+e.val+t.val)%q)+q-u.val)%q = (x+e+t-u).val := by
  have hZ : (x+e+t).val = (x.val+e.val+t.val)%q := by simp [ZMod.val_add,Nat.mod_add_mod]
  rw [← hZ, ← ZMod.val_natCast]
  have hu : u.val ≤ (x+e+t).val+q := (ZMod.val_lt u).le.trans (Nat.le_add_left ..)
  rw [Nat.cast_sub hu, Nat.cast_add]
  simp

theorem residual_eq {q b : ℕ} [NeZero q] (clock : Str) (hc : clock.length = b)
    (x e t u : Fin b → ZMod q) :
    residual (q,clock,List.ofFn (fun j => (x j).val),List.ofFn (fun j => (e j).val),
      List.ofFn (fun j => (t j).val),List.ofFn (fun j => (u j).val)) =
      List.ofFn (fun j => (x j+e j+t j-u j).val) := by
  unfold residual
  simp only [hc,map_range_eq]
  congr 1
  funext j
  unfold residualCell
  simp only [valList_getD]
  exact affine_residue_eq (x j) (e j) (t j) (u j)

private theorem prodIndex_factors {n m : ℕ} (j : Fin (n*m)) :
    j.val / m = (finProdFinEquiv.symm j).1.val ∧ j.val % m = (finProdFinEquiv.symm j).2.val := by
  let p : Fin n × Fin m := finProdFinEquiv.symm j
  have hm : 0 < m := p.2.isLt.pos
  have hj : j.val = p.2.val+m*p.1.val := by
    conv_lhs => rw [← finProdFinEquiv.apply_symm_apply j]
    rfl
  constructor
  · change j.val / m = p.1.val
    rw [hj,Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt p.2.isLt,zero_add]
  · change j.val % m = p.2.val
    rw [hj,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.isLt]

def flattenedRows (p : NativeMatrix × Str × Str) : List ℕ :=
  let dim := p.2.2.length
  let indices := List.range ((p.2.1.flatMap fun _ => p.2.2).length)
  indices.map fun j => entry (p.1,j/dim,j%dim)

theorem flattenedRows_poly : Poly flattenedRows := by
  unfold flattenedRows
  dsimp only
  have hSize : Poly (fun p : NativeMatrix × Str × Str => p.2.1.flatMap fun _ => p.2.2) :=
    Poly.list_flatMap (by fun_prop : Poly (fun p : (NativeMatrix × Str × Str) × Bool => p.1.2.2)) (by fun_prop)
  have hIndices := Poly.comp (f:=fun w : Str => List.range w.length) Poly.list_indices hSize
  have hArgs : Poly (fun p : (NativeMatrix × Str × Str) × ℕ => (p.2,p.1.2.2.length)) := by fun_prop
  have hd := Poly.comp natDiv_poly hArgs
  have hm := Poly.comp poly_mod hArgs
  have hEntry := Poly.comp (f:=entry) poly_entry
    (Poly.pair (show Poly (fun p : (NativeMatrix × Str × Str) × ℕ => p.1.1) by fun_prop) (Poly.pair hd hm))
  exact Poly.list_map hEntry hIndices

theorem flattenedRows_eq {q a b : ℕ} (P : Matrix (Fin a) (Fin b) (ZMod q))
    (ra rb : Str) (ha : ra.length = a) (hb : rb.length = b) :
    flattenedRows (matRows P,ra,rb) =
      List.ofFn (fun j : Fin (a*b) => (P (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).val) := by
  have hlen : (ra.flatMap (fun _ => rb)).length = a*b := by
    rw [← ha,← hb]
    induction ra with
    | nil => simp
    | cons b rs ih => simp [Nat.succ_mul,Nat.add_comm]
  unfold flattenedRows
  simp only [hlen,hb,map_range_eq]
  congr 1
  funext j
  rw [(prodIndex_factors j).1,(prodIndex_factors j).2,matRows_entry]

abbrev SignalInput := ℕ × Str × List ℕ × Str

def signalCell (p : SignalInput × ℕ) : Bool :=
  let (q,_,tg,mu) := p.1
  xor (decide (((4*(tg.getD p.2 0)+q)/(2*q))%2 = 1)) (mu.getD p.2 false)

theorem signalCell_poly : Poly signalCell := by
  unfold signalCell
  dsimp only
  have ht := Poly.list_getD_comp (0:ℕ) (show Poly (fun p : SignalInput × ℕ => p.1.2.2.1) by fun_prop) Poly.snd
  have hmu := Poly.list_getD_comp false (show Poly (fun p : SignalInput × ℕ => p.1.2.2.2) by fun_prop) Poly.snd
  have hq : Poly (fun p : SignalInput × ℕ => p.1.1) := by fun_prop
  have hArgs : Poly (fun p : SignalInput × ℕ => (p.1.1,p.1.2.2.1.getD p.2 0)) := Poly.pair hq ht
  have hDiv : Poly (fun p : ℕ × ℕ => (4*p.2+p.1)/(2*p.1)) :=
    Poly.comp (f:=fun p : ℕ × ℕ => p.1/p.2) natDiv_poly
      (show Poly (fun p : ℕ × ℕ => (4*p.2+p.1,2*p.1)) by fun_prop)
  have hBit := Poly.comp (f:=fun n : ℕ => decide (n%2=1)) (by fun_prop) (Poly.comp hDiv hArgs)
  have hx : Poly (fun p : Bool × Bool => xor p.1 p.2) := by
    refine ⟨(Poly.ite_prop (show Poly (fun p : Bool × Bool => decide (p.1 = true)) by
      simpa using (Poly.fst : Poly (fun p : Bool × Bool => p.1)))
      (Poly.comp Poly.bool_not Poly.snd) Poly.snd).program.congr _ ?_⟩
    rintro ⟨a,b⟩
    cases a <;> cases b <;> rfl
  exact Poly.comp (f:=fun p : Bool × Bool => xor p.1 p.2) hx (Poly.pair hBit hmu)

def signal (p : SignalInput) : Str :=
  (List.range p.2.1.length).map (fun i => signalCell (p,i))

theorem signal_poly : Poly signal :=
  Poly.list_map signalCell_poly
    (Poly.comp (f:=fun w : Str => List.range w.length) Poly.list_indices (by fun_prop))

theorem signal_eq {q b : ℕ} (clock mu : Str) (hc : clock.length = b) (t : Fin b → ZMod q) :
    signal (q,clock,List.ofFn (fun i => (t i).val),mu) =
      List.ofFn (fun j => xor (round2 (t j)) (mu.getD j.val false)) := by
  unfold signal
  simp only [hc,map_range_eq]
  congr 1
  funext j
  simp [signalCell,round2]

end PPSLattice.Hybrid56NativeWire
end Hybrid56AffineOutput


section Hybrid56AffineWire
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.Hybrid56NativeWire

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GadgetMatrixMachine
open PPSLattice.NativeNandMachine (matRows)
open scoped BigOperators

abbrev AffineInput := ProductInput × (List ℕ × List ℕ × List ℕ) × Str × List ℕ

/-- Native output assembly for a decoded LWE challenge, a homomorphic response,
and three independently supplied finite randomizer vectors. -/
def affineWire (x : AffineInput) : Str :=
  let (p,noise,mu,padding) := x
  let (q,rn,_,rb,_,Pm,c) := p
  let (u,et,tg) := noise
  let d := residual (q,rb,bilinear p,et,tg,u)
  let entries := c ++ flattenedRows (Pm,rn,rb) ++ d
  pad (q,rb,padding,entries) ++ signal (q,rb,tg,mu)

theorem affineWire_poly : Poly affineWire := by
  have hQ : Poly (fun x : AffineInput => x.1.1) := by fun_prop
  have hb : Poly (fun x : AffineInput => x.1.2.2.2.1) := by fun_prop
  have hu : Poly (fun x : AffineInput => x.2.1.1) := by fun_prop
  have he : Poly (fun x : AffineInput => x.2.1.2.1) := by fun_prop
  have ht : Poly (fun x : AffineInput => x.2.1.2.2) := by fun_prop
  have hB : Poly (fun x : AffineInput => bilinear x.1) := Poly.comp (f:=bilinear) bilinear_poly Poly.fst
  have hRes := Poly.comp (f:=residual) residual_poly
    (Poly.pair hQ (Poly.pair hb (Poly.pair hB (Poly.pair he (Poly.pair ht hu)))))
  have hC : Poly (fun x : AffineInput => x.1.2.2.2.2.2.2) := by fun_prop
  have hP := Poly.comp (f:=flattenedRows) flattenedRows_poly
    (show Poly (fun x : AffineInput => (x.1.2.2.2.2.2.1,x.1.2.1,x.1.2.2.2.1)) by fun_prop)
  have hPref := Poly.comp (f:=fun a : List ℕ × List ℕ => a.1++a.2) Poly.list_append (Poly.pair hC hP)
  have hList := Poly.comp (f:=fun a : List ℕ × List ℕ => a.1++a.2) Poly.list_append (Poly.pair hPref hRes)
  have hPadding : Poly (fun x : AffineInput => x.2.2.2) := by fun_prop
  have hPrefix := Poly.comp (f:=pad) pad_poly (Poly.pair hQ (Poly.pair hb (Poly.pair hPadding hList)))
  have hMu : Poly (fun x : AffineInput => x.2.2.1) := by fun_prop
  have hSignal := Poly.comp (f:=signal) signal_poly (Poly.pair hQ (Poly.pair hb (Poly.pair ht hMu)))
  exact Poly.comp (f:=fun a : Str × Str => a.1++a.2) Poly.list_append (Poly.pair hPrefix hSignal)

/-- Deterministic raw Figure 1 assembly used by the adaptive LWE key sampler
after sampling one tag, smudging and padding vector. -/
def nativeAffineRaw56 (P : Params) (H : HomEval)
    (lam N istar : ℕ) (crs : Str) (S : Finset ℕ) (latent : HalfProjection P lam N)
    (mu : Str) (tg et : Fin lam → ZMod (P.q lam N))
    (r : Fin (Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam) → ℕ) : Str :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N*m
  let A := decMat q n a crs
  let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
  let Pm := latent.1
  let c := latent.2.1
  let u := latent.2.2
  let d : Fin lam → ZMod q := fun j =>
    (∑ k : Fin a, c k * (HS * gadgetInv q n m Pm) k j) + et j + tg j - u j
  let h := List.ofFn fun j : Fin lam => xor (round2 (tg j)) (mu.getD j.val false)
  encElems q lam 0 (List.ofFn r)
    (List.ofFn c ++ List.ofFn (fun t : Fin (n*lam) =>
      Pm (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) ++ List.ofFn d) ++ h

theorem affineWire_eq (P : Params) (H : HomEval) (lam N istar : ℕ)
    (crs : Str) (S : Finset ℕ) (z : HalfProjection P lam N) (mu : Str)
    (tg et : Fin lam → ZMod (P.q lam N))
    (r : Fin (Nat.clog 2 N*P.m lam N+P.n lam N*lam+lam) → ℕ)
    (rn rm rb : Str) (hn : rn.length = P.n lam N) (hm : rm.length = P.m lam N) (hb : rb.length = lam)
    (hq : 1 < P.q lam N) :
    let q := P.q lam N
    let n := P.n lam N
    let m := P.m lam N
    let A := decMat q n (Nat.clog 2 N*m) crs
    let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
    let p : ProductInput := (q,rn,rm,rb,matRows HS,matRows z.1,List.ofFn (fun j => (z.2.1 j).val))
    affineWire (p,(List.ofFn (fun j => (z.2.2 j).val),List.ofFn (fun j => (et j).val),
      List.ofFn (fun j => (tg j).val)),mu,List.ofFn r) = nativeAffineRaw56 P H lam N istar crs S z mu tg et r := by
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N*m
  let B := z.1
  let c := z.2.1
  let u := z.2.2
  let HS := H.evalFX q n m (Nat.clog 2 N) (decMat q n a crs) (memCircuit N S) (encvec N istar)
  let x : Fin lam → ZMod q := fun j => ∑ k : Fin a, c k * (HS * gadgetInv q n m B) k j
  let d : Fin lam → ZMod q := fun j => x j+et j+tg j-u j
  let full := List.ofFn c ++
    List.ofFn (fun j : Fin (n*lam) => B (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) ++
    List.ofFn d
  have hq' : 1 < q := hq
  letI : NeZero q := ⟨by omega⟩
  change affineWire ((q,rn,rm,rb,matRows HS,matRows B,List.ofFn (fun j => (c j).val)),
    (List.ofFn (fun j => (u j).val),List.ofFn (fun j => (et j).val),List.ofFn (fun j => (tg j).val)),
    mu,List.ofFn r) =
      encElems q lam 0 (List.ofFn r) full ++ List.ofFn (fun j => xor (round2 (tg j)) (mu.getD j.val false))
  unfold affineWire
  dsimp only
  rw [bilinear_eq hq' rn rm rb hn hm hb,flattenedRows_eq B rn rb hn hb,signal_eq rb mu hb tg]
  change pad (q,rb,List.ofFn r,
    List.ofFn (fun j => (c j).val) ++ List.ofFn (fun j : Fin (n*lam) =>
      (B (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).val) ++
        residual (q,rb,List.ofFn (fun j => (x j).val),List.ofFn (fun j => (et j).val),
          List.ofFn (fun j => (tg j).val),List.ofFn (fun j => (u j).val))) ++ _ = _
  rw [residual_eq rb hb x et tg u]
  have hFull : full.map ZMod.val =
      List.ofFn (fun j => (c j).val) ++ List.ofFn (fun j : Fin (n*lam) =>
        (B (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).val) ++ List.ofFn (fun j => (d j).val) := by
    simp [full,List.map_ofFn,Function.comp_def]
  change pad (q,rb,List.ofFn r,_) ++ _ = _
  rw [← hFull,pad_eq,hb]

end PPSLattice.Hybrid56NativeWire
end Hybrid56AffineWire
end FILE_Hybrid56CanonicalRuntime

section FILE_UniformModulo
open scoped BigOperators
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem sum_periods (m : ℕ) (hm : 0 < m) (f : Fin m → ℝ) (periods : ℕ) :
    (∑ i ∈ Finset.range (m * periods), f ⟨i % m, Nat.mod_lt i hm⟩) =
      (periods : ℝ) * ∑ j : Fin m, f j := by
  have base : (∑ i ∈ Finset.range m, f ⟨i % m, Nat.mod_lt i hm⟩) = ∑ j : Fin m, f j := by
    let g (i : ℕ) := f ⟨i % m, Nat.mod_lt i hm⟩
    have hFG : ∀ j : Fin m, g j = f j := fun j => congrArg f (Fin.ext (Nat.mod_eq_of_lt j.isLt))
    calc
      (∑ i ∈ Finset.range m, g i) = ∑ j : Fin m, g j := (Fin.sum_univ_eq_sum_range g m).symm
      _ = _ := Finset.sum_congr rfl (fun _ _ => hFG _)
  induction periods with
  | zero => simp
  | succ periods ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ]
    have shift (i : ℕ) : (m * periods + i) % m = i % m := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    have eq : (∑ i ∈ Finset.range m, f ⟨(m*periods+i) % m, Nat.mod_lt _ hm⟩) = ∑ j : Fin m, f j := by
      rw [← base]
      exact Finset.sum_congr rfl (fun i _ => congrArg f (Fin.ext (shift i)))
    rw [eq, add_mul, one_mul]

private theorem sum_mod_quotient (m D : ℕ) (hm : 0 < m) (f : Fin m → ℝ) :
    (∑ i ∈ Finset.range D, f ⟨i % m, Nat.mod_lt i hm⟩) =
      ((D / m : ℕ) : ℝ) * (∑ j : Fin m, f j) +
        ∑ i ∈ Finset.range (D % m), f ⟨i % m, Nat.mod_lt i hm⟩ := by
  have hD : m * (D / m) + D % m = D := by rw [Nat.add_comm, Nat.mod_add_div]
  rw (occs := [1]) [← hD]
  simp only [Finset.sum_range_add, sum_periods _ hm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg f
  apply Fin.ext
  change (m * (D / m) + i) % m = i % m
  rw [Nat.add_comm, Nat.add_mul_mod_self_left]

/-- Reducing a uniform finite draw modulo `m` changes the mean of any `[0,1]` test by
at most the fraction of input points in the incomplete last block. -/
theorem abs_mean_mod_sub_uniform_le (m D : ℕ) (hm : 0 < m) (hD : 0 < D) (f : Fin m → ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    |(∑ i ∈ Finset.range D, f ⟨i % m, Nat.mod_lt i hm⟩) / D - (∑ j : Fin m, f j) / m| ≤
      ((D % m : ℕ) : ℝ) / D := by
  let U := ∑ j : Fin m, f j
  let R := ∑ i ∈ Finset.range (D % m), f ⟨i % m, Nat.mod_lt i hm⟩
  let A : ℝ := U / m
  have hU0 : 0 ≤ U := Finset.sum_nonneg (fun _ _ => (hf _).1)
  have hU1 : U ≤ (m : ℝ) := by
    calc
      U ≤ ∑ _ : Fin m, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => (hf _).2)
      _ = _ := by simp
  have hR0 : 0 ≤ R := Finset.sum_nonneg (fun _ _ => (hf _).1)
  have hR1 : R ≤ ((D % m : ℕ) : ℝ) := by
    calc
      R ≤ ∑ _ ∈ Finset.range (D % m), (1 : ℝ) := Finset.sum_le_sum (fun _ _ => (hf _).2)
      _ = _ := by simp
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  have hA0 : 0 ≤ A := div_nonneg hU0 hmR.le
  have hA1 : A ≤ 1 := (div_le_one hmR).mpr hU1
  have hU : U = (m : ℝ) * A := by
    dsimp [A]
    field_simp
  have hDq : (D : ℝ) = (m : ℝ) * ((D / m : ℕ) : ℝ) + ((D % m : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div D m).symm.trans (Nat.add_comm _ _)
  have hS : ((D / m : ℕ) : ℝ) * U + R - (D : ℝ) * A = R - ((D % m : ℕ) : ℝ) * A := by
    rw [hU, hDq]
    ring
  have hB : |R - ((D % m : ℕ) : ℝ) * A| ≤ ((D % m : ℕ) : ℝ) := by
    have hp : 0 ≤ ((D % m : ℕ) : ℝ) * A := mul_nonneg (by positivity) hA0
    have hmA : ((D % m : ℕ) : ℝ) * A ≤ ((D % m : ℕ) : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hA1 (by positivity : (0 : ℝ) ≤ ((D % m : ℕ) : ℝ))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [sum_mod_quotient _ _ hm]
  change |(((D / m : ℕ) : ℝ) * U + R) / D - A| ≤ _
  rw [div_sub' (ne_of_gt hDR), hS, abs_div, abs_of_pos hDR]
  exact div_le_div_of_nonneg_right hB hDR.le

/-- With `k` fair bits available, the bias of modulo sampling is bounded by `m / 2^k`. -/
theorem abs_mean_mod_dyadic_le (m k : ℕ) (hm : 0 < m) (f : Fin m → ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    |(∑ i ∈ Finset.range (2 ^ k), f ⟨i % m, Nat.mod_lt i hm⟩) / (2 ^ k : ℕ) -
      (∑ j : Fin m, f j) / m| ≤ (m : ℝ) / (2 ^ k : ℕ) := by
  apply (abs_mean_mod_sub_uniform_le m (2^k) hm (by positivity) f hf).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Nat.mod_lt (2^k) hm).le

/-- A public range of size `m` can be sampled with bias at most `2^(-lam)` using
`clog 2 m + lam` bits, uniformly for every real-valued `[0,1]` test. -/
theorem abs_mean_mod_extra_bits_le (m lam : ℕ) (hm : 0 < m) (f : Fin m → ℝ)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) :
    let k := Nat.clog 2 m + lam
    |(∑ i ∈ Finset.range (2 ^ k), f ⟨i % m, Nat.mod_lt i hm⟩) / (2 ^ k : ℕ) -
      (∑ j : Fin m, f j) / m| ≤ (1 : ℝ) / (2 ^ lam : ℕ) := by
  dsimp only
  apply (abs_mean_mod_dyadic_le m _ hm f hf).trans
  rw [Nat.pow_add, Nat.cast_mul]
  have hNat := Nat.le_pow_clog (by decide : 1 < 2) m
  have hReal : (m : ℝ) ≤ ((2 ^ Nat.clog 2 m : ℕ) : ℝ) := by exact_mod_cast hNat
  have hp : 0 < ((2 ^ Nat.clog 2 m : ℕ) : ℝ) := by positivity
  have hL : 0 < ((2 ^ lam : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ (mul_pos hp hL) hL, one_mul]
  exact mul_le_mul_of_nonneg_right hReal hL.le


end PPSLattice.FiniteCoins
end FILE_UniformModulo

section FILE_UniformModuloPMF
open scoped BigOperators
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem uniform_acceptance (n : ℕ) [NeZero n] (test : Fin n → Bool) :
    (((PMF.uniformOfFintype (Fin n)).map test) true).toReal =
      (∑ i : Fin n, if test i then (1 : ℝ) else 0) / n := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    cases h : test i <;> simp [h, PMF.uniformOfFintype_apply, one_div]
  · intro i _
    cases h : test i <;> simp [h, PMF.uniformOfFintype_apply, ENNReal.inv_ne_top, hn.ne']

/-- Every Boolean test sees bias at most `2^(-lam)` when a uniform draw on `Fin m` is
replaced by modulo reduction of `clog 2 m + lam` fair bits. -/
theorem pmf_acceptance_uniform_modulo_le (m lam : ℕ) [NeZero m] (test : Fin m → Bool) :
    let D := 2 ^ (Nat.clog 2 m + lam)
    letI : NeZero D := ⟨pow_ne_zero _ (by decide)⟩
    let approximate := (PMF.uniformOfFintype (Fin D)).map (fun i =>
      test ⟨i.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩)
    let exactLaw := (PMF.uniformOfFintype (Fin m)).map test
    |(approximate true).toReal - (exactLaw true).toReal| ≤ (1 : ℝ) / (2 ^ lam : ℕ) := by
  dsimp only
  rw [uniform_acceptance, uniform_acceptance]
  let f (i : Fin m) : ℝ := if test i then 1 else 0
  change |(∑ i : Fin (2 ^ (Nat.clog 2 m + lam)), f ⟨i.val % m, _⟩) / _ - (∑ i : Fin m, f i) / m| ≤ _
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => f ⟨i % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩)]
  exact abs_mean_mod_extra_bits_le m lam (Nat.pos_of_ne_zero (NeZero.ne m)) f (fun j => by
    dsimp [f]
    split <;> norm_num)


end PPSLattice.FiniteCoins
end FILE_UniformModuloPMF

section FILE_UniformCoins
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem decBin_lt_pow (w : Str) : decBin w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have h : decBin (b :: w) = 2 * decBin w + b.toNat := by cases b <;> rfl
    cases b <;> simp only [h, Bool.toNat_false, Bool.toNat_true, List.length_cons, pow_succ'] <;> omega

private def readCoins (k : ℕ) (c : Fin k → Bool) : Fin (2 ^ k) :=
  ⟨decBin (List.ofFn c), by simpa using decBin_lt_pow (List.ofFn c)⟩

private theorem readCoins_bijective (k : ℕ) : Function.Bijective (readCoins k) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, by simp⟩
  intro a
  refine ⟨fun j => a.val.testBit j.val, ?_⟩
  apply Fin.ext
  have h : List.ofFn (fun j : Fin k => a.val.testBit j.val) = AvoidPlast.fixedBits k a.val := by
    apply List.ext_getElem
    · simp [AvoidPlast.fixedBits]
    · intro i hi₁ hi₂
      simp [AvoidPlast.fixedBits]
  change decBin (List.ofFn _) = _
  rw [h, decBin_fixedBits_of_lt _ _ a.isLt]

theorem map_uniform_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have hn : b ≠ e a := by
      intro hb
      apply ha
      exact e.apply_eq_iff_eq_symm_apply.mp hb.symm
    simp [hn]
  · simp

private theorem readCoins_map (k : ℕ) :
    (PMF.uniformOfFintype (Fin k → Bool)).map (readCoins k) = PMF.uniformOfFintype (Fin (2 ^ k)) := by
  letI : NeZero (2 ^ k : ℕ) := ⟨by positivity⟩
  exact map_uniform_equiv (Equiv.ofBijective _ (readCoins_bijective k))

/-- The public fair-bit law gives at most `2^(-lam)` bias for any Boolean test after
binary decoding and reduction into a positive range of size `m`. -/
theorem pmf_acceptance_coins_modulo_le (m lam : ℕ) [NeZero m] (test : Fin m → Bool) :
    let k := Nat.clog 2 m + lam
    let approximate := (AvgPHETH.uniformDist k).map (fun w =>
      test ⟨decBin w % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩)
    let ideal := (PMF.uniformOfFintype (Fin m)).map test
    |(approximate true).toReal - (ideal true).toReal| ≤ (1 : ℝ) / (2 ^ lam : ℕ) := by
  let k := Nat.clog 2 m + lam
  letI : NeZero (2 ^ k : ℕ) := ⟨by positivity⟩
  let modTest (i : Fin (2 ^ k)) := test ⟨i.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩
  have h : (AvgPHETH.uniformDist k).map (fun w =>
      test ⟨decBin w % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩) =
      (PMF.uniformOfFintype (Fin (2 ^ k))).map modTest := by
    rw [← readCoins_map k, PMF.map_comp, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  dsimp only
  rw [h]
  exact pmf_acceptance_uniform_modulo_le m lam test


end PPSLattice.FiniteCoins
end FILE_UniformCoins

section FILE_UniformPrefix
open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem map_uniform_prod_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [Fintype.sum_prod_type]
  have sumIt (b : α) :
      (∑ _ : β, if a = b then ((Fintype.card α : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞))⁻¹ else 0) =
        if a = b then (Fintype.card β : ℝ≥0∞) *
            ((Fintype.card α : ℝ≥0∞) * (Fintype.card β : ℝ≥0∞))⁻¹ else 0 := by
    split <;> simp_all [nsmul_eq_mul]
  rw [Finset.sum_congr rfl (fun b _ => sumIt b)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hβ0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_comm ((Fintype.card α : ℝ≥0∞)⁻¹),
    ENNReal.mul_inv_cancel_left hβ0 (by simp)]

/-- A prefix of a uniform fair-coin string has the uniform law at its own length. -/
theorem uniformDist_take (k n : ℕ) (h : k ≤ n) :
    (AvgPHETH.uniformDist n).map (fun w => w.take k) = AvgPHETH.uniformDist k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  let e : (Fin (k+r) → Bool) ≃ (Fin k → Bool) × (Fin r → Bool) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have fn : (fun v : Fin (k+r) → Bool => (List.ofFn v).take k) =
      (List.ofFn ∘ Prod.fst) ∘ e := by
    funext v
    rw [← Fin.ofFn_take_eq_take_ofFn (Nat.le_add_right k r)]
    rfl
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  change (PMF.uniformOfFintype (Fin (k+r) → Bool)).map (fun v => (List.ofFn v).take k) = _
  rw [fn, ← PMF.map_comp, map_uniform_equiv, ← PMF.map_comp, map_uniform_prod_fst]


end PPSLattice.FiniteCoins
end FILE_UniformPrefix

section FILE_UniformConcat
open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem uniform_prod_eq_bind {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    PMF.uniformOfFintype (α × β) = (PMF.uniformOfFintype α).bind
      (fun a => (PMF.uniformOfFintype β).map (fun b => (a,b))) := by
  classical
  ext x
  rcases x with ⟨a,b⟩
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply,
    Fintype.card_prod, Nat.cast_mul, Prod.mk.injEq]
  have hInner (a' : α) : (∑ j : β,
      if a = a' ∧ b = j then (Fintype.card β : ℝ≥0∞)⁻¹ else 0) =
        if a = a' then (Fintype.card β : ℝ≥0∞)⁻¹ else 0 := by
    by_cases h : a = a'
    · simp [h]
    · simp [h]
  simp only [hInner, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp))

/-- Drawing two independent fair-bit words and concatenating them gives exactly the raw uniform
law at the combined length. This keeps the public-key ciphertext representation uniform. -/
theorem uniformDist_bind_append (n k : ℕ) :
    (AvgPHETH.uniformDist n).bind (fun l => (AvgPHETH.uniformDist k).map (fun r => l ++ r)) =
      AvgPHETH.uniformDist (n + k) := by
  let e : (Fin (n+k) → Bool) ≃ (Fin n → Bool) × (Fin k → Bool) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let col (p : (Fin n → Bool) × (Fin k → Bool)) := List.ofFn p.1 ++ List.ofFn p.2
  have h : (col ∘ e) = (List.ofFn : (Fin (n+k) → Bool) → List Bool) := by
    funext f
    change (List.ofFn fun i => f (i.castAdd k)) ++ (List.ofFn fun j => f (j.natAdd n)) = List.ofFn f
    exact List.ofFn_add.symm
  unfold AvgPHETH.uniformDist
  rw [PMF.bind_map]
  simp only [PMF.map_comp]
  rw [← h, ← PMF.map_comp, map_uniform_equiv, uniform_prod_eq_bind, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, col]

/-- Parse a raw ciphertext at its public first-field length, so that the original tuple
ciphertext representation can be restored before running the existing decoder. -/
def rawToCipherTuple (lam : ℕ) (w : Str) : Str := BeyondDS.tup [w.take lam, w.drop lam]

theorem rawToCipherTuple_append (lam : ℕ) (t T : Str) (h : t.length = lam) :
    rawToCipherTuple lam (t ++ T) = BeyondDS.tup [t,T] := by
  unfold rawToCipherTuple
  rw [← h, List.take_left, List.drop_left]

/-- The raw uniform ciphertext law, reframed at the public first-field length, is precisely
the tuple ciphertext law used in the exact distributional Construction 4.6. -/
theorem uniformDist_reframe (lam L : ℕ) :
    (AvgPHETH.uniformDist (lam + L)).map (rawToCipherTuple lam) =
      (AvgPHETH.uniformDist lam).bind (fun t => (AvgPHETH.uniformDist L).map fun T => BeyondDS.tup [t,T]) := by
  rw [← uniformDist_bind_append, PMF.map_bind]
  simp only [AvgPHETH.uniformDist, PMF.bind_map, PMF.map_comp, Function.comp_def]
  apply congrArg (fun f => (PMF.uniformOfFintype (Fin lam → Bool)).bind f)
  funext t
  apply congrArg (fun f => (PMF.uniformOfFintype (Fin L → Bool)).map f)
  funext T
  exact rawToCipherTuple_append _ _ _ List.length_ofFn

end PPSLattice.FiniteCoins
end FILE_UniformConcat

section FILE_RawCipherEncoding
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- Remove the two self-delimiting field wrappers from a ciphertext. -/
def tupleCipherToRaw (w : Str) : Str := (BeyondDS.untup w).getD 0 [] ++ (BeyondDS.untup w).getD 1 []

@[simp] theorem tupleCipherToRaw_tup (t T : Str) : tupleCipherToRaw (BeyondDS.tup [t,T]) = t ++ T := by
  simp [tupleCipherToRaw]

/-- The raw and tuple ciphertext representations are inverse on well-formed tuple ciphertexts. -/
theorem rawToCipherTuple_tupleCipherToRaw (lam : ℕ) (t T : Str) (h : t.length = lam) :
    rawToCipherTuple lam (tupleCipherToRaw (BeyondDS.tup [t, T])) = BeyondDS.tup [t,T] := by
  rw [tupleCipherToRaw_tup, rawToCipherTuple_append _ _ _ h]

/-- Replace only the ciphertext representation of a PPS by raw concatenation. Its decoder
reconstructs the original tuple using the public first-field width. -/
noncomputable def rawCipherRecode (E : PPS) : PPS where
  gsetup := E.gsetup
  mskgen := E.mskgen
  pkEnc lam N crs i := (E.pkEnc lam N crs i).map tupleCipherToRaw
  kgen := E.kgen
  skEnc lam N crs msk i mu := (E.skEnc lam N crs msk i mu).map tupleCipherToRaw
  decode lam N crs S sk i ct := E.decode lam N crs S sk i (rawToCipherTuple lam ct)

/-- Raw re-encoding makes the exact Construction 4.6 public-key ciphertext law uniform
instead of restricting it to framed words. -/
theorem rawCipherRecode_construction46_pkUniform (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb) :
    (rawCipherRecode (construction46 P K sC H F G)).PkUniform := by
  refine ⟨fun lam N => lam + c46L P sC G lam N, ?_⟩
  intro lam N _ _ crs _ i _
  change ((AvgPHETH.uniformDist lam).bind (fun t =>
    (AvgPHETH.uniformDist (c46L P sC G lam N)).map (fun T => BeyondDS.tup [t,T]))).map
      tupleCipherToRaw = _
  rw [PMF.map_bind, ← uniformDist_bind_append]
  apply congrArg (fun f => (AvgPHETH.uniformDist lam).bind f)
  funext t
  rw [PMF.map_comp]
  exact congrArg (fun g => (AvgPHETH.uniformDist (c46L P sC G lam N)).map g)
    (funext (tupleCipherToRaw_tup t))

private theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · have hzero : p a = 0 := by simpa [PMF.mem_support_iff] using ha
    rw [hzero, zero_mul, zero_mul]

/-- Ciphertext re-encoding preserves pointwise decryption and therefore perfect correctness
when the original encryptor produces only tuples with the stated first-field length. -/
theorem rawCipherRecode_correct (E : PPS) (hCorrect : E.Correct)
    (hShape : ∀ lam N crs msk i mu, ∀ ct ∈ (E.skEnc lam N crs msk i mu).support,
      ∃ t T : Str, t.length = lam ∧ ct = BeyondDS.tup [t,T]) :
    (rawCipherRecode E).Correct := by
  intro lam N hlam hN S hS i hi mu hmu
  refine Eq.trans ?_ (hCorrect lam N hlam hN S hS i hi mu hmu)
  apply congrArg (fun p : PMF Bool => p true)
  apply bind_congr_support
  intro crs _
  apply bind_congr_support
  intro msk _
  change ((E.skEnc lam N crs msk i mu).map tupleCipherToRaw).bind _ = _
  rw [PMF.bind_map]
  apply bind_congr_support
  intro ct hct
  obtain ⟨t,T,ht,rfl⟩ := hShape lam N crs msk i mu ct hct
  change (E.kgen lam N crs msk S).map (fun sk => decide (E.decode lam N crs S sk i
    (rawToCipherTuple lam (tupleCipherToRaw (BeyondDS.tup [t,T]))) = some mu)) = _
  rw [rawToCipherTuple_tupleCipherToRaw _ _ _ ht]


end PPSLattice.FiniteCoins
end FILE_RawCipherEncoding

section FILE_TimedLists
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
end FILE_TimedLists

section FILE_RawCipherEfficiency
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem stock_of_listPoly {f : Str → Str} (h : Poly f) : PolyTimeComputable f :=
  ⟨((BooleanLists.packProgram.comp h.program).comp BooleanLists.unpackProgram).stock⟩

private theorem compose_stock {f g : Str → Str} (hf : PolyTimeComputable f) (hg : PolyTimeComputable g) :
    PolyTimeComputable (fun w => f (g w)) :=
  stock_of_listPoly (Poly.comp (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hf)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hg))

theorem pptSampler_map {ι : Type} {code : ι → Str} {law : ι → PMF Str} (f : Str → Str)
    (hf : PolyTimeComputable f) (h : PPTSampler code law) : PPTSampler code (fun a => (law a).map f) := by
  obtain ⟨M, p, hM, hAgree⟩ := h
  refine ⟨fun w => f (M w), p, compose_stock hf hM, ?_⟩
  intro a
  change (law a).map f = _
  rw [hAgree a, PMF.map_comp]
  rfl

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

theorem tupleCipherToRaw_poly : PolyTimeComputable tupleCipherToRaw := by
  apply stock_of_listPoly
  unfold tupleCipherToRaw
  fun_prop

private def updateDecodeCode (w : Str) : Str :=
  let p := BeyondDS.untup w
  let t := p.getD 0 []
  let lam := BeyondDS.decNat t
  let raw := p.getD 6 []
  let ct := rawToCipherTuple lam raw
  BeyondDS.tup [t,p.getD 1 [],p.getD 2 [],p.getD 3 [],p.getD 4 [],p.getD 5 [],ct]

private theorem updateDecodeCode_poly : PolyTimeComputable updateDecodeCode := by
  apply stock_of_listPoly
  unfold updateDecodeCode rawToCipherTuple
  dsimp only
  fun_prop

/-- The raw ciphertext re-encoding also preserves exact finite-coin sampler implementations
and the deterministic decoder runtime of any efficient PPS. -/
theorem rawCipherRecode_efficient (E : PPS) (h : E.Efficient) : (rawCipherRecode E).Efficient := by
  obtain ⟨hCrs,hMsk,hPk,hKey,hSk,hDec⟩ := h
  refine ⟨hCrs,hMsk,pptSampler_map tupleCipherToRaw tupleCipherToRaw_poly hPk,
    hKey,pptSampler_map tupleCipherToRaw tupleCipherToRaw_poly hSk,?_⟩
  obtain ⟨M,hM,hAgree⟩ := hDec
  refine ⟨fun w => M (updateDecodeCode w), compose_stock hM updateDecodeCode_poly, ?_⟩
  rintro ⟨lam,N,crs,S,sk,i,ct⟩
  simpa [updateDecodeCode, rawCipherRecode] using hAgree (lam,N,crs,S,sk,i,rawToCipherTuple lam ct)

end PPSLattice.FiniteCoins
end FILE_RawCipherEfficiency

section FILE_PPTComposition
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem poly_nat_power (k : ℕ) : Poly (fun n : ℕ => n ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (OAI.MetricKMedian.Binary.Automatic.Poly.const (1 : ℕ) : Poly (fun _ : ℕ => 1))
  | succ k ih =>
    simp only [pow_succ]
    exact Poly.comp Poly.nat_mul (Poly.pair ih Poly.identity)

@[fun_prop] theorem poly_eval_nat (p : Polynomial ℕ) : Poly (fun n : ℕ => p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.comp Poly.nat_add (Poly.pair hp hq)
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    have pa : Poly (fun _ : ℕ => a) := OAI.MetricKMedian.Binary.Automatic.Poly.const a
    have h : Poly ((fun z : ℕ × ℕ => z.1 * z.2) ∘ (fun b : ℕ => (a, b ^ n))) :=
      Poly.comp (f := fun z : ℕ × ℕ => z.1 * z.2) (g := fun b : ℕ => (a, b ^ n))
        Poly.nat_mul (Poly.pair pa (poly_nat_power n))
    exact h

@[fun_prop] private theorem poly_untup_PPTComposition : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

@[fun_prop] private theorem poly_tup_PPTComposition : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] private theorem poly_take_apply_PPTComposition {α : Type} [Coding α] {f : α → Str} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).take (n w)) :=
  Poly.comp poly_take (Poly.pair hf hn)

@[fun_prop] private theorem poly_drop_apply_PPTComposition {α : Type} [Coding α] {f : α → Str} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).drop (n w)) :=
  Poly.comp poly_drop (Poly.pair hf hn)

@[fun_prop] private theorem poly_cons_apply_PPTComposition {α β : Type} [Coding α] [Coding β]
    {f : α → β} {as : α → List β} (hf : Poly f) (has : Poly as) : Poly (fun w => f w :: as w) :=
  Poly.comp Poly.list_cons (Poly.pair hf has)

private def runWithCoins (M : Str → Str) (x coins : Str) : Str := M (BeyondDS.tup [x,coins])

private def pairSampler (M N : Str → Str) (clock : Polynomial ℕ) (input : Str) : Str :=
  let f := BeyondDS.untup input
  let x := f.getD 0 []
  let bits := f.getD 1 []
  let k := clock.eval x.length
  BeyondDS.tup [runWithCoins M x (bits.take k), runWithCoins N x (bits.drop k)]

private theorem pairSampler_poly (M N : Str → Str) (clock : Polynomial ℕ) (hM : PolyTimeComputable M)
    (hN : PolyTimeComputable N) : PolyTimeComputable (pairSampler M N clock) := by
  have pM := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  have pN := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hN
  have hp : Poly (pairSampler M N clock) := by
    unfold pairSampler runWithCoins
    dsimp only
    fun_prop
  exact ⟨((BooleanLists.packProgram.comp hp.program).comp BooleanLists.unpackProgram).stock⟩

/-- Independent sampler laws on the same input can use a single coin budget, the sum of the
individual budgets. Their outputs are returned as one self-delimiting pair. -/
theorem pptSampler_tuple_two {ι : Type} (code : ι → Str) (law₁ law₂ : ι → PMF Str)
    (h₁ : PPTSampler code law₁) (h₂ : PPTSampler code law₂) :
    PPTSampler code (fun a => (law₁ a).bind fun l => (law₂ a).map fun r => BeyondDS.tup [l,r]) := by
  obtain ⟨M, p, hM, eqM⟩ := h₁
  obtain ⟨N, q, hN, eqN⟩ := h₂
  refine ⟨pairSampler M N p, p + q, pairSampler_poly M N p hM hN, ?_⟩
  intro a
  let x := code a
  let n := p.eval x.length
  let k := q.eval x.length
  let f := fun coin : Str => pairSampler M N p (BeyondDS.tup [x,coin])
  let experiment (width : ℕ) : PMF Str := (AvgPHETH.uniformDist width).map f
  have eM : law₁ a = (AvgPHETH.uniformDist n).map (runWithCoins M x) := by
    rw [eqM a, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  have eN : law₂ a = (AvgPHETH.uniformDist k).map (runWithCoins N x) := by
    rw [eqN a, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  have hClock : (p+q).eval x.length = n+k := Polynomial.eval_add
  have hx : experiment ((p+q).eval x.length) =
      (PMF.uniformOfFintype (Fin ((p+q).eval x.length) → Bool)).map
        (fun c => pairSampler M N p (BeyondDS.tup [x, List.ofFn c])) := by
    simp only [experiment, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  refine Eq.trans ?_ hx
  change ((law₁ a).bind fun l => (law₂ a).map fun r => BeyondDS.tup [l,r]) = _
  rw [eM, eN]
  rw [hClock]
  change _ = (AvgPHETH.uniformDist (n+k)).map f
  rw [← uniformDist_bind_append, PMF.map_bind]
  simp only [PMF.bind_map, PMF.map_comp, AvgPHETH.uniformDist, Function.comp_def]
  apply congrArg (fun g => (PMF.uniformOfFintype (Fin n → Bool)).bind g)
  funext left
  apply congrArg (fun g => (PMF.uniformOfFintype (Fin k → Bool)).map g)
  funext right
  dsimp [f, pairSampler]
  simp only [BeyondDS.untup_tup_checked, List.getD_cons_zero, List.getD_cons_succ]
  have hTake : ((List.ofFn left) ++ (List.ofFn right)).take n = List.ofFn left := by
    simpa only [List.length_ofFn] using (List.take_left (l₁ := List.ofFn left) (l₂ := List.ofFn right))
  have hDrop : ((List.ofFn left) ++ (List.ofFn right)).drop n = List.ofFn right := by
    simpa only [List.length_ofFn] using (List.drop_left (l₁ := List.ofFn left) (l₂ := List.ofFn right))
  rw [hTake, hDrop]


end PPSLattice.FiniteCoins
end FILE_PPTComposition

section FILE_LWEPublicEntropy
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem map_uniformOfFintype_equiv {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [map_apply_at_of_injective _ _ e.injective,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]

theorem iidVec_uniformOfFintype {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    iidVec (PMF.uniformOfFintype α) n = PMF.uniformOfFintype (Fin n → α) := by
  classical
  induction n with
  | zero =>
    ext w
    simp [iidVec, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    ext w
    rw [iidVec, PMF.bind_apply, tsum_eq_single (w 0)]
    · have hc : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (w 0) : (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm :
          ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons (w 0))) w =
            iidVec (PMF.uniformOfFintype α) n (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w]
        exact map_apply_at_of_injective _ _ hc _
      rw [hm, ih, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv] <;> simp [mul_comm]
    · intro a ha
      have hz : ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons a)) w = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hw
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        apply ha
        simpa only [Fin.cons_zero] using congrFun hv 0
      rw [hz, mul_zero]

theorem uniformZq_is_uniform (q : ℕ) [NeZero q] :
    uniformZq q = PMF.uniformOfFintype (ZMod q) := by
  classical
  have hn : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne q))⟩
  ext a
  rw [uniformZq, MinSumClust.unifOr, dif_pos hn, PMF.map_apply,
    tsum_eq_single a.val]
  · simp [PMF.uniformOfFinset_apply, ZMod.val_lt a,
      PMF.uniformOfFintype_apply, ZMod.card]
  · intro b hb
    by_cases h : b < q
    · apply if_neg
      intro he
      apply hb
      rw [he, ZMod.val_natCast_of_lt h]
    · simp [PMF.uniformOfFinset_apply, h]

theorem uniformMat_is_uniform (q n m : ℕ) [NeZero q] :
    uniformMat q n m = PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)) := by
  unfold uniformMat
  rw [uniformZq_is_uniform, iidVec_uniformOfFintype, iidVec_uniformOfFintype]
  exact map_uniformOfFintype_equiv Matrix.of

/-- Both LWE worlds have the independent uniform public-matrix marginal. -/
theorem lweSample_matrix_marginal (q n m : ℕ) (χ : ℝ) (real : Bool) :
    (lweSample q n m χ real).map Prod.fst = uniformMat q n m := by
  unfold lweSample
  rw [PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  rw [show (fun A : Matrix (Fin n) (Fin m) (ZMod q) =>
      (if real then
        (iidVec (uniformZq q) n).bind (fun s =>
          (iidVec (dGaussZq q χ) m).map (fun e j => (∑ i, s i * A i j) + e j))
        else iidVec (uniformZq q) m).map (fun _ => A)) = PMF.pure by
    funext A
    exact PMF.map_const _ A]
  exact PMF.bind_pure _

/-- The image event for a deterministic $k$-coin sampler has probability
one under the sampler and probability at most $2^k/q^{nm}$ under the LWE
public-matrix marginal, in either world. -/
theorem lwe_public_matrix_coin_bound (q n m k : ℕ) [NeZero q]
    (χ : ℝ) (real : Bool) (f : (Fin k → Bool) → Matrix (Fin n) (Fin m) (ZMod q)) :
    ((PMF.uniformOfFintype (Fin k → Bool)).map f).toOuterMeasure (Set.range f) = 1 ∧
      ((lweSample q n m χ real).map Prod.fst).toOuterMeasure (Set.range f) ≤
        (2 ^ k : ℝ≥0∞) / (q : ℝ≥0∞) ^ (n*m) := by
  classical
  constructor
  · apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    rw [PMF.support_map]
    exact Set.image_subset_range _ _
  · rw [lweSample_matrix_marginal, uniformMat_is_uniform]
    rw [PMF.toOuterMeasure_uniformOfFintype_apply]
    have hMat :
        Fintype.card (Matrix (Fin n) (Fin m) (ZMod q)) = q^(n*m) := by
      rw [← Fintype.card_congr Matrix.of]
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      rw [← pow_mul, Nat.mul_comm]
    rw [hMat, Nat.cast_pow]
    apply ENNReal.div_le_div_right
    have h := Fintype.card_range_le f
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    exact_mod_cast h

end PPSLattice
end FILE_LWEPublicEntropy

section FILE_LWEFairCoinBlocks
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity

theorem uniformDist_support_length (n : ℕ) {xs : Str} (hx : xs ∈ (AvgPHETH.uniformDist n).support) :
    xs.length = n := by
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  simp

theorem uniformDist_zero : AvgPHETH.uniformDist 0 = PMF.pure [] := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype, iidVec, PMF.pure_map]
  rfl

theorem uniformDist_succ (n : ℕ) :
    AvgPHETH.uniformDist (n+1) =
      (PMF.uniformOfFintype Bool).bind fun b => (AvgPHETH.uniformDist n).map (List.cons b) := by
  unfold AvgPHETH.uniformDist
  rw [← iidVec_uniformOfFintype (α:=Bool) (n+1), iidVec, PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp, PMF.map_comp, iidVec_uniformOfFintype]
  congr 1
  funext v
  simp [List.ofFn_succ]

/-- Concatenation of independent fair tapes is uniform on the sum of their lengths. -/
theorem uniformDist_append (m n : ℕ) :
    (AvgPHETH.uniformDist m).bind (fun a => (AvgPHETH.uniformDist n).map (a ++ ·)) =
      AvgPHETH.uniformDist (m+n) := by
  induction m with
  | zero =>
    simp only [uniformDist_zero, Nat.zero_add, PMF.pure_bind, List.nil_append]
    exact PMF.map_id _
  | succ m ih =>
    rw [uniformDist_succ, PMF.bind_bind, Nat.succ_add, uniformDist_succ]
    congr 1
    funext c
    rw [PMF.bind_map, ← ih, PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp]
    rfl

/-- Taking a prefix of a longer fair tape gives exactly the shorter fair-tape law. -/
theorem uniformDist_take (m n : ℕ) (hm : m ≤ n) :
    (AvgPHETH.uniformDist n).map (List.take m) = AvgPHETH.uniformDist m := by
  induction m generalizing n with
  | zero =>
    change (AvgPHETH.uniformDist n).map (Function.const Str []) = AvgPHETH.uniformDist 0
    rw [PMF.map_const, uniformDist_zero]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [uniformDist_succ, uniformDist_succ, PMF.map_bind]
      congr 1
      funext b
      rw [PMF.map_comp, ← ih n (by omega), PMF.map_comp]
      rfl

private theorem pmf_bind_congr_support {α β : Type}
    (p : PMF α) {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) :
    p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, zero_mul, zero_mul]

/-- Split a tape into fixed-size blocks and run one deterministic sampler on
each block, in increasing block order. -/
def sampleFairChunks {α : Type} (g : Str → α) (k : ℕ) : (m : ℕ) → Str → (Fin m → α)
  | 0, _ => Fin.elim0
  | m+1, bits => Fin.cons (g (bits.take k)) (sampleFairChunks g k m (bits.drop k))

/-- A single tape of k*m fair bits provides exactly m independent k-bit
inputs to the deterministic sampler. -/
theorem sampleFairChunks_law {α : Type} (g : Str → α) (k m : ℕ) :
    (AvgPHETH.uniformDist (k*m)).map (sampleFairChunks g k m) =
      iidVec ((AvgPHETH.uniformDist k).map g) m := by
  induction m with
  | zero => simp [sampleFairChunks,iidVec,uniformDist_zero,PMF.pure_map]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (k*m) k, ← uniformDist_append, PMF.map_bind, iidVec, PMF.bind_map]
    apply pmf_bind_congr_support
    intro a ha
    have hlen := uniformDist_support_length k ha
    rw [PMF.map_comp, ← ih]
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1
    funext b
    change Fin.cons (α:=fun _ : Fin (m+1) => α) (g ((a++b).take k))
      (sampleFairChunks g k m ((a++b).drop k)) =
      Fin.cons (α:=fun _ : Fin (m+1) => α) (g a) (sampleFairChunks g k m b)
    rw [List.take_left' hlen, List.drop_left' hlen]

end PPSLattice
end FILE_LWEFairCoinBlocks

section FILE_PPTVector
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def vectorCode (x : Str) (count : ℕ) : Str := BeyondDS.tup [x, encNat count]

private def vectorExec (M : Str → Str) (p : Polynomial ℕ) (w : Str) : Str :=
  let fields := BeyondDS.untup w
  let header := BeyondDS.untup (fields.getD 0 [])
  let coin := fields.getD 1 []
  let x := header.getD 0 []
  let count := header.getD 1 []
  let k := p.eval x.length
  let indices := boundedRange count (BeyondDS.decNat count)
  BeyondDS.tup (indices.map fun j => M (BeyondDS.tup [x,(coin.drop (k*j)).take k]))

private theorem vectorExec_poly (M : Str → Str) (p : Polynomial ℕ) (hM : PolyTimeComputable M) :
    PolyTimeComputable (vectorExec M p) := by
  have hMp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  apply stock_of_listPoly
  unfold vectorExec
  dsimp only
  fun_prop

private theorem vectorExec_eq (M : Str → Str) (p : Polynomial ℕ) (x : Str) (count : ℕ) (coin : Str) :
    vectorExec M p (BeyondDS.tup [vectorCode x count, coin]) =
      BeyondDS.tup ((List.range count).map
        (fun j => M (BeyondDS.tup [x,(coin.drop (p.eval x.length * j)).take (p.eval x.length)]))) := by
  have hLen : (encNat count).length = count + 1 := by
    simp [encNat]
  simp [vectorExec, vectorCode, boundedRange_of_le _ _ (by omega : count ≤ (encNat count).length)]

private theorem sampleFairChunks_apply {α : Type} (g : Str → α) (width count : ℕ) (coin : Str)
    (j : Fin count) :
    sampleFairChunks g width count coin j = g ((coin.drop (width*j.val)).take width) := by
  induction count generalizing coin with
  | zero => exact Fin.elim0 j
  | succ count ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [sampleFairChunks]
    · simp [sampleFairChunks,ih, Nat.mul_succ, Nat.add_comm]

private theorem sampleFairChunks_take {α : Type} (g : Str → α) (width count : ℕ) (coin : Str) :
    sampleFairChunks g width count (coin.take (width*count)) = sampleFairChunks g width count coin := by
  funext j
  rw [sampleFairChunks_apply, sampleFairChunks_apply, List.drop_take, List.take_take]
  have h : width ≤ width*count - width*j.val := by
    have hm := Nat.mul_le_mul_left width j.isLt
    rw [Nat.mul_succ] at hm
    omega
  rw [Nat.min_eq_left h]

private theorem vectorExec_chunks (M : Str → Str) (p : Polynomial ℕ) (x : Str) (count : ℕ) (coin : Str) :
    vectorExec M p (BeyondDS.tup [vectorCode x count, coin]) =
      BeyondDS.tup (List.ofFn (sampleFairChunks (fun z => M (BeyondDS.tup [x,z])) (p.eval x.length) count coin)) := by
  rw [vectorExec_eq]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [sampleFairChunks_apply]

private theorem length_selfDelim_vector (w : Str) : (BeyondDS.selfDelim w).length = 2 * w.length + 2 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (b :: b :: BeyondDS.selfDelim w).length = _
    simp only [List.length_cons, ih]
    omega

private theorem vectorCode_lengths (x : Str) (n : ℕ) :
    x.length ≤ (vectorCode x n).length ∧ n ≤ (vectorCode x n).length := by
  simp [vectorCode, BeyondDS.tup, length_selfDelim_vector, encNat]
  omega

theorem eval_mono_nat (p : Polynomial ℕ) : Monotone p.eval := by
  intro x y h
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial e a =>
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left a (Nat.pow_le_pow_left h e)

/-- A variable number of independent repetitions of the same sampler can use one polynomial
coin tape, when the repetition count is in unary. Samples are returned in order in a tuple. -/
theorem pptSampler_iid_tuple {ι : Type} (code : ι → Str) (law : ι → PMF Str)
    (h : PPTSampler code law) :
    PPTSampler (fun a : ι × ℕ => BeyondDS.tup [code a.1, encNat a.2])
      (fun a => (iidVec (law a.1) a.2).map (fun samples => BeyondDS.tup (List.ofFn samples))) := by
  obtain ⟨M,p,hM,hLaw⟩ := h
  refine ⟨vectorExec M p,p*Polynomial.X,vectorExec_poly M p hM,?_⟩
  rintro ⟨a,n⟩
  let x := code a
  let k := p.eval x.length
  let input := vectorCode x n
  let B := (p*Polynomial.X).eval input.length
  let step := fun coin => M (BeyondDS.tup [x,coin])
  let encode := fun (samples : Fin n → Str) => BeyondDS.tup (List.ofFn samples)
  let acc := fun coin => encode (sampleFairChunks step k n coin)
  have hBudget : k*n ≤ B := by
    dsimp only [B]
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    obtain ⟨h₁,h₂⟩ := vectorCode_lengths x n
    exact Nat.mul_le_mul (eval_mono_nat p h₁) h₂
  have hScalar : law a = (AvgPHETH.uniformDist k).map step := by
    rw [hLaw a, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  have hMachine : (AvgPHETH.uniformDist B).map acc =
      (PMF.uniformOfFintype (Fin B → Bool)).map
        (fun b => vectorExec M p (BeyondDS.tup [input,List.ofFn b])) := by
    rw [AvgPHETH.uniformDist,PMF.map_comp]
    apply congrArg (fun f => (PMF.uniformOfFintype (Fin B → Bool)).map f)
    funext b
    exact (vectorExec_chunks M p x n (List.ofFn b)).symm
  change (iidVec (law a) n).map encode = _
  refine Eq.trans ?_ hMachine
  rw [hScalar, ← sampleFairChunks_law, PMF.map_comp]
  change (AvgPHETH.uniformDist (k*n)).map acc = _
  rw [← PPSLattice.FiniteCoins.uniformDist_take _ _ hBudget, PMF.map_comp]
  apply congrArg (fun g => (AvgPHETH.uniformDist B).map g)
  funext b
  exact congrArg encode (sampleFairChunks_take step k n b)

end PPSLattice.FiniteCoins
end FILE_PPTVector

section FILE_PPTRecode
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def recodedMachine (pre M : Str → Str) (p : Polynomial ℕ) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let y := pre (fs.getD 0 [])
  let coins := (fs.getD 1 []).take (p.eval y.length)
  M (BeyondDS.tup [y,coins])

private theorem recodedMachine_poly (pre M : Str → Str) (p : Polynomial ℕ)
    (hPre : PolyTimeComputable pre) (hM : PolyTimeComputable M) :
    PolyTimeComputable (recodedMachine pre M p) := by
  have hPre' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hPre
  have hM' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  apply stock_of_listPoly
  unfold recodedMachine
  dsimp only
  fun_prop

/-- A PPT sampler can run after deterministic polynomial-time input preprocessing. Its global
coin polynomial is padded for the maximum intermediate code length. -/
theorem pptSampler_recode {ι : Type} (code data : ι → Str) (law : ι → PMF Str)
    (hPre : PolyTimeOn code data) (hLaw : PPTSampler data law) : PPTSampler code law := by
  obtain ⟨pre,hPre,eqPre⟩ := hPre
  obtain ⟨M,p,hM,eqM⟩ := hLaw
  let base (a : ι) := (code a).length + 2
  have hPreOn : PolyTimeOn code data := ⟨pre,hPre,eqPre⟩
  obtain ⟨c,hc⟩ := hPreOn.outputLength_le_pow_of_inputLength_le_pow base 1
    (fun a => by dsimp [base]; omega) (fun a => by simp [base])
  let B := p.comp ((Polynomial.X+2)^c)
  refine ⟨recodedMachine pre M p,B,recodedMachine_poly pre M p hPre hM,?_⟩
  intro a
  let x := code a
  let y := data a
  let n := p.eval y.length
  let budget := B.eval x.length
  let exec := fun coin => M (BeyondDS.tup [y,coin])
  have hBudget : n ≤ budget := by
    dsimp only [budget,B]
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    exact eval_mono_nat p (hc a)
  have exe : (AvgPHETH.uniformDist n).map exec = law a := by
    rw [eqM a, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  have hp : (AvgPHETH.uniformDist budget).map (exec ∘ fun coin => coin.take n) =
      (PMF.uniformOfFintype (Fin budget → Bool)).map
        (fun b => recodedMachine pre M p (BeyondDS.tup [x,List.ofFn b])) := by
    rw [AvgPHETH.uniformDist, PMF.map_comp]
    apply congrArg (fun f => (PMF.uniformOfFintype (Fin budget → Bool)).map f)
    funext b
    simp [exec, recodedMachine, x, y, n, eqPre]
  refine Eq.trans ?_ hp
  rw [← PMF.map_comp, uniformDist_take _ _ hBudget, exe]

private def mapMachine (g : Str × Str → Str) (M : Str → Str) (w : Str) : Str :=
  g ((BeyondDS.untup w).getD 0 [], M w)

private theorem mapMachine_poly (g : Str × Str → Str) (M : Str → Str) (hG : Poly g)
    (hM : PolyTimeComputable M) : PolyTimeComputable (mapMachine g M) := by
  have hMp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  apply stock_of_listPoly
  unfold mapMachine
  fun_prop

/-- A deterministic polynomial-time postprocessing step may use both the input code and the
sample produced. It uses the original sampler's exact global coin budget. -/
theorem pptSampler_map_code {ι : Type} {code : ι → Str} {law : ι → PMF Str} (g : Str × Str → Str)
    (hG : Poly g) (h : PPTSampler code law) :
    PPTSampler code (fun a => (law a).map fun r => g (code a,r)) := by
  obtain ⟨M,p,hM,eqM⟩ := h
  refine ⟨mapMachine g M,p,mapMachine_poly g M hG hM,?_⟩
  intro a
  change (law a).map (fun r => g (code a,r)) = _
  rw [eqM a, PMF.map_comp]
  apply congrArg (fun f => (PMF.uniformOfFintype (Fin (p.eval (code a).length) → Bool)).map f)
  funext c
  simp [mapMachine, Function.comp_def]

end PPSLattice.FiniteCoins
end FILE_PPTRecode

section FILE_FigEncodingSize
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

namespace PPSLattice

private theorem bits_length_pos_pow_le (n : ℕ) (hn : n ≠ 0) :
    ∃ j : ℕ, n.bits.length = j+1 ∧ 2^j ≤ n := by
  induction n using Nat.binaryRec' with
  | zero => contradiction
  | bit b n hb ih =>
    by_cases h : n=0
    · subst n
      have he : b=true := hb rfl
      subst b
      exact ⟨0,by decide,by decide⟩
    · obtain ⟨j,hj,hpow⟩ := ih h
      refine ⟨j+1, ?_, ?_⟩
      · rw [Nat.bits_append_bit n b hb,List.length_cons,hj]
      · rw [pow_succ']
        calc
          _ ≤ 2*n := Nat.mul_le_mul_left _ hpow
          _ ≤ Nat.bit b n := by cases b <;> simp [Nat.bit]

private theorem encBin_length_le (n : ℕ) :
    (encBin n).length ≤ Nat.clog 2 n+1 := by
  by_cases hn : n=0
  · simp [hn,encBin]
  · obtain ⟨j,hj,hpow⟩ := bits_length_pos_pow_le n hn
    have hlog : j ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by decide) hn).mpr hpow
    change n.bits.length ≤ _
    rw [hj]
    exact Nat.succ_le_succ (hlog.trans (Nat.log_le_clog _ _))

/-- The compiler input encoding fits in the fourth power of the claimed size base. -/
theorem figEncoding_length_le_pow (lam N n q : ℕ) :
    (BeyondDS.tup [encNat lam, encBin N, encNat n, encBin q]).length ≤
      (lam + n + n * Nat.clog 2 q + Nat.clog 2 N + Nat.clog 2 q + 2)^4 := by
  let B := lam + n + n * Nat.clog 2 q + Nat.clog 2 N + Nat.clog 2 q + 2
  change _ ≤ B^4
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hN := encBin_length_le N
  have hq := encBin_length_le q
  have hlin : (BeyondDS.tup [encNat lam, encBin N, encNat n, encBin q]).length ≤
      8*B := by
    simp only [BeyondDS.tup_length_eq, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, encNat, List.length_append,
      List.length_replicate]
    dsimp [B]
    omega
  have hthree : 8 ≤ B^3 :=
    Nat.pow_le_pow_left hB 3
  exact hlin.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right B hthree)

end PPSLattice
end FILE_FigEncodingSize

section FILE_PPTBind
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def runChain (M N : Str → Str) (p q : Polynomial ℕ) (w : Str) : Str :=
  let fields := BeyondDS.untup w
  let x := fields.getD 0 []
  let tape := fields.getD 1 []
  let n := p.eval x.length
  let mid := M (BeyondDS.tup [x,tape.take n])
  let y := BeyondDS.tup [x,mid]
  let coins := (tape.drop n).take (q.eval y.length)
  N (BeyondDS.tup [y,coins])

private theorem runChain_poly (M N : Str → Str) (p q : Polynomial ℕ)
    (hM : PolyTimeComputable M) (hN : PolyTimeComputable N) : PolyTimeComputable (runChain M N p q) := by
  have hM' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  have hN' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hN
  apply stock_of_listPoly
  unfold runChain
  dsimp only
  fun_prop

private theorem tuple_length_pair (s t : Str) :
    (BeyondDS.tup [s,t]).length = 2*s.length+2*t.length+4 := by
  simp only [BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil]
  omega

/-- The exact sequential composition of randomized polynomial-time samplers remains a
single-tape PPT sampler. The second program can read both the original input and the first output. -/
theorem pptSampler_bind {ι : Type} (code : ι → Str) (law₁ : ι → PMF Str) (law₂ : ι → Str → PMF Str)
    (h₁ : PPTSampler code law₁)
    (h₂ : PPTSampler (fun a : ι × Str => BeyondDS.tup [code a.1,a.2]) (fun a => law₂ a.1 a.2)) :
    PPTSampler code (fun a => (law₁ a).bind (law₂ a)) := by
  obtain ⟨M,p,hM,eqM⟩ := h₁
  obtain ⟨N,q,hN,eqN⟩ := h₂
  have hLenM : PolyTimeOn (id : Str → Str) M := ⟨M,hM,fun _ => rfl⟩
  obtain ⟨c,hc⟩ := hLenM.outputLength_le_pow_of_inputLength_le_pow (fun x => x.length+2) 1
    (fun _ => by omega) (fun _ => by simp)
  let R : Polynomial ℕ := 2*Polynomial.X + 2*((2*Polynomial.X + 2*p + 6)^c) + 4
  let Q := q.comp R
  refine ⟨runChain M N p q,p+Q,runChain_poly M N p q hM hN,?_⟩
  intro a
  let x := code a
  let n := p.eval x.length
  let m := Q.eval x.length
  let ex := fun coin => runChain M N p q (BeyondDS.tup [x,coin])
  let exp (b : ℕ) := (AvgPHETH.uniformDist b).map ex
  have hex : exp ((p+Q).eval x.length) =
      (PMF.uniformOfFintype (Fin ((p+Q).eval x.length) → Bool)).map
        (fun bits => runChain M N p q (BeyondDS.tup [x,List.ofFn bits])) := by
    simp only [exp, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  refine Eq.trans ?_ hex
  have hsum : (p+Q).eval x.length = n+m := Polynomial.eval_add
  rw [hsum]
  have h₀ : law₁ a = (AvgPHETH.uniformDist n).map (fun l => M (BeyondDS.tup [x,l])) := by
    rw [eqM a, AvgPHETH.uniformDist, PMF.map_comp]
    rfl
  change (law₁ a).bind (law₂ a) = (AvgPHETH.uniformDist (n+m)).map ex
  rw [h₀, PMF.bind_map, ← uniformDist_bind_append, PMF.map_bind]
  have hUniform : AvgPHETH.uniformDist n =
      (PMF.uniformOfFintype (Fin n → Bool)).map List.ofFn := rfl
  rw [hUniform, PMF.bind_map, PMF.bind_map]
  apply congrArg (fun f => (PMF.uniformOfFintype (Fin n → Bool)).bind f)
  funext bits
  let l : Str := List.ofFn bits
  let y := BeyondDS.tup [x,M (BeyondDS.tup [x,l])]
  have hL : l.length = n := List.length_ofFn
  have hB : q.eval y.length ≤ m := by
    have hm : (M (BeyondDS.tup [x,l])).length ≤ (2*x.length+2*n+6)^c := by
      simpa only [id_eq, tuple_length_pair, hL, Nat.add_assoc, show 4+2=6 from rfl] using
        hc (BeyondDS.tup [x,l])
    dsimp only [m,Q]
    rw [Polynomial.eval_comp]
    apply eval_mono_nat
    simp only [R,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
      Polynomial.eval_X,y,tuple_length_pair]
    change 2*x.length+2*(M (BeyondDS.tup [x,l])).length+4 ≤ 2*x.length+2*(2*x.length+2*n+6)^c+4
    omega
  have ht : ∀ r : Str, ex (l++r) = N (BeyondDS.tup [y,r.take (q.eval y.length)]) := by
    intro r
    have hTake : (l++r).take (p.eval x.length) = l := List.take_left' hL
    have hDrop : (l++r).drop (p.eval x.length) = r := List.drop_left' hL
    simp only [ex,runChain,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,
      hTake,hDrop,y]
  change law₂ a (M (BeyondDS.tup [x,l])) =
    (((AvgPHETH.uniformDist m).map fun r => l ++ r).map ex)
  rw [PMF.map_comp]
  have ht' : ex ∘ (fun r : Str => l++r) =
      (fun r => N (BeyondDS.tup [y,r])) ∘ (fun r => r.take (q.eval y.length)) := funext ht
  rw [ht', ← PMF.map_comp, uniformDist_take _ _ hB, AvgPHETH.uniformDist, PMF.map_comp]
  exact eqN (a,M (BeyondDS.tup [x,l]))

end PPSLattice.FiniteCoins
end FILE_PPTBind

section FILE_PPTUniform
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def uniformMachine (len : Str → Str) (w : Str) : Str :=
  let f := BeyondDS.untup w
  (f.getD 1 []).take (BeyondDS.decNat (len (f.getD 0 [])))

private theorem uniformMachine_poly (len : Str → Str) (h : PolyTimeComputable len) :
    PolyTimeComputable (uniformMachine len) := by
  have hL := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable h
  apply stock_of_listPoly
  unfold uniformMachine
  dsimp only
  fun_prop

/-- Draw exactly the requested uniform number of bits when its unary description is
computable in polynomial time from the input code. A fixed polynomial tape covers every input. -/
theorem pptSampler_uniform_of_unary {ι : Type} (code : ι → Str) (len : ι → ℕ)
    (hLen : PolyTimeOn code (fun a => encNat (len a))) :
    PPTSampler code (fun a => AvgPHETH.uniformDist (len a)) := by
  let base (a : ι) := (code a).length+2
  obtain ⟨c,hc⟩ := hLen.outputLength_le_pow_of_inputLength_le_pow base 1
    (fun a => by dsimp [base]; omega) (fun a => by simp [base])
  obtain ⟨M,hM,heq⟩ := hLen
  let p : Polynomial ℕ := (Polynomial.X+2)^c
  refine ⟨uniformMachine M,p,uniformMachine_poly M hM,?_⟩
  intro a
  let x := code a
  let B := p.eval x.length
  have hl : len a ≤ B := by
    have h := hc a
    simp only [encNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil] at h
    have hB : B = (base a)^c := by
      simp [B,p,x,base]
    rw [hB]
    omega
  have hPoint : ∀ w : Str, uniformMachine M (BeyondDS.tup [x,w]) = w.take (len a) := by
    intro w
    have hx : M x = encNat (len a) := heq a
    simp [uniformMachine,hx]
  change AvgPHETH.uniformDist (len a) = _
  rw [← uniformDist_take (len a) B hl,AvgPHETH.uniformDist,PMF.map_comp]
  apply congrArg (fun f => (PMF.uniformOfFintype (Fin B → Bool)).map f)
  funext w
  exact (hPoint (List.ofFn w)).symm

/-- A deterministic polynomial-time algorithm is an exact sampler with no coins. -/
theorem pptSampler_pure {ι : Type} (code out : ι → Str) (h : PolyTimeOn code out) :
    PPTSampler code (fun a => PMF.pure (out a)) := by
  obtain ⟨M,hM,hEq⟩ := h
  let f : Str → Str := fun w => M ((BeyondDS.untup w).getD 0 [])
  have hf : PolyTimeComputable f := by
    have hMp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
    apply stock_of_listPoly
    unfold f
    fun_prop
  refine ⟨f,0,hf,?_⟩
  intro a
  change PMF.pure (out a) = _
  have he : (fun c : Fin ((0 : Polynomial ℕ).eval (code a).length) → Bool =>
      f (BeyondDS.tup [code a,List.ofFn c])) =
      Function.const _ (out a) := by
    funext c
    simp [f,hEq a]
  rw [he,PMF.map_const]

end PPSLattice.FiniteCoins
end FILE_PPTUniform

section FILE_TwoKeyTree
set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice
namespace TwoKeyTree

abbrev Seed (n : ℕ) := Fin n → Bool
abbrev Node (n : ℕ) := Seed n × Bool
abbrev Mask (n : ℕ) := Bool → Bool → Node n
abbrev Expand (n : ℕ) := Seed n → Bool → Node n
abbrev LayerCoins (n : ℕ) := Node n × Seed n × Node n

variable {n : ℕ}

def xorNode (a b : Node n) : Node n := (fun i => xor (a.1 i) (b.1 i), xor a.2 b.2)

@[simp] private theorem xorNode_cancel (a b : Node n) : xorNode a (xorNode a b) = b := by
  apply Prod.ext
  · funext i
    change xor (a.1 i) (xor (a.1 i) (b.1 i)) = b.1 i
    cases a.1 i <;> cases b.1 i <;> rfl
  · change xor a.2 (xor a.2 b.2) = b.2
    cases a.2 <;> cases b.2 <;> rfl

def step (g : Expand n) (s : Node n) (m : Mask n) (b : Bool) : Node n :=
  xorNode (g s.1 b) (m b s.2)

def targetRight (r : LayerCoins n) : Node n := (r.2.1, !r.1.2)

private theorem target_tags_ne (r : LayerCoins n) : r.1.2 ≠ (targetRight r).2 := by
  cases h : r.1.2 <;> simp [targetRight, h]

/-- A shared mask for one layer, obtained by masking each raw child to its desired state.
The target children get independent seeds and opposite tags, while the other children
share both seed and tag. -/
def layer (g : Expand n) (s t : Node n) (target : Bool) (r : LayerCoins n) : Mask n :=
  fun branch tag =>
    let raw := g (if tag = s.2 then s.1 else t.1) branch
    let dest := if branch = target then (if tag = s.2 then r.1 else targetRight r) else r.2.2
    xorNode raw dest

private theorem step_layer_left (g : Expand n) (s t : Node n) (b a : Bool) (r : LayerCoins n) :
    step g s (layer g s t b r) a = if a = b then r.1 else r.2.2 := by
  simp [step, layer]

private theorem step_layer_right (g : Expand n) (s t : Node n) (b a : Bool) (r : LayerCoins n)
    (ht : s.2 ≠ t.2) :
    step g t (layer g s t b r) a = if a = b then targetRight r else r.2.2 := by
  simp [step, layer, Ne.symm ht]

private def defaultCoins : LayerCoins n :=
  ((fun _ => false, false), (fun _ => false), (fun _ => false, false))

/-- Generate shared masks from a list of layer coins. The input trace has one layer per target bit. -/
def masks (g : Expand n) (s t : Node n) : Str → List (LayerCoins n) → List (Mask n)
  | [], _ => []
  | b :: tail, coins =>
    let r := coins.headD defaultCoins
    layer g s t b r :: masks g r.1 (targetRight r) tail coins.tail

@[simp] theorem masks_length (g : Expand n) (s t : Node n) (target : Str) (r : List (LayerCoins n)) :
    (masks g s t target r).length = target.length := by
  induction target generalizing s t r with
  | nil => rfl
  | cons b tail ih => simp [masks, ih]

/-- Evaluate a path using the successive masks, starting at the supplied seed and tag. -/
def follow (g : Expand n) (s : Node n) : List (Mask n) → Str → Node n
  | m :: ms, b :: bs => follow g (step g s m b) ms bs
  | _, _ => s

theorem target_differs (g : Expand n) (s t : Node n) (ht : s.2 ≠ t.2)
    (target : Str) (coins : List (LayerCoins n)) :
    (follow g s (masks g s t target coins) target).2 ≠
      (follow g t (masks g s t target coins) target).2 := by
  induction target generalizing s t coins with
  | nil => exact ht
  | cons b bs ih =>
    simp only [masks, follow, step_layer_left, step_layer_right _ _ _ _ _ _ ht]
    exact ih _ _ (target_tags_ne _) _

theorem off_target_agrees (g : Expand n) (s t : Node n) (ht : s.2 ≠ t.2)
    (target input : Str) (hlen : input.length = target.length) (hne : input ≠ target)
    (coins : List (LayerCoins n)) :
    follow g s (masks g s t target coins) input = follow g t (masks g s t target coins) input := by
  induction target generalizing s t input coins with
  | nil => simp_all
  | cons b bs ih =>
    cases input with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [masks, follow, step_layer_left, step_layer_right _ _ _ _ _ _ ht]
      by_cases h : a = b
      · subst a
        simpa only [if_pos (rfl : b = b), ite_true] using
          ih _ _ (target_tags_ne (coins.headD defaultCoins)) _ hlen
            (fun hh => hne (congrArg (b :: ·) hh)) coins.tail
      · simp only [if_neg h]

/-- The emitted evaluation tag is a single bit. Using this tag makes equivocation exact
with a fixed number of coins. -/
def evalBit (g : Expand n) (s : Node n) (ms : List (Mask n)) (input : Str) : Bool :=
  (follow g s ms input).2

/-- Encode a root node and its four masks per layer as a raw bit string. -/
def keyBits (s : Node n) (ms : List (Mask n)) : Str :=
  let nodeBits := fun p : Node n => List.ofFn p.1 ++ [p.2]
  nodeBits s ++ ms.flatMap fun m =>
    nodeBits (m false false) ++ nodeBits (m false true) ++
    nodeBits (m true false) ++ nodeBits (m true true)

@[simp] theorem keyBits_length (s : Node n) (ms : List (Mask n)) :
    (keyBits s ms).length = (n+1) + 4*(n+1)*ms.length := by
  unfold keyBits
  have hm (ls : List (Mask n)) : (ls.flatMap fun m =>
      (List.ofFn (m false false).1 ++ [(m false false).2]) ++
      (List.ofFn (m false true).1 ++ [(m false true).2]) ++
      (List.ofFn (m true false).1 ++ [(m true false).2]) ++
      (List.ofFn (m true true).1 ++ [(m true true).2])).length = 4*(n+1)*ls.length := by
    induction ls with
    | nil => simp
    | cons m ls ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_ofFn, List.length_cons,
        List.length_nil, ih, Nat.mul_succ]
      omega
  rw [List.length_append, hm]
  simp

theorem generated_key_length (g : Expand n) (s t : Node n) (target : Str) (coins : List (LayerCoins n)) :
    (keyBits s (masks g s t target coins)).length = (n+1) + 4*(n+1)*target.length := by
  simp

theorem generated_key_length_quadratic (g : Expand n) (s t : Node n) (target : Str)
    (coins : List (LayerCoins n)) (hl : target.length = n) :
    (keyBits s (masks g s t target coins)).length ≤ 4*(n+1)^2 := by
  rw [generated_key_length, hl]
  nlinarith

end TwoKeyTree
end PPSLattice
end FILE_TwoKeyTree

section FILE_TwoKeyBundle
set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice
namespace TwoKeyBundle

/-- The one-bit interface needed for the independent-coordinate construction. -/
structure Family where
  keyGen : ℕ → PMF Str
  pairGen : ℕ → Str → PMF (Str × Str)
  eval : Str → Str → Bool

noncomputable def independent {α : Type} (law : PMF α) : ℕ → PMF (List α)
  | 0 => PMF.pure []
  | n+1 => law.bind fun a => (independent law n).map (a :: ·)

theorem independent_support {α : Type} (law : PMF α) (n : ℕ) (as : List α)
    (has : as ∈ (independent law n).support) : as.length = n ∧ ∀ a ∈ as, a ∈ law.support := by
  induction n generalizing as with
  | zero =>
    rw [independent, PMF.mem_support_pure_iff] at has
    subst as
    simp
  | succ n ih =>
    rw [independent, PMF.mem_support_bind_iff] at has
    obtain ⟨a, ha, ht⟩ := has
    obtain ⟨ts, hts, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
    obtain ⟨hlen, hmem⟩ := ih ts hts
    refine ⟨by simp [hlen], ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact hmem b hb

def normalKey (ks : List Str) : Str := BeyondDS.tup ([false] :: ks)

def pairCode (p : Str × Str) : Str := BeyondDS.tup [p.1,p.2]

def pairDecode (w : Str) : Str × Str :=
  ((BeyondDS.untup w).getD 0 [], (BeyondDS.untup w).getD 1 [])

@[simp] private theorem pairDecode_code (p : Str × Str) : pairDecode (pairCode p) = p := by
  simp [pairDecode, pairCode]

def equivKey (xs : Str) (pairs : List (Str × Str)) : Str :=
  BeyondDS.tup [[true], xs, BeyondDS.tup (pairs.map pairCode)]

def getPairs (fs : List Str) : List (Str × Str) :=
  (BeyondDS.untup (fs.getD 2 [])).map pairDecode

@[simp] private theorem getPairs_equivKey (xs : Str) (ps : List (Str × Str)) :
    getPairs (BeyondDS.untup (equivKey xs ps)) = ps := by
  simp [getPairs, equivKey, List.map_map, Function.comp_def, pairDecode_code]

def keys (w : Str) : List Str :=
  let fs := BeyondDS.untup w
  if fs.getD 0 [] = [true] then (getPairs fs).map Prod.fst else fs.tail

@[simp] private theorem keys_normal (ks : List Str) : keys (normalKey ks) = ks := by
  simp [keys, normalKey]

@[simp] private theorem keys_equiv (xs : Str) (ps : List (Str × Str)) :
    keys (equivKey xs ps) = ps.map Prod.fst := by
  unfold keys
  have h : (BeyondDS.untup (equivKey xs ps)).getD 0 [] = [true] := by simp [equivKey]
  rw [if_pos h, getPairs_equivKey]

def chooseKey (T : Family) (xs : Str) (p : Str × Str) (y : Bool) : Str :=
  if T.eval p.1 xs = y then p.1 else p.2

private theorem chooseKey_at (T : Family) (xs : Str) (p : Str × Str) (y : Bool)
    (h : T.eval p.1 xs ≠ T.eval p.2 xs) : T.eval (chooseKey T xs p y) xs = y := by
  unfold chooseKey
  split <;> rename_i he
  · exact he
  · cases hy : T.eval p.1 xs <;> cases hz : T.eval p.2 xs <;> cases y <;> simp_all

private theorem chooseKey_off (T : Family) (xs x : Str) (p : Str × Str) (y : Bool)
    (h : T.eval p.1 x = T.eval p.2 x) : T.eval (chooseKey T xs p y) x = T.eval p.1 x := by
  unfold chooseKey
  split
  · rfl
  · exact h.symm

private theorem chooseKey_bound (T : Family) (xs : Str) (p : Str × Str) (y : Bool) (b : ℕ)
    (h : p.1.length ≤ b ∧ p.2.length ≤ b) : (chooseKey T xs p y).length ≤ b := by
  unfold chooseKey
  split
  · exact h.1
  · exact h.2

def equivocate (T : Family) (ek ys : Str) : Str :=
  let fs := BeyondDS.untup ek
  normalKey ((getPairs fs).zipWith (chooseKey T (fs.getD 1 [])) ys)

@[simp] theorem equivocate_eq (T : Family) (xs ys : Str) (ps : List (Str × Str)) :
    equivocate T (equivKey xs ps) ys = normalKey (ps.zipWith (chooseKey T xs) ys) := by
  unfold equivocate
  dsimp only
  have h : (BeyondDS.untup (equivKey xs ps)).getD 1 [] = xs := by simp [equivKey]
  rw [h,getPairs_equivKey]

/-- The independent-coordinate construction of a multi-bit somewhere-equivocal PRF. -/
noncomputable def scheme (T : Family) : SEPRF where
  setup lam lo := (independent (T.keyGen lam) lo).map normalKey
  eval key x := (keys key).map (fun k => T.eval k x)
  sim1 lam lo xs := (independent (T.pairGen lam xs) lo).map (equivKey xs)
  sim2 ek ys := PMF.pure (equivocate T ek ys)

private theorem zip_choose_at (T : Family) (xs ys : Str) (ps : List (Str × Str))
    (hlen : ps.length = ys.length) (h : ∀ p ∈ ps, T.eval p.1 xs ≠ T.eval p.2 xs) :
    (ps.zipWith (chooseKey T xs) ys).map (fun k => T.eval k xs) = ys := by
  induction ps generalizing ys with
  | nil => cases ys <;> simp_all
  | cons p ps ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons,List.map_cons,
        chooseKey_at _ _ _ _ (h p (by simp)), ih _ hlen (fun q hq => h q (by simp [hq]))]

private theorem zip_choose_off (T : Family) (xs x ys : Str) (ps : List (Str × Str))
    (hlen : ps.length = ys.length) (h : ∀ p ∈ ps, T.eval p.1 x = T.eval p.2 x) :
    (ps.zipWith (chooseKey T xs) ys).map (fun k => T.eval k x) = ps.map (fun p => T.eval p.1 x) := by
  induction ps generalizing ys with
  | nil => rfl
  | cons p ps ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zipWith_cons_cons,List.map_cons,
        chooseKey_off _ _ _ _ _ (h p (by simp)), ih _ hlen (fun q hq => h q (by simp [hq]))]

/-- The syntax and supportwise correctness parts of the exact mission predicate. -/
theorem scheme_correct (T : Family)
    (h : ∀ (lam : ℕ) (xs : Str), xs.length = lam → ∀ p ∈ (T.pairGen lam xs).support,
      T.eval p.1 xs ≠ T.eval p.2 xs ∧
      ∀ x : Str, x.length = lam → x ≠ xs → T.eval p.1 x = T.eval p.2 x) :
    (∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo → ∀ key ∈ ((scheme T).setup lam lo).support, ∀ x : Str, x.length = lam →
      ((scheme T).eval key x).length = lo) ∧
    (∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo → ∀ xs : Str, xs.length = lam → ∀ ys : Str, ys.length = lo →
      ∀ ek ∈ ((scheme T).sim1 lam lo xs).support, ∀ key ∈ ((scheme T).sim2 ek ys).support,
        (∀ x : Str, x.length = lam → x ≠ xs → (scheme T).eval key x = (scheme T).eval ek x) ∧
          (scheme T).eval key xs = ys ∧ ∀ x : Str, x.length = lam → ((scheme T).eval key x).length = lo) := by
  constructor
  · intro lam lo _ _ key hk x _
    obtain ⟨ks,hks,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    have hlen := (independent_support _ _ _ hks).1
    simp [scheme, hlen]
  · intro lam lo _ _ xs hxs ys hys ek hek key hk
    obtain ⟨ps,hps,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hek
    obtain ⟨hlen,hmem⟩ := independent_support _ _ _ hps
    rw [scheme, PMF.mem_support_pure_iff, equivocate_eq] at hk
    subst key
    have ht p hp := h lam xs hxs p (hmem p hp)
    have hsame := hlen.trans hys.symm
    refine ⟨?_, ?_, ?_⟩
    · intro x hx hne
      simpa [scheme, List.map_map, Function.comp_def] using
        zip_choose_off T xs x ys ps hsame (fun p hp => (ht p hp).2 x hx hne)
    · simpa [scheme] using zip_choose_at T xs ys ps hsame (fun p hp => (ht p hp).1)
    · intro x _
      simp [scheme, hlen, hys]

private theorem sum_le_length_mul {α : Type} (xs : List α) (f : α → ℕ) (b : ℕ)
    (hf : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    have he := Nat.add_le_add (hf x (by simp)) (ih fun y hy => hf y (by simp [hy]))
    omega

private theorem normalKey_length_le (ks : List Str) (lo b : ℕ) (hlo : 1 ≤ lo)
    (hlen : ks.length ≤ lo) (hb : ∀ k ∈ ks, k.length ≤ b) : (normalKey ks).length ≤ (2*b+6)*lo := by
  have hsum := (sum_le_length_mul ks List.length b hb).trans (Nat.mul_le_mul_right b hlen)
  simp only [normalKey, BeyondDS.tup_length_eq,List.map_cons,List.sum_cons,List.length_cons,List.length_nil]
  have hlin : 2*(1+lo*b+(lo+1)) = 2*lo*b+2*lo+4 := by ring
  have hlin' : (2*b+6)*lo = 2*lo*b+6*lo := by ring
  rw [hlin']
  have hr : 2*(1+(ks.map List.length).sum+(ks.length+1)) ≤ 2*(1+lo*b+(lo+1)) := by omega
  rw [hlin] at hr
  omega

private theorem zip_choose_bound (T : Family) (xs ys : Str) (ps : List (Str × Str)) (b : ℕ)
    (h : ∀ p ∈ ps, p.1.length ≤ b ∧ p.2.length ≤ b) :
    ∀ k ∈ ps.zipWith (chooseKey T xs) ys, k.length ≤ b := by
  induction ps generalizing ys with
  | nil => simp
  | cons p ps ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      intro k hk
      rw [List.zipWith_cons_cons,List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact chooseKey_bound T xs p y b (h p (by simp))
      · exact ih ys (fun q hq => h q (by simp [hq])) _ hk

/-- The full bound on both normal and equivocated keys, inclusive of the tuple framing. -/
theorem scheme_key_bound (T : Family) (c : ℕ)
    (h0 : ∀ lam : ℕ, ∀ k ∈ (T.keyGen lam).support, k.length ≤ c*(lam+1)^2)
    (h1 : ∀ (lam : ℕ) (xs : Str), xs.length = lam → ∀ p ∈ (T.pairGen lam xs).support,
      p.1.length ≤ c*(lam+1)^2 ∧ p.2.length ≤ c*(lam+1)^2) :
    ∃ C : ℕ, ∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo →
      (∀ key ∈ ((scheme T).setup lam lo).support, key.length ≤ C * (lam+1)^2 * lo) ∧
      ∀ xs : Str, xs.length = lam → ∀ ek ∈ ((scheme T).sim1 lam lo xs).support,
        ∀ ys : Str, ys.length = lo → ∀ key ∈ ((scheme T).sim2 ek ys).support,
          key.length ≤ C * (lam+1)^2 * lo := by
  refine ⟨2*c+6, ?_⟩
  intro lam lo hlam hlo
  have hcap : 2*(c*(lam+1)^2)+6 ≤ (2*c+6)*(lam+1)^2 := by
    have h : 1 ≤ (lam+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  have hf ks (hl : ks.length ≤ lo) (hk : ∀ k ∈ ks, k.length ≤ c*(lam+1)^2) :
      (normalKey ks).length ≤ (2*c+6)*(lam+1)^2*lo :=
    (normalKey_length_le _ _ _ hlo hl hk).trans (Nat.mul_le_mul_right _ hcap)
  constructor
  · intro k hk
    obtain ⟨ks,hks,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    obtain ⟨hl,hm⟩ := independent_support _ _ _ hks
    exact hf _ hl.le (fun k hk => h0 lam k (hm k hk))
  · intro xs hxs ek hek ys hys k hk
    obtain ⟨ps,hps,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hek
    obtain ⟨hl,hm⟩ := independent_support _ _ _ hps
    rw [scheme, PMF.mem_support_pure_iff, equivocate_eq] at hk
    subst k
    exact hf _ (by simp [hl, hys]) (zip_choose_bound _ _ _ _ _ (fun p hp => h1 lam xs hxs p (hm p hp)))

/-- Only efficiency and the exact key-distribution game remain once a bounded one-bit family is supplied. -/
theorem theorem_4_3_of_two_key_bundle (T : Family) (c : ℕ)
    (hc : ∀ (lam : ℕ) (xs : Str), xs.length = lam → ∀ p ∈ (T.pairGen lam xs).support,
      T.eval p.1 xs ≠ T.eval p.2 xs ∧
      ∀ x : Str, x.length = lam → x ≠ xs → T.eval p.1 x = T.eval p.2 x)
    (h0 : ∀ lam : ℕ, ∀ k ∈ (T.keyGen lam).support, k.length ≤ c*(lam+1)^2)
    (h1 : ∀ (lam : ℕ) (xs : Str), xs.length = lam → ∀ p ∈ (T.pairGen lam xs).support,
      p.1.length ≤ c*(lam+1)^2 ∧ p.2.length ≤ c*(lam+1)^2)
    (he : (scheme T).Efficient)
    (hs : ∀ A : RestrictedDec.Adversary, A.Valid →
      NoisyOWMPC.Negligible fun lam => |((seprfGame (scheme T) A lam) true).toReal - 1 / 2|) :
    ∃ F : SEPRF, F.Efficient ∧ F.IsSEPRF ∧ ∃ C : ℕ, ∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo →
      (∀ key ∈ (F.setup lam lo).support, key.length ≤ C * (lam + 1) ^ 2 * lo) ∧
        ∀ xs : Str, xs.length = lam → ∀ ek ∈ (F.sim1 lam lo xs).support,
          ∀ ys : Str, ys.length = lo → ∀ key ∈ (F.sim2 ek ys).support,
            key.length ≤ C * (lam + 1) ^ 2 * lo := by
  obtain ⟨hsyn,hcorr⟩ := scheme_correct T hc
  exact ⟨scheme T, he, ⟨hsyn,hcorr,hs⟩, scheme_key_bound T c h0 h1⟩

end TwoKeyBundle
end PPSLattice
end FILE_TwoKeyBundle

section FILE_TwoKeyFamily
set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice
namespace TwoKeyTree

def nodeWord {n : ℕ} (p : Node n) : Str := List.ofFn p.1 ++ [p.2]

def parseNode (n : ℕ) (w : Str) : Node n :=
  (fun i => w.getD i.val false, w.getD n false)

@[simp] theorem nodeWord_length {n : ℕ} (p : Node n) :
    (nodeWord p).length = n+1 := by simp [nodeWord]

@[simp] private theorem parseNode_roundtrip {n : ℕ} (p : Node n) : parseNode n (nodeWord p) = p := by
  apply Prod.ext
  · funext i
    change (List.ofFn p.1 ++ [p.2]).getD i.val false = _
    rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
    simp
  · change (List.ofFn p.1 ++ [p.2]).getD n false = _
    rw [List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.sub_self]
    rfl

def layerWord {n : ℕ} (m : Mask n) : Str :=
    BeyondDS.tup [nodeWord (m false false), nodeWord (m false true),
      nodeWord (m true false), nodeWord (m true true)]

def parseLayer (n : ℕ) (w : Str) : Mask n :=
  let fs := BeyondDS.untup w
  fun x t => parseNode n (fs.getD (2*x.toNat+t.toNat) [])

@[simp] private theorem parseLayer_roundtrip {n : ℕ} (m : Mask n) : parseLayer n (layerWord m) = m := by
  funext x t
  cases x <;> cases t <;> simp [parseLayer, layerWord]

@[simp] private theorem layerWord_length {n : ℕ} (m : Mask n) : (layerWord m).length = 8*n+16 := by
  rw [layerWord, BeyondDS.tup_length_eq]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    nodeWord_length]
  omega

def carrier {n : ℕ} (p : Node n) (ms : List (Mask n)) : Str :=
  BeyondDS.tup (nodeWord p :: ms.map layerWord)

def readCarrier (n : ℕ) (w : Str) : Node n × List (Mask n) :=
  let fs := BeyondDS.untup w
  (parseNode n (fs.getD 0 []), fs.tail.map (parseLayer n))

@[simp] private theorem readCarrier_roundtrip {n : ℕ} (p : Node n) (ms : List (Mask n)) :
    readCarrier n (carrier p ms) = (p,ms) := by
  simp [readCarrier, carrier, List.map_map, Function.comp_def, parseLayer_roundtrip]

private theorem carrier_length {n : ℕ} (p : Node n) (ms : List (Mask n)) :
    (carrier p ms).length = 2*((n+1) + (8*n+16)*ms.length + (ms.length+1)) := by
  have hl (ls : List (Mask n)) : ((ls.map layerWord).map List.length).sum = (8*n+16)*ls.length := by
    induction ls with
    | nil => simp
    | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons, layerWord_length, ih, List.length_cons, Nat.mul_succ]
      exact Nat.add_comm _ _
  rw [carrier, BeyondDS.tup_length_eq]
  simp only [List.map_cons, List.sum_cons, nodeWord_length, hl, List.length_cons, List.length_map]

private theorem carrier_poly {n : ℕ} (p : Node n) (ms : List (Mask n)) (hlen : ms.length = n) :
    (carrier p ms).length ≤ 24*(n+1)^2 := by
  rw [carrier_length, hlen]
  nlinarith

abbrev ExpansionFamily := (n : ℕ) → Expand n

def evalCarrier (g : ExpansionFamily) (key x : Str) : Bool :=
  let p := readCarrier x.length key
  evalBit (g x.length) p.1 p.2 x

abbrev HonestCoins (n : ℕ) := Node n × (Fin n → Mask n)
abbrev PairCoins (n d : ℕ) := Seed n × Seed n × Bool × (Fin d → LayerCoins n)

noncomputable def honest (n : ℕ) : PMF Str :=
  (PMF.uniformOfFintype (HonestCoins n)).map (fun cs => carrier cs.1 (List.ofFn cs.2))

def pairFromCoins (g : ExpansionFamily) (n : ℕ) (target : Str) (r : PairCoins n target.length) :
    Str × Str :=
  let s : Node n := (r.1, r.2.2.1)
  let t : Node n := (r.2.1, !r.2.2.1)
  let shared := masks (g n) s t target (List.ofFn r.2.2.2)
  (carrier s shared, carrier t shared)

noncomputable def equiv (g : ExpansionFamily) (n : ℕ) (target : Str) : PMF (Str × Str) :=
  (PMF.uniformOfFintype (PairCoins n target.length)).map (pairFromCoins g n target)

/-- A concrete pair-generating family with a fixed finite fair-coin sample space. -/
noncomputable def family (g : ExpansionFamily) : TwoKeyBundle.Family where
  keyGen := honest
  pairGen := equiv g
  eval := evalCarrier g

private theorem evalCarrier_roundtrip (g : ExpansionFamily) (x : Str) (p : Node x.length)
    (ms : List (Mask x.length)) : evalCarrier g (carrier p ms) x = evalBit (g x.length) p ms x := by
  simp [evalCarrier]

private theorem evalCarrier_roundtrip' (g : ExpansionFamily) (n : ℕ) (x : Str) (h : x.length = n)
    (p : Node n) (ms : List (Mask n)) : evalCarrier g (carrier p ms) x = evalBit (g n) p ms x := by
  subst n
  exact evalCarrier_roundtrip _ _ _ _

/-- Every paired key in the support has the exact target and off-target evaluation behavior. -/
theorem family_correct (g : ExpansionFamily) (n : ℕ) (target : Str) (ht : target.length = n)
    (p : Str × Str) (hp : p ∈ ((family g).pairGen n target).support) :
    (family g).eval p.1 target ≠ (family g).eval p.2 target ∧
      ∀ x : Str, x.length = n → x ≠ target → (family g).eval p.1 x = (family g).eval p.2 x := by
  change p ∈ (equiv g n target).support at hp
  rw [equiv] at hp
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  let s : Node n := (r.1, r.2.2.1)
  let t : Node n := (r.2.1, !r.2.2.1)
  let coins := List.ofFn r.2.2.2
  let shared := masks (g n) s t target coins
  have hst : s.2 ≠ t.2 := by cases h : r.2.2.1 <;> simp [s,t,h]
  constructor
  · change evalCarrier g (carrier s shared) target ≠ evalCarrier g (carrier t shared) target
    rw [evalCarrier_roundtrip' _ _ _ ht, evalCarrier_roundtrip' _ _ _ ht]
    exact target_differs (g n) s t hst target coins
  · intro x hx hne
    change evalCarrier g (carrier s shared) x = evalCarrier g (carrier t shared) x
    rw [evalCarrier_roundtrip' _ _ _ hx, evalCarrier_roundtrip' _ _ _ hx]
    exact congrArg Prod.snd (off_target_agrees (g n) s t hst target x (hx.trans ht.symm) hne coins)

theorem family_honest_key_length (g : ExpansionFamily) (n : ℕ) (k : Str)
    (hk : k ∈ ((family g).keyGen n).support) : k.length ≤ 24*(n+1)^2 := by
  change k ∈ (honest n).support at hk
  rw [honest] at hk
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
  exact carrier_poly _ _ List.length_ofFn

theorem family_pair_key_length (g : ExpansionFamily) (n : ℕ) (target : Str) (ht : target.length = n)
    (p : Str × Str) (hp : p ∈ ((family g).pairGen n target).support) :
    p.1.length ≤ 24*(n+1)^2 ∧ p.2.length ≤ 24*(n+1)^2 := by
  change p ∈ (equiv g n target).support at hp
  rw [equiv] at hp
  obtain ⟨r,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  unfold pairFromCoins
  exact ⟨carrier_poly _ _ (by simp [ht]), carrier_poly _ _ (by simp [ht])⟩

/-- The concrete HJO-style tree and its bundle give every algebraic, support and key-size
conclusion of the mission once their uniform machine and security hypotheses are supplied. -/
theorem theorem_4_3_of_expansion_family (g : ExpansionFamily)
    (he : (TwoKeyBundle.scheme (family g)).Efficient)
    (hs : ∀ A : RestrictedDec.Adversary, A.Valid → NoisyOWMPC.Negligible fun lam =>
       |((seprfGame (TwoKeyBundle.scheme (family g)) A lam) true).toReal - 1 / 2|) :
    ∃ F : SEPRF, F.Efficient ∧ F.IsSEPRF ∧ ∃ C : ℕ, ∀ lam lo : ℕ, 1 ≤ lam → 1 ≤ lo →
      (∀ key ∈ (F.setup lam lo).support, key.length ≤ C * (lam + 1) ^ 2 * lo) ∧
        ∀ xs : Str, xs.length = lam → ∀ ek ∈ (F.sim1 lam lo xs).support,
          ∀ ys : Str, ys.length = lo → ∀ key ∈ (F.sim2 ek ys).support,
            key.length ≤ C * (lam + 1) ^ 2 * lo :=
  TwoKeyBundle.theorem_4_3_of_two_key_bundle _ 24 (family_correct g) (family_honest_key_length g)
    (family_pair_key_length g) he hs

end TwoKeyTree
end PPSLattice
end FILE_TwoKeyFamily

section FILE_NativeTreeEval
set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace TwoKeyTree

abbrev RawNode := Str × Bool
abbrev RawMask := List RawNode
abbrev RawExpansion := Str → RawNode × RawNode

def rawXor (x y : Str) : Str := (x.zip y).map (fun p => xor p.1 p.2)

@[fun_prop] theorem poly_rawXor : Poly (fun x : Str × Str => rawXor x.1 x.2) := by
  unfold rawXor
  refine Poly.list_map (f := fun (_ : Str × Str) (p : Bool × Bool) => xor p.1 p.2) ?_
    Poly.list_zip
  exact Poly.comp (f := fun x : Bool × Bool => xor x.1 x.2) ⟨PolyProgram.boolXor⟩ Poly.snd

@[fun_prop] private theorem poly_bool_nat : Poly (Bool.toNat) := by
  refine ⟨PolyProgram.boolFunction encodeBool Nat.bits Bool.toNat ?_⟩
  intro a b h
  simpa [encodeBool] using h

def rawMaskGet (m : RawMask) (x t : Bool) : RawNode :=
  m.getD (2*x.toNat+t.toNat) ([],false)

@[fun_prop] private theorem poly_rawMaskGet : Poly (fun x : RawMask × Bool × Bool =>
    rawMaskGet x.1 x.2.1 x.2.2) := by
  unfold rawMaskGet
  fun_prop

/-- One evaluator transition on native binary data. The slice bounds the next seed by the
length of its predecessor, even if the expand program receives malformed data. -/
def rawStep (g : RawExpansion) (s : RawNode) (m : RawMask) (b : Bool) : RawNode :=
  let kids := g s.1
  let p := if b then kids.2 else kids.1
  let corr := rawMaskGet m b s.2
  (rawXor (p.1.take s.1.length) corr.1, xor p.2 corr.2)

@[fun_prop] private theorem poly_rawStep (g : RawExpansion) (hg : Poly g) :
    Poly (fun x : RawNode × RawMask × Bool => rawStep g x.1 x.2.1 x.2.2) := by
  unfold rawStep
  dsimp only
  have hk : Poly (fun x : RawNode × RawMask × Bool => g x.1.1) := Poly.comp hg (by fun_prop)
  have hp : Poly (fun x : RawNode × RawMask × Bool => if x.2.2 then (g x.1.1).2 else (g x.1.1).1) :=
    Poly.ite (by fun_prop) (Poly.comp Poly.snd hk) (Poly.comp Poly.fst hk)
  have hm : Poly (fun x : RawNode × RawMask × Bool => rawMaskGet x.2.1 x.2.2 x.1.2) := by fun_prop
  have hx : Poly (fun x : Bool × Bool => xor x.1 x.2) := ⟨PolyProgram.boolXor⟩
  have hs : Poly (fun x : RawNode × RawMask × Bool => x.1.1.length) := by fun_prop
  refine Poly.pair ?_ ?_
  · exact Poly.comp (f := fun p : Str × Str => rawXor p.1 p.2) poly_rawXor (Poly.pair
      (Poly.comp poly_take (Poly.pair (Poly.comp Poly.fst hp) hs)) (Poly.comp Poly.fst hm))
  · exact Poly.comp (f := fun p : Bool × Bool => xor p.1 p.2) hx
      (Poly.pair (Poly.comp Poly.snd hp) (Poly.comp Poly.snd hm))

private theorem rawStep_length (g : RawExpansion) (s : RawNode) (m : RawMask) (b : Bool) :
    (rawStep g s m b).1.length ≤ s.1.length := by
  simp [rawStep, rawXor]

/-- Run the finite-depth tree through a fold with a length-preserving state. -/
def rawFollow (g : RawExpansion) (s : RawNode) (ms : List RawMask) (w : Str) : RawNode :=
  (ms.zip w).foldl (fun p q => rawStep g p q.1 q.2) s

private theorem rawNode_encoding_length (s : RawNode) :
    (enc s).length = 6*s.1.length+2 := by
  cases s with
  | mk seed t =>
    change (encodePair (encodeList encodeBool) encodeBool (seed,t)).length = _
    rw [encodePair_length, BooleanLists.length]
    simp [encodeBool]
    omega

/-- The native tree evaluator has a uniform polynomial-time witness from its single-step
expansion program. The fold state never grows. -/
@[fun_prop] theorem poly_rawFollow (g : RawExpansion) (hg : Poly g) :
    Poly (fun x : RawNode × List RawMask × Str => rawFollow g x.1 x.2.1 x.2.2) := by
  let codeStep : PolyProgram (encodePair enc enc) enc
      (fun x : RawNode × (RawMask × Bool) => rawStep g x.1 x.2.1 x.2.2) := (poly_rawStep g hg).program
  have hStep : ∀ (s : RawNode) (p : RawMask × Bool),
      (enc (rawStep g s p.1 p.2)).length ≤ (enc s).length + 0*(2*(enc p).length+1) := by
    intro s p
    rw [rawNode_encoding_length, rawNode_encoding_length]
    have h := rawStep_length g s p.1 p.2
    omega
  let F := codeStep.listFoldLinear (([],false) : RawMask × Bool) 0 hStep
  have hf : Poly (fun x : List (RawMask × Bool) × RawNode =>
      x.1.foldl (fun p q => rawStep g p q.1 q.2) x.2) := ⟨F⟩
  unfold rawFollow
  have hz : Poly (fun x : RawNode × List RawMask × Str => x.2.1.zip x.2.2) :=
    Poly.comp Poly.list_zip Poly.snd
  exact Poly.comp hf (Poly.pair hz Poly.fst)

end TwoKeyTree
end PPSLattice
end FILE_NativeTreeEval

section FILE_ConstantStringMachine
set_option autoImplicit false

namespace QAlgorithms.Complexity
open Function Turing Turing.TM2

private abbrev Instr := Turing.TM2.Stmt (fun _ : Unit => Bool) Unit Bool

/-- Push the bits in reverse order so that the finished stack reads in the original order. -/
private def writeWord : Str → Instr → Instr
  | [], q => q
  | b :: w, q => writeWord w (.push () (fun _ => b) q)

private theorem stepAux_writeWord (w : Str) (q : Instr) (v : Bool) (s : Str) :
    Turing.TM2.stepAux (writeWord w q) v (fun _ => s) =
      Turing.TM2.stepAux q v (fun _ => w ++ s) := by
  induction w generalizing q s with
  | nil => rfl
  | cons b w ih =>
    rw [writeWord, ih, Turing.TM2.stepAux]
    congr 1

private def constantProgram (w : Str) : Instr :=
  .pop () (fun _ b => b.isSome) (.branch id (.goto (fun _ => ())) (writeWord w .halt))

private def constantMachine (w : Str) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := constantProgram w

private def clearingCfg (w : Str) (v : Bool) (s : Str) : (constantMachine w).Cfg where
  l := some ()
  var := v
  stk _ := s

private theorem step_cons (w : Str) (v b : Bool) (s : Str) :
    (constantMachine w).step (clearingCfg w v (b :: s)) =
      some (clearingCfg w true s) := by
  change some (Turing.TM2.stepAux (constantProgram w) v (fun _ => b :: s)) = _
  simp only [constantProgram, Turing.TM2.stepAux, List.head?_cons, Option.isSome_some,
    List.tail_cons, id_eq, Bool.cond_true, clearingCfg]
  congr 1

private theorem step_nil (w : Str) (v : Bool) :
    (constantMachine w).step (clearingCfg w v []) =
      some (haltList (constantMachine w) w) := by
  change some (Turing.TM2.stepAux (constantProgram w) v (fun _ => [])) = _
  have hu :
      Function.update (fun _ : Unit => ([] : Str)) () [] = (fun _ : Unit => ([] : Str)) := by
    funext k
    cases k
    simp
  simp only [constantProgram, Turing.TM2.stepAux, List.head?_nil, Option.isSome_none,
    List.tail_nil, id_eq, Bool.cond_false, hu, stepAux_writeWord, List.append_nil]
  unfold haltList
  congr 1

private theorem init_eq (w s : Str) :
    initList (constantMachine w) s = clearingCfg w false s := by
  unfold initList clearingCfg
  congr 1

private theorem run_clearing (w s : Str) (v : Bool) :
    (flip bind (constantMachine w).step)^[s.length + 1]
      (some (clearingCfg w v s)) = some (haltList (constantMachine w) w) := by
  induction s generalizing v with
  | nil =>
    change (constantMachine w).step (clearingCfg w v []) = _
    exact step_nil w v
  | cons b s ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind (constantMachine w).step)^[s.length + 1]
      ((constantMachine w).step (clearingCfg w v (b :: s))) = _
    rw [step_cons]
    exact ih true

/-- Clearing one stack takes one step per input bit; the fixed word is then emitted
by a single finite statement in the final step. -/
theorem polyTimeComputable_const (w : Str) : PolyTimeComputable (fun _ : Str => w) := by
  refine ⟨{ tm := constantMachine w
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1
            outputsFun := fun s => ?_ }⟩
  change TM2OutputsInTime (constantMachine w) (s.map id) (some (w.map id))
    ((Polynomial.X + 1 : Polynomial ℕ).eval s.length)
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  refine { steps := s.length + 1, steps_le_m := le_rfl, evals_in_steps := ?_ }
  change (flip bind (constantMachine w).step)^[s.length + 1]
    (some (initList (constantMachine w) (@List.map Bool Bool id s))) =
      some (haltList (constantMachine w) (@List.map Bool Bool id w))
  rw [List.map_id s, List.map_id w, init_eq]
  exact run_clearing w s false

end QAlgorithms.Complexity
end FILE_ConstantStringMachine

section FILE_StaticPart
set_option autoImplicit false
open QAlgorithms.Complexity

namespace PPSLattice

def figStaticPrefixFromFields (lam N n q : ℕ) (A s e P : Str) (i : ℕ)
    (r : List ℕ) : Str :=
  let wd := Nat.clog 2 q
  let m := n * wd
  figPreOut q n m N lam
    (decMat q n (Nat.clog 2 N * m) A) (decVec q wd n s)
    (decVec q wd (Nat.clog 2 N * m) e) (decMat q n lam P) 0 0 i [] r []

/-- Decode the parameters used by the input-independent part of Figure 1. -/
def figStaticPrefixFromCode (w : Str) : Str :=
  let fields := BeyondDS.untup w
  figStaticPrefixFromFields (BeyondDS.decNat (fields.getD 0 [])) (decBin (fields.getD 1 []))
    (BeyondDS.decNat (fields.getD 2 [])) (decBin (fields.getD 3 []))
    (fields.getD 4 []) (fields.getD 5 []) (fields.getD 6 []) (fields.getD 7 [])
    (decBin (fields.getD 10 [])) ((BeyondDS.untup (fields.getD 12 [])).map decBin)

/-- Emit the two-gate circuit that hardwires the static prefix decoded from `w`. -/
def figStaticCircuit (w : Str) : RestrictedDec.Circuit :=
  constCircuit (figInputLen w) (figStaticPrefixFromCode w)

@[simp] theorem figInputLen_figCode (lam N n q : ℕ) {m : ℕ}
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * m)) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) :
    figInputLen (figCode lam N n q A s e P et tg i mu r) =
      n * (n * Nat.clog 2 q) * Nat.clog 2 q := by
  simp [figInputLen, figCode]

private theorem coins_roundtrip (r : List ℕ) : r.map (decBin ∘ encBin) = r := by
  induction r <;> simp_all

theorem figStaticPrefixFromCode_figCode (lam N n q : ℕ) [NeZero q]
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * (n * Nat.clog 2 q))) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * (n * Nat.clog 2 q)) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) (b : Str) :
    figStaticPrefixFromCode (figCode lam N n q A s e P et tg i mu r) =
      figPreOut q n (n * Nat.clog 2 q) N lam A s e P et tg i mu r b := by
  simp [figStaticPrefixFromCode, figCode, coins_roundtrip]
  simp [figStaticPrefixFromFields]
  rfl

@[simp] theorem circSize_figStaticCircuit (w : Str) : circSize (figStaticCircuit w) = 2 :=
  circSize_constCircuit _ _

theorem figStaticCircuit_outputs_valid (w : Str) :
    ∀ j ∈ (figStaticCircuit w).outs, j < figInputLen w + (figStaticCircuit w).gates.length := by
  intro j hj
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hj
  cases b <;> simp [figStaticCircuit, constCircuit]

theorem figStaticCircuit_eval (lam N n q : ℕ) [NeZero q]
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * (n * Nat.clog 2 q))) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * (n * Nat.clog 2 q)) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) (b : Str)
    (hb : b.length = n * (n * Nat.clog 2 q) * Nat.clog 2 q) :
    (figStaticCircuit (figCode lam N n q A s e P et tg i mu r)).eval b =
      figPreOut q n (n * Nat.clog 2 q) N lam A s e P et tg i mu r b := by
  unfold figStaticCircuit
  rw [constCircuit_eval _ _ _ (by simpa only [figInputLen_figCode] using hb)]
  exact figStaticPrefixFromCode_figCode lam N n q A s e P et tg i mu r b

/-- Polynomial-time generation of the circuit code suffices for a Figure 1 static compiler. -/
theorem fig_static_part_compiler_of_code_polytime
    (h : PolyTimeComputable (fun w => (figStaticCircuit w).code)) :
    ∃ (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ),
      FigPartCompilerValid figPreOut K sC := by
  refine ⟨figStaticCircuit, fun _ _ _ _ => 2, ⟨_, h, fun _ => rfl⟩, ?_, ?_⟩
  · exact ⟨fun _ => encNat 2, polyTimeComputable_const _, fun _ => rfl⟩
  · intro lam N n q hq A s e P et tg i mu r _ _ _ _
    have : NeZero q := ⟨hq.ne_zero⟩
    refine ⟨le_of_eq (circSize_figStaticCircuit _), ?_⟩
    intro b hb
    exact figStaticCircuit_eval lam N n q A s e P et tg i mu r b hb

end PPSLattice
end FILE_StaticPart

section FILE_StaticSize
set_option autoImplicit false
open QAlgorithms.Complexity

namespace BeyondDS

private theorem length_of_mem_untupAux_le (cur w f : Str) (h : f ∈ untupAux cur w) :
    f.length ≤ cur.length + w.length := by
  cases w with
  | nil => simp [untupAux] at h
  | cons b w =>
    cases w with
    | nil => simp [untupAux] at h
    | cons c rest =>
      rw [untupAux] at h
      split at h
      · have hrec := length_of_mem_untupAux_le (b :: cur) rest f h
        simp only [List.length_cons] at hrec ⊢
        omega
      · split at h
        · rw [List.mem_cons] at h
          rcases h with rfl | hm
          · simp
          · have hrec := length_of_mem_untupAux_le [] rest f hm
            simp only [List.length_nil, List.length_cons] at hrec ⊢
            omega
        · have hrec := length_of_mem_untupAux_le cur rest f h
          simp only [List.length_cons] at hrec ⊢
          omega
termination_by w.length

theorem untup_field_length_le (w : Str) (k : ℕ) : ((untup w).getD k []).length ≤ w.length := by
  by_cases h : k < (untup w).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa only [List.length_nil, Nat.zero_add] using
      length_of_mem_untupAux_le [] w _ (List.getElem_mem h)
  · simp [Nat.le_of_not_lt h]

theorem decNat_le_length (w : Str) : decNat w ≤ w.length := by
  unfold decNat
  exact List.Sublist.length_le (List.takeWhile_sublist (l := w) id)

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

private theorem sum_map_const_of_eq {α : Type} (xs : List α) (f : α → ℕ) (k : ℕ)
    (h : ∀ x ∈ xs, f x = k) : (xs.map f).sum = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    simp [Nat.add_mul, Nat.add_comm]

private theorem length_encElems (q lam base : ℕ) (r : List ℕ) (xs : List (ZMod q)) :
    (encElems q lam base r xs).length = xs.length * (Nat.clog 2 q + lam) := by
  rw [encElems, List.length_flatten]
  rw [sum_map_const_of_eq _ _ (Nat.clog 2 q + lam), List.length_mapIdx]
  intro w hw
  rw [List.mem_mapIdx] at hw
  obtain ⟨i, hi, rfl⟩ := hw
  simp [AvoidPlast.fixedBits]

theorem figPreOut_length (q n m N lam : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N * m)) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N * m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (i : ℕ) (mu : Str) (r : List ℕ) (b : Str) :
    (figPreOut q n m N lam A s e P et tg i mu r b).length =
      (Nat.clog 2 N * m + n * lam) * (Nat.clog 2 q + lam) := by
  simp [figPreOut, length_encElems]

private theorem length_figStaticPrefixFromCode_eq (w : Str) :
    let fs := BeyondDS.untup w
    let lam := BeyondDS.decNat (fs.getD 0 [])
    let W := Nat.clog 2 (decBin (fs.getD 1 []))
    let n := BeyondDS.decNat (fs.getD 2 [])
    let Q := Nat.clog 2 (decBin (fs.getD 3 []))
    (figStaticPrefixFromCode w).length = (W * (n * Q) + n * lam) * (Q + lam) := by
  simp only [figStaticPrefixFromCode, figStaticPrefixFromFields, figPreOut_length]

theorem figStaticPrefixFromCode_length_le (w : Str) :
    (figStaticPrefixFromCode w).length ≤ 4 * (w.length + 1)^4 := by
  rw [length_figStaticPrefixFromCode_eq]
  let B := w.length + 1
  let fs := BeyondDS.untup w
  let lam := BeyondDS.decNat (fs.getD 0 [])
  let W := Nat.clog 2 (decBin (fs.getD 1 []))
  let n := BeyondDS.decNat (fs.getD 2 [])
  let Q := Nat.clog 2 (decBin (fs.getD 3 []))
  change (W * (n * Q) + n * lam) * (Q + lam) ≤ 4 * B^4
  have hB : 1 ≤ B := Nat.succ_pos _
  have hget (k : ℕ) : (fs.getD k []).length ≤ B :=
    (BeyondDS.untup_field_length_le w k).trans (Nat.le_succ _)
  have hlam := (BeyondDS.decNat_le_length (fs.getD 0 [])).trans (hget 0)
  have hW := (clog_decBin_le_length (fs.getD 1 [])).trans (hget 1)
  have hn := (BeyondDS.decNat_le_length (fs.getD 2 [])).trans (hget 2)
  have hQ := (clog_decBin_le_length (fs.getD 3 [])).trans (hget 3)
  have hmul : B*B ≤ B*(B*B) := by
    have h : B ≤ B*B := by simpa using Nat.mul_le_mul_left B hB
    exact Nat.mul_le_mul_left B h
  calc
    _ ≤ (B*(B*B) + B*(B*B)) * (B+B) :=
      Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul hW (Nat.mul_le_mul hn hQ))
        ((Nat.mul_le_mul hn hlam).trans hmul)) (Nat.add_le_add hQ hlam)
    _ = 4*B^4 := by ring

theorem figInputLen_le_length_pow (w : Str) : figInputLen w ≤ w.length^4 := by
  unfold figInputLen
  let fs := BeyondDS.untup w
  let n := BeyondDS.decNat (fs.getD 2 [])
  let Q := Nat.clog 2 (decBin (fs.getD 3 []))
  change n * (n * Q) * Q ≤ w.length^4
  have hn := (BeyondDS.decNat_le_length (fs.getD 2 [])).trans (BeyondDS.untup_field_length_le w 2)
  have hQ := (clog_decBin_le_length (fs.getD 3 [])).trans (BeyondDS.untup_field_length_le w 3)
  calc
    _ ≤ w.length * (w.length * w.length) * w.length :=
      Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.mul_le_mul hn hQ)) hQ
    _ = _ := by ring

private theorem sum_map_le_length_mul {α : Type} (xs : List α) (f : α → ℕ) (b : ℕ)
    (hf : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [Nat.add_comm _ b]
    exact Nat.add_le_add (hf x (by simp)) (ih fun y hy => hf y (by simp [hy]))

theorem constCircuit_code_length_le (ell : ℕ) (bits : Str) :
    (constCircuit ell bits).code.length ≤ 32 * ell + 76 + (4 * ell + 12) * bits.length := by
  let outputs := (bits.map fun b => if b then ell else ell+1).map encNat
  have hb (b : Bool) : (encNat (if b then ell else ell+1)).length ≤ ell + 2 := by
    cases b <;> simp [encNat]
  have hout : (BeyondDS.tup outputs).length ≤ (2 * ell + 6) * bits.length := by
    rw [BeyondDS.tup_length_eq]
    dsimp [outputs]
    simp only [List.map_map, List.length_map]
    have h := sum_map_le_length_mul bits
      (fun b => (encNat (if b then ell else ell+1)).length) (ell + 2) fun b _ => hb b
    calc
      _ ≤ 2 * (bits.length * (ell+2) + bits.length) := Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)
      _ = _ := by ring
  change (BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [encNat ell, encNat ell],
    BeyondDS.tup [encNat ell, encNat ell]], BeyondDS.tup outputs]).length ≤ _
  simp only [BeyondDS.tup_length_eq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_cons, List.length_nil, encNat, List.length_append, List.length_replicate] at hout ⊢
  have hdouble := Nat.mul_le_mul_left 2 hout
  have he : 2*((2*ell+6)*bits.length) = (4*ell+12)*bits.length := by ring
  rw [he] at hdouble
  omega

/-- The complete static compiler output, including its unary wire indices, has polynomial
length on every bit string, including malformed input. -/
theorem figStaticCircuit_code_length_le (w : Str) :
    (figStaticCircuit w).code.length ≤ 172 * (w.length + 1)^8 := by
  let B := w.length + 1
  change _ ≤ 172 * B^8
  have hB : 1 ≤ B := Nat.succ_pos _
  have h4 : 1 ≤ B^4 := Nat.one_le_pow _ _ hB
  have h48 : B^4 ≤ B^8 := Nat.pow_le_pow_right hB (by decide)
  have h8 : 1 ≤ B^8 := h4.trans h48
  have hsize := figStaticPrefixFromCode_length_le w
  have hell : figInputLen w ≤ B^4 := (figInputLen_le_length_pow w).trans
    (Nat.pow_le_pow_left (Nat.le_succ _) _)
  have hcoeff : 4*figInputLen w+12 ≤ 16*B^4 := by
    have h12 := Nat.mul_le_mul_left 12 h4
    have h4' := Nat.mul_le_mul_left 4 hell
    omega
  calc
    _ ≤ 32 * figInputLen w + 76 + (4 * figInputLen w + 12) *
        (figStaticPrefixFromCode w).length := constCircuit_code_length_le _ _
    _ ≤ 32 * B^8 + 76 * B^8 + (16 * B^4) * (4 * B^4) := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (hell.trans h48))
        (by simpa using Nat.mul_le_mul_left 76 h8)) (Nat.mul_le_mul hcoeff hsize)
    _ = _ := by ring

end PPSLattice
end FILE_StaticSize

section FILE_StaticWireCode
set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice

@[fun_prop] theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

private def wireClock (w : Str) : Str := squareClock (squareClock (true :: w))

@[fun_prop] private theorem poly_wireClock : Poly wireClock := by
  unfold wireClock
  fun_prop

@[simp] private theorem wireClock_length (w : Str) : (wireClock w).length = (w.length+1)^4 := by
  simp [wireClock]
  ring

private def boundedUnary (clock : Str) (n : ℕ) : Str := boundedReplicate clock n true ++ [false]

@[fun_prop] private theorem poly_boundedUnary : Poly (fun x : Str × ℕ => boundedUnary x.1 x.2) := by
  unfold boundedUnary
  fun_prop

private def boundedGate (clock : Str) (ell : ℕ) : Str :=
  BeyondDS.tup [boundedUnary clock ell, boundedUnary clock ell]

@[fun_prop] private theorem poly_boundedGate : Poly (fun x : Str × ℕ => boundedGate x.1 x.2) := by
  unfold boundedGate
  fun_prop

private def boundedOuts (clock : Str) (ell : ℕ) (bits : Str) : List Str :=
  bits.map fun bit => boundedUnary clock (if bit then ell else ell+1)

@[fun_prop] private theorem poly_boundedOuts :
    Poly (fun x : Str × ℕ × Str => boundedOuts x.1 x.2.1 x.2.2) := by
  unfold boundedOuts
  refine Poly.list_map (as := fun x : Str × ℕ × Str => x.2.2) ?_ ?_
  · fun_prop
  · exact Poly.comp Poly.snd Poly.snd

/-- Serialize a constant-output circuit using a clock for writing unary wire indices. -/
def constantCircuitCodeWithClock (w : Str) (ell : ℕ) (bits : Str) : Str :=
  let clock := wireClock w
  let gate := boundedGate clock ell
  BeyondDS.tup [BeyondDS.tup [gate, gate], BeyondDS.tup (boundedOuts clock ell bits)]

@[fun_prop] theorem poly_constantCircuitCodeWithClock :
    Poly (fun x : Str × ℕ × Str => constantCircuitCodeWithClock x.1 x.2.1 x.2.2) := by
  unfold constantCircuitCodeWithClock
  fun_prop

theorem constantCircuitCodeWithClock_eq (w : Str) (ell : ℕ) (bits : Str) (he : ell ≤ w.length^4) :
    constantCircuitCodeWithClock w ell bits = (constCircuit ell bits).code := by
  have hstrict : w.length^4 < (w.length+1)^4 := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
  have hbound : ell + 1 ≤ (wireClock w).length := by rw [wireClock_length]; omega
  have hu : boundedUnary (wireClock w) ell = encNat ell := by
    rw [boundedUnary, boundedReplicate_of_le _ _ _ (by omega)]
    rfl
  have hs : boundedUnary (wireClock w) (ell+1) = encNat (ell+1) := by
    rw [boundedUnary, boundedReplicate_of_le _ _ _ hbound]
    rfl
  have ho : (bits.map fun b => boundedUnary (wireClock w) (if b then ell else ell+1)) =
      bits.map (encNat ∘ fun b => if b then ell else ell+1) := by
    apply congrArg (fun f => bits.map f)
    funext b
    cases b <;> simp [hu, hs]
  unfold constantCircuitCodeWithClock boundedGate boundedOuts constCircuit RestrictedDec.Circuit.code
  simp only [List.map_cons, List.map_nil, List.map_map, hu, ho]

end PPSLattice
end FILE_StaticWireCode

section FILE_NativeTreeCodec
set_option autoImplicit false
set_option maxHeartbeats 700000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace TwoKeyTree

/-- Serialize the two children including their tags, with seed length given by the input word. -/
def expansionWord (g : ExpansionFamily) (w : Str) : Str :=
  let s : Seed w.length := fun i => w.getD i.val false
  nodeWord (g w.length s false) ++ nodeWord (g w.length s true)

def toRaw {n : ℕ} (p : Node n) : RawNode := (List.ofFn p.1, p.2)

def toRawMask {n : ℕ} (m : Mask n) : RawMask :=
  [toRaw (m false false), toRaw (m false true), toRaw (m true false), toRaw (m true true)]

@[simp] private theorem rawMaskGet_toRawMask {n : ℕ} (m : Mask n) (b t : Bool) :
    rawMaskGet (toRawMask m) b t = toRaw (m b t) := by
  cases b <;> cases t <;> rfl

private theorem rawXor_ofFn {n : ℕ} (a b : Seed n) :
    rawXor (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => xor (a i) (b i)) := by
  unfold rawXor
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

@[simp] theorem toRaw_xorNode {n : ℕ} (a b : Node n) :
    toRaw (xorNode a b) = (rawXor (toRaw a).1 (toRaw b).1, xor (toRaw a).2 (toRaw b).2) := by
  simp [toRaw, xorNode, rawXor_ofFn]

def nativeExpand (expand : Str → Str) (w : Str) : RawNode × RawNode :=
  let code := expand w
  let n := w.length
  ((code.take n, code.getD n false), ((code.drop (n+1)).take n, code.getD (2*n+1) false))

@[fun_prop] theorem poly_nativeExpand (expand : Str → Str) (h : Poly expand) : Poly (nativeExpand expand) := by
  unfold nativeExpand
  dsimp only
  have hLen : Poly (List.length : Str → ℕ) := Poly.list_length
  have h1 : Poly (fun _ : Str => 1) := OAI.MetricKMedian.Binary.Automatic.Poly.const 1
  have h2 : Poly (fun _ : Str => 2) := OAI.MetricKMedian.Binary.Automatic.Poly.const 2
  have hAdd : Poly (fun w : Str => w.length+1) := Poly.comp (f := fun p : ℕ × ℕ => p.1+p.2) Poly.nat_add (Poly.pair hLen h1)
  have hMul : Poly (fun w : Str => 2*w.length+1) := Poly.comp (f := fun p : ℕ × ℕ => p.1+p.2) Poly.nat_add
    (Poly.pair (Poly.comp Poly.nat_mul (Poly.pair h2 hLen)) h1)
  exact Poly.pair (Poly.pair (Poly.comp poly_take (Poly.pair h hLen))
    (Poly.comp (poly_getD false) (Poly.pair h hLen)))
    (Poly.pair (Poly.comp poly_take (Poly.pair (Poly.comp poly_drop (Poly.pair h hAdd)) hLen))
      (Poly.comp (poly_getD false) (Poly.pair h hMul)))

private theorem decode_two_nodes {n : ℕ} (p q : Node n) :
    let code := nodeWord p ++ nodeWord q
    ((code.take n, code.getD n false), ((code.drop (n+1)).take n, code.getD (2*n+1) false)) =
      (toRaw p, toRaw q) := by
  dsimp only
  have htake (r : Node n) (xs : Str) : (nodeWord r ++ xs).take n = List.ofFn r.1 := by
    unfold nodeWord
    rw [List.append_assoc, List.take_left' List.length_ofFn]
  have hget (r : Node n) (xs : Str) : (nodeWord r ++ xs).getD n false = r.2 := by
    unfold nodeWord
    rw [List.append_assoc, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn, Nat.sub_self]
    rfl
  rw [htake, hget, List.drop_left' (nodeWord_length p)]
  have hsum : 2*n+1 = (n+1)+n := by omega
  rw [hsum, List.getD_append_right _ _ _ _ (by simp), nodeWord_length, Nat.add_sub_cancel_left]
  rw [← List.append_nil (nodeWord q), htake, hget]
  rfl

private theorem nativeExpand_atLength (g : ExpansionFamily) (w : Str) (n : ℕ) (h : w.length = n) :
    nativeExpand (expansionWord g) w =
      (toRaw (g n (fun i => w.getD i.val false) false),
        toRaw (g n (fun i => w.getD i.val false) true)) := by
  subst n
  exact decode_two_nodes _ _

theorem nativeExpand_roundtrip (g : ExpansionFamily) {n : ℕ} (s : Seed n) :
    nativeExpand (expansionWord g) (List.ofFn s) = (toRaw (g n s false), toRaw (g n s true)) := by
  rw [nativeExpand_atLength g (List.ofFn s) n List.length_ofFn]
  have hs : (fun i : Fin n => (List.ofFn s).getD i.val false) = s := by
    funext i
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  rw [hs]

private theorem rawStep_roundtrip (g : ExpansionFamily) {n : ℕ} (p : Node n) (m : Mask n) (b : Bool) :
    rawStep (nativeExpand (expansionWord g)) (toRaw p) (toRawMask m) b = toRaw (step (g n) p m b) := by
  have hr := nativeExpand_roundtrip g p.1
  unfold rawStep step
  dsimp only
  simp only [show (toRaw p).1 = List.ofFn p.1 from rfl, hr, rawMaskGet_toRawMask, toRaw_xorNode]
  cases b <;> simp [toRaw, List.take_of_length_le]

/-- The bounded native loop exactly realizes the mathematical evaluator for all path/mask lengths. -/
theorem rawFollow_roundtrip (g : ExpansionFamily) {n : ℕ} (p : Node n) (ms : List (Mask n)) (x : Str) :
    rawFollow (nativeExpand (expansionWord g)) (toRaw p) (ms.map toRawMask) x = toRaw (follow (g n) p ms x) := by
  induction ms generalizing p x with
  | nil => rfl
  | cons m ms ih =>
    cases x with
    | nil => rfl
    | cons b x =>
      change rawFollow _ (rawStep _ (toRaw p) (toRawMask m) b) (ms.map toRawMask) x = _
      rw [rawStep_roundtrip]
      exact ih _ _

private def rawParseNode (clock bits : Str) : RawNode :=
  ((boundedRange clock clock.length).map (fun j => bits.getD j false), bits.getD clock.length false)

@[fun_prop] private theorem poly_rawParseNode : Poly (fun p : Str × Str => rawParseNode p.1 p.2) := by
  unfold rawParseNode
  have hr : Poly (fun p : Str × Str => boundedRange p.1 p.1.length) :=
    Poly.comp poly_boundedRange (Poly.pair Poly.fst (Poly.comp Poly.list_length Poly.fst))
  have hs : Poly (fun x : (Str × Str) × ℕ => x.1.2.getD x.2 false) :=
    Poly.comp (poly_getD false) (Poly.pair (Poly.comp Poly.snd Poly.fst) Poly.snd)
  exact Poly.pair (Poly.list_map (f := fun (p : Str × Str) j => p.2.getD j false) hs hr)
    (Poly.comp (poly_getD false) (Poly.pair Poly.snd (Poly.comp Poly.list_length Poly.fst)))

private theorem rawParseNode_eq (w bits : Str) : rawParseNode w bits = toRaw (parseNode w.length bits) := by
  unfold rawParseNode toRaw parseNode
  rw [boundedRange_of_le _ _ le_rfl]
  congr 1
  apply List.ext_getElem <;> simp

private def rawParseLayer (x word : Str) : RawMask :=
  let fs := BeyondDS.untup word
  [rawParseNode x (fs.getD 0 []), rawParseNode x (fs.getD 1 []),
    rawParseNode x (fs.getD 2 []), rawParseNode x (fs.getD 3 [])]

@[fun_prop] private theorem poly_rawParseLayer : Poly (fun p : Str × Str => rawParseLayer p.1 p.2) := by
  unfold rawParseLayer
  dsimp only
  fun_prop

private theorem rawParseLayer_eq (w word : Str) :
    rawParseLayer w word = toRawMask (parseLayer w.length word) := by
  simp [rawParseLayer, rawParseNode_eq, toRawMask, parseLayer]

private def nativeEvalCarrier (expand : Str → Str) (key input : Str) : Bool :=
  let fs := BeyondDS.untup key
  (rawFollow (nativeExpand expand) (rawParseNode input (fs.getD 0 []))
    (fs.tail.map (rawParseLayer input)) input).2

theorem nativeEvalCarrier_correct (g : ExpansionFamily) (key input : Str) :
    nativeEvalCarrier (expansionWord g) key input = evalCarrier g key input := by
  unfold nativeEvalCarrier evalCarrier readCarrier
  dsimp only
  have hm : rawParseLayer input = toRawMask ∘ parseLayer input.length := funext (rawParseLayer_eq input)
  rw [rawParseNode_eq, hm, ← List.map_map, rawFollow_roundtrip]
  rfl

/-- Exact polynomial-time tree evaluation on key and input strings with native expansion. -/
theorem poly_evalCarrier (g : ExpansionFamily) (h : Poly (expansionWord g)) :
    Poly (fun x : Str × Str => evalCarrier g x.1 x.2) := by
  have he : (fun x : Str × Str => evalCarrier g x.1 x.2) = fun x =>
      nativeEvalCarrier (expansionWord g) x.1 x.2 := funext fun x =>
    (nativeEvalCarrier_correct g x.1 x.2).symm
  rw [he]
  unfold nativeEvalCarrier
  dsimp only
  let f := fun p : Str × Str => (BeyondDS.untup p.1).tail
  have hf : Poly f := Poly.comp Poly.list_tail (Poly.comp poly_untup Poly.fst)
  have hm : Poly (fun x : Str × Str => (f x).map (rawParseLayer x.2)) :=
    Poly.list_map (f := fun (p : Str × Str) y => rawParseLayer p.2 y)
      (Poly.comp poly_rawParseLayer (Poly.pair (Poly.comp Poly.snd Poly.fst) Poly.snd)) hf
  have hn : Poly (fun x : Str × Str => rawParseNode x.2 ((BeyondDS.untup x.1).getD 0 [])) := by
    fun_prop
  exact Poly.comp Poly.snd (Poly.comp (poly_rawFollow _ (poly_nativeExpand _ h))
    (Poly.pair hn (Poly.pair hm Poly.snd)))

end TwoKeyTree
end PPSLattice
end FILE_NativeTreeCodec

section FILE_NativeTreeDeterministic
set_option autoImplicit false
set_option maxHeartbeats 700000
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace TwoKeyBundle

@[fun_prop] private theorem poly_pairDecode : Poly pairDecode := by
  unfold pairDecode
  fun_prop

@[fun_prop] private theorem poly_getPairs : Poly getPairs := by
  unfold getPairs
  refine Poly.list_map (f := fun (_ : List Str) w => pairDecode w) (Poly.comp poly_pairDecode Poly.snd) ?_
  fun_prop

private def equivTag (fs : List Str) : Bool :=
  let first := fs.getD 0 []
  (decide (first.length = 1)) && first.getD 0 false

private theorem equivTag_true (fs : List Str) : equivTag fs = true ↔ fs.getD 0 [] = [true] := by
  unfold equivTag
  dsimp only
  cases fs.getD 0 [] with
  | nil => decide
  | cons b bs => cases bs <;> simp

@[fun_prop] private theorem poly_equivTag : Poly equivTag := by
  unfold equivTag
  dsimp only
  fun_prop

@[fun_prop] private theorem poly_keys : Poly keys := by
  unfold keys
  dsimp only
  have he : (fun w : Str => if (BeyondDS.untup w).getD 0 [] = [true] then
      (getPairs (BeyondDS.untup w)).map Prod.fst else (BeyondDS.untup w).tail) =
    (fun w : Str => if equivTag (BeyondDS.untup w) then (getPairs (BeyondDS.untup w)).map Prod.fst
      else (BeyondDS.untup w).tail) := by
    funext w
    by_cases h : (BeyondDS.untup w).getD 0 [] = [true]
    · simp only [if_pos h, if_pos ((equivTag_true _).mpr h)]
    · simp only [if_neg h, if_neg (fun ht => h ((equivTag_true _).mp ht))]
  rw [he]
  refine Poly.ite (Poly.comp poly_equivTag poly_untup) ?_ (Poly.comp Poly.list_tail poly_untup)
  exact Poly.list_map (f := fun (_ : Str) (p : Str × Str) => p.1) (Poly.comp Poly.fst Poly.snd)
    (Poly.comp poly_getPairs poly_untup)

@[fun_prop] private theorem poly_normalKey : Poly normalKey := by
  unfold normalKey
  fun_prop

@[fun_prop] private theorem poly_bool_eq : Poly (fun p : Bool × Bool => decide (p.1=p.2)) :=
  ⟨PolyProgram.boolEq⟩

private theorem poly_chosenFields (T : Family) (hT : Poly (fun x : Str × Str => T.eval x.1 x.2)) :
    Poly (fun x : Str × (Str × Str) × Bool => chooseKey T x.1 x.2.1 x.2.2) := by
  unfold chooseKey
  apply Poly.ite_prop (p := fun x : Str × (Str × Str) × Bool => T.eval x.2.1.1 x.1 = x.2.2)
  · have hp : Poly (fun x : Str × (Str × Str) × Bool => T.eval x.2.1.1 x.1) := by
      exact Poly.comp (g := fun x : Str × (Str × Str) × Bool => (x.2.1.1,x.1)) hT (by fun_prop)
    exact Poly.comp poly_bool_eq (Poly.pair hp (Poly.comp Poly.snd Poly.snd))
  · fun_prop
  · fun_prop

/-- The deterministic evaluator of the independent-coordinate bundle runs in polynomial time. -/
theorem poly_bundle_eval (T : Family) (hT : Poly (fun x : Str × Str => T.eval x.1 x.2)) :
    Poly (fun x : Str × Str => (scheme T).eval x.1 x.2) := by
  change Poly (fun x : Str × Str => (keys x.1).map (fun k => T.eval k x.2))
  exact Poly.list_map (f := fun (x : Str × Str) k => T.eval k x.2)
    (Poly.comp hT (Poly.pair Poly.snd (Poly.comp Poly.snd Poly.fst)))
    (Poly.comp poly_keys Poly.fst)

/-- The deterministic Sim2 map runs in polynomial time under the same hypothesis. -/
theorem poly_bundle_equivocate (T : Family) (hT : Poly (fun x : Str × Str => T.eval x.1 x.2)) :
    Poly (fun x : Str × Str => equivocate T x.1 x.2) := by
  let inputs := fun x : Str × Str => (getPairs (BeyondDS.untup x.1)).zip x.2
  let choice := fun (x : Str × Str) (p : (Str × Str) × Bool) =>
    chooseKey T ((BeyondDS.untup x.1).getD 1 []) p.1 p.2
  have he : (fun x : Str × Str => normalKey ((inputs x).map (choice x))) =
      (fun x => equivocate T x.1 x.2) := by
    funext x
    simp only [inputs, choice, List.map_zip_eq_zipWith, equivocate]
    rfl
  rw [← he]
  have hMany : Poly inputs :=
    Poly.comp Poly.list_zip (Poly.pair (Poly.comp poly_getPairs (Poly.comp poly_untup Poly.fst)) Poly.snd)
  have hChoose := poly_chosenFields T hT
  have hp : Poly (fun x : (Str × Str) × ((Str × Str) × Bool) => choice x.1 x.2) := by
    have ht : Poly (fun x : (Str × Str) × ((Str × Str) × Bool) => ((BeyondDS.untup x.1.1).getD 1 [])) := by
      fun_prop
    exact Poly.comp hChoose (Poly.pair ht Poly.snd)
  exact Poly.comp poly_normalKey (Poly.list_map hp hMany)

end TwoKeyBundle
namespace NativeTupleMachines

def decodePair (w : Str) : Str × Str :=
  ((BeyondDS.untup w).getD 0 [], (BeyondDS.untup w).getD 1 [])

@[fun_prop] theorem poly_decodePair : Poly decodePair := by
  unfold decodePair
  fun_prop

@[simp] theorem decodePair_tup (x : Str × Str) : decodePair (BeyondDS.tup [x.1,x.2]) = x := by
  simp [decodePair]

theorem raw_of_poly {f : Str → Str} (hf : Poly f) : PolyTimeComputable f := by
  obtain ⟨M⟩ := hf
  let P : PolyProgram (id : Str → Str) (id : Str → Str) f :=
    ((BooleanLists.packProgram.comp M).comp BooleanLists.unpackProgram).congr f (fun _ => rfl)
  exact ⟨P.stock⟩

theorem polyTimeOn_tup_two_of_native (f : Str × Str → Str) (h : Poly f) :
    PolyTimeOn (fun x : Str × Str => BeyondDS.tup [x.1,x.2]) f := by
  refine ⟨fun w => f (decodePair w), raw_of_poly (Poly.comp h poly_decodePair), ?_⟩
  intro x
  exact congrArg f (decodePair_tup x)

theorem pptSampler_pure_tup_two_of_native (f : Str × Str → Str) (h : Poly f) :
    PPTSampler (fun x : Str × Str => BeyondDS.tup [x.1,x.2]) (fun x => PMF.pure (f x)) := by
  let m : Str → Str := fun w => f (decodePair ((BeyondDS.untup w).getD 0 []))
  have hfirst : Poly (fun w : Str => (BeyondDS.untup w).getD 0 []) := by fun_prop
  refine ⟨m, 0, raw_of_poly (Poly.comp h (Poly.comp poly_decodePair hfirst)), ?_⟩
  intro x
  have he (c : Fin ((0 : Polynomial ℕ).eval (BeyondDS.tup [x.1,x.2]).length) → Bool) :
      m (BeyondDS.tup [BeyondDS.tup [x.1,x.2], List.ofFn c]) = f x := by
    simp [m]
  simp_rw [he]
  exact (PMF.map_const _ _).symm

end NativeTupleMachines

namespace TwoKeyTree

/-- Exact evaluation for the mission's framed evaluator contract, from a native expander. -/
theorem scheme_eval_polyTimeOn (g : ExpansionFamily) (hg : Poly (expansionWord g)) :
    PolyTimeOn (fun x : Str × Str => BeyondDS.tup [x.1,x.2])
      (fun x => (TwoKeyBundle.scheme (family g)).eval x.1 x.2) :=
  NativeTupleMachines.polyTimeOn_tup_two_of_native _
    (TwoKeyBundle.poly_bundle_eval (family g) (poly_evalCarrier g hg))

/-- Exact Sim2, using zero fair coins after a key has been produced by Sim1. -/
theorem scheme_sim2_pptSampler (g : ExpansionFamily) (hg : Poly (expansionWord g)) :
    PPTSampler (fun x : Str × Str => BeyondDS.tup [x.1,x.2])
      (fun x => (TwoKeyBundle.scheme (family g)).sim2 x.1 x.2) :=
  NativeTupleMachines.pptSampler_pure_tup_two_of_native _
    (TwoKeyBundle.poly_bundle_equivocate (family g) (poly_evalCarrier g hg))

end TwoKeyTree

end PPSLattice
end FILE_NativeTreeDeterministic

section FILE_UniformCoinLaws
set_option autoImplicit false

namespace PPSLattice
namespace UniformCoins

/-- Reindexing a finite uniform sample by an equivalence preserves uniformity. -/
theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, ← Fintype.card_congr e]
  rw [tsum_eq_single (e.symm b)]
  · simp [PMF.uniformOfFintype_apply]
  · intro a ha
    have hb : b ≠ e a := by
      intro h
      exact ha ((e.eq_symm_apply).mpr h.symm)
    simp [hb]

/-- Two independent finite uniform samples are jointly uniform. -/
theorem prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    ((PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (a, ·)) =
      PMF.uniformOfFintype (α × β) := by
  classical
  ext p
  rw [PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply, tsum_eq_single p.2]
    · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv]
    · intro b hb
      simp [Prod.ext_iff, Ne.symm hb]
  · intro a ha
    have hz : (PMF.map (a, ·) (PMF.uniformOfFintype β)) p = 0 := by
      rw [PMF.map_apply]
      simp [Prod.ext_iff, Ne.symm ha]
    simp [hz]

/-- A projection of a uniformly sampled finite product is uniform. -/
theorem map_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  rw [← prod]
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.bind_pure]

/-- Restricting a uniformly sampled Boolean word to its first `a` positions is exactly uniform. -/
theorem map_prefix (a b : ℕ) :
    (PMF.uniformOfFintype (Fin (a+b) → Bool)).map (fun w (i : Fin a) => w (Fin.castAdd b i)) =
      PMF.uniformOfFintype (Fin a → Bool) := by
  let e₁ : (Fin (a+b) → Bool) ≃ (Fin a ⊕ Fin b → Bool) := Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)
  let e₂ : (Fin a ⊕ Fin b → Bool) ≃ ((Fin a → Bool) × (Fin b → Bool)) := Equiv.sumArrowEquivProdArrow _ _ _
  let e := e₁.trans e₂
  have he : (Prod.fst ∘ e) = (fun w (i : Fin a) => w (Fin.castAdd b i)) := rfl
  rw [← he, ← PMF.map_comp, map_equiv, map_fst]

end UniformCoins
end PPSLattice
end FILE_UniformCoinLaws

section FILE_NativeSamplerBridge
set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary.Automatic

namespace PPSLattice
namespace UniformCoins

theorem map_prefix_of_le {n m : ℕ} (h : n ≤ m) :
    (PMF.uniformOfFintype (Fin m → Bool)).map (fun c (i : Fin n) => c (Fin.castLE h i)) =
      PMF.uniformOfFintype (Fin n → Bool) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact map_prefix n k

theorem ofFn_take_prefix {n m : ℕ} (h : n ≤ m) (c : Fin m → Bool) :
    (List.ofFn c).take n = List.ofFn (fun i : Fin n => c (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    simp

end UniformCoins

/-- A uniform sampler may reserve a polynomial upper bound on its fair-coin budget, provided
its native program uses only the stated number of coins on each coded input. -/
theorem PPTSampler.of_native_prefix {ι : Type} (code : ι → Str) (need : ι → ℕ) (law : ι → PMF Str)
    (f : Str × Str → Str) (hf : Poly f) (p : Polynomial ℕ)
    (hbound : ∀ a, need a ≤ p.eval (code a).length)
    (hprefix : ∀ a r, f (code a, r.take (need a)) = f (code a,r))
    (hlaw : ∀ a, law a = (PMF.uniformOfFintype (Fin (need a) → Bool)).map (fun r => f (code a,List.ofFn r))) :
    PPTSampler code law := by
  refine ⟨fun w => f (NativeTupleMachines.decodePair w), p,
    NativeTupleMachines.raw_of_poly (Poly.comp hf NativeTupleMachines.poly_decodePair), ?_⟩
  intro a
  change law a = (PMF.uniformOfFintype (Fin (p.eval (code a).length) → Bool)).map
    (fun c => f (NativeTupleMachines.decodePair (BeyondDS.tup [code a,List.ofFn c])))
  simp only [show ∀ w, NativeTupleMachines.decodePair (BeyondDS.tup [code a,w]) = (code a,w) from
    fun w => NativeTupleMachines.decodePair_tup (code a,w)]
  rw [hlaw, ← UniformCoins.map_prefix_of_le (hbound a), PMF.map_comp]
  apply congrArg ((PMF.uniformOfFintype (Fin (p.eval (code a).length) → Bool)).map)
  funext c
  change f (code a,List.ofFn (fun i : Fin (need a) => c (Fin.castLE (hbound a) i))) = f (code a,List.ofFn c)
  rw [← UniformCoins.ofFn_take_prefix (hbound a), hprefix]

end PPSLattice
end FILE_NativeSamplerBridge

section FILE_RecodeSampler
set_option autoImplicit false
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Polynomial

namespace PPSLattice

/-- A fixed polynomial with natural coefficients is a polynomial-time binary operation. -/
theorem poly_eval_fixed (p : ℕ[X]) : Poly (fun n : ℕ => p.eval n) := by
  have hpow (k : ℕ) : Poly (fun n : ℕ => n ^ k) := by
    induction k with
    | zero => simpa only [pow_zero] using (OAI.MetricKMedian.Binary.Automatic.Poly.const (α := ℕ) (1 : ℕ))
    | succ k ih =>
      simp only [pow_succ]
      exact Poly.comp (show Poly (fun x : ℕ × ℕ => x.1 * x.2) from ⟨PolyProgram.natMul⟩)
        (Poly.pair ih Poly.identity)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.comp (show Poly (fun x : ℕ × ℕ => x.1 + x.2) from ⟨PolyProgram.natAdd⟩)
      (Poly.pair hp hq)
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    change Poly (fun n : ℕ => a * n ^ k)
    exact Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) ⟨PolyProgram.natMul⟩
      (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const a) (hpow k))

theorem natPolynomial_eval_mono (p : ℕ[X]) {n m : ℕ} (h : n ≤ m) :
    p.eval n ≤ p.eval m := by
  simp only [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

/-- Deterministic algorithms can use any exact polynomial-time change of input code. -/
theorem PolyTimeOn.recode_native {ι : Type} {oldCode newCode out : ι → Str}
    (h : PolyTimeOn oldCode out) (recode : Str → Str) (hr : Poly recode)
    (hcode : ∀ a, recode (newCode a) = oldCode a) : PolyTimeOn newCode out := by
  obtain ⟨machine, hm, hresult⟩ := h
  have hf : Poly (fun w => machine (recode w)) := Poly.comp (f := machine) (g := recode)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable (f := machine) hm) hr
  refine ⟨fun w => machine (recode w), NativeTupleMachines.raw_of_poly hf, ?_⟩
  intro a
  change machine (recode (newCode a)) = out a
  rw [hcode, hresult]

/-- An exact fair-coin sampler can use a polynomial-time change of input code. Use a
polynomial upper bound on the reserve, and use precisely the old code's coin count. -/
theorem PPTSampler.recode_native {ι : Type} {oldCode newCode : ι → Str} {law : ι → PMF Str}
    (h : PPTSampler oldCode law) (recode : Str → Str) (hr : Poly recode)
    (hcode : ∀ a, recode (newCode a) = oldCode a)
    (q : ℕ[X]) (hlen : ∀ a, (oldCode a).length ≤ q.eval (newCode a).length) :
    PPTSampler newCode law := by
  obtain ⟨machine, p, hm, hresult⟩ := h
  let need := fun a => p.eval (oldCode a).length
  let f := fun w : Str × Str =>
    let input := recode w.1
    machine (BeyondDS.tup [input, w.2.take (p.eval input.length)])
  have hinput : Poly (fun w : Str × Str => recode w.1) := Poly.comp hr Poly.fst
  have htake : Poly (fun w : Str × Str => w.2.take (p.eval (recode w.1).length)) :=
    Poly.comp poly_take (Poly.pair Poly.snd (Poly.comp (poly_eval_fixed p)
      (Poly.comp Poly.list_length hinput)))
  have hfields : Poly (fun w : Str × Str => [recode w.1, w.2.take (p.eval (recode w.1).length)]) :=
    Poly.comp Poly.list_cons (Poly.pair hinput
      (Poly.comp Poly.list_cons (Poly.pair htake (OAI.MetricKMedian.Binary.Automatic.Poly.const []))))
  have hf : Poly f := Poly.comp (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hm)
    (Poly.comp poly_tup hfields)
  refine PPTSampler.of_native_prefix newCode need law f hf (p.comp q) ?_ ?_ ?_
  · intro a
    exact (natPolynomial_eval_mono p (hlen a)).trans_eq Polynomial.eval_comp.symm
  · intro a r
    simp [f, need, hcode, List.take_take]
  · intro a
    rw [hresult a]
    congr 1
    funext c
    have hl : (List.ofFn c).length = p.eval (oldCode a).length := List.length_ofFn
    simp [f, hcode, List.take_of_length_le hl.le]

/-- The time bound of the code map supplies the polynomial reserve automatically. -/
theorem PPTSampler.recode_native_auto {ι : Type} {oldCode newCode : ι → Str}
    {law : ι → PMF Str} (h : PPTSampler oldCode law) (recode : Str → Str) (hr : Poly recode)
    (hcode : ∀ a, recode (newCode a) = oldCode a) : PPTSampler newCode law := by
  have hPT : PolyTimeOn newCode oldCode :=
    ⟨recode, NativeTupleMachines.raw_of_poly hr, hcode⟩
  let base := fun a => (newCode a).length + 2
  obtain ⟨d, hd⟩ := hPT.outputLength_le_pow_of_inputLength_le_pow base 1
    (fun _ => by simp [base]) (fun _ => by simp [base])
  apply h.recode_native recode hr hcode ((Polynomial.X + 2)^d)
  intro a
  simpa [base] using hd a

/-- Map the output of a sampler and allow the map to read the original input code. The
original fair-coin budget is preserved. -/
theorem PPTSampler.map_native {ι : Type} {code : ι → Str} {law : ι → PMF Str}
    (h : PPTSampler code law) (attach : Str × Str → Str) (ha : Poly attach) :
    PPTSampler code (fun a => (law a).map (fun y => attach (code a, y))) := by
  obtain ⟨machine,p,hm,hresult⟩ := h
  let f := fun w : Str => attach ((NativeTupleMachines.decodePair w).1, machine w)
  have hfirst : Poly (fun w => (NativeTupleMachines.decodePair w).1) :=
    Poly.comp Poly.fst NativeTupleMachines.poly_decodePair
  have hf : Poly f := Poly.comp ha (Poly.pair hfirst (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hm))
  refine ⟨f, p, NativeTupleMachines.raw_of_poly hf, ?_⟩
  intro a
  dsimp only
  rw [hresult a, PMF.map_comp]
  congr 1
  funext c
  have hdecode := NativeTupleMachines.decodePair_tup (code a, List.ofFn c)
  change attach (code a, machine (BeyondDS.tup [code a, List.ofFn c])) = f _
  simp only [f, hdecode]

end PPSLattice
end FILE_RecodeSampler

section FILE_NativeSupportSelection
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
    (Poly.comp poly_tup hargs)
  refine ⟨f,hf,?_⟩
  intro a
  rw [he a]
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨fun _ => false, by simp, ?_⟩
  simp [f, heClock, List.ofFn_const]

end PPSLattice
end FILE_NativeSupportSelection

section FILE_GarbLengthMachine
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
end FILE_GarbLengthMachine

section FILE_ModuloSampler
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- Encode the extra statistical-precision parameter in unary and the range size in binary. -/
def sampleCode (a : ℕ × ℕ) : Str := BeyondDS.tup [encNat a.1, encBin a.2]

/-- The finite-coin law whose output is the binary code of the reduction modulo the range size. -/
noncomputable def sampleLaw (a : ℕ × ℕ) : PMF Str :=
  (AvgPHETH.uniformDist (Nat.clog 2 a.2 + a.1)).map (fun w => encBin (decBin w % a.2))

private def sampleMachine (w : Str) : Str :=
  let words := BeyondDS.untup w
  let fields := BeyondDS.untup (words.getD 0 [])
  let lam := BeyondDS.decNat (fields.getD 0 [])
  let m := decBin (fields.getD 1 [])
  let bits := (words.getD 1 []).take (Nat.clog 2 m + lam)
  encBin (decBin bits % m)

@[fun_prop] private theorem poly_untup_ModuloSampler : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

@[fun_prop] private theorem poly_encBin : Poly encBin := ⟨PolyProgram.natAsList⟩

@[fun_prop] private theorem poly_take_apply_ModuloSampler {α : Type} [Coding α] {f : α → Str} {n : α → ℕ}
    (hf : Poly f) (hn : Poly n) : Poly (fun w => (f w).take (n w)) :=
  Poly.comp poly_take (Poly.pair hf hn)

private theorem sampleMachine_polytime : PolyTimeComputable sampleMachine := by
  have hp : Poly sampleMachine := by
    unfold sampleMachine
    dsimp only
    fun_prop
  exact ⟨((BooleanLists.packProgram.comp hp.program).comp BooleanLists.unpackProgram).stock⟩

private theorem code_length_clock (a : ℕ × ℕ) : Nat.clog 2 a.2 + a.1 ≤ (sampleCode a).length := by
  have hn : Nat.clog 2 a.2 ≤ (encBin a.2).length := by
    have hLower := FiniteCoins.decBin_lt_pow (encBin a.2)
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa using hLower.le)
  simp only [sampleCode, BeyondDS.tup_length_eq, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.length_cons, List.length_nil, encNat, List.length_append, List.length_replicate]
  omega

/-- The dyadic modulo law is the exact law of a bounded polynomial-time parser and arithmetic
machine with a single linear global coin budget. -/
theorem pptSampler_modulo : PPTSampler sampleCode sampleLaw := by
  refine ⟨sampleMachine, Polynomial.X, sampleMachine_polytime, ?_⟩
  intro a
  let k := Nat.clog 2 a.2 + a.1
  let n := (sampleCode a).length
  have hk : k ≤ n := code_length_clock a
  have hPoint (c : Fin n → Bool) : sampleMachine (BeyondDS.tup [sampleCode a, List.ofFn c]) =
      encBin (decBin ((List.ofFn c).take k) % a.2) := by
    simp [sampleMachine, sampleCode, k]
  have hClock : (Polynomial.X : Polynomial ℕ).eval (sampleCode a).length = n := Polynomial.eval_X
  let experiment (width : ℕ) : PMF Str := (PMF.uniformOfFintype (Fin width → Bool)).map
    (fun c => sampleMachine (BeyondDS.tup [sampleCode a, List.ofFn c]))
  change sampleLaw a = experiment ((Polynomial.X : Polynomial ℕ).eval (sampleCode a).length)
  rw [hClock]
  change sampleLaw a = (PMF.uniformOfFintype (Fin n → Bool)).map _
  rw [show (fun c : Fin n → Bool => sampleMachine (BeyondDS.tup [sampleCode a, List.ofFn c])) =
      (fun c => encBin (decBin ((List.ofFn c).take k) % a.2)) from funext hPoint]
  change sampleLaw a = (PMF.uniformOfFintype (Fin n → Bool)).map
    ((fun w => encBin (decBin w % a.2)) ∘ (fun w : Str => w.take k) ∘ List.ofFn)
  rw [← PMF.map_comp, ← PMF.map_comp]
  change sampleLaw a = ((AvgPHETH.uniformDist n).map (fun w => w.take k)).map _
  rw [uniformDist_take k n hk]
  rfl


end PPSLattice.FiniteCoins
end FILE_ModuloSampler

section FILE_PMFEventComposition
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

namespace EventApprox

theorem refl {α : Type} (p : PMF α) (ε : ℝ≥0∞) : EventApprox p p ε :=
  fun _ => ⟨le_self_add,le_self_add⟩

theorem symm {α : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε) :
    EventApprox q p ε := fun S => (h S).symm

theorem trans {α : Type} {p q r : PMF α} {ε δ : ℝ≥0∞}
    (h₁ : EventApprox p q ε) (h₂ : EventApprox q r δ) :
    EventApprox p r (ε+δ) := by
  intro S
  constructor
  · calc
      _ ≤ q.toOuterMeasure S+ε := (h₁ S).1
      _ ≤ r.toOuterMeasure S+δ+ε := add_le_add (h₂ S).1 le_rfl
      _ = _ := by ac_rfl
  · calc
      _ ≤ q.toOuterMeasure S+δ := (h₂ S).2
      _ ≤ p.toOuterMeasure S+ε+δ := add_le_add (h₁ S).2 le_rfl
      _ = _ := by rw [add_assoc]

theorem map {α β : Type} {p q : PMF α} {ε : ℝ≥0∞} (h : EventApprox p q ε)
    (f : α → β) : EventApprox (p.map f) (q.map f) ε := by
  intro S
  simpa only [PMF.toOuterMeasure_map_apply] using h (f ⁻¹' S)

private theorem pmf_event_finite {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact p.tsum_coe_indicator_ne_top S

/-- Convert an absolute error bound on real event probabilities to an additive
bound on the mission's ENNReal-valued events. -/
theorem ofReal_error {α : Type} {p q : PMF α} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ S, |(p.toOuterMeasure S).toReal - (q.toOuterMeasure S).toReal| ≤ ε) :
    EventApprox p q (ENNReal.ofReal ε) := by
  intro S
  have hp := pmf_event_finite p S
  have hq := pmf_event_finite q S
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h S)
  constructor
  · apply (ENNReal.toReal_le_toReal hp (ENNReal.add_ne_top.mpr ⟨hq,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hq ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith
  · apply (ENNReal.toReal_le_toReal hq (ENNReal.add_ne_top.mpr ⟨hp,ENNReal.ofReal_ne_top⟩)).1
    rw [ENNReal.toReal_add hp ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε]
    linarith

private theorem positive_mass_le {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε) :
    (∑' x, (p x-q x)) ≤ ε := by
  classical
  let A : Set α := {x | q x < p x}
  have he : q.toOuterMeasure A + (∑' x, (p x-q x)) = p.toOuterMeasure A := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    apply tsum_congr
    intro x
    by_cases hx : q x < p x
    · simp [A, hx, add_comm (q x), tsub_add_cancel_of_le hx.le]
    · have hle : p x ≤ q x := le_of_not_gt hx
      simp [A, hx, tsub_eq_zero_of_le hle]
  exact (ENNReal.add_le_add_iff_left (pmf_event_finite q A)).1 (by rw [he]; exact h A)

private theorem bind_input_le {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : ∀ S : Set α, p.toOuterMeasure S ≤ q.toOuterMeasure S + ε)
    (k : α → PMF β) (S : Set β) :
    (p.bind k).toOuterMeasure S ≤ (q.bind k).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, (q x + (p x-q x)) * (k x).toOuterMeasure S := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact le_add_tsub
    _ = (∑' x, q x * (k x).toOuterMeasure S) + (∑' x, (p x-q x) * (k x).toOuterMeasure S) := by
      simp_rw [add_mul, ENNReal.tsum_add]
    _ ≤ _ := by
      refine add_le_add le_rfl ((ENNReal.tsum_le_tsum ?_).trans (positive_mass_le h))
      intro x
      calc
        _ ≤ (p x-q x) * (k x).toOuterMeasure Set.univ := by
          gcongr
          exact Set.subset_univ S
        _ = p x - q x := by
          rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _), mul_one]

/-- Applying the same randomized kernel to two laws cannot increase their
additive event error. -/
theorem bind_input {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (k : α → PMF β) :
    EventApprox (p.bind k) (q.bind k) ε :=
  fun S => ⟨bind_input_le (fun T => (h T).1) k S,bind_input_le (fun T => (h T).2) k S⟩

private theorem bind_kernel_le {α β : Type} (p : PMF α) (f g : α → PMF β) (ε : ℝ≥0∞)
    (h : ∀ x S, (f x).toOuterMeasure S ≤ (g x).toOuterMeasure S + ε) (S : Set β) :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure S + ε := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  calc
    _ ≤ ∑' x, p x * ((g x).toOuterMeasure S + ε) := by
      apply ENNReal.tsum_le_tsum
      intro x
      gcongr
      exact h x S
    _ = _ := by simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A uniform error bound on each conditional kernel also bounds the error
after averaging over its initial state. -/
theorem bind_kernel {α β : Type} (p : PMF α) {f g : α → PMF β} {ε : ℝ≥0∞}
    (h : ∀ x, EventApprox (f x) (g x) ε) :
    EventApprox (p.bind f) (p.bind g) ε :=
  fun S => ⟨bind_kernel_le p f g ε (fun x T => (h x T).1) S,
    bind_kernel_le p g f ε (fun x T => (h x T).2) S⟩

/-- Sequential sampling adds the error in the input and the uniform error
of the conditional kernel. -/
theorem bind {α β : Type} {p q : PMF α} {f g : α → PMF β} {ε δ : ℝ≥0∞}
    (hpq : EventApprox p q ε) (hfg : ∀ x, EventApprox (f x) (g x) δ) :
    EventApprox (p.bind f) (q.bind g) (ε+δ) :=
  (hpq.bind_input f).trans (bind_kernel q hfg)

/-- Replacing a scalar distribution with an event approximation incurs at
most a linear loss for the mission's actual independent-vector law. -/
theorem iidVec_bound {α : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (n : ℕ) :
    EventApprox (PPSLattice.iidVec p n) (PPSLattice.iidVec q n) ((n : ℝ≥0∞)*ε) := by
  induction n with
  | zero => exact refl _ _
  | succ n ih =>
    have htail (a : α) : EventApprox
        ((PPSLattice.iidVec p n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((PPSLattice.iidVec q n).map (Fin.cons (α:=fun _ : Fin (n+1) => α) a))
        ((n : ℝ≥0∞)*ε) :=
      EventApprox.map ih (Fin.cons (α:=fun _ : Fin (n+1) => α) a)
    simpa only [PPSLattice.iidVec, Nat.cast_succ, add_mul, one_mul, add_comm ε]
      using EventApprox.bind h htail

/-- A bounded event error entails the corresponding error for any one
outcome of a randomized test. -/
theorem bind_point {α β : Type} {p q : PMF α} {ε : ℝ≥0∞}
    (h : EventApprox p q ε) (test : α → PMF β) (b : β) :
    (p.bind test) b ≤ (q.bind test) b + ε := by
  simpa only [PMF.toOuterMeasure_apply_singleton] using (h.bind_input test {b}).1

/-- Adaptive finite experiments accumulate the sum of their per-step
uniform approximation errors. -/
theorem runKernels_bound {α : Type} {p q : PMF α} (f g : ℕ → α → PMF α)
    (ε : ℕ → ℝ≥0∞) (δ : ℝ≥0∞) (h₀ : EventApprox p q δ)
    (h : ∀ n x, EventApprox (f n x) (g n x) (ε n)) (n : ℕ) :
    EventApprox (runKernels p f n) (runKernels q g n)
      (δ + ∑ i ∈ Finset.range n, ε i) := by
  induction n with
  | zero => simpa [runKernels] using h₀
  | succ n ih =>
    simpa only [runKernels, Finset.sum_range_succ, ← add_assoc] using ih.bind (h n)

end EventApprox
end PPSLattice
end FILE_PMFEventComposition

section FILE_LWEGaussianWeights
set_option autoImplicit false

namespace PPSLattice

open scoped BigOperators

/-- The exact rational Taylor approximation of the exponential. -/
def rationalTaylor (x : ℚ) (N : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N, x^i / (i.factorial : ℚ)

private theorem two_pow_le_factorial_succ (n : ℕ) : 2^n ≤ (n+1).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc
      _ ≤ (n+1).factorial * 2 := Nat.mul_le_mul_right _ ih
      _ ≤ (n+1).factorial * (n+2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := Nat.mul_comm _ _

private theorem rationalTaylor_error (x : ℚ) (r : ℕ) (hx : |(x : ℝ)| ≤ 1) :
    |Real.exp (x : ℝ) - (rationalTaylor x (r+2) : ℝ)| ≤ ((2 : ℝ)⁻¹)^r := by
  let n := r+2
  have hn : 0 < n := by omega
  have h2 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast h2
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have hmain := Real.exp_bound hx hn
  have hcast : (rationalTaylor x n : ℝ) =
      ∑ i ∈ Finset.range n, (x : ℝ)^i / (i.factorial : ℝ) := by
    unfold rationalTaylor
    push_cast
    rfl
  rw [hcast]
  refine hmain.trans ?_
  have hb : (↑(n+1) : ℝ) / ((n.factorial : ℝ)*n) ≤ 2 / (n.factorial : ℝ) := by
    apply (div_le_div_iff₀ (by positivity) hfac).mpr
    have hn' := mul_le_mul_of_nonneg_right (show (n : ℝ)+1 ≤ 2*n by linarith) hfac.le
    push_cast
    linarith [hn', show 2 * ((n.factorial : ℝ) * n) = (2*n)*(n.factorial : ℝ) by ring]
  have hfac2 : (2 : ℝ)^(r+1) ≤ (n.factorial : ℝ) := by
    exact_mod_cast two_pow_le_factorial_succ (r+1)
  calc
    _ ≤ ((n.succ : ℕ) : ℝ) / ((n.factorial : ℝ)*n) :=
      mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hx)
    _ ≤ 2 / (n.factorial : ℝ) := hb
    _ ≤ 2 / (2 : ℝ)^(r+1) := div_le_div_of_nonneg_left (by positivity) (by positivity) hfac2
    _ = ((2 : ℝ)⁻¹)^r := by
      rw [pow_succ, inv_pow]
      field_simp

def ratClamp (x : ℚ) : ℚ := max 0 (min 1 x)

private theorem ratClamp_cast (x : ℚ) :
    (ratClamp x : ℝ) = max 0 (min 1 (x : ℝ)) := by
  have hc : Monotone (fun y : ℚ => (y : ℝ)) := fun a b h => by change (a : ℝ) ≤ (b : ℝ); exact_mod_cast h
  simp [ratClamp, hc.map_max, hc.map_min]

private theorem clamp_distance {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u - max 0 (min 1 v)| ≤ |u - v| := by
  by_cases h0 : v < 0
  · have h1 : v ≤ 1 := by linarith
    simp only [min_eq_right h1, max_eq_left h0.le, sub_zero,
      abs_of_nonneg hu0, abs_of_nonneg (sub_nonneg.mpr (h0.le.trans hu0))]
    linarith
  · by_cases h1 : 1 < v
    · simp only [min_eq_left h1.le, max_eq_right (by norm_num : (0:ℝ) ≤ 1),
        abs_of_nonpos (sub_nonpos.mpr hu1), abs_of_nonpos (sub_nonpos.mpr (hu1.trans h1.le))]
      linarith
    · simp [min_eq_right (le_of_not_gt h1), max_eq_right (le_of_not_gt h0)]

/-- Evaluate a rational approximation to $\exp(-x)$ by Taylor approximation
on $[-1,0]$, clamping to $[0,1]$, and a positive integer power. The scale
$L$ is a public upper bound on $x$. -/
def rationalExpNegative (x : ℚ) (L r : ℕ) : ℚ :=
  (ratClamp (rationalTaylor (-x / (L : ℚ)) (r+L+2)))^L

theorem rationalExpNegative_unit (x : ℚ) (L r : ℕ) :
    0 ≤ rationalExpNegative x L r ∧ rationalExpNegative x L r ≤ 1 := by
  unfold rationalExpNegative
  refine ⟨pow_nonneg (le_max_left _ _) _, pow_le_one₀ (le_max_left _ _) ?_⟩
  exact max_le (by norm_num) (min_le_left _ _)

/-- The rational approximation has the requested absolute dyadic error. -/
theorem rationalExpNegative_error (x : ℚ) (L r : ℕ) (hL : 0 < L)
    (hx0 : 0 ≤ x) (hxL : x ≤ (L : ℚ)) :
    |Real.exp (-(x : ℝ)) - (rationalExpNegative x L r : ℝ)| ≤ ((2 : ℝ)⁻¹)^r := by
  let y := -x / (L : ℚ)
  let a := Real.exp (y : ℝ)
  let b := (ratClamp (rationalTaylor y (r+L+2)) : ℝ)
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hx0R : (0 : ℝ) ≤ x := by exact_mod_cast hx0
  have hy : (y : ℝ) = -(x : ℝ)/(L : ℝ) := by simp [y]
  have hy0 : (y : ℝ) ≤ 0 := by rw [hy]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hLR.le
  have hy1 : -(1 : ℝ) ≤ (y : ℝ) := by
    rw [hy]
    apply (le_div_iff₀ hLR).mpr
    have hxLR : (x : ℝ) ≤ L := by exact_mod_cast hxL
    linarith
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have ha1 : a ≤ 1 := Real.exp_le_one_iff.mpr hy0
  have hbCast : b = max 0 (min 1 (rationalTaylor y (r+L+2) : ℝ)) := ratClamp_cast _
  have hb0 : 0 ≤ b := hbCast ▸ le_max_left _ _
  have hb1 : b ≤ 1 := hbCast ▸ max_le (by norm_num) (min_le_left _ _)
  have hbase : |a-b| ≤ ((2 : ℝ)⁻¹)^(r+L) := by
    rw [hbCast]
    exact (clamp_distance ha0 ha1).trans (rationalTaylor_error y (r+L) (abs_le.mpr ⟨hy1,by linarith⟩))
  have haPow : Real.exp (-(x : ℝ)) = a^L := by
    dsimp [a]
    rw [← Real.exp_nat_mul, hy]
    congr 1
    field_simp
  have hbPow : (rationalExpNegative x L r : ℝ) = b^L := by
    simp [rationalExpNegative, b, y]
  rw [haPow, hbPow]
  have hmax : max |a| |b| ≤ 1 := by simpa [abs_of_nonneg ha0, abs_of_nonneg hb0] using max_le ha1 hb1
  have hmaxPow : (max |a| |b|)^(L-1) ≤ 1 := pow_le_one₀ ((abs_nonneg a).trans (le_max_left _ _)) hmax
  have hLPow : (L : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hRatio : ((2 : ℝ)⁻¹)^L*(L : ℝ) ≤ 1 := by
    rw [inv_pow, inv_mul_eq_div]
    exact (div_le_one₀ (by positivity)).mpr hLPow
  calc
    _ ≤ |a-b| * (L : ℝ) * (max |a| |b|)^(L-1) := abs_pow_sub_pow_le ..
    _ ≤ |a-b| * (L : ℝ) := mul_le_of_le_one_right (by positivity) hmaxPow
    _ ≤ ((2 : ℝ)⁻¹)^(r+L) * (L : ℝ) := mul_le_mul_of_nonneg_right hbase (by positivity)
    _ = ((2 : ℝ)⁻¹)^r * (((2 : ℝ)⁻¹)^L * L) := by rw [pow_add, mul_assoc]
    _ ≤ ((2 : ℝ)⁻¹)^r := mul_le_of_le_one_right (by positivity) hRatio

end PPSLattice
end FILE_LWEGaussianWeights

section FILE_LWEGaussianWeightMachine
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

abbrev Clock := List Bool

private theorem poly_rationalProd : Poly (List.prod : List ℚ → ℚ) := ⟨PolyProgram.ratProd⟩

private theorem poly_rationalSum : Poly (List.sum : List ℚ → ℚ) := ⟨PolyProgram.ratSum⟩

private theorem poly_clockTake : Poly (fun p : Clock × ℕ => p.1.take p.2) :=
  ⟨PolyProgram.listTake encodeBool false⟩

private theorem poly_ratPowClock : Poly (fun p : ℚ × Clock => p.1 ^ p.2.length) := by
  have hMap : Poly (fun p : ℚ × Clock => p.2.map fun _ => p.1) :=
    Poly.list_map (show Poly (fun p : (ℚ × Clock) × Bool => p.1.1) by fun_prop) Poly.snd
  refine ⟨(Poly.comp (f := List.prod) poly_rationalProd hMap).program.congr _ ?_⟩
  intro p
  induction p.2 with
  | nil => simp
  | cons _ bs ih => simpa [List.prod_cons, pow_succ', List.length_cons] using congrArg (p.1 * ·) ih

private theorem map_range_eq_ofFn {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.range n).map f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem <;> simp

private theorem poly_ratFactorialClock : Poly (fun p : Clock => (p.length.factorial : ℚ)) := by
  have hFactors : Poly (fun p : Clock => (List.range p.length).map fun i => ((i+1 : ℕ) : ℚ)) := by
    apply Poly.list_map _ (show Poly (fun p : Clock => List.range p.length) from Poly.list_indices)
    fun_prop
  refine ⟨(Poly.comp (f := List.prod) poly_rationalProd hFactors).program.congr _ ?_⟩
  intro p
  rw [map_range_eq_ofFn, Fin.prod_ofFn]
  have h := Fin.prod_univ_eq_prod_range (fun i : ℕ => ((i+1 : ℕ) : ℚ)) p.length
  rw [h, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]

private def rationalTaylorTerm (p : (ℚ × Clock) × ℕ) : ℚ :=
  let pre :=  p.1.2.take p.2
  p.1.1 ^ pre.length / (pre.length.factorial : ℚ)

private theorem poly_rationalTaylorTerm : Poly rationalTaylorTerm := by
  have hPre : Poly (fun p : (ℚ × Clock) × ℕ => p.1.2.take p.2) :=
    Poly.comp (f := fun p : Clock × ℕ => p.1.take p.2)
      (g := fun p : (ℚ × Clock) × ℕ => (p.1.2, p.2)) poly_clockTake (by fun_prop)
  have hFact : Poly (fun p : (ℚ × Clock) × ℕ => ((p.1.2.take p.2).length.factorial : ℚ)) :=
    Poly.comp (f := fun p : Clock => (p.length.factorial : ℚ)) poly_ratFactorialClock hPre
  have hPow : Poly (fun p : (ℚ × Clock) × ℕ => p.1.1 ^ (p.1.2.take p.2).length) :=
    Poly.comp (f := fun p : ℚ × Clock => p.1 ^ p.2.length) poly_ratPowClock
      (Poly.pair (by fun_prop) hPre)
  exact Poly.comp (f := fun p : ℚ × ℚ => p.1 / p.2) Poly.rat_div (Poly.pair hPow hFact)

private theorem poly_rationalTaylorClock : Poly (fun p : ℚ × Clock => rationalTaylor p.1 p.2.length) := by
  have hi : Poly (fun p : ℚ × Clock => List.range p.2.length) :=
    Poly.comp (f := fun p : Clock => List.range p.length) Poly.list_indices Poly.snd
  have hw : Poly (fun p : ℚ × Clock =>
      (List.range p.2.length).map (fun i => rationalTaylorTerm (p,i))) :=
    Poly.list_map poly_rationalTaylorTerm hi
  refine ⟨(Poly.comp (f := List.sum) poly_rationalSum hw).program.congr _ ?_⟩
  intro p
  rw [map_range_eq_ofFn, Fin.sum_ofFn]
  unfold rationalTaylor
  rw [← Fin.sum_univ_eq_sum_range
    (fun i : ℕ => p.1 ^ i / (i.factorial : ℚ)) p.2.length]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (p.2.take i.val).length = i.val := by
    simp
  change p.1 ^ (p.2.take i.val).length / ((p.2.take i.val).length.factorial : ℚ) = _
  rw [hi]

private theorem poly_ratClamp : Poly ratClamp := by
  unfold ratClamp
  have hlo : Poly (fun x : ℚ => min 1 x) := by
    have he : (fun x : ℚ => min 1 x) = (fun x : ℚ => if x ≤ 1 then x else 1) := by
      funext x
      by_cases h : x ≤ 1
      · simp [min_eq_right h, h]
      · simp [min_eq_left (le_of_not_ge h), h]
    rw [he]
    exact Poly.ite_prop (by fun_prop) Poly.identity (Automatic.Poly.const (1 : ℚ))
  have hhi : Poly (fun x : ℚ => max 0 x) := by
    have he : (fun x : ℚ => max 0 x) = (fun x : ℚ => if 0 ≤ x then x else 0) := by
      funext x
      by_cases h : 0 ≤ x
      · simp [max_eq_right h, h]
      · simp [max_eq_left (le_of_not_ge h), h]
    rw [he]
    exact Poly.ite_prop (by fun_prop) Poly.identity (Automatic.Poly.const (0 : ℚ))
  exact Poly.comp (f := fun x : ℚ => max 0 x) hhi hlo

/-- The rational approximation, with scale and precision supplied as lengths
of unary clocks, has a stock Boolean-stack polynomial-time implementation. -/
theorem rationalExpNegative_clock_poly :
    Poly (fun p : ℚ × Clock × Clock => rationalExpNegative p.1 p.2.1.length p.2.2.length) := by
  let fullClock : ℚ × Clock × Clock → Clock := fun p => p.2.2 ++ p.2.1 ++ [false,false]
  have hc : Poly fullClock := by unfold fullClock; fun_prop
  have harg : Poly (fun p : ℚ × Clock × Clock => -p.1 / (p.2.1.length : ℚ)) := by fun_prop
  have ht := Poly.comp (f := fun p : ℚ × Clock => rationalTaylor p.1 p.2.length)
    poly_rationalTaylorClock (Poly.pair harg hc)
  have hcl := Poly.comp (f := ratClamp) poly_ratClamp ht
  have hp := Poly.comp (f := fun p : ℚ × Clock => p.1 ^ p.2.length)
    poly_ratPowClock (Poly.pair hcl (show Poly (fun p : ℚ × Clock × Clock => p.2.1) by fun_prop))
  exact ⟨hp.program.congr _ (fun p => by simp [rationalExpNegative, fullClock, Nat.add_assoc])⟩

end PPSLattice
end FILE_LWEGaussianWeightMachine

section FILE_LWEIntegerWeightMachine
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

private def floorMagnitude (x : ℚ) : ℕ := x.num.natAbs / x.den

private theorem poly_floorMagnitude : Poly floorMagnitude := by
  have hnum : Poly (fun x : ℚ => x.num.natAbs) :=
    ⟨PolyProgram.ratNum.comp PolyProgram.intAbs⟩
  have hden : Poly (fun x : ℚ => x.den) := ⟨PolyProgram.ratDen⟩
  exact Poly.comp (f := fun p : ℕ × ℕ => p.1 / p.2)
    ⟨PolyProgram.natDiv⟩ (Poly.pair hnum hden)

private theorem floorMagnitude_nonnegative_spec (x : ℚ) (hx : 0 ≤ x) :
    (floorMagnitude x : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) < (floorMagnitude x : ℝ)+1 := by
  have hnum : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hden : (0 : ℝ) < x.den := by positivity
  have heq : (x : ℝ) = (x.num.natAbs : ℝ)/(x.den : ℝ) := by
    have hq : x = (x.num.natAbs : ℚ)/(x.den : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum, Rat.num_div_den]
    have hqR := congrArg (fun y : ℚ => (y : ℝ)) hq
    push_cast at hqR
    exact hqR
  rw [heq]
  constructor
  · apply (le_div_iff₀ hden).mpr
    exact_mod_cast Nat.div_mul_le_self x.num.natAbs x.den
  · apply (div_lt_iff₀ hden).mpr
    have hl : x.num.natAbs < (x.num.natAbs / x.den + 1) * x.den := by
      exact (Nat.div_lt_iff_lt_mul (Rat.den_pos _)).1 (by omega)
    exact_mod_cast hl

private theorem poly_powTwoClock : Poly (fun xs : Clock => 2^xs.length) := by
  have hMap : Poly (fun xs : Clock => xs.map fun _ => false) := by
    apply Poly.list_map _ Poly.identity
    fun_prop
  have hAppend : Poly (fun xs : Clock => (xs.map fun _ => false) ++ [true]) :=
    Poly.comp (f := fun p : Clock × Clock => p.1 ++ p.2) Poly.list_append
      (Poly.pair hMap (Automatic.Poly.const ([true] : Clock)))
  refine ⟨(Poly.comp (f := Word.value) poly_wordValue hAppend).program.congr _ ?_⟩
  intro xs
  have hz : Word.value (xs.map fun _ => false) = 0 := (Word.value_zero _).2 (by simp)
  rw [Word.value_append, hz]
  simp

/-- A nonnegative integer weight obtained by rounding the rational approximation
to $\exp(-x)$ at the requested dyadic precision. -/
def integerExpNegative (x : ℚ) (L r : ℕ) : ℕ :=
  floorMagnitude ((2 : ℚ)^r * rationalExpNegative x L r)

theorem integerExpNegative_clock_poly :
    Poly (fun p : ℚ × Clock × Clock => integerExpNegative p.1 p.2.1.length p.2.2.length) := by
  have hscaleN : Poly (fun p : ℚ × Clock × Clock => 2^p.2.2.length) :=
    Poly.comp (f := fun xs : Clock => 2^xs.length) poly_powTwoClock (by fun_prop)
  have hscale := Poly.comp (f := fun n : ℕ => (n : ℚ)) Poly.rat_ofNat hscaleN
  have ht := Poly.comp (f := fun p : ℚ × ℚ => p.1 * p.2) Poly.rat_mul
    (Poly.pair hscale rationalExpNegative_clock_poly)
  exact ⟨(Poly.comp (f := floorMagnitude) poly_floorMagnitude ht).program.congr _ (by
    intro p
    simp [integerExpNegative])⟩

theorem integerExpNegative_scaled_error (x : ℚ) (L r : ℕ) (hL : 0 < L)
    (hx0 : 0 ≤ x) (hxL : x ≤ (L : ℚ)) :
    |Real.exp (-(x : ℝ)) - (integerExpNegative x L r : ℝ)/(2 : ℝ)^r| ≤
      2 * ((2 : ℝ)⁻¹)^r := by
  let b := rationalExpNegative x L r
  have h0 := (rationalExpNegative_unit x L r).1
  have hp : 0 < (2 : ℝ)^r := by positivity
  obtain ⟨hl, hu⟩ := floorMagnitude_nonnegative_spec ((2 : ℚ)^r * b) (by
    exact mul_nonneg (by positivity) h0)
  change (integerExpNegative x L r : ℝ) ≤ (_ : ℚ) at hl
  change (_ : ℚ) < (integerExpNegative x L r : ℝ) + 1 at hu
  push_cast at hl hu
  have hf1 : (integerExpNegative x L r : ℝ)/(2 : ℝ)^r ≤ (b : ℝ) := by
    apply (div_le_iff₀ hp).mpr
    simpa [mul_comm] using hl
  have hf2 : |(b : ℝ) - (integerExpNegative x L r : ℝ)/(2 : ℝ)^r| ≤ ((2 : ℝ)⁻¹)^r := by
    rw [abs_of_nonneg (sub_nonneg.mpr hf1), inv_pow, ← one_div]
    apply (le_div_iff₀ hp).mpr
    have h := div_mul_cancel₀ (integerExpNegative x L r : ℝ) hp.ne'
    rw [sub_mul, h]
    linarith [show (b : ℝ)*(2 : ℝ)^r < (integerExpNegative x L r : ℝ)+1 by simpa [mul_comm] using hu]
  calc
    _ ≤ |Real.exp (-(x : ℝ)) - (b : ℝ)| +
        |(b : ℝ) - (integerExpNegative x L r : ℝ)/(2 : ℝ)^r| := by
      let t := (integerExpNegative x L r : ℝ)/(2 : ℝ)^r
      have ht : Real.exp (-(x : ℝ)) - t =
        (Real.exp (-(x : ℝ)) - (b : ℝ)) + ((b : ℝ) - t) := by ring
      change |Real.exp (-(x : ℝ)) - t| ≤ |Real.exp (-(x : ℝ)) - (b : ℝ)| + |(b : ℝ) - t|
      rw [ht]
      exact abs_add_le ..
    _ ≤ _ := by
      have h1 := rationalExpNegative_error x L r hL hx0 hxL
      linarith

theorem integerExpNegative_zero (L r : ℕ) :
    integerExpNegative 0 L r = 2^r := by
  have hTaylor : rationalTaylor 0 (r+L+2) = 1 := by
    unfold rationalTaylor
    rw [Finset.sum_eq_single (0 : ℕ)]
    · norm_num
    · intro b _ hb
      simp [zero_pow hb]
    · intro hz
      exact False.elim (hz (Finset.mem_range.mpr (by omega)))
  have hRat : rationalExpNegative 0 L r = 1 := by
    simp [rationalExpNegative, hTaylor, ratClamp]
  simp [integerExpNegative, floorMagnitude, hRat, ← Nat.cast_pow]

theorem integerExpNegative_le_pow (x : ℚ) (L r : ℕ) : integerExpNegative x L r ≤ 2^r := by
  let y := rationalExpNegative x L r
  have hu := rationalExpNegative_unit x L r
  obtain ⟨hb,ht⟩ := floorMagnitude_nonnegative_spec ((2 : ℚ)^r*y) (by
    exact mul_nonneg (by positivity) hu.1)
  suffices hh : (integerExpNegative x L r : ℝ) ≤ (2 : ℝ)^r by exact_mod_cast hh
  calc
    _ ≤ (((2 : ℚ)^r*y : ℚ) : ℝ) := hb
    _ ≤ (2 : ℝ)^r := by
      push_cast
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (show ((y : ℚ) : ℝ) ≤ 1 by exact_mod_cast hu.2)
          (show 0 ≤ (2 : ℝ)^r by positivity)

end PPSLattice
end FILE_LWEIntegerWeightMachine

section FILE_LWEWeightedChoice
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

/-- Select the interval of cumulative integer weights that contains the ticket.
Tickets beyond the total mass return the list length. -/
def weightedChoice : List ℕ → ℕ → ℕ
  | [], _ => 0
  | w :: ws, r => if r < w then 0 else 1 + weightedChoice ws (r-w)

theorem weightedChoice_interval (ws : List ℕ) (r i : ℕ) (hi : i < ws.length) :
    weightedChoice ws r = i ↔ (ws.take i).sum ≤ r ∧ r < (ws.take (i+1)).sum := by
  induction ws generalizing r i with
  | nil => simp at hi
  | cons w ws ih =>
    cases i with
    | zero => by_cases h : r < w <;> simp [weightedChoice,h]
    | succ i =>
      have hil : i < ws.length := by simp at hi; omega
      by_cases h : r < w
      · simp [weightedChoice, h, List.take_succ_cons, Nat.not_le_of_gt
          (show r < w + (ws.take i).sum by omega)]
      · simp only [weightedChoice,h,if_false,List.take_succ_cons,List.sum_cons]
        rw [show 1 + weightedChoice ws (r-w) = i+1 ↔ weightedChoice ws (r-w) = i by omega, ih _ _ hil]
        omega

private theorem take_succ_sum_eq (ws : List ℕ) (i : ℕ) (hi : i < ws.length) :
    (ws.take (i+1)).sum = (ws.take i).sum + ws[i] := by
  rw [List.take_succ_eq_append_getElem hi, List.sum_append]
  simp

private theorem take_sum_le_total (ws : List ℕ) (n : ℕ) :
    (ws.take n).sum ≤ ws.sum := by
  calc
    _ ≤ (ws.take n).sum + (ws.drop n).sum := by omega
    _ = _ := by rw [← List.sum_append, List.take_append_drop]

/-- Tickets in an output's fiber are in bijection with the locations in its
cumulative interval. -/
def weightedChoice_fiberEquiv (ws : List ℕ) (i : ℕ) (hi : i < ws.length) :
    {r : Fin ws.sum // weightedChoice ws r.val = i} ≃ Fin ws[i] where
  toFun r :=
    ⟨r.val.val - (ws.take i).sum, by
      have hi' := (weightedChoice_interval ws r.val.val i hi).mp r.property
      rw [take_succ_sum_eq ws i hi] at hi'
      omega⟩
  invFun x :=
    let r := (ws.take i).sum + x.val
    have hr : r < (ws.take (i+1)).sum := by
      dsimp [r]
      rw [take_succ_sum_eq ws i hi]
      exact Nat.add_lt_add_left x.isLt _
    ⟨⟨r, hr.trans_le (take_sum_le_total ws _)⟩,
      (weightedChoice_interval ws r i hi).mpr ⟨by dsimp [r]; omega, hr⟩⟩
  left_inv r := by
    apply Subtype.ext
    apply Fin.ext
    have hl := ((weightedChoice_interval ws r.val.val i hi).mp r.property).1
    change (ws.take i).sum + (r.val.val - (ws.take i).sum) = r.val.val
    omega
  right_inv x := by
    apply Fin.ext
    change (ws.take i).sum + x.val - (ws.take i).sum = x.val
    omega

/-- Uniform tickets produce exactly the normalized integer weights. -/
theorem weightedChoice_uniform_apply (ws : List ℕ) [NeZero ws.sum]
    (i : ℕ) (hi : i < ws.length) :
    ((PMF.uniformOfFintype (Fin ws.sum)).map (fun r => weightedChoice ws r.val)).toOuterMeasure {i}
      = (ws[i] : ℝ≥0∞) / (ws.sum : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply]
  let E : (↑((fun r : Fin ws.sum => weightedChoice ws r.val) ⁻¹' {i} : Set (Fin ws.sum))) ≃ Fin ws[i] :=
    weightedChoice_fiberEquiv ws i hi
  rw [Fintype.card_congr E, Fintype.card_fin, Fintype.card_fin]

end PPSLattice
end FILE_LWEWeightedChoice

section FILE_LWEWeightedChoiceMachine
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

private abbrev ChoiceState := ℕ × ℕ × Bool

private def choiceStep (p : ChoiceState × ℕ) : ChoiceState :=
  if p.1.2.2 then p.1 else
    if p.1.2.1 < p.2 then (p.1.1,p.1.2.1,true)
    else (p.1.1+1,p.1.2.1-p.2,false)

private theorem poly_choiceStep : Poly choiceStep := by
  unfold choiceStep
  fun_prop

private theorem bits_length_add_one_le (n : ℕ) :
    (n+1).bits.length ≤ n.bits.length+1 := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  rw [pow_succ]
  have h := Nat.lt_size_self n
  have hpos : 0 < 2^n.size := by positivity
  omega

private theorem choiceStep_length (s : ChoiceState) (w : ℕ) :
    (enc (choiceStep (s,w))).length ≤ (enc s).length + 2 := by
  have h (a : ChoiceState) : (enc a).length =
      2*a.1.bits.length + 2*a.2.1.bits.length + 3 := by
    change (encodePair Nat.bits (encodePair Nat.bits encodeBool) a).length = _
    simp only [encodePair_length, encodeBool, List.length_cons, List.length_nil]
    omega
  rw [h,h]
  unfold choiceStep
  split
  · dsimp; omega
  · split
    · dsimp; omega
    · dsimp
      have h1 := bits_length_add_one_le s.1
      have h2 : (s.2.1-w).bits.length ≤ s.2.1.bits.length := by
        simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (Nat.sub_le s.2.1 w)
      omega

private theorem choiceFold_done (ws : List ℕ) (i r : ℕ) :
    ws.foldl (fun s w => choiceStep (s,w)) (i,r,true) = (i,r,true) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simpa [choiceStep] using ih

private theorem choiceFold_index (ws : List ℕ) (i r : ℕ) :
    (ws.foldl (fun s w => choiceStep (s,w)) (i,r,false)).1 = i + weightedChoice ws r := by
  induction ws generalizing i r with
  | nil => simp [weightedChoice]
  | cons w ws ih =>
    by_cases h : r < w
    · have hs : choiceStep ((i,r,false),w) = (i,r,true) := by simp [choiceStep,h]
      rw [List.foldl_cons, hs, choiceFold_done]
      simp [weightedChoice,h]
    · have hs : choiceStep ((i,r,false),w) = (i+1,r-w,false) := by simp [choiceStep,h]
      rw [List.foldl_cons, hs, ih]
      simp [weightedChoice,h,Nat.add_assoc]

/-- The unranking function for cumulative integer weights is realized by a
uniform polynomial-time Boolean-stack program with binary tickets and weights. -/
theorem weightedChoice_poly : Poly (fun p : List ℕ × ℕ => weightedChoice p.1 p.2) := by
  have hFold : Poly (fun p : List ℕ × ChoiceState => p.1.foldl (fun s w => choiceStep (s,w)) p.2) :=
    ⟨poly_choiceStep.program.listFoldLinear 0 2 (fun s w => by
      have h := choiceStep_length s w
      change (enc (choiceStep (s,w))).length ≤ (enc s).length + 2*(2*w.bits.length+1)
      omega)⟩
  let prepare : List ℕ × ℕ → List ℕ × ChoiceState := fun p => (p.1,0,p.2,false)
  have hprepare : Poly prepare := by unfold prepare; fun_prop
  have hP := Poly.comp (f := fun x : ChoiceState => x.1) Poly.fst (Poly.comp hFold hprepare)
  exact ⟨hP.program.congr _ (fun p => by
    change (p.1.foldl (fun s w => choiceStep (s,w)) (0,p.2,false)).1 = _
    simpa only [zero_add] using choiceFold_index p.1 0 p.2)⟩

end PPSLattice
end FILE_LWEWeightedChoiceMachine

section FILE_LWEModCoinApproximation
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

/-- Deterministic modular reduction of a uniformly chosen finite integer. -/
def residueOfFin {R q : ℕ} (hq : 0 < q) (x : Fin R) : Fin q :=
  ⟨x.val % q, Nat.mod_lt _ hq⟩

private theorem residue_preimage_card_bounds {R q : ℕ} (hq : 0 < q)
    (S : Set (Fin q)) [Fintype S] [Fintype ((residueOfFin (R := R) hq) ⁻¹' S : Set (Fin R))] :
    Fintype.card S * (R / q) ≤ Fintype.card ((residueOfFin (R := R) hq) ⁻¹' S : Set (Fin R)) ∧
      Fintype.card ((residueOfFin (R := R) hq) ⁻¹' S : Set (Fin R)) ≤
        Fintype.card S * (R / q + 1) := by
  classical
  let L : S × Fin (R/q) → ((residueOfFin (R:=R) hq) ⁻¹' S : Set (Fin R)) := fun x =>
    let b := x.2.val
    let r := x.1.val.val
    have hr : r < q := x.1.val.isLt
    have hb : b*q+r < R := by
      calc
        _ < (b+1)*q := by rw [Nat.add_mul, one_mul]; omega
        _ ≤ (R/q)*q := Nat.mul_le_mul_right _ x.2.isLt
        _ ≤ R := Nat.div_mul_le_self _ _
    ⟨⟨b*q+r,hb⟩, by
      change residueOfFin hq ⟨b*q+r,hb⟩ ∈ S
      have hEq : residueOfFin hq ⟨b*q+r,hb⟩ = x.1.val := by
        apply Fin.ext
        change (b*q+r)%q = r
        rw [Nat.mul_comm b q, Nat.mul_add_mod, Nat.mod_eq_of_lt x.1.val.isLt]
      rw [hEq]
      exact x.1.property⟩
  let U : ((residueOfFin (R:=R) hq) ⁻¹' S : Set (Fin R)) → S × Fin (R/q+1) := fun x =>
    (⟨residueOfFin hq x.val, x.property⟩,
      ⟨x.val.val/q, Nat.lt_succ_of_le (Nat.div_le_div_right x.val.isLt.le)⟩)
  have hL : Function.Injective L := by
    intro a b hab
    have hnum :
        a.2.val*q+a.1.val.val = b.2.val*q+b.1.val.val := congrArg (fun x => x.val.val) hab
    apply Prod.ext
    · apply Subtype.ext
      apply Fin.ext
      have he := congrArg (fun x : ℕ => x % q) hnum
      simpa only [Nat.mul_comm _ q, Nat.mul_add_mod, Nat.mod_eq_of_lt a.1.val.isLt,
        Nat.mod_eq_of_lt b.1.val.isLt] using he
    · apply Fin.ext
      have he := congrArg (fun x : ℕ => x / q) hnum
      simpa only [Nat.mul_comm _ q, Nat.mul_add_div hq, Nat.div_eq_of_lt a.1.val.isLt,
        Nat.div_eq_of_lt b.1.val.isLt, Nat.add_zero] using he
  have hU : Function.Injective U := by
    intro a b hab
    have hm : a.val.val % q = b.val.val % q := congrArg (fun x => x.1.val.val) hab
    have hd : a.val.val / q = b.val.val / q := congrArg (fun x => x.2.val) hab
    apply Subtype.ext
    apply Fin.ext
    rw [← Nat.mod_add_div a.val.val q, ← Nat.mod_add_div b.val.val q, hm, hd]
  constructor
  · have h := Fintype.card_le_of_injective L hL
    simpa only [Fintype.card_prod, Fintype.card_fin] using h
  · have h := Fintype.card_le_of_injective U hU
    simpa only [Fintype.card_prod, Fintype.card_fin] using h

/-- Reducing an integer uniformly sampled below a positive cap $R$ modulo
$q$ changes the probability of any event by at most $q/R$. With $R=2^b$,
this is an explicit finite-coin bound and does not assume a power-of-two modulus. -/
theorem uniform_mod_event_error {R q : ℕ} [NeZero R] [NeZero q] (S : Set (Fin q)) :
    |(((PMF.uniformOfFintype (Fin R)).map
      (residueOfFin (Nat.pos_of_ne_zero (NeZero.ne q)))).toOuterMeasure S).toReal -
      ((PMF.uniformOfFintype (Fin q)).toOuterMeasure S).toReal| ≤ (q : ℝ) / R := by
  classical
  have hR : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let A : Set (Fin R) := (residueOfFin hq) ⁻¹' S
  let a : ℕ := Fintype.card S
  let c : ℕ := Fintype.card A
  let ℓ := R/q
  let u := R%q
  obtain ⟨hl,hu⟩ := residue_preimage_card_bounds (R:=R) hq S
  change a*ℓ ≤ c at hl
  change c ≤ a*(ℓ+1) at hu
  have ha : a ≤ q := by
    have h := Fintype.card_le_of_injective ((↑) : S → Fin q) Subtype.val_injective
    rw [Fintype.card_fin] at h
    exact h
  have hC : (0 : ℝ) < R := by exact_mod_cast hR
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq
  have hu' : (u : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt R hq).le
  have hℓ : (R : ℝ) = (q : ℝ)*ℓ + u := by exact_mod_cast (Nat.div_add_mod R q).symm
  have ha' : (a : ℝ) ≤ q := by exact_mod_cast ha
  have hlow : (a : ℝ) * ℓ ≤ c := by exact_mod_cast hl
  have hhigh : (c : ℝ) ≤ (a : ℝ) * ((ℓ : ℝ)+1) := by exact_mod_cast hu
  have hmulL := mul_le_mul_of_nonneg_right hlow hQ.le
  have hmulU := mul_le_mul_of_nonneg_right hhigh hQ.le
  have haQ := mul_le_mul_of_nonneg_right ha' hQ.le
  have hau := mul_le_mul_of_nonneg_left hu' (by positivity : (0 : ℝ) ≤ a)
  have hau0 : (0 : ℝ) ≤ (a : ℝ)*u := by positivity
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformOfFintype_apply,
    PMF.toOuterMeasure_uniformOfFintype_apply]
  simp only [Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast]
  change |(c : ℝ) / R - (a : ℝ) / q| ≤ (q : ℝ)/R
  have hnum : |(c : ℝ) * q - (a : ℝ) * R| ≤ (q : ℝ)*q := by
    rw [abs_le, hℓ]
    constructor <;> nlinarith
  have hdiv : (c : ℝ)/R - (a : ℝ)/q = ((c : ℝ)*q - (a : ℝ)*R)/((R : ℝ)*q) := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos (mul_pos hC hQ)]
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp)

end PPSLattice
end FILE_LWEModCoinApproximation

section FILE_LWEWeightedChoiceEvents
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

theorem weightedChoice_lt_length (ws : List ℕ) (r : ℕ) (hr : r < ws.sum) :
    weightedChoice ws r < ws.length := by
  induction ws generalizing r with
  | nil => simp at hr
  | cons w ws ih =>
    rw [List.sum_cons] at hr
    by_cases h : r < w
    · simp [weightedChoice,h]
    · have h' := ih (r-w) (by omega)
      simp only [weightedChoice, h, if_false, List.length_cons]
      omega

/-- The weighted output for a ticket strictly below the total mass. -/
def weightedOutput (ws : List ℕ) (r : Fin ws.sum) : Fin ws.length :=
  ⟨weightedChoice ws r.val, weightedChoice_lt_length ws r.val r.isLt⟩

private theorem weightedOutput_apply (ws : List ℕ) [NeZero ws.sum] (i : Fin ws.length) :
    ((PMF.uniformOfFintype (Fin ws.sum)).map (weightedOutput ws)) i =
      (ws[i.val] : ℝ≥0∞)/(ws.sum : ℝ≥0∞) := by
  have hK :
      (weightedOutput ws) ⁻¹' {i} =
        (fun r : Fin ws.sum => weightedChoice ws r.val) ⁻¹' ({i.val} : Set ℕ) := by
    ext r
    simp [weightedOutput, Fin.ext_iff]
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    hK, ← PMF.toOuterMeasure_map_apply]
  exact weightedChoice_uniform_apply ws i.val i.isLt

/-- With a uniform ticket in range, an event has its normalized sum of weights. -/
theorem weightedOutput_event (ws : List ℕ) [NeZero ws.sum] (S : Finset (Fin ws.length)) :
    (((PMF.uniformOfFintype (Fin ws.sum)).map (weightedOutput ws)).toOuterMeasure (S : Set (Fin ws.length))).toReal =
      (∑ i ∈ S, (ws[i.val] : ℝ))/(ws.sum : ℝ) := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator_apply, Finset.mem_coe]
  simp_rw [weightedOutput_apply]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.natCast_ne_top _)]
  simp

/-- A uniform finite random seed can be used for the weighted sampler by a
single modular reduction, adding at most total weight divided by seed count
to the error of any event. -/
theorem weightedOutput_seed_error {R : ℕ} [NeZero R] (ws : List ℕ) [NeZero ws.sum]
    (S : Finset (Fin ws.length)) :
    |(((PMF.uniformOfFintype (Fin R)).map
      ((weightedOutput ws) ∘ (residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne ws.sum))))).toOuterMeasure
        (S : Set (Fin ws.length))).toReal -
      (∑ i ∈ S, (ws[i.val] : ℝ))/(ws.sum : ℝ)| ≤ (ws.sum : ℝ)/R := by
  rw [← weightedOutput_event ws S, ← PMF.map_comp, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply (p := PMF.uniformOfFintype (Fin ws.sum))]
  exact uniform_mod_event_error ((weightedOutput ws) ⁻¹' (S : Set (Fin ws.length)))

end PPSLattice
end FILE_LWEWeightedChoiceEvents

section FILE_LWEWeightNormalization
set_option autoImplicit false

namespace PPSLattice

open scoped BigOperators

private theorem abs_sum_weights_sub_le {α : Type} (S : Finset α) (w v : α → ℝ) (δ : ℝ)
    (h : ∀ i ∈ S, |w i-v i| ≤ δ) :
    |(∑ i ∈ S, w i) - (∑ i ∈ S, v i)| ≤ (S.card : ℝ) * δ := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ S, |w i-v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, δ := Finset.sum_le_sum h
    _ = _ := by simp

/-- Perturbing every weight by at most δ perturbs every event probability by
at most twice the alphabet size times δ, when both weight sums are at least one. -/
theorem normalized_weights_event_error {α : Type} (K S : Finset α) (hS : S ⊆ K)
    (w v : α → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hv : ∀ i ∈ K, 0 ≤ v i)
    (hW : 1 ≤ ∑ i ∈ K, w i) (hV : 1 ≤ ∑ i ∈ K, v i)
    (h : ∀ i ∈ K, |w i-v i| ≤ δ) :
    |(∑ i ∈ S, w i) / (∑ i ∈ K, w i) - (∑ i ∈ S, v i) / (∑ i ∈ K, v i)| ≤
      2 * (K.card : ℝ) * δ := by
  let A := ∑ i ∈ K, w i
  let B := ∑ i ∈ K, v i
  let a := ∑ i ∈ S, w i
  let b := ∑ i ∈ S, v i
  let C := (K.card : ℝ)*δ
  change 1 ≤ A at hW
  change 1 ≤ B at hV
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have hC : 0 ≤ C := by positivity
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun i hi => hv i (hS hi)
  have hbB : b ≤ B := Finset.sum_le_sum_of_subset_of_nonneg hS (fun i hi _ => hv i hi)
  have hab : |a-b| ≤ C :=
    (abs_sum_weights_sub_le S w v δ (fun x hx => h x (hS hx))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS) hδ)
  have hBA : |B-A| ≤ C := by
    rw [abs_sub_comm]
    exact abs_sum_weights_sub_le K w v δ h
  have heq : a/A-b/B = (a-b)/A + (b/B)*((B-A)/A) := by field_simp; ring
  have ht : b/B ≤ 1 := (div_le_one₀ hB).mpr hbB
  have ht' : 0 ≤ b/B := div_nonneg hb0 hB.le
  change |a/A-b/B| ≤ 2 * (K.card : ℝ) * δ
  rw [heq]
  calc
    _ ≤ |(a-b)/A| + |(b/B)*((B-A)/A)| := abs_add_le ..
    _ ≤ C + C := by
      apply add_le_add
      · rw [abs_div, abs_of_pos hA]
        exact (div_le_div_of_nonneg_right hab hA.le).trans (div_le_self hC hW)
      · rw [abs_mul, abs_of_nonneg ht', abs_div, abs_of_pos hA]
        refine (mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hA.le) ht).trans ?_
        exact (div_le_div_of_nonneg_right hBA hA.le).trans (div_le_self hC hW)
    _ = _ := by dsimp [C]; ring

end PPSLattice
end FILE_LWEWeightNormalization

section FILE_LWEDiscreteTail
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem gaussW_le_dyadic_tail (σ : ℝ) (hσ : 0 < σ) (z : ℤ)
    (h : 2 * σ^2 ≤ (z.natAbs : ℝ)) :
    gaussW σ z ≤ ((2 : ℝ)⁻¹)^z.natAbs := by
  have h_abs : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hden : 0 < 2 * σ^2 := by positivity
  have hfrac : (z.natAbs : ℝ) ≤ (z : ℝ)^2 / (2 * σ^2) := by
    apply (le_div_iff₀ hden).mpr
    calc
      _ ≤ (z.natAbs : ℝ) * (z.natAbs : ℝ) :=
        mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ z.natAbs by positivity)
      _ = (z : ℝ)^2 := by rw [← pow_two, h_abs, sq_abs]
  calc
    gaussW σ z ≤ Real.exp (-(z.natAbs : ℝ)) := by
      unfold gaussW
      apply Real.exp_le_exp.mpr
      exact (by simpa only [neg_div] using neg_le_neg hfrac)
    _ = (Real.exp (-1)) ^ z.natAbs := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ ((2 : ℝ)⁻¹)^z.natAbs := by
      rw [Real.exp_neg]
      exact pow_le_pow_left₀ (by positivity)
        ((inv_le_inv₀ (by positivity) (by positivity)).mpr Real.exp_one_gt_two.le) _

private theorem summable_dyadic_nat_tail (T : ℕ) :
    Summable (fun n : ℕ => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0) := by
  have hf : (fun n : ℕ => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0) =
      {n : ℕ | T ≤ n}.indicator (fun n => ((2 : ℝ)⁻¹)^n) := by
    funext n
    by_cases hn : T ≤ n <;> simp [Set.indicator, hn]
  rw [hf]
  exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
    (by norm_num : (2 : ℝ)⁻¹ < 1)).indicator _

private theorem sum_dyadic_int_tail (T : ℕ) (hT : 0 < T) :
    (∑' z : ℤ, if T ≤ z.natAbs then ((2 : ℝ)⁻¹)^z.natAbs else 0) =
      4 * ((2 : ℝ)⁻¹)^T := by
  let f : ℕ → ℝ := fun n => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0
  have hS : Summable f := summable_dyadic_nat_tail T
  have h0 : f 0 = 0 := by simp [f, hT.not_ge]
  have hZ : Summable (fun z : ℤ => f z.natAbs) := by
    apply Summable.of_nat_of_neg
    · simpa using hS
    · simpa using hS
  change (∑' z : ℤ, f z.natAbs) = _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun z => by simp) hZ]
  simp only [Int.natAbs_zero, Int.natAbs_natCast, h0, zero_add]
  rw [tsum_pnat_eq_tsum_of_eq_zero h0, show (∑' n : ℕ, f n) = 2 * ((2 : ℝ)⁻¹)^T from
    tsum_geometric_inv_two_ge T]
  ring

/-- A polynomial cutoff suffices for the exact discrete Gaussian used by
the mission. At any integer threshold $T\ge 2\sigma^2$, the mass of
$|z|\ge T$ is bounded by $4\cdot 2^{-T}$. -/
theorem discrete_gaussian_dyadic_tail (σ : ℝ) (hσ : 0 < σ)
    (T : ℕ) (hT : 2*σ^2 ≤ (T : ℝ)) :
    (dGauss σ).toOuterMeasure {z | T ≤ z.natAbs} ≤
      ENNReal.ofReal (4 * ((2 : ℝ)⁻¹)^T) := by
  classical
  have hT' : 0 < T := by
    by_contra h
    have ht : T = 0 := by omega
    have hpos : 0 < 2 * σ^2 := by positivity
    simp [ht] at hT
    linarith
  let f : ℤ → ℝ := fun z => if T ≤ z.natAbs then ((2 : ℝ)⁻¹)^z.natAbs else 0
  have hfN : Summable (fun n : ℕ => if T ≤ n then ((2 : ℝ)⁻¹)^n else 0) :=
    summable_dyadic_nat_tail T
  have hfZ : Summable f := by
    apply Summable.of_nat_of_neg
    · simpa [f] using hfN
    · simpa [f] using hfN
  have hf0 : ∀ z, 0 ≤ f z := by intro z; unfold f; split <;> positivity
  have hz1 : (1 : ℝ≥0∞) ≤ ∑' z : ℤ, ENNReal.ofReal (gaussW σ z) := by
    have h0 := ENNReal.le_tsum (f := fun z : ℤ => ENNReal.ofReal (gaussW σ z)) 0
    simpa [gaussW] using h0
  have hdinv : (∑' z : ℤ, ENNReal.ofReal (gaussW σ z))⁻¹ ≤ 1 := by
    simpa using ENNReal.inv_le_inv.mpr hz1
  rw [PMF.toOuterMeasure_apply]
  calc
    _ ≤ ∑' z : ℤ, ENNReal.ofReal (f z) := by
      apply ENNReal.tsum_le_tsum
      intro z
      by_cases htz : T ≤ z.natAbs
      · rw [Set.indicator_of_mem (show z ∈ {z : ℤ | T ≤ z.natAbs} from htz)]
        simp only [dGauss, dif_pos hσ, PMF.normalize_apply, f, if_pos htz]
        calc
          _ ≤ ENNReal.ofReal (gaussW σ z) * 1 := by gcongr
          _ ≤ _ := by
            rw [mul_one]
            exact ENNReal.ofReal_le_ofReal
              (gaussW_le_dyadic_tail σ hσ z (hT.trans (by exact_mod_cast htz)))
      · simp [Set.indicator, htz, f]
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hfZ]
      exact congrArg ENNReal.ofReal (sum_dyadic_int_tail T hT')

end PPSLattice
end FILE_LWEDiscreteTail

section FILE_LWEConditioning
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal

private theorem pmf_mass_univ {α : Type} (p : PMF α) :
    p.toOuterMeasure Set.univ = 1 :=
  (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)

private theorem pmf_mass_le_one {α : Type} (p : PMF α) (S : Set α) :
    p.toOuterMeasure S ≤ 1 := by
  calc
    _ ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ S)
    _ = 1 := pmf_mass_univ p

private theorem pmf_mass_split {α : Type} (p : PMF α) (S U : Set α) :
    p.toOuterMeasure S = p.toOuterMeasure (S ∩ U) + p.toOuterMeasure (S ∩ Uᶜ) := by
  classical
  simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  apply tsum_congr
  intro a
  by_cases hS : a ∈ S <;> by_cases hU : a ∈ U <;> simp [Set.indicator, hS, hU]

theorem pmf_filter_event {α : Type} (p : PMF α) (S U : Set α)
    (h : ∃ a ∈ U, a ∈ p.support) :
    (p.filter U h).toOuterMeasure S = p.toOuterMeasure (S∩U) / p.toOuterMeasure U := by
  classical
  simp only [PMF.toOuterMeasure_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro a
  by_cases hS : a ∈ S <;> by_cases hU : a ∈ U <;> simp [PMF.filter_apply, Set.indicator, hS, hU]

/-- Conditioning a discrete distribution on a nonempty-in-support event changes
every event's probability by at most the probability of the excluded set. -/
theorem pmf_filter_event_error {α : Type} (p : PMF α) (S U : Set α)
    (h : ∃ a ∈ U, a ∈ p.support) :
    |(p.toOuterMeasure S).toReal - ((p.filter U h).toOuterMeasure S).toReal| ≤
      (p.toOuterMeasure Uᶜ).toReal := by
  let a := (p.toOuterMeasure (S∩U)).toReal
  let b := (p.toOuterMeasure (S∩Uᶜ)).toReal
  let t := (p.toOuterMeasure Uᶜ).toReal
  let z := (p.toOuterMeasure U).toReal
  have hz : 0 < z := by
    obtain ⟨u,hu,hp⟩ := h
    have hp' : 0 < p u := pos_iff_ne_zero.2 hp
    have hl : p u ≤ p.toOuterMeasure U := by
      rw [PMF.toOuterMeasure_apply]
      simpa [Set.indicator_of_mem hu] using ENNReal.le_tsum (f := U.indicator p) u
    exact ENNReal.toReal_pos (ne_of_gt (hp'.trans_le hl))
      (ne_of_lt ((pmf_mass_le_one p U).trans_lt ENNReal.one_lt_top))
  have hz1 : z ≤ 1 := by
    exact (ENNReal.toReal_le_toReal (by
      exact ne_of_lt ((pmf_mass_le_one p U).trans_lt ENNReal.one_lt_top)) (by simp)).2
      (pmf_mass_le_one p U)
  have hfin (T : Set α) : p.toOuterMeasure T ≠ ⊤ :=
    ne_of_lt ((pmf_mass_le_one p T).trans_lt ENNReal.one_lt_top)
  have hsum : (p.toOuterMeasure S).toReal = a+b := by
    rw [pmf_mass_split p S U, ENNReal.toReal_add (hfin _) (hfin _)]
  have hzT : z+t = 1 := by
    have hu := pmf_mass_split p Set.univ U
    simp only [Set.univ_inter] at hu
    have huR := congrArg ENNReal.toReal hu
    rw [ENNReal.toReal_add (hfin _) (hfin _)] at huR
    simpa only [pmf_mass_univ, ENNReal.toReal_one] using huR.symm
  have haZ : a ≤ z :=
    (ENNReal.toReal_le_toReal (hfin _) (hfin _)).2 (p.toOuterMeasure.mono Set.inter_subset_right)
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ b := ENNReal.toReal_nonneg
  have hbT : b ≤ t :=
    (ENNReal.toReal_le_toReal (hfin _) (hfin _)).2 (p.toOuterMeasure.mono Set.inter_subset_right)
  have hcond : ((p.filter U h).toOuterMeasure S).toReal = a/z := by
    rw [pmf_filter_event p S U h, ENNReal.toReal_div]
  rw [hsum, hcond, abs_le]
  have hq1 : a/z ≤ 1 := (div_le_one₀ hz).2 haZ
  have hq0 : 0 ≤ a/z := div_nonneg ha0 hz.le
  have ht0 : 0 ≤ t := ENNReal.toReal_nonneg
  have hqa : a/z - a = (a/z)*t := by
    have h := div_mul_cancel₀ a hz.ne'
    calc
      _ = (a/z)-(a/z)*z := by rw [h]
      _ = (a/z)*(1-z) := by ring
      _ = _ := by rw [show 1-z=t by linarith]
  have hd0 : 0 ≤ a/z-a := hqa.symm ▸ mul_nonneg hq0 ht0
  have hdT : a/z-a ≤ t := hqa.symm ▸ mul_le_of_le_one_left ht0 hq1
  constructor <;> linarith

end PPSLattice
end FILE_LWEConditioning

section FILE_LWEGaussianFiniteSampler
set_option autoImplicit false

namespace PPSLattice

open scoped ENNReal BigOperators

private theorem gauss_point_toReal (σ : ℝ) (hσ : 0 < σ) (z : ℤ) :
    (dGauss σ z).toReal = gaussW σ z / (∑' x : ℤ, gaussW σ x) := by
  have hn : ∀ z, 0 ≤ gaussW σ z := fun _ => (Real.exp_pos _).le
  have hsum : 0 ≤ ∑' x : ℤ, gaussW σ x := tsum_nonneg hn
  simp only [dGauss, dif_pos hσ, PMF.normalize_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← ENNReal.ofReal_tsum_of_nonneg hn (gaussW_summable σ hσ),
    ENNReal.toReal_ofReal (hn _), ENNReal.toReal_ofReal hsum, div_eq_mul_inv]

private theorem pmf_event_range_sum {ι α : Type} [Fintype ι] (p : PMF α)
    (e : ι → α) (he : Function.Injective e) (S : Set α) [DecidablePred (fun i => e i ∈ S)] :
    (p.toOuterMeasure (S ∩ Set.range e)).toReal =
      ∑ i ∈ Finset.univ.filter (fun i : ι => e i ∈ S), (p (e i)).toReal := by
  classical
  let g : α → ℝ≥0∞ := (S ∩ Set.range e).indicator p
  have hg : Function.support g ⊆ Set.range e := by
    intro x hx
    by_contra h
    exact hx (by simp [g, h])
  rw [PMF.toOuterMeasure_apply, ← he.tsum_eq hg, tsum_fintype]
  rw [ENNReal.toReal_sum]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : e i ∈ S <;> simp [g, h]
  · intro i _
    by_cases h : e i ∈ S <;> simp [g, h, PMF.apply_ne_top]

private theorem gauss_filtered_event_weights {ι : Type} [Fintype ι]
    (σ : ℝ) (hσ : 0 < σ) (e : ι → ℤ) (he : Function.Injective e)
    (S : Set ℤ) [DecidablePred (fun i => e i ∈ S)]
    (hU : ∃ z ∈ Set.range e, z ∈ (dGauss σ).support) :
    (((dGauss σ).filter (Set.range e) hU).toOuterMeasure S).toReal =
      (∑ i ∈ Finset.univ.filter (fun i : ι => e i ∈ S), gaussW σ (e i)) /
        (∑ i : ι, gaussW σ (e i)) := by
  rw [pmf_filter_event, ENNReal.toReal_div, pmf_event_range_sum (dGauss σ) e he S]
  have hu := pmf_event_range_sum (dGauss σ) e he Set.univ
  simp at hu
  rw [hu]
  simp_rw [gauss_point_toReal σ hσ, ← Finset.sum_div]
  have hsum : 0 < ∑' x : ℤ, gaussW σ x :=
    (gaussW_summable σ hσ).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  rw [div_div_div_cancel_right₀ hsum.ne']

/-- Quantitative finite-coin realization of a scalar discrete Gaussian from a
bounded alphabet and dyadically rounded integer weights. The three terms cover
Gaussian tails, normalization of the rounded weights, and the uniform ticket
generated from finitely many fair coins. -/
theorem discreteGaussian_finite_seed_event_error {R : ℕ} [NeZero R] (σ : ℝ) (hσ : 0 < σ)
    (T : ℕ) (hT : 2*σ^2 ≤ (T : ℝ))
    (ws : List ℕ) [NeZero ws.sum] (e : Fin ws.length → ℤ)
    (he : Function.Injective e) (hRange : Set.range e = {z : ℤ | z.natAbs ≤ T})
    (C δ : ℝ) (hC : 0 < C) (hδ : 0 ≤ δ) (hSum : C ≤ (ws.sum : ℝ))
    (hApprox : ∀ i : Fin ws.length, |gaussW σ (e i) - (ws[i.val] : ℝ)/C| ≤ δ)
    (S : Set ℤ) :
    |(((PMF.uniformOfFintype (Fin R)).map
        (e ∘ weightedOutput ws ∘ residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne ws.sum)))).toOuterMeasure S).toReal -
      ((dGauss σ).toOuterMeasure S).toReal| ≤
        (ws.sum : ℝ)/R + 2 * (ws.length : ℝ) * δ + 4 * ((2 : ℝ)⁻¹)^T := by
  classical
  let U := Set.range e
  have hzU : (0 : ℤ) ∈ U := by simp [U, hRange]
  have hU : ∃ z ∈ U, z ∈ (dGauss σ).support := by
    refine ⟨0, hzU, ?_⟩
    have hr := gauss_point_toReal σ hσ 0
    have hsum : 0 < ∑' x : ℤ, gaussW σ x :=
      (gaussW_summable σ hσ).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)
    have hr' : 0 < (dGauss σ 0).toReal := by
      rw [hr]
      exact div_pos (Real.exp_pos _) hsum
    exact (PMF.mem_support_iff _ _).2 (fun h => by rw [h, ENNReal.toReal_zero] at hr'; exact (lt_irrefl _) hr')
  let A : Finset (Fin ws.length) := Finset.univ.filter (fun i => e i ∈ S)
  have hseed := weightedOutput_seed_error (R:=R) ws A
  have hS : (A : Set (Fin ws.length)) = e ⁻¹' S := by ext i; simp [A]
  rw [hS] at hseed
  rw [show e ∘ weightedOutput ws ∘ residueOfFin (Nat.pos_of_ne_zero (NeZero.ne ws.sum)) =
      e ∘ (weightedOutput ws ∘ residueOfFin (Nat.pos_of_ne_zero (NeZero.ne ws.sum))) by rfl,
    ← PMF.map_comp, PMF.toOuterMeasure_map_apply]
  have hfiltered := gauss_filtered_event_weights σ hσ e he S hU
  have hweightsSum : (∑ i : Fin ws.length, (ws[i.val] : ℝ)) = (ws.sum : ℝ) := by
    have hh := List.sum_ofFn (f := fun i : Fin ws.length => ws[i.val])
    rw [List.ofFn_getElem] at hh
    exact_mod_cast hh.symm
  have hw0 : 1 ≤ ∑ i : Fin ws.length, gaussW σ (e i) := by
    obtain ⟨i0,hi0⟩ := hzU
    have h0 : gaussW σ (e i0) = 1 := by simp [hi0,gaussW]
    rw [← h0]
    exact Finset.single_le_sum (f := fun i : Fin ws.length => gaussW σ (e i))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i0)
  have hw1 : 1 ≤ ∑ i : Fin ws.length, (ws[i.val] : ℝ)/C := by
    rw [← Finset.sum_div, hweightsSum]
    exact (le_div_iff₀ hC).2 (by simpa using hSum)
  have hweights := normalized_weights_event_error Finset.univ A (Finset.subset_univ A)
    (fun i => gaussW σ (e i)) (fun i => (ws[i.val] : ℝ)/C) δ hδ
      (fun i _ => div_nonneg (by positivity) hC.le) hw0 hw1 (fun i _ => hApprox i)
  rw [← Finset.sum_div, ← Finset.sum_div, hweightsSum,
    div_div_div_cancel_right₀ hC.ne'] at hweights
  change |(∑ i ∈ A, gaussW σ (e i)) / (∑ i, gaussW σ (e i)) -
    (∑ i ∈ A, (ws[i.val] : ℝ))/(ws.sum : ℝ)| ≤ _ at hweights
  have hGE := pmf_filter_event_error (dGauss σ) S U hU
  have hTail := discrete_gaussian_dyadic_tail σ hσ T hT
  have hIncl : Uᶜ ⊆ {z : ℤ | T ≤ z.natAbs} := by
    intro z hz
    have hz' : ¬ z.natAbs ≤ T := by simpa [U,hRange] using hz
    exact (lt_of_not_ge hz').le
  have hvalTail := (dGauss σ).toOuterMeasure.mono hIncl
  have hTotalTail : ((dGauss σ).toOuterMeasure Uᶜ).toReal ≤ 4 * ((2 : ℝ)⁻¹)^T := by
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hvalTail.trans hTail)
  rw [hfiltered] at hGE
  rw [Finset.card_univ, Fintype.card_fin] at hweights
  let P := (((PMF.uniformOfFintype (Fin R)).map
    ((weightedOutput ws) ∘ (residueOfFin (R:=R) (Nat.pos_of_ne_zero (NeZero.ne ws.sum))))).toOuterMeasure
      (e ⁻¹' S)).toReal
  let W := (∑ i ∈ A, (ws[i.val] : ℝ))/(ws.sum : ℝ)
  let G := (∑ i ∈ A, gaussW σ (e i)) / (∑ i, gaussW σ (e i))
  let O := ((dGauss σ).toOuterMeasure S).toReal
  change |P-W| ≤ (ws.sum : ℝ)/R at hseed
  change |G-W| ≤ 2 * (ws.length : ℝ) * δ at hweights
  change |O-G| ≤ ((dGauss σ).toOuterMeasure Uᶜ).toReal at hGE
  change |P-O| ≤ _
  have h1 := abs_sub_le P W O
  have h2 := abs_sub_le W G O
  rw [abs_sub_comm W G, abs_sub_comm G O] at h2
  linarith

end PPSLattice
end FILE_LWEGaussianFiniteSampler

section FILE_BinarySumMachine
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
end FILE_BinarySumMachine

section FILE_LWEGaussianScalarMachine
set_option autoImplicit false

namespace PPSLattice

open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal BigOperators

/-- The Gaussian exponent as a rational number for one offset in [-T,T]. -/
def gaussianMagnitude (σ T i : ℕ) : ℚ :=
  ((i : ℚ)-(T : ℚ))^2 / (2 * (σ : ℚ)^2)

/-- A nonnegative integer approximation to each unnormalized Gaussian weight. -/
def gaussianWeights (σ T r : ℕ) : List ℕ :=
  (List.range (2*T+1)).map (fun i => integerExpNegative (gaussianMagnitude σ T i) (T^2+1) r)

private def tableClock (xs : Clock) : Clock := xs ++ xs ++ [false]

private def scaleClock (xs : Clock) : Clock := (xs.flatMap fun _ => xs) ++ [false]

private theorem tableClock_length (xs : Clock) : (tableClock xs).length = 2 * xs.length + 1 := by
  simp [tableClock, two_mul, Nat.add_assoc]

private theorem scaleClock_length (xs : Clock) : (scaleClock xs).length = xs.length^2+1 := by
  have h : ∀ ys : Clock, (ys.flatMap fun _ => xs).length = ys.length * xs.length := by
    intro ys
    induction ys with
    | nil => simp
    | cons _ ys ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp [scaleClock,h,pow_two]

private theorem poly_tableClock : Poly tableClock := by unfold tableClock; fun_prop

private theorem poly_scaleClock : Poly scaleClock := by
  have hflat : Poly (fun xs : Clock => xs.flatMap fun _ => xs) :=
    Poly.list_flatMap (show Poly (fun p : Clock × Bool => p.1) from Poly.fst) Poly.identity
  exact Poly.comp (f := fun p : Clock × Clock => p.1 ++ p.2) Poly.list_append
    (Poly.pair hflat (Automatic.Poly.const ([false] : Clock)))

private abbrev WeightRequest := ℕ × Clock × Clock

private theorem poly_gaussianMagnitude :
    Poly (fun p : WeightRequest × ℕ => gaussianMagnitude p.1.1 p.1.2.1.length p.2) := by
  unfold gaussianMagnitude
  simp only [pow_two]
  fun_prop

theorem gaussianWeights_clock_poly :
    Poly (fun p : WeightRequest => gaussianWeights p.1 p.2.1.length p.2.2.length) := by
  have htab : Poly (fun p : WeightRequest => tableClock p.2.1) :=
    Poly.comp (f := tableClock) poly_tableClock (by fun_prop)
  have hpos := Poly.comp (f := fun xs : Clock => List.range xs.length) Poly.list_indices htab
  have hscale : Poly (fun p : WeightRequest × ℕ => scaleClock p.1.2.1) :=
    Poly.comp (f := scaleClock) poly_scaleClock (by fun_prop)
  have hwgt := Poly.comp (f := fun p : ℚ × Clock × Clock =>
      integerExpNegative p.1 p.2.1.length p.2.2.length) integerExpNegative_clock_poly
      (Poly.pair poly_gaussianMagnitude
        (Poly.pair hscale (show Poly (fun p : WeightRequest × ℕ => p.1.2.2) by fun_prop)))
  let w (p : WeightRequest) (i : ℕ) :=
    integerExpNegative (gaussianMagnitude p.1 p.2.1.length i)
      (scaleClock p.2.1).length p.2.2.length
  have hn : Poly (fun p : WeightRequest × ℕ => w p.1 p.2) := hwgt
  exact ⟨(Poly.list_map (f := w) hn hpos).program.congr _ (fun p => by
    simp [w,gaussianWeights,tableClock_length,scaleClock_length])⟩

/-- Sample from dyadically approximated Gaussian weights using a binary
ticket. The resulting integer is recovered by subtracting T from the offset. -/
def scalarGaussianOffset (σ T r ticket : ℕ) : ℕ :=
  let ws := gaussianWeights σ T r
  weightedChoice ws (ticket % ws.sum)

theorem scalarGaussianOffset_clock_poly :
    Poly (fun p : WeightRequest × Clock =>
      scalarGaussianOffset p.1.1 p.1.2.1.length p.1.2.2.length (Word.value p.2)) := by
  have hw := Poly.comp (f := fun p : WeightRequest => gaussianWeights p.1 p.2.1.length p.2.2.length)
    gaussianWeights_clock_poly (Poly.fst (α:=WeightRequest) (β:=Clock))
  have ht := Poly.comp (f := Word.value) poly_wordValue (Poly.snd (α:=WeightRequest) (β:=Clock))
  have hsum := Poly.comp (f := List.sum) poly_nat_sum hw
  have hrem := Poly.comp (f := fun p : ℕ × ℕ => p.1 % p.2) poly_mod (Poly.pair ht hsum)
  exact Poly.comp weightedChoice_poly (Poly.pair hw hrem)

private theorem gaussianWeights_len (σ T r : ℕ) : (gaussianWeights σ T r).length = 2*T+1 := by
  simp [gaussianWeights]

private theorem gaussianWeights_mid (σ T r : ℕ) :
    (gaussianWeights σ T r)[T]'(by rw [gaussianWeights_len]; omega) = 2^r := by
  simp [gaussianWeights, gaussianMagnitude, integerExpNegative_zero]

private theorem gaussianWeights_sum_ge (σ T r : ℕ) : 2^r ≤ (gaussianWeights σ T r).sum := by
  let ws := gaussianWeights σ T r
  have hws := gaussianWeights_len σ T r
  let i : Fin ws.length := ⟨T, by change T < (gaussianWeights σ T r).length; rw [hws]; omega⟩
  have hi : ws[i.val] = 2^r := gaussianWeights_mid σ T r
  change 2^r ≤ ws.sum
  rw [← hi]
  have hf := List.sum_ofFn (f := fun j : Fin ws.length => ws[j.val])
  rw [List.ofFn_getElem] at hf
  rw [hf]
  exact Finset.single_le_sum (f := fun j : Fin ws.length => ws[j.val])
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem gaussianIndex_range (σ T r : ℕ) :
    Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) =
      {z | z.natAbs ≤ T} := by
  have hf := gaussianWeights_len σ T r
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val < 2*T+1 := i.isLt.trans_eq hf
    change ((i.val : ℤ)-T).natAbs ≤ T
    have h : |(i.val : ℤ)-T| ≤ (T : ℤ) := abs_le.mpr ⟨by omega,by omega⟩
    exact_mod_cast (show ((((i.val : ℤ)-T).natAbs : ℕ) : ℤ) ≤ (T : ℤ) by
      rw [Int.natCast_natAbs]; exact h)
  · intro hz
    have hz' : |z| ≤ (T : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hz
    obtain ⟨hlo,hhi⟩ := abs_le.mp hz'
    have hi : (z+T).toNat < (gaussianWeights σ T r).length := by rw [hf]; omega
    refine ⟨⟨(z+T).toNat, hi⟩, ?_⟩
    change ((z+T).toNat : ℤ)-(T : ℤ) = z
    omega

/-- Explicit scalar Gaussian sampler guarantee: each output event differs from
the exact mission Gaussian by at most the sum of the ticket, rounding and tail
errors. The seed count can be any positive power of two. -/
theorem scalarGaussianOffset_event_error {R : ℕ} [NeZero R]
    (σ T r : ℕ) (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) (S : Set ℤ) :
    |(((PMF.uniformOfFintype (Fin R)).map
        (fun seed => (scalarGaussianOffset σ T r seed.val : ℤ)-T)).toOuterMeasure S).toReal -
      ((dGauss (σ : ℝ)).toOuterMeasure S).toReal| ≤
        ((gaussianWeights σ T r).sum : ℝ)/R + 4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r +
          4*((2 : ℝ)⁻¹)^T := by
  let ws := gaussianWeights σ T r
  let e : Fin ws.length → ℤ := fun i => (i.val : ℤ)-T
  have hw : 2^r ≤ ws.sum := gaussianWeights_sum_ge σ T r
  let : NeZero ws.sum := ⟨by
    have hpos : 0 < 2^r := by positivity
    omega⟩
  have he : Function.Injective e := by
    intro x y h
    apply Fin.ext
    change (x.val : ℤ)-T = (y.val : ℤ)-T at h
    omega
  have hs : (1 : ℝ) ≤ σ := by exact_mod_cast hσ
  have hTR : 2*(σ : ℝ)^2 ≤ (T : ℝ) := by exact_mod_cast hT
  have hC : (0 : ℝ) < 2^r := by positivity
  have hApp (i : Fin ws.length) :
      |gaussW (σ : ℝ) (e i) - (ws[i.val] : ℝ)/(2 : ℝ)^r| ≤ 2 * ((2 : ℝ)⁻¹)^r := by
    let x := gaussianMagnitude σ T i.val
    have hReal : (x : ℝ) = ((e i : ℤ) : ℝ)^2 / (2*(σ : ℝ)^2) := by
      norm_num [x, gaussianMagnitude, e]
    have h0 : 0 ≤ x := by
      unfold x gaussianMagnitude
      positivity
    have hDom : (e i).natAbs ≤ T := by
      have h := Set.mem_range_self (f := e) i
      change e i ∈ Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) at h
      simpa [gaussianIndex_range] using h
    have hDomR : |((e i : ℤ) : ℝ)| ≤ (T : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      exact_mod_cast hDom
    have hLT : (x : ℝ) ≤ ((T^2+1 : ℕ) : ℝ) := by
      rw [hReal]
      have hσ' : (0 : ℝ) < σ := by linarith
      have hden : 1 ≤ 2*(σ : ℝ)^2 := by nlinarith
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hDomR 2
      rw [sq_abs] at hsq
      exact (div_le_self (sq_nonneg _) hden).trans (by push_cast; linarith)
    have hx : x ≤ ((T^2+1 : ℕ) : ℚ) := by exact_mod_cast hLT
    have hweight : ws[i.val] = integerExpNegative x (T^2+1) r := by
      simp [ws, gaussianWeights, x]
    rw [hweight]
    unfold gaussW
    rw [show -(((e i : ℤ) : ℝ)^2) / (2*(σ : ℝ)^2) = -(x : ℝ) by rw [hReal]; ring]
    exact integerExpNegative_scaled_error x (T^2+1) r (by omega) h0 hx
  have hCore := discreteGaussian_finite_seed_event_error (R:=R) (σ : ℝ) (by linarith)
    T hTR ws e he (gaussianIndex_range σ T r) ((2 : ℝ)^r) (2 * ((2 : ℝ)⁻¹)^r)
    hC (by positivity) (by exact_mod_cast hw) hApp S
  change |(((PMF.uniformOfFintype (Fin R)).map
    (fun seed => (scalarGaussianOffset σ T r seed.val : ℤ)-T)).toOuterMeasure S).toReal -
    ((dGauss (σ : ℝ)).toOuterMeasure S).toReal| ≤ _ at hCore
  refine hCore.trans_eq ?_
  change ((gaussianWeights σ T r).sum : ℝ)/R + 2*((gaussianWeights σ T r).length : ℝ)*
    (2*((2 : ℝ)⁻¹)^r) + 4*((2 : ℝ)⁻¹)^T = _
  rw [gaussianWeights_len]
  push_cast
  ring

private theorem wordValue_lt_pow (w : List Bool) : Word.value w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;>
      simp only [Word.value_cons, Bool.toNat_false, Bool.toNat_true, List.length_cons, pow_succ] <;>
      omega

private def wordSeedToFin (b : ℕ) (x : Fin b → Bool) : Fin (2^b) :=
  ⟨Word.value (List.ofFn x), by simpa using wordValue_lt_pow (List.ofFn x)⟩

noncomputable def wordSeedEquiv (b : ℕ) : (Fin b → Bool) ≃ Fin (2^b) :=
  Equiv.ofBijective (wordSeedToFin b) <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨by
      intro x y h
      have hval : Word.value (List.ofFn x) = Word.value (List.ofFn y) := congrArg Fin.val h
      funext i
      have hi := congrArg (fun q : ℕ => q.testBit i.val) hval
      simpa [wordValue_testBit,i.isLt] using hi,
    by simp⟩

/-- The finite-seed Gaussian error for the mission's exact distribution of b
independent fair bits. The implementation is the one verified above. -/
theorem scalarGaussianOffset_uniformDist_error
    (σ T r b : ℕ) (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) (S : Set ℤ) :
    |(((AvgPHETH.uniformDist b).map
        (fun bits => (scalarGaussianOffset σ T r (Word.value bits) : ℤ)-T)).toOuterMeasure S).toReal -
      ((dGauss (σ : ℝ)).toOuterMeasure S).toReal| ≤
        ((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^b +
          4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T := by
  let : NeZero (2^b) := ⟨by positivity⟩
  let f : Fin (2^b) → ℤ := fun seed => (scalarGaussianOffset σ T r seed.val : ℤ)-T
  have hUniform := map_uniformOfFintype_equiv (wordSeedEquiv b)
  have hmap : (AvgPHETH.uniformDist b).map
      (fun bits => (scalarGaussianOffset σ T r (Word.value bits) : ℤ)-T) =
        (PMF.uniformOfFintype (Fin (2^b))).map f := by
    unfold AvgPHETH.uniformDist
    rw [PMF.map_comp, ← hUniform, PMF.map_comp]
    rfl
  rw [hmap]
  simpa [f] using scalarGaussianOffset_event_error (R:=2^b) σ T r hσ hT S

theorem gaussianWeights_sum_le (σ T r : ℕ) :
    (gaussianWeights σ T r).sum ≤ (2*T+1)*2^r := by
  have h : ∀ l : List ℕ, (∀ k ∈ l, k ≤ 2^r) → l.sum ≤ l.length*2^r := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
      have ha := hl a (List.mem_cons_self ..)
      have hs := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk))
      omega
  rw [← gaussianWeights_len σ T r]
  apply h
  intro k hk
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
  exact integerExpNegative_le_pow _ _ _

/-- Every ticket gives an integer within the selected finite Gaussian alphabet. -/
theorem scalarGaussianOffset_short (σ T r ticket : ℕ) :
    ((scalarGaussianOffset σ T r ticket : ℤ) - (T : ℤ)).natAbs ≤ T := by
  have hp : 0 < (gaussianWeights σ T r).sum :=
    (by positivity : 0 < (2 : ℕ)^r).trans_le (gaussianWeights_sum_ge σ T r)
  have hlt : scalarGaussianOffset σ T r ticket < (gaussianWeights σ T r).length :=
    weightedChoice_lt_length _ _ (Nat.mod_lt _ hp)
  have hh : (scalarGaussianOffset σ T r ticket : ℤ) - (T : ℤ) ∈
      Set.range (fun i : Fin (gaussianWeights σ T r).length => (i.val : ℤ)-T) :=
    ⟨⟨_, hlt⟩,rfl⟩
  rwa [gaussianIndex_range] at hh

end PPSLattice
end FILE_LWEGaussianScalarMachine

section FILE_LWEScalarUniform
set_option autoImplicit false

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open scoped ENNReal

private def finZmodEquiv (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun x := (x.val : ZMod q)
  invFun y := ⟨y.val,ZMod.val_lt y⟩
  left_inv x := Fin.ext (ZMod.val_natCast_of_lt x.isLt)
  right_inv y := ZMod.natCast_zmod_val y

/-- The scalar uniform-residue sampler consumes a single fixed-length coin block. -/
def scalarResidue (q : ℕ) (w : Str) : ZMod q :=
  (Word.value w % q : ZMod q)

theorem scalarResidue_fair_event_approx (q b : ℕ) [NeZero q] :
    EventApprox ((AvgPHETH.uniformDist b).map (scalarResidue q)) (uniformZq q)
      (ENNReal.ofReal ((q : ℝ)/(2 : ℝ)^b)) := by
  let : NeZero (2^b) := ⟨by positivity⟩
  let modLaw := (PMF.uniformOfFintype (Fin (2^b))).map
    (residueOfFin (q:=q) (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hMod : EventApprox modLaw (PMF.uniformOfFintype (Fin q)) (ENNReal.ofReal ((q : ℝ)/(2 : ℝ)^b)) := by
    apply EventApprox.ofReal_error (by positivity)
    intro S
    simpa [modLaw] using (uniform_mod_event_error (R:=2^b) (q:=q) S)
  have hImage := hMod.map (finZmodEquiv q)
  have hF :
      (AvgPHETH.uniformDist b).map (scalarResidue q) = modLaw.map (finZmodEquiv q) := by
    have ho := map_uniformOfFintype_equiv (wordSeedEquiv b)
    unfold AvgPHETH.uniformDist modLaw
    rw [PMF.map_comp, PMF.map_comp, ← ho, PMF.map_comp]
    rfl
  rw [hF, uniformZq_is_uniform, ← map_uniformOfFintype_equiv (finZmodEquiv q)]
  exact hImage

/-- The scalar Gaussian sampler after modular reduction. -/
def scalarErrorResidue (q σ T r : ℕ) (w : Str) : ZMod q :=
  (((scalarGaussianOffset σ T r (Word.value w) : ℤ) - (T : ℤ)) : ZMod q)

theorem scalarErrorResidue_fair_event_approx (q σ T r b : ℕ)
    (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) :
    EventApprox ((AvgPHETH.uniformDist b).map (scalarErrorResidue q σ T r))
      (dGaussZq q σ)
      (ENNReal.ofReal (((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^b +
        4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T)) := by
  have h := EventApprox.ofReal_error (by positivity) (scalarGaussianOffset_uniformDist_error σ T r b hσ hT)
  unfold dGaussZq scalarErrorResidue
  rw [← show ((fun z : ℤ => (z : ZMod q)) ∘
      (fun w : Str => (scalarGaussianOffset σ T r (Word.value w) : ℤ) - (T : ℤ))) =
        (fun w => (((scalarGaussianOffset σ T r (Word.value w) : ℤ) - (T : ℤ)) : ZMod q)) by funext w; simp [Function.comp_def, Int.cast_sub],
    ← PMF.map_comp]
  exact h.map _

end PPSLattice
end FILE_LWEScalarUniform

section FILE_FiniteMatrixSampler
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private theorem iidVec_map {α β : Type} (p : PMF α) (f : α → β) (n : ℕ) :
    (iidVec p n).map (fun v i => f (v i)) = iidVec (p.map f) n := by
  induction n with
  | zero =>
    simp only [iidVec, PMF.pure_map]
    congr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [iidVec, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    apply congrArg (fun g => p.bind g)
    funext a
    rw [← ih, PMF.map_comp]
    apply congrArg (fun g => (iidVec p n).map g)
    funext v i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- The finite-coin distribution of a matrix with independent modulo-reduction entries. -/
noncomputable def finiteMatrix (q precision a b : ℕ) : PMF (Matrix (Fin a) (Fin b) (ZMod q)) :=
  (iidVec (iidVec ((AvgPHETH.uniformDist (Nat.clog 2 q + precision)).map
    (fun w => ((decBin w % q : ℕ) : ZMod q))) b) a).map Matrix.of

abbrev MatrixInput := ((ℕ × ℕ) × ℕ) × ℕ

def matrixCode (cfg : MatrixInput) : Str :=
  BeyondDS.tup [BeyondDS.tup [sampleCode cfg.1.1, encNat cfg.1.2], encNat cfg.2]

private def matrixSerialize (x : Str × Str) : Str :=
  let rowCode := (BeyondDS.untup x.1).getD 0 []
  let elemCode := (BeyondDS.untup rowCode).getD 0 []
  let qCode := (BeyondDS.untup elemCode).getD 1 []
  let width := Nat.clog 2 (decBin qCode)
  (BeyondDS.untup x.2).flatMap fun row =>
    (BeyondDS.untup row).flatMap fun word => boundedFixedBits qCode width (decBin word)

private theorem matrixSerialize_poly : Poly matrixSerialize := by
  unfold matrixSerialize
  dsimp only
  fun_prop

private def packRow {b : ℕ} (r : Fin b → Str) : Str := BeyondDS.tup (List.ofFn r)
private def packRows {a : ℕ} (v : Fin a → Str) : Str := BeyondDS.tup (List.ofFn v)

private theorem matrixSerialize_honest (q precision a b : ℕ) (mat : Fin a → Fin b → ℕ)
    (hMat : ∀ i j, mat i j % q = mat i j) :
    matrixSerialize (matrixCode (((precision,q),b),a),
       packRows (fun i => packRow (fun j => encBin (mat i j)))) =
      encMat q (Matrix.of fun i j => (mat i j : ZMod q)) := by
  have hq : Nat.clog 2 q ≤ (encBin q).length := by
    simpa using clog_decBin_le_length (encBin q)
  simp only [matrixSerialize, matrixCode, sampleCode, BeyondDS.untup_tup_checked, List.getD_cons_zero,
    List.getD_cons_succ, decBin_encBin_checked, packRows, packRow, encMat, encVec, Matrix.of_apply,
    ZMod.val_natCast, hMat]
  apply congrArg List.flatten
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_def, BeyondDS.untup_tup_checked, List.flatMap, List.map_ofFn,
    decBin_encBin_checked, boundedFixedBits_of_le _ _ _ hq]

/-- Compiled matrix sampler. Both dimensions are unary in its input code, while the modulus is
binary. The output is directly the mission's row-major fixed-width code. -/
theorem pptSampler_finiteMatrix :
    PPTSampler matrixCode (fun cfg => (finiteMatrix cfg.1.1.2 cfg.1.1.1 cfg.2 cfg.1.2).map
      (encMat cfg.1.1.2)) := by
  have h₁ := pptSampler_iid_tuple sampleCode sampleLaw pptSampler_modulo
  have h₂ := pptSampler_iid_tuple _ _ h₁
  have h := pptSampler_map_code matrixSerialize matrixSerialize_poly h₂
  convert h using 1
  · rfl
  funext cfg
  rcases cfg with ⟨⟨⟨precision,q⟩,b⟩,a⟩
  change (finiteMatrix q precision a b).map (encMat q) =
    ((iidVec ((iidVec (sampleLaw (precision,q)) b).map packRow) a).map packRows).map
      (fun r => matrixSerialize (matrixCode (((precision,q),b),a),r))
  let p := AvgPHETH.uniformDist (Nat.clog 2 q + precision)
  let vals : Str → ℕ := fun w => decBin w % q
  let binCell : Str → Str := fun w => encBin (vals w)
  let modCell : Str → ZMod q := fun w => (vals w : ZMod q)
  change (((iidVec (iidVec (p.map modCell) b) a).map Matrix.of).map (encMat q)) =
    ((iidVec ((iidVec (p.map binCell) b).map packRow) a).map packRows).map
      (fun r => matrixSerialize (matrixCode (((precision,q),b),a),r))
  rw [← iidVec_map p modCell, ← iidVec_map p binCell]
  simp only [PMF.map_comp, Function.comp_def]
  rw [← iidVec_map (iidVec p b), ← iidVec_map (iidVec p b)]
  simp only [PMF.map_comp, Function.comp_def]
  apply congrArg (fun f => (iidVec (iidVec p b) a).map f)
  funext data
  symm
  apply matrixSerialize_honest
  intro i j
  exact Nat.mod_mod ..

private theorem decBin_eq_word (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change Nat.bit b (decBin w) = b.toNat + 2 * Word.value w
    rw [ih, Nat.bit_val, Nat.add_comm]

/-- The exact finite matrix sampler approximates the mission’s uniform matrix law, with
one scalar modulo-bias allowance per entry. -/
theorem finiteMatrix_approx (q precision a b : ℕ) [NeZero q] :
    EventApprox (finiteMatrix q precision a b) (uniformMat q a b)
      ((a : ℝ≥0∞)*(b : ℝ≥0∞)*ENNReal.ofReal ((q : ℝ)/2^(Nat.clog 2 q + precision))) := by
  have hs := scalarResidue_fair_event_approx q (Nat.clog 2 q + precision)
  have h := ((hs.iidVec_bound b).iidVec_bound a).map Matrix.of
  simp only [finiteMatrix, uniformMat, decBin_eq_word, mul_assoc]
  exact h

end PPSLattice.FiniteCoins
end FILE_FiniteMatrixSampler

section FILE_FiniteGSetup
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def parameterCode (a : ℕ × ℕ) : Str := BeyondDS.tup [encNat a.1,encBin a.2]

private def cfg (P : Params) (a : ℕ × ℕ) : MatrixInput :=
  (((a.1, P.q a.1 a.2), Nat.clog 2 a.2 * P.m a.1 a.2),
    if a.2 = 0 then 0 else P.n a.1 a.2)

/-- The finite-coin implementation of Construction 4.6's global setup. For zero indices the
encoded matrix is empty, as in the published ideal law. -/
noncomputable def construction46FiniteGSetup (P : Params) (lam N : ℕ) : PMF Str :=
  let a := cfg P (lam,N)
  (finiteMatrix a.1.1.2 a.1.1.1 a.2 a.1.2).map (encMat a.1.1.2)

private def guardedUnary (clock : Str) (n : ℕ) : Str := boundedReplicate clock n true ++ [false]

private theorem guardedUnary_eq (clock : Str) (n : ℕ) (hc : n ≤ clock.length) :
    guardedUnary clock n = encNat n := by
  unfold guardedUnary encNat
  rw [boundedReplicate_of_le _ _ _ hc]

@[fun_prop] private theorem guardedUnary_poly : Poly (fun v : Str × ℕ => guardedUnary v.1 v.2) := by
  unfold guardedUnary
  have p : Poly (fun v : Str × ℕ => boundedReplicate v.1 v.2 true) :=
    Poly.comp (f := fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2)
      (g := fun v : Str × ℕ => (v.1,v.2,true))
      poly_boundedReplicate (Poly.pair Poly.fst (Poly.pair Poly.snd
      (OAI.MetricKMedian.Binary.Automatic.Poly.const true)))
  fun_prop

private def buildCode (fN fQ clock : Str → Str) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let lam := fs.getD 0 []
  let N := decBin (fs.getD 1 [])
  let n := decBin (fN w)
  let qCode := fQ w
  let d := Nat.clog 2 N * (n * Nat.clog 2 (decBin qCode))
  let n' := if N = 0 then 0 else n
  BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,qCode], guardedUnary (clock w) d],
    guardedUnary (clock w) n']

private theorem buildCode_poly (fN fQ clock : Str → Str)
    (hN : PolyTimeComputable fN) (hQ : PolyTimeComputable fQ) (hClock : PolyTimeComputable clock) :
    PolyTimeComputable (buildCode fN fQ clock) := by
  have hN' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hN
  have hQ' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hQ
  have hClock' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hClock
  apply stock_of_listPoly
  unfold buildCode
  dsimp only
  fun_prop

private theorem gsetup_prep_poly (P : Params) (c : ℕ) (hP : P.Valid c) :
    PolyTimeOn parameterCode (fun a => matrixCode (cfg P a)) := by
  obtain ⟨degree,hSize⟩ := hP.2.1
  have hN : PolyTimeOn parameterCode (fun a => encBin (P.n a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hQ : PolyTimeOn parameterCode (fun a => encBin (P.q a.1 a.2)) := hP.2.2.1 _ (by simp)
  let base (a : ℕ × ℕ) := (parameterCode a).length + 2
  obtain ⟨cQ,hcQ⟩ := hQ.outputLength_le_pow_of_inputLength_le_pow base 1
    (fun a => by dsimp [base]; omega) (fun a => by simp [base])
  obtain ⟨fN,hfN,eqN⟩ := hN
  obtain ⟨fQ,hfQ,eqQ⟩ := hQ
  let exponent := 1 + degree + cQ
  let clock (w : Str) := encNat ((w.length+2)^exponent)
  refine ⟨buildCode fN fQ clock, buildCode_poly _ _ _ hfN hfQ
    (polyTimeComputable_encNat_padded_length_pow exponent), ?_⟩
  rintro ⟨lam,N⟩
  let code := parameterCode (lam,N)
  have hC : (clock code).length = (base (lam,N))^exponent + 1 := by
    simp [clock, code, base, encNat]
  have hBase : 1 ≤ base (lam,N) := by dsimp [base]; omega
  have hLenN : Nat.clog 2 N ≤ (encBin N).length := by
    simpa using clog_decBin_le_length (encBin N)
  have hBaseSize : lam + Nat.clog 2 N + 2 ≤ base (lam,N) := by
    simp only [base, parameterCode, BeyondDS.tup_length_eq, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, List.length_cons, List.length_nil, encNat, List.length_append, List.length_replicate]
    omega
  have hn : N ≠ 0 → P.n lam N ≤ (base (lam,N))^degree := by
    intro h
    exact (hSize lam N (by omega)).1.trans (Nat.pow_le_pow_left hBaseSize _)
  have hq : Nat.clog 2 (P.q lam N) ≤ (base (lam,N))^cQ := by
    have hq' : Nat.clog 2 (P.q lam N) ≤ (encBin (P.q lam N)).length := by
      simpa using clog_decBin_le_length (encBin (P.q lam N))
    exact hq'.trans (hcQ (lam,N))
  have hn' : (if N = 0 then 0 else P.n lam N) ≤ (clock code).length := by
    rw [hC]
    split
    · omega
    · exact (hn (by assumption)).trans ((Nat.pow_le_pow_right hBase (by dsimp [exponent]; omega)).trans
        (Nat.le_succ _))
  have hd : Nat.clog 2 N * (P.n lam N * Nat.clog 2 (P.q lam N)) ≤ (clock code).length := by
    by_cases h : N = 0
    · subst N; simp
    · have hm := Nat.mul_le_mul (show Nat.clog 2 N ≤ base (lam,N) by omega)
        (Nat.mul_le_mul (hn h) hq)
      rw [hC]
      apply hm.trans
      simp [exponent, pow_add, Nat.mul_assoc]
  have hnCode : fN (BeyondDS.tup [encNat lam, encBin N]) = encBin (P.n lam N) := eqN (lam,N)
  have hqCode : fQ (BeyondDS.tup [encNat lam, encBin N]) = encBin (P.q lam N) := eqQ (lam,N)
  simp only [buildCode, parameterCode, BeyondDS.untup_tup_checked, List.getD_cons_zero,
    List.getD_cons_succ, decBin_encBin_checked, hnCode, hqCode, matrixCode, cfg, sampleCode, Params.m]
  have hd' := guardedUnary_eq _ _ hd
  have hr' := guardedUnary_eq _ _ hn'
  simp only [code, parameterCode] at hd' hr'
  rw [hd',hr']

/-- Construction 4.6's global setup has an exact polynomial-time finite-coin sampler under the
same parameter assumptions used by the paper. -/
theorem pptSampler_construction46FiniteGSetup (P : Params) (c : ℕ) (hP : P.Valid c) :
    PPTSampler parameterCode (fun a : ℕ × ℕ => construction46FiniteGSetup P a.1 a.2) := by
  apply pptSampler_recode parameterCode (fun a => matrixCode (cfg P a)) _
    (gsetup_prep_poly P c hP)
  obtain ⟨M,p,hM,hEq⟩ := pptSampler_finiteMatrix
  exact ⟨M,p,hM,fun a => hEq (cfg P a)⟩

/-- The implemented setup is statistically close to the exact CRS law in Construction 4.6.
The bound is the number of entries times the scalar fair-coin approximation error. -/
theorem construction46FiniteGSetup_approx (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (hN : 1 ≤ N) [NeZero (P.q lam N)] :
    EventApprox (construction46FiniteGSetup P lam N) ((construction46 P K sC H F G).gsetup lam N)
      ((P.n lam N : ℝ≥0∞) * ((Nat.clog 2 N * P.m lam N : ℕ) : ℝ≥0∞) *
       ENNReal.ofReal ((P.q lam N : ℝ) / 2^(Nat.clog 2 (P.q lam N)+lam))) := by
  have e := (finiteMatrix_approx (P.q lam N) lam (P.n lam N) (Nat.clog 2 N * P.m lam N)).map
    (encMat (P.q lam N))
  unfold construction46FiniteGSetup
  dsimp only [cfg]
  rw [if_neg (by omega : N ≠ 0)]
  exact e

theorem construction46FiniteGSetup_positive_law (P : Params) (lam N : ℕ) (hN : 1 ≤ N) :
    construction46FiniteGSetup P lam N =
      (finiteMatrix (P.q lam N) lam (P.n lam N) (Nat.clog 2 N*P.m lam N)).map (encMat (P.q lam N)) := by
  unfold construction46FiniteGSetup
  dsimp only [cfg]
  rw [if_neg (by omega : N ≠ 0)]

end PPSLattice.FiniteCoins
end FILE_FiniteGSetup

section FILE_PositiveWidths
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
end FILE_PositiveWidths

section FILE_ConstructionWidths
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
end FILE_ConstructionWidths

section FILE_Hybrid56Prelude
set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

abbrev H56PreludeArgs := ℕ × ℕ × ℕ × ℕ

def h56PreludeCode (p : H56PreludeArgs) : Str :=
  BeyondDS.tup [encNat p.1,encNat p.2.1,encNat p.2.2.1,encNat p.2.2.2]

/-- Sample the shared nonce, garbling key, equivocation key, and independent
masked challenge. All four fields have the exact source laws. -/
noncomputable def h56PreludeLaw (F : SEPRF) (G : Garb) (p : H56PreludeArgs) : PMF Str :=
  (AvgPHETH.uniformDist p.1).bind fun nonce =>
    (G.setup p.1 p.2.1 p.2.2.1).bind fun gk =>
      (F.sim1 p.1 p.2.2.2 nonce).bind fun equiv =>
        (AvgPHETH.uniformDist p.2.2.2).map fun masked =>
          BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [nonce,gk],equiv],masked]

private def pf (i : ℕ) (w : Str) : Str := (BeyondDS.untup w).getD i []
@[local fun_prop] private theorem pf_poly (i : ℕ) : Poly (pf i) := by unfold pf; fun_prop

private def gPreludeCode (w : Str) : Str := BeyondDS.tup [pf 0 w,pf 1 w,pf 2 w]
private def fPreludeCode (w : Str) : Str :=
  let original := pf 0 w
  let previous := pf 1 w
  BeyondDS.tup [pf 0 original,pf 3 original,pf 0 previous]

private theorem gPreludeCode_poly : Poly gPreludeCode := by unfold gPreludeCode; fun_prop
private theorem fPreludeCode_poly : Poly fPreludeCode := by unfold fPreludeCode; dsimp only; fun_prop

private def preludeStageOut (w : Str × Str) : Str := BeyondDS.tup [pf 1 w.1,w.2]

private theorem preludeStageOut_poly : Poly preludeStageOut := by unfold preludeStageOut; fun_prop

theorem pptSampler_h56Prelude (F : SEPRF) (G : Garb) (hF : F.Efficient) (hG : G.Efficient) :
    PPTSampler h56PreludeCode (h56PreludeLaw F G) := by
  let code := h56PreludeCode
  have hLam : PolyTimeOn code (fun p => encNat p.1) := by
    refine ⟨pf 0,stock_of_listPoly (pf_poly 0),?_⟩
    intro p
    simp [pf,code,h56PreludeCode,BeyondDS.untup_tup_checked]
  have hMasked : PolyTimeOn code (fun p => encNat p.2.2.2) := by
    refine ⟨pf 3,stock_of_listPoly (pf_poly 3),?_⟩
    intro p
    simp [pf,code,h56PreludeCode,BeyondDS.untup_tup_checked]
  have hNonce := pptSampler_uniform_of_unary code (fun p => p.1) hLam
  have hMask := pptSampler_uniform_of_unary code (fun p => p.2.2.2) hMasked
  have hGPrep : PolyTimeOn code (fun p => BeyondDS.tup [encNat p.1,encNat p.2.1,encNat p.2.2.1]) := by
    refine ⟨gPreludeCode,stock_of_listPoly gPreludeCode_poly,?_⟩
    intro p
    simp [gPreludeCode,code,pf,h56PreludeCode,BeyondDS.untup_tup_checked]
  obtain ⟨g,pG,gPoly,gLaw⟩ := hG.1
  have hSetup : PPTSampler code (fun p => G.setup p.1 p.2.1 p.2.2.1) :=
    pptSampler_recode _ _ _ hGPrep ⟨g,pG,gPoly,fun p => gLaw (p.1,p.2.1,p.2.2.1)⟩
  have hStart := pptSampler_tuple_two code _ _ hNonce hSetup
  let pairCode (p : H56PreludeArgs × Str) := BeyondDS.tup [code p.1,p.2]
  let simCode (p : H56PreludeArgs × Str) := BeyondDS.tup [encNat p.1.1,encNat p.1.2.2.2,pf 0 p.2]
  have hFPrep : PolyTimeOn pairCode simCode := by
    refine ⟨fPreludeCode,stock_of_listPoly fPreludeCode_poly,?_⟩
    intro p
    simp [fPreludeCode,pairCode,simCode,code,pf,h56PreludeCode,BeyondDS.untup_tup_checked]
  obtain ⟨f,pF,fPoly,fLaw⟩ := hF.2.2.1
  have hSim : PPTSampler pairCode (fun p => F.sim1 p.1.1 p.1.2.2.2 (pf 0 p.2)) :=
    pptSampler_recode _ _ _ hFPrep ⟨f,pF,fPoly,fun p => fLaw (p.1.1,p.1.2.2.2,pf 0 p.2)⟩
  have hSimOut := pptSampler_map_code preludeStageOut preludeStageOut_poly hSim
  have hStateLaw (p : H56PreludeArgs × Str) :
      (F.sim1 p.1.1 p.1.2.2.2 (pf 0 p.2)).map (fun b => preludeStageOut (pairCode p,b)) =
      (F.sim1 p.1.1 p.1.2.2.2 (pf 0 p.2)).map (fun b => BeyondDS.tup [p.2,b]) := by
    simp [preludeStageOut,pairCode,pf,BeyondDS.untup_tup_checked]
  simp only [hStateLaw] at hSimOut
  have hState := pptSampler_bind code _ (fun p state =>
    (F.sim1 p.1 p.2.2.2 (pf 0 state)).map (fun b => BeyondDS.tup [state,b])) hStart hSimOut
  have h := pptSampler_tuple_two code _ _ hState hMask
  convert h using 1
  funext p
  unfold h56PreludeLaw
  simp [PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def,pf,BeyondDS.untup_tup_checked]

end PPSLattice.FiniteCoins
end FILE_Hybrid56Prelude

section FILE_BinarySqrt
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private abbrev Search := ℕ × ℕ × ℕ

private def sqrtStep (p : Search × Bool) : Search :=
  let s := p.1
  let mid := (s.2.1+s.2.2)/2
  if mid*mid ≤ s.1 then (s.1,mid,s.2.2) else (s.1,s.2.1,mid)

private theorem sqrtStep_poly : Poly sqrtStep := by
  unfold sqrtStep
  dsimp only
  fun_prop

private theorem sqrtStep_bounded (s : Search) (b : Bool) (M : ℕ)
    (h₁ : s.2.1 ≤ M) (h₂ : s.2.2 ≤ M) :
    (sqrtStep (s,b)).1 = s.1 ∧ (sqrtStep (s,b)).2.1 ≤ M ∧ (sqrtStep (s,b)).2.2 ≤ M := by
  unfold sqrtStep
  dsimp only
  split <;> simp <;> omega

private theorem sqrtFold_bounded (bits : List Bool) (s : Search) (M : ℕ)
    (h₁ : s.2.1 ≤ M) (h₂ : s.2.2 ≤ M) :
    let r := bits.foldl (fun x b => sqrtStep (x,b)) s
    r.1 = s.1 ∧ r.2.1 ≤ M ∧ r.2.2 ≤ M := by
  induction bits generalizing s with
  | nil => exact ⟨rfl,h₁,h₂⟩
  | cons b bs ih =>
    obtain ⟨hs,hlo,hhi⟩ := sqrtStep_bounded s b M h₁ h₂
    obtain ⟨ht,hlo',hhi'⟩ := ih _ hlo hhi
    exact ⟨ht.trans hs,hlo',hhi'⟩

private theorem sqrtLoop_bound (as : List Bool) (s : Search) (pre suf : List Bool) (_ : as = pre++suf) :
    (enc (pre.foldl (fun x b => sqrtStep (x,b)) s)).length ≤
      ((4 : Polynomial ℕ)*Polynomial.X + 4).eval (enc (as,s)).length := by
  let M := max s.2.1 s.2.2
  obtain ⟨hs,hlo,hhi⟩ := sqrtFold_bounded pre s M (le_max_left ..) (le_max_right ..)
  have hM : M.size ≤ s.2.1.size + s.2.2.size := by
    dsimp [M]
    rw [max_def]
    split <;> omega
  let r := pre.foldl (fun x b => sqrtStep (x,b)) s
  have l : r.2.1.size ≤ M.size := Nat.size_le_size hlo
  have h : r.2.2.size ≤ M.size := Nat.size_le_size hhi
  have hs' : r.1.size = s.1.size := congrArg Nat.size hs
  change (encodePair Nat.bits (encodePair Nat.bits Nat.bits) r).length ≤
    ((4 : Polynomial ℕ)*Polynomial.X + 4).eval
      (encodePair (encodeList encodeBool) (encodePair Nat.bits (encodePair Nat.bits Nat.bits)) (as,s)).length
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,encodePair_length]
  have hn : 2*r.1.size+1+(2*r.2.1.size+1+r.2.2.size) ≤
      4*(2*(encodeList encodeBool as).length+1+(2*s.1.size+1+(2*s.2.1.size+1+s.2.2.size)))+4 := by
    rw [hs']
    omega
  simpa only [Nat.size_eq_bits_len] using hn

private theorem sqrtLoop_poly : Poly (fun x : List Bool × Search =>
    x.1.foldl (fun s b => sqrtStep (s,b)) x.2) :=
  ⟨sqrtStep_poly.program.listFold false ((4 : Polynomial ℕ)*Polynomial.X + 4) sqrtLoop_bound⟩

private theorem sqrtStep_inv (s : Search) (b : Bool) (k : ℕ)
    (hLo : s.2.1 ≤ s.1.sqrt) (hHi : s.1.sqrt < s.2.2)
    (hGap : s.2.2-s.2.1 ≤ 2^(k+1)) :
    let t := sqrtStep (s,b)
    t.1 = s.1 ∧ t.2.1 ≤ t.1.sqrt ∧ t.1.sqrt < t.2.2 ∧ t.2.2-t.2.1 ≤ 2^k := by
  unfold sqrtStep
  dsimp only
  rw [pow_succ] at hGap
  split
  · rename_i hmid
    refine ⟨rfl,Nat.le_sqrt.mpr hmid,hHi,?_⟩
    change s.2.2-(s.2.1+s.2.2)/2 ≤ 2^k
    omega
  · rename_i hmid
    have hmid' : s.1 < ((s.2.1+s.2.2)/2)*((s.2.1+s.2.2)/2) := Nat.lt_of_not_ge hmid
    refine ⟨rfl,hLo,Nat.sqrt_lt.mpr hmid',?_⟩
    change (s.2.1+s.2.2)/2-s.2.1 ≤ 2^k
    omega

private theorem sqrtLoop_correct (bits : List Bool) (s : Search)
    (hLo : s.2.1 ≤ s.1.sqrt) (hHi : s.1.sqrt < s.2.2)
    (hGap : s.2.2-s.2.1 ≤ 2^bits.length) :
    (bits.foldl (fun x b => sqrtStep (x,b)) s).2.1 = s.1.sqrt := by
  induction bits generalizing s with
  | nil =>
    simp only [List.length_nil,pow_zero] at hGap
    change s.2.1 = s.1.sqrt
    omega
  | cons b bs ih =>
    have ⟨hs, hlo, hhi, hg⟩ := sqrtStep_inv s b bs.length hLo hHi hGap
    simpa only [List.foldl_cons,hs] using ih (sqrtStep (s,b)) hlo hhi hg

private def prepareSqrt (n : ℕ) : List Bool × Search := (n.bits,n,0,n+1)

private theorem prepareSqrt_poly : Poly prepareSqrt := by
  have p : Poly Nat.bits := ⟨PolyProgram.natAsList⟩
  unfold prepareSqrt
  fun_prop

/-- Integer square root runs in polynomial time on binary naturals. A binary search performs
one step per input bit and keeps both endpoints bounded by its starting values. -/
theorem poly_nat_sqrt : Poly Nat.sqrt := by
  have p := Poly.comp (f := fun s : Search => s.2.1) (Poly.comp Poly.fst Poly.snd)
    (Poly.comp sqrtLoop_poly prepareSqrt_poly)
  refine ⟨p.program.congr _ ?_⟩
  intro n
  change (n.bits.foldl (fun x b => sqrtStep (x,b)) (n,0,n+1)).2.1 = n.sqrt
  apply sqrtLoop_correct
  · exact Nat.zero_le _
  · exact (Nat.sqrt_le_self n).trans_lt (Nat.lt_succ_self _)
  · simpa only [Nat.sub_zero,Nat.size_eq_bits_len] using Nat.succ_le_of_lt (Nat.lt_size_self n)

end PPSLattice.FiniteCoins
end FILE_BinarySqrt

section FILE_RoundingBias
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice

private theorem round2_nat_iff (q x : ℕ) (hq : 0 < q) (hx : x < q) :
    (4*x + q) / (2*q) % 2 = 1 ↔ q ≤ 4*x ∧ 4*x < 3*q := by
  have hpos : 0 < 2*q := by omega
  have hquot3 : (4*x + q) / (2*q) < 3 := by
    apply (Nat.div_lt_iff_lt_mul hpos).2
    omega
  have hlow : 1 ≤ (4*x + q) / (2*q) ↔ q ≤ 4*x := by
    rw [Nat.le_div_iff_mul_le hpos]
    omega
  have hhigh : (4*x + q) / (2*q) < 2 ↔ 4*x < 3*q := by
    rw [Nat.div_lt_iff_lt_mul hpos]
    omega
  have hbit (v : ℕ) (hv : v < 3) : v % 2 = 1 ↔ 1 ≤ v ∧ v < 2 := by omega
  rw [hbit _ hquot3, hlow, hhigh]

private def roundedIndices (q : ℕ) : Finset (Fin q) :=
  Finset.univ.filter fun x => (4*x.val + q) / (2*q) % 2 = 1

private theorem roundedIndices_card (q : ℕ) (hq : 0 < q) :
    (roundedIndices q).card = (3*q+3)/4 - (q+3)/4 := by
  let e : Fin q ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hset : (roundedIndices q).map e = Finset.Ico ((q+3)/4) ((3*q+3)/4) := by
    ext x
    rw [Finset.mem_map, Finset.mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      simp only [roundedIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have h := (round2_nat_iff q i.val hq i.isLt).mp hi
      change (q+3)/4 ≤ i.val ∧ i.val < (3*q+3)/4
      omega
    · rintro ⟨h0,h1⟩
      have hx : x < q := by omega
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      simp only [roundedIndices, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (round2_nat_iff q x hq hx).2 (by omega)
  rw [← Finset.card_map e, hset, Nat.card_Ico]

private theorem roundedIndices_balance (q : ℕ) (hq : 0 < q) :
    |(2 : ℤ) * (roundedIndices q).card - q| ≤ 1 := by
  rw [roundedIndices_card q hq, abs_le]
  omega

private theorem round_fin_point (q : ℕ) (hq : 0 < q) [NeZero q] :
    (((PMF.uniformOfFintype (Fin q)).map fun x =>
      round2 (q := q) (x.val : ZMod q)) true).toReal =
      ((roundedIndices q).card : ℝ) / q := by
  let : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  rw [PMF.map_apply, tsum_fintype]
  have hf (x : Fin q) : round2 (q := q) (x.val : ZMod q) =
      decide ((4*x.val + q) / (2*q) % 2 = 1) := by
    simp [round2, ZMod.val_natCast, Nat.mod_eq_of_lt x.isLt]
  simp only [hf, PMF.uniformOfFintype_apply, Fintype.card_fin, eq_comm (a := true), decide_eq_true_eq]
  rw [← Finset.sum_filter]
  simp [roundedIndices, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_mul_inv]

/-- Rounding a uniform field representative differs from a fair bit by at most
one half divided by the modulus in each Boolean acceptance probability. -/
theorem round2_uniform_bias (q : ℕ) (hq : 0 < q) [NeZero q] [Nonempty (Fin q)] :
    |(((PMF.uniformOfFintype (Fin q)).map fun x =>
      round2 (q := q) (x.val : ZMod q)) true).toReal - 1/2| ≤ 1 / (2 * (q : ℝ)) := by
  rw [round_fin_point q hq]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hbal : |(2 : ℝ) * (roundedIndices q).card - q| ≤ 1 := by
    exact_mod_cast roundedIndices_balance q hq
  have halg : ((roundedIndices q).card : ℝ) / q - 1/2 =
      (2 * (roundedIndices q).card - (q : ℝ)) / (2 * q) := by
    field_simp
  rw [halg, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2*q)]
  exact div_le_div_of_nonneg_right hbal (by positivity)


/-- Integer guard bands in the definition of the construction's tag distribution. -/
noncomputable def roundingGuardBands (q B : ℕ) : Finset ℤ :=
  Finset.Icc (-((q / 4 : ℕ) : ℤ) - B) (-((q / 4 : ℕ) : ℤ) + B) ∪
    Finset.Icc (((q / 4 : ℕ) : ℤ) - B) (((q / 4 : ℕ) : ℤ) + B)

private theorem round_region_shift (q B x δ : ℤ) (hq : 4*B+2 < q) (hB : 0 ≤ B)
    (hx0 : 0 ≤ x) (hxq : x < q) (hδ : |δ| ≤ B)
    (hlo : ¬ (q/4-B ≤ x ∧ x ≤ q/4+B))
    (hhi : ¬ (q-q/4-B ≤ x ∧ x ≤ q-q/4+B)) :
    (q ≤ 4*((x+δ)%q) ∧ 4*((x+δ)%q) < 3*q) ↔ (q ≤ 4*x ∧ 4*x < 3*q) := by
  rw [abs_le] at hδ
  by_cases hlow : x + δ < 0
  · have hred : (x+δ)%q = x+δ+q := by
      rw [← Int.add_emod_right (x+δ) q, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hred]
    omega
  · by_cases hhigh : q ≤ x+δ
    · have hred : (x+δ)%q = x+δ-q := by
        rw [← Int.sub_emod_right (x+δ) q, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hred]
      omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega

/-- Adding a bounded integer perturbation leaves the rounded tag unchanged
whenever its representative avoids the exact guard bands of Construction 4.6. -/
theorem round2_unchanged_away_from_guards {q B : ℕ} [NeZero q]
    (hq : 4*B+2 < q) (z : ZMod q) (δ : ℤ) (hδ : |δ| ≤ (B : ℤ))
    (hGood : ∀ w ∈ roundingGuardBands q B, w % (q : ℤ) ≠ (z.val : ℤ)) :
    round2 (z + (δ : ZMod q)) = round2 z := by
  have hqZ : (4:ℤ)*B+2 < q := by exact_mod_cast hq
  have hqPos : 0 < q := by omega
  have hval : (z.val : ℤ) < q := by exact_mod_cast ZMod.val_lt z
  have hzmod : (z.val : ℤ) % (q : ℤ) = z.val :=
    Int.emod_eq_of_lt (by positivity) hval
  have hcastDiv : ((q/4 : ℕ) : ℤ) = (q : ℤ)/4 := by norm_cast
  have hlo : ¬ ((q : ℤ)/4-B ≤ z.val ∧ (z.val : ℤ) ≤ (q : ℤ)/4+B) := by
    intro hclose
    have hm : (z.val : ℤ) ∈ roundingGuardBands q B := by
      unfold roundingGuardBands
      exact Finset.mem_union_right _ (Finset.mem_Icc.mpr (by rw [hcastDiv]; exact hclose))
    exact hGood _ hm hzmod
  have hhi : ¬ ((q : ℤ)-(q : ℤ)/4-B ≤ z.val ∧ (z.val : ℤ) ≤ (q : ℤ)-(q : ℤ)/4+B) := by
    intro hclose
    have hm : (z.val : ℤ)-q ∈ roundingGuardBands q B := by
      unfold roundingGuardBands
      apply Finset.mem_union_left
      apply Finset.mem_Icc.mpr
      rw [hcastDiv]
      omega
    exact hGood _ hm (by rw [Int.sub_emod_right, hzmod])
  have hshift : ((z + (δ : ZMod q)).val : ℤ) = ((z.val : ℤ) + δ) % q := by
    rw [← ZMod.val_intCast ((z.val : ℤ) + δ), Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  have hround (y : ZMod q) : round2 y = true ↔ (q : ℤ) ≤ 4*(y.val : ℤ) ∧ 4*(y.val : ℤ) < 3*(q : ℤ) := by
    unfold round2
    rw [decide_eq_true_eq, round2_nat_iff q y.val hqPos (ZMod.val_lt y)]
    norm_cast
  apply Bool.eq_iff_iff.mpr
  rw [hround,hround,hshift]
  exact round_region_shift _ _ _ _ hqZ (by positivity) (by positivity) hval hδ hlo hhi

end PPSLattice
end FILE_RoundingBias

section FILE_UniformSubset
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice

/-- The acceptance probability of a Boolean test under a finite uniform law is its
accepting cardinality divided by the total cardinality. -/
theorem uniformFinset_test_probability {α : Type} (s : Finset α) (hs : s.Nonempty)
    (test : α → Bool) :
    (((PMF.uniformOfFinset s hs).map test) true).toReal =
      ((s.filter fun x => test x = true).card : ℝ) / s.card := by
  classical
  let accepted := s.filter fun x => test x = true
  rw [PMF.map_apply]
  rw [tsum_eq_sum (s := accepted)]
  · have hs' (x : α) (hx : x ∈ accepted) :
        PMF.uniformOfFinset s hs x = (s.card : ℝ≥0∞)⁻¹ := by
      rw [PMF.uniformOfFinset_apply, if_pos (Finset.mem_filter.mp hx).1]
    have hsum :
        (∑ x ∈ accepted, if true = test x then PMF.uniformOfFinset s hs x else 0) =
          ∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹ := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [if_pos (Finset.mem_filter.mp hx).2.symm, hs' x hx]
    have hrewrite : (∑ x ∈ accepted, if true = test x
          then PMF.uniformOfFinset s hs x else 0).toReal =
          (∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹).toReal := congrArg ENNReal.toReal hsum
    calc
      _ = (∑ _ ∈ accepted, (s.card : ℝ≥0∞)⁻¹).toReal := by
        convert hrewrite using 1
        congr 1
        apply Finset.sum_congr rfl
        intro x hx
        have htest := (Finset.mem_filter.mp hx).2.symm
        simp only [if_pos htest]
      _ = _ := by
        simp [accepted,Finset.sum_const,nsmul_eq_mul,ENNReal.toReal_mul,
          ENNReal.toReal_inv,div_eq_mul_inv]
  · intro x h
    split
    · rename_i htest
      have hn : x ∉ s := fun hmem => h (Finset.mem_filter.mpr ⟨hmem,htest.symm⟩)
      rw [PMF.uniformOfFinset_apply, if_neg hn]
    · rfl

/-- Restricting a uniform law to a nonempty subset changes each Boolean acceptance
probability by at most the discarded fraction. -/
theorem uniformFinset_subset_bias {α : Type} [DecidableEq α] (s t : Finset α)
    (hs : s.Nonempty) (ht : t.Nonempty) (hst : s ⊆ t) (test : α → Bool) :
    |(((PMF.uniformOfFinset s hs).map test) true).toReal -
        (((PMF.uniformOfFinset t ht).map test) true).toReal| ≤
      ((t.card : ℝ) - s.card) / t.card := by
  classical
  let sf := s.filter fun x => test x = true
  let tf := t.filter fun x => test x = true
  have hsub : sf ⊆ tf := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hst (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hdiff : tf \ sf ⊆ t \ s := by
    intro x hx
    have hh := Finset.mem_sdiff.mp hx
    have hm := Finset.mem_filter.mp hh.1
    exact Finset.mem_sdiff.mpr ⟨hm.1, fun h => hh.2 (Finset.mem_filter.mpr ⟨h,hm.2⟩)⟩
  have sf_pos : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have tf_pos : (0 : ℝ) < t.card := by exact_mod_cast Finset.card_pos.mpr ht
  have hCard : (s.card : ℝ) ≤ t.card := by exact_mod_cast Finset.card_le_card hst
  have hWidth : (sf.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hLo : (sf.card : ℝ) ≤ tf.card := by exact_mod_cast Finset.card_le_card hsub
  have hB : (tf.card : ℝ) - sf.card ≤ (t.card : ℝ) - s.card := by
    have h : ((tf \ sf).card : ℝ) ≤ (t \ s).card := by
      exact_mod_cast Finset.card_le_card hdiff
    have hNum : ((tf \ sf).card : ℝ) + sf.card = tf.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
    have hDen : ((t \ s).card : ℝ) + s.card = t.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hst
    linarith
  rw [uniformFinset_test_probability s hs test,uniformFinset_test_probability t ht test]
  change |(sf.card : ℝ) / s.card - (tf.card : ℝ) / t.card| ≤ _
  have hfirst : 0 ≤ (sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hCard)
  have hfirst_le : (sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) ≤
      (t.card : ℝ)-s.card :=
    mul_le_of_le_one_left (sub_nonneg.mpr hCard) ((div_le_one sf_pos).2 hWidth)
  have hsecond : 0 ≤ (tf.card : ℝ)-sf.card := sub_nonneg.mpr hLo
  have he :
      (sf.card : ℝ) / s.card - (tf.card : ℝ) / t.card =
        ((sf.card : ℝ) / s.card * ((t.card : ℝ)-s.card) - ((tf.card : ℝ)-sf.card)) / t.card := by
    field_simp
    ring
  rw [he,abs_div,abs_of_pos tf_pos]
  apply div_le_div_of_nonneg_right _ tf_pos.le
  rw [abs_le]
  constructor <;> linarith

end PPSLattice
end FILE_UniformSubset

section FILE_GuardedTag
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice

private noncomputable def removedTags (q B : ℕ) : Finset ℕ :=
  (roundingGuardBands q B).image fun z => (z % (q : ℤ)).toNat

private noncomputable def allowedTags (q B : ℕ) : Finset ℕ :=
  (Finset.range q) \ removedTags q B

private theorem removedTags_card_le (q B : ℕ) : (removedTags q B).card ≤ 4*B+2 := by
  classical
  unfold removedTags
  apply Finset.card_image_le.trans
  unfold roundingGuardBands
  refine le_trans (Finset.card_union_le _ _) ?_
  simp only [Int.card_Icc]
  omega

private theorem removedTags_subset {q B : ℕ} (hq : 0 < q) :
    removedTags q B ⊆ Finset.range q := by
  classical
  intro x hx
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
  apply Finset.mem_range.mpr
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have h0 := Int.emod_nonneg z hqZ.ne'
  have hq' := Int.emod_lt_of_pos z hqZ
  omega

private theorem mem_allowedTags_iff {q B x : ℕ} (hq : 0 < q) :
    x ∈ allowedTags q B ↔
      x < q ∧ ∀ z ∈ roundingGuardBands q B, z % (q : ℤ) ≠ (x : ℤ) := by
  classical
  unfold allowedTags
  rw [Finset.mem_sdiff, Finset.mem_range]
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  constructor
  · rintro ⟨hx,hmem⟩
    refine ⟨hx, ?_⟩
    intro z hz he
    apply hmem
    apply Finset.mem_image.mpr
    exact ⟨z,hz,by simp [he]⟩
  · rintro ⟨hx,hforall⟩
    refine ⟨hx, ?_⟩
    intro hmem
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hmem
    exact hforall z hz (Int.toNat_of_nonneg (Int.emod_nonneg z hqZ.ne')).symm

private theorem allowedTags_nonempty {q B : ℕ} (hq : 4*B+2 < q) :
    (allowedTags q B).Nonempty := by
  have hSubset := removedTags_subset (q := q) (B := B) (by omega)
  have hPart := Finset.card_sdiff_add_card_eq_card hSubset
  have hSize := removedTags_card_le q B
  rw [Finset.card_range] at hPart
  exact Finset.card_pos.mp (by unfold allowedTags; omega)

private theorem tgLaw_eq_uniform_allowed {q B : ℕ} (hq : 4*B+2 < q) :
    tgLaw q B = (PMF.uniformOfFinset (allowedTags q B) (allowedTags_nonempty hq)).map
      (fun x : ℕ => (x : ZMod q)) := by
  classical
  have he : (Finset.range q).filter
      (fun v : ℕ => ∀ z ∈ roundingGuardBands q B, z % (q : ℤ) ≠ (v : ℤ)) = allowedTags q B := by
    ext x
    rw [Finset.mem_filter, Finset.mem_range, mem_allowedTags_iff (by omega)]
  unfold tgLaw
  change (MinSumClust.unifOr ((Finset.range q).filter
    (fun v : ℕ => ∀ z ∈ roundingGuardBands q B, z % (q : ℤ) ≠ (v : ℤ))) 0).map _ = _
  rw [he, MinSumClust.unifOr, dif_pos (allowedTags_nonempty hq)]

/-- Every supported tag stays on its side of the rounding threshold after an
integer perturbation with absolute value at most the guard width. -/
theorem tgLaw_rounding_stable {q B : ℕ} [NeZero q] (hq : 4*B+2 < q) (z : ZMod q)
    (hz : z ∈ (tgLaw q B).support) (δ : ℤ) (hδ : |δ| ≤ (B : ℤ)) :
    round2 (z + (δ : ZMod q)) = round2 z := by
  rw [tgLaw_eq_uniform_allowed hq, PMF.support_map,
    PMF.support_uniformOfFinset (allowedTags_nonempty hq)] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨hxq,hguard⟩ := (mem_allowedTags_iff (by omega)).mp hx
  apply round2_unchanged_away_from_guards hq _ δ hδ
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hxq] using hguard

/-- Excluding the two guard bands changes the acceptance probability of any
test of a tag residue by at most the discarded proportion. -/
theorem tgLaw_uniform_event_gap {q B : ℕ} (hq : 4*B+2 < q) (test : ZMod q → Bool) :
    |(((tgLaw q B).map test) true).toReal - (((uniformZq q).map test) true).toReal| ≤
      (4*(B : ℝ)+2)/q := by
  classical
  have hRange : (Finset.range q).Nonempty := by
    exact Finset.card_pos.mp (by rw [Finset.card_range]; omega)
  have hSubset : allowedTags q B ⊆ Finset.range q := Finset.sdiff_subset
  rw [tgLaw_eq_uniform_allowed hq, uniformZq, MinSumClust.unifOr, dif_pos hRange,
    PMF.map_comp, PMF.map_comp]
  have hh := uniformFinset_subset_bias (allowedTags q B) (Finset.range q)
    (allowedTags_nonempty hq) hRange hSubset (test ∘ fun x : ℕ => (x : ZMod q))
  rw [Finset.card_range] at hh
  apply hh.trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hPart := Finset.card_sdiff_add_card_eq_card
    (removedTags_subset (q := q) (B := B) (by omega))
  rw [Finset.card_range] at hPart
  have hPartR : ((removedTags q B).card : ℝ) + (allowedTags q B).card = q := by
    rw [add_comm]
    exact_mod_cast hPart
  have hBoundR : ((removedTags q B).card : ℝ) ≤ 4*(B : ℝ)+2 := by
    exact_mod_cast removedTags_card_le q B
  linarith

end PPSLattice
end FILE_GuardedTag

section FILE_FiniteGuardedTag
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- Number of allowed representatives when the two guard intervals are non-wrapping
and disjoint. -/
def guardCount (q B : ℕ) : ℕ := q - (4*B+2)

/-- Increasing enumeration of the three contiguous intervals outside the guards. -/
def unrankGuard (q B k : ℕ) : ℕ :=
  let a := q/4
  let w := 2*B+1
  if k < a-B then k
  else if k < q-a-B-w then k+w
  else k+2*w

private def allowedGuard (q B x : ℕ) : Prop :=
  x < q ∧ ¬ (q/4-B ≤ x ∧ x ≤ q/4+B) ∧ ¬ (q-q/4-B ≤ x ∧ x ≤ q-q/4+B)

private theorem guard_order {q B : ℕ} (h : 4*B+3 < q) :
    B < q/4 ∧ q/4+B < q-q/4-B ∧ q-q/4+B < q := by omega

private theorem forbidden_iff {q B x : ℕ} (h : 4*B+3 < q) (hx : x < q) :
    (∃ z ∈ roundingGuardBands q B, z % (q : ℤ) = (x : ℤ)) ↔
      (q/4-B ≤ x ∧ x ≤ q/4+B) ∨ (q-q/4-B ≤ x ∧ x ≤ q-q/4+B) := by
  have hB := (guard_order h).1
  have hq : (0 : ℤ) < q := by omega
  have ha0 : (B : ℤ) < ((q/4 : ℕ) : ℤ) := by exact_mod_cast hB
  have ht : (q : ℤ) > ((q/4 : ℕ) : ℤ) + B := by omega
  simp only [roundingGuardBands, Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro ⟨z, hz | hz, he⟩
    · have hp : z % (q : ℤ) = z + q := by
        rw [← Int.add_emod_right z q, Int.emod_eq_of_lt (by omega) (by omega)]
      right
      omega
    · rw [Int.emod_eq_of_lt (by omega) (by omega)] at he
      left
      omega
  · rintro (⟨hlo,hhi⟩ | ⟨hlo,hhi⟩)
    · refine ⟨(x : ℤ), Or.inr ⟨by omega,by omega⟩, Int.emod_eq_of_lt (by omega) (by omega)⟩
    · refine ⟨(x : ℤ)-q, Or.inl ⟨by omega,by omega⟩, ?_⟩
      rw [Int.sub_emod_right,Int.emod_eq_of_lt (by omega) (by omega)]

private theorem unrankGuard_allowed {q B k : ℕ} (h : 4*B+3 < q) (hk : k < guardCount q B) :
    allowedGuard q B (unrankGuard q B k) := by
  obtain ⟨_,_,_⟩ := guard_order h
  unfold unrankGuard guardCount at *
  dsimp only
  split
  · unfold allowedGuard; omega
  · split <;> unfold allowedGuard <;> omega

private theorem unrankGuard_inj {q B j k : ℕ} (h : 4*B+3 < q)
    (hj : j < guardCount q B) (hk : k < guardCount q B)
    (he : unrankGuard q B j = unrankGuard q B k) : j = k := by
  obtain ⟨_,_,_⟩ := guard_order h
  by_cases h0j : j < q/4-B <;> by_cases h0k : k < q/4-B <;>
    by_cases h1j : j < q-q/4-B-(2*B+1) <;> by_cases h1k : k < q-q/4-B-(2*B+1) <;>
    simp [unrankGuard,h0j,h0k,h1j,h1k] at he <;> omega

private theorem unrankGuard_surj {q B x : ℕ} (h : 4*B+3 < q) (hx : allowedGuard q B x) :
    ∃ k : Fin (guardCount q B), unrankGuard q B k.val = x := by
  obtain ⟨_,_,_⟩ := guard_order h
  unfold allowedGuard at hx
  by_cases h0 : x < q/4-B
  · refine ⟨⟨x,?_⟩,?_⟩
    · unfold guardCount; omega
    · simp [unrankGuard,h0]
  · by_cases h1 : x < q-q/4-B
    · let k := x - (2*B+1)
      have hk0 : ¬ k < q/4-B := by dsimp [k]; omega
      have hk1 : k < q-q/4-B-(2*B+1) := by dsimp [k]; omega
      refine ⟨⟨k,?_⟩,?_⟩
      · unfold guardCount; dsimp [k]; omega
      · simp [unrankGuard,hk0,hk1]; dsimp [k]; omega
    · let k := x - 2*(2*B+1)
      have hk0 : ¬ k < q/4-B := by dsimp [k]; omega
      have hk1 : ¬ k < q-q/4-B-(2*B+1) := by dsimp [k]; omega
      refine ⟨⟨k,?_⟩,?_⟩
      · unfold guardCount; dsimp [k]; omega
      · simp [unrankGuard,hk0,hk1]; dsimp [k]; omega

private noncomputable def guardSet (q B : ℕ) : Finset ℕ :=
  (Finset.range q).filter fun v => ∀ z ∈ roundingGuardBands q B, z % (q : ℤ) ≠ (v : ℤ)

private theorem mem_guardSet_iff {q B x : ℕ} (h : 4*B+3 < q) :
    x ∈ guardSet q B ↔ allowedGuard q B x := by
  classical
  unfold guardSet allowedGuard
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hx,hg⟩
    refine ⟨hx,?_,?_⟩ <;> intro bad
    · obtain ⟨z,hz,hz'⟩ := (forbidden_iff h hx).mpr (Or.inl bad)
      exact hg z hz hz'
    · obtain ⟨z,hz,hz'⟩ := (forbidden_iff h hx).mpr (Or.inr bad)
      exact hg z hz hz'
  · rintro ⟨hx,h0,h1⟩
    refine ⟨hx,?_⟩
    intro z hz he
    exact ((forbidden_iff h hx).mp ⟨z,hz,he⟩).elim h0 h1

private noncomputable def guardEquiv (q B : ℕ) (h : 4*B+3 < q) :
    Fin (guardCount q B) ≃ ↥(guardSet q B) := by
  let f (i : Fin (guardCount q B)) : ↥(guardSet q B) :=
    ⟨unrankGuard q B i.val, (mem_guardSet_iff h).2 (unrankGuard_allowed h i.isLt)⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j he
    apply Fin.ext
    exact unrankGuard_inj h i.isLt j.isLt (congrArg Subtype.val he)
  · intro y
    obtain ⟨i,hi⟩ := unrankGuard_surj h ((mem_guardSet_iff h).1 y.property)
    exact ⟨i,Subtype.ext hi⟩

private theorem uniform_subtype {s : Finset ℕ} (hs : s.Nonempty) [Nonempty ↥s] :
    (PMF.uniformOfFintype ↥s).map Subtype.val = PMF.uniformOfFinset s hs := by
  classical
  ext x
  rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFinset_apply]
  by_cases hx : x ∈ s
  · rw [Finset.sum_eq_single ⟨x,hx⟩]
    · simp [hx]
    · intro j _ hj
      have hn : x ≠ j.val := fun he => hj (Subtype.ext he.symm)
      simp [hn]
    · simp
  · simp only [hx, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    have hn : x ≠ j.val := fun he => hx (he ▸ j.property)
    simp [hn]

/-- The three-interval unranking gives precisely the original guard-band distribution. -/
theorem tgLaw_eq_unrankGuard {q B : ℕ} (h : 4*B+3 < q)
    [NeZero (guardCount q B)] :
    tgLaw q B = (PMF.uniformOfFintype (Fin (guardCount q B))).map
      (fun j => (unrankGuard q B j.val : ZMod q)) := by
  let e := guardEquiv q B h
  let hs : (guardSet q B).Nonempty := ⟨_, (e ⟨0,Nat.pos_of_ne_zero (NeZero.ne _)⟩).property⟩
  letI : Nonempty ↥(guardSet q B) := ⟨e ⟨0,Nat.pos_of_ne_zero (NeZero.ne _)⟩⟩
  unfold tgLaw
  change (MinSumClust.unifOr (guardSet q B) 0).map _ = _
  rw [MinSumClust.unifOr, dif_pos hs, ← uniform_subtype hs, ← map_uniform_equiv e, PMF.map_comp, PMF.map_comp]
  rfl

private def tagCode (a : ℕ × ℕ × ℕ) : Str :=
  BeyondDS.tup [encNat a.1,encBin a.2.1,encBin a.2.2]

private def tagIndex (a : ℕ × ℕ × ℕ) : ℕ × ℕ := (a.1,guardCount a.2.1 a.2.2)

private def emitTag (q B k : ℕ) : ℕ :=
  if 4*B+3 < q then unrankGuard q B k else 0

/-- The implemented guarded tag chooses a rank modulo the count of admissible residues and
unranks it by arithmetic on the two guard intervals. -/
noncomputable def finiteGuardTag (q B lam : ℕ) : PMF (ZMod q) :=
  (AvgPHETH.uniformDist (Nat.clog 2 (guardCount q B)+lam)).map
    (fun w => ((emitTag q B (decBin w % guardCount q B) : ℕ) : ZMod q))

private def preprocessTag (w : Str) : Str :=
  let f := BeyondDS.untup w
  let q := decBin (f.getD 1 [])
  let B := decBin (f.getD 2 [])
  BeyondDS.tup [f.getD 0 [],encBin (guardCount q B)]

@[fun_prop] private theorem guardCount_poly : Poly (fun x : ℕ × ℕ => guardCount x.1 x.2) := by
  unfold guardCount
  fun_prop

@[fun_prop] private theorem unrankGuard_poly : Poly (fun x : ℕ × ℕ × ℕ => unrankGuard x.1 x.2.1 x.2.2) := by
  unfold unrankGuard
  dsimp only
  fun_prop

@[fun_prop] private theorem emitTag_poly : Poly (fun x : ℕ × ℕ × ℕ => emitTag x.1 x.2.1 x.2.2) := by
  unfold emitTag
  fun_prop

@[fun_prop] private theorem encBin_poly : Poly encBin := ⟨PolyProgram.natAsList⟩

private theorem preprocessTag_poly : PolyTimeComputable preprocessTag := by
  apply stock_of_listPoly
  unfold preprocessTag
  dsimp only
  fun_prop

private def serializeTag (p : Str × Str) : Str :=
  let f := BeyondDS.untup p.1
  encBin (emitTag (decBin (f.getD 1 [])) (decBin (f.getD 2 [])) (decBin p.2))

private theorem serializeTag_poly : Poly serializeTag := by
  unfold serializeTag
  dsimp only
  fun_prop

private theorem tag_law_code (q B k : ℕ) (h : 4*B+3 < q)
    (hk : k < guardCount q B) : (emitTag q B k : ZMod q).val = emitTag q B k := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  simpa [emitTag,h] using (unrankGuard_allowed h hk).1

/-- A guarded tag is directly sampled in the mission's binary residue encoding by one exact
PPT sampler for all inputs. -/
theorem pptSampler_finiteGuardTag :
    PPTSampler tagCode (fun a => (finiteGuardTag a.2.1 a.2.2 a.1).map fun z => encBin z.val) := by
  have hd : PolyTimeOn tagCode (sampleCode ∘ tagIndex) := by
    refine ⟨preprocessTag,preprocessTag_poly,?_⟩
    rintro ⟨lam,q,B⟩
    simp [preprocessTag, tagCode, sampleCode, tagIndex, Function.comp_def]
  obtain ⟨M,p,hM,hLaw⟩ := pptSampler_modulo
  have hs : PPTSampler (sampleCode ∘ tagIndex) (sampleLaw ∘ tagIndex) :=
    ⟨M,p,hM,fun a => hLaw (tagIndex a)⟩
  have hh := pptSampler_map_code serializeTag serializeTag_poly (pptSampler_recode _ _ _ hd hs)
  convert hh using 1
  funext (a : ℕ × ℕ × ℕ)
  rcases a with ⟨lam,q,B⟩
  simp only [finiteGuardTag, sampleLaw, Function.comp_apply, tagIndex, PMF.map_comp, Function.comp_def]
  apply congrArg (fun f => (AvgPHETH.uniformDist (Nat.clog 2 (guardCount q B)+lam)).map f)
  funext coin
  simp only [serializeTag, tagCode, BeyondDS.untup_tup_checked, List.getD_cons_zero, List.getD_cons_succ,
    decBin_encBin_checked]
  by_cases h : 4*B+3 < q
  · rw [tag_law_code _ _ _ h (Nat.mod_lt _ (by unfold guardCount; omega))]
  · simp [emitTag,h]

/-- Every finite-coin tag is also a possible output of the published tag sampler. -/
theorem finiteGuardTag_support {q B lam : ℕ} (h : 4*B+3 < q) :
    (finiteGuardTag q B lam).support ⊆ (tgLaw q B).support := by
  letI : NeZero (guardCount q B) := ⟨by unfold guardCount; omega⟩
  intro z hz
  rw [tgLaw_eq_unrankGuard h]
  obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
  let j : Fin (guardCount q B) := ⟨decBin w % guardCount q B,Nat.mod_lt _ (by unfold guardCount; omega)⟩
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨j,PMF.mem_support_uniformOfFintype j,by simp [emitTag,h,j]⟩

private theorem map_test_event {α : Type} (p : PMF α) (S : Set α) [DecidablePred (· ∈ S)] :
    (p.map (fun a => decide (a ∈ S))) true = p.toOuterMeasure S := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext x
  simp

/-- No discarded guard is introduced, and the event error comes only from the final
dyadic-to-uniform modulo reduction. -/
theorem finiteGuardTag_approx {q B lam : ℕ} (h : 4*B+3 < q) :
    EventApprox (finiteGuardTag q B lam) (tgLaw q B) (ENNReal.ofReal (1/(2^lam : ℕ))) := by
  classical
  let m := guardCount q B
  letI : NeZero m := ⟨by dsimp [m,guardCount]; omega⟩
  let extractRank (w : Str) : Fin m := ⟨decBin w % m,Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩
  let p := (AvgPHETH.uniformDist (Nat.clog 2 m+lam)).map extractRank
  let g (j : Fin m) : ZMod q := (unrankGuard q B j.val : ZMod q)
  have hs : EventApprox p (PMF.uniformOfFintype (Fin m)) (ENNReal.ofReal (1/(2^lam : ℕ))) := by
    apply EventApprox.ofReal_error (by positivity)
    intro S
    rw [← map_test_event p S, ← map_test_event (PMF.uniformOfFintype (Fin m)) S]
    dsimp only [p]
    rw [PMF.map_comp]
    exact pmf_acceptance_coins_modulo_le m lam (fun a => decide (a ∈ S))
  have hp : finiteGuardTag q B lam = p.map g := by
    simp only [finiteGuardTag, p, PMF.map_comp]
    apply congrArg (fun f => (AvgPHETH.uniformDist (Nat.clog 2 m+lam)).map f)
    funext w
    simp [emitTag,h,g,extractRank,m, Function.comp_def]
  rw [hp, tgLaw_eq_unrankGuard h]
  exact hs.map g

end PPSLattice.FiniteCoins
end FILE_FiniteGuardedTag

section FILE_FiniteSmudging
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- The exact integer radius used by the Construction 4.6 smudging draw. -/
def smudgeRadius (m chi : ℕ) : ℕ := (m*chi^2).sqrt

theorem smudgeRadius_eq_floor (m chi : ℕ) :
    smudgeRadius m chi = ⌊Real.sqrt m * (chi : ℝ)⌋₊ := by
  have hEq : Real.sqrt m * (chi : ℝ) = Real.sqrt ((m*chi^2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  rw [hEq]
  symm
  apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).2
  constructor
  · apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast Nat.sqrt_le' (m*chi^2)
  · apply (Real.sqrt_lt (by positivity) (by positivity)).2
    exact_mod_cast (Nat.sqrt_lt'.1 (Nat.lt_succ_self ((m*chi^2).sqrt)))

@[fun_prop] theorem smudgeRadius_poly : Poly (fun a : ℕ × ℕ => smudgeRadius a.1 a.2) := by
  have h : Poly Nat.sqrt := poly_nat_sqrt
  unfold smudgeRadius
  simp only [pow_two]
  fun_prop

private def intervalCode (a : ℕ × ℕ × ℕ) : Str :=
  BeyondDS.tup [encNat a.1, encBin a.2.1, encBin a.2.2]

private def offsetIndex (a : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  (a.1,2*smudgeRadius a.2.1 a.2.2+1)

/-- The exact finite fair-coin approximation to the paper's uniform signed smudging draw. -/
noncomputable def finiteSmudging (m chi lam : ℕ) : PMF ℤ :=
  let R := smudgeRadius m chi
  let d := 2*R+1
  (AvgPHETH.uniformDist (Nat.clog 2 d + lam)).map
    (fun w => ((decBin w % d : ℕ) : ℤ) - (R : ℤ))

/-- A leading sign bit followed by the usual binary absolute value. -/
def signedBits (z : ℤ) : Str := Signed.sign z :: encBin z.natAbs

@[fun_prop] private theorem poly_signedBits : Poly signedBits := by
  have hsign : Poly Signed.sign := ⟨PolyProgram.intSign⟩
  have habs : Poly Int.natAbs := ⟨PolyProgram.intAbs⟩
  have hbin : Poly encBin := ⟨PolyProgram.natAsList⟩
  unfold signedBits
  fun_prop

@[fun_prop] private theorem poly_intOfNat : Poly (fun n : ℕ => (n : ℤ)) := ⟨PolyProgram.intOfNat⟩
@[fun_prop] private theorem poly_intSub : Poly (fun p : ℤ × ℤ => p.1-p.2) := ⟨PolyProgram.intSub⟩

private def smudgingPreprocess (w : Str) : Str :=
  let f := BeyondDS.untup w
  let R := smudgeRadius (decBin (f.getD 1 [])) (decBin (f.getD 2 []))
  BeyondDS.tup [f.getD 0 [],encBin (2*R+1)]

private theorem smudgingPreprocess_poly : PolyTimeComputable smudgingPreprocess := by
  have hbin : Poly encBin := ⟨PolyProgram.natAsList⟩
  apply stock_of_listPoly
  unfold smudgingPreprocess
  dsimp only
  fun_prop

private def smudgingSerialize (p : Str × Str) : Str :=
  let f := BeyondDS.untup p.1
  let R := smudgeRadius (decBin (f.getD 1 [])) (decBin (f.getD 2 []))
  signedBits ((decBin p.2 : ℤ)-(R : ℤ))

private theorem smudgingSerialize_poly : Poly smudgingSerialize := by
  unfold smudgingSerialize
  dsimp only
  fun_prop

/-- Exact finite-coin generation of the signed smudging samples, in polynomial time in the
security parameter and binary descriptions of the matrix dimension and smudging scale. -/
theorem pptSampler_finiteSmudging :
    PPTSampler intervalCode (fun a => (finiteSmudging a.2.1 a.2.2 a.1).map signedBits) := by
  have hd : PolyTimeOn intervalCode (sampleCode ∘ offsetIndex) := by
    refine ⟨smudgingPreprocess,smudgingPreprocess_poly,?_⟩
    rintro ⟨lam,m,chi⟩
    simp [smudgingPreprocess, intervalCode, sampleCode, offsetIndex]
  obtain ⟨M,p,hM,hLaw⟩ := pptSampler_modulo
  have hs : PPTSampler (sampleCode ∘ offsetIndex) (sampleLaw ∘ offsetIndex) :=
    ⟨M,p,hM,fun a => hLaw (offsetIndex a)⟩
  have hh := pptSampler_map_code smudgingSerialize smudgingSerialize_poly (pptSampler_recode _ _ _ hd hs)
  convert hh using 1
  funext (a : ℕ × ℕ × ℕ)
  rcases a with ⟨lam,m,chi⟩
  simp only [finiteSmudging,sampleLaw,Function.comp_apply,offsetIndex,PMF.map_comp,Function.comp_def]
  apply congrArg (fun f => (AvgPHETH.uniformDist (Nat.clog 2 (2*smudgeRadius m chi+1)+lam)).map f)
  funext coin
  simp [smudgingSerialize,intervalCode]

/-- Every implemented smudging draw stays inside the original closed integer interval. -/
theorem finiteSmudging_abs_le {m chi lam : ℕ} {z : ℤ} (h : z ∈ (finiteSmudging m chi lam).support) :
    |z| ≤ (smudgeRadius m chi : ℤ) := by
  obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  have h := Nat.mod_lt (decBin w) (by omega : 0 < 2*smudgeRadius m chi+1)
  rw [abs_le]
  omega

private noncomputable def offsetEquiv (R : ℕ) : Fin (2*R+1) ≃ ↥(Finset.Icc (-(R : ℤ)) (R : ℤ)) where
  toFun a := ⟨(a.val : ℤ)-R,Finset.mem_Icc.mpr (by have := a.isLt; omega)⟩
  invFun b := ⟨(b.val+R).toNat, by have := Finset.mem_Icc.mp b.property; omega⟩
  left_inv a := Fin.ext (by simp)
  right_inv b := Subtype.ext (by
    change (((b.val+R).toNat : ℕ) : ℤ)-R = b.val
    have := Finset.mem_Icc.mp b.property
    rw [Int.toNat_of_nonneg (by omega)]
    omega)

private theorem unifInt_eq_offset (R : ℕ) :
    unifInt R = (PMF.uniformOfFintype (Fin (2*R+1))).map (fun j => (j.val : ℤ)-R) := by
  classical
  let s := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let hs : s.Nonempty := ⟨0,Finset.mem_Icc.2 (by omega)⟩
  let e := offsetEquiv R
  let : Nonempty ↥s := ⟨e ⟨0,by omega⟩⟩
  have hsub : (PMF.uniformOfFintype ↥s).map Subtype.val = PMF.uniformOfFinset s hs := by
    ext x
    rw [PMF.map_apply, tsum_fintype, PMF.uniformOfFinset_apply]
    by_cases hx : x ∈ s
    · rw [Finset.sum_eq_single ⟨x,hx⟩]
      · simp [hx]
      · intro j _ hj
        have hn : x ≠ j.val := fun he => hj (Subtype.ext he.symm)
        simp [hn]
      · simp
    · simp only [hx, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro j _
      have hn : x ≠ j.val := fun he => hx (he ▸ j.property)
      simp [hn]
  unfold unifInt
  change MinSumClust.unifOr s 0 = _
  rw [MinSumClust.unifOr,dif_pos hs,← hsub,← map_uniform_equiv e,PMF.map_comp]
  rfl

/-- Every Boolean test of a finite smudging draw approximates the exact paper law within 2^-λ. -/
theorem finiteSmudging_test_error (m chi lam : ℕ) (test : ℤ → Bool) :
    |(((finiteSmudging m chi lam).map test) true).toReal -
      (((unifInt ⌊Real.sqrt m * (chi : ℝ)⌋₊).map test) true).toReal| ≤ (1 : ℝ)/(2^lam : ℕ) := by
  rw [← smudgeRadius_eq_floor,unifInt_eq_offset,finiteSmudging,PMF.map_comp,PMF.map_comp]
  let R := smudgeRadius m chi
  let : NeZero (2*R+1) := ⟨by omega⟩
  exact pmf_acceptance_coins_modulo_le (2*R+1) lam (fun a => test ((a.val : ℤ)-R))

end PPSLattice.FiniteCoins
end FILE_FiniteSmudging

section FILE_FiniteGaussianSampler
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

abbrev GaussianRequest := ℕ × ℕ × ℕ × ℕ

/-- Gaussian width in binary, with unary cutoff, precision, and number of ticket bits. -/
def gaussianRequestCode (a : GaussianRequest) : Str :=
  BeyondDS.tup [encBin a.1,encNat a.2.1,encNat a.2.2.1,encNat a.2.2.2]

/-- Finite Gaussian approximation backed by the dyadic weighted cumulative distribution. -/
noncomputable def finiteGaussian (σ T r b : ℕ) : PMF ℤ :=
  (AvgPHETH.uniformDist b).map (fun w => (scalarGaussianOffset σ T r (Word.value w) : ℤ) - (T : ℤ))

private theorem gaussianClockLength_poly :
    PolyTimeOn gaussianRequestCode (fun a => encNat a.2.2.2) := by
  let f : Str → Str := fun w => (BeyondDS.untup w).getD 3 []
  refine ⟨f,?_,?_⟩
  · apply stock_of_listPoly
    unfold f
    fun_prop
  · intro a; simp [f,gaussianRequestCode]

private def gaussianPost (x : Str × Str) : Str :=
  let a := BeyondDS.untup x.1
  let σ := decBin (a.getD 0 [])
  let tc := a.getD 1 []
  let rc := a.getD 2 []
  let T := (tc.take (BeyondDS.decNat tc)).length
  let r := (rc.take (BeyondDS.decNat rc)).length
  signedBits ((scalarGaussianOffset σ T r (Word.value x.2) : ℤ) - (T : ℤ))

private theorem gaussianPost_poly : Poly gaussianPost := by
  have hSigned : Poly signedBits := by
    have hs : Poly Signed.sign := ⟨PolyProgram.intSign⟩
    have ha : Poly Int.natAbs := ⟨PolyProgram.intAbs⟩
    have hb : Poly encBin := ⟨PolyProgram.natAsList⟩
    unfold signedBits
    fun_prop
  have hCast : Poly (fun n : ℕ => (n : ℤ)) := ⟨PolyProgram.intOfNat⟩
  have hSub : Poly (fun x : ℤ × ℤ => x.1-x.2) := ⟨PolyProgram.intSub⟩
  have hOffset {α : Type} [Coding α] {sig : α → ℕ} {T r coin : α → Str}
      (hs : Poly sig) (hT : Poly T) (hr : Poly r) (hc : Poly coin) :
      Poly (fun x => scalarGaussianOffset (sig x) (T x).length (r x).length (Word.value (coin x))) :=
    Poly.comp scalarGaussianOffset_clock_poly (Poly.pair (Poly.pair hs (Poly.pair hT hr)) hc)
  unfold gaussianPost
  dsimp only
  have hp : Poly (fun p : Str × Str => scalarGaussianOffset (decBin ((BeyondDS.untup p.1).getD 0 []))
    (((BeyondDS.untup p.1).getD 1 []).take (BeyondDS.decNat ((BeyondDS.untup p.1).getD 1 []))).length
    (((BeyondDS.untup p.1).getD 2 []).take (BeyondDS.decNat ((BeyondDS.untup p.1).getD 2 []))).length
    (Word.value p.2)) := by
    apply hOffset <;> fun_prop
  fun_prop

/-- The finite Gaussian approximation is an exact single-tape polynomial-time sampler
in the same signed binary encoding used by the smudging and field-vector samplers. -/
theorem pptSampler_finiteGaussian :
    PPTSampler gaussianRequestCode (fun a => (finiteGaussian a.1 a.2.1 a.2.2.1 a.2.2.2).map signedBits) := by
  have ht := pptSampler_uniform_of_unary _ _ gaussianClockLength_poly
  have hm := pptSampler_map_code gaussianPost gaussianPost_poly ht
  convert hm using 1
  funext a
  simp only [finiteGaussian,PMF.map_comp,Function.comp_def]
  apply congrArg (fun f => (AvgPHETH.uniformDist a.2.2.2).map f)
  funext w
  have len (k : ℕ) : ((encNat k).take k).length = k := by simp [encNat]
  simp only [gaussianPost,gaussianRequestCode,BeyondDS.untup_tup_checked,List.getD_cons_zero,
    List.getD_cons_succ,decBin_encBin_checked,BeyondDS.decNat_encNat_checked,len]

/-- Every drawn integer lies in the configured deterministic support, which suffices for
the checked guarded decryption theorem. -/
theorem finiteGaussian_abs_le {σ T r b : ℕ} {z : ℤ} (h : z ∈ (finiteGaussian σ T r b).support) :
    |z| ≤ (T : ℤ) := by
  obtain ⟨w,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rw [Int.abs_eq_natAbs]
  exact_mod_cast scalarGaussianOffset_short σ T r (Word.value w)

end PPSLattice.FiniteCoins
end FILE_FiniteGaussianSampler

section FILE_ActualApproxScalar
open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- One inverse power of two of additive error, in the event-probability codomain. -/
noncomputable def coinError (lam : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1/(2:ℝ)^lam)

theorem EventApprox.weaken_here {α : Type} {p q : PMF α} {a b : ℝ≥0∞}
    (h : EventApprox p q a) (hε : a ≤ b) : EventApprox p q b :=
  fun S => ⟨(h S).1.trans (add_le_add_right hε _),(h S).2.trans (add_le_add_right hε _)⟩

private theorem boolEventMap {α : Type} (p : PMF α) (S : Set α) [DecidablePred (· ∈ S)] :
    (p.map (fun a => decide (a ∈ S))) true = p.toOuterMeasure S := by
  rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
  congr 1
  ext a
  simp

theorem unifOr_range_eq_finMap (d : ℕ) [NeZero d] :
    MinSumClust.unifOr (Finset.range d) 0 =
      (PMF.uniformOfFintype (Fin d)).map Fin.val := by
  classical
  have hd : (Finset.range d).Nonempty := ⟨0,Finset.mem_range.mpr (NeZero.pos d)⟩
  rw [MinSumClust.unifOr,dif_pos hd]
  ext x
  rw [PMF.uniformOfFinset_apply,PMF.map_apply,tsum_fintype]
  by_cases hx : x < d
  · rw [Finset.sum_eq_single (⟨x,hx⟩ : Fin d)]
    · simp [hx,PMF.uniformOfFintype_apply]
    · intro a _ hne
      have hne' : x ≠ a.val := fun e => hne (Fin.ext e.symm)
      simp [hne']
    · simp
  · simp only [Finset.mem_range,hx,if_false]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have he : x ≠ r.val := fun he => hx (he ▸ r.isLt)
    simp [he]

theorem finiteNatural_approx_raw (d lam : ℕ) [NeZero d] :
    EventApprox ((AvgPHETH.uniformDist (Nat.clog 2 d+lam)).map (fun w => decBin w%d))
      (MinSumClust.unifOr (Finset.range d) 0) (coinError lam) := by
  classical
  unfold coinError
  rw [unifOr_range_eq_finMap]
  apply EventApprox.ofReal_error (by positivity)
  intro S
  rw [← boolEventMap _ S,← boolEventMap _ S,PMF.map_comp,PMF.map_comp]
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Function.comp_def,Fin.val_mk]
    using pmf_acceptance_coins_modulo_le d lam (fun a => decide (a.val ∈ S))

theorem finiteSmudging_approx (m chi lam : ℕ) :
    EventApprox (finiteSmudging m chi lam) (unifInt ⌊Real.sqrt m * (chi : ℝ)⌋₊) (coinError lam) := by
  classical
  unfold coinError
  apply EventApprox.ofReal_error (by positivity)
  intro S
  rw [← boolEventMap _ S,← boolEventMap _ S]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    finiteSmudging_test_error m chi lam (fun z => decide (z ∈ S))

private theorem exponential_room (T lam : ℕ) :
    (2*T+1 : ℝ) * 2^lam ≤ 2^(4*(lam+T+1)) := by
  have h01 : 2*T+1 ≤ 2^(T+2) := by
    rw [show T+2 = (T+1)+1 by omega,pow_succ]
    have hh : T+1 ≤ 2^(T+1) := Nat.lt_two_pow_self.le
    omega
  have h02 : (2^lam : ℕ)*(2*T+1) ≤ 2^(4*(lam+T+1)) := by
    calc
      _ ≤ 2^lam*2^(T+2) := Nat.mul_le_mul_left _ h01
      _ = 2^(lam+(T+2)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have h : (2^lam : ℝ)*(2*T+1) ≤ 2^(4*(lam+T+1)) := by exact_mod_cast h02
  simpa only [mul_comm] using h

theorem gaussianDyadicError_le (σ T lam : ℕ) (hT : lam ≤ T) :
    let r := 4*(lam+T+1)
    ((gaussianWeights σ T r).sum : ℝ)/(2 : ℝ)^(2*r+lam) +
      4*(2*(T : ℝ)+1)*((2 : ℝ)⁻¹)^r + 4*((2 : ℝ)⁻¹)^T ≤ 9*(1/(2:ℝ)^lam) := by
  let r := 4*(lam+T+1)
  have hRoom : (2*T+1 : ℝ)*2^lam ≤ 2^r := exponential_room T lam
  have hRoom' : (2*T+1 : ℝ)/(2:ℝ)^r ≤ 1/(2:ℝ)^lam := by
    exact (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)^r)
      (by positivity : 0 < (2:ℝ)^lam)).mpr (by simpa using hRoom)
  have hS : ((gaussianWeights σ T r).sum : ℝ) ≤ (2*T+1)*(2:ℝ)^r := by
    exact_mod_cast gaussianWeights_sum_le σ T r
  have hS' : ((gaussianWeights σ T r).sum : ℝ)/(2:ℝ)^(2*r+lam) ≤ 1/(2:ℝ)^lam := by
    apply (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)^(2*r+lam))
      (by positivity : 0 < (2:ℝ)^lam)).mpr
    simp only [one_mul,pow_add,show 2*r = r+r by omega]
    calc
      _ ≤ ((2*T+1)*(2:ℝ)^r)*(2:ℝ)^lam := mul_le_mul_of_nonneg_right hS (by positivity)
      _ = (2:ℝ)^r * ((2*T+1)*(2:ℝ)^lam) := by ac_rfl
      _ ≤ (2:ℝ)^r*(2:ℝ)^r := mul_le_mul_of_nonneg_left hRoom (by positivity)
      _ ≤ (2:ℝ)^r*(2:ℝ)^r*(2:ℝ)^lam := le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hP : (2:ℝ)^lam ≤ (2:ℝ)^T := pow_le_pow_right₀ (by norm_num) hT
  have hTail : 1/(2:ℝ)^T ≤ 1/(2:ℝ)^lam :=
    one_div_le_one_div_of_le (by positivity) hP
  change ((gaussianWeights σ T r).sum : ℝ)/(2:ℝ)^(2*r+lam) + _ + _ ≤ _
  rw [inv_pow,inv_pow,← one_div,← one_div]
  have hScaled :
      4*(2*(T : ℝ)+1) * (1/(2:ℝ)^r) ≤ 4*(1/(2:ℝ)^lam) := by
    simpa only [div_eq_mul_inv,one_mul,mul_assoc] using
      mul_le_mul_of_nonneg_left hRoom' (by norm_num : (0:ℝ) ≤ 4)
  linarith

theorem finiteGaussian_approx (σ T lam : ℕ) (hσ : 1 ≤ σ) (hT : 2*σ^2 ≤ T) (hLam : lam ≤ T) :
    let r := 4*(lam+T+1)
    EventApprox (finiteGaussian σ T r (2*r+lam)) (dGauss (σ:ℝ)) (9*coinError lam) := by
  let r := 4*(lam+T+1)
  have e := EventApprox.ofReal_error (by positivity) (scalarGaussianOffset_uniformDist_error σ T r (2*r+lam) hσ hT)
  apply EventApprox.weaken_here e
  unfold coinError
  have hN : ENNReal.ofReal (9:ℝ) = 9 := by norm_num
  rw [← hN,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9)]
  exact ENNReal.ofReal_le_ofReal (gaussianDyadicError_le σ T lam hLam)

end PPSLattice.FiniteCoins
end FILE_ActualApproxScalar

section FILE_Hybrid56FiniteRaw
set_option autoImplicit false
set_option maxHeartbeats 2200000

open QAlgorithms.Complexity
open scoped ENNReal BigOperators

namespace PPSLattice

/-- Deterministic raw Figure 1 assembly used by the adaptive LWE key sampler
after sampling one tag, smudging and padding vector. -/
def hybrid56AffineRaw (P : Params) (H : HomEval)
    (lam N istar : ℕ) (crs : Str) (S : Finset ℕ) (latent : HalfProjection P lam N)
    (mu : Str) (tg et : Fin lam → ZMod (P.q lam N))
    (r : Fin (Nat.clog 2 N * P.m lam N + P.n lam N * lam + lam) → ℕ) : Str :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N*m
  let A := decMat q n a crs
  let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
  let Pm := latent.1
  let c := latent.2.1
  let u := latent.2.2
  let d : Fin lam → ZMod q := fun j =>
    (∑ k : Fin a, c k * (HS * gadgetInv q n m Pm) k j) + et j + tg j - u j
  let h := List.ofFn fun j : Fin lam => xor (round2 (tg j)) (mu.getD j.val false)
  encElems q lam 0 (List.ofFn r)
    (List.ofFn c ++ List.ofFn (fun t : Fin (n*lam) =>
      Pm (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) ++ List.ofFn d) ++ h

/-- Finite fair-coin replacement for the three random vectors drawn in each
raw adaptive LWE response. The shared LWE sample itself is untouched. -/
noncomputable def hybrid56FiniteRaw (P : Params) (H : HomEval) (payload : Bool)
    (lam N istar : ℕ) (crs muA : Str) (latent : HalfProjection P lam N)
    (S : Finset ℕ) : PMF Str :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N*m
  let R := 2^(Nat.clog 2 q+lam)/q
  (if payload then PMF.pure muA else AvgPHETH.uniformDist lam).bind fun mu =>
    (iidVec (FiniteCoins.finiteGuardTag q (P.B lam N) lam) lam).bind fun tg =>
      (iidVec ((FiniteCoins.finiteSmudging m (P.chit lam N) lam).map
        fun z : ℤ => (z : ZMod q)) lam).bind fun et =>
        (iidVec (((AvgPHETH.uniformDist (Nat.clog 2 R+lam)).map (fun w => decBin w%R))) (a+n*lam+lam)).map
          (fun r => hybrid56AffineRaw P H lam N istar crs S latent mu tg et r)

/-- Conditional on the exact LWE challenge, finite tags, smudging and padding
approximate the raw ideal response simultaneously in every event. -/
theorem hybrid56FiniteRaw_approx (P : Params) (H : HomEval) (payload : Bool)
    (lam N istar : ℕ) (crs muA : Str) (latent : HalfProjection P lam N) (S : Finset ℕ)
    (hGuard : 4*P.B lam N+3 < P.q lam N) :
    let a := Nat.clog 2 N * P.m lam N
    let n := P.n lam N
    EventApprox (hybrid56FiniteRaw P H payload lam N istar crs muA latent S)
      (ppsLWEProjectionRaw P H payload lam N istar crs muA latent S)
      (((a+n*lam+3*lam : ℕ) : ℝ≥0∞)*FiniteCoins.coinError lam) := by
  dsimp only
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N*m
  let R := 2^(Nat.clog 2 q+lam)/q
  have hq : 0 < q := by dsimp [q]; omega
  let : NeZero q := ⟨hq.ne'⟩
  have hR : 0 < R := Nat.div_pos
    ((Nat.le_pow_clog (by decide : 1 < 2) q).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _))) hq
  let : NeZero R := ⟨hR.ne'⟩
  have hTag : EventApprox (FiniteCoins.finiteGuardTag q (P.B lam N) lam) (tgLaw q (P.B lam N))
      (FiniteCoins.coinError lam) := by
    simpa [FiniteCoins.coinError] using (FiniteCoins.finiteGuardTag_approx (q:=q) (B:=P.B lam N) (lam:=lam) hGuard)
  have hSmudge := ((FiniteCoins.finiteSmudging_approx m (P.chit lam N) lam).map
    (fun z : ℤ => (z : ZMod q))).iidVec_bound lam
  have hPad := (FiniteCoins.finiteNatural_approx_raw R lam).iidVec_bound (a+n*lam+lam)
  have hLoss : (lam : ℝ≥0∞)*FiniteCoins.coinError lam+
      ((lam : ℝ≥0∞)*FiniteCoins.coinError lam+((a+n*lam+lam:ℕ):ℝ≥0∞)*FiniteCoins.coinError lam) =
      (((a+n*lam+3*lam:ℕ):ℝ≥0∞)*FiniteCoins.coinError lam) := by push_cast; ring
  change EventApprox _ _ (((a+n*lam+3*lam:ℕ):ℝ≥0∞)*FiniteCoins.coinError lam)
  rw [← hLoss]
  apply EventApprox.bind_kernel
  intro mu
  exact (hTag.iidVec_bound lam).bind (fun tg => hSmudge.bind
    (fun et => hPad.map (fun r => hybrid56AffineRaw P H lam N istar crs S latent mu tg et r)))

end PPSLattice
end FILE_Hybrid56FiniteRaw

section FILE_ConstructionSkEncTail
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

abbrev SkEncInput := ℕ × ℕ × Str × Str × ℕ × Str

/-- The same input code as the mission's efficient skEnc requirement. -/
def skEncInputCode (x : SkEncInput) : Str :=
  BeyondDS.tup [encNat x.1,encBin x.2.1,x.2.2.1,x.2.2.2.1,encBin x.2.2.2.2.1,x.2.2.2.2.2]

private def garbleState (f : Str → Str) (w : Str) : Str :=
  let fields := BeyondDS.untup w
  let args := BeyondDS.untup (fields.getD 0 [])
  let msk := BeyondDS.untup (args.getD 3 [])
  BeyondDS.tup [msk.getD 1 [],f (fields.getD 1 [])]

private theorem garbleState_poly (f : Str → Str) (hf : PolyTimeComputable f) :
    PolyTimeComputable (garbleState f) := by
  have hf' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hf
  apply stock_of_listPoly
  unfold garbleState
  dsimp only
  fun_prop

private theorem xorStr_poly : Poly (fun x : Str × Str => xorStr x.1 x.2) := by
  let β := Bool × Bool
  have hX : Poly (fun a : β => xor a.1 a.2) := ⟨PolyProgram.boolXor⟩
  have hMap : Poly (fun x : Str × Str => (x.1.zip x.2).map (fun a : β => xor a.1 a.2)) :=
    Poly.list_map (f := fun (_ : Str × Str) (v : β) => xor v.1 v.2)
      (as := fun x : Str × Str => x.1.zip x.2) (Poly.comp (f := fun a : β => xor a.1 a.2) hX Poly.snd) Poly.list_zip
  refine ⟨hMap.program.congr _ ?_⟩
  rintro ⟨l,r⟩
  exact List.map_zip_eq_zipWith

private def maskState (eval : Str → Str) (p : Str × Str) : Str :=
  let fields := BeyondDS.untup p.1
  let args := BeyondDS.untup (fields.getD 0 [])
  let msk := BeyondDS.untup (args.getD 3 [])
  let key := msk.getD 0 []
  let nonce := p.2
  let ct := fields.getD 1 []
  BeyondDS.tup [nonce,xorStr (eval (BeyondDS.tup [key,nonce])) ct]

private theorem maskState_poly (eval : Str → Str) (hEval : PolyTimeComputable eval) :
    Poly (maskState eval) := by
  have ep := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hEval
  have xp {α : Type} [Coding α] {f g : α → Str} (hf : Poly f) (hg : Poly g) :
      Poly (fun a => xorStr (f a) (g a)) := Poly.comp xorStr_poly (Poly.pair hf hg)
  unfold maskState
  dsimp only
  have hx : Poly (fun p : Str × Str =>
      xorStr (eval (BeyondDS.tup [((BeyondDS.untup
        ((BeyondDS.untup ((BeyondDS.untup p.1).getD 0 [])).getD 3 [])).getD 0 []),p.2]))
        ((BeyondDS.untup p.1).getD 1 [])) := by
    apply xp <;> fun_prop
  fun_prop

private def nonceWidth (w : Str) : Str := (BeyondDS.untup ((BeyondDS.untup w).getD 0 [])).getD 0 []

private theorem nonceWidth_poly : PolyTimeComputable nonceWidth := by
  apply stock_of_listPoly
  unfold nonceWidth
  fun_prop

/-- Finish secret-key encryption from a sampler of the hardwired Figure 1 descriptions, using
the exact mission garbling, fresh nonce and SEPRF mask laws. -/
noncomputable def construction46SkEncFromHardwire (K : Str → RestrictedDec.Circuit)
    (F : SEPRF) (G : Garb) (hardwire : SkEncInput → PMF Str) (a : SkEncInput) : PMF Str :=
  let msk := BeyondDS.untup a.2.2.2.1
  (hardwire a).bind fun w => (G.circGarb (msk.getD 1 []) (K w)).bind fun Ct =>
    (AvgPHETH.uniformDist a.1).map fun nonce =>
      BeyondDS.tup [nonce,xorStr (F.eval (msk.getD 0 []) nonce) Ct]

/-- Given a PPT sampler for just the hardwired circuit input, the exact tail of Construction
4.6's skEnc combines it with the compiler, garbling sampler, and deterministic SEPRF evaluator. -/
theorem pptSampler_construction46SkEncFromHardwire (K : Str → RestrictedDec.Circuit)
    (hK : PolyTimeOn (id : Str → Str) (fun w => (K w).code)) (F : SEPRF) (hF : F.Efficient)
    (G : Garb) (hG : G.Efficient) (hardwire : SkEncInput → PMF Str)
    (hHardwire : PPTSampler skEncInputCode hardwire) :
    PPTSampler skEncInputCode (construction46SkEncFromHardwire K F G hardwire) := by
  let ctxCode (a : SkEncInput × Str) := BeyondDS.tup [skEncInputCode a.1,a.2]
  let msk (a : SkEncInput) := BeyondDS.untup a.2.2.2.1
  let arg (a : SkEncInput × Str) := ((msk a.1).getD 1 [],K a.2)
  let targetG (a : SkEncInput × Str) := BeyondDS.tup [(arg a).1,(arg a).2.code]
  let garble (a : SkEncInput) (w : Str) := G.circGarb ((msk a).getD 1 []) (K w)
  obtain ⟨compiler,hCompiler,hCompiled⟩ := hK
  have prep : PolyTimeOn ctxCode targetG := by
    refine ⟨garbleState compiler,garbleState_poly compiler hCompiler,?_⟩
    rintro ⟨a,w⟩
    have hw : compiler w = (K w).code := hCompiled w
    simp [garbleState,ctxCode,skEncInputCode,targetG,arg,msk,hw]
  obtain ⟨g,p,hg,hgLaw⟩ := hG.2.2.1
  have hG' : PPTSampler targetG (fun a : SkEncInput × Str => garble a.1 a.2) :=
    ⟨g,p,hg,fun a => hgLaw (arg a)⟩
  have hFirst := pptSampler_bind skEncInputCode hardwire garble hHardwire
    (pptSampler_recode ctxCode targetG _ prep hG')
  have hNonce : PPTSampler ctxCode (fun a : SkEncInput × Str => AvgPHETH.uniformDist a.1.1) := by
    apply pptSampler_uniform_of_unary
    refine ⟨nonceWidth,nonceWidth_poly,?_⟩
    rintro ⟨a,Ct⟩
    simp [nonceWidth,ctxCode,skEncInputCode]
  obtain ⟨f,hf,eqF⟩ := hF.2.1
  have hTail := pptSampler_map_code (maskState f) (maskState_poly f hf) hNonce
  let tail (a : SkEncInput) (Ct : Str) := (AvgPHETH.uniformDist a.1).map fun nonce =>
    BeyondDS.tup [nonce,xorStr (F.eval ((msk a).getD 0 []) nonce) Ct]
  have hTail' : PPTSampler ctxCode (fun a : SkEncInput × Str => tail a.1 a.2) := by
    convert hTail using 1
    funext (x : SkEncInput × Str)
    rcases x with ⟨a,Ct⟩
    apply congrArg (fun k => (AvgPHETH.uniformDist a.1).map k)
    funext nonce
    have hEq : f (BeyondDS.tup [(msk a).getD 0 [],nonce]) =
        F.eval ((msk a).getD 0 []) nonce := eqF ((msk a).getD 0 [],nonce)
    simp [maskState,msk,ctxCode,skEncInputCode] at hEq ⊢
    rw [hEq]
  have h := pptSampler_bind skEncInputCode (fun a => (hardwire a).bind (garble a)) tail hFirst hTail'
  convert h using 1
  funext a
  simp [construction46SkEncFromHardwire,garble,tail,msk,PMF.bind_bind]

end PPSLattice.FiniteCoins
end FILE_ConstructionSkEncTail

section FILE_ConstructionHardwire
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private noncomputable def pairLaw (p q : PMF Str) : PMF Str :=
  p.bind fun x => q.map fun y => BeyondDS.tup [x,y]

/-- Use a balanced self-delimiting product of the six independent random input fields. -/
noncomputable def hardwireRandomWords (secret error projection smudge tags padding : PMF Str) : PMF Str :=
  pairLaw (pairLaw (pairLaw secret error) (pairLaw projection smudge)) (pairLaw tags padding)

/-- Format the independent random fields in the exact order of the source Figure 1 hardwired
circuit description. The first input is the honest PPS argument code, and the second comprises
the compiled dimension/modulus fields and sampled state. -/
def assembleHardwiredWords (input parameters coinWords : Str) : Str :=
  let args := BeyondDS.untup input
  let dims := BeyondDS.untup parameters
  let words := BeyondDS.untup coinWords
  let left := BeyondDS.untup (words.getD 0 [])
  let se := BeyondDS.untup (left.getD 0 [])
  let pe := BeyondDS.untup (left.getD 1 [])
  let tr := BeyondDS.untup (words.getD 1 [])
  BeyondDS.tup [args.getD 0 [],args.getD 1 [],dims.getD 0 [],dims.getD 1 [],
    args.getD 2 [],se.getD 0 [],se.getD 1 [],pe.getD 0 [],pe.getD 1 [],tr.getD 0 [],
    args.getD 4 [],args.getD 5 [],tr.getD 1 []]

private def assembleProgram (dims : Str → Str) (x : Str × Str) : Str :=
  assembleHardwiredWords x.1 (dims x.1) x.2

private theorem assembleProgram_poly (dims : Str → Str) (hD : PolyTimeComputable dims) :
    Poly (assembleProgram dims) := by
  have hd := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hD
  unfold assembleProgram assembleHardwiredWords
  dsimp only
  fun_prop

/-- When each separately sampled string encodes its intended Figure 1 field, the assembly
machine emits the exact published circuit compiler input. -/
theorem assembleHardwiredWords_eq_figCode (lam N n q m : ℕ)
    (A : Matrix (Fin n) (Fin (Nat.clog 2 N*m)) (ZMod q)) (i : ℕ) (mu msk : Str)
    (s : Fin n → ZMod q) (e : Fin (Nat.clog 2 N*m) → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q) (r : List ℕ) :
    assembleHardwiredWords (skEncInputCode (lam,N,encMat q A,msk,i,mu))
      (BeyondDS.tup [encNat n,encBin q])
      (BeyondDS.tup
        [BeyondDS.tup [BeyondDS.tup [encVec q s,encVec q e],BeyondDS.tup [encMat q P,encVec q et]],
          BeyondDS.tup [encVec q tg,BeyondDS.tup (r.map encBin)]]) =
      figCode lam N n q A s e P et tg i mu r := by
  simp [assembleHardwiredWords,skEncInputCode,figCode]

/-- Combining the independent field samplers and writing the full hardwired word costs only
one polynomial tape. All fields use the original Figure 1 encodings. -/
theorem pptSampler_assembleHardwiredWords
    (n q : SkEncInput → ℕ)
    (hDims : PolyTimeOn skEncInputCode (fun a => BeyondDS.tup [encNat (n a),encBin (q a)]))
    (secret error projection smudge tags padding : SkEncInput → PMF Str)
    (hS : PPTSampler skEncInputCode secret) (hE : PPTSampler skEncInputCode error)
    (hP : PPTSampler skEncInputCode projection) (hEt : PPTSampler skEncInputCode smudge)
    (hT : PPTSampler skEncInputCode tags) (hR : PPTSampler skEncInputCode padding) :
    PPTSampler skEncInputCode (fun a =>
      (hardwireRandomWords (secret a) (error a) (projection a) (smudge a) (tags a) (padding a)).map
        (assembleHardwiredWords (skEncInputCode a) (BeyondDS.tup [encNat (n a),encBin (q a)]))) := by
  have se := pptSampler_tuple_two _ _ _ hS hE
  have pe := pptSampler_tuple_two _ _ _ hP hEt
  have tr := pptSampler_tuple_two _ _ _ hT hR
  have left := pptSampler_tuple_two _ _ _ se pe
  have all := pptSampler_tuple_two _ _ _ left tr
  obtain ⟨dim,hD,eqD⟩ := hDims
  have hMapped := pptSampler_map_code (assembleProgram dim) (assembleProgram_poly dim hD) all
  convert hMapped using 1
  funext a
  have he : dim (skEncInputCode a) = BeyondDS.tup [encNat (n a),encBin (q a)] := eqD a
  simp only [assembleProgram,he,hardwireRandomWords,pairLaw]

theorem hardwireRandomWords_support {pS pE pP pEt pT pR : PMF Str} {w : Str}
    (h : w ∈ (hardwireRandomWords pS pE pP pEt pT pR).support) :
    ∃ s ∈ pS.support, ∃ e ∈ pE.support, ∃ P ∈ pP.support, ∃ et ∈ pEt.support,
      ∃ tg ∈ pT.support, ∃ r ∈ pR.support,
        w = BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [s,e],BeyondDS.tup [P,et]],BeyondDS.tup [tg,r]] := by
  simp only [hardwireRandomWords,pairLaw,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at h
  obtain ⟨left,⟨se,⟨s,hs,e,he,rfl⟩,pe,⟨P,hP,et,hEt,rfl⟩,rfl⟩,tr,⟨tg,hT,r,hR,rfl⟩,rfl⟩ := h
  exact ⟨s,hs,e,he,P,hP,et,hEt,tg,hT,r,hR,rfl⟩

theorem hardwireRandomWords_eq_chain (secret error projection smudge tags padding : PMF Str) :
    hardwireRandomWords secret error projection smudge tags padding =
      secret.bind (fun s => error.bind fun e => projection.bind fun Pm => smudge.bind fun et =>
        tags.bind fun tg => padding.map fun r =>
          BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [s,e],BeyondDS.tup [Pm,et]],BeyondDS.tup [tg,r]]) := by
  simp only [hardwireRandomWords,pairLaw,PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def]

end PPSLattice.FiniteCoins
end FILE_ConstructionHardwire

section FILE_ResidueVectorSampler
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def residueOfSignedCode (q : ℕ) (w : Str) : ℕ :=
  let v := decBin (w.drop 1) % q
  if w.getD 0 false then (q-v)%q else v

@[fun_prop] private theorem residueOfSignedCode_poly : Poly (fun x : ℕ × Str => residueOfSignedCode x.1 x.2) := by
  unfold residueOfSignedCode
  dsimp only
  fun_prop

private theorem residueOfSignedCode_eq {q : ℕ} [NeZero q] (z : ℤ) :
    residueOfSignedCode q (signedBits z) = (z : ZMod q).val := by
  simp only [residueOfSignedCode,signedBits,List.drop_succ_cons,List.drop_zero,List.getD_cons_zero,
    decBin_encBin_checked,Signed.sign]
  by_cases h : z < 0
  · simp only [decide_eq_true_eq,if_pos h]
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hn : q ≥ z.natAbs % q := (Nat.mod_lt _ hq).le
    have hInt : (((q - z.natAbs % q) % q : ℕ) : ℤ) = z % (q : ℤ) := by
      rw [Int.natCast_emod,Nat.cast_sub hn,Int.natCast_emod]
      have h₁ := Int.sub_emod (q : ℤ) (z.natAbs : ℤ) (q : ℤ)
      have h₂ := Int.sub_emod (q : ℤ) ((z.natAbs : ℤ) % q) (q : ℤ)
      rw [Int.emod_emod] at h₂
      rw [h₂,← h₁,← Int.neg_emod_eq_sub_emod,Int.ofNat_natAbs_of_nonpos h.le,neg_neg]
    exact_mod_cast hInt.trans (ZMod.val_intCast z).symm
  · simp only [decide_eq_true_eq,if_neg h]
    have hz : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg (by omega)
    have he : ((z.natAbs : ℕ) : ZMod q) = (z : ZMod q) := by
      rw [← hz,Int.cast_natCast,Int.natAbs_natCast]
    rw [← he, ZMod.val_natCast]

/-- Encode all sampled signed words as their fixed-width, canonical residues. -/
def packSignedResidues (qCode sample : Str) : Str :=
  let q := decBin qCode
  (BeyondDS.untup sample).flatMap fun w =>
    boundedFixedBits qCode (Nat.clog 2 q) (residueOfSignedCode q w)

@[fun_prop] private theorem packSignedResidues_poly : Poly (fun x : Str × Str => packSignedResidues x.1 x.2) := by
  unfold packSignedResidues
  dsimp only
  fun_prop

private theorem packSignedResidues_honest (q k : ℕ) (v : Fin k → ℤ) :
    packSignedResidues (encBin q) (BeyondDS.tup (List.ofFn fun i => signedBits (v i))) =
      encVec q (fun i => (v i : ZMod q)) := by
  have hb : Nat.clog 2 q ≤ (encBin q).length := by simpa using clog_decBin_le_length (encBin q)
  simp only [packSignedResidues,decBin_encBin_checked,BeyondDS.untup_tup_checked,encVec,
    List.flatMap,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  rw [Function.comp_apply,boundedFixedBits_of_le _ _ _ hb]
  by_cases hz : q = 0
  · simp [hz,AvoidPlast.fixedBits]
  · let : NeZero q := ⟨hz⟩
    rw [residueOfSignedCode_eq]

private theorem iidVec_map_signed (p : PMF ℤ) (n : ℕ) :
    (iidVec p n).map (fun f i => signedBits (f i)) = iidVec (p.map signedBits) n := by
  induction n with
  | zero =>
    simp only [iidVec,PMF.pure_map]
    congr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [iidVec,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
    apply congrArg (fun f => p.bind f)
    funext a
    rw [← ih,PMF.map_comp]
    apply congrArg (fun f => (iidVec p n).map f)
    funext v i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl

/-- A signed scalar sampler with binary output lifts to the mission's encoded vector of
independent field residues. The repetition count is unary and the modulus binary. -/
theorem pptSampler_iid_signed_residues {ι : Type} (code : ι → Str) (law : ι → PMF ℤ)
    (h : PPTSampler code (fun a => (law a).map signedBits)) :
    PPTSampler (fun a : ι × ℕ × ℕ => BeyondDS.tup [BeyondDS.tup [code a.1,encNat a.2.1],encBin a.2.2])
      (fun a => (iidVec (law a.1) a.2.1).map fun v => encVec a.2.2 (fun i => (v i : ZMod a.2.2))) := by
  let input (a : ι × ℕ × ℕ) := BeyondDS.tup [BeyondDS.tup [code a.1,encNat a.2.1],encBin a.2.2]
  let extract (a : ι × ℕ × ℕ) := BeyondDS.tup [code a.1,encNat a.2.1]
  let one (w : Str) := (BeyondDS.untup w).getD 0 []
  have prep : PolyTimeOn input extract := by
    refine ⟨one,?_,?_⟩
    · apply stock_of_listPoly
      unfold one
      fun_prop
    · intro a; simp [one,input,extract]
  obtain ⟨M,p,hM,hEq⟩ := pptSampler_iid_tuple code _ h
  let lawPacked (a : ι × ℕ × ℕ) :=
    (iidVec ((law a.1).map signedBits) a.2.1).map fun v => BeyondDS.tup (List.ofFn v)
  have hPacked : PPTSampler extract lawPacked := ⟨M,p,hM,fun a => hEq (a.1,a.2.1)⟩
  let out (x : Str × Str) := packSignedResidues ((BeyondDS.untup x.1).getD 1 []) x.2
  have outPoly : Poly out := by
    unfold out
    fun_prop
  have hMapped := pptSampler_map_code out outPoly (pptSampler_recode _ _ _ prep hPacked)
  convert hMapped using 1
  funext a
  simp only [lawPacked,← iidVec_map_signed,PMF.map_comp,Function.comp_def]
  apply congrArg (fun f => (iidVec (law a.1) a.2.1).map f)
  funext v
  simpa [out,input] using (packSignedResidues_honest a.2.2 a.2.1 v).symm

end PPSLattice.FiniteCoins
end FILE_ResidueVectorSampler

section FILE_PreparedSkEnc
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- The polynomial-size parameter words used by the six independent Figure 1 input samplers. -/
structure PreparedSkEnc where
  lam : ℕ
  q : ℕ
  n : ℕ
  m : ℕ
  width : ℕ
  chi : ℕ
  chit : ℕ
  B : ℕ
  cutoff : ℕ
  precision : ℕ
  tickets : ℕ
  paddingRange : ℕ

private def SecretInput (a : PreparedSkEnc) : (ℕ × ℕ) × ℕ × ℕ := ((a.lam,a.q),a.n,a.q)
private def ErrorInput (a : PreparedSkEnc) : GaussianRequest × ℕ × ℕ :=
  ((a.chi,a.cutoff,a.precision,a.tickets),a.width,a.q)
private def ProjectionInput (a : PreparedSkEnc) : MatrixInput := (((a.lam,a.q),a.lam),a.n)
private def SmudgeInput (a : PreparedSkEnc) : (ℕ × ℕ × ℕ) × ℕ × ℕ := ((a.lam,a.m,a.chit),a.lam,a.q)
private def TagInput (a : PreparedSkEnc) : (ℕ × ℕ × ℕ) × ℕ × ℕ := ((a.lam,a.q,a.B),a.lam,a.q)
private def PaddingInput (a : PreparedSkEnc) : (ℕ × ℕ) × ℕ := ((a.lam,a.paddingRange),a.width+a.n*a.lam+a.lam)

private def tripleCode (a : ℕ × ℕ × ℕ) : Str := BeyondDS.tup [encNat a.1,encBin a.2.1,encBin a.2.2]

private def vecCode {ι : Type} (f : ι → Str) (x : ι × ℕ × ℕ) : Str :=
  BeyondDS.tup [BeyondDS.tup [f x.1,encNat x.2.1],encBin x.2.2]

private def paddingCode (a : (ℕ × ℕ) × ℕ) : Str := BeyondDS.tup [sampleCode a.1,encNat a.2]

def PreparedSkEnc.code (a : PreparedSkEnc) : Str :=
  BeyondDS.tup [vecCode sampleCode (SecretInput a),vecCode gaussianRequestCode (ErrorInput a),
    matrixCode (ProjectionInput a),vecCode tripleCode (SmudgeInput a),vecCode tripleCode (TagInput a),
    paddingCode (PaddingInput a),BeyondDS.tup [encNat a.n,encBin a.q]]

private noncomputable def finiteSecret (a : ℕ × ℕ) : PMF ℤ :=
  (AvgPHETH.uniformDist (Nat.clog 2 a.2+a.1)).map (fun w => (decBin w % a.2 : ℕ))

private theorem signUnsigned (n : ℕ) : signedBits (n : ℤ) = false :: encBin n := by
  simp [signedBits,Signed.sign]

private theorem prefixFalse_poly : PolyTimeComputable (fun w : Str => false::w) := by
  apply stock_of_listPoly
  fun_prop

private theorem secret_ppt : PPTSampler sampleCode (fun a => (finiteSecret a).map signedBits) := by
  have h := pptSampler_map (fun w => false::w) prefixFalse_poly pptSampler_modulo
  convert h using 1
  funext a
  simp only [finiteSecret,sampleLaw,PMF.map_comp,Function.comp_def,signUnsigned]

private noncomputable def tagInt (a : ℕ × ℕ × ℕ) : PMF ℤ :=
  (finiteGuardTag a.2.1 a.2.2 a.1).map fun z => (z.val : ℤ)

private theorem tagInt_ppt : PPTSampler tripleCode (fun a => (tagInt a).map signedBits) := by
  have h := pptSampler_map (fun w => false::w) prefixFalse_poly pptSampler_finiteGuardTag
  change PPTSampler tripleCode _ at h
  convert h using 1
  funext a
  simp only [tagInt,PMF.map_comp,Function.comp_def,signUnsigned]

private noncomputable def encodedResidues {ι : Type} (law : ι → PMF ℤ) (a : ι × ℕ × ℕ) : PMF Str :=
  (iidVec (law a.1) a.2.1).map fun z => encVec a.2.2 (fun i => (z i : ZMod a.2.2))

private theorem actualSecret_ppt : PPTSampler (vecCode sampleCode) (encodedResidues finiteSecret) :=
  pptSampler_iid_signed_residues _ _ secret_ppt

private theorem actualError_ppt : PPTSampler (vecCode gaussianRequestCode)
    (encodedResidues (fun a => finiteGaussian a.1 a.2.1 a.2.2.1 a.2.2.2)) :=
  pptSampler_iid_signed_residues _ _ pptSampler_finiteGaussian

private theorem actualSmudge_ppt : PPTSampler (vecCode tripleCode)
    (encodedResidues (fun a => finiteSmudging a.2.1 a.2.2 a.1)) :=
  pptSampler_iid_signed_residues _ _ pptSampler_finiteSmudging

private theorem actualTag_ppt : PPTSampler (vecCode tripleCode) (encodedResidues tagInt) :=
  pptSampler_iid_signed_residues _ _ tagInt_ppt

private theorem actualPadding_ppt : PPTSampler paddingCode
    (fun a => (iidVec (sampleLaw a.1) a.2).map fun w => BeyondDS.tup (List.ofFn w)) :=
  pptSampler_iid_tuple _ _ pptSampler_modulo

private def fieldMachine (prep : Str → Str) (i : ℕ) (w : Str) : Str := (BeyondDS.untup (prep w)).getD i []

private theorem fieldMachine_poly (prep : Str → Str) (h : PolyTimeComputable prep) (i : ℕ) :
    PolyTimeComputable (fieldMachine prep i) := by
  have hp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable h
  apply stock_of_listPoly
  unfold fieldMachine
  fun_prop

private theorem lane_sampler {ι : Type} (prep : SkEncInput → PreparedSkEnc)
    (h : PolyTimeOn skEncInputCode (fun a => (prep a).code))
    (enc : ι → Str) (law : ι → PMF Str) (get : PreparedSkEnc → ι) (i : ℕ)
    (hCode : ∀ a, (BeyondDS.untup a.code).getD i [] = enc (get a))
    (hLaw : PPTSampler enc law) :
    PPTSampler skEncInputCode (fun a => law (get (prep a))) := by
  obtain ⟨f,hf,eqF⟩ := h
  obtain ⟨M,p,hM,eqM⟩ := hLaw
  have prepPoly : PolyTimeOn skEncInputCode (fun a => enc (get (prep a))) := by
    refine ⟨fieldMachine f i, fieldMachine_poly f hf i, ?_⟩
    intro a
    have he : f (skEncInputCode a) = (prep a).code := eqF a
    simp only [fieldMachine,he,hCode]
  exact pptSampler_recode _ _ _ prepPoly ⟨M,p,hM,fun a => eqM (get (prep a))⟩

/-- The concrete encoded Figure 1 hardwire law produced by the independent finite-coin lanes. -/
noncomputable def preparedHardwireLaw (prep : SkEncInput → PreparedSkEnc) (a : SkEncInput) : PMF Str :=
  let p := prep a
  let randoms := hardwireRandomWords (encodedResidues finiteSecret (SecretInput p))
    (encodedResidues (fun a : GaussianRequest => finiteGaussian a.1 a.2.1 a.2.2.1 a.2.2.2) (ErrorInput p))
    ((finiteMatrix p.q p.lam p.n p.lam).map (encMat p.q))
    (encodedResidues (fun a : ℕ × ℕ × ℕ => finiteSmudging a.2.1 a.2.2 a.1) (SmudgeInput p))
    (encodedResidues tagInt (TagInput p))
    ((iidVec (sampleLaw (p.lam,p.paddingRange)) (p.width+p.n*p.lam+p.lam)).map fun w => BeyondDS.tup (List.ofFn w))
  randoms.map (assembleHardwiredWords (skEncInputCode a) (BeyondDS.tup [encNat p.n,encBin p.q]))

/-- All six finite-coin fields and their original compiler-input assembly, assuming only
polynomial-time preparation of the numerical parameter codes. -/
theorem pptSampler_prepared_hardwire
    (prep : SkEncInput → PreparedSkEnc) (hPrep : PolyTimeOn skEncInputCode (fun a => (prep a).code)) :
    ∃ hardwire : SkEncInput → PMF Str, PPTSampler skEncInputCode hardwire ∧
    ∀ a, hardwire a =
      preparedHardwireLaw prep a := by
  have hs := lane_sampler prep hPrep _ _ SecretInput 0 (by intro a; simp [PreparedSkEnc.code]) actualSecret_ppt
  have he := lane_sampler prep hPrep _ _ ErrorInput 1 (by intro a; simp [PreparedSkEnc.code]) actualError_ppt
  have hp := lane_sampler prep hPrep _ _ ProjectionInput 2 (by intro a; simp [PreparedSkEnc.code]) pptSampler_finiteMatrix
  have hm := lane_sampler prep hPrep _ _ SmudgeInput 3 (by intro a; simp [PreparedSkEnc.code]) actualSmudge_ppt
  have ht := lane_sampler prep hPrep _ _ TagInput 4 (by intro a; simp [PreparedSkEnc.code]) actualTag_ppt
  have hr := lane_sampler prep hPrep _ _ PaddingInput 5 (by intro a; simp [PreparedSkEnc.code]) actualPadding_ppt
  have hd : PolyTimeOn skEncInputCode (fun a => BeyondDS.tup [encNat (prep a).n,encBin (prep a).q]) := by
    obtain ⟨f,hf,eqF⟩ := hPrep
    refine ⟨fieldMachine f 6,fieldMachine_poly f hf 6,?_⟩
    intro a
    have he : f (skEncInputCode a) = (prep a).code := eqF a
    simp [fieldMachine,he,PreparedSkEnc.code]
  refine ⟨_,pptSampler_assembleHardwiredWords _ _ hd _ _ _ _ _ _ hs he hp hm ht hr,?_⟩
  intro a
  rfl

theorem pptSampler_preparedHardwireLaw (prep : SkEncInput → PreparedSkEnc)
    (h : PolyTimeOn skEncInputCode (fun a => (prep a).code)) :
    PPTSampler skEncInputCode (preparedHardwireLaw prep) := by
  obtain ⟨law,hl,he⟩ := pptSampler_prepared_hardwire prep h
  simpa only [funext he] using hl

/-- Each entry of a supported independent vector belongs to the scalar law's support. -/
theorem iidVec_component_support {α : Type} (p : PMF α) (n : ℕ) {v : Fin n → α}
    (hv : v ∈ (iidVec p n).support) (i : Fin n) : v i ∈ p.support := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [iidVec,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hv
    obtain ⟨a,ha,b,hb,rfl⟩ := hv
    exact Fin.cases ha (fun i => ih hb i) i

/-- Interpret every actual supported hardwired word as the six intended native fields,
including deterministic bound witnesses for the two signed noise vectors. -/
theorem preparedHardwireLaw_support (prep : SkEncInput → PreparedSkEnc) (a : SkEncInput) (w : Str)
    (hQ : 0 < (prep a).q) (hR : 0 < (prep a).paddingRange)
    (h : w ∈ (preparedHardwireLaw prep a).support) :
    let p := prep a
    ∃ (s : Fin p.n → ZMod p.q) (e : Fin p.width → ℤ)
      (Pm : Matrix (Fin p.n) (Fin p.lam) (ZMod p.q)) (et : Fin p.lam → ℤ)
      (tg : Fin p.lam → ZMod p.q) (r : Fin (p.width+p.n*p.lam+p.lam) → ℕ),
      (∀ i, |e i| ≤ (p.cutoff : ℤ)) ∧
      (∀ j, |et j| ≤ (smudgeRadius p.m p.chit : ℤ)) ∧
      (∀ j, tg j ∈ (finiteGuardTag p.q p.B p.lam).support) ∧
      (∀ j, r j < p.paddingRange) ∧
      w = assembleHardwiredWords (skEncInputCode a) (BeyondDS.tup [encNat p.n,encBin p.q])
        (BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [encVec p.q s,encVec p.q (fun i => (e i : ZMod p.q))],
          BeyondDS.tup [encMat p.q Pm,encVec p.q (fun i => (et i : ZMod p.q))]],
          BeyondDS.tup [encVec p.q tg,BeyondDS.tup ((List.ofFn r).map encBin)]]) := by
  let p := prep a
  let : NeZero p.q := ⟨Nat.ne_of_gt hQ⟩
  obtain ⟨words,hw,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨s,hs,e,he,Pm,hPm,et,het,tg,htg,r,hr,rfl⟩ := hardwireRandomWords_support hw
  obtain ⟨sv,hsv,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
  obtain ⟨ev,hev,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 he
  obtain ⟨PmV,hPmV,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hPm
  obtain ⟨etV,hetV,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 het
  obtain ⟨tgV,htgV,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 htg
  obtain ⟨rV,hrV,rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  let r (j : Fin (p.width+p.n*p.lam+p.lam)) := decBin (rV j)
  have hrElem (j : Fin (p.width+p.n*p.lam+p.lam)) : r j < p.paddingRange ∧ encBin (r j) = rV j := by
    have hj := iidVec_component_support _ _ hrV j
    obtain ⟨coins,_,h⟩ := (PMF.mem_support_map_iff _ _ _).1 hj
    change encBin (decBin coins % p.paddingRange) = rV j at h
    have hv : r j = decBin coins % p.paddingRange := by simp [r,← h]
    exact ⟨hv ▸ Nat.mod_lt _ hR,by rwa [hv]⟩
  refine ⟨fun j => (sv j : ZMod p.q),ev,PmV,etV,fun j => (tgV j : ZMod p.q),r,
    ?_,?_,?_,fun j => (hrElem j).1,?_⟩
  · intro j
    exact finiteGaussian_abs_le (iidVec_component_support _ _ hev j)
  · intro j
    exact finiteSmudging_abs_le (iidVec_component_support _ _ hetV j)
  · intro j
    have h := iidVec_component_support _ _ htgV j
    obtain ⟨t,ht,h⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    change (t.val : ℤ) = tgV j at h
    change (tgV j : ZMod p.q) ∈ (finiteGuardTag p.q p.B p.lam).support
    dsimp only [TagInput] at t ht h
    have he : (tgV j : ZMod p.q) = t := by
      calc
        _ = ((t.val : ℤ) : ZMod p.q) := congrArg (fun z : ℤ => (z : ZMod p.q)) h.symm
        _ = _ := (Int.cast_natCast t.val).trans (ZMod.natCast_zmod_val t)
    rw [he]
    exact ht
  have hrEq : (List.ofFn r).map encBin = List.ofFn rV := by
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    exact (hrElem j).2
  rw [hrEq]
  rfl

theorem map_iidVec_source {α β : Type} (p : PMF α) (f : α → β) (n : ℕ) :
    (iidVec p n).map (fun v j => f (v j)) = iidVec (p.map f) n := by
  induction n with
  | zero =>
    simp only [iidVec,PMF.pure_map]
    congr
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [iidVec,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
    apply congrArg (fun g => p.bind g)
    funext a
    rw [← ih,PMF.map_comp]
    apply congrArg (fun g => (iidVec p n).map g)
    funext v i
    exact Fin.cases rfl (fun _ => rfl) i

/-- Sequential presentation of the six independent Figure 1 draws and their exact original
hardwire serialization. -/
noncomputable def typedHardwireLaw (a : SkEncInput) (n q d lam : ℕ)
    (secret : PMF (Fin n → ZMod q)) (error : PMF (Fin d → ZMod q))
    (projection : PMF (Matrix (Fin n) (Fin lam) (ZMod q)))
    (smudge tags : PMF (Fin lam → ZMod q)) (padding : PMF (Fin (d+n*lam+lam) → ℕ)) : PMF Str :=
  secret.bind fun s => error.bind fun e => projection.bind fun Pm => smudge.bind fun et =>
    tags.bind fun tg => padding.map fun r =>
      assembleHardwiredWords (skEncInputCode a) (BeyondDS.tup [encNat n,encBin q])
        (BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [encVec q s,encVec q e],
          BeyondDS.tup [encMat q Pm,encVec q et]],BeyondDS.tup [encVec q tg,BeyondDS.tup ((List.ofFn r).map encBin)]])

noncomputable def finiteNatural (d lam : ℕ) : PMF ℕ :=
  (AvgPHETH.uniformDist (Nat.clog 2 d+lam)).map fun w => decBin w % d

theorem preparedHardwireLaw_eq_typed (prep : SkEncInput → PreparedSkEnc) (a : SkEncInput)
    (hQ : (prep a).q ≠ 0) :
    let p := prep a
    preparedHardwireLaw prep a =
      typedHardwireLaw a p.n p.q p.width p.lam
        (iidVec ((finiteNatural p.q p.lam).map (fun z : ℕ => (z : ZMod p.q))) p.n)
        (iidVec ((finiteGaussian p.chi p.cutoff p.precision p.tickets).map (fun z : ℤ => (z : ZMod p.q))) p.width)
        (finiteMatrix p.q p.lam p.n p.lam)
        (iidVec ((finiteSmudging p.m p.chit p.lam).map (fun z : ℤ => (z : ZMod p.q))) p.lam)
        (iidVec (finiteGuardTag p.q p.B p.lam) p.lam)
        (iidVec (finiteNatural p.paddingRange p.lam) (p.width+p.n*p.lam+p.lam)) := by
  let p := prep a
  have hh : preparedHardwireLaw prep a = preparedHardwireLaw (fun _ => p) a := rfl
  dsimp only
  rw [hh]
  change p.q ≠ 0 at hQ
  dsimp only [p] at *
  generalize hp : prep a = pa at *
  change preparedHardwireLaw (fun _ => pa) a =
    typedHardwireLaw a pa.n pa.q pa.width pa.lam
      (iidVec ((finiteNatural pa.q pa.lam).map (fun z : ℕ => (z : ZMod pa.q))) pa.n)
      (iidVec ((finiteGaussian pa.chi pa.cutoff pa.precision pa.tickets).map (fun z : ℤ => (z : ZMod pa.q))) pa.width)
      (finiteMatrix pa.q pa.lam pa.n pa.lam)
      (iidVec ((finiteSmudging pa.m pa.chit pa.lam).map (fun z : ℤ => (z : ZMod pa.q))) pa.lam)
      (iidVec (finiteGuardTag pa.q pa.B pa.lam) pa.lam)
      (iidVec (finiteNatural pa.paddingRange pa.lam) (pa.width+pa.n*pa.lam+pa.lam))
  obtain ⟨lam,q,n,m,d,chi,chit,B,T,r,b,R⟩ := pa
  have hQ' : q ≠ 0 := hQ
  let : NeZero q := ⟨hQ'⟩
  have hS : (finiteSecret (lam,q)).map (fun z : ℤ => (z : ZMod q)) =
      (finiteNatural q lam).map (fun z : ℕ => (z : ZMod q)) := by
    unfold finiteSecret finiteNatural
    rw [PMF.map_comp,PMF.map_comp]
    congr 1
    funext w
    exact Int.cast_natCast _
  have hT : (tagInt (lam,q,B)).map (fun z : ℤ => (z : ZMod q)) = finiteGuardTag q B lam := by
    unfold tagInt
    rw [PMF.map_comp]
    calc
      _ = (finiteGuardTag q B lam).map id := by
        congr 1
        funext z
        exact (Int.cast_natCast z.val).trans (ZMod.natCast_zmod_val z)
      _ = _ := PMF.map_id _
  have hR : sampleLaw (lam,R) = (finiteNatural R lam).map encBin := by
    simp only [sampleLaw,finiteNatural,PMF.map_comp,Function.comp_def]
  have hEnc {ι : Type} (law : ι → PMF ℤ) (input : ι) (k : ℕ) :
      encodedResidues law (input,k,q) =
        (iidVec ((law input).map (fun z : ℤ => (z : ZMod q))) k).map (encVec q) := by
    unfold encodedResidues
    rw [← map_iidVec_source,PMF.map_comp]
    rfl
  unfold preparedHardwireLaw
  dsimp only [SecretInput,ErrorInput,ProjectionInput,SmudgeInput,TagInput,PaddingInput]
  rw [hardwireRandomWords_eq_chain,hEnc,hEnc,hEnc,hEnc,hS,hT,hR,← map_iidVec_source]
  simp only [typedHardwireLaw,PMF.bind_map,PMF.map_bind,PMF.map_comp,Function.comp_def,List.map_ofFn]
  simp only [← map_iidVec_source (finiteNatural R lam) encBin,PMF.map_comp,Function.comp_def]

end PPSLattice.FiniteCoins
end FILE_PreparedSkEnc

section FILE_Hybrid56LaneSamplers
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace PPSLattice.FiniteCoins

private def tripleCode_Hybrid56LaneSamplers (a : ℕ × ℕ × ℕ) : Str := BeyondDS.tup [encNat a.1,encBin a.2.1,encBin a.2.2]

private def vecCode_Hybrid56LaneSamplers {ι : Type} (f : ι → Str) (x : ι × ℕ × ℕ) : Str :=
  BeyondDS.tup [BeyondDS.tup [f x.1,encNat x.2.1],encBin x.2.2]

private def tagIn (p : PreparedSkEnc) : (ℕ × ℕ × ℕ) × ℕ × ℕ := ((p.lam,p.q,p.B),p.lam,p.q)
private def smIn (p : PreparedSkEnc) : (ℕ × ℕ × ℕ) × ℕ × ℕ := ((p.lam,p.m,p.chit),p.lam,p.q)
private def padIn (p : PreparedSkEnc) : (ℕ × ℕ) × ℕ := ((p.lam,p.paddingRange),p.width+p.n*p.lam+p.lam)
private def padCode (a : (ℕ × ℕ) × ℕ) : Str := BeyondDS.tup [sampleCode a.1,encNat a.2]

/-- The tag, smudging and padding subrequests extracted from the complete
prepared encryption code. Other encryption lanes are not read. -/
def h56VectorCode (p : PreparedSkEnc) : Str :=
  BeyondDS.tup [vecCode_Hybrid56LaneSamplers tripleCode_Hybrid56LaneSamplers (tagIn p),vecCode_Hybrid56LaneSamplers tripleCode_Hybrid56LaneSamplers (smIn p),padCode (padIn p)]

theorem h56VectorCode_eq (p : PreparedSkEnc) :
    h56VectorCode p = BeyondDS.tup
      [(BeyondDS.untup p.code).getD 4 [],(BeyondDS.untup p.code).getD 3 [],(BeyondDS.untup p.code).getD 5 []] := by
  rw [PreparedSkEnc.code,BeyondDS.untup_tup_checked]
  rfl

theorem h56VectorCode_congr {p q : PreparedSkEnc}
    (hLam : p.lam = q.lam) (hQ : p.q = q.q) (hn : p.n = q.n)
    (hm : p.m = q.m) (ha : p.width = q.width) (hB : p.B = q.B)
    (hχ : p.chit = q.chit) (hR : p.paddingRange = q.paddingRange) :
    h56VectorCode p = h56VectorCode q := by
  simp [h56VectorCode,tagIn,smIn,padIn,hLam,hQ,hn,hm,ha,hB,hχ,hR]

noncomputable def laneTagLaw (p : PreparedSkEnc) : PMF Str :=
  (iidVec (finiteGuardTag p.q p.B p.lam) p.lam).map
    (fun v => encVec p.q (fun i => (((v i).val : ℤ) : ZMod p.q)))

noncomputable def laneSmudgeLaw (p : PreparedSkEnc) : PMF Str :=
  (iidVec (finiteSmudging p.m p.chit p.lam) p.lam).map (fun z => encVec p.q (fun i => (z i : ZMod p.q)))

noncomputable def lanePadLaw (p : PreparedSkEnc) : PMF Str :=
  (iidVec (sampleLaw (p.lam,p.paddingRange)) (p.width+p.n*p.lam+p.lam)).map
    (fun w => BeyondDS.tup (List.ofFn w))

private theorem laneFromField {ι : Type} (enc : ι → Str) (law : ι → PMF Str)
    (data : PreparedSkEnc → ι) (i : ℕ)
    (hCode : ∀ p : PreparedSkEnc, (BeyondDS.untup (h56VectorCode p)).getD i [] = enc (data p))
    (hPPT : PPTSampler enc law) : PPTSampler h56VectorCode (fun p => law (data p)) := by
  have hField : PolyTimeOn h56VectorCode (fun p => enc (data p)) := by
    refine ⟨fun w => (BeyondDS.untup w).getD i [], ?_, hCode⟩
    apply stock_of_listPoly
    fun_prop
  obtain ⟨M,p,hM,hEq⟩ := hPPT
  exact pptSampler_recode _ _ _ hField ⟨M,p,hM,fun a => hEq (data a)⟩

private noncomputable def tagInt_Hybrid56LaneSamplers (a : ℕ × ℕ × ℕ) : PMF ℤ :=
  (finiteGuardTag a.2.1 a.2.2 a.1).map fun z => (z.val : ℤ)

private theorem tagInt_ppt_Hybrid56LaneSamplers : PPTSampler tripleCode_Hybrid56LaneSamplers (fun a => (tagInt_Hybrid56LaneSamplers a).map signedBits) := by
  have h : PolyTimeComputable (fun w : Str => false::w) := by
    apply stock_of_listPoly
    fun_prop
  have hp := pptSampler_map (fun w => false::w) h pptSampler_finiteGuardTag
  change PPTSampler tripleCode_Hybrid56LaneSamplers _ at hp
  convert hp using 1
  funext a
  simp only [tagInt_Hybrid56LaneSamplers,PMF.map_comp,Function.comp_def,signedBits,Signed.sign,Int.natAbs_natCast]
  congr 1

theorem pptSampler_laneTag : PPTSampler h56VectorCode laneTagLaw := by
  let Law (a : (ℕ × ℕ × ℕ) × ℕ × ℕ) :=
    (iidVec (tagInt_Hybrid56LaneSamplers a.1) a.2.1).map fun z => encVec a.2.2 (fun i => (z i : ZMod a.2.2))
  have hp : PPTSampler (vecCode_Hybrid56LaneSamplers tripleCode_Hybrid56LaneSamplers) Law := pptSampler_iid_signed_residues _ _ tagInt_ppt_Hybrid56LaneSamplers
  have hc (p : PreparedSkEnc) : (BeyondDS.untup (h56VectorCode p)).getD 0 [] = vecCode_Hybrid56LaneSamplers tripleCode_Hybrid56LaneSamplers (tagIn p) := by
    rw [h56VectorCode,BeyondDS.untup_tup_checked]
    rfl
  have h := laneFromField _ _ tagIn 0 hc hp
  convert h using 1
  funext p
  simp only [laneTagLaw,Law,tagIn,tagInt_Hybrid56LaneSamplers,← map_iidVec_source,PMF.map_comp,Function.comp_def]

theorem laneTagLaw_eq (p : PreparedSkEnc) [NeZero p.q] :
    laneTagLaw p = (iidVec (finiteGuardTag p.q p.B p.lam) p.lam).map (encVec p.q) := by
  unfold laneTagLaw
  congr 1
  funext v
  congr 1
  funext j
  rw [Int.cast_natCast,ZMod.natCast_val,ZMod.cast_id]

theorem pptSampler_laneSmudge : PPTSampler h56VectorCode laneSmudgeLaw := by
  have hp := pptSampler_iid_signed_residues _
    (fun a : ℕ × ℕ × ℕ => finiteSmudging a.2.1 a.2.2 a.1) pptSampler_finiteSmudging
  have hc (p : PreparedSkEnc) : (BeyondDS.untup (h56VectorCode p)).getD 1 [] = vecCode_Hybrid56LaneSamplers tripleCode_Hybrid56LaneSamplers (smIn p) := by
    rw [h56VectorCode,BeyondDS.untup_tup_checked]
    rfl
  exact laneFromField _ _ smIn 1 hc hp

theorem pptSampler_lanePad : PPTSampler h56VectorCode lanePadLaw := by
  have hp : PPTSampler padCode
      (fun a => (iidVec (sampleLaw a.1) a.2).map fun w => BeyondDS.tup (List.ofFn w)) :=
    pptSampler_iid_tuple _ _ pptSampler_modulo
  have hc (p : PreparedSkEnc) : (BeyondDS.untup (h56VectorCode p)).getD 2 [] = padCode (padIn p) := by
    rw [h56VectorCode,BeyondDS.untup_tup_checked]
    rfl
  exact laneFromField _ _ padIn 2 hc hp

/-- Independent encoded tag, smudging, and padding vectors for the LWE
challenge key sampler. The result carries both residue strings and the
self-delimiting padding vector. -/
noncomputable def hybrid56VectorLanes (p : PreparedSkEnc) : PMF Str :=
  (laneTagLaw p).bind fun tg =>
    (laneSmudgeLaw p).bind fun et =>
      (lanePadLaw p).map fun pad => BeyondDS.tup [tg,BeyondDS.tup [et,pad]]

theorem pptSampler_hybrid56VectorLanes :
    PPTSampler h56VectorCode hybrid56VectorLanes := by
  have hp := pptSampler_tuple_two _ _ _ pptSampler_laneTag
    (pptSampler_tuple_two _ _ _ pptSampler_laneSmudge pptSampler_lanePad)
  unfold hybrid56VectorLanes
  simpa only [PMF.map_bind,PMF.map_comp,Function.comp_def] using hp

end PPSLattice.FiniteCoins
end FILE_Hybrid56LaneSamplers

section FILE_ActualSkEnc
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private def rawParams (a : ℕ × ℕ) : Str := BeyondDS.tup [encNat a.1,encBin a.2]

private def countCutoff (lam chi : ℕ) := 2*chi^2+lam
private def countPrecision (lam cutoff : ℕ) := 4*(lam+cutoff+1)
private def countTickets (lam r : ℕ) := 2*r+lam

/-- Choose concrete finite Gaussian clocks and all Figure 1 field counts from the source
Construction 4.6 parameters. At zero recipients the two potentially unconstrained unary
parameters are set to zero. -/
def sourcePreparedSkEnc (P : Params) (a : SkEncInput) : PreparedSkEnc :=
  let lam := a.1
  let N := a.2.1
  let n := if N = 0 then 0 else P.n lam N
  let chi := if N = 0 then 0 else P.chi lam N
  let q := P.q lam N
  let k := Nat.clog 2 q
  let m := n*k
  let d := Nat.clog 2 N*m
  let T := countCutoff lam chi
  let r := countPrecision lam T
  ⟨lam,q,n,m,d,chi,P.chit lam N,P.B lam N,T,r,countTickets lam r,2^(k+lam)/q⟩

private def cappedUnary (clock : Str) (n : ℕ) : Str := boundedReplicate clock n true ++ [false]
private def cappedPow2 (clock : Str) (n : ℕ) : ℕ := decBin (boundedReplicate clock n false ++ [true])

private theorem cappedUnary_exact (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    cappedUnary clock n = encNat n := by simp [cappedUnary,encNat,boundedReplicate_of_le _ _ _ h]

private theorem bitsPow2 (n : ℕ) : decBin (List.replicate n false ++ [true]) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Nat.bit false (decBin (List.replicate n false ++ [true])) = 2^(n+1)
    rw [ih,Nat.bit_val,pow_succ,Nat.mul_comm]
    rfl

private theorem cappedPow2_exact (clock : Str) (n : ℕ) (h : n ≤ clock.length) :
    cappedPow2 clock n = 2^n := by simp [cappedPow2,boundedReplicate_of_le _ _ _ h,bitsPow2]

@[fun_prop] private theorem cappedUnary_poly : Poly (fun x : Str × ℕ => cappedUnary x.1 x.2) := by
  unfold cappedUnary
  have p : Poly (fun v : Str × ℕ => boundedReplicate v.1 v.2 true) :=
    Poly.comp (f := fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2)
      (g := fun v : Str × ℕ => (v.1,v.2,true))
      poly_boundedReplicate (Poly.pair Poly.fst (Poly.pair Poly.snd
        (OAI.MetricKMedian.Binary.Automatic.Poly.const true)))
  fun_prop

@[fun_prop] private theorem cappedPow2_poly : Poly (fun x : Str × ℕ => cappedPow2 x.1 x.2) := by
  unfold cappedPow2
  have p : Poly (fun v : Str × ℕ => boundedReplicate v.1 v.2 false) :=
    Poly.comp (f := fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2)
      (g := fun v : Str × ℕ => (v.1,v.2,false))
      poly_boundedReplicate (Poly.pair Poly.fst (Poly.pair Poly.snd
        (OAI.MetricKMedian.Binary.Automatic.Poly.const false)))
  fun_prop

private def wires (lam q n m d chi chit B T r tickets padding rawCount : Str) : Str :=
  BeyondDS.tup [
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,q],n],q],
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [chi,T,r,tickets],d],q],
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,q],lam],n],
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,m,chit],lam],q],
    BeyondDS.tup [BeyondDS.tup [BeyondDS.tup [lam,q,B],lam],q],
    BeyondDS.tup [BeyondDS.tup [lam,padding],rawCount],
    BeyondDS.tup [n,q]]

private def prepare (fN fQ fChi fChit fB clock : Str → Str) (w : Str) : Str :=
  let fs := BeyondDS.untup w
  let wlam := fs.getD 0 []
  let wN := fs.getD 1 []
  let raw := BeyondDS.tup [wlam,wN]
  let lam := BeyondDS.decNat wlam
  let N := decBin wN
  let qCode := fQ raw
  let q := decBin qCode
  let n := if N = 0 then 0 else decBin (fN raw)
  let chi := if N = 0 then 0 else decBin (fChi raw)
  let k := Nat.clog 2 q
  let m := n*k
  let d := Nat.clog 2 N*m
  let T := countCutoff lam chi
  let r := countPrecision lam T
  let c := clock w
  wires wlam qCode (cappedUnary c n) (encBin m) (cappedUnary c d) (encBin chi) (fChit raw) (fB raw)
    (cappedUnary c T) (cappedUnary c r) (cappedUnary c (countTickets lam r))
    (encBin (cappedPow2 c (k+lam)/q)) (cappedUnary c (d+n*lam+lam))

private theorem prepare_poly (fN fQ fChi fChit fB clock : Str → Str)
    (hN : PolyTimeComputable fN) (hQ : PolyTimeComputable fQ)
    (hChi : PolyTimeComputable fChi) (hChit : PolyTimeComputable fChit)
    (hB : PolyTimeComputable fB) (hClock : PolyTimeComputable clock) :
    PolyTimeComputable (prepare fN fQ fChi fChit fB clock) := by
  have hN' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hN
  have hQ' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hQ
  have hChi' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hChi
  have hChit' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hChit
  have hB' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hB
  have hClock' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hClock
  have hb : Poly encBin := ⟨PolyProgram.natAsList⟩
  apply stock_of_listPoly
  unfold prepare wires countCutoff countPrecision countTickets
  simp only [pow_two]
  fun_prop

private theorem all_counts_le (z lam n chi k lgN : ℕ) (hZ : 2 ≤ z)
    (hLam : lam ≤ z) (hn : n ≤ z) (hchi : chi ≤ z) (hk : k ≤ z) (hN : lgN ≤ z) :
    let d := lgN*(n*k)
    let T := countCutoff lam chi
    let r := countPrecision lam T
    n ≤ z^12 ∧ d ≤ z^12 ∧ T ≤ z^12 ∧ r ≤ z^12 ∧ countTickets lam r ≤ z^12 ∧
      k+lam ≤ z^12 ∧ d+n*lam+lam ≤ z^12 := by
  have grow {j k : ℕ} (h : j ≤ k) : z^j ≤ z^k := Nat.pow_le_pow_right (by omega) h
  have h1 {j : ℕ} (h : 1 ≤ j) : z ≤ z^j := by simpa only [pow_one] using grow h
  have h2 {j : ℕ} (h : 2 ≤ j) : 2 ≤ z^j := hZ.trans (h1 (by omega))
  have h3 : 3 ≤ z^2 := by nlinarith
  have h12 : 12 ≤ z^4 := by
    have h := Nat.pow_le_pow_left hZ 4
    exact (by decide : 12 ≤ 2^4).trans h
  have d : lgN*(n*k) ≤ z^3 := (Nat.mul_le_mul hN (Nat.mul_le_mul hn hk)).trans_eq (by ring)
  have t : countCutoff lam chi ≤ z^5 := by
    unfold countCutoff
    have hChi := Nat.pow_le_pow_left hchi 2
    have h := hChi.trans (grow (by decide : 2 ≤ 3))
    have hL := hLam.trans (h1 (by decide : 1 ≤ 3))
    calc
      _ ≤ 3*z^3 := by omega
      _ ≤ z^2*z^3 := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
  have r : countPrecision lam (countCutoff lam chi) ≤ z^9 := by
    unfold countPrecision
    have hL := hLam.trans (h1 (by decide : 1 ≤ 5))
    have hP : 1 ≤ z^5 := by have := h2 (by decide : 2 ≤ 5); omega
    calc
      _ ≤ 12*z^5 := by omega
      _ ≤ z^4*z^5 := Nat.mul_le_mul_right _ h12
      _ = _ := by ring
  have b : countTickets lam (countPrecision lam (countCutoff lam chi)) ≤ z^11 := by
    unfold countTickets
    have hL := hLam.trans (h1 (by decide : 1 ≤ 9))
    calc
      _ ≤ 3*z^9 := by omega
      _ ≤ z^2*z^9 := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
  have hkl : k+lam ≤ z^2 := by nlinarith
  have hraw : lgN*(n*k)+n*lam+lam ≤ z^5 := by
    have hP : n*lam ≤ z^3 := (Nat.mul_le_mul hn hLam).trans ((by rw [← pow_two]; exact grow (by decide)) : z*z ≤ z^3)
    have hL := hLam.trans (h1 (by decide : 1 ≤ 3))
    calc
      _ ≤ 3*z^3 := by omega
      _ ≤ z^2*z^3 := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
  exact ⟨hn.trans (h1 (by decide)),d.trans (grow (by decide)),t.trans (grow (by decide)),
    r.trans (grow (by decide)),b.trans (grow (by decide)),hkl.trans (grow (by decide)),hraw.trans (grow (by decide))⟩

/-- Every numeric sampler parameter of the explicit finite skEnc can be assembled in
polynomial time directly from the mission's original secret-encryption argument code. -/
theorem sourcePreparedSkEnc_poly (P : Params) (c : ℕ) (hP : P.Valid c) :
    PolyTimeOn skEncInputCode (fun a => (sourcePreparedSkEnc P a).code) := by
  have hN : PolyTimeOn rawParams (fun a => encBin (P.n a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hQ : PolyTimeOn rawParams (fun a => encBin (P.q a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hChi : PolyTimeOn rawParams (fun a => encBin (P.chi a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hChit : PolyTimeOn rawParams (fun a => encBin (P.chit a.1 a.2)) := hP.2.2.1 _ (by simp)
  have hB : PolyTimeOn rawParams (fun a => encBin (P.B a.1 a.2)) := hP.2.2.1 _ (by simp)
  obtain ⟨degree,hNSize⟩ := hP.2.1
  let base (a : ℕ × ℕ) := (rawParams a).length+2
  obtain ⟨cQ,hcQ⟩ := hQ.outputLength_le_pow_of_inputLength_le_pow base 1
    (fun _ => by dsimp [base]; omega) (fun _ => by simp [base])
  obtain ⟨fN,hfN,eqN⟩ := hN
  obtain ⟨fQ,hfQ,eqQ⟩ := hQ
  obtain ⟨fChi,hfChi,eqChi⟩ := hChi
  obtain ⟨fChit,hfChit,eqChit⟩ := hChit
  obtain ⟨fB,hfB,eqB⟩ := hB
  let e := 1+degree+cQ+(degree+2)*degree
  let clock (w : Str) := encNat ((w.length+2)^(e*12))
  refine ⟨prepare fN fQ fChi fChit fB clock,prepare_poly _ _ _ _ _ _ hfN hfQ hfChi hfChit hfB
    (polyTimeComputable_encNat_padded_length_pow (e*12)),?_⟩
  rintro ⟨lam,N,crs,msk,i,mu⟩
  let a : SkEncInput := (lam,N,crs,msk,i,mu)
  let x := skEncInputCode a
  let t := base (lam,N)
  let z := t^e
  have ht : 2 ≤ t := by dsimp [t,base]; omega
  have htz : t ≤ z := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t) (by dsimp [e]; omega : 1 ≤ e)
  have htL : lam+Nat.clog 2 N+2 ≤ t := by
    have h : Nat.clog 2 N ≤ (encBin N).length := by simpa using clog_decBin_le_length (encBin N)
    simp only [t,base,rawParams,BeyondDS.tup_length_eq,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,encNat,List.length_append,List.length_replicate]
    omega
  have hX : t ≤ x.length+2 := by
    simp only [t,base,rawParams,x,a,skEncInputCode,BeyondDS.tup_length_eq,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    omega
  let n := if N=0 then 0 else P.n lam N
  let chi := if N=0 then 0 else P.chi lam N
  have hnb : n ≤ t^degree := by
    dsimp only [n]
    split
    · exact Nat.zero_le _
    · apply (hNSize _ _ (by omega)).1.trans
      exact Nat.pow_le_pow_left htL _
  have hchi : chi ≤ z := by
    dsimp only [chi]
    split
    · exact Nat.zero_le _
    · have hNPos : 1 ≤ N := by omega
      have hn' : P.n lam N ≤ t^degree := (hNSize _ _ hNPos).1.trans (Nat.pow_le_pow_left htL _)
      have hn2 : P.n lam N+2 ≤ t^(degree+2) := by
        have ho : 1 ≤ t^degree := Nat.one_le_pow _ _ (by omega)
        have ht2 : 3 ≤ t^2 := by nlinarith
        calc
          _ ≤ 3*t^degree := by omega
          _ ≤ t^2*t^degree := Nat.mul_le_mul_right _ ht2
          _ = _ := by ring
      calc
        _ ≤ (P.n lam N+2)^degree := (hNSize _ _ hNPos).2
        _ ≤ (t^(degree+2))^degree := Nat.pow_le_pow_left hn2 _
        _ ≤ z := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)
  have hq : Nat.clog 2 (P.q lam N) ≤ z := by
    have hp : Nat.clog 2 (P.q lam N) ≤ (encBin (P.q lam N)).length := by
      simpa using clog_decBin_le_length (encBin (P.q lam N))
    exact (hp.trans (hcQ (lam,N))).trans (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega))
  have hn : n ≤ z := hnb.trans (Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega))
  have hzC : z^12 ≤ (clock x).length := by
    have h : (t^e)^12 ≤ (x.length+2)^(e*12) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_left hX _
    have hl : (clock x).length = (x.length+2)^(e*12)+1 := by simp [clock,encNat]
    rw [hl]
    exact h.trans (Nat.le_succ _)
  obtain ⟨hnC,hdC,hTC,hrC,hbC,hkc,hraw⟩ := all_counts_le z lam n chi
    (Nat.clog 2 (P.q lam N)) (Nat.clog 2 N) (by omega) (by omega) hn hchi hq (by omega)
  have eN : fN (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.n lam N) := eqN (lam,N)
  have eQ : fQ (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.q lam N) := eqQ (lam,N)
  have eChi : fChi (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.chi lam N) := eqChi (lam,N)
  have eChit : fChit (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.chit lam N) := eqChit (lam,N)
  have eB : fB (BeyondDS.tup [encNat lam,encBin N]) = encBin (P.B lam N) := eqB (lam,N)
  change prepare fN fQ fChi fChit fB clock x = (sourcePreparedSkEnc P a).code
  simp only [prepare,show BeyondDS.untup x = [encNat lam,encBin N,crs,msk,encBin i,mu] by simp [x,a,skEncInputCode],
    List.getD_cons_zero,List.getD_cons_succ,BeyondDS.decNat_encNat_checked,decBin_encBin_checked,
    eN,eQ,eChi,eChit,eB]
  rw [cappedUnary_exact _ _ (hnC.trans hzC),cappedUnary_exact _ _ (hdC.trans hzC),
    cappedUnary_exact _ _ (hTC.trans hzC),cappedUnary_exact _ _ (hrC.trans hzC),
    cappedUnary_exact _ _ (hbC.trans hzC),cappedPow2_exact _ _ (hkc.trans hzC),
    cappedUnary_exact _ _ (hraw.trans hzC)]
  rfl

/-- Explicit finite secret-key encryption for the source Construction 4.6 parameterization.
The finite laws use the same field layout, garbled output, nonce and mask as the published algorithm. -/
noncomputable def construction46FiniteSkEnc (P : Params) (K : Str → RestrictedDec.Circuit) (F : SEPRF)
    (G : Garb) : SkEncInput → PMF Str :=
  construction46SkEncFromHardwire K F G (preparedHardwireLaw (sourcePreparedSkEnc P))

theorem pptSampler_construction46FiniteSkEnc (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (F : SEPRF) (hF : F.Efficient) (G : Garb) (hG : G.Efficient) :
    PPTSampler skEncInputCode (construction46FiniteSkEnc P K F G) := by
  exact pptSampler_construction46SkEncFromHardwire K hK.1 F hF G hG _
    (pptSampler_preparedHardwireLaw _ (sourcePreparedSkEnc_poly P c hP))

end PPSLattice.FiniteCoins
end FILE_ActualSkEnc

section FILE_ActualSkEncApprox
open QAlgorithms.Complexity
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PPSLattice.FiniteCoins

private theorem typedHardwire_approx (a : SkEncInput) (n q d lam : ℕ)
    (s₁ s₂ : PMF (Fin n → ZMod q)) (e₁ e₂ : PMF (Fin d → ZMod q))
    (P₁ P₂ : PMF (Matrix (Fin n) (Fin lam) (ZMod q)))
    (et₁ et₂ tg₁ tg₂ : PMF (Fin lam → ZMod q)) (r₁ r₂ : PMF (Fin (d+n*lam+lam) → ℕ))
    (εS εE εP εT εG εR : ℝ≥0∞)
    (hS : EventApprox s₁ s₂ εS) (hE : EventApprox e₁ e₂ εE) (hP : EventApprox P₁ P₂ εP)
    (hT : EventApprox et₁ et₂ εT) (hG : EventApprox tg₁ tg₂ εG) (hR : EventApprox r₁ r₂ εR) :
    EventApprox (typedHardwireLaw a n q d lam s₁ e₁ P₁ et₁ tg₁ r₁)
      (typedHardwireLaw a n q d lam s₂ e₂ P₂ et₂ tg₂ r₂) (εS+(εE+(εP+(εT+(εG+εR))))) := by
  unfold typedHardwireLaw
  exact hS.bind fun _ => hE.bind fun _ => hP.bind fun _ => hT.bind fun _ =>
    hG.bind fun _ => hR.map _

private theorem idealSkEnc_eq_typed (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N)))
    (msk : Str) (i : ℕ) (mu : Str) [NeZero (P.q lam N)] :
    let q := P.q lam N
    let n := P.n lam N
    let m := P.m lam N
    let d := Nat.clog 2 N*m
    let R := 2^(Nat.clog 2 q+lam)/q
    let a : SkEncInput := (lam,N,encMat q A,msk,i,mu)
    (construction46 P K sC H F G).skEnc lam N (encMat q A) msk i mu =
      construction46SkEncFromHardwire K F G (fun _ =>
        typedHardwireLaw a n q d lam (iidVec (uniformZq q) n) (iidVec (dGaussZq q (P.chi lam N)) d)
          (uniformMat q n lam)
          (iidVec ((unifInt ⌊Real.sqrt m * (P.chit lam N : ℝ)⌋₊).map (fun z : ℤ => (z : ZMod q))) lam)
          (iidVec (tgLaw q (P.B lam N)) lam)
          (iidVec (MinSumClust.unifOr (Finset.range R) 0) (d+n*lam+lam))) a := by
  simp only [construction46SkEncFromHardwire,typedHardwireLaw,construction46,
    PMF.bind_bind,PMF.bind_map,Function.comp_def,decMat_encMat_checked,assembleHardwiredWords_eq_figCode]

/-- A finite ciphertext from the actual implemented Construction 4.6 differs in every event
from its ideal-law ciphertext by at most one dyadic error per field, with nine for a Gaussian
coordinate. The CRS is an arbitrary canonical matrix code and the master-key string is arbitrary. -/
theorem construction46FiniteSkEnc_eventApprox (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (lam N : ℕ) (hN : 1 ≤ N) (hGuard : 4*P.B lam N+3 < P.q lam N)
    (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N)))
    (msk : Str) (i : ℕ) (mu : Str) :
    let n := P.n lam N
    let d := Nat.clog 2 N*P.m lam N
    EventApprox (construction46FiniteSkEnc P K F G (lam,N,encMat (P.q lam N) A,msk,i,mu))
      ((construction46 P K sC H F G).skEnc lam N (encMat (P.q lam N) A) msk i mu)
      ((↑(n+10*d+2*n*lam+3*lam) : ℝ≥0∞)*coinError lam) := by
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let d := Nat.clog 2 N*m
  let χ := P.chi lam N
  let χt := P.chit lam N
  let B := P.B lam N
  let R := 2^(Nat.clog 2 q+lam)/q
  let T := 2*χ^2+lam
  let r := 4*(lam+T+1)
  let w := 2*r+lam
  let a : SkEncInput := (lam,N,encMat q A,msk,i,mu)
  let p : PreparedSkEnc := ⟨lam,q,n,m,d,χ,χt,B,T,r,w,R⟩
  obtain ⟨hq,hn,hχ⟩ := hP.1 lam N hN
  let : NeZero q := ⟨hq.ne_zero⟩
  have hR : 0 < R := Nat.div_pos
    ((Nat.le_pow_clog (by decide : 1 < 2) q).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)))
    hq.pos
  let : NeZero R := ⟨Nat.ne_of_gt hR⟩
  have hPrep : sourcePreparedSkEnc P a = p := by
    simp only [sourcePreparedSkEnc,a,if_neg (by omega : N ≠ 0)]
    rfl
  have hFinite := preparedHardwireLaw_eq_typed (sourcePreparedSkEnc P) a
    (show (sourcePreparedSkEnc P a).q ≠ 0 by rw [hPrep]; exact hq.ne_zero)
  change preparedHardwireLaw (sourcePreparedSkEnc P) a = _ at hFinite
  rw [hPrep] at hFinite
  have hU : EventApprox ((finiteNatural q lam).map (fun z : ℕ => (z : ZMod q))) (uniformZq q) (coinError lam) :=
    (finiteNatural_approx_raw q lam).map _
  have hE : EventApprox ((finiteGaussian χ T r w).map (fun z : ℤ => (z : ZMod q)))
      (dGaussZq q χ) (9*coinError lam) := by
    exact (finiteGaussian_approx χ T lam (show 1 ≤ χ from hχ) (by dsimp [T]; omega) (by dsimp [T]; omega)).map _
  have hMat : EventApprox (finiteMatrix q lam n lam) (uniformMat q n lam)
      ((n:ℝ≥0∞)*((lam:ℝ≥0∞)*coinError lam)) := by
    apply EventApprox.weaken_here (finiteMatrix_approx q lam n lam)
    rw [mul_assoc]
    apply mul_le_mul' le_rfl
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hb : (q:ℝ) ≤ (2:ℝ)^(Nat.clog 2 q) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) q
    rw [pow_add]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 2^lam))
  have hSm := ((finiteSmudging_approx m χt lam).map (fun z : ℤ => (z : ZMod q))).iidVec_bound lam
  have hTag : EventApprox (finiteGuardTag q B lam) (tgLaw q B) (coinError lam) := by
    simpa [coinError] using (finiteGuardTag_approx (q:=q) (B:=B) (lam:=lam) hGuard)
  have hPad : EventApprox (finiteNatural R lam) (MinSumClust.unifOr (Finset.range R) 0) (coinError lam) :=
    finiteNatural_approx_raw R lam
  have hWord := typedHardwire_approx a n q d lam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hU.iidVec_bound n) (hE.iidVec_bound d) hMat hSm (hTag.iidVec_bound lam) (hPad.iidVec_bound (d+n*lam+lam))
  have hSum : (n:ℝ≥0∞)*coinError lam+((d:ℝ≥0∞)*(9*coinError lam)+
      ((n:ℝ≥0∞)*((lam:ℝ≥0∞)*coinError lam)+((lam:ℝ≥0∞)*coinError lam+
        ((lam:ℝ≥0∞)*coinError lam+((d+n*lam+lam:ℕ):ℝ≥0∞)*coinError lam)))) =
      ((↑(n+10*d+2*n*lam+3*lam) : ℝ≥0∞)*coinError lam) := by
    push_cast
    ring
  have hIdeal := idealSkEnc_eq_typed P K sC H F G lam N A msk i mu
  change EventApprox (construction46FiniteSkEnc P K F G a) _ _
  rw [hIdeal,construction46FiniteSkEnc,construction46SkEncFromHardwire,construction46SkEncFromHardwire,
    hFinite,← hSum]
  exact hWord.bind_input _

/-- The ideal Figure 1 sampling law before compilation or garbling, retaining the actual
hardwired code. -/
noncomputable def idealFigureCodeLaw (P : Params) (lam N : ℕ)
    (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N)))
    (i : ℕ) (mu : Str) : PMF Str :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let d := Nat.clog 2 N*m
  let R := 2^(Nat.clog 2 q+lam)/q
  (iidVec (uniformZq q) n).bind fun s =>
    (iidVec (dGaussZq q (P.chi lam N)) d).bind fun e =>
      (uniformMat q n lam).bind fun Pm =>
        (iidVec ((unifInt ⌊Real.sqrt m * (P.chit lam N : ℝ)⌋₊).map (fun z : ℤ => (z : ZMod q))) lam).bind fun et =>
          (iidVec (tgLaw q (P.B lam N)) lam).bind fun tg =>
            (iidVec (MinSumClust.unifOr (Finset.range R) 0) (d+n*lam+lam)).map fun r =>
              figCode lam N n q A s e Pm et tg i mu (List.ofFn r)

/-- The same finite encryption error holds before compilation, which allows an external
garbling oracle to supply the circuit garbling. -/
theorem construction46FiniteHardwire_eventApprox (P : Params) (c : ℕ) (hP : P.Valid c)
    (lam N : ℕ) (hN : 1 ≤ N) (hGuard : 4*P.B lam N+3 < P.q lam N)
    (A : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N)))
    (msk : Str) (i : ℕ) (mu : Str) :
    let n := P.n lam N
    let d := Nat.clog 2 N*P.m lam N
    EventApprox (preparedHardwireLaw (sourcePreparedSkEnc P) (lam,N,encMat (P.q lam N) A,msk,i,mu))
      (idealFigureCodeLaw P lam N A i mu)
      ((↑(n+10*d+2*n*lam+3*lam) : ℝ≥0∞)*coinError lam) := by
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let d := Nat.clog 2 N*m
  let χ := P.chi lam N
  let χt := P.chit lam N
  let B := P.B lam N
  let R := 2^(Nat.clog 2 q+lam)/q
  let T := 2*χ^2+lam
  let r := 4*(lam+T+1)
  let w := 2*r+lam
  let a : SkEncInput := (lam,N,encMat q A,msk,i,mu)
  let p : PreparedSkEnc := ⟨lam,q,n,m,d,χ,χt,B,T,r,w,R⟩
  obtain ⟨hq,hn,hχ⟩ := hP.1 lam N hN
  let : NeZero q := ⟨hq.ne_zero⟩
  have hR : 0 < R := Nat.div_pos
    ((Nat.le_pow_clog (by decide : 1 < 2) q).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ _)))
    hq.pos
  let : NeZero R := ⟨Nat.ne_of_gt hR⟩
  have hPrep : sourcePreparedSkEnc P a = p := by
    simp only [sourcePreparedSkEnc,a,if_neg (by omega : N ≠ 0)]
    rfl
  have hFinite := preparedHardwireLaw_eq_typed (sourcePreparedSkEnc P) a
    (show (sourcePreparedSkEnc P a).q ≠ 0 by rw [hPrep]; exact hq.ne_zero)
  change preparedHardwireLaw (sourcePreparedSkEnc P) a = _ at hFinite
  rw [hPrep] at hFinite
  have hU : EventApprox ((finiteNatural q lam).map (fun z : ℕ => (z : ZMod q))) (uniformZq q) (coinError lam) :=
    (finiteNatural_approx_raw q lam).map _
  have hE : EventApprox ((finiteGaussian χ T r w).map (fun z : ℤ => (z : ZMod q)))
      (dGaussZq q χ) (9*coinError lam) := by
    exact (finiteGaussian_approx χ T lam (show 1 ≤ χ from hχ) (by dsimp [T]; omega) (by dsimp [T]; omega)).map _
  have hMat : EventApprox (finiteMatrix q lam n lam) (uniformMat q n lam)
      ((n:ℝ≥0∞)*((lam:ℝ≥0∞)*coinError lam)) := by
    apply EventApprox.weaken_here (finiteMatrix_approx q lam n lam)
    rw [mul_assoc]
    apply mul_le_mul' le_rfl
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hb : (q:ℝ) ≤ (2:ℝ)^(Nat.clog 2 q) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) q
    rw [pow_add]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 2^lam))
  have hSm := ((finiteSmudging_approx m χt lam).map (fun z : ℤ => (z : ZMod q))).iidVec_bound lam
  have hTag : EventApprox (finiteGuardTag q B lam) (tgLaw q B) (coinError lam) := by
    simpa [coinError] using (finiteGuardTag_approx (q:=q) (B:=B) (lam:=lam) hGuard)
  have hPad : EventApprox (finiteNatural R lam) (MinSumClust.unifOr (Finset.range R) 0) (coinError lam) :=
    finiteNatural_approx_raw R lam
  have hWord := typedHardwire_approx a n q d lam _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (hU.iidVec_bound n) (hE.iidVec_bound d) hMat hSm (hTag.iidVec_bound lam) (hPad.iidVec_bound (d+n*lam+lam))
  have hSum : (n:ℝ≥0∞)*coinError lam+((d:ℝ≥0∞)*(9*coinError lam)+
      ((n:ℝ≥0∞)*((lam:ℝ≥0∞)*coinError lam)+((lam:ℝ≥0∞)*coinError lam+
        ((lam:ℝ≥0∞)*coinError lam+((d+n*lam+lam:ℕ):ℝ≥0∞)*coinError lam)))) =
      ((↑(n+10*d+2*n*lam+3*lam) : ℝ≥0∞)*coinError lam) := by
    push_cast
    ring
  change EventApprox (preparedHardwireLaw (sourcePreparedSkEnc P) a) _ _
  rw [hFinite,← hSum]
  have hIdeal : typedHardwireLaw a n q d lam
      (iidVec (uniformZq q) n) (iidVec (dGaussZq q χ) d) (uniformMat q n lam)
      (iidVec ((unifInt ⌊Real.sqrt m * (χt : ℝ)⌋₊).map (fun z : ℤ => (z : ZMod q))) lam)
      (iidVec (tgLaw q B) lam) (iidVec (MinSumClust.unifOr (Finset.range R) 0) (d+n*lam+lam)) =
      idealFigureCodeLaw P lam N A i mu := by
    unfold typedHardwireLaw idealFigureCodeLaw
    change (iidVec (uniformZq q) n).bind _ = (iidVec (uniformZq q) n).bind _
    apply congrArg (PMF.bind (iidVec (uniformZq q) n))
    funext s
    apply congrArg (PMF.bind (iidVec (dGaussZq q χ) d))
    funext e
    apply congrArg (PMF.bind (uniformMat q n lam))
    funext Pm
    apply congrArg (PMF.bind (iidVec ((unifInt ⌊Real.sqrt m * (χt : ℝ)⌋₊).map (fun z : ℤ => (z : ZMod q))) lam))
    funext et
    apply congrArg (PMF.bind (iidVec (tgLaw q B) lam))
    funext tg
    apply congrArg (fun f => (iidVec (MinSumClust.unifOr (Finset.range R) 0) (d+n*lam+lam)).map f)
    funext r
    exact assembleHardwiredWords_eq_figCode lam N n q m A i mu msk s e Pm et tg (List.ofFn r)
  rw [← hIdeal]
  exact hWord

end PPSLattice.FiniteCoins
end FILE_ActualSkEncApprox

section FILE_Hybrid56FiniteReply
set_option autoImplicit false
set_option maxHeartbeats 2300000

open QAlgorithms.Complexity
open scoped ENNReal BigOperators

namespace PPSLattice

/-- Per-call error in the encryption or key law composes through the exact
nonce-aborting game, with one allowance per adversarial activation. -/
private theorem finiteAbort_approx (E E' : PPS) (A : RestrictedDec.Adversary) (lam N istar : ℕ)
    (crs msk : Str) (payload : Bool) (reject : Str → Bool) (ε : ℝ≥0∞)
    (hEnc : ∀ i mu, i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = lam →
      EventApprox (E.skEnc lam N crs msk i mu) (E'.skEnc lam N crs msk i mu) ε)
    (hKey : ∀ S, S ⊆ Finset.Icc 1 N → ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) →
      EventApprox (E.kgen lam N crs msk S) (E'.kgen lam N crs msk S) ε)
    (fuel : ℕ) (s input : Str) :
    EventApprox (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel s input)
      (ppsRunAbortQuery E' A lam N crs msk istar payload reject fuel s input) (fuel*ε) := by
  induction fuel generalizing s input with
  | zero => exact EventApprox.refl _ _
  | succ fuel ih =>
    simp only [ppsRunAbortQuery]
    apply EventApprox.bind_kernel
    intro r
    have hGap : ((fuel+1 : ℕ) : ℝ≥0∞)*ε = ε+(fuel : ℝ≥0∞)*ε := by
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    cases decPMove r.2 with
    | guess b => exact EventApprox.refl _ _
    | query i mu =>
      by_cases ha : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos ha,hGap]
        apply (hEnc i mu ha.1 ha.2.1 ha.2.2).bind
        intro ct
        by_cases hr : reject ct = true
        · simp only [if_pos hr]
          exact EventApprox.refl _ _
        · simp only [if_neg hr]
          exact ih r.1 ct
      · simp only [if_neg ha,hGap]
        exact FiniteCoins.EventApprox.weaken_here (ih r.1 []) (by rw [add_comm]; exact le_self_add)
    | setS S =>
      by_cases ha : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos ha,hGap]
        exact FiniteCoins.EventApprox.weaken_here ((hKey S ha.1 ha.2).bind_input _) le_self_add
      · simp only [if_neg ha]
        exact EventApprox.refl _ _

/-- Fixed LWE challenge continuation with exact garbling and equivocation calls
and finite samplers for the normal ciphertexts and the raw challenge key. -/
noncomputable def hybrid56FiniteAfterCRS (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam N istar : ℕ)
    (state nonce crs muA : Str) (z : HalfProjection P lam N) : PMF Bool :=
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let L := c46L P sC G lam N
  let E := { construction46 P K sC H F G with
    skEnc := fun lam N crs msk i mu => FiniteCoins.construction46FiniteSkEnc P K F G (lam,N,crs,msk,i,mu) }
  (G.setup lam (sC lam N n q) (c46InLen P lam N)).bind fun gk =>
    (F.sim1 lam L nonce).bind fun eqKey =>
      (AvgPHETH.uniformDist L).bind fun maskedChallenge =>
        let mat := decMat q n (Nat.clog 2 N*m) crs
        let inp (S : Finset ℕ) := encMat q (H.evalF q n m (Nat.clog 2 N) mat (memCircuit N S))
        let keyLaw := middleKeyLaw G F eqKey gk maskedChallenge inp (G.inpGarb gk ∘ inp)
          (hybrid56FiniteRaw P H payload lam N istar crs muA z)
        runMiddleHybrid E A lam N crs (BeyondDS.tup [eqKey,gk]) istar payload nonce
          keyLaw (A.p.eval lam) state (BeyondDS.tup [crs,BeyondDS.tup [nonce,maskedChallenge]])

noncomputable def hybrid56PerCallError (P : Params) (lam N : ℕ) : ℝ≥0∞ :=
  let n := P.n lam N
  let a := Nat.clog 2 N*P.m lam N
  ((n+10*a+2*n*lam+3*lam : ℕ) : ℝ≥0∞)*FiniteCoins.coinError lam

private theorem hybrid56FiniteAfterCRS_approx (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam N istar : ℕ)
    (state nonce muA : Str)
    (mat : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N)))
    (z : HalfProjection P lam N) (hN : 1 ≤ N) (hGuard : 4*P.B lam N+3 < P.q lam N) :
    let crs := encMat (P.q lam N) mat
    EventApprox (hybrid56FiniteAfterCRS P K sC H F G payload A lam N istar state nonce crs muA z)
      (hybrid56AfterCRS P K sC H F G payload A lam N istar state nonce crs
        (ppsLWEProjectionRaw P H payload lam N istar crs muA z))
      (((A.p.eval lam : ℕ) : ℝ≥0∞)*hybrid56PerCallError P lam N) := by
  unfold hybrid56FiniteAfterCRS hybrid56AfterCRS
  dsimp only
  apply EventApprox.bind_kernel
  intro gk
  apply EventApprox.bind_kernel
  intro eqKey
  apply EventApprox.bind_kernel
  intro maskedChallenge
  unfold runMiddleHybrid
  apply finiteAbort_approx
  · intro i mu hi hne hlen
    exact FiniteCoins.construction46FiniteSkEnc_eventApprox P c hP K sC H F G lam N hN hGuard mat
      (BeyondDS.tup [eqKey,gk]) i mu
  · intro S hS hAdmissible
    unfold middleKeyLaw
    apply EventApprox.bind_input
    apply FiniteCoins.EventApprox.weaken_here (hybrid56FiniteRaw_approx P H payload lam N istar
      (encMat (P.q lam N) mat) muA z S hGuard)
    unfold hybrid56PerCallError
    dsimp only
    gcongr <;> omega

noncomputable def hybrid56FiniteReply (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ)
    (r : Str × Str) (ab : Hybrid56Input P lam r) : PMF Bool :=
  let args := BeyondDS.untup r.2
  let oldN := decBin (args.getD 0 [])
  let N := stage56Choice r
  let i := decBin (args.getD 1 [])
  let muA := args.getD 2 []
  if i ∈ Finset.Icc 1 oldN ∧ (payload = true → muA.length = lam) then
    (AvgPHETH.uniformDist lam).bind fun nonce =>
      let w := liftHybrid56Challenge P payload lam N i (lweSplit _ _ _ _ ab)
      hybrid56FiniteAfterCRS P K sC H F G payload A lam N i r.1 nonce w.1 muA w.2
  else PMF.uniformOfFintype Bool

/-- Pointwise approximation of the exact adapter response by the finite
continuation. The incoming LWE wire and all admissibility checks are shared. -/
theorem hybrid56FiniteReply_approx (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ)
    (r : Str × Str) (ab : Hybrid56Input P lam r)
    (hGuard : 4*P.B lam (stage56Choice r)+3 < P.q lam (stage56Choice r)) :
    EventApprox (hybrid56FiniteReply P K sC H F G payload A lam r ab)
      (hybrid56IdealReply P K sC H F G payload A lam r ab)
      (((A.p.eval lam : ℕ) : ℝ≥0∞)*hybrid56PerCallError P lam (stage56Choice r)) := by
  unfold hybrid56FiniteReply hybrid56IdealReply
  dsimp only
  split
  · apply EventApprox.bind_kernel
    intro nonce
    let N := stage56Choice r
    let i := decBin ((BeyondDS.untup r.2).getD 1 [])
    let muA := (BeyondDS.untup r.2).getD 2 []
    let Pairs := lweSplit (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N) lam ab
    let mat := Pairs.1+kronG (P.q lam N) (P.n lam N) (P.m lam N) (Nat.clog 2 N) (encvec N i)
    let w := liftHybrid56Challenge P payload lam N i Pairs
    exact hybrid56FiniteAfterCRS_approx P c hP K sC H F G payload A lam N i r.1 nonce muA mat
      w.2 (le_max_left _ _) hGuard
  · exact EventApprox.refl _ _

end PPSLattice
end FILE_Hybrid56FiniteReply

section FILE_Hybrid56AffineCodec
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace PPSLattice.Hybrid56NativeWire

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open PPSLattice.GadgetMatrixMachine
open PPSLattice.NativeNandMachine (matRows)
open PPSLattice.ReactiveTape (nativeField)

def vecDecode (x : ℕ × Str × Str) : List ℕ :=
  (MatrixResidueCodec.decode (x.1,[false],x.2.1,x.2.2)).getD 0 []

theorem vecDecode_poly : Poly vecDecode := by
  have h := Poly.comp (f:=MatrixResidueCodec.decode) MatrixResidueCodec.poly_decode
    (show Poly (fun x : ℕ × Str × Str => (x.1,[false],x.2.1,x.2.2)) by fun_prop)
  exact Poly.list_getD_comp [] h (Automatic.Poly.const 0)

theorem vecDecode_encVec {q n : ℕ} [NeZero q] (c : Str) (hc : c.length = n)
    (v : Fin n → ZMod q) :
    vecDecode (q,c,encVec q v) = List.ofFn (fun i => (v i).val) := by
  have hEq : encMat q (Matrix.of (fun _ : Fin 1 => v)) = encVec q v := by
    simp [encMat,List.ofFn_succ]
    rfl
  unfold vecDecode
  dsimp only
  rw [← hEq,MatrixResidueCodec.decode_matrix _ [false] c rfl hc,List.ofFn_succ]
  rfl

/-- The input is the bounded clocks and canonical encodings of the three LWE
blocks, homomorphic output, supplied message, and the sampled finite lanes. -/
def affineCodeRun (x : Str) : Str :=
  let q := decBin (nativeField 0 x)
  let rn := nativeField 1 x
  let rm := nativeField 2 x
  let ra := nativeField 3 x
  let rb := nativeField 4 x
  let HS := MatrixResidueCodec.decode (q,ra,rm,nativeField 5 x)
  let Pm := MatrixResidueCodec.decode (q,rn,rb,nativeField 6 x)
  let c := vecDecode (q,ra,nativeField 7 x)
  let u := vecDecode (q,rb,nativeField 8 x)
  let mu := nativeField 9 x
  let lanes := nativeField 10 x
  let tg := vecDecode (q,rb,nativeField 0 lanes)
  let et := vecDecode (q,rb,nativeField 0 (nativeField 1 lanes))
  let pad := (BeyondDS.untup (nativeField 1 (nativeField 1 lanes))).map decBin
  affineWire ((q,rn,rm,rb,HS,Pm,c),(u,et,tg),mu,pad)

private theorem field_poly (i : ℕ) : Poly (nativeField i) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)

private theorem decBin_poly' : Poly decBin :=
  (show Poly PPSLattice.decBin from PPSLattice.poly_decBin)

theorem affineCodeRun_poly : Poly affineCodeRun := by
  let q (x : Str) := decBin (nativeField 0 x)
  let lane (x : Str) := nativeField 10 x
  have hLane : Poly lane := field_poly 10
  have hq : Poly q := Poly.comp (f:=decBin) decBin_poly' (field_poly 0)
  have hHS := Poly.comp (f:=MatrixResidueCodec.decode) MatrixResidueCodec.poly_decode
    (Poly.pair hq (Poly.pair (field_poly 3) (Poly.pair (field_poly 2) (field_poly 5))))
  have hPm := Poly.comp (f:=MatrixResidueCodec.decode) MatrixResidueCodec.poly_decode
    (Poly.pair hq (Poly.pair (field_poly 1) (Poly.pair (field_poly 4) (field_poly 6))))
  have hc := Poly.comp (f:=vecDecode) vecDecode_poly
    (Poly.pair hq (Poly.pair (field_poly 3) (field_poly 7)))
  have hu := Poly.comp (f:=vecDecode) vecDecode_poly
    (Poly.pair hq (Poly.pair (field_poly 4) (field_poly 8)))
  have ht := Poly.comp (f:=vecDecode) vecDecode_poly
    (Poly.pair hq (Poly.pair (field_poly 4) (Poly.comp (field_poly 0) hLane)))
  have htP := Poly.comp (field_poly 1) hLane
  have he := Poly.comp (f:=vecDecode) vecDecode_poly
    (Poly.pair hq (Poly.pair (field_poly 4) (Poly.comp (field_poly 0) htP)))
  have hList := Poly.comp (f:=BeyondDS.untup) untupleBits_poly (Poly.comp (field_poly 1) htP)
  have hPad := Poly.list_map (f:=fun (_ : Str) a => decBin a) (Poly.comp decBin_poly' Poly.snd) hList
  have hRest := Poly.pair (Poly.pair hu (Poly.pair he ht)) (Poly.pair (field_poly 9) hPad)
  have hNum := Poly.pair hq (Poly.pair (field_poly 1) (Poly.pair (field_poly 2) (Poly.pair (field_poly 4)
    (Poly.pair hHS (Poly.pair hPm hc)))))
  have hAffine := Poly.comp (f:=affineWire) affineWire_poly (Poly.pair hNum hRest)
  exact ⟨hAffine.program.congr _ (fun _ => rfl)⟩


/-- Exact coded input for the deterministic LWE key assembly. -/
def affineCodeWord (q : ℕ) (rn rm ra rb HS Pm c u mu lanes : Str) : Str :=
  BeyondDS.tup [encBin q,rn,rm,ra,rb,HS,Pm,c,u,mu,lanes]

theorem affineCodeRun_eq (P : Params) (H : HomEval) (lam N istar : ℕ)
    (crs : Str) (S : Finset ℕ) (z : HalfProjection P lam N) (mu : Str)
    (tg et : Fin lam → ZMod (P.q lam N))
    (r : Fin (Nat.clog 2 N*P.m lam N+P.n lam N*lam+lam) → ℕ)
    (rn rm ra rb : Str) (hn : rn.length = P.n lam N) (hm : rm.length = P.m lam N)
    (ha : ra.length = Nat.clog 2 N*P.m lam N) (hb : rb.length = lam)
    (hq : 1 < P.q lam N) :
    let q := P.q lam N
    let n := P.n lam N
    let m := P.m lam N
    let A := decMat q n (Nat.clog 2 N*m) crs
    let HS := H.evalFX q n m (Nat.clog 2 N) A (memCircuit N S) (encvec N istar)
    let lanes := BeyondDS.tup [encVec q tg,BeyondDS.tup [encVec q et,BeyondDS.tup (List.ofFn (fun j => encBin (r j)))]]
    affineCodeRun (affineCodeWord q rn rm ra rb (encMat q HS) (encMat q z.1)
      (encVec q z.2.1) (encVec q z.2.2) mu lanes) =
      hybrid56AffineRaw P H lam N istar crs S z mu tg et r := by
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let HS := H.evalFX q n m (Nat.clog 2 N) (decMat q n (Nat.clog 2 N*m) crs)
    (memCircuit N S) (encvec N istar)
  have hq' : 1 < q := hq
  letI : NeZero q := ⟨by omega⟩
  unfold affineCodeRun affineCodeWord nativeField
  dsimp only
  simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ]
  have hNum : decBin (encBin q) = q := by
    exact decBin_encBin_checked _
  rw [hNum]
  rw [MatrixResidueCodec.decode_matrix HS ra rm ha hm,
    MatrixResidueCodec.decode_matrix z.1 rn rb hn hb,
    vecDecode_encVec ra ha z.2.1,vecDecode_encVec rb hb z.2.2,
    vecDecode_encVec rb hb tg,vecDecode_encVec rb hb et]
  have hr : (List.ofFn (fun j => encBin (r j))).map decBin = List.ofFn r := by
    rw [List.map_ofFn]
    congr 1
    funext j
    exact decBin_encBin_checked _
  rw [hr]
  exact affineWire_eq P H lam N istar crs S z mu tg et r rn rm rb hn hm hb hq

end PPSLattice.Hybrid56NativeWire
end FILE_Hybrid56AffineCodec

section FILE_Hybrid56RawSampler
set_option autoImplicit false
set_option maxHeartbeats 2800000

namespace PPSLattice.FiniteCoins

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPSLattice.ReactiveTape (nativeField)
open PPSLattice.Hybrid56NativeWire

structure H56RawInput (P : Params) where
  lam : ℕ
  N : ℕ
  istar : ℕ
  crs : Str
  set : Finset ℕ
  challenge : HalfProjection P lam N
  mu : Str
  qGood : 1 < P.q lam N

def H56RawInput.prepared {P : Params} (p : H56RawInput P) : PreparedSkEnc :=
  let q := P.q p.lam p.N
  let n := P.n p.lam p.N
  let m := P.m p.lam p.N
  let a := Nat.clog 2 p.N*m
  ⟨p.lam,q,n,m,a,P.chi p.lam p.N,P.chit p.lam p.N,P.B p.lam p.N,
    0,0,0,2^(Nat.clog 2 q+p.lam)/q⟩

def h56RawDeterministic {P : Params} (H : HomEval) (p : H56RawInput P) : Str :=
  let q := P.q p.lam p.N
  let n := P.n p.lam p.N
  let m := P.m p.lam p.N
  let a := Nat.clog 2 p.N*m
  let rb := List.replicate p.lam false
  let ra := List.replicate a false
  let rn := List.replicate n false
  let rm := List.replicate m false
  let A := decMat q n a p.crs
  let HS := H.evalFX q n m (Nat.clog 2 p.N) A (memCircuit p.N p.set) (encvec p.N p.istar)
  BeyondDS.tup [encBin q,rn,rm,ra,rb,encMat q HS,encMat q p.challenge.1,
    encVec q p.challenge.2.1,encVec q p.challenge.2.2,p.mu]

def h56RawCode {P : Params} (H : HomEval) (p : H56RawInput P) : Str :=
  BeyondDS.tup [h56VectorCode p.prepared,h56RawDeterministic H p]

private def h56RawFinish (p : Str × Str) : Str :=
  affineCodeRun (BeyondDS.tup (BeyondDS.untup (nativeField 1 p.1) ++ [p.2]))

private theorem h56RawFinish_poly : Poly h56RawFinish := by
  have hPrefix : Poly (fun p : Str × Str => BeyondDS.untup (nativeField 1 p.1)) :=
    Poly.comp (f:=BeyondDS.untup) untupleBits_poly (Poly.list_getD_comp []
      (Poly.comp (f:=BeyondDS.untup) untupleBits_poly Poly.fst) (Automatic.Poly.const 1))
  have hLane : Poly (fun p : Str × Str => [p.2]) := by fun_prop
  have hFields := Poly.comp (f:=fun p : List Str × List Str => p.1++p.2) Poly.list_append (Poly.pair hPrefix hLane)
  exact Poly.comp (f:=affineCodeRun) affineCodeRun_poly (Poly.comp (f:=BeyondDS.tup) tupleBits_poly hFields)

private theorem h56RawFinish_eq (P : Params) (H : HomEval) (p : H56RawInput P)
    (tg et : Fin p.lam → ZMod (P.q p.lam p.N))
    (pad : Fin (Nat.clog 2 p.N*P.m p.lam p.N+P.n p.lam p.N*p.lam+p.lam) → ℕ) :
    let q := P.q p.lam p.N
    let v := BeyondDS.tup [encVec q tg,BeyondDS.tup [encVec q et,BeyondDS.tup (List.ofFn (fun j => encBin (pad j)))]]
    h56RawFinish (h56RawCode H p,v) =
      hybrid56AffineRaw P H p.lam p.N p.istar p.crs p.set p.challenge p.mu tg et pad := by
  unfold h56RawFinish h56RawCode h56RawDeterministic nativeField
  dsimp only
  simp only [BeyondDS.untup_tup_checked,List.getD_cons_succ,List.getD_cons_zero,List.cons_append,List.nil_append]
  exact affineCodeRun_eq P H p.lam p.N p.istar p.crs p.set p.challenge p.mu tg et pad _ _ _ _
    List.length_replicate List.length_replicate List.length_replicate List.length_replicate p.qGood

noncomputable def h56RawGivenMessage (P : Params) (H : HomEval) (p : H56RawInput P) : PMF Str :=
  hybrid56FiniteRaw P H true p.lam p.N p.istar p.crs p.mu p.challenge p.set

theorem pptSampler_h56RawGivenMessage (P : Params) (H : HomEval) :
    PPTSampler (h56RawCode H) (h56RawGivenMessage P H) := by
  have hExtract : PolyTimeOn (h56RawCode H) (fun p : H56RawInput P => h56VectorCode p.prepared) := by
    refine ⟨fun w => nativeField 0 w,?_,?_⟩
    · apply stock_of_listPoly
      unfold nativeField
      fun_prop
    · intro p
      simp [nativeField,h56RawCode,BeyondDS.untup_tup_checked]
  obtain ⟨M,d,hM,hEq⟩ := pptSampler_hybrid56VectorLanes
  have hLane : PPTSampler (h56RawCode H) (fun p : H56RawInput P => hybrid56VectorLanes p.prepared) :=
    pptSampler_recode _ _ _ hExtract ⟨M,d,hM,fun p => hEq p.prepared⟩
  have hFinish := pptSampler_map_code h56RawFinish h56RawFinish_poly hLane
  convert hFinish using 1
  funext p
  have hq : 1 < P.q p.lam p.N := p.qGood
  letI : NeZero p.prepared.q := ⟨by change P.q p.lam p.N ≠ 0; omega⟩
  unfold hybrid56VectorLanes h56RawGivenMessage hybrid56FiniteRaw
  rw [laneTagLaw_eq]
  unfold laneSmudgeLaw lanePadLaw
  simp only [if_true,PMF.pure_bind,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]
  let R := p.prepared.paddingRange
  let d' := Nat.clog 2 p.N*P.m p.lam p.N + P.n p.lam p.N*p.lam+p.lam
  let η := (AvgPHETH.uniformDist (Nat.clog 2 R+p.lam)).map (fun w => decBin w%R)
  have hPad : sampleLaw (p.lam,R) = η.map encBin := by simp [sampleLaw,η,PMF.map_comp,Function.comp_def]
  let tag := iidVec (finiteGuardTag (P.q p.lam p.N) (P.B p.lam p.N) p.lam) p.lam
  let noise := finiteSmudging (P.m p.lam p.N) (P.chit p.lam p.N) p.lam
  let err := (fun z : ℤ => (z : ZMod (P.q p.lam p.N)))
  change (tag.bind fun tg => (iidVec (noise.map err) p.lam).bind fun et =>
      (iidVec η d').map fun pad =>
        hybrid56AffineRaw P H p.lam p.N p.istar p.crs p.set p.challenge p.mu tg et pad) =
    (tag.bind fun tg =>
      (iidVec noise p.lam).bind fun et =>
        (iidVec (sampleLaw (p.lam,R)) d').map fun pad =>
          h56RawFinish (h56RawCode H p,
            BeyondDS.tup [encVec (P.q p.lam p.N) tg,
              BeyondDS.tup [encVec (P.q p.lam p.N) (fun i => err (et i)),BeyondDS.tup (List.ofFn pad)]]))
  apply congrArg (PMF.bind tag)
  funext tg
  rw [← map_iidVec_source noise err p.lam,PMF.bind_map]
  apply congrArg (PMF.bind (iidVec noise p.lam))
  funext et
  rw [hPad,← map_iidVec_source η encBin d',PMF.map_comp]
  apply congrArg (fun f => (iidVec η d').map f)
  funext pad
  exact (h56RawFinish_eq P H p tg (fun i => err (et i)) pad).symm

end PPSLattice.FiniteCoins
end FILE_Hybrid56RawSampler

section FILE_Hybrid56KeyChain
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPSLattice.ReactiveTape (nativeField)

@[local fun_prop] private theorem h56Field_poly (i : ℕ) : Poly (nativeField i) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)

private def h56ModeCode {P : Params} (H : HomEval) (p : Bool × H56RawInput P) : Str :=
  BeyondDS.tup [[p.1],encNat p.2.lam,h56RawCode H p.2]

private def selectMessage (w : Str × Str) : Str :=
  if (nativeField 0 w.1).headD false then
    nativeField 9 (nativeField 1 (nativeField 2 w.1))
  else w.2

private theorem selectMessage_poly : Poly selectMessage := by
  have h0 : Poly (fun w : Str × Str => (nativeField 0 w.1).headD false) := by
    simp only [List.headD_eq_getD]
    exact Poly.list_getD_comp false (Poly.comp (h56Field_poly 0) Poly.fst) (Automatic.Poly.const 0)
  unfold selectMessage
  apply Poly.ite_prop (by simpa using h0) _ Poly.snd
  fun_prop

private theorem h56MessageLaw (P : Params) (H : HomEval) :
    PPTSampler (h56ModeCode H : Bool × H56RawInput P → Str)
      (fun p => if p.1 then PMF.pure p.2.mu else AvgPHETH.uniformDist p.2.lam) := by
  let code := (h56ModeCode H : Bool × H56RawInput P → Str)
  have hLen : PolyTimeOn code (fun p => encNat p.2.lam) := by
    refine ⟨nativeField 1,stock_of_listPoly (h56Field_poly 1),?_⟩
    intro p
    simp [nativeField,h56ModeCode,code,BeyondDS.untup_tup_checked]
  have hp := pptSampler_map_code selectMessage selectMessage_poly (pptSampler_uniform_of_unary code _ hLen)
  convert hp using 1
  funext p
  unfold selectMessage code h56ModeCode h56RawCode h56RawDeterministic nativeField
  cases p.1 <;> simp [BeyondDS.untup_tup_checked,PMF.map,Function.comp_def,PMF.bind_const,PMF.bind_pure]

private def replaceMessage (w : Str) : Str :=
  let wire := nativeField 2 (nativeField 0 w)
  let header := (BeyondDS.untup (nativeField 1 wire)).take 9
  BeyondDS.tup [nativeField 0 wire,BeyondDS.tup (header++[nativeField 1 w])]

private theorem replaceMessage_poly : Poly replaceMessage := by
  have hWire := Poly.comp (h56Field_poly 2) (h56Field_poly 0)
  have hR := Poly.comp (h56Field_poly 0) hWire
  have hD := Poly.comp (f:=BeyondDS.untup) untupleBits_poly (Poly.comp (h56Field_poly 1) hWire)
  have hTake : Poly (fun w : List Str × ℕ => w.1.take w.2) := ⟨PolyProgram.listTake enc ([] : Str)⟩
  have hHeader := Poly.comp hTake (Poly.pair hD (Automatic.Poly.const 9))
  have hMu := Poly.comp (f:=fun w : Str => [w]) (by fun_prop) (h56Field_poly 1)
  have hData := Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun p : List Str × List Str => p.1++p.2) Poly.list_append (Poly.pair hHeader hMu))
  exact Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun w : Str × Str => [w.1,w.2]) (by fun_prop) (Poly.pair hR hData))

private theorem h56RawModePPT (P : Params) (H : HomEval) :
    PPTSampler (h56ModeCode H : Bool × H56RawInput P → Str) (fun (b,p) =>
      hybrid56FiniteRaw P H b p.lam p.N p.istar p.crs p.mu p.challenge p.set) := by
  let code := (h56ModeCode H : Bool × H56RawInput P → Str)
  let rawCode (p : (Bool × H56RawInput P) × Str) := h56RawCode H {p.1.2 with mu := p.2}
  let rawLaw (p : (Bool × H56RawInput P) × Str) := h56RawGivenMessage P H {p.1.2 with mu := p.2}
  have hPrep : PolyTimeOn (fun p => BeyondDS.tup [code p.1,p.2]) rawCode := by
    refine ⟨replaceMessage,stock_of_listPoly replaceMessage_poly,?_⟩
    rintro ⟨⟨b,p⟩,mu⟩
    simp [replaceMessage,nativeField,rawCode,code,h56ModeCode,h56RawCode,h56RawDeterministic,H56RawInput.prepared,BeyondDS.untup_tup_checked]
  obtain ⟨M,d,hM,hEq⟩ := pptSampler_h56RawGivenMessage P H
  have hRaw : PPTSampler (fun p => BeyondDS.tup [code p.1,p.2]) rawLaw :=
    pptSampler_recode _ _ _ hPrep ⟨M,d,hM,fun p => hEq _⟩
  have h := pptSampler_bind code _ (fun a mu => rawLaw (a,mu)) (h56MessageLaw P H) hRaw
  convert h using 1
  funext p
  rcases p with ⟨b,p⟩
  unfold rawLaw h56RawGivenMessage hybrid56FiniteRaw
  simp only [if_true,PMF.pure_bind]

structure H56KeyData (P : Params) where
  raw : H56RawInput P
  payload : Bool
  gk : Str
  equiv : Str
  masked : Str
  inp : Str

def h56KeyCode {P : Params} (H : HomEval) (p : H56KeyData P) : Str :=
  BeyondDS.tup [h56ModeCode H (p.payload,p.raw),p.gk,p.equiv,p.masked,p.inp]

noncomputable def h56KeyLaw (P : Params) (H : HomEval) (F : SEPRF) (G : Garb)
    (p : H56KeyData P) : PMF Str :=
  let x := p.raw
  (hybrid56FiniteRaw P H p.payload x.lam x.N x.istar x.crs x.mu x.challenge x.set).bind fun raw =>
    (G.sim p.gk p.inp raw).bind fun ct =>
      (F.sim2 p.equiv (xorStr p.masked ct)).map fun key => BeyondDS.tup [key,G.inpGarb p.gk p.inp]

private def h56RawSubcode (w : Str) : Str := nativeField 0 w

private def h56SimGarbCode (w : Str) : Str :=
  let x := nativeField 0 w
  BeyondDS.tup [nativeField 1 x,nativeField 4 x,nativeField 1 w]

private def h56SimEquivCode (w : Str) : Str :=
  let x := nativeField 0 w
  BeyondDS.tup [nativeField 2 x,xorStr (nativeField 3 x) (nativeField 1 w)]

private def h56AssembleKey (garbInput : Str → Str) (w : Str × Str) : Str :=
  BeyondDS.tup [w.2,garbInput (BeyondDS.tup [nativeField 1 w.1,nativeField 4 w.1])]

private theorem h56Xor_poly : Poly (fun x : Str × Str => xorStr x.1 x.2) := by
  let β := Bool × Bool
  have hX : Poly (fun a : β => xor a.1 a.2) := ⟨PolyProgram.boolXor⟩
  have hMap : Poly (fun x : Str × Str => (x.1.zip x.2).map (fun a : β => xor a.1 a.2)) :=
    Poly.list_map (f := fun (_ : Str × Str) (v : β) => xor v.1 v.2)
      (as := fun x : Str × Str => x.1.zip x.2) (Poly.comp (f := fun a : β => xor a.1 a.2) hX Poly.snd) Poly.list_zip
  refine ⟨hMap.program.congr _ ?_⟩
  rintro ⟨l,r⟩
  exact List.map_zip_eq_zipWith

private theorem h56SimGarbCode_poly : Poly h56SimGarbCode := by
  unfold h56SimGarbCode
  dsimp only
  fun_prop

private theorem h56SimEquivCode_poly : Poly h56SimEquivCode := by
  unfold h56SimEquivCode
  dsimp only
  have hx := Poly.comp (f:=fun p : Str × Str => xorStr p.1 p.2) h56Xor_poly
    (show Poly (fun w : Str => (nativeField 3 (nativeField 0 w),nativeField 1 w)) by fun_prop)
  have hHead : Poly (fun w : Str => nativeField 2 (nativeField 0 w)) := by fun_prop
  exact Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun p : Str × Str => [p.1,p.2]) (by fun_prop) (Poly.pair hHead hx))

/-- Replaying the raw challenge sampler, garbling simulator, and equivocation
simulator in order gives one finite sampler for a prepared H56 challenge key. -/
theorem pptSampler_h56Key (P : Params) (H : HomEval) (F : SEPRF) (G : Garb)
    (hf : F.Efficient) (hg : G.Efficient) :
    PPTSampler (h56KeyCode H) (h56KeyLaw P H F G) := by
  let code := (h56KeyCode H : H56KeyData P → Str)
  let prepRaw (p : H56KeyData P) := h56ModeCode H (p.payload,p.raw)
  let rawLaw (p : H56KeyData P) := hybrid56FiniteRaw P H p.payload p.raw.lam p.raw.N
    p.raw.istar p.raw.crs p.raw.mu p.raw.challenge p.raw.set
  have hRawPrep : PolyTimeOn code prepRaw := by
    refine ⟨nativeField 0,stock_of_listPoly (h56Field_poly 0),?_⟩
    intro p
    simp [nativeField,code,prepRaw,h56KeyCode,BeyondDS.untup_tup_checked]
  obtain ⟨R,pR,hR,rLaw⟩ := h56RawModePPT P H
  have hpR : PPTSampler code rawLaw := pptSampler_recode _ _ _ hRawPrep ⟨R,pR,hR,fun x => rLaw (x.payload,x.raw)⟩
  let pairedCode (p : H56KeyData P × Str) := BeyondDS.tup [code p.1,p.2]
  let gCode (p : H56KeyData P × Str) := BeyondDS.tup [p.1.gk,p.1.inp,p.2]
  have hGPrep : PolyTimeOn pairedCode gCode := by
    refine ⟨h56SimGarbCode,stock_of_listPoly h56SimGarbCode_poly,?_⟩
    intro p
    simp [h56SimGarbCode,pairedCode,gCode,code,h56KeyCode,nativeField,BeyondDS.untup_tup_checked]
  obtain ⟨M,pM,hM,mLaw⟩ := hg.2.2.2.2
  let gLaw (p : H56KeyData P) (raw : Str) := G.sim p.gk p.inp raw
  have hpG : PPTSampler pairedCode (fun p => gLaw p.1 p.2) :=
    pptSampler_recode _ _ _ hGPrep ⟨M,pM,hM,fun x => mLaw (x.1.gk,x.1.inp,x.2)⟩
  let fCode (p : H56KeyData P × Str) := BeyondDS.tup [p.1.equiv,xorStr p.1.masked p.2]
  have hFPrep : PolyTimeOn pairedCode fCode := by
    refine ⟨h56SimEquivCode,stock_of_listPoly h56SimEquivCode_poly,?_⟩
    intro p
    simp [h56SimEquivCode,pairedCode,fCode,code,h56KeyCode,nativeField,BeyondDS.untup_tup_checked]
  let fLaw (p : H56KeyData P) (ct : Str) := F.sim2 p.equiv (xorStr p.masked ct)
  obtain ⟨N,pN,hN,nLaw⟩ := hf.2.2.2
  have hpF : PPTSampler pairedCode (fun p => fLaw p.1 p.2) :=
    pptSampler_recode _ _ _ hFPrep ⟨N,pN,hN,fun x => nLaw (x.1.equiv,xorStr x.1.masked x.2)⟩
  obtain ⟨inputGarb,hInputGarb,hInp⟩ := hg.2.1
  have hG' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hInputGarb
  have hDet : Poly (h56AssembleKey inputGarb) := by
    let wCode (p : Str × Str) := BeyondDS.tup [nativeField 1 p.1,nativeField 4 p.1]
    have hCode : Poly wCode := by unfold wCode; fun_prop
    have hInput := Poly.comp (f:=inputGarb) hG' hCode
    exact Poly.comp (f:=BeyondDS.tup) tupleBits_poly
      (Poly.comp (f:=fun p : Str × Str => [p.1,p.2]) (by fun_prop) (Poly.pair Poly.snd hInput))
  have hCombined := pptSampler_map_code (h56AssembleKey inputGarb) hDet
    (pptSampler_bind code _ fLaw (pptSampler_bind code rawLaw gLaw hpR hpG) hpF)
  convert hCombined using 1
  funext p
  unfold h56KeyLaw
  have hMap : ∀ key,
      h56AssembleKey inputGarb (code p,key) = BeyondDS.tup [key,G.inpGarb p.gk p.inp] := by
    intro key
    simp [h56AssembleKey,code,h56KeyCode,nativeField,BeyondDS.untup_tup_checked,hInp (p.gk,p.inp)]
  simp [rawLaw,gLaw,fLaw,PMF.bind_bind,PMF.map_bind,hMap]

end PPSLattice.FiniteCoins
end FILE_Hybrid56KeyChain

section FILE_MembershipSemantics
open QAlgorithms.Complexity
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PPSLattice

private abbrev Gates := List (ℕ × ℕ)

private def applyNand (ws : Str) (g : ℕ × ℕ) : Str :=
  ws ++ [!(ws.getD g.1 false && ws.getD g.2 false)]

private def evalWires (x : Str) (gs : Gates) : Str := gs.foldl applyNand x

private def extG (gs gs' : Gates) : Prop := ∃ more, gs' = gs ++ more

private theorem extG_trans {g₁ g₂ g₃ : Gates} (h₁ : extG g₁ g₂) (h₂ : extG g₂ g₃) : extG g₁ g₃ := by
  obtain ⟨a,rfl⟩ := h₁
  obtain ⟨b,rfl⟩ := h₂
  exact ⟨a++b,by simp [List.append_assoc]⟩

private theorem wireLength (x : Str) (gs : Gates) : (evalWires x gs).length = x.length+gs.length := by
  unfold evalWires
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, applyNand, List.length_append,List.length_cons,List.length_nil] <;> omega

private theorem wires_ext {gs gs' : Gates} (x : Str) (h : extG gs gs') :
    ∃ suffix, evalWires x gs' = evalWires x gs ++ suffix := by
  obtain ⟨more,rfl⟩ := h
  unfold evalWires
  rw [List.foldl_append]
  generalize gs.foldl applyNand x = w
  induction more generalizing w with
  | nil => exact ⟨[],by simp⟩
  | cons g gs ih =>
    obtain ⟨s,hs⟩ := ih (applyNand w g)
    exact ⟨[!(w.getD g.1 false && w.getD g.2 false)]++s,
      by simpa [applyNand,List.append_assoc] using hs⟩

private def Ok (x : Str) (gs : Gates) (ws : List ℕ) : Prop :=
  ∀ w ∈ ws, w < (evalWires x gs).length

private def readings (x : Str) (gs : Gates) (ws : List ℕ) : Str :=
  ws.map fun j => (evalWires x gs).getD j false

private theorem ok_advance {x : Str} {gs gs' : Gates} {ws : List ℕ}
    (hOk : Ok x gs ws) (h : extG gs gs') : Ok x gs' ws := by
  obtain ⟨suffix,hs⟩ := wires_ext x h
  intro j hj
  have h := hOk j hj
  simp only [hs,List.length_append]
  omega

private theorem read_advance {x : Str} {gs gs' : Gates} {ws : List ℕ}
    (hOk : Ok x gs ws) (h : extG gs gs') :
    readings x gs' ws = readings x gs ws := by
  obtain ⟨suffix,hs⟩ := wires_ext x h
  unfold readings
  apply List.map_congr_left
  intro j hj
  rw [hs,List.getD_append _ _ _ _ (hOk j hj)]

private theorem wireAppend (x : Str) (g : Gates) (a b : ℕ) :
    evalWires x (g++[(a,b)]) = evalWires x g ++ [!((evalWires x g).getD a false && (evalWires x g).getD b false)] := by
  simp [evalWires,applyNand,List.foldl_append]

private theorem gateVal (x : Str) (g : Gates) (a b : ℕ) :
    (evalWires x (g++[(a,b)])).getD (x.length+g.length) false =
      !((evalWires x g).getD a false && (evalWires x g).getD b false) := by
  rw [wireAppend, ← wireLength x g, List.getD_append_right _ _ _ _ (by omega)]
  simp

private theorem append_gate_get {x : Str} {g : Gates} {a b j : ℕ}
    (h : j < (evalWires x g).length) :
    (evalWires x (g++[(a,b)])).getD j false = (evalWires x g).getD j false := by
  rw [wireAppend,List.getD_append _ _ _ _ h]

private theorem gateOp_correct (x : Str) (g : Gates) (a b : ℕ) (op : Bool)
    (ha : a < (evalWires x g).length) (hb : b < (evalWires x g).length) :
    let r := gateOp x.length op g a b
    extG g r.1 ∧ r.2 < (evalWires x r.1).length ∧
      (evalWires x r.1).getD r.2 false =
        (if op then ((evalWires x g).getD a false || (evalWires x g).getD b false)
          else ((evalWires x g).getD a false && (evalWires x g).getD b false)) := by
  let w := x.length+g.length
  have hw : w = (evalWires x g).length := (wireLength x g).symm
  cases op
  · change extG g (g++[(a,b),(w,w)]) ∧ w+1 < (evalWires x (g++[(a,b),(w,w)])).length ∧ _
    refine ⟨⟨_,rfl⟩,by simp [wireLength,w] <;> omega,?_⟩
    have hGs : g++[(a,b),(w,w)] = (g++[(a,b)])++[(w,w)] := by simp [List.append_assoc]
    have hW : w+1 = x.length+(g++[(a,b)]).length := by simp [w] <;> omega
    change (evalWires x (g++[(a,b),(w,w)])).getD (w+1) false = _
    rw [hGs,hW,gateVal]
    have h := gateVal x g a b
    change (evalWires x (g++[(a,b)])).getD w false = _ at h
    rw [h]
    cases (evalWires x g).getD a false <;> cases (evalWires x g).getD b false <;> rfl
  · change extG g (g++[(a,a),(b,b),(w,w+1)]) ∧ w+2 < (evalWires x (g++[(a,a),(b,b),(w,w+1)])).length ∧ _
    refine ⟨⟨_,rfl⟩,by simp [wireLength,w] <;> omega,?_⟩
    have hGs : g++[(a,a),(b,b),(w,w+1)] = ((g++[(a,a)])++[(b,b)])++[(w,w+1)] := by simp [List.append_assoc]
    have hW : w+2 = x.length+((g++[(a,a)])++[(b,b)]).length := by simp [w] <;> omega
    change (evalWires x (g++[(a,a),(b,b),(w,w+1)])).getD (w+2) false = _
    rw [hGs,hW,gateVal]
    have h1 : w < (evalWires x (g++[(a,a)])).length := by simp [wireLength,w] <;> omega
    rw [append_gate_get h1]
    have h := gateVal x g a a
    change (evalWires x (g++[(a,a)])).getD w false = _ at h
    rw [h]
    have hc : w+1 = x.length+(g++[(a,a)]).length := by simp [w] <;> omega
    rw [hc,gateVal,append_gate_get hb]
    cases (evalWires x g).getD a false <;> cases (evalWires x g).getD b false <;> rfl

private def mergeBool (op : Bool) : Str → Str
  | a::b::xs => (if op then a || b else a && b) :: mergeBool op xs
  | xs => xs

private theorem treeLevel_eval (x : Str) (op : Bool) (gs : Gates) (ws : List ℕ)
    (hOk : Ok x gs ws) :
    let r := treeLevel x.length op gs ws
    extG gs r.1 ∧ Ok x r.1 r.2 ∧ readings x r.1 r.2 = mergeBool op (readings x gs ws) := by
  cases ws with
  | nil => exact ⟨⟨[],by simp [treeLevel]⟩,hOk,rfl⟩
  | cons a ws =>
    cases ws with
    | nil => exact ⟨⟨[],by simp [treeLevel]⟩,hOk,rfl⟩
    | cons b ws =>
      let gate := gateOp x.length op gs a b
      let tail := treeLevel x.length op gate.1 ws
      have ha := hOk a (by simp)
      have hb := hOk b (by simp)
      obtain ⟨hE,hGate,hBit⟩ := gateOp_correct x gs a b op ha hb
      have hOkTail : Ok x gs ws := fun j hj => hOk j (by simp [hj])
      obtain ⟨hTail,hTo,hReads⟩ := treeLevel_eval x op gate.1 ws (ok_advance hOkTail hE)
      change extG gs tail.1 ∧ Ok x tail.1 (gate.2::tail.2) ∧
        readings x tail.1 (gate.2::tail.2) = mergeBool op (readings x gs (a::b::ws))
      refine ⟨extG_trans hE hTail,?_,?_⟩
      · have hh := ok_advance (ws := [gate.2]) (fun _ h => by simpa using (List.mem_singleton.mp h ▸ hGate)) hTail
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hh gate.2 (by simp)
        · exact hTo j hj
      · have hRead := read_advance (ws := [gate.2])
          (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact hGate) hTail
        have hRead' : (evalWires x tail.1).getD gate.2 false = (evalWires x gate.1).getD gate.2 false := by
          simpa [readings] using hRead
        change (evalWires x tail.1).getD gate.2 false :: readings x tail.1 tail.2 = _
        rw [hRead', hReads, read_advance hOkTail hE]
        rw [show (evalWires x gate.1).getD gate.2 false = _ from hBit]
        rfl
termination_by ws.length

private def foldBool (op : Bool) (xs : Str) : Bool :=
  if op then xs.any id else xs.all id

private theorem foldBool_merge (op : Bool) (xs : Str) : foldBool op (mergeBool op xs) = foldBool op xs := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      have h := foldBool_merge op xs
      cases op <;> simp [mergeBool,foldBool,List.any_cons,List.all_cons,Bool.and_assoc,Bool.or_assoc] at h ⊢ <;> rw [h]
termination_by xs.length

private theorem merge_length (op : Bool) (xs : Str) : (mergeBool op xs).length = (xs.length+1)/2 := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    cases xs with
    | nil => simp [mergeBool]
    | cons b xs =>
      simp only [mergeBool,List.length_cons,merge_length op xs]
      omega
termination_by xs.length

private theorem treeReduce_eval (x : Str) (op : Bool) (k : ℕ) (gs : Gates) (ws : List ℕ)
    (hOk : Ok x gs ws) (hne : 0 < ws.length) (hSize : ws.length ≤ 2^k) :
    let r := treeReduce x.length op k gs ws
    extG gs r.1 ∧ Ok x r.1 r.2 ∧ readings x r.1 r.2 = [foldBool op (readings x gs ws)] := by
  induction k generalizing gs ws with
  | zero =>
    have h : ws.length = 1 := by simp at hSize <;> omega
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp h
    refine ⟨⟨[],by simp [treeReduce]⟩,hOk,?_⟩
    cases op <;> simp [treeReduce,readings,foldBool]
  | succ k ih =>
    let level := treeLevel x.length op gs ws
    have ⟨he,hL,hR⟩ := treeLevel_eval x op gs ws hOk
    have hLen : level.2.length = (ws.length+1)/2 := by
      change readings x level.1 level.2 = _ at hR
      simpa only [readings,List.length_map,merge_length] using congrArg List.length hR
    have hP : 0 < level.2.length := by omega
    have hS : level.2.length ≤ 2^k := by rw [pow_succ] at hSize <;> omega
    have ⟨he',hL',hR'⟩ := ih level.1 level.2 hL hP hS
    simp only [treeReduce]
    refine ⟨extG_trans he he',hL',?_⟩
    rw [hR',hR,foldBool_merge]

private def literal (k s : ℕ) (p : Gates × List ℕ) (j : ℕ) : Gates × List ℕ :=
  if (s-1).testBit j then (p.1,p.2++[j])
  else (p.1++[(j,j)],p.2++[k+p.1.length])

private def matchBit (x : Str) (s j : ℕ) : Bool :=
  decide (x.getD j false = (s-1).testBit j)

private theorem readInput {x : Str} {gs : Gates} {j : ℕ} (hj : j < x.length) :
    (evalWires x gs).getD j false = x.getD j false := by
  obtain ⟨s,hs⟩ := wires_ext x (show extG [] gs from ⟨gs,by simp⟩)
  change evalWires x gs = x ++ s at hs
  rw [hs,List.getD_append _ _ _ _ hj]

private theorem literal_eval (x : Str) (s : ℕ) (acc : Gates × List ℕ) (j : ℕ)
    (hOk : Ok x acc.1 acc.2) (hj : j < x.length) :
    let r := literal x.length s acc j
    extG acc.1 r.1 ∧ Ok x r.1 r.2 ∧ readings x r.1 r.2 =
      readings x acc.1 acc.2 ++ [matchBit x s j] := by
  cases h : (s-1).testBit j
  · simp only [literal,h,Bool.false_eq_true,↓reduceIte]
    change extG acc.1 (acc.1++[(j,j)]) ∧ Ok x (acc.1++[(j,j)]) (acc.2++[x.length+acc.1.length]) ∧ _
    have hE : extG acc.1 (acc.1++[(j,j)]) := ⟨_,rfl⟩
    refine ⟨hE,?_,?_⟩
    · intro u hu
      rcases (List.mem_append.mp hu) with h | h
      · exact ok_advance hOk hE u h
      · obtain rfl := List.mem_singleton.mp h
        simp [wireLength]
    · have he := read_advance hOk hE
      have hv := gateVal x acc.1 j j
      change readings x (acc.1++[(j,j)]) (acc.2++[x.length+acc.1.length]) = _
      simp only [readings,List.map_append,List.map_cons,List.map_nil] at he ⊢
      rw [he,hv,readInput hj]
      cases hX : x.getD j false <;> simp only [matchBit,h,hX] <;> rfl
  · simp only [literal,h,↓reduceIte]
    change extG acc.1 acc.1 ∧ Ok x acc.1 (acc.2++[j]) ∧ _
    refine ⟨⟨[],by simp⟩,?_,?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with ha | ha
      · exact hOk u ha
      · obtain rfl := List.mem_singleton.mp ha
        rw [wireLength]
        omega
    · change readings x acc.1 (acc.2++[j]) = _
      simp only [readings,List.map_append,List.map_cons,List.map_nil,readInput hj]
      cases hX : x.getD j false <;> simp only [matchBit,h,hX] <;> rfl

private theorem literals_eval (x : Str) (s : ℕ) (acc : Gates × List ℕ) (js : List ℕ)
    (hOk : Ok x acc.1 acc.2) (hj : ∀ j ∈ js, j < x.length) :
    let r := js.foldl (literal x.length s) acc
    extG acc.1 r.1 ∧ Ok x r.1 r.2 ∧ readings x r.1 r.2 =
      readings x acc.1 acc.2 ++ js.map (matchBit x s) := by
  induction js generalizing acc with
  | nil => exact ⟨⟨[],by simp⟩,hOk,by simp⟩
  | cons j js ih =>
    obtain ⟨hE,hO,hR⟩ := literal_eval x s acc j hOk (hj j (by simp))
    obtain ⟨hE',hO',hR'⟩ := ih (literal x.length s acc j) hO (fun j hj' => hj j (by simp [hj']))
    refine ⟨extG_trans hE hE',hO',?_⟩
    simp only [List.foldl_cons,hR',hR,List.append_assoc,List.cons_append,List.nil_append,List.map_cons]

private def clause (k : ℕ) (acc : Gates × List ℕ) (s : ℕ) : Gates × List ℕ :=
  let lit := (List.range k).foldl (literal k s) (acc.1,[])
  let r := if k = 0 then
      (lit.1++[(k+lit.1.length,k+lit.1.length)],k+lit.1.length)
    else
      let t := treeReduce k false (Nat.clog 2 k) lit.1 lit.2
      (t.1,t.2.headD 0)
  (r.1,acc.2++[r.2])

private def matchesRow (x : Str) (s : ℕ) : Bool :=
  foldBool false ((List.range x.length).map (matchBit x s))

private theorem clause_extend_value {x : Str} {old : Gates × List ℕ} {gs : Gates} {j : ℕ} {bit : Bool}
    (he : extG old.1 gs) (hOld : Ok x old.1 old.2) (hj : j < (evalWires x gs).length)
    (hv : (evalWires x gs).getD j false = bit) :
    extG old.1 gs ∧ Ok x gs (old.2++[j]) ∧ readings x gs (old.2++[j]) =
      readings x old.1 old.2 ++ [bit] := by
  refine ⟨he,?_,?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with h | h
    · exact ok_advance hOld he u h
    · obtain rfl := List.mem_singleton.mp h
      exact hj
  · have hR := read_advance hOld he
    simp only [readings,List.map_append,List.map_cons,List.map_nil,hv] at hR ⊢
    rw [hR]

private theorem clause_eval (x : Str) (acc : Gates × List ℕ) (s : ℕ) (hOld : Ok x acc.1 acc.2) :
    let r := clause x.length acc s
    extG acc.1 r.1 ∧ Ok x r.1 r.2 ∧ readings x r.1 r.2 =
      readings x acc.1 acc.2 ++ [matchesRow x s] := by
  by_cases hz : x.length = 0
  · have h1 : matchesRow x s = true := by simp [matchesRow,hz,foldBool]
    simp only [clause,hz,List.range_zero,List.foldl_nil,↓reduceIte,h1]
    let w := x.length+acc.1.length
    have hw : w = (evalWires x acc.1).length := (wireLength x acc.1).symm
    have hu : w < (evalWires x (acc.1++[(w,w)])).length := by simp [wireLength,w] <;> omega
    have hv : (evalWires x (acc.1++[(w,w)])).getD w false = true := by
      have ht := gateVal x acc.1 w w
      change (evalWires x (acc.1++[(w,w)])).getD w false = _ at ht
      have hRead : (evalWires x acc.1).getD w false = false := List.getD_eq_default _ _ (by omega)
      rw [hRead] at ht
      exact ht
    simpa only [w,hz,Nat.zero_add] using clause_extend_value (old := acc) ⟨_,rfl⟩ hOld hu hv
  · let lit := (List.range x.length).foldl (literal x.length s) (acc.1,[])
    let tree := treeReduce x.length false (Nat.clog 2 x.length) lit.1 lit.2
    have ⟨he,hL,hReads⟩ := literals_eval x s (acc.1,[]) (List.range x.length)
      (fun j h => by simp at h) (fun j h => List.mem_range.mp h)
    have hl : lit.2.length = x.length := by
      simpa [lit,readings] using congrArg List.length hReads
    obtain ⟨hEt,hOk,hRt⟩ := treeReduce_eval x false (Nat.clog 2 x.length) lit.1 lit.2 hL
      (by omega) (hl ▸ Nat.le_pow_clog (by decide : 1 < 2) x.length)
    have hResultLen : tree.2.length = 1 := by
      simpa only [tree,readings,List.length_map,List.length_cons,List.length_nil] using congrArg List.length hRt
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp hResultLen
    have hRead : (evalWires x tree.1).getD j false = matchesRow x s := by
      change readings x tree.1 tree.2 = _ at hRt
      rw [hj] at hRt
      change readings x lit.1 lit.2 = readings x acc.1 [] ++ _ at hReads
      rw [hReads] at hRt
      simpa [readings,matchesRow] using hRt
    have hm : j ∈ tree.2 := by simp [hj]
    have hjOk : j < (evalWires x tree.1).length := hOk j hm
    have hHead : tree.2.headD 0 = j := by simp [hj]
    simp only [clause,hz,↓reduceIte]
    change extG acc.1 tree.1 ∧ Ok x tree.1 (acc.2++[tree.2.headD 0]) ∧
      readings x tree.1 (acc.2++[tree.2.headD 0]) = _
    rw [hHead]
    exact clause_extend_value (extG_trans he hEt) hOld hjOk hRead

private theorem clauses_eval (x : Str) (js : List ℕ) (acc : Gates × List ℕ) (hOld : Ok x acc.1 acc.2) :
    let r := js.foldl (clause x.length) acc
    extG acc.1 r.1 ∧ Ok x r.1 r.2 ∧ readings x r.1 r.2 =
      readings x acc.1 acc.2 ++ js.map (matchesRow x) := by
  induction js generalizing acc with
  | nil => exact ⟨⟨[],by simp⟩,hOld,by simp⟩
  | cons j js ih =>
    obtain ⟨he,ho,hr⟩ := clause_eval x acc j hOld
    obtain ⟨he',ho',hr'⟩ := ih _ ho
    refine ⟨extG_trans he he',ho',?_⟩
    simp only [List.foldl_cons,hr',hr,List.append_assoc,List.cons_append,List.nil_append,List.map_cons]

private theorem circuitEval_readings (C : RestrictedDec.Circuit) (x : Str) :
    C.eval x = readings x C.gates C.outs := by
  unfold RestrictedDec.Circuit.eval readings evalWires applyNand
  simp only [Bool.not_and]

/-- The exact mission membership circuit evaluates to a single output, the OR over the
literal matches of the fixed-width index descriptions. -/
theorem memCircuit_eval_list (N : ℕ) (S : Finset ℕ) (x : Str) (hx : x.length = Nat.clog 2 N) :
    (memCircuit N S).eval x = [(S.sort (· ≤ ·)).any (matchesRow x)] := by
  rw [circuitEval_readings]
  unfold memCircuit
  rw [← hx]
  let js := S.sort (· ≤ ·)
  let acc := js.foldl (clause x.length) ([],[])
  change readings x (if S = ∅ then ({gates := acc.1, outs := [x.length+acc.1.length]} : RestrictedDec.Circuit)
    else let t := treeReduce x.length true (Nat.clog 2 S.card) acc.1 acc.2
         ({gates := t.1, outs := [t.2.headD 0]} : RestrictedDec.Circuit)).gates _ = _
  by_cases hs : S = ∅
  · subst S
    simp [acc,js,clause,readings,evalWires,List.getD_eq_default]
  · simp only [if_neg hs]
    have ⟨he,ho,hr⟩ := clauses_eval x js ([],[]) (fun j h => by simp at h)
    have hc : acc.2.length = S.card := by
      have h := congrArg List.length hr
      simpa [acc,js,readings] using h
    have hn : 0 < acc.2.length := by
      rw [hc]
      exact Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hs)
    have hB : acc.2.length ≤ 2^(Nat.clog 2 S.card) := hc.trans_le (Nat.le_pow_clog (by decide) _)
    let t := treeReduce x.length true (Nat.clog 2 S.card) acc.1 acc.2
    obtain ⟨_,_,h⟩ := treeReduce_eval x true (Nat.clog 2 S.card) acc.1 acc.2 ho hn hB
    have hLen : t.2.length = 1 := by simpa [t,readings] using congrArg List.length h
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp hLen
    have hfinal : readings x t.1 [t.2.headD 0] = [foldBool true (readings x acc.1 acc.2)] := by
      change readings x t.1 t.2 = _ at h
      simpa only [hj,List.headD] using h
    change readings x t.1 [t.2.headD 0] = _
    rw [hfinal]
    change readings x acc.1 acc.2 = _ at hr
    rw [hr]
    simp [readings,foldBool,js,List.any_map]

private theorem matchesRow_iff (x : Str) (s : ℕ) :
    matchesRow x s = true ↔ x = AvoidPlast.fixedBits x.length (s-1) := by
  unfold matchesRow foldBool
  simp only [Bool.false_eq_true,↓reduceIte,List.all_map,List.all_eq_true,Function.comp_def,id_eq,
    List.mem_range,matchBit,decide_eq_true_eq]
  constructor
  · intro h
    apply List.ext_getElem
    · simp [AvoidPlast.fixedBits]
    · intro i hi hj
      have hh := h i hi
      rw [List.getD_eq_getElem _ _ hi] at hh
      simpa [AvoidPlast.fixedBits] using hh
  · intro he i hi
    have hv : x.getD i false = (AvoidPlast.fixedBits x.length (s-1)).getD i false :=
      congrArg (fun w : Str => w.getD i false) he
    rw [hv]
    have hh : i < (AvoidPlast.fixedBits x.length (s-1)).length := by simpa [AvoidPlast.fixedBits] using hi
    rw [List.getD_eq_getElem _ _ hh]
    simp [AvoidPlast.fixedBits]

private theorem encvec_inj_on {N i j : ℕ} (hi : i ∈ Finset.Icc 1 N) (hj : j ∈ Finset.Icc 1 N)
    (he : encvec N i = encvec N j) : i = j := by
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
  have ht := Nat.le_pow_clog (by decide : 1 < 2) N
  have hd := congrArg decBin he
  unfold encvec at hd
  rw [decBin_fixedBits_of_lt _ _ (by omega),decBin_fixedBits_of_lt _ _ (by omega)] at hd
  omega

/-- The mission's exact membership circuit returns the membership bit on each
canonical recipient index and has exactly one output. -/
theorem memCircuit_eval_encvec (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
    (memCircuit N S).eval (encvec N i) = [decide (i ∈ S)] := by
  classical
  have hl : (encvec N i).length = Nat.clog 2 N := by simp [encvec,AvoidPlast.fixedBits]
  rw [memCircuit_eval_list N S _ hl]
  congr 1
  have h : (S.sort (· ≤ ·)).any (matchesRow (encvec N i)) = true ↔ i ∈ S := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨j,hj,hmatch⟩
      have hjS : j ∈ S := by simpa using hj
      have he : encvec N i = encvec N j := by
        have ht := (matchesRow_iff (encvec N i) j).1 hmatch
        rw [hl] at ht
        exact ht
      rwa [encvec_inj_on hi (hS hjS) he]
    · intro hiS
      exact ⟨i,by simpa using hiS,(matchesRow_iff (encvec N i) i).2 (by rw [hl]; rfl)⟩
  exact Bool.eq_iff_iff.mpr (h.trans (by simp))

end PPSLattice
end FILE_MembershipSemantics

section FILE_BoundedNativeFold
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
end FILE_BoundedNativeFold

section FILE_MembershipNative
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
end FILE_MembershipNative

section FILE_ConstructionMatrixRuntime
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- Read a fixed-width field at a binary offset and reduce it to its canonical residue. -/
def residueAt (q wd : ℕ) (w : Str) (j : ℕ) := decBin ((w.drop (j*wd)).take wd) % q

@[fun_prop] theorem residueAt_poly : Poly (fun x : ℕ × ℕ × Str × ℕ =>
    residueAt x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold residueAt
  fun_prop

theorem residueAt_eq (q wd k : ℕ) (w : Str) (j : Fin k) :
    residueAt q wd w j.val = (decVec q wd k w j).val := by
  simp [residueAt,decVec,ZMod.val_natCast]

private def normalizeRow (clock : Str) (q rowsCols : ℕ) (w : Str) (row : ℕ) : Str :=
  let wd := Nat.clog 2 q
  (boundedRange clock rowsCols).flatMap fun col =>
    boundedFixedBits clock wd (residueAt q wd w (row*rowsCols+col))

private theorem normalizeRow_poly :
    Poly (fun x : Str × ℕ × ℕ × Str × ℕ => normalizeRow x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold normalizeRow
  dsimp only
  fun_prop

/-- Parse and re-encode a source matrix. All loops and fixed-width outputs use a
word-length allowance, so malformed parameters also yield a total polynomial machine. -/
def normalizeMatrix (clock : Str) (q n cols : ℕ) (w : Str) : Str :=
  (boundedRange clock n).flatMap (normalizeRow clock q cols w)

theorem normalizeMatrix_poly :
    Poly (fun x : Str × ℕ × ℕ × ℕ × Str => normalizeMatrix x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  unfold normalizeMatrix
  have h : Poly (fun x : (Str × ℕ × ℕ × ℕ × Str) × ℕ =>
      normalizeRow x.1.1 x.1.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2) :=
    Poly.comp (g := fun x : (Str × ℕ × ℕ × ℕ × Str) × ℕ =>
      (x.1.1,x.1.2.1,x.1.2.2.2.1,x.1.2.2.2.2,x.2)) normalizeRow_poly (by fun_prop)
  fun_prop

theorem normalizeMatrix_eq (clock : Str) (q n cols : ℕ) (w : Str)
    (hn : n ≤ clock.length) (hc : cols ≤ clock.length) (hq : Nat.clog 2 q ≤ clock.length) :
    normalizeMatrix clock q n cols w = encMat q (decMat q n cols w) := by
  have hRange (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp
  simp only [normalizeMatrix,boundedRange_of_le _ _ hn,encMat,encVec,decMat,Matrix.of_apply,
    List.ofFn_eq_map, List.flatMap_def]
  rw [← hRange n,List.map_map]
  congr 1
  apply List.map_congr_left
  intro row _
  simp only [Function.comp_def,normalizeRow,boundedRange_of_le _ _ hc,List.flatMap_def]
  rw [← hRange cols,List.map_map]
  congr 1
  apply List.map_congr_left
  intro col _
  simp only [Function.comp_def,boundedFixedBits_of_le _ _ _ hq,residueAt,decVec,ZMod.val_natCast]
  have hIdx : (finProdFinEquiv (row,col)).val = row.val*cols+col.val := by
    change col.val+cols*row.val = _
    ac_rfl
  rw [hIdx]

end PPSLattice.FiniteCoins
end FILE_ConstructionMatrixRuntime

section FILE_ActualKGen
open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.FiniteCoins

abbrev KGenInput := ℕ × ℕ × Str × Str × Finset ℕ

def kgenInputCode (a : KGenInput) : Str :=
  BeyondDS.tup [encNat a.1,encBin a.2.1,a.2.2.1,a.2.2.2.1,encSet a.2.2.2.2]

/-- On nonempty populations this is the original key-generation law. The zero-population
extension has no authorized recipients and uses a fixed empty key. -/
noncomputable def construction46FiniteKGen
    (P : Params) (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (F : SEPRF) (G : Garb) (a : KGenInput) : PMF Str :=
  if a.2.1 = 0 then PMF.pure [] else
    (construction46 P K sC H F G).kgen a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2

def kgenBudget (w parsed : Str) : Str := squareClock (squareClock (true :: (w++parsed)))

theorem kgenBudget_length (w parsed : Str) : (kgenBudget w parsed).length = (1+w.length+parsed.length)^4 := by
  simp [kgenBudget]
  ring

def kgenUnary (clock : Str) (x : ℕ) : Str := boundedReplicate clock x true ++ [false]

theorem kgenUnary_exact (clock : Str) (x : ℕ) (h : x ≤ clock.length) :
    kgenUnary clock x = encNat x := by simp [kgenUnary,boundedReplicate_of_le _ _ _ h,encNat]

theorem kgenUnary_poly : Poly (fun x : Str × ℕ => kgenUnary x.1 x.2) := by
  unfold kgenUnary
  fun_prop

def requestFull (prepare : Str → Str) (lam N : Str) : Str :=
  prepare (BeyondDS.tup [lam,N,[],[],encBin 0,[]])

private def kgenMachine (prepare hom garble mem : Str → Str) (w : Str) : Str :=
  let fields := BeyondDS.untup w
  let lamW := fields.getD 0 []
  let NW := fields.getD 1 []
  let N := decBin NW
  if N = 0 then [] else
    let prepared := requestFull prepare lamW NW
    let nuQu := BeyondDS.untup ((BeyondDS.untup prepared).getD 6 [])
    let nW := nuQu.getD 0 []
    let qW := nuQu.getD 1 []
    let n := BeyondDS.decNat nW
    let q := decBin qW
    let ell := Nat.clog 2 N
    let m := n * Nat.clog 2 q
    let clock := kgenBudget w prepared
    let normalize := normalizeMatrix clock q n (ell*m) (fields.getD 2 [])
    let C := mem (BeyondDS.tup [NW,fields.getD 4 []])
    let asCode := hom (BeyondDS.tup [qW,nW,kgenUnary clock m,kgenUnary clock ell,normalize,C])
    let keys := BeyondDS.untup (fields.getD 3 [])
    BeyondDS.tup [keys.getD 0 [],garble (BeyondDS.tup [keys.getD 1 [],asCode])]

private theorem kgenMachine_poly (prep hom garble mem : Str → Str)
    (hP : PolyTimeComputable prep) (hH : PolyTimeComputable hom) (hG : PolyTimeComputable garble) (hMem : PolyTimeComputable mem) :
    PolyTimeComputable (kgenMachine prep hom garble mem) := by
  have hp := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hP
  have hh := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hH
  have hg := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hG
  have hmem := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hMem
  apply stock_of_listPoly
  let fields := BeyondDS.untup
  have hf : Poly fields := poly_untup
  let lamW (w : Str) := (fields w).getD 0 []
  let NW (w : Str) := (fields w).getD 1 []
  have hLam : Poly lamW := by unfold lamW; fun_prop
  have hNW : Poly NW := by unfold NW; fun_prop
  let N (w : Str) := decBin (NW w)
  have hN : Poly N := by unfold N; fun_prop
  let prepW (w : Str) := requestFull prep (lamW w) (NW w)
  have hPrep : Poly prepW := by unfold prepW requestFull; fun_prop
  let nuQu (w : Str) := BeyondDS.untup ((BeyondDS.untup (prepW w)).getD 6 [])
  have hNuQu : Poly nuQu := by unfold nuQu; fun_prop
  let nW (w : Str) := (nuQu w).getD 0 []
  let qW (w : Str) := (nuQu w).getD 1 []
  have hNW' : Poly nW := by unfold nW; fun_prop
  have hQW : Poly qW := by unfold qW; fun_prop
  let n (w : Str) := BeyondDS.decNat (nW w)
  let q (w : Str) := decBin (qW w)
  let ell (w : Str) := Nat.clog 2 (N w)
  let m (w : Str) := n w * Nat.clog 2 (q w)
  have hn : Poly n := by unfold n; fun_prop
  have hq : Poly q := by unfold q; fun_prop
  have hEll : Poly ell := by unfold ell; fun_prop
  have hm : Poly m := by unfold m; fun_prop
  let clock (w : Str) := kgenBudget w (prepW w)
  have hClock : Poly clock := by unfold clock kgenBudget; fun_prop
  let crs (w : Str) := (fields w).getD 2 []
  have hCRS : Poly crs := by unfold crs; fun_prop
  let normalize (w : Str) := normalizeMatrix (clock w) (q w) (n w) (ell w*m w) (crs w)
  have hNorm : Poly normalize := Poly.comp
    (f := fun x : Str × ℕ × ℕ × ℕ × Str => normalizeMatrix x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (g := fun w => (clock w,q w,n w,ell w*m w,crs w))
    normalizeMatrix_poly (by fun_prop)
  let membership (w : Str) := mem (BeyondDS.tup [NW w,(fields w).getD 4 []])
  have hMember : Poly membership := by
    exact Poly.comp (f := mem) (g := fun w => BeyondDS.tup [NW w,(fields w).getD 4 []])
      hmem (by fun_prop)
  let mW (w : Str) := kgenUnary (clock w) (m w)
  let ellW (w : Str) := kgenUnary (clock w) (ell w)
  have hmW : Poly mW := Poly.comp (f := fun x : Str × ℕ => kgenUnary x.1 x.2) kgenUnary_poly (Poly.pair hClock hm)
  have hEllW : Poly ellW := Poly.comp (f := fun x : Str × ℕ => kgenUnary x.1 x.2) kgenUnary_poly (Poly.pair hClock hEll)
  let asCode (w : Str) := hom (BeyondDS.tup [qW w,nW w,mW w,ellW w,normalize w,membership w])
  have hAS : Poly asCode := by unfold asCode; fun_prop
  let keys (w : Str) := BeyondDS.untup ((fields w).getD 3 [])
  have hKeys : Poly keys := by unfold keys; fun_prop
  change Poly (fun w => if N w = 0 then [] else
    BeyondDS.tup [(keys w).getD 0 [],garble (BeyondDS.tup [(keys w).getD 1 [],asCode w])])
  fun_prop

theorem kgenBudget_bounds (w p : Str) (ell n k : ℕ)
    (hE : ell ≤ w.length) (hN : n ≤ p.length) (hK : k ≤ p.length) :
    k ≤ (kgenBudget w p).length ∧ n ≤ (kgenBudget w p).length ∧
    ell ≤ (kgenBudget w p).length ∧ n*k ≤ (kgenBudget w p).length ∧
    ell*(n*k) ≤ (kgenBudget w p).length := by
  let b := 1+w.length+p.length
  have pos : 0 < b := by dsimp [b]; omega
  have hEll : ell ≤ b := by dsimp [b]; omega
  have hn : n ≤ b := by dsimp [b]; omega
  have hk : k ≤ b := by dsimp [b]; omega
  have hpow (d : ℕ) (hd : d ≤ 4) : b^d ≤ b^4 := Nat.pow_le_pow_right pos hd
  have h1 : b ≤ b^4 := by simpa only [pow_one] using hpow 1 (by decide)
  have h2 : n*k ≤ b^2 := by simpa only [pow_two] using Nat.mul_le_mul hn hk
  have h3 : ell*(n*k) ≤ b^3 := by
    simpa only [pow_succ,Nat.mul_comm] using Nat.mul_le_mul hEll h2
  rw [kgenBudget_length]
  exact ⟨hk.trans h1,hn.trans h1,hEll.trans h1,h2.trans (hpow _ (by decide)),
    h3.trans (hpow _ (by decide))⟩

/-- Exact polynomial fair-coin (in fact deterministic) key generation for the finite
scheme, extending the original rule with a fixed output only at zero population. -/
theorem pptSampler_construction46FiniteKGen (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (G : Garb) (hG : G.Efficient) :
    PPTSampler kgenInputCode (construction46FiniteKGen P K sC H F G) := by
  obtain ⟨prep,hPrep,hPrepare⟩ := sourcePreparedSkEnc_poly P c hP
  obtain ⟨hom,hHom,eqHom⟩ := hH.1
  obtain ⟨garble,hGarble,eqGarble⟩ := hG.2.1
  obtain ⟨mem,hMem,eqMem⟩ := membershipCircuitCode_polyTimeOn
  have mem_eq (N : ℕ) (S : Finset ℕ) :
      mem (BeyondDS.tup [encBin N,encSet S]) = (memCircuit N S).code := eqMem (N,S)
  let output (a : KGenInput) := kgenMachine prep hom garble mem (kgenInputCode a)
  have hp : PPTSampler kgenInputCode (fun a => PMF.pure (output a)) :=
    pptSampler_pure _ _ ⟨kgenMachine prep hom garble mem,kgenMachine_poly _ _ _ _ hPrep hHom hGarble hMem,fun _ => rfl⟩
  convert hp using 1
  funext a
  rcases a with ⟨lam,N,crs,msk,S⟩
  let args : KGenInput := (lam,N,crs,msk,S)
  let w := kgenInputCode args
  let a0 : SkEncInput := (lam,N,[],[],0,[])
  let pr := (sourcePreparedSkEnc P a0).code
  have hpEq : requestFull prep (encNat lam) (encBin N) = pr := hPrepare a0
  by_cases h0 : N = 0
  · simp [construction46FiniteKGen,output,kgenMachine,kgenInputCode,h0]
  let n := P.n lam N
  let q := P.q lam N
  let ell := Nat.clog 2 N
  let k := Nat.clog 2 q
  let m := P.m lam N
  let clk := kgenBudget w pr
  have hNCode : (BeyondDS.untup w).getD 1 [] = encBin N := by simp [w,kgenInputCode,args]
  have hE : ell ≤ w.length := by
    have hCl : ell ≤ (encBin N).length := by simpa [ell] using clog_decBin_le_length (encBin N)
    exact hCl.trans (hNCode ▸ BeyondDS.untup_field_length_le w 1)
  have hDims : (BeyondDS.untup pr).getD 6 [] = BeyondDS.tup [encNat n,encBin q] := by
    simp [pr,PreparedSkEnc.code,sourcePreparedSkEnc,a0,h0,n,q]
  have hQWord : (BeyondDS.untup ((BeyondDS.untup pr).getD 6 [])).getD 1 [] = encBin q := by
    rw [hDims]
    simp
  have hNWord : (BeyondDS.untup ((BeyondDS.untup pr).getD 6 [])).getD 0 [] = encNat n := by
    rw [hDims]
    simp
  have hNLen : n ≤ pr.length := by
    have h₁ : n ≤ (encNat n).length := by simp [encNat]
    have h₂ : (encNat n).length ≤ ((BeyondDS.untup pr).getD 6 []).length :=
      hNWord ▸ BeyondDS.untup_field_length_le ((BeyondDS.untup pr).getD 6 []) 0
    exact h₁.trans (h₂.trans (BeyondDS.untup_field_length_le pr 6))
  have hKLen : k ≤ pr.length := by
    have h₁ : k ≤ (encBin q).length := by simpa [k] using clog_decBin_le_length (encBin q)
    have h₂ : (encBin q).length ≤ ((BeyondDS.untup pr).getD 6 []).length :=
      hQWord ▸ BeyondDS.untup_field_length_le ((BeyondDS.untup pr).getD 6 []) 1
    exact h₁.trans (h₂.trans (BeyondDS.untup_field_length_le pr 6))
  obtain ⟨hk,hn,hEll,hm,hd⟩ := kgenBudget_bounds w pr ell n k hE hNLen hKLen
  have hMat : normalizeMatrix clk q n (ell*m) crs = encMat q (decMat q n (ell*m) crs) :=
    normalizeMatrix_eq _ _ _ _ _ hn hd hk
  have hMU : kgenUnary clk m = encNat m := kgenUnary_exact _ _ hm
  have hEU : kgenUnary clk ell = encNat ell := kgenUnary_exact _ _ hEll
  let A := decMat q n (ell*m) crs
  let C := memCircuit N S
  let keys := BeyondDS.untup msk
  have hHWord := eqHom q n m ell A C
  have hGWord := eqGarble (keys.getD 1 [],encMat q (H.evalF q n m ell A C))
  change (construction46FiniteKGen P K sC H F G args) =
    PMF.pure (kgenMachine prep hom garble mem w)
  rw [construction46FiniteKGen,if_neg h0]
  simp only [kgenMachine,w,kgenInputCode,args,BeyondDS.untup_tup_checked,List.getD_cons_zero,
    List.getD_cons_succ,decBin_encBin_checked,if_neg h0,hpEq,hQWord,hNWord,BeyondDS.decNat_encNat_checked,
    mem_eq]
  change PMF.pure (BeyondDS.tup [keys.getD 0 [],G.inpGarb (keys.getD 1 []) (encMat q (H.evalF q n m ell A C))]) =
    PMF.pure (BeyondDS.tup [keys.getD 0 [],garble (BeyondDS.tup [keys.getD 1 [],
      hom (BeyondDS.tup [encBin q,encNat n,kgenUnary clk m,kgenUnary clk ell,normalizeMatrix clk q n (ell*m) crs,C.code])])])
  rw [hMU,hEU,hMat,hHWord,hGWord]

end PPSLattice.FiniteCoins
end FILE_ActualKGen

section FILE_Hybrid56KeyPrep
set_option autoImplicit false
set_option maxHeartbeats 6000000

namespace PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPSLattice.ReactiveTape (nativeField)

structure H56Context (P : Params) where
  lam : ℕ
  N : ℕ
  istar : ℕ
  matrix : Matrix (Fin (P.n lam N)) (Fin (Nat.clog 2 N*P.m lam N)) (ZMod (P.q lam N))
  challenge : HalfProjection P lam N
  mu : Str
  payload : Bool
  gk : Str
  equiv : Str
  masked : Str
  positiveN : 1 ≤ N
  goodQ : 1 < P.q lam N

def H56Context.crs {P : Params} (p : H56Context P) := encMat (P.q p.lam p.N) p.matrix

def H56Context.code {P : Params} (p : H56Context P) : Str :=
  let q := P.q p.lam p.N
  BeyondDS.tup [encNat p.lam,encBin p.N,encBin p.istar,p.crs,encMat q p.challenge.1,
    encVec q p.challenge.2.1,encVec q p.challenge.2.2,p.mu,[p.payload],p.gk,p.equiv,p.masked]

def H56Context.rawInput {P : Params} (p : H56Context P) (S : Finset ℕ) : H56RawInput P :=
  ⟨p.lam,p.N,p.istar,p.crs,S,p.challenge,p.mu,p.goodQ⟩

def H56Context.preparedKey {P : Params} (H : HomEval) (p : H56Context P) (S : Finset ℕ) : H56KeyData P :=
  let q := P.q p.lam p.N
  let n := P.n p.lam p.N
  let m := P.m p.lam p.N
  let inp := encMat q (H.evalF q n m (Nat.clog 2 p.N) p.matrix (memCircuit p.N S))
  ⟨p.rawInput S,p.payload,p.gk,p.equiv,p.masked,inp⟩

def h56ContextSetCode {P : Params} (p : H56Context P × Finset ℕ) : Str :=
  BeyondDS.tup [p.1.code,encSet p.2]

@[local fun_prop] private theorem hField_poly (i : ℕ) : Poly (nativeField i) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)

private def unaryM (n : Str) (q : ℕ) : Str :=
  (n.drop 1).flatMap (fun _ => (q-1).bits.map (fun _=>true)) ++ [false]

@[local fun_prop] private theorem unaryM_poly : Poly (fun z : Str × ℕ => unaryM z.1 z.2) := by
  unfold unaryM
  have hn : Poly (fun a : Str × ℕ => a.1.drop 1) := by fun_prop
  have hq : Poly (fun a : (Str × ℕ) × Bool => (a.1.2-1).bits) :=
    Poly.comp (f:=Nat.bits) poly_binaryDigits (by fun_prop)
  have hMap := Poly.list_map (f:=fun (_ : (Str × ℕ) × Bool) (_ : Bool) => true)
    (Automatic.Poly.const true) hq
  exact Poly.comp (f:=fun p : Str × Str => p.1++p.2) Poly.list_append
    (Poly.pair (Poly.list_flatMap hMap hn) (Automatic.Poly.const [false]))

private def unaryEll (N : ℕ) : Str := (N-1).bits.map (fun _ => true) ++ [false]

@[local fun_prop] private theorem unaryEll_poly : Poly unaryEll := by
  unfold unaryEll
  have h : Poly (fun n : ℕ => (n-1).bits) := Poly.comp (f:=Nat.bits) poly_binaryDigits (by fun_prop)
  exact Poly.comp (f:=fun p : Str × Str => p.1++p.2) Poly.list_append
    (Poly.pair (Poly.list_map (f:=fun (_ : ℕ) (_ : Bool) => true) (Automatic.Poly.const true) h)
      (Automatic.Poly.const [false]))

private theorem unaryM_eq (n q : ℕ) : unaryM (encNat n) q = encNat (n*Nat.clog 2 q) := by
  have hlen : ((encNat n).drop 1).length = n := by simp [encNat]
  have hWidth : (q-1).bits.length = Nat.clog 2 q := by
    simp [Nat.size_eq_bits_len,clog_two_eq_size_pred]
  have hR (w : Str) : (w.flatMap fun _ => (q-1).bits.map (fun _ => true)) =
      List.replicate (w.length*Nat.clog 2 q) true := by
    induction w with
    | nil => simp
    | cons b w ih =>
      rw [List.flatMap_cons,ih,List.map_const',hWidth,List.length_cons,Nat.succ_mul,Nat.add_comm,List.replicate_add]
  rw [unaryM,hR,hlen]
  rfl

private theorem unaryEll_eq (N : ℕ) : unaryEll N = encNat (Nat.clog 2 N) := by
  simp [unaryEll,encNat,List.map_const',clog_two_eq_size_pred,Nat.size_eq_bits_len]

private def falseClock (w : Str) : Str := (w.drop 1).map (fun _ => false)

private theorem falseClock_encNat (n : ℕ) : falseClock (encNat n) = List.replicate n false := by
  unfold falseClock
  rw [List.map_const']
  congr 1
  simp [encNat]

private theorem falseClock_poly : Poly falseClock := by
  unfold falseClock
  exact Poly.list_map (f:=fun (_ : Str) (_ : Bool) => false) (Automatic.Poly.const false) (by fun_prop)

def h56ProductClock (p : Str × Str) : Str :=
  (p.1.drop 1).flatMap (fun _ => falseClock p.2)

theorem h56ProductClock_poly : Poly h56ProductClock := by
  unfold h56ProductClock
  have h1 : Poly (fun p : Str × Str => p.1.drop 1) := by fun_prop
  have h2 : Poly (fun p : (Str × Str) × Bool => p.1.2) := by fun_prop
  exact Poly.list_flatMap (Poly.comp (f:=falseClock) falseClock_poly h2) h1

theorem h56ProductClock_eq (a b : ℕ) :
    h56ProductClock (encNat a,encNat b) = List.replicate (a*b) false := by
  have hLen : ((encNat a).drop 1).length = a := by simp [encNat]
  have hAux (w : Str) : (w.flatMap (fun _ => List.replicate b false)) = List.replicate (w.length*b) false := by
    induction w with
    | nil => simp
    | cons c w ih => rw [List.flatMap_cons,ih,← List.replicate_add,List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold h56ProductClock
  rw [falseClock_encNat,hAux,hLen]

private def sourceSkEncCode (ctx : Str) : Str :=
  BeyondDS.tup [nativeField 0 ctx,nativeField 1 ctx,nativeField 3 ctx,[],nativeField 2 ctx,nativeField 7 ctx]

private def keyPreparedCode (prepare member evalF evalFX : Str → Str) (w : Str) : Str :=
  let ctx := nativeField 0 w
  let S := nativeField 1 w
  let prep := prepare (sourceSkEncCode ctx)
  let dims := nativeField 6 prep
  let nW := nativeField 0 dims
  let qW := nativeField 1 dims
  let N := decBin (nativeField 1 ctx)
  let i := decBin (nativeField 2 ctx)
  let q := decBin qW
  let mW := unaryM nW q
  let ellW := unaryEll N
  let a := h56ProductClock (ellW,mW)
  let C := member (BeyondDS.tup [nativeField 1 ctx,S])
  let x := AvoidPlast.fixedBits (Nat.clog 2 N) (i-1)
  let crs := nativeField 3 ctx
  let inp := evalF (BeyondDS.tup [qW,nW,mW,ellW,crs,C])
  let aff := evalFX (BeyondDS.tup [qW,nW,mW,ellW,crs,C,x])
  let rnd := BeyondDS.tup [nativeField 4 prep,nativeField 3 prep,nativeField 5 prep]
  let det := BeyondDS.tup [qW,falseClock nW,falseClock mW,a,falseClock (nativeField 0 ctx),aff,
    nativeField 4 ctx,nativeField 5 ctx,nativeField 6 ctx,nativeField 7 ctx]
  let raw := BeyondDS.tup [rnd,det]
  let rawMode := BeyondDS.tup [nativeField 8 ctx,nativeField 0 ctx,raw]
  BeyondDS.tup [rawMode,nativeField 9 ctx,nativeField 10 ctx,nativeField 11 ctx,inp]

private theorem sourceSkEncCode_poly : Poly sourceSkEncCode := by unfold sourceSkEncCode; fun_prop

private theorem keyPreparedCode_poly (prep mem f fx : Str → Str)
    (hP : Poly prep) (hM : Poly mem) (hF : Poly f) (hX : Poly fx) :
    Poly (keyPreparedCode prep mem f fx) := by
  let ctx (w : Str) := nativeField 0 w
  let pr (w : Str) := prep (sourceSkEncCode (ctx w))
  let dims (w : Str) := nativeField 6 (pr w)
  let nW (w : Str) := nativeField 0 (dims w)
  let qW (w : Str) := nativeField 1 (dims w)
  let N (w : Str) := decBin (nativeField 1 (ctx w))
  let mW (w : Str) := unaryM (nW w) (decBin (qW w))
  let ellW (w : Str) := unaryEll (N w)
  have hCtx (i : ℕ) : Poly (fun w : Str => nativeField i (ctx w)) := by unfold ctx; fun_prop
  have hp : Poly pr := Poly.comp (f:=prep) hP (Poly.comp (f:=sourceSkEncCode) sourceSkEncCode_poly (hField_poly 0))
  have hPr (i : ℕ) := Poly.comp (hField_poly i) hp
  have hN : Poly N := Poly.comp (f:=decBin) poly_decBin (hCtx 1)
  have hn := Poly.comp (hField_poly 0) (hPr 6)
  have hq := Poly.comp (hField_poly 1) (hPr 6)
  have hm : Poly mW := Poly.comp unaryM_poly (Poly.pair hn (Poly.comp poly_decBin hq))
  have he : Poly ellW := Poly.comp (f:=unaryEll) unaryEll_poly hN
  have hC := Poly.comp (f:=mem) hM (Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun p : Str × Str => [p.1,p.2]) (by fun_prop) (Poly.pair (hCtx 1) (hField_poly 1))))
  have hx := Poly.comp (f:=fun p : ℕ × ℕ => AvoidPlast.fixedBits (Nat.clog 2 p.1) p.2) poly_residueBits
    (Poly.pair hN (Poly.comp (f:=fun n : ℕ => n-1) (by fun_prop) (Poly.comp poly_decBin (hCtx 2))))
  let tup2 := fun p : Str × Str => BeyondDS.tup [p.1,p.2]
  have htup2 : Poly tup2 := by unfold tup2; fun_prop
  have hParams := Poly.pair hq (Poly.pair hn (Poly.pair hm (Poly.pair he (Poly.pair (hCtx 3) hC))))
  have hF' := Poly.comp (f:=f) hF (Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun p : Str × Str × Str × Str × Str × Str => [p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2])
      (by fun_prop) hParams))
  have hX' := Poly.comp (f:=fx) hX (Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun p : (Str × Str × Str × Str × Str × Str) × Str =>
       [p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2.1,p.1.2.2.2.2.1,p.1.2.2.2.2.2,p.2])
      (by fun_prop) (Poly.pair hParams hx)))
  have hRnd := Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun p : Str × Str × Str => [p.1,p.2.1,p.2.2])
      (by fun_prop) (Poly.pair (hPr 4) (Poly.pair (hPr 3) (hPr 5))))
  have hD := falseClock_poly
  have hdims := Poly.pair hq
    (Poly.pair (Poly.comp hD hn) (Poly.pair (Poly.comp hD hm)
      (Poly.pair (Poly.comp (f:=h56ProductClock) h56ProductClock_poly (Poly.pair he hm))
        (Poly.comp hD (hCtx 0)))))
  have hData := Poly.pair hX' (Poly.pair (hCtx 4) (Poly.pair (hCtx 5) (Poly.pair (hCtx 6) (hCtx 7))))
  have hDet := Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun p : (Str × Str × Str × Str × Str) × (Str × Str × Str × Str × Str) =>
      [p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2.1,p.1.2.2.2.2,
        p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2]) (by fun_prop) (Poly.pair hdims hData))
  have hRaw := Poly.comp (f:=tup2) htup2 (Poly.pair hRnd hDet)
  have hMode := Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun p : Str × Str × Str => [p.1,p.2.1,p.2.2])
      (by fun_prop) (Poly.pair (hCtx 8) (Poly.pair (hCtx 0) hRaw)))
  have hEnd := Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun p : Str × Str × Str × Str × Str => [p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2])
      (by fun_prop) (Poly.pair hMode (Poly.pair (hCtx 9) (Poly.pair (hCtx 10) (Poly.pair (hCtx 11) hF')))))
  exact ⟨hEnd.program.congr _ (fun _ => rfl)⟩

/-- The prepared key request is computable directly from a live continuation
context and a canonical set encoding. Its two homomorphic calls use the same
exact membership circuit. -/
theorem h56KeyPreparer (P : Params) (c : ℕ) (hP : P.Valid c)
    (H : HomEval) (hH : H.Efficient) :
    PolyTimeOn (h56ContextSetCode : H56Context P × Finset ℕ → Str)
      (fun p => h56KeyCode H (p.1.preparedKey H p.2)) := by
  obtain ⟨prepare,hPrepare,eqPrepare⟩ := sourcePreparedSkEnc_poly P c hP
  obtain ⟨mem,hMem,eqMem⟩ := membershipCircuitCode_polyTimeOn
  obtain ⟨⟨evalF,hF,eqF⟩,⟨evalFX,hFX,eqFX⟩⟩ := hH
  let conv := @PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable
  refine ⟨keyPreparedCode prepare mem evalF evalFX,
    stock_of_listPoly (keyPreparedCode_poly prepare mem evalF evalFX (conv hPrepare) (conv hMem) (conv hF)
      (conv hFX)),?_⟩
  rintro ⟨p,S⟩
  let n := P.n p.lam p.N
  let q := P.q p.lam p.N
  let m := P.m p.lam p.N
  let a := Nat.clog 2 p.N*m
  let C := memCircuit p.N S
  let xin := encvec p.N p.istar
  let i₀ : SkEncInput := (p.lam,p.N,p.crs,[],p.istar,p.mu)
  let pr := sourcePreparedSkEnc P i₀
  have hPos : p.N ≠ 0 := by have := p.positiveN; omega
  have hpCode := eqPrepare i₀
  have hPr : prepare (sourceSkEncCode p.code) = pr.code := by
    have hCode : sourceSkEncCode p.code = skEncInputCode i₀ := by
      simp [sourceSkEncCode,H56Context.code,skEncInputCode,i₀,nativeField,BeyondDS.untup_tup_checked]
    rw [hCode]
    exact hpCode
  have hDim : nativeField 6 pr.code = BeyondDS.tup [encNat n,encBin q] := by
    unfold nativeField pr
    rw [PreparedSkEnc.code,BeyondDS.untup_tup_checked]
    change BeyondDS.tup [encNat (sourcePreparedSkEnc P i₀).n,encBin (sourcePreparedSkEnc P i₀).q] = _
    simp [sourcePreparedSkEnc,i₀,hPos,n,q]
  have hnW : nativeField 0 (nativeField 6 pr.code) = encNat n := by
    rw [hDim]
    simp [nativeField,BeyondDS.untup_tup_checked]
  have hqW : nativeField 1 (nativeField 6 pr.code) = encBin q := by
    rw [hDim]
    simp [nativeField,BeyondDS.untup_tup_checked]
  have hRnd : BeyondDS.tup [nativeField 4 pr.code,nativeField 3 pr.code,nativeField 5 pr.code] =
      h56VectorCode (p.rawInput S).prepared := by
    change BeyondDS.tup [(BeyondDS.untup pr.code).getD 4 [],(BeyondDS.untup pr.code).getD 3 [],
      (BeyondDS.untup pr.code).getD 5 []] = _
    rw [← h56VectorCode_eq pr]
    apply h56VectorCode_congr <;>
      simp only [pr,sourcePreparedSkEnc,i₀,if_neg hPos,H56Context.rawInput,H56RawInput.prepared,Params.m]
  have hmW : unaryM (encNat n) q = encNat m := unaryM_eq n q
  have hMem' : mem (BeyondDS.tup [encBin p.N,encSet S]) = C.code := eqMem (p.N,S)
  have hF' : evalF (BeyondDS.tup [encBin q,encNat n,encNat m,encNat (Nat.clog 2 p.N),p.crs,C.code]) =
      encMat q (H.evalF q n m (Nat.clog 2 p.N) p.matrix C) :=
    eqF q n m (Nat.clog 2 p.N) p.matrix C
  have hX' : evalFX (BeyondDS.tup [encBin q,encNat n,encNat m,encNat (Nat.clog 2 p.N),p.crs,C.code,xin]) =
      encMat q (H.evalFX q n m (Nat.clog 2 p.N) p.matrix C xin) :=
    eqFX q n m (Nat.clog 2 p.N) p.matrix C xin
  have hq' : 1 < q := p.goodQ
  letI : NeZero q := ⟨by omega⟩
  have hDecode : decMat q n a p.crs = p.matrix := decMat_encMat_checked q n a p.matrix
  let hTuple := BeyondDS.untup_tup_checked
  have hFields (i : ℕ) : nativeField i p.code =
      ([encNat p.lam,encBin p.N,encBin p.istar,p.crs,encMat q p.challenge.1,
        encVec q p.challenge.2.1,encVec q p.challenge.2.2,p.mu,[p.payload],p.gk,p.equiv,p.masked] : List Str).getD i [] := by
    unfold nativeField H56Context.code
    rw [hTuple]
  unfold h56ContextSetCode keyPreparedCode
  dsimp only
  have hC0 : nativeField 0 (BeyondDS.tup [p.code,encSet S]) = p.code := by simp [nativeField,hTuple]
  have hC1 : nativeField 1 (BeyondDS.tup [p.code,encSet S]) = encSet S := by simp [nativeField,hTuple]
  rw [hC0,hC1,hPr,hnW,hqW,hRnd]
  simp only [hFields,List.getD_cons_zero,List.getD_cons_succ,decBin_encBin_checked,hmW,unaryEll_eq,
    falseClock_encNat,h56ProductClock_eq,hMem',show AvoidPlast.fixedBits (Nat.clog 2 p.N) (p.istar-1) = xin from rfl,hF',hX']
  change _ = BeyondDS.tup
    [BeyondDS.tup [[p.payload],encNat p.lam,
      BeyondDS.tup [h56VectorCode (p.rawInput S).prepared,h56RawDeterministic H (p.rawInput S)]],
      p.gk,p.equiv,p.masked,encMat q (H.evalF q n m (Nat.clog 2 p.N) p.matrix C)]
  unfold h56RawDeterministic H56Context.rawInput
  change _ = BeyondDS.tup
    [BeyondDS.tup [[p.payload],encNat p.lam, BeyondDS.tup [h56VectorCode (p.rawInput S).prepared,
      BeyondDS.tup [encBin q,List.replicate n false,List.replicate m false,List.replicate a false,
        List.replicate p.lam false,encMat q (H.evalFX q n m (Nat.clog 2 p.N) (decMat q n a p.crs) C xin),
        encMat q p.challenge.1,encVec q p.challenge.2.1,encVec q p.challenge.2.2,p.mu]]],
      p.gk,p.equiv,p.masked,encMat q (H.evalF q n m (Nat.clog 2 p.N) p.matrix C)]
  rw [hDecode]
  rfl

theorem pptSampler_h56ContextSetKey (P : Params) (c : ℕ) (hP : P.Valid c)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (G : Garb)
    (hf : F.Efficient) (hg : G.Efficient) :
    PPTSampler h56ContextSetCode (fun p : H56Context P × Finset ℕ =>
      h56KeyLaw P H F G (p.1.preparedKey H p.2)) := by
  obtain ⟨M,p,hM,hEq⟩ := pptSampler_h56Key P H F G hf hg
  exact pptSampler_recode _ _ _ (h56KeyPreparer P c hP H hH) ⟨M,p,hM,fun p => hEq _⟩

end PPSLattice.FiniteCoins
end FILE_Hybrid56KeyPrep

section FILE_Hybrid56BootWire
set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPSLattice.ReactiveTape (nativeField)
open PPSLattice.Hybrid56NativeWire
open PPSLattice.NativeNandMachine (matRows)
open PPSLattice.GadgetMatrixMachine (NativeMatrix)

structure H56BootSource (P : Params) where
  lam : ℕ
  N : ℕ
  istar : ℕ
  hLam : 1 ≤ lam
  hN : 1 ≤ N
  hGood : 1 < P.q lam N
  state : Str
  mu : Str
  payload : Bool
  input : LWESamplePair (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N+lam)

def H56BootSource.code {P : Params} (p : H56BootSource P) : Str :=
  BeyondDS.tup [encNat p.lam,encBin p.N,encBin p.istar,p.state,p.mu,[p.payload],
    lwe56Wire (P.q p.lam p.N) p.input]

def H56BootSource.dims {P : Params} (p : H56BootSource P) : C46Input :=
  ⟨p.lam,p.N,p.hLam,p.hN⟩

def H56BootSource.lifted {P : Params} (p : H56BootSource P) : Str × HalfProjection P p.lam p.N :=
  liftHybrid56Challenge P p.payload p.lam p.N p.istar (lweSplit _ _ _ _ p.input)

def H56BootSource.matrix {P : Params} (p : H56BootSource P) :
    Matrix (Fin (P.n p.lam p.N)) (Fin (Nat.clog 2 p.N*P.m p.lam p.N)) (ZMod (P.q p.lam p.N)) :=
  (lweSplit _ _ _ _ p.input).1+kronG (P.q p.lam p.N) (P.n p.lam p.N) (P.m p.lam p.N)
    (Nat.clog 2 p.N) (encvec p.N p.istar)

def H56BootSource.context {P : Params} (p : H56BootSource P) (gk eqKey masked : Str) : H56Context P :=
  ⟨p.lam,p.N,p.istar,p.matrix,p.lifted.2,p.mu,p.payload,gk,eqKey,masked,p.hN,p.hGood⟩

def H56BootSource.seed {P : Params} (p : H56BootSource P) : Str :=
  let q := P.q p.lam p.N
  let z := p.lifted
  BeyondDS.tup [encNat p.lam,encBin p.N,encBin p.istar,z.1,encMat q z.2.1,
    encVec q z.2.2.1,encVec q z.2.2.2,p.mu,[p.payload],p.state]

@[local fun_prop] private theorem bootField_poly (i : ℕ) : Poly (nativeField i) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)

private def bootClock (w : Str) : Str := (w.drop 1).map (fun _ => false)

@[local fun_prop] private theorem bootClock_poly : Poly bootClock := by unfold bootClock; fun_prop
private theorem bootClock_encNat (n : ℕ) : bootClock (encNat n) = List.replicate n false := by
  unfold bootClock
  rw [List.map_const']
  congr 1
  simp [encNat]

private def bootM (rn : Str) (q : ℕ) : Str :=
  rn.flatMap (fun _ => (q-1).bits.map (fun _ => false))

private theorem bootM_poly : Poly (fun z : Str × ℕ => bootM z.1 z.2) := by
  unfold bootM
  have hq : Poly (fun a : (Str × ℕ) × Bool => (a.1.2-1).bits) :=
    Poly.comp (f:=Nat.bits) poly_binaryDigits (by fun_prop)
  have h := Poly.list_map (f:=fun (_ : (Str × ℕ) × Bool) (_ : Bool) => false)
    (Automatic.Poly.const false) hq
  exact Poly.list_flatMap h Poly.fst

private theorem bootM_length (n q : ℕ) :
    (bootM (List.replicate n false) q).length = n*Nat.clog 2 q := by
  have hWidth : (q-1).bits.length = Nat.clog 2 q := by simp [Nat.size_eq_bits_len,clog_two_eq_size_pred]
  have hR (w : Str) : (w.flatMap fun _ => (q-1).bits.map (fun _ => false)).length =
      w.length*Nat.clog 2 q := by
    induction w with
    | nil => simp
    | cons b w ih => simp [hWidth,Nat.succ_mul,Nat.add_comm]
  unfold bootM
  rw [hR,List.length_replicate]

private def bootA (x : ℕ × Str) : Str :=
  (x.1-1).bits.flatMap (fun _ => x.2.map (fun _ => false))

private theorem bootA_poly : Poly bootA := by
  unfold bootA
  have hN : Poly (fun x : ℕ × Str => (x.1-1).bits) := Poly.comp (f:=Nat.bits) poly_binaryDigits (by fun_prop)
  have hM : Poly (fun p : (ℕ × Str) × Bool => p.1.2) := by fun_prop
  have hCl := Poly.list_map (f:=fun (_ : (ℕ × Str) × Bool) (_ : Bool) => false)
    (Automatic.Poly.const false) hM
  exact Poly.list_flatMap hCl hN

private theorem bootA_eq (N : ℕ) (m : Str) :
    bootA (N,m) = List.replicate (Nat.clog 2 N*m.length) false := by
  have hN : (N-1).bits.length = Nat.clog 2 N := by simp [Nat.size_eq_bits_len,clog_two_eq_size_pred]
  have hAux (w : Str) :
      (w.flatMap (fun _ => List.replicate m.length false)) = List.replicate (w.length*m.length) false := by
    induction w with
    | nil => simp
    | cons b w ih => rw [List.flatMap_cons,ih,← List.replicate_add,List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold bootA
  rw [List.map_const',hAux,hN]

private def bootSkEncRequest (x : Str) : Str :=
  BeyondDS.tup [nativeField 0 x,nativeField 1 x,[],[],nativeField 2 x,nativeField 4 x]

private theorem bootSkEncRequest_poly : Poly bootSkEncRequest := by
  unfold bootSkEncRequest
  fun_prop

private def bootLiftInput (prep : Str → Str) (x : Str) : LiftRequest :=
  let pr := prep (bootSkEncRequest x)
  let dims := nativeField 6 pr
  let q := decBin (nativeField 1 dims)
  let n := bootClock (nativeField 0 dims)
  let lam := bootClock (nativeField 0 x)
  let m := bootM n q
  let i := decBin (nativeField 2 x)
  let N := decBin (nativeField 1 x)
  let a := bootA (N,m)
  let bits := AvoidPlast.fixedBits (Nat.clog 2 N) (i-1)
  ((q,n,a,lam,nativeField 6 x),m,bits,(nativeField 5 x).headD false)

private theorem bootLiftInput_poly (prep : Str → Str) (hPrep : Poly prep) : Poly (bootLiftInput prep) := by
  let pr (x : Str) := prep (bootSkEncRequest x)
  have hP : Poly pr := Poly.comp (f:=prep) hPrep bootSkEncRequest_poly
  have hdims := Poly.comp (bootField_poly 6) hP
  have hq := Poly.comp (f:=decBin) poly_decBin (Poly.comp (bootField_poly 1) hdims)
  have hn := Poly.comp (f:=bootClock) bootClock_poly (Poly.comp (bootField_poly 0) hdims)
  have hL := Poly.comp (f:=bootClock) bootClock_poly (bootField_poly 0)
  have hM := Poly.comp bootM_poly (Poly.pair hn hq)
  have hI := Poly.comp (f:=fun i : ℕ => i-1) (by fun_prop) (Poly.comp (f:=decBin) poly_decBin (bootField_poly 2))
  have hN := Poly.comp (f:=decBin) poly_decBin (bootField_poly 1)
  have ha := Poly.comp (f:=bootA) bootA_poly (Poly.pair hN hM)
  have hBits := Poly.comp (f:=fun p : ℕ × ℕ => AvoidPlast.fixedBits (Nat.clog 2 p.1) p.2) poly_residueBits
    (Poly.pair hN hI)
  have hB : Poly (fun w : Str => (nativeField 5 w).headD false) := by
    simp only [List.headD_eq_getD]
    exact Poly.list_getD_comp false (bootField_poly 5) (Automatic.Poly.const 0)
  exact Poly.pair (Poly.pair hq (Poly.pair hn (Poly.pair ha (Poly.pair hL (bootField_poly 6)))))
    (Poly.pair hM (Poly.pair hBits hB))

private def encodeVecNative (z : ℕ × List ℕ) : Str :=
  MatrixResidueCodec.encode (z.1,[z.2])

private theorem encodeVecNative_poly : Poly encodeVecNative :=
  Poly.comp (f:=MatrixResidueCodec.encode) MatrixResidueCodec.poly_encode
    (show Poly (fun z : ℕ × List ℕ => (z.1,[z.2])) by fun_prop)

private theorem encodeVecNative_eq {q n : ℕ} (v : Fin n → ZMod q) :
    encodeVecNative (q,List.ofFn (fun j => (v j).val)) = encVec q v := by
  unfold encodeVecNative
  have h := MatrixResidueCodec.encode_matrix (Matrix.of (fun _ : Fin 1 => v))
  rw [List.ofFn_succ] at h
  simp only [List.ofFn_zero] at h
  change _ = encVec q (Matrix.of (fun _ : Fin 1 => v) 0)
  have h2 : encMat q (Matrix.of (fun _ : Fin 1 => v)) = encVec q v := by
    simp [encMat,List.ofFn_succ]
    rfl
  exact h.trans h2

private def bootWire (prep : Str → Str) (x : Str) : Str :=
  let r := bootLiftInput prep x
  let w := liftWire r
  let q := r.1.1
  BeyondDS.tup [nativeField 0 x,nativeField 1 x,nativeField 2 x,w.1,
    MatrixResidueCodec.encode (q,w.2.1),encodeVecNative (q,w.2.2.1),encodeVecNative (q,w.2.2.2),
    nativeField 4 x,nativeField 5 x,nativeField 3 x]

private theorem bootWire_poly (prep : Str → Str) (hP : Poly prep) : Poly (bootWire prep) := by
  let r := bootLiftInput prep
  have hr : Poly r := bootLiftInput_poly prep hP
  have hq := Poly.comp (show Poly (fun x : LiftRequest => x.1.1) by fun_prop) hr
  have hw := Poly.comp (f:=liftWire) liftWire_poly hr
  have hc := Poly.comp Poly.fst hw
  have hPm := Poly.comp (f:=MatrixResidueCodec.encode) MatrixResidueCodec.poly_encode
    (Poly.pair hq (Poly.comp (show Poly (fun w : Str × NativeMatrix × List ℕ × List ℕ => w.2.1) by fun_prop) hw))
  have hE := Poly.comp (f:=encodeVecNative) encodeVecNative_poly
    (Poly.pair hq (Poly.comp (show Poly (fun w : Str × NativeMatrix × List ℕ × List ℕ => w.2.2.1) by fun_prop) hw))
  have hU := Poly.comp (f:=encodeVecNative) encodeVecNative_poly
    (Poly.pair hq (Poly.comp (show Poly (fun w : Str × NativeMatrix × List ℕ × List ℕ => w.2.2.2) by fun_prop) hw))
  have hHead := Poly.pair (bootField_poly 0) (Poly.pair (bootField_poly 1) (Poly.pair (bootField_poly 2) hc))
  have hTail := Poly.pair (bootField_poly 4) (Poly.pair (bootField_poly 5) (bootField_poly 3))
  have hData := Poly.pair hPm (Poly.pair hE hU)
  exact Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun p : (Str × Str × Str × Str) × (Str × Str × Str) × (Str × Str × Str) =>
      [p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2,p.2.1.1,p.2.1.2.1,p.2.1.2.2,p.2.2.1,p.2.2.2.1,p.2.2.2.2])
      (by fun_prop) (Poly.pair hHead (Poly.pair hData hTail)))

/-- The actual LWE code compiles to the exact public CRS and both latent
syndrome blocks, with the mode and payload switches encoded once. -/
theorem h56BootSeed_polyTimeOn (P : Params) (c : ℕ) (hP : P.Valid c) :
    PolyTimeOn (H56BootSource.code : H56BootSource P → Str) H56BootSource.seed := by
  obtain ⟨prep,hPrep,eqPrep⟩ := sourcePreparedSkEnc_poly P c hP
  have hP' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hPrep
  refine ⟨bootWire prep,stock_of_listPoly (bootWire_poly prep hP'),?_⟩
  intro p
  let q := P.q p.lam p.N
  let n := P.n p.lam p.N
  let a := Nat.clog 2 p.N*P.m p.lam p.N
  let x : SkEncInput := (p.lam,p.N,[],[],p.istar,p.mu)
  have hNeN : p.N ≠ 0 := by have := p.hN; omega
  let pr := sourcePreparedSkEnc P x
  let ctx := p.code
  have hRequest : bootSkEncRequest ctx = skEncInputCode x := by
    simp [bootSkEncRequest,ctx,H56BootSource.code,skEncInputCode,x,nativeField,BeyondDS.untup_tup_checked]
  have hPr : prep (bootSkEncRequest ctx) = pr.code := by rw [hRequest]; exact eqPrep x
  have hDim : nativeField 6 pr.code = BeyondDS.tup [encNat n,encBin q] := by
    simp [nativeField,pr,PreparedSkEnc.code,BeyondDS.untup_tup_checked,sourcePreparedSkEnc,x,hNeN,n,q]
  let rn := List.replicate n false
  let ra := List.replicate a false
  let rb := List.replicate p.lam false
  let rm := bootM rn q
  let t : LiftRequest := ((q,rn,ra,rb,lwe56Wire q p.input),rm,encvec p.N p.istar,p.payload)
  have he : bootLiftInput prep ctx = t := by
    unfold bootLiftInput
    simp only [hPr,hDim]
    simp [ctx,H56BootSource.code,nativeField,BeyondDS.untup_tup_checked,decBin_encBin_checked,
      bootClock_encNat,t,rn,ra,rb,rm,encvec,bootA_eq,bootM_length,a,Params.m,n,q]
  have hQ : 1 < q := p.hGood
  letI : NeZero q := ⟨by omega⟩
  have hM : rm.length = P.m p.lam p.N := bootM_length n q
  have hLift : liftWire t =
      (p.lifted.1,matRows p.lifted.2.1,List.ofFn (fun j => (p.lifted.2.2.1 j).val),
        List.ofFn (fun j => (p.lifted.2.2.2 j).val)) :=
    liftWire_lwe56Wire P p.lam p.N p.istar p.payload rn ra rb rm List.length_replicate
      List.length_replicate List.length_replicate hM p.input
  unfold bootWire
  change _ = p.seed
  simp only [show bootLiftInput prep p.code = t from he,hLift]
  change BeyondDS.tup [nativeField 0 ctx,nativeField 1 ctx,nativeField 2 ctx,p.lifted.1,
    MatrixResidueCodec.encode (q,matRows p.lifted.2.1),
    encodeVecNative (q,List.ofFn (fun j => (p.lifted.2.2.1 j).val)),
    encodeVecNative (q,List.ofFn (fun j => (p.lifted.2.2.2 j).val)),
    nativeField 4 ctx,nativeField 5 ctx,nativeField 3 ctx] = _
  rw [show MatrixResidueCodec.encode (q,matRows p.lifted.2.1) = encMat q p.lifted.2.1
    from MatrixResidueCodec.encode_matrix _,encodeVecNative_eq,encodeVecNative_eq]
  simp [H56BootSource.seed,ctx,H56BootSource.code,nativeField,BeyondDS.untup_tup_checked,q]

end PPSLattice.FiniteCoins
end FILE_Hybrid56BootWire

section FILE_Hybrid56Boot
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPSLattice.ReactiveTape (nativeField)

@[local fun_prop] private theorem bootGet_poly (i : ℕ) : Poly (nativeField i) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)

def h56SetupContext {P : Params} (p : H56BootSource P) (nonce gk eqKey masked : Str) : Str :=
  let kw := (p.context gk eqKey masked).code
  let crs := p.lifted.1
  let current := BeyondDS.tup [crs,BeyondDS.tup [nonce,masked]]
  let norm := BeyondDS.tup [encNat p.lam,encBin p.N,crs,BeyondDS.tup [eqKey,gk],nonce]
  BeyondDS.tup [BeyondDS.tup [norm,kw],p.state,current,encBin p.istar,[p.payload]]

noncomputable def h56SetupLaw (P : Params) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (F : SEPRF) (G : Garb) (p : H56BootSource P) : PMF Str :=
  let L := c46L P sC G p.lam p.N
  (AvgPHETH.uniformDist p.lam).bind fun nonce =>
    (G.setup p.lam (sC p.lam p.N (P.n p.lam p.N) (P.q p.lam p.N)) (c46InLen P p.lam p.N)).bind fun gk =>
      (F.sim1 p.lam L nonce).bind fun equiv =>
        (AvgPHETH.uniformDist L).map fun masked => h56SetupContext p nonce gk equiv masked

private def h56SetupPrep (dims len : Str → Str) (x : Str) : Str :=
  let w := BeyondDS.tup [nativeField 0 x,nativeField 1 x]
  let d := dims w
  BeyondDS.tup [nativeField 0 d,nativeField 1 d,nativeField 2 d,len w]

private theorem h56SetupPrep_poly (dims len : Str → Str) (hd : Poly dims) (hl : Poly len) :
    Poly (h56SetupPrep dims len) := by
  let pick (w : Str) := BeyondDS.tup [nativeField 0 w,nativeField 1 w]
  have hPick : Poly pick := by unfold pick; fun_prop
  have hDim := Poly.comp (f:=dims) hd hPick
  have hF (i : ℕ) := Poly.comp (bootGet_poly i) hDim
  have hL := Poly.comp (f:=len) hl hPick
  exact Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun p : Str × Str × Str × Str => [p.1,p.2.1,p.2.2.1,p.2.2.2])
      (by fun_prop) (Poly.pair (hF 0) (Poly.pair (hF 1) (Poly.pair (hF 2) hL))))

private def assembleBoot (seed : Str → Str) (w : Str × Str) : Str :=
  let base := seed w.1
  let prev := nativeField 0 w.2
  let keys := nativeField 0 prev
  let nonce := nativeField 0 keys
  let gk := nativeField 1 keys
  let eqKey := nativeField 1 prev
  let masked := nativeField 1 w.2
  let ctx := BeyondDS.tup ((BeyondDS.untup base).take 9 ++ [gk,eqKey,masked])
  let crs := nativeField 3 base
  let norm := BeyondDS.tup [nativeField 0 base,nativeField 1 base,crs,BeyondDS.tup [eqKey,gk],nonce]
  let current := BeyondDS.tup [crs,BeyondDS.tup [nonce,masked]]
  BeyondDS.tup [BeyondDS.tup [norm,ctx],nativeField 9 base,current,nativeField 2 base,nativeField 8 base]

private theorem assembleBoot_poly (seed : Str → Str) (hSeed : Poly seed) :
    Poly (assembleBoot seed) := by
  let base (p : Str × Str) := seed p.1
  have hB : Poly base := Poly.comp (f:=seed) hSeed Poly.fst
  have hF (i : ℕ) := Poly.comp (bootGet_poly i) hB
  have hP := Poly.comp (bootGet_poly 0) (Poly.snd : Poly (fun p : Str × Str => p.2))
  have hKeys := Poly.comp (bootGet_poly 0) hP
  have hNonce := Poly.comp (bootGet_poly 0) hKeys
  have hg := Poly.comp (bootGet_poly 1) hKeys
  have he := Poly.comp (bootGet_poly 1) hP
  have hMasked := Poly.comp (bootGet_poly 1) (Poly.snd : Poly (fun p : Str × Str => p.2))
  let tup2 := fun a : Str × Str => BeyondDS.tup [a.1,a.2]
  have hT2 : Poly tup2 := by unfold tup2; fun_prop
  let tup3 := fun a : Str × Str × Str => BeyondDS.tup [a.1,a.2.1,a.2.2]
  have hL3 : Poly (fun a : Str × Str × Str => [a.1,a.2.1,a.2.2]) := by fun_prop
  have hT3 : Poly tup3 := Poly.comp (f:=BeyondDS.tup) tupleBits_poly hL3
  have hTail := Poly.comp (f:=fun a : Str × Str × Str => [a.1,a.2.1,a.2.2]) hL3 (Poly.pair hg (Poly.pair he hMasked))
  have hHead := Poly.comp (f:=fun xs : List Str × ℕ => xs.1.take xs.2)
    (show Poly (fun xs : List Str × ℕ => xs.1.take xs.2) from ⟨PolyProgram.listTake enc ([] : Str)⟩)
    (Poly.pair (Poly.comp (f:=BeyondDS.untup) untupleBits_poly hB) (Automatic.Poly.const 9))
  have hCtx := Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun a : List Str × List Str => a.1++a.2) Poly.list_append (Poly.pair hHead hTail))
  have hMSK := Poly.comp (f:=tup2) hT2 (Poly.pair he hg)
  let tup5 := fun a : Str × Str × Str × Str × Str => BeyondDS.tup [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2]
  have hT5 : Poly tup5 := by unfold tup5; fun_prop
  have hNorm := Poly.comp (f:=tup5) hT5
    (Poly.pair (hF 0) (Poly.pair (hF 1) (Poly.pair (hF 3) (Poly.pair hMSK hNonce))))
  have hExt := Poly.comp (f:=tup2) hT2 (Poly.pair hNorm hCtx)
  have hCurrent := Poly.comp (f:=tup2) hT2
    (Poly.pair (hF 3) (Poly.comp (f:=tup2) hT2 (Poly.pair hNonce hMasked)))
  have hOut := Poly.comp (f:=tup5) hT5
    (Poly.pair hExt (Poly.pair (hF 9) (Poly.pair hCurrent (Poly.pair (hF 2) (hF 8)))))
  exact ⟨hOut.program.congr _ (fun _ => rfl)⟩

theorem pptSampler_h56Setup (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (F : SEPRF) (G : Garb) (hF : F.Efficient) (hG : G.Efficient) (hBlind : G.IsBlindGarb) :
    PPTSampler H56BootSource.code (h56SetupLaw P sC F G) := by
  obtain ⟨dims,hDims,eqDims⟩ := construction46_dimension_codes_poly P c hP K sC hK
  obtain ⟨len,hLen,eqLen⟩ := construction46_garbled_length_poly P c hP K sC hK G hG hBlind
  obtain ⟨seed,hSeed,eqSeed⟩ := h56BootSeed_polyTimeOn P c hP
  let conv := @PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable
  let args (p : H56BootSource P) : H56PreludeArgs :=
    (p.lam,sC p.lam p.N (P.n p.lam p.N) (P.q p.lam p.N),c46InLen P p.lam p.N,c46L P sC G p.lam p.N)
  have hPrep : PolyTimeOn H56BootSource.code (h56PreludeCode ∘ args) := by
    refine ⟨h56SetupPrep dims len,stock_of_listPoly (h56SetupPrep_poly dims len (conv hDims) (conv hLen)),?_⟩
    intro p
    have hC : BeyondDS.tup [nativeField 0 p.code,nativeField 1 p.code] = p.dims.code := by
      simp [nativeField,H56BootSource.code,H56BootSource.dims,C46Input.code,BeyondDS.untup_tup_checked]
    unfold h56SetupPrep
    rw [hC]
    dsimp only
    rw [eqDims p.dims,eqLen p.dims]
    simp [nativeField,BeyondDS.untup_tup_checked,h56PreludeCode,Function.comp_def,args,H56BootSource.dims]
  obtain ⟨M,p,hM,hLaw⟩ := pptSampler_h56Prelude F G hF hG
  have hPre : PPTSampler H56BootSource.code (fun p => h56PreludeLaw F G (args p)) :=
    pptSampler_recode _ _ _ hPrep ⟨M,p,hM,fun x => hLaw (args x)⟩
  have hBoot := pptSampler_map_code (assembleBoot seed) (assembleBoot_poly seed (conv hSeed)) hPre
  convert hBoot using 1
  funext p
  unfold h56SetupLaw h56PreludeLaw
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def,args]
  congr 1
  funext nonce
  congr 1
  funext gk
  congr 1
  funext key
  congr 1
  funext masked
  unfold assembleBoot h56SetupContext
  rw [eqSeed p]
  unfold H56BootSource.seed H56BootSource.context H56Context.code H56Context.crs nativeField
  simp only [BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ,List.take_succ_cons,
    List.take_zero,List.cons_append,List.nil_append]
  rfl

end PPSLattice.FiniteCoins
end FILE_Hybrid56Boot

section FILE_EventBounds
open scoped ENNReal
set_option autoImplicit false

namespace PPSLattice

/-- Pointwise changes to a conditional acceptance probability are averaged by the outer law. -/
theorem bind_true_le_add_average {α : Type} (p : PMF α)
    (f g : α → PMF Bool) (error : α → ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + error a) :
    (p.bind f) true ≤ (p.bind g) true + ∑' a, p a * error a := by
  rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro a
  rw [← mul_add]
  gcongr
  exact h a

/-- Uniform pointwise probability errors remain bounded by the same error after sampling. -/
theorem bind_true_le_add_uniform {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (ε : ℝ≥0∞) (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤ (p.bind g) true + ε := by
  simpa only [ENNReal.tsum_mul_right, p.tsum_coe, one_mul] using
    bind_true_le_add_average p f g (fun _ => ε) h

theorem bind_true_mono {α : Type} (p : PMF α) (f g : α → PMF Bool)
    (h : ∀ a, f a true ≤ g a true) : (p.bind f) true ≤ (p.bind g) true := by
  rw [PMF.bind_apply, PMF.bind_apply]
  apply ENNReal.tsum_le_tsum
  intro a
  gcongr
  exact h a

/-- Aborting on an event can reduce acceptance by at most its probability plus the
uniform difference in the trials that continue. -/
theorem bind_abort_true_le {α : Type} (p : PMF α) (bad : α → Bool)
    (f g : α → PMF Bool) (ε : ℝ≥0∞)
    (h : ∀ a, f a true ≤ g a true + ε) :
    (p.bind f) true ≤
      (p.bind fun a => if bad a then PMF.pure false else g a) true + ε + (p.map bad) true := by
  let error (a : α) : ℝ≥0∞ := ε + if bad a then 1 else 0
  have h1 : ∀ a, f a true ≤ (if bad a then PMF.pure false else g a) true + error a := by
    intro a
    cases hb : bad a
    · simpa [hb,error] using h a
    · simpa [hb,error] using ((f a).coe_le_one true).trans
        (show (1 : ℝ≥0∞) ≤ ε + 1 from le_add_self)
  have hs : (∑' a, p a * (if bad a then (1 : ℝ≥0∞) else 0)) = (p.map bad) true := by
    rw [PMF.map_apply]
    apply tsum_congr
    intro a
    cases bad a <;> simp
  have hsum : (∑' a, p a * error a) = ε + (p.map bad) true := by
    simp only [error,mul_add,ENNReal.tsum_add, ENNReal.tsum_mul_right,p.tsum_coe,one_mul,hs]
  rw [add_assoc, ← hsum]
  exact bind_true_le_add_average p f _ error h1

end PPSLattice
end FILE_EventBounds

section FILE_Hybrid56ReplayRuntime
set_option autoImplicit false
set_option maxHeartbeats 2500000
open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal BigOperators
namespace BeyondDS

theorem tup_two_length (a b : Str) : (tup [a,b]).length = 2*a.length+2*b.length+4 := by
  simp [tup, selfDelim]
  omega
theorem tuple_leftInverse : Function.LeftInverse untup tup := untup_tup_checked

end BeyondDS
namespace PPSLattice

theorem encNatLength_poly : Poly (fun xs : Str => encNat xs.length) := by
  have hm : Poly (fun xs : Str => xs.map fun _ => true) :=
    Poly.list_map (Automatic.Poly.const (α:=Str × Bool) true) Poly.identity
  have h := Poly.comp (f := fun p : Str × Str => p.1 ++ p.2) Poly.list_append
    (Poly.pair hm (Automatic.Poly.const ([false] : Str)))
  exact ⟨h.program.congr _ (by
    intro xs
    simp [encNat, List.map_const'])⟩

theorem takeBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).take (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.take p.2)
    (show Poly (fun p : Str × ℕ => p.1.take p.2) from ⟨PolyProgram.listTake encodeBool false⟩)
    (Poly.pair hf hg)

theorem dropBits_poly {α : Type} [Coding α] {f : α → Str} {g : α → ℕ}
    (hf : Poly f) (hg : Poly g) : Poly (fun a => (f a).drop (g a)) :=
  Poly.comp (f := fun p : Str × ℕ => p.1.drop p.2)
    (show Poly (fun p : Str × ℕ => p.1.drop p.2) from ⟨PolyProgram.listDrop encodeBool false⟩)
    (Poly.pair hf hg)

private theorem poly_nat_pow {α : Type} [Coding α] {f : α → ℕ} (hf : Poly f) (n : ℕ) :
    Poly (fun a => (f a)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using Automatic.Poly.const (α:=α) (1:ℕ)
  | succ n ih =>
    simp only [pow_succ]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul (Poly.pair ih hf)

theorem poly_eval_polynomial (p : Polynomial ℕ) : Poly p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 + p.2) Poly.nat_add (Poly.pair hp hq)
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Poly.comp (f := fun p : ℕ × ℕ => p.1 * p.2) Poly.nat_mul
      (Poly.pair (Automatic.Poly.const (c : ℕ)) (poly_nat_pow Poly.identity n))

theorem decBin_eq_wordValue (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    change Nat.bit a (decBin as) = a.toNat+2*Word.value as
    rw [ih]
    cases a <;> simp [Nat.bit, Nat.add_comm]

theorem reactiveStep_uniform (D : RestrictedDec.Adversary) (lam r : ℕ)
    (state input : Str) (hr : D.p.eval lam ≤ r) :
    (AvgPHETH.uniformDist r).map (reactiveStep D lam state input) = D.activate lam state input := by
  let cap := D.p.eval lam
  let run : Str → Str × Str := fun tape =>
    let out := BeyondDS.untup (D.f (BeyondDS.tup [encNat lam,state,input,tape]))
    ((out.getD 0 []).take cap,(out.getD 1 []).take cap)
  change (AvgPHETH.uniformDist r).map (run ∘ List.take cap) = _
  rw [← PMF.map_comp, uniformDist_take _ _ hr]
  unfold AvgPHETH.uniformDist RestrictedDec.Adversary.activate
  rw [PMF.map_comp]
  rfl

/-- Compile a reactive step with an explicit unary clock and arbitrary state. -/
theorem reactiveStep_poly (D : RestrictedDec.Adversary) (hD : Poly D.f) :
    Poly (fun a : Str × Str × Str × Str => reactiveStep D a.1.length a.2.1 a.2.2.1 a.2.2.2) := by
  let Budget : (Str × Str × Str × Str) → ℕ := fun a => D.p.eval a.1.length
  have hBudget : Poly Budget := Poly.comp (f := D.p.eval) (poly_eval_polynomial D.p) (by fun_prop)
  have hClock := Poly.comp (f := fun w : Str => encNat w.length) encNatLength_poly
    (Poly.fst (α:=Str) (β:=Str×Str×Str))
  have hTape := takeBits_poly (show Poly (fun a : Str × Str × Str × Str => a.2.2.2) by fun_prop) hBudget
  have hArgs : Poly (fun a : Str × Str × Str × Str =>
      [encNat a.1.length,a.2.1,a.2.2.1,a.2.2.2.take (Budget a)]) := by
    exact Poly.comp (f := fun a : Str × Str × Str × Str => [a.1,a.2.1,a.2.2.1,a.2.2.2])
      (by fun_prop) (Poly.pair hClock (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) hTape)))
  have hResult := Poly.comp (f := BeyondDS.untup) untupleBits_poly
    (Poly.comp (f:=D.f) hD (Poly.comp (f := BeyondDS.tup) tupleBits_poly hArgs))
  exact Poly.pair
    (takeBits_poly (Poly.list_getD_comp [] hResult (Automatic.Poly.const 0)) hBudget)
    (takeBits_poly (Poly.list_getD_comp [] hResult (Automatic.Poly.const 1)) hBudget)

private theorem poly_map_false {α β : Type} [Coding α] [Coding β] [Inhabited β]
    {f : α → List β} (hf : Poly f) : Poly (fun a => List.replicate (f a).length false) := by
  have h : Poly (fun a => (f a).map fun _ => false) :=
    Poly.list_map (Automatic.Poly.const false) hf
  simpa only [List.map_const'] using h

private theorem falseClock_mul (a b : ℕ) :
    (List.replicate a false).flatMap (fun _ => List.replicate b false) = List.replicate (a*b) false := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ, List.flatMap_cons, ih, ← List.replicate_add, Nat.succ_mul, Nat.add_comm]

/-- Any fixed polynomial in an input's unary clock can itself be emitted as
a unary clock by a deterministic polynomial-time machine. -/
theorem poly_falseClock_eval (p : ℕ[X]) :
    Poly (fun w : Str => List.replicate (p.eval w.length) false) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he (w : Str) : List.replicate ((p+q).eval w.length) false =
        List.replicate (p.eval w.length) false ++ List.replicate (q.eval w.length) false := by
      rw [Polynomial.eval_add, List.replicate_add]
    exact ⟨(Poly.comp (f:=fun p : Str × Str => p.1++p.2) Poly.list_append
      (Poly.pair hp hq)).program.congr _ (fun w => (he w).symm)⟩
  | monomial d c =>
    have hpow (d : ℕ) : Poly (fun w : Str => List.replicate (w.length^d) false) := by
      induction d with
      | zero => simpa using (Automatic.Poly.const (α:=Str) ([false] : Str))
      | succ d ih =>
        have hclock := poly_map_false (show Poly (fun x : Str × Bool => x.1) from Poly.fst)
        have hn := Poly.list_flatMap (f := fun (w : Str) (_ : Bool) => List.replicate w.length false) hclock ih
        exact ⟨hn.program.congr _ (fun w => by simp [falseClock_mul,pow_succ])⟩
    have hc := Poly.list_flatMap (f := fun (w : Str) (_ : Bool) => List.replicate (w.length^d) false)
      (Poly.comp (f := (fun w : Str => List.replicate (w.length^d) false)) (hpow d) Poly.fst)
      (Automatic.Poly.const (List.replicate c false))
    exact ⟨hc.program.congr _ (fun w => by simp [falseClock_mul])⟩


end PPSLattice
namespace PPSLattice.ReactiveTape

theorem step_poly (f : Step) (hf : Poly f) : Poly (step f) := by
  let request (p : State × Bool) := p.1
  have hTape : Poly (fun p : State × Bool => p.1.2.2) := by fun_prop
  have hSlots : Poly (fun p : State × Bool => p.1.1.2.2.length) := by fun_prop
  have hFrame : Poly (fun p : State × Bool => p.1.2.1) := by fun_prop
  let fromStep (p : State × Bool) :=
    f (p.1.1.1,p.1.2.1.2.2,p.1.2.2.take p.1.1.2.2.length)
  have hr : Poly fromStep := Poly.comp (f := f) hf
    (Poly.pair (by fun_prop) (Poly.pair (by fun_prop) (takeBits_poly hTape hSlots)))
  let out (p : State × Bool) := if p.1.2.1.1 then p.1.2.1 else fromStep p
  have hDone : Poly (fun p : State × Bool => decide (p.1.2.1.1 = true)) := by
    simpa using (show Poly (fun p : State × Bool => p.1.2.1.1) by fun_prop)
  have hOut : Poly out := Poly.ite_prop hDone hFrame hr
  have hFlag := Poly.comp Poly.fst hOut
  have hBit := Poly.comp (Poly.comp Poly.fst Poly.snd) hOut
  have hData := takeBits_poly (Poly.comp (Poly.comp Poly.snd Poly.snd) hOut)
    (show Poly (fun p : State × Bool => p.1.1.2.1.length) by fun_prop)
  exact Poly.pair (by fun_prop) (Poly.pair (Poly.pair hFlag (Poly.pair hBit hData)) (dropBits_poly hTape hSlots))

private theorem step_bounds (f : Step) (s : State) (u : Bool) :
    (step f (s,u)).1 = s.1 ∧
      (step f (s,u)).2.1.2.2.length ≤ s.1.2.1.length ∧
      (step f (s,u)).2.2.length ≤ s.2.2.length := by
  dsimp [step]
  exact ⟨rfl,List.length_take_le _ _,by simp⟩

private theorem fold_bounds (f : Step) (as : Str) (s : State) :
    let r := as.foldl (fun s b => step f (s,b)) s
    r.1 = s.1 ∧ r.2.1.2.2.length ≤ max s.2.1.2.2.length s.1.2.1.length ∧
      r.2.2.length ≤ s.2.2.length := by
  induction as generalizing s with
  | nil => exact ⟨rfl,le_max_left _ _,le_refl _⟩
  | cons b as ih =>
    obtain ⟨hr,hm,ht⟩ := ih (step f (s,b))
    obtain ⟨hc,hm',ht'⟩ := step_bounds f s b
    refine ⟨hr.trans hc,hm.trans ?_,ht.trans ht'⟩
    rw [hc,max_eq_right hm']
    exact le_max_right _ _

private theorem frame_enc_length (s : Frame) : (enc s).length = 3*s.2.2.length+6 := by
  change (encodePair encodeBool (encodePair encodeBool (encodeList encodeBool)) s).length = _
  simp [encodePair_length, encodeBool, BooleanLists.length]
  omega

private theorem fold_size_bound (f : Step) (as : Str) (s : State) (pre suf : Str)
    (_ : as = pre++suf) :
    (enc (pre.foldl (fun s b => step f (s,b)) s)).length ≤
      ((4 : Polynomial ℕ)*X+4).eval (enc (as,s)).length := by
  let r := pre.foldl (fun s b => step f (s,b)) s
  obtain ⟨hCfg,hFrame,hTape⟩ := fold_bounds f pre s
  have hGuard : s.1.2.1.length ≤ (enc s.1).length := by
    change s.1.2.1.length ≤ (encodePair (encodeList encodeBool)
      (encodePair (encodeList encodeBool) (encodeList encodeBool)) s.1).length
    simp only [encodePair_length, BooleanLists.length]
    omega
  change (enc r).length ≤ _
  have hSize (t : State) : (enc t).length = 2*(enc t.1).length+1+
      (2*(enc t.2.1).length+1+(enc t.2.2).length) := by
    have h₁ : (enc t).length = 2*(enc t.1).length+1+(enc t.2).length :=
      encodePair_length (α:=Config) (β:=Frame × Str) enc enc t
    have h₂ : (enc t.2).length = 2*(enc t.2.1).length+1+(enc t.2.2).length :=
      encodePair_length (α:=Frame) (β:=Str) enc enc t.2
    rw [h₁,h₂]
  have hA : (enc (as,s)).length = 2*(enc as).length+1+(enc s).length := encodePair_length _ _ _
  change r.1 = s.1 at hCfg
  change r.2.2.length ≤ s.2.2.length at hTape
  rw [hSize r,hA,hSize s,hCfg,frame_enc_length,frame_enc_length]
  change _ ≤ _
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  have ht : (enc r.2.2).length ≤ (enc s.2.2).length := by
    change (encodeList encodeBool r.2.2).length ≤ (encodeList encodeBool s.2.2).length
    simp only [BooleanLists.length]
    omega
  change r.2.1.2.2.length ≤ max _ _ at hFrame
  omega

theorem fold_poly (f : Step) (hf : Poly f) :
    Poly (fun p : Str × State => p.1.foldl (fun s b => step f (s,b)) p.2) :=
  ⟨(step_poly f hf).program.listFold false ((4 : Polynomial ℕ)*X+4) (fold_size_bound f)⟩

theorem run_poly (f : Step) (hf : Poly f) : Poly (run f) := by
  have hFold := fold_poly f hf
  have hEnd : Poly (fun s : State => if s.2.1.1 then s.2.1.2.1 else s.2.2.headD false) := by
    have hBit := Poly.list_head_comp false (show Poly (fun s : State => s.2.2) by fun_prop)
    rw [show (fun s : State => if s.2.1.1 then s.2.1.2.1 else s.2.2.headD false) =
      fun s => if s.2.1.1 = true then s.2.1.2.1 else s.2.2.head?.getD false by
        funext s; simp]
    have hDone : Poly (fun s : State => decide (s.2.1.1 = true)) := by
      simpa using (show Poly (fun s : State => s.2.1.1) by fun_prop)
    exact Poly.ite_prop hDone (by fun_prop) hBit
  exact Poly.comp (f := fun s : State => if s.2.1.1 then s.2.1.2.1 else s.2.2.headD false) hEnd hFold

private theorem fold_terminal (f : Step) (as : Str) (s : State)
    (h : s.2.1.1 = true) :
    (as.foldl (fun s b => step f (s,b)) s).2.1.1 = true ∧
    (as.foldl (fun s b => step f (s,b)) s).2.1.2.1 = s.2.1.2.1 := by
  induction as generalizing s with
  | nil => exact ⟨h,rfl⟩
  | cons b as ih =>
    have hs : (step f (s,b)).2.1.1 = true := by simp [step,h]
    have hb : (step f (s,b)).2.1.2.1 = s.2.1.2.1 := by simp [step,h]
    obtain ⟨h₁,h₂⟩ := ih (step f (s,b)) hs
    exact ⟨h₁,h₂.trans hb⟩

theorem run_terminal (f : Step) (as : Str) (s : State)
    (h : s.2.1.1 = true) : run f (as,s) = s.2.1.2.1 := by
  obtain ⟨h₁,h₂⟩ := fold_terminal f as s h
  unfold run
  dsimp only
  rw [if_pos h₁]
  exact h₂

private theorem bind_congr_fair_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h _ ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha,zero_mul,zero_mul]

/-- The compiled fold on a single fair tape has the exact recursive
independent-coin game law. The last fair bit implements fuel exhaustion. -/
theorem run_uniform (f : Step) (cfg : Config) (fuel frame : Str) (bit : Bool) :
    (AvgPHETH.uniformDist (fuel.length*cfg.2.2.length+1)).map
      (fun tape => run f (fuel,cfg,(false,bit,frame),tape)) =
      law f cfg fuel.length frame := by
  induction fuel generalizing frame bit with
  | nil =>
    simp only [List.length_nil,Nat.zero_mul,Nat.zero_add,law]
    change (AvgPHETH.uniformDist (0+1)).map (fun tape => tape.headD false) = PMF.uniformOfFintype Bool
    rw [uniformDist_succ,uniformDist_zero,PMF.map_bind]
    simp [PMF.pure_map]
  | cons head fuel ih =>
    let w := cfg.2.2.length
    let k := fuel.length*w+1
    have hl : (head :: fuel).length*w+1 = w+k := by
      simp [w,k,Nat.succ_mul]
      omega
    rw [hl, ← uniformDist_append, PMF.map_bind]
    change ((AvgPHETH.uniformDist w).bind (fun pref => _)) = _
    rw [show (head :: fuel).length = fuel.length+1 from rfl, law]
    apply bind_congr_fair_support
    intro pref hp
    have hlen := uniformDist_support_length w hp
    let next := f (cfg.1,frame,pref)
    have hstep (suff : Str) :
        step f ((cfg,(false,bit,frame),pref++suff),head) =
          (cfg,(next.1,next.2.1,next.2.2.take cfg.2.1.length),suff) := by
      unfold step
      dsimp only [Prod.fst,Prod.snd]
      simp only [Bool.false_eq_true, if_false]
      rw [List.take_left' hlen,List.drop_left' hlen]
    rw [PMF.map_comp]
    have hfunc : ((fun tape => run f (head :: fuel,cfg,(false,bit,frame),tape)) ∘ (pref ++ ·)) =
        fun suff => run f (fuel,cfg,(next.1,next.2.1,next.2.2.take cfg.2.1.length),suff) := by
      funext suff
      unfold Function.comp run
      dsimp only [Prod.fst,Prod.snd,List.foldl_cons]
      rw [hstep]
    rw [hfunc]
    change _ = (if next.1 then PMF.pure next.2.1 else law f cfg fuel.length (next.2.2.take cfg.2.1.length))
    cases h : next.1 with
    | true =>
      simp only [if_true]
      have he : (fun suff => run f (fuel,cfg,(true,next.2.1,next.2.2.take cfg.2.1.length),suff)) =
          Function.const Str next.2.1 :=
        funext (fun suff => run_terminal f fuel (cfg,(true,next.2.1,next.2.2.take cfg.2.1.length),suff) rfl)
      rw [he,PMF.map_const]
    | false =>
      exact ih (next.2.2.take cfg.2.1.length) next.2.1
theorem law_succ_eq (f : Step) (cfg : Config) (n : ℕ) (frame : Str) :
    law f cfg (n+1) frame = (compiledStepLaw f cfg frame).bind (resume (law f cfg n)) := by
  unfold law compiledStepLaw
  rw [PMF.bind_map]
  congr 1
  funext c
  unfold observe Function.comp
  dsimp only
  by_cases h : (f (cfg.1,frame,c)).1 = true <;> simp [resume,h]

theorem ppsAbort_step_eq (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (reject : Str → Bool)
    (remaining : ℕ) (state input : Str) :
    ppsRunAbortQuery E A lam N crs msk istar payload reject (remaining+1) state input =
      (abortStep E A lam N crs msk istar payload reject remaining state input).bind
        (resumePPS (ppsRunAbortQuery E A lam N crs msk istar payload reject remaining)) := by
  unfold abortStep
  rw [ppsRunAbortQuery,PMF.bind_bind]
  apply congrArg (PMF.bind (A.activate lam state input))
  funext r
  cases decPMove r.2 with
  | guess b =>
    simp [fairStop,PMF.bind_map,resumePPS,Function.comp_def,PMF.bind_pure]
  | query i mu =>
    by_cases h : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
    · simp only [if_pos h,PMF.bind_bind]
      apply congrArg (PMF.bind (E.skEnc lam N crs msk i mu))
      funext ct
      split <;> simp [resumePPS]
    · simp only [if_neg h, PMF.pure_bind, resumePPS]
  | setS S =>
    by_cases h : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
    · simp only [if_pos h,PMF.bind_bind]
      apply congrArg (PMF.bind (E.kgen lam N crs msk S))
      funext sk
      cases remaining with
      | zero => simp [fairStop,PMF.bind_map,resumePPS,Function.comp_def,PMF.bind_pure]
      | succ n =>
        rw [PMF.bind_bind]
        apply congrArg (PMF.bind (A.activate lam r.1 sk))
        funext r'
        cases decPMove r'.2 <;> simp [fairStop,PMF.bind_map,resumePPS,Function.comp_def,PMF.bind_pure]
    · simp [h,fairStop,PMF.bind_map,resumePPS,Function.comp_def,PMF.bind_pure]


end PPSLattice.ReactiveTape
namespace PPSLattice.ReactiveTape

@[local fun_prop] theorem nativeField_poly (i : ℕ) : Poly (nativeField i) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)

@[local fun_prop] theorem nativeBits_poly : Poly decBin :=
  ⟨poly_wordValue.program.congr _ (fun w => (decBin_eq_wordValue w).symm)⟩

@[local fun_prop] theorem nativeGetD_poly (i : ℕ) : Poly (fun w : Str => w.getD i false) :=
  Poly.list_getD_comp false Poly.identity (Automatic.Poly.const i)

@[local fun_prop] theorem nativeTag_poly (b : Bool) : Poly (nativeTag b) := by
  have h : Poly (fun w : Str => decide (w.getD 1 false = b)) := by
    cases b with
    | false =>
      refine ⟨(Poly.comp Poly.bool_not (nativeGetD_poly 1)).program.congr _ ?_⟩
      intro w
      cases w.getD 1 false <;> rfl
    | true =>
      refine ⟨(nativeGetD_poly 1).program.congr _ ?_⟩
      intro w
      cases w.getD 1 false <;> rfl
  unfold nativeTag
  fun_prop

theorem nativeTag_iff (b : Bool) (w : Str) : nativeTag b w = true ↔ w = [false,b] := by
  cases w with
  | nil => simp [nativeTag]
  | cons a w =>
    cases w with
    | nil => simp [nativeTag]
    | cons c tail =>
      cases a <;> cases c <;> cases b <;> cases tail <;> simp [nativeTag]

@[local fun_prop] theorem validNativeQuery_poly : Poly validNativeQuery := by
  have h : Poly (fun p : ℕ × ℕ × ℕ × Str × ℕ =>
      decide (1 ≤ p.2.2.1) && decide (p.2.2.1 ≤ p.1) &&
        !(decide (p.2.2.1 = p.2.1)) && decide (p.2.2.2.1.length = p.2.2.2.2)) := by
    fun_prop
  exact ⟨h.program.congr _ (fun p => by simp [validNativeQuery,Finset.mem_Icc,Bool.and_assoc])⟩

@[local fun_prop] theorem validNativeSet_poly : Poly validNativeSet := by
  have hS : Poly (fun p : NativeSetInput => BeyondDS.untup p.2.2.2) :=
    Poly.comp untupleBits_poly (by fun_prop)
  have hB : Poly (fun p : NativeSetInput × Str => nativeSetBad p.1.1 p.2) := by
    unfold nativeSetBad
    fun_prop
  have hM : Poly (fun p : NativeSetInput × Str => nativeSetMatches p.1.2.1 p.2) := by
    unfold nativeSetMatches
    fun_prop
  have hRange : Poly (fun p : NativeSetInput => ((BeyondDS.untup p.2.2.2).filter (nativeSetBad p.1)).isEmpty) :=
    Poly.comp Poly.list_empty (Poly.list_filter hB hS)
  have hChoose : Poly (fun p : NativeSetInput => !((BeyondDS.untup p.2.2.2).filter (nativeSetMatches p.2.1)).isEmpty) :=
    Poly.comp Poly.bool_not (Poly.comp Poly.list_empty (Poly.list_filter hM hS))
  have hIf : Poly (fun p : NativeSetInput => if p.2.2.1 then
      !(!((BeyondDS.untup p.2.2.2).filter (nativeSetMatches p.2.1)).isEmpty)
    else !((BeyondDS.untup p.2.2.2).filter (nativeSetMatches p.2.1)).isEmpty) :=
    Poly.ite_prop (by simpa using (show Poly (fun p : NativeSetInput => p.2.2.1) by fun_prop))
      (Poly.comp Poly.bool_not hChoose) hChoose
  exact Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) Poly.bool_and (Poly.pair hRange hIf)

private theorem filter_empty_iff {α : Type} (p : α → Bool) (L : List α) :
    (L.filter p).isEmpty = true ↔ ∀ x ∈ L, p x = false := by
  induction L with
  | nil => simp
  | cons a L ih => cases h : p a <;> simp [h,ih]

private theorem filter_nonempty_iff {α : Type} (p : α → Bool) (L : List α) :
    (!(L.filter p).isEmpty) = true ↔ ∃ x ∈ L, p x = true := by
  induction L with
  | nil => simp
  | cons a L ih => cases h : p a <;> simp [h,ih]

theorem validNativeSet_iff (N istar : ℕ) (payload : Bool) (w : Str) :
    validNativeSet (N,istar,payload,w) = true ↔
      decSet w ⊆ Finset.Icc 1 N ∧
        ((payload = true ∧ istar ∉ decSet w) ∨ (payload = false ∧ istar ∈ decSet w)) := by
  have hRange : ((BeyondDS.untup w).filter (nativeSetBad N)).isEmpty = true ↔
      decSet w ⊆ Finset.Icc 1 N := by
    rw [filter_empty_iff]
    simp [nativeSetBad,decSet,Finset.subset_iff,Finset.mem_Icc,List.mem_map]
  have hChoose : (!((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty) = true ↔
      istar ∈ decSet w := by
    rw [filter_nonempty_iff]
    simp [nativeSetMatches,decSet,List.mem_map]
  change (((BeyondDS.untup w).filter (nativeSetBad N)).isEmpty &&
    (if payload then !(!((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty)
     else !((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty)) = true ↔ _
  rw [Bool.and_eq_true,hRange]
  cases payload
  · simpa only [Bool.false_eq_true,if_false,false_and,true_and,false_or] using
      (and_congr_right (fun _ => hChoose) :
        (_ ∧ (!((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty) = true) ↔
          (_ ∧ istar ∈ decSet w))
  · simp only [if_true,Bool.true_eq,Bool.false_eq_true,true_and]
    rw [← hChoose]
    cases ((BeyondDS.untup w).filter (nativeSetMatches istar)).isEmpty <;> simp

private theorem nativeBoolIte {α β : Type} [Coding α] [Coding β]
    {test : α → Bool} {f g : α → β} (ht : Poly test) (hf : Poly f) (hg : Poly g) :
    Poly (fun x => if test x then f x else g x) :=
  Poly.ite_prop (show Poly (fun x => decide (test x = true)) by simpa using ht) hf hg

theorem nativeAfter_poly (A : RestrictedDec.Adversary) (hA : Poly A.f)
    (sampleEnc : NativeEnc) (hEnc : Poly sampleEnc) (sampleKey : NativeKey) (hKey : Poly sampleKey)
    (reject : NativeReject) (hReject : Poly reject) :
    Poly (nativeAfter A sampleEnc sampleKey reject) := by
  have hFrame : Poly (fun p : ℕ × Str × Str => ppsFrame p.1 p.2.1 p.2.2) := by
    exact Poly.comp tupleBits_poly
      (Poly.comp (f := fun p : Str × Str × Str => [p.1,p.2.1,p.2.2]) (by fun_prop)
        (Poly.pair (Poly.comp poly_binaryDigits Poly.fst) Poly.snd))
  let clock (p : NativeAfterInput) := p.1
  let N (p : NativeAfterInput) := p.2.1
  let istar (p : NativeAfterInput) := p.2.2.1
  let payload (p : NativeAfterInput) := p.2.2.2.1
  let ctx (p : NativeAfterInput) := p.2.2.2.2.1
  let remaining (p : NativeAfterInput) := p.2.2.2.2.2.1
  let r (p : NativeAfterInput) := p.2.2.2.2.2.2.1
  let aux (p : NativeAfterInput) := p.2.2.2.2.2.2.2.1
  let last (p : NativeAfterInput) := p.2.2.2.2.2.2.2.2.1
  let fair (p : NativeAfterInput) := p.2.2.2.2.2.2.2.2.2
  let tag (p : NativeAfterInput) := nativeField 0 (r p).2
  let arg (p : NativeAfterInput) := nativeField 1 (r p).2
  let mu (p : NativeAfterInput) := nativeField 2 (r p).2
  let ct (p : NativeAfterInput) := sampleEnc (ctx p,decBin (arg p),mu p,aux p)
  let sk (p : NativeAfterInput) := sampleKey (ctx p,arg p,aux p)
  have hTag (b : Bool) : Poly (fun p : NativeAfterInput => nativeTag b (tag p)) := by
    dsimp [tag,r]
    fun_prop
  have hQuery : Poly (fun p : NativeAfterInput =>
      validNativeQuery (N p,istar p,decBin (arg p),mu p,(clock p).length)) := by
    dsimp [N,istar,arg,r,mu,clock]
    fun_prop
  have hSet : Poly (fun p : NativeAfterInput =>
      nativeTag true (tag p) && validNativeSet (N p,istar p,payload p,arg p) && decide (0 < remaining p)) := by
    dsimp [tag,N,istar,payload,arg,r,remaining]
    fun_prop
  have hCt : Poly ct := Poly.comp (f:=sampleEnc) hEnc (by dsimp [ctx,arg,mu,aux,r]; fun_prop)
  have hSk : Poly sk := Poly.comp (f:=sampleKey) hKey (by dsimp [ctx,arg,aux,r]; fun_prop)
  have hStop : Poly (fun p : NativeAfterInput => reject (ctx p,ct p)) :=
    Poly.comp (f:=reject) hReject (Poly.pair (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.1); fun_prop) hCt)
  have hCont {input : NativeAfterInput → Str} (hInput : Poly input) :
      Poly (fun p : NativeAfterInput => (false,false,ppsFrame (remaining p) (r p).1 (input p))) :=
    Poly.pair (Automatic.Poly.const false) (Poly.pair (Automatic.Poly.const false)
      (Poly.comp (f:=fun p : ℕ × Str × Str => ppsFrame p.1 p.2.1 p.2.2) hFrame
        (Poly.pair (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.2.1); fun_prop) (Poly.pair (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.2.2.1.1); fun_prop) hInput))))
  have hFail : Poly (fun p : NativeAfterInput => ((true,fair p,[]) : Frame)) := by
    dsimp [fair]
    fun_prop
  have hDone := Automatic.Poly.const (α:=NativeAfterInput) ((true,false,[]) : Frame)
  have hEncBranch : Poly (fun p : NativeAfterInput =>
      if reject (ctx p,ct p) then (true,false,[]) else (false,false,ppsFrame (remaining p) (r p).1 (ct p))) :=
    nativeBoolIte hStop hDone (hCont hCt)
  have hQueryBranch := nativeBoolIte hQuery hEncBranch (hCont (Automatic.Poly.const ([] : Str)))
  let terminal (p : NativeAfterInput) := reactiveStep A (clock p).length (r p).1 (sk p) (last p)
  have hTerminal : Poly terminal := Poly.comp (reactiveStep_poly A hA)
    (Poly.pair (by exact Poly.fst) (Poly.pair (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.2.2.1.1); fun_prop)
      (Poly.pair hSk (by change Poly (fun p : NativeAfterInput => p.2.2.2.2.2.2.2.2.1); fun_prop))))
  have hFinal (i : ℕ) : Poly (fun p : NativeAfterInput => nativeField i (terminal p).2) :=
    Poly.comp (nativeField_poly i) (Poly.comp Poly.snd hTerminal)
  have hFinalTag (b : Bool) := Poly.comp (nativeTag_poly b) (hFinal 0)
  have hIsMove := Poly.comp Poly.bool_or (Poly.pair (hFinalTag false) (hFinalTag true))
  have hFinalBit := Poly.comp (nativeGetD_poly 0) (hFinal 1)
  have hGuess : Poly (fun p : NativeAfterInput => ((true,(nativeField 1 (terminal p).2).getD 0 false,[]) : Frame)) :=
    Poly.pair (Automatic.Poly.const true) (Poly.pair hFinalBit (Automatic.Poly.const ([] : Str)))
  have hTerminalBranch := nativeBoolIte hIsMove hFail hGuess
  exact nativeBoolIte (hTag false) hQueryBranch
    (nativeBoolIte hSet hTerminalBranch hFail)

theorem nativeStep_poly (A : RestrictedDec.Adversary) (hA : Poly A.f) (sampleEnc : NativeEnc)
    (hEnc : Poly sampleEnc) (sampleKey : NativeKey) (hKey : Poly sampleKey) (reject : NativeReject)
    (hReject : Poly reject) : Poly (nativeStep A sampleEnc sampleKey reject) := by
  apply Poly.comp (f := nativeAfter A sampleEnc sampleKey reject)
    (nativeAfter_poly A hA sampleEnc hEnc sampleKey hKey reject hReject)
  let field (i : ℕ) (p : Str × Str × Str) := nativeField i p.1
  let ff (i : ℕ) (p : Str × Str × Str) := nativeField i p.2.1
  let clock (p : Str × Str × Str) := field 0 p
  let n (p : Str × Str × Str) := A.p.eval (clock p).length
  let a (p : Str × Str × Str) := (field 4 p).length
  have hField (i : ℕ) : Poly (field i) := Poly.comp (nativeField_poly i) Poly.fst
  have hFrameField (i : ℕ) : Poly (ff i) := Poly.comp (nativeField_poly i) (by fun_prop)
  have hCount : Poly (fun p : Str × Str × Str => decBin (ff 0 p)-1) :=
    Poly.comp (f := fun v : ℕ => v-1) (by fun_prop) (Poly.comp nativeBits_poly (hFrameField 0))
  have hn : Poly n := Poly.comp (poly_eval_polynomial A.p) (Poly.comp Poly.list_length (hField 0))
  have ha : Poly a := Poly.comp Poly.list_length (hField 4)
  have hnA : Poly (fun p : Str × Str × Str => n p + a p) := Poly.comp Poly.nat_add (Poly.pair hn ha)
  have hT : Poly (fun p : Str × Str × Str => p.2.2) := by fun_prop
  have hFirst := Poly.comp (reactiveStep_poly A hA)
    (Poly.pair (hField 0) (Poly.pair (hFrameField 1) (Poly.pair (hFrameField 2) hT)))
  have hAux := takeBits_poly (dropBits_poly hT hn) ha
  have hLast := dropBits_poly hT hnA
  have hFair := Poly.list_getD_comp false hT (Poly.comp Poly.nat_add (Poly.pair hnA hn))
  have hCoins := Poly.pair hAux (Poly.pair hLast hFair)
  have hConv := Poly.pair (hField 5) (Poly.pair hCount (Poly.pair hFirst hCoins))
  have hBounds := Poly.pair (Poly.comp nativeBits_poly (hField 1))
    (Poly.pair (Poly.comp nativeBits_poly (hField 2))
      (Poly.pair (Poly.comp (nativeGetD_poly 0) (hField 3)) hConv))
  exact Poly.pair (hField 0) hBounds

end PPSLattice.ReactiveTape

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace PPSLattice.ReactiveTape

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary

private theorem bind_congr_support' {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h _ ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha,zero_mul,zero_mul]

private theorem uniformDist_one_eq :
    AvgPHETH.uniformDist 1 = (PMF.uniformOfFintype Bool).map (fun b => [b]) := by
  rw [show (1 : ℕ) = 0+1 by decide,uniformDist_succ,uniformDist_zero]
  simp only [PMF.pure_map]
  rfl

private theorem map_tape_four {α : Type} (f : Str → α) (n a : ℕ) :
    (AvgPHETH.uniformDist (n+a+n+1)).map f =
      (AvgPHETH.uniformDist n).bind fun u =>
        (AvgPHETH.uniformDist a).bind fun v =>
          (AvgPHETH.uniformDist n).bind fun w =>
            (PMF.uniformOfFintype Bool).map (fun b => f (u++v++w++[b])) := by
  rw [show n+a+n+1 = n+(a+(n+1)) by omega]
  symm
  simp_rw [List.append_assoc]
  rw [← uniformDist_append,PMF.map_bind]
  congr 1
  funext u
  rw [PMF.map_comp, ← uniformDist_append, PMF.map_bind]
  congr 1
  funext v
  rw [PMF.map_comp, ← uniformDist_append, PMF.map_bind]
  congr 1
  funext w
  rw [PMF.map_comp,uniformDist_one_eq,PMF.map_comp]
  rfl

private theorem decBin_encBin (n : ℕ) : decBin (encBin n) = n := by
  simp [decBin_eq_wordValue,encBin,Word.value_bits]

/-- The finite machine uses the original first activation and independent fresh
coins for the selected oracle response, last activation, and fair fallback. -/
theorem nativeStep_joint (A : RestrictedDec.Adversary) (sampleEnc : NativeEnc)
    (sampleKey : NativeKey) (reject : NativeReject)
    (clock : Str) (N istar : ℕ) (payload : Bool) (aux cap ctx : Str)
    (remaining : ℕ) (state input : Str) :
    let n := A.p.eval clock.length
    let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
      cap,List.replicate (n+aux.length+n+1) false)
    compiledStepLaw (nativeStep A sampleEnc sampleKey reject) cfg (ppsFrame (remaining+1) state input) =
      (A.activate clock.length state input).bind fun r =>
        (AvgPHETH.uniformDist aux.length).bind fun v =>
          (AvgPHETH.uniformDist n).bind fun w =>
            (PMF.uniformOfFintype Bool).map (fun b =>
              observe cfg (nativeAfter A sampleEnc sampleKey reject
                (clock,N,istar,payload,ctx,remaining,r,v,w,b))) := by
  dsimp only
  unfold compiledStepLaw
  simp only [List.length_replicate]
  rw [map_tape_four, ← reactiveStep_uniform A clock.length (A.p.eval clock.length) state input le_rfl,
    PMF.bind_map]
  apply bind_congr_support'
  intro u hu
  have hU := PPSLattice.uniformDist_support_length _ hu
  apply bind_congr_support'
  intro v hv
  have hV := PPSLattice.uniformDist_support_length _ hv
  apply bind_congr_support'
  intro w hw
  have hW := PPSLattice.uniformDist_support_length _ hw
  congr 1
  funext b
  unfold nativeStep
  dsimp only
  have hCtx := BeyondDS.tuple_leftInverse [clock,encBin N,encBin istar,[payload],aux,ctx]
  have hFrame := BeyondDS.tuple_leftInverse [encBin (remaining+1),state,input]
  simp only [nativeField,nativeContext,ppsFrame,hCtx,hFrame,List.getD_cons_zero,List.getD_cons_succ,
    decBin_encBin, Nat.add_sub_cancel]
  have hUV : (u++v).length = A.p.eval clock.length+aux.length := by simp [hU,hV]
  have hUVW : (u++v++w).length = A.p.eval clock.length+aux.length+A.p.eval clock.length := by simp only [List.length_append,hU,hV,hW]
  have ht : (u++v++w++[b]).take (A.p.eval clock.length) = u := by
    simp only [List.append_assoc]
    rw [List.take_left' hU]
  have hx : ((u++v++w++[b]).drop (A.p.eval clock.length)).take aux.length = v := by
    simp only [List.append_assoc]
    rw [List.drop_left' hU,List.take_left' hV]
  have hy : (u++v++w++[b]).drop (A.p.eval clock.length+aux.length) = w++[b] := by
    rw [List.append_assoc (u++v),List.drop_left' hUV]
  have hz : (u++v++w++[b]).getD (A.p.eval clock.length+aux.length+A.p.eval clock.length) false = b := by
    rw [← hUVW,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega)]
    simp
  have hr : reactiveStep A clock.length state input (u++v++w++[b]) =
      reactiveStep A clock.length state input u := by
    unfold reactiveStep
    dsimp only
    have hTake : u.take (A.p.eval clock.length) = u := List.take_of_length_le hU.le
    rw [ht,hTake]
  -- Taking the budget prefix discards the final fair fallback bit.
  have hl (w0 sk : Str) : reactiveStep A clock.length w0 sk (w++[b]) =
      reactiveStep A clock.length w0 sk w := by
    unfold reactiveStep
    dsimp only
    have hTake : w.take (A.p.eval clock.length) = w := List.take_of_length_le hW.le
    rw [List.take_left' hW,hTake]
  rw [hx,hy,hz,hr]
  unfold nativeAfter nativeField
  dsimp only
  rw [hl]

end PPSLattice.ReactiveTape


set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PPSLattice.ReactiveTape

open QAlgorithms.Complexity
open scoped ENNReal

private def unboundedObs (r : Frame) : Bool ⊕ Str :=
  if r.1 then .inl r.2.1 else .inr r.2.2

private theorem observe_eq_of_cap (cfg : Config) (r : Frame)
    (h : r.1 = false → r.2.2.length ≤ cfg.2.1.length) : observe cfg r = unboundedObs r := by
  unfold observe unboundedObs
  cases hb : r.1
  · simp [List.take_of_length_le (h hb)]
  · simp

private theorem bind_congr_on_support {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h _ ha]
  · rw [(PMF.apply_eq_zero_iff _ _).mpr ha,zero_mul,zero_mul]

private theorem state_length_of_activate_support (A : RestrictedDec.Adversary) (lam : ℕ)
    (s i : Str) (r : Str × Str) (hr : r ∈ (A.activate lam s i).support) :
    r.1.length ≤ A.p.eval lam := by
  rw [← reactiveStep_uniform A lam (A.p.eval lam) s i le_rfl, PMF.mem_support_map_iff] at hr
  obtain ⟨d,_,rfl⟩ := hr
  exact List.length_take_le _ _

private theorem move_length_of_activate_support (A : RestrictedDec.Adversary) (lam : ℕ)
    (s i : Str) (r : Str × Str) (hr : r ∈ (A.activate lam s i).support) :
    r.2.length ≤ A.p.eval lam := by
  rw [← reactiveStep_uniform A lam (A.p.eval lam) s i le_rfl, PMF.mem_support_map_iff] at hr
  obtain ⟨d,_,rfl⟩ := hr
  exact List.length_take_le _ _

open BeyondDS in
private theorem field_length_le_aux (cur w : Str) : ∀ xs ∈ untupAux cur w, xs.length ≤ cur.length+w.length := by
  match w with
  | [] => simp [untupAux]
  | [b] => simp [untupAux]
  | a :: b :: rest =>
    intro xs hx
    rw [untupAux] at hx
    split at hx
    · have h := field_length_le_aux (a::cur) rest xs hx
      simp only [List.length_cons] at h ⊢
      omega
    · split at hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · have h := field_length_le_aux [] rest xs hx
          simp at h
          simp only [List.length_cons]
          omega
      · have h := field_length_le_aux cur rest xs hx
        simp only [List.length_cons]
        omega
termination_by w.length

theorem nativeField_length (i : ℕ) (w : Str) : (nativeField i w).length ≤ w.length := by
  unfold nativeField
  rw [List.getD_eq_getElem?_getD]
  cases h : (BeyondDS.untup w)[i]? with
  | none => simp
  | some s =>
    have hs : s ∈ BeyondDS.untupAux [] w := by
      change s ∈ BeyondDS.untup w
      obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
      rw [← he]
      exact List.getElem_mem _
    simpa only [Option.getD_some,List.length_nil,zero_add] using field_length_le_aux [] w s hs

private theorem eventApprox_bind_kernel_supported {α β : Type} (p : PMF α)
    {f g : α → PMF β} {ε : ℝ≥0∞} (h : ∀ x ∈ p.support, EventApprox (f x) (g x) ε) :
    EventApprox (p.bind f) (p.bind g) ε := by
  classical
  let g' (a : α) := if a ∈ p.support then g a else f a
  have h' : p.bind g' = p.bind g := by
    apply bind_congr_on_support
    intro a ha
    simp only [g',if_pos ha]
  rw [← h']
  apply EventApprox.bind_kernel
  intro a
  by_cases ha : a ∈ p.support
  · simpa only [g',if_pos ha] using h a ha
  · simp only [g',if_neg ha]
    exact EventApprox.refl _ _

private theorem nativeAfter_length_bound (A : RestrictedDec.Adversary) (e : NativeEnc)
    (k : NativeKey) (j : NativeReject)
    (clock ctx cap : Str) (N istar rem : ℕ) (payload : Bool) (r : Str × Str)
    (v w : Str) (b : Bool)
    (hEmpty : (ppsFrame rem r.1 []).length ≤ cap.length)
    (hEnc : ∀ i mu, i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      (ppsFrame rem r.1 (e (ctx,i,mu,v))).length ≤ cap.length) :
    let out := nativeAfter A e k j (clock,N,istar,payload,ctx,rem,r,v,w,b)
    out.1 = false → out.2.2.length ≤ cap.length := by
  unfold nativeAfter
  dsimp only
  split
  · split
    · rename_i hV
      have hc : decBin (nativeField 1 r.2) ∈ Finset.Icc 1 N ∧ decBin (nativeField 1 r.2) ≠ istar ∧
        (nativeField 2 r.2).length = clock.length := by simpa [validNativeQuery] using hV
      split
      · simp
      · exact fun _ => hEnc _ _ hc.1 hc.2.1 hc.2.2
    · exact fun _ => hEmpty
  · split
    · split <;> simp
    · simp

private theorem decPMove_ifs (o : Str) :
    decPMove o =
      if nativeTag false (nativeField 0 o) then
        .query (decBin (nativeField 1 o)) (nativeField 2 o)
      else if nativeTag true (nativeField 0 o) then .setS (decSet (nativeField 1 o))
      else .guess ((nativeField 1 o).getD 0 false) := by
  unfold decPMove nativeField
  dsimp only
  rw [List.headD_eq_getD]
  split
  · rename_i h; rw [h]; rfl
  · rename_i h; rw [h]; rfl
  · next hs ht =>
    have hs' : nativeTag false ((BeyondDS.untup o).getD 0 []) ≠ true := fun h =>
      hs ((nativeTag_iff false _).mp h)
    have ht' : nativeTag true ((BeyondDS.untup o).getD 0 []) ≠ true := fun h =>
      ht ((nativeTag_iff true _).mp h)
    rw [if_neg hs',if_neg ht']

private noncomputable def fairOutcome : PMF (Bool ⊕ Str) :=
  (PMF.uniformOfFintype Bool).map Sum.inl

private noncomputable def lastOutcome (w : Str) : PMF (Bool ⊕ Str) :=
  match decPMove w with
  | .guess b => PMF.pure (.inl b)
  | _ => fairOutcome

private theorem lastOutcome_explicit (w : Str) :
    lastOutcome w = (PMF.uniformOfFintype Bool).map (fun b =>
      if nativeTag false (nativeField 0 w) || nativeTag true (nativeField 0 w) then .inl b
      else .inl ((nativeField 1 w).getD 0 false)) := by
  unfold lastOutcome
  rw [decPMove_ifs]
  by_cases hQ : nativeTag false (nativeField 0 w) = true
  · simp [hQ,fairOutcome]
  by_cases hS : nativeTag true (nativeField 0 w) = true
  · simp [hQ,hS,fairOutcome]
  · have hQ' : nativeTag false (nativeField 0 w) = false := Bool.eq_false_of_not_eq_true hQ
    have hS' : nativeTag true (nativeField 0 w) = false := Bool.eq_false_of_not_eq_true hS
    simp only [hQ',hS',Bool.false_eq_true,if_false,Bool.false_or,PMF.map,Function.comp_def,PMF.bind_const]

private noncomputable def encOutcome (reject : Str → Bool) (rem : ℕ) (s : Str) (ct : Str) :
    Bool ⊕ Str := if reject ct then .inl false else .inr (ppsFrame rem s ct)

private noncomputable def conditionalOutcome (A : RestrictedDec.Adversary)
    (lam N istar rem : ℕ) (payload : Bool) (r : Str × Str)
    (encSource : ℕ → Str → PMF Str) (keySource : Str → PMF Str) (reject : Str → Bool) :
    PMF (Bool ⊕ Str) :=
  match decPMove r.2 with
  | .query i mu =>
    if i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam then
      (encSource i mu).map (encOutcome reject rem r.1)
    else PMF.pure (.inr (ppsFrame rem r.1 []))
  | .setS S =>
    if S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S)) then
      if rem = 0 then fairOutcome else
        (keySource (nativeField 1 r.2)).bind fun sk => (A.activate lam r.1 sk).bind (lastOutcome ∘ Prod.snd)
    else fairOutcome
  | .guess _ => fairOutcome

private theorem compiledConditional_eq (A : RestrictedDec.Adversary) (e : NativeEnc)
    (k : NativeKey) (j : NativeReject) (clock aux ctx : Str)
    (N istar rem : ℕ) (payload : Bool) (r : Str × Str) :
    ( (AvgPHETH.uniformDist aux.length).bind fun v =>
        (AvgPHETH.uniformDist (A.p.eval clock.length)).bind fun w =>
          (PMF.uniformOfFintype Bool).map (fun b =>
            unboundedObs (nativeAfter A e k j (clock,N,istar,payload,ctx,rem,r,v,w,b)))) =
      conditionalOutcome A clock.length N istar rem payload r
        (fun i mu => (AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v)))
        (fun raw => (AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v)))
        (fun ct => j (ctx,ct)) := by
  unfold conditionalOutcome
  rw [decPMove_ifs]
  let tag := nativeField 0 r.2
  let arg := nativeField 1 r.2
  let i := decBin arg
  let mu := nativeField 2 r.2
  by_cases hQ : nativeTag false tag = true
  · have hQ' : nativeTag false (nativeField 0 r.2) = true := hQ
    simp only [hQ',if_true]
    by_cases hv : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = clock.length
    · have hv' : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = clock.length := hv
      have hV : validNativeQuery (N,istar,i,mu,clock.length) = true := by
        simpa [validNativeQuery] using hv'
      rw [if_pos hv']
      unfold nativeAfter
      dsimp only
      simp only [show nativeTag false (nativeField 0 r.2) = true from hQ,
        show validNativeQuery (N,istar,decBin (nativeField 1 r.2),nativeField 2 r.2,clock.length) = true from hV,if_true]
      rw [PMF.map_comp]
      change _ = (AvgPHETH.uniformDist aux.length).bind (fun v => PMF.pure
        (encOutcome (fun ct => j (ctx,ct)) rem r.1 (e (ctx,i,mu,v))))
      apply congrArg (PMF.bind (AvgPHETH.uniformDist aux.length))
      funext v
      rw [PMF.bind_const]
      change (PMF.uniformOfFintype Bool).map (fun _ =>
        unboundedObs (if j (ctx,e (ctx,i,mu,v)) then (true,false,[])
          else (false,false,ppsFrame rem r.1 (e (ctx,i,mu,v))))) = _
      cases hJ : j (ctx,e (ctx,i,mu,v)) <;>
        simp only [hJ,unboundedObs,encOutcome,Bool.false_eq_true,if_false,if_true,PMF.map,Function.comp_def,PMF.bind_const]
    · have hV : validNativeQuery (N,istar,i,mu,clock.length) = false := by simpa [validNativeQuery] using hv
      rw [if_neg hv]
      unfold nativeAfter
      dsimp only
      simp [hQ',show validNativeQuery (N,istar,decBin (nativeField 1 r.2),nativeField 2 r.2,clock.length) = false from hV,
        PMF.map,Function.comp_def,PMF.bind_const,unboundedObs]
  · have hQ' : nativeTag false (nativeField 0 r.2) = false := Bool.eq_false_of_not_eq_true hQ
    by_cases hS : nativeTag true tag = true
    · have hS' : nativeTag true (nativeField 0 r.2) = true := hS
      simp only [hQ',Bool.false_eq_true,if_false,hS',if_true]
      let S := decSet arg
      by_cases hv : S ⊆ Finset.Icc 1 N ∧
          ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · have hV : validNativeSet (N,istar,payload,arg) = true := (validNativeSet_iff _ _ _ _).2 hv
        rw [if_pos hv]
        by_cases h0 : rem = 0
        · rw [if_pos h0]
          unfold nativeAfter
          dsimp only
          simp [hQ',h0,unboundedObs,fairOutcome,PMF.bind_const]
        · rw [if_neg h0]
          have hPos : 0 < rem := Nat.pos_of_ne_zero h0
          unfold nativeAfter
          dsimp only
          simp only [hQ',Bool.false_eq_true,if_false,hS',show validNativeSet (N,istar,payload,nativeField 1 r.2) = true from hV,
            hPos,decide_true,Bool.true_and,if_true,PMF.bind_map,Function.comp_def]
          apply congrArg (PMF.bind (AvgPHETH.uniformDist aux.length))
          funext v
          rw [← reactiveStep_uniform _ _ (A.p.eval clock.length) r.1 (k (ctx,nativeField 1 r.2,v)) le_rfl,PMF.bind_map]
          apply congrArg (PMF.bind (AvgPHETH.uniformDist (A.p.eval clock.length)))
          funext w
          dsimp only [Function.comp_def]
          rw [lastOutcome_explicit]
          congr 1
          funext b
          split <;> rfl
      · have hV : validNativeSet (N,istar,payload,arg) = false :=
          Bool.eq_false_of_not_eq_true ((validNativeSet_iff _ _ _ _).not.mpr hv)
        rw [if_neg hv]
        unfold nativeAfter
        dsimp only
        simp [hQ',show validNativeSet (N,istar,payload,nativeField 1 r.2) = false from hV,
          unboundedObs,fairOutcome,PMF.bind_const]
    · have hS' : nativeTag true (nativeField 0 r.2) = false := Bool.eq_false_of_not_eq_true hS
      unfold nativeAfter
      dsimp only
      simp [hQ',hS',unboundedObs,fairOutcome,PMF.bind_const]

end PPSLattice.ReactiveTape

namespace PPSLattice.ReactiveTape

open QAlgorithms.Complexity
open scoped ENNReal

private theorem decPMove_setS_raw (w : Str) (S : Finset ℕ) (h : decPMove w = .setS S) :
    S = decSet (nativeField 1 w) := by
  rw [decPMove_ifs] at h
  split at h
  · contradiction
  · split at h
    · exact (PMove.setS.inj h).symm
    · contradiction

private theorem idealConditional_eq (E : PPS) (A : RestrictedDec.Adversary)
    (lam N istar rem : ℕ) (crs msk : Str) (payload : Bool)
    (reject : Str → Bool) (state input : Str) :
    (abortStep E A lam N crs msk istar payload reject rem state input).map (encodeOutcome rem) =
      (A.activate lam state input).bind fun r =>
        conditionalOutcome A lam N istar rem payload r (E.skEnc lam N crs msk)
          (fun raw => E.kgen lam N crs msk (decSet raw)) reject := by
  unfold abortStep
  rw [PMF.map_bind]
  apply congrArg (PMF.bind (A.activate lam state input))
  funext r
  unfold conditionalOutcome
  have hFair (count : ℕ) :
      ((PMF.uniformOfFintype Bool).map (Sum.inl : Bool → PPSOutcome)).map (encodeOutcome count) =
        fairOutcome := by
    rw [PMF.map_comp]
    rfl
  cases h : decPMove r.2 with
  | guess b => exact hFair rem
  | query i mu =>
    dsimp only
    by_cases hV : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
    · simp only [if_pos hV,PMF.map_bind]
      change (E.skEnc lam N crs msk i mu).bind _ =
        (E.skEnc lam N crs msk i mu).bind (PMF.pure ∘ encOutcome reject rem r.1)
      apply congrArg (PMF.bind (E.skEnc lam N crs msk i mu))
      funext ct
      unfold encOutcome
      cases hJ : reject ct <;> simp [hJ,PMF.pure_map,encodeOutcome]
    · simp only [if_neg hV]
      exact PMF.pure_map _ _
  | setS S =>
    dsimp only
    rw [← decPMove_setS_raw r.2 S h]
    by_cases hV : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
    · simp only [if_pos hV,PMF.map_bind]
      cases rem with
      | zero =>
        dsimp only
        rw [if_pos rfl,PMF.bind_const]
        exact hFair 0
      | succ n =>
        simp only [Nat.succ_ne_zero,if_false]
        apply congrArg (PMF.bind (E.kgen lam N crs msk S))
        funext sk
        rw [PMF.map_bind]
        apply congrArg (PMF.bind (A.activate lam r.1 sk))
        funext z
        unfold Function.comp lastOutcome
        cases decPMove z.2
        · exact hFair _
        · exact hFair _
        · exact PMF.pure_map _ _
    · simp only [if_neg hV]
      exact hFair rem

/-- The compiled PPS transition inherits the larger of any two primitive
sampler error bounds. The other branches and adversary actions are exact. -/
theorem nativeStep_approx_supported (A : RestrictedDec.Adversary) (E : PPS)
    (e : NativeEnc) (k : NativeKey) (j : NativeReject)
    (clock aux cap ctx crs msk : Str) (N istar rem : ℕ) (payload : Bool)
    (state input : Str) (ε : ℝ≥0∞)
    (hEmpty : ∀ t, t.length ≤ A.p.eval clock.length → (ppsFrame rem t []).length ≤ cap.length)
    (hCap : ∀ t i mu v, t.length ≤ A.p.eval clock.length →
      i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      (ppsFrame rem t (e (ctx,i,mu,v))).length ≤ cap.length)
    (hEnc : ∀ i mu, i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v)))
        (E.skEnc clock.length N crs msk i mu) ε)
    (hKey : ∀ raw, raw.length ≤ A.p.eval clock.length → decSet raw ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ decSet raw) ∨ (payload = false ∧ istar ∈ decSet raw)) →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v)))
        (E.kgen clock.length N crs msk (decSet raw)) ε) :
    let n := A.p.eval clock.length
    let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
      cap,List.replicate (n+aux.length+n+1) false)
    EventApprox (compiledStepLaw (nativeStep A e k j) cfg (ppsFrame (rem+1) state input))
      ((abortStep E A clock.length N crs msk istar payload (fun ct => j (ctx,ct)) rem state input).map
        (encodeOutcome rem)) ε := by
  dsimp only
  rw [nativeStep_joint,idealConditional_eq]
  let Source := A.activate clock.length state input
  let rej (ct : Str) := j (ctx,ct)
  let eP (i : ℕ) (mu : Str) := (AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v))
  let kP (raw : Str) := (AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v))
  let q (r : Str × Str) := conditionalOutcome A clock.length N istar rem payload r eP kP rej
  have hQ :
      (Source.bind fun r =>
          (AvgPHETH.uniformDist aux.length).bind fun v =>
            (AvgPHETH.uniformDist (A.p.eval clock.length)).bind fun w =>
              (PMF.uniformOfFintype Bool).map (fun b =>
                observe (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,cap,
                  List.replicate (A.p.eval clock.length + aux.length + A.p.eval clock.length + 1) false)
                  (nativeAfter A e k j (clock,N,istar,payload,ctx,rem,r,v,w,b)))) =
        Source.bind q := by
    apply bind_congr_on_support
    intro r hr
    have hLength := state_length_of_activate_support _ _ _ _ _ hr
    calc
      _ = (AvgPHETH.uniformDist aux.length).bind (fun v =>
          (AvgPHETH.uniformDist (A.p.eval clock.length)).bind fun w =>
            (PMF.uniformOfFintype Bool).map (fun b =>
              unboundedObs (nativeAfter A e k j (clock,N,istar,payload,ctx,rem,r,v,w,b)))) := by
        apply congrArg (PMF.bind (AvgPHETH.uniformDist aux.length))
        funext v
        apply congrArg (PMF.bind (AvgPHETH.uniformDist (A.p.eval clock.length)))
        funext w
        congr 1
        funext b
        exact observe_eq_of_cap _ _ (nativeAfter_length_bound A e k j clock ctx cap N istar rem payload
          r v w b (hEmpty _ hLength) (fun i mu => hCap _ i mu v hLength))
      _ = q r := compiledConditional_eq A e k j clock aux ctx N istar rem payload r
  rw [hQ]
  apply eventApprox_bind_kernel_supported
  intro r hr
  have hRawLen : (nativeField 1 r.2).length ≤ A.p.eval clock.length :=
    (nativeField_length 1 r.2).trans (move_length_of_activate_support A clock.length state input r hr)
  unfold q conditionalOutcome
  cases h : decPMove r.2 with
  | guess b => exact EventApprox.refl _ _
  | query i mu =>
    by_cases hv : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = clock.length
    · simp only [if_pos hv]
      exact (hEnc i mu hv.1 hv.2.1 hv.2.2).map _
    · simp only [if_neg hv]
      exact EventApprox.refl _ _
  | setS S =>
    have hRaw := decPMove_setS_raw r.2 S h
    by_cases hv : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
    · simp only [if_pos hv]
      split
      · exact EventApprox.refl _ _
      · rw [hRaw] at hv
        exact (hKey _ hRawLen hv.1 hv.2).bind_input _
    · simp only [if_neg hv]
      exact EventApprox.refl _ _

end PPSLattice.ReactiveTape


set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.ReactiveTape

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal

private theorem bool_mass (p : PMF Bool) : p true+p false = 1 := by
  simpa only [tsum_fintype,Fintype.sum_bool,add_comm] using p.tsum_coe

private theorem eventApprox_of_true {p q : PMF Bool} {ε : ℝ≥0∞}
    (h1 : p true ≤ q true+ε) (h2 : q true ≤ p true+ε) : EventApprox p q ε := by
  have hF1 : p false ≤ q false+ε := by
    apply (ENNReal.add_le_add_iff_left (PMF.apply_ne_top p true)).mp
    calc
      p true+p false = q true+q false := (bool_mass p).trans (bool_mass q).symm
      _ ≤ (p true+ε)+q false := add_le_add h2 le_rfl
      _ = _ := by ac_rfl
  have hF2 : q false ≤ p false+ε := by
    apply (ENNReal.add_le_add_iff_left (PMF.apply_ne_top q true)).mp
    calc
      q true+q false = p true+p false := (bool_mass q).trans (bool_mass p).symm
      _ ≤ (q true+ε)+p false := add_le_add h1 le_rfl
      _ = _ := by ac_rfl
  intro S
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
  · have h : S = Set.univ := by ext b; cases b <;> simp [*]
    subst S
    rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _),
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)]
    exact ⟨le_self_add,le_self_add⟩
  · have h : S = {true} := by ext b; cases b <;> simp [*]
    subst S
    simpa only [PMF.toOuterMeasure_apply_singleton] using And.intro h1 h2
  · have h : S = {false} := by ext b; cases b <;> simp [*]
    subst S
    simpa only [PMF.toOuterMeasure_apply_singleton] using And.intro hF1 hF2
  · have h : S = ∅ := by ext b; cases b <;> simp [*]
    subst S
    simp

/-- Correctness of the shared folded machine reduces to the pointwise
accuracy of a compiled PPS step. This theorem propagates a symmetric
per-step error with the exact fuel factor. -/
private theorem ppsAbort_tape_gap_supported (f : Step) (cfg : Config)
    (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (reject : Str → Bool) (ε : ℝ≥0∞)
    (fuel : ℕ)
    (hStep : ∀ remaining < fuel, ∀ state input,
      EventApprox (compiledStepLaw f cfg (ppsFrame (remaining+1) state input))
        ((abortStep E A lam N crs msk istar payload reject remaining state input).map (encodeOutcome remaining)) ε)
    (state input : Str) :
    (law f cfg fuel (ppsFrame fuel state input)) true ≤
       (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel state input) true + (fuel : ℝ≥0∞)*ε ∧
    (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel state input) true ≤
       (law f cfg fuel (ppsFrame fuel state input)) true + (fuel : ℝ≥0∞)*ε := by
  induction fuel generalizing state input with
  | zero => simp [law,ppsRunAbortQuery]
  | succ fuel ih =>
    let actual := compiledStepLaw f cfg (ppsFrame (fuel+1) state input)
    let ideal := abortStep E A lam N crs msk istar payload reject fuel state input
    let actualTest := resume (law f cfg fuel)
    let idealTest := resumePPS (ppsRunAbortQuery E A lam N crs msk istar payload reject fuel)
    let loss : ℝ≥0∞ := (fuel : ℝ≥0∞)*ε
    have hLocal (x : PPSOutcome) :
        (actualTest (encodeOutcome fuel x)) true ≤ (idealTest x) true+loss ∧
        (idealTest x) true ≤ (actualTest (encodeOutcome fuel x)) true+loss := by
      rcases x with b | ⟨s,w⟩
      · exact ⟨le_self_add,le_self_add⟩
      · exact ih (fun rem hRem => hStep rem (Nat.lt_succ_of_lt hRem)) s w
    have hUpper :
        ((ideal.map (encodeOutcome fuel)).bind actualTest) true ≤ (ideal.bind idealTest) true+loss := by
      rw [PMF.bind_map]
      exact bind_true_le_add_uniform _ _ _ _ (fun x => (hLocal x).1)
    have hLower :
        (ideal.bind idealTest) true ≤ ((ideal.map (encodeOutcome fuel)).bind actualTest) true+loss := by
      rw [PMF.bind_map]
      exact bind_true_le_add_uniform _ _ _ _ (fun x => (hLocal x).2)
    have h := hStep fuel (Nat.lt_succ_self _) state input
    have h₁ := h.bind_point actualTest true
    have h₂ := h.symm.bind_point actualTest true
    rw [law_succ_eq,ppsAbort_step_eq]
    change (actual.bind actualTest) true ≤ (ideal.bind idealTest) true+_ ∧
      (ideal.bind idealTest) true ≤ (actual.bind actualTest) true+_
    have hLoss : ((fuel+1 : ℕ) : ℝ≥0∞)*ε = loss+ε := by simp [loss,add_mul]
    constructor
    · calc
        _ ≤ ((ideal.map (encodeOutcome fuel)).bind actualTest) true+ε := h₁
        _ ≤ (ideal.bind idealTest) true+loss+ε := add_le_add hUpper le_rfl
        _ = _ := by rw [hLoss,add_assoc]
    · calc
        _ ≤ ((ideal.map (encodeOutcome fuel)).bind actualTest) true+loss := hLower
        _ ≤ (actual.bind actualTest) true+ε+loss := add_le_add h₂ le_rfl
        _ = _ := by rw [hLoss,add_assoc,add_comm ε loss]

/-- A native PPS replay on one fair tape is uniformly close in every Boolean
event, using the per-step error certificate for the actual finite kernels. -/
theorem nativeReplay_approx_supported (A : RestrictedDec.Adversary) (E : PPS)
    (e : NativeEnc) (k : NativeKey) (j : NativeReject)
    (clock aux cap ctx crs msk : Str) (N istar : ℕ) (payload : Bool)
    (fuel state input : Str) (ε : ℝ≥0∞)
    (hEmpty : ∀ rem < fuel.length, ∀ t, t.length ≤ A.p.eval clock.length → (ppsFrame rem t []).length ≤ cap.length)
    (hCap : ∀ rem < fuel.length, ∀ t i mu v, t.length ≤ A.p.eval clock.length →
      i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      (ppsFrame rem t (e (ctx,i,mu,v))).length ≤ cap.length)
    (hEnc : ∀ i mu, i ∈ Finset.Icc 1 N → i ≠ istar → mu.length = clock.length →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => e (ctx,i,mu,v)))
        (E.skEnc clock.length N crs msk i mu) ε)
    (hKey : ∀ raw, raw.length ≤ A.p.eval clock.length → decSet raw ⊆ Finset.Icc 1 N →
      ((payload = true ∧ istar ∉ decSet raw) ∨ (payload = false ∧ istar ∈ decSet raw)) →
      EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => k (ctx,raw,v)))
        (E.kgen clock.length N crs msk (decSet raw)) ε) :
    let n := A.p.eval clock.length
    let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
      cap,List.replicate (n+aux.length+n+1) false)
    EventApprox
      ((AvgPHETH.uniformDist (fuel.length*cfg.2.2.length+1)).map fun coins =>
        run (nativeStep A e k j) (fuel,cfg,(false,false,ppsFrame fuel.length state input),coins))
      (ppsRunAbortQuery E A clock.length N crs msk istar payload (fun ct => j (ctx,ct)) fuel.length state input)
      ((fuel.length : ℝ≥0∞)*ε) := by
  dsimp only
  rw [run_uniform]
  let f := nativeStep A e k j
  let cfg : Config := (nativeContext clock (encBin N) (encBin istar) [payload] aux ctx,
    cap,List.replicate (A.p.eval clock.length+aux.length+A.p.eval clock.length+1) false)
  have hStep (rem : ℕ) (hRem : rem < fuel.length) (s x : Str) :=
    nativeStep_approx_supported A E e k j clock aux cap ctx crs msk N istar rem payload s x ε
      (hEmpty rem hRem) (hCap rem hRem) hEnc hKey
  have h := ppsAbort_tape_gap_supported f cfg E A clock.length N crs msk istar payload
    (fun ct => j (ctx,ct)) ε fuel.length hStep state input
  exact eventApprox_of_true h.1 h.2

end PPSLattice.ReactiveTape


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

/-- Run a mission PPT sampler with the exact prefix of a shared finite tape. -/
def samplerFromTape (M : Str → Str) (p : ℕ[X]) (s : Str × Str) : Str :=
  M (BeyondDS.tup [s.1,s.2.take (p.eval s.1.length)])

theorem samplerFromTape_poly (M : Str → Str) (hM : Poly M) (p : ℕ[X]) :
    Poly (samplerFromTape M p) := by
  have hBudget : Poly (fun s : Str × Str => p.eval s.1.length) :=
    Poly.comp (f:=p.eval) (poly_eval_polynomial p) (by fun_prop)
  have hTake := takeBits_poly (Poly.snd (α:=Str) (β:=Str)) hBudget
  have hPair := Poly.pair Poly.fst hTake
  have hFields := Poly.comp (f:=fun s : Str × Str => [s.1,s.2]) (by fun_prop) hPair
  exact Poly.comp (f:=M) hM (Poly.comp (f:=BeyondDS.tup) tupleBits_poly hFields)

theorem samplerFromTape_law (M : Str → Str) (p : ℕ[X]) (x : Str) (n : ℕ)
    (hn : p.eval x.length ≤ n) :
    (AvgPHETH.uniformDist n).map (fun w => samplerFromTape M p (x,w)) =
      (AvgPHETH.uniformDist (p.eval x.length)).map (fun w => M (BeyondDS.tup [x,w])) := by
  change (AvgPHETH.uniformDist n).map ((fun w => M (BeyondDS.tup [x,w])) ∘ List.take (p.eval x.length)) = _
  rw [← PMF.map_comp,uniformDist_take _ _ hn]

/-- Any exact finite PPT law has a reusable tape consumer with a polynomial
coin budget and output length bound depending only on the coded input. -/
theorem pptSampler_fixedTape (hConvert : ∀ {f : Str → Str}, PolyTimeComputable f → Poly f)
    {ι : Type} (code : ι → Str) (law : ι → PMF Str) (h : PPTSampler code law) :
    ∃ (run : Str × Str → Str) (coins bound : ℕ[X]), Poly run ∧
      (∀ a n, coins.eval (code a).length ≤ n →
        (AvgPHETH.uniformDist n).map (fun w => run (code a,w)) = law a) ∧
      (∀ x w, (run (x,w)).length ≤ bound.eval x.length) := by
  obtain ⟨M,p,hM,hLaw⟩ := h
  have hMachine := hConvert hM
  let MM := (BooleanLists.packProgram.comp hMachine.program).comp BooleanLists.unpackProgram
  let bound := MM.sizeBound.comp (2*X+2*p+4)
  refine ⟨samplerFromTape M p,p,bound,samplerFromTape_poly M hMachine p,?_,?_⟩
  · intro a n hn
    rw [samplerFromTape_law M p _ n hn,hLaw a]
    unfold AvgPHETH.uniformDist
    rw [PMF.map_comp]
    rfl
  · intro x w
    let input := BeyondDS.tup [x,w.take (p.eval x.length)]
    have hInput : input.length ≤ (2*X+2*p+4 : ℕ[X]).eval x.length := by
      unfold input
      rw [BeyondDS.tup_two_length]
      have ht := List.length_take_le (p.eval x.length) w
      simp only [eval_add,eval_mul,eval_X,eval_ofNat]
      omega
    calc
      (samplerFromTape M p (x,w)).length ≤ MM.sizeBound.eval input.length := MM.length_bound input
      _ ≤ bound.eval x.length := by
        unfold bound
        rw [eval_comp]
        exact polynomial_eval_mono MM.sizeBound hInput

end PPSLattice


open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace PPSLattice

private def insertCanonical (l : List ℕ) (a : ℕ) : List ℕ :=
  l.filter (fun b => b < a) ++ a :: l.filter (fun b => a < b)

private theorem insertCanonical_pairwise (l : List ℕ) (a : ℕ)
    (h : l.Pairwise (· < ·)) : (insertCanonical l a).Pairwise (· < ·) := by
  unfold insertCanonical
  rw [List.pairwise_append,List.pairwise_cons]
  refine ⟨h.filter _,⟨?_,h.filter _⟩,?_⟩
  · intro b hb
    simpa only [List.mem_filter,decide_eq_true_eq] using (List.mem_filter.mp hb).2
  · intro b hb c hc
    have hb' : b < a := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hb).2
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hb'
    · have hc'' : a < c := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hc').2
      exact hb'.trans hc''

private theorem insertCanonical_finset (l : List ℕ) (a : ℕ) :
    (insertCanonical l a).toFinset = insert a l.toFinset := by
  ext b
  simp only [insertCanonical,List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_cons,
    decide_eq_true_eq,Finset.mem_insert]
  constructor
  · rintro (⟨hb,_⟩ | he | ⟨hb,_⟩)
    · exact Or.inr hb
    · exact Or.inl he
    · exact Or.inr hb
  · rintro (he | hb)
    · exact Or.inr (Or.inl he)
    · rcases lt_trichotomy b a with hl | he | hg
      · exact Or.inl ⟨hb,hl⟩
      · exact Or.inr (Or.inl he)
      · exact Or.inr (Or.inr ⟨hb,hg⟩)

private def sortDistinct (l : List ℕ) : List ℕ := l.foldl insertCanonical []

private theorem sortDistinct_invariant (l init : List ℕ) (h : init.Pairwise (· < ·)) :
    (l.foldl insertCanonical init).Pairwise (· < ·) ∧
      (l.foldl insertCanonical init).toFinset = init.toFinset ∪ l.toFinset := by
  induction l generalizing init with
  | nil => simpa using h
  | cons a tail ih =>
    rw [List.foldl_cons]
    obtain ⟨hp,he⟩ := ih (insertCanonical init a) (insertCanonical_pairwise init a h)
    refine ⟨hp,?_⟩
    rw [he,insertCanonical_finset,List.toFinset_cons]
    ext b
    simp only [Finset.mem_union,Finset.mem_insert]
    tauto

private theorem sortDistinct_eq (l : List ℕ) : sortDistinct l = l.toFinset.sort (· ≤ ·) := by
  obtain ⟨hStrict,he⟩ := sortDistinct_invariant l [] List.Pairwise.nil
  change (sortDistinct l).Pairwise (· < ·) at hStrict
  have hf : (sortDistinct l).toFinset = l.toFinset := by simpa only [sortDistinct,List.toFinset_nil,Finset.empty_union] using he
  have hn : (sortDistinct l).Nodup := hStrict.imp (fun h => Nat.ne_of_lt h)
  rw [← hf]
  exact ((List.toFinset_sort (· ≤ ·) hn).2 (hStrict.imp Nat.le_of_lt)).symm

private theorem encNatList_append_length (a b : List ℕ) :
    (enc (a++b)).length = (enc a).length + (enc b).length := by
  change (encodeList enc (a++b)).length = (encodeList enc a).length + (encodeList enc b).length
  rw [EncodedList.append,List.length_append]

private theorem encNatList_insert_bound (l : List ℕ) (a : ℕ) :
    (enc (insertCanonical l a)).length ≤ (enc l).length + (2*(enc a).length+1) := by
  have hFilter : (enc (l.filter fun b => b < a)).length + (enc (l.filter fun b => a < b)).length ≤ (enc l).length := by
    induction l with
    | nil => rfl
    | cons b bs ih =>
      change (encodeList enc (bs.filter fun b => b < a)).length +
        (encodeList enc (bs.filter fun b => a < b)).length ≤ (encodeList enc bs).length at ih
      change (encodeList enc ((b::bs).filter fun b => b < a)).length +
        (encodeList enc ((b::bs).filter fun b => a < b)).length ≤ (encodeList enc (b::bs)).length
      by_cases hl : b < a <;> by_cases hg : a < b
      · omega
      all_goals simp only [List.filter_cons,hl,hg,decide_true,decide_false,if_true,if_neg Bool.false_ne_true,
        EncodedList.cons_length]
      all_goals exact by omega
  rw [insertCanonical,encNatList_append_length]
  change (encodeList enc (l.filter fun b => b < a)).length +
    (encodeList enc (l.filter fun b => a < b)).length ≤ (encodeList enc l).length at hFilter
  change (encodeList enc (l.filter fun b => b < a)).length +
    (encodeList enc (a::l.filter fun b => a < b)).length ≤ _
  rw [EncodedList.cons_length]
  change _ ≤ (encodeList enc l).length + _
  exact by omega

private theorem insertCanonical_poly : Poly (fun p : List ℕ × ℕ => insertCanonical p.1 p.2) := by
  have hLo : Poly (fun p : List ℕ × ℕ => p.1.filter fun b => b < p.2) :=
    Poly.list_filter (f := fun p b => decide (b < p.2)) (by fun_prop) Poly.fst
  have hHi : Poly (fun p : List ℕ × ℕ => p.1.filter fun b => p.2 < b) :=
    Poly.list_filter (f := fun p b => decide (p.2 < b)) (by fun_prop) Poly.fst
  exact Poly.comp Poly.list_append (Poly.pair hLo (Poly.comp Poly.list_cons (Poly.pair Poly.snd hHi)))

private theorem sortDistinct_poly : Poly sortDistinct := by
  let fold := insertCanonical_poly.program.listFoldLinear (0 : ℕ) 1 (fun l a => by
    simpa only [one_mul] using encNatList_insert_bound l a)
  have hi : Poly (fun l : List ℕ => (l,([] : List ℕ))) := by fun_prop
  exact ⟨hi.program.comp fold⟩

private theorem canonicalSet_decBin_poly : Poly decBin := by
  refine ⟨poly_wordValue.program.congr _ (fun w => ?_)⟩
  symm
  induction w with
  | nil => rfl
  | cons a as ih =>
    change Nat.bit a (decBin as) = a.toNat+2*Word.value as
    rw [ih]
    cases a <;> simp [Nat.bit,Nat.add_comm]

/-- Normalize any accepted or malformed PPS set wire to the published sorted
and duplicate-free representation of its decoded set. -/
def canonicalSetWire (w : Str) : Str :=
  BeyondDS.tup ((sortDistinct ((BeyondDS.untup w).map decBin)).map encBin)

theorem canonicalSetWire_eq (w : Str) : canonicalSetWire w = encSet (decSet w) := by
  simp only [canonicalSetWire,sortDistinct_eq,encSet,decSet]

theorem canonicalSetWire_poly : Poly canonicalSetWire := by
  have hWords := Poly.list_map (f := fun (_ : Str) (w : Str) => decBin w)
    (Poly.comp canonicalSet_decBin_poly Poly.snd) untupleBits_poly
  have hSort := Poly.comp sortDistinct_poly hWords
  have hEncoded := Poly.list_map (f := fun (_ : Str) (n : ℕ) => encBin n)
    (Poly.comp poly_binaryDigits Poly.snd) hSort
  exact Poly.comp (f := BeyondDS.tup) tupleBits_poly hEncoded

end PPSLattice

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace PPSLattice

private def bitPairEq (p : Bool × Bool) : Bool := if p.1 then p.2 else !p.2

private theorem bitPairEq_eq (p : Bool × Bool) : bitPairEq p = decide (p.1 = p.2) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private def agreeStep (z : Bool × (Bool × Bool)) : Bool := z.1 && bitPairEq z.2

private theorem agreeStep_poly : Poly agreeStep := by
  have hb : Poly bitPairEq := Poly.ite Poly.fst Poly.snd (Poly.comp Poly.bool_not Poly.snd)
  unfold agreeStep
  exact Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) Poly.bool_and
    (Poly.pair Poly.fst (Poly.comp (f := bitPairEq) hb Poly.snd))

private def agree (ps : List (Bool × Bool)) : Bool := ps.foldl (fun a p => agreeStep (a,p)) true

private theorem agree_poly : Poly agree := by
  let fold := agreeStep_poly.program.listFoldLinear ((false,false) : Bool × Bool) 0 (fun a p => by
    change (encodeBool (agreeStep (a,p))).length ≤ (encodeBool a).length + _
    simp [encodeBool])
  have start : Poly (fun ps : List (Bool × Bool) => (ps,true)) := by fun_prop
  exact ⟨start.program.comp fold⟩

private theorem agree_eq_all (ps : List (Bool × Bool)) (b : Bool) :
    ps.foldl (fun a p => agreeStep (a,p)) b = (b && ps.all bitPairEq) := by
  induction ps generalizing b with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,ih]
    simp only [agreeStep,List.all_cons,Bool.and_assoc]

private theorem allZip_eq {x y : Str} (h : x.length = y.length) :
    (x.zip y).all bitPairEq = decide (x = y) := by
  induction x generalizing y with
  | nil =>
    have : y = [] := by simpa using h.symm
    subst y
    rfl
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have he : x.length = y.length := by simpa using h
      simp [bitPairEq_eq,ih he]

/-- Exact equality of bit strings with a native polynomial-time program. -/
def nativeBitEquality (p : Str × Str) : Bool :=
  decide (p.1.length = p.2.length) && agree (p.1.zip p.2)

theorem nativeBitEquality_eq (x y : Str) : nativeBitEquality (x,y) = decide (x = y) := by
  unfold nativeBitEquality agree
  rw [agree_eq_all]
  by_cases hl : x.length = y.length
  · simp [hl,allZip_eq hl]
  · have hn : x ≠ y := fun he => hl (congrArg List.length he)
    simp [hl,hn]

theorem nativeBitEquality_poly : Poly nativeBitEquality := by
  have hLen : Poly (fun p : Str × Str => decide (p.1.length = p.2.length)) := by fun_prop
  unfold nativeBitEquality
  exact Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) Poly.bool_and
    (Poly.pair hLen (Poly.comp (f := agree) agree_poly Poly.list_zip))

end PPSLattice

open QAlgorithms.Complexity Polynomial
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PPSLattice.ReactiveTape

private def field (w : Str) (i : ℕ) : Str := (BeyondDS.untup w).getD i []

private theorem field_poly (i : ℕ) : Poly (fun w : Str => field w i) :=
  Poly.list_getD_comp [] PPSLattice.untupleBits_poly (Automatic.Poly.const i)

/-- The shared opaque context used by ordinary skEnc, KGen and nonce rejection. -/
def samplerContext (lam N : ℕ) (crs msk nonce : Str) : Str :=
  BeyondDS.tup [encNat lam,encBin N,crs,msk,nonce]

def encRequest (ctx : Str) (i : ℕ) (mu : Str) : Str :=
  BeyondDS.tup [field ctx 0,field ctx 1,field ctx 2,field ctx 3,encBin i,mu]

def keyRequest (ctx raw : Str) : Str :=
  BeyondDS.tup [field ctx 0,field ctx 1,field ctx 2,field ctx 3,canonicalSetWire raw]

def nativeEncSampler (M : Str → Str) (p : ℕ[X]) : NativeEnc :=
  fun a => samplerFromTape M p (encRequest a.1 a.2.1 a.2.2.1,a.2.2.2)

def nativeKeySampler (M : Str → Str) (p : ℕ[X]) : NativeKey :=
  fun a => samplerFromTape M p (keyRequest a.1 a.2.1,a.2.2)

def nativeNonceReject : NativeReject := fun a =>
  nativeBitEquality (field a.2 0,field a.1 4)

private theorem encRequest_poly : Poly (fun a : Str × ℕ × Str => encRequest a.1 a.2.1 a.2.2) := by
  have h (i : ℕ) : Poly (fun a : Str × ℕ × Str => field a.1 i) := Poly.comp (field_poly i) Poly.fst
  have hCode := Poly.comp (f := encBin) poly_binaryDigits (show Poly (fun a : Str × ℕ × Str => a.2.1) by fun_prop)
  apply Poly.comp (f := BeyondDS.tup) PPSLattice.tupleBits_poly
  exact Poly.comp (f := fun a : Str × Str × Str × Str × Str × Str => [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2])
    (by fun_prop) (Poly.pair (h 0) (Poly.pair (h 1) (Poly.pair (h 2) (Poly.pair (h 3) (Poly.pair hCode (by fun_prop))))))

private theorem keyRequest_poly : Poly (fun a : Str × Str => keyRequest a.1 a.2) := by
  have h (i : ℕ) : Poly (fun a : Str × Str => field a.1 i) := Poly.comp (field_poly i) Poly.fst
  apply Poly.comp (f := BeyondDS.tup) PPSLattice.tupleBits_poly
  exact Poly.comp (f := fun a : Str × Str × Str × Str × Str => [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2])
    (by fun_prop) (Poly.pair (h 0) (Poly.pair (h 1) (Poly.pair (h 2) (Poly.pair (h 3)
      (Poly.comp canonicalSetWire_poly Poly.snd)))))

theorem nativeEncSampler_poly (M : Str → Str) (p : ℕ[X]) (hM : Poly M) : Poly (nativeEncSampler M p) := by
  unfold nativeEncSampler
  have hProj : Poly (fun a : Str × ℕ × Str × Str => (a.1,a.2.1,a.2.2.1)) := by fun_prop
  have hTape : Poly (fun a : Str × ℕ × Str × Str => a.2.2.2) := by fun_prop
  exact Poly.comp (f := samplerFromTape M p) (samplerFromTape_poly M hM p)
    (Poly.pair (Poly.comp (f := fun a : Str × ℕ × Str => encRequest a.1 a.2.1 a.2.2)
      encRequest_poly hProj) hTape)

theorem nativeKeySampler_poly (M : Str → Str) (p : ℕ[X]) (hM : Poly M) : Poly (nativeKeySampler M p) := by
  unfold nativeKeySampler
  have hProj : Poly (fun a : Str × Str × Str => (a.1,a.2.1)) := by fun_prop
  have hTape : Poly (fun a : Str × Str × Str => a.2.2) := by fun_prop
  exact Poly.comp (f := samplerFromTape M p) (samplerFromTape_poly M hM p)
    (Poly.pair (Poly.comp (f := fun a : Str × Str => keyRequest a.1 a.2)
      keyRequest_poly hProj) hTape)

theorem nativeNonceReject_poly : Poly nativeNonceReject := by
  unfold nativeNonceReject
  exact Poly.comp (f := nativeBitEquality) nativeBitEquality_poly
    (Poly.pair (Poly.comp (f := fun w => field w 0) (field_poly 0) Poly.snd)
      (Poly.comp (f := fun w => field w 4) (field_poly 4) Poly.fst))

private theorem tuple_five_field (a b c d e : Str) :
    BeyondDS.untup (BeyondDS.tup [a,b,c,d,e]) = [a,b,c,d,e] := BeyondDS.tuple_leftInverse _

theorem encRequest_eq (lam N : ℕ) (crs msk nonce : Str) (i : ℕ) (mu : Str) :
    encRequest (samplerContext lam N crs msk nonce) i mu =
      BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu] := by
  simp only [encRequest,samplerContext,field,tuple_five_field,List.getD_cons_zero,List.getD_cons_succ]

theorem keyRequest_eq (lam N : ℕ) (crs msk nonce raw : Str) :
    keyRequest (samplerContext lam N crs msk nonce) raw =
      BeyondDS.tup [encNat lam,encBin N,crs,msk,encSet (decSet raw)] := by
  simp only [keyRequest,samplerContext,field,tuple_five_field,List.getD_cons_zero,List.getD_cons_succ,canonicalSetWire_eq]

theorem nativeNonceReject_eq (lam N : ℕ) (crs msk nonce ct : Str) :
    nativeNonceReject (samplerContext lam N crs msk nonce,ct) = decide (ciphertextNonce ct = nonce) := by
  simp only [nativeNonceReject,nativeBitEquality_eq,samplerContext,field,tuple_five_field,
    List.getD_cons_zero,List.getD_cons_succ,ciphertextNonce]
  rfl

theorem nativeEncSampler_law (M : Str → Str) (p : ℕ[X])
    (lam N : ℕ) (crs msk nonce : Str) (i : ℕ) (mu : Str) (coins : ℕ)
    (hCoins : p.eval (BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu]).length ≤ coins) :
    (AvgPHETH.uniformDist coins).map (fun tape => nativeEncSampler M p (samplerContext lam N crs msk nonce,i,mu,tape)) =
      (AvgPHETH.uniformDist (p.eval (BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu]).length)).map
        (fun tape => M (BeyondDS.tup [BeyondDS.tup [encNat lam,encBin N,crs,msk,encBin i,mu],tape])) := by
  simp only [nativeEncSampler,encRequest_eq]
  exact samplerFromTape_law M p _ coins hCoins

theorem nativeKeySampler_law (M : Str → Str) (p : ℕ[X])
    (lam N : ℕ) (crs msk nonce raw : Str) (coins : ℕ)
    (hCoins : p.eval (BeyondDS.tup [encNat lam,encBin N,crs,msk,encSet (decSet raw)]).length ≤ coins) :
    (AvgPHETH.uniformDist coins).map (fun tape => nativeKeySampler M p (samplerContext lam N crs msk nonce,raw,tape)) =
      (AvgPHETH.uniformDist (p.eval (BeyondDS.tup [encNat lam,encBin N,crs,msk,encSet (decSet raw)]).length)).map
        (fun tape => M (BeyondDS.tup [BeyondDS.tup [encNat lam,encBin N,crs,msk,encSet (decSet raw)],tape])) := by
  simp only [nativeKeySampler,keyRequest_eq]
  exact samplerFromTape_law M p _ coins hCoins

end PPSLattice.ReactiveTape
end FILE_Hybrid56ReplayRuntime

section FILE_Hybrid56Execute
set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPSLattice.ReactiveTape
open Polynomial
open scoped ENNReal

structure H56ReplayData (P : Params) where
  source : H56BootSource P
  nonce : Str
  gk : Str
  equiv : Str
  masked : Str

def H56ReplayData.code {P : Params} (p : H56ReplayData P) : Str :=
  h56SetupContext p.source p.nonce p.gk p.equiv p.masked

noncomputable def h56ReplayLaw (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (p : H56ReplayData P) : PMF Bool :=
  let x := p.source
  let ctx := x.context p.gk p.equiv p.masked
  let E := { construction46 P K sC H F G with
    skEnc := fun lam N crs msk i mu => construction46FiniteSkEnc P K F G (lam,N,crs,msk,i,mu)
    kgen := fun _ _ _ _ S => h56KeyLaw P H F G (ctx.preparedKey H S) }
  let crs := x.lifted.1
  let msk := BeyondDS.tup [p.equiv,p.gk]
  ppsRunAbortQuery E A x.lam x.N crs msk x.istar x.payload
    (fun ct => decide (ciphertextNonce ct = p.nonce)) (A.p.eval x.lam) x.state
    (BeyondDS.tup [crs,BeyondDS.tup [p.nonce,p.masked]])

private def ordinaryCode (p : Str × ℕ × Str) : Str :=
  encRequest (nativeField 0 p.1) p.2.1 p.2.2

private def challengeKeyCode (p : Str × Str) : Str :=
  BeyondDS.tup [nativeField 1 p.1,canonicalSetWire p.2]

private def encKernel (e : Str × Str → Str) : NativeEnc := fun p =>
  e (ordinaryCode (p.1,p.2.1,p.2.2.1),p.2.2.2)

private def keyKernel (k : Str × Str → Str) : NativeKey := fun p =>
  k (challengeKeyCode (p.1,p.2.1),p.2.2)

private def rejectKernel : NativeReject := fun p => nativeNonceReject (nativeField 0 p.1,p.2)

@[local fun_prop] private theorem executeField_poly (i : ℕ) : Poly (nativeField i) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)

private theorem ordinaryCode_poly : Poly ordinaryCode := by
  unfold ordinaryCode encRequest
  let norm (p : Str × ℕ × Str) := nativeField 0 p.1
  have hn : Poly norm := Poly.comp (executeField_poly 0) Poly.fst
  have h (i : ℕ) : Poly (fun p : Str × ℕ × Str => nativeField i (norm p)) :=
    Poly.comp (executeField_poly i) hn
  have hI := Poly.comp poly_binaryDigits (show Poly (fun p : Str × ℕ × Str => p.2.1) by fun_prop)
  have hM : Poly (fun p : Str × ℕ × Str => p.2.2) := by fun_prop
  have hFs := Poly.pair (h 0) (Poly.pair (h 1) (Poly.pair (h 2) (Poly.pair (h 3) (Poly.pair hI hM))))
  have hv := Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun a : Str × Str × Str × Str × Str × Str => [a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2])
      (by fun_prop) hFs)
  exact ⟨hv.program.congr _ (fun _ => rfl)⟩

private theorem challengeKeyCode_poly : Poly challengeKeyCode := by
  have hD := Poly.comp (f:=canonicalSetWire) canonicalSetWire_poly (Poly.snd : Poly (fun p : Str × Str => p.2))
  exact Poly.comp (f:=BeyondDS.tup) tupleBits_poly (Poly.comp (f:=fun a : Str × Str => [a.1,a.2])
    (by fun_prop) (Poly.pair (Poly.comp (executeField_poly 1) Poly.fst) hD))

private theorem encKernel_poly (e : Str × Str → Str) (he : Poly e) : Poly (encKernel e) :=
  Poly.comp (f:=e) he (Poly.pair (Poly.comp (f:=ordinaryCode) ordinaryCode_poly
    (show Poly (fun p : Str × ℕ × Str × Str => (p.1,p.2.1,p.2.2.1)) by fun_prop)) (by fun_prop))

private theorem keyKernel_poly (k : Str × Str → Str) (hk : Poly k) : Poly (keyKernel k) :=
  Poly.comp (f:=k) hk (Poly.pair (Poly.comp (f:=challengeKeyCode) challengeKeyCode_poly
    (show Poly (fun p : Str × Str × Str => (p.1,p.2.1)) by fun_prop)) (by fun_prop))

private theorem rejectKernel_poly : Poly rejectKernel :=
  Poly.comp (f:=nativeNonceReject) nativeNonceReject_poly
    (Poly.pair (Poly.comp (executeField_poly 0) Poly.fst) Poly.snd)

private noncomputable def sortSize : ℕ[X] :=
  ((BooleanLists.packProgram.comp canonicalSetWire_poly.program).comp BooleanLists.unpackProgram).sizeBound

private theorem sortSize_ok (w : Str) : (canonicalSetWire w).length ≤ sortSize.eval w.length :=
  ((BooleanLists.packProgram.comp canonicalSetWire_poly.program).comp BooleanLists.unpackProgram).length_bound w

private noncomputable def encBound : ℕ[X] := 16*X+12
private noncomputable def keyBound (A : RestrictedDec.Adversary) : ℕ[X] := 2*X+2*sortSize.comp A.p+4
private noncomputable def auxBound (A : RestrictedDec.Adversary) (e k : ℕ[X]) : ℕ[X] :=
  e.comp encBound+k.comp (keyBound A)
private noncomputable def frameBound (A : RestrictedDec.Adversary) (out : ℕ[X]) : ℕ[X] :=
  4*A.p+2*out.comp encBound+8
private noncomputable def replayBound (A : RestrictedDec.Adversary) (e k : ℕ[X]) : ℕ[X] :=
  A.p*(2*A.p+auxBound A e k+1)+1

private noncomputable def replayParts (A : RestrictedDec.Adversary) (pE pK out : ℕ[X]) (w : Str) :
    Str × Config × Str := 
  let ctx := nativeField 0 w
  let norm := nativeField 0 ctx
  let lam := (nativeField 0 norm).drop 1
  let fuel := List.replicate (A.p.eval lam.length) false
  let cap := List.replicate ((frameBound A out).eval ctx.length) false
  let aux := List.replicate ((auxBound A pE pK).eval ctx.length) false
  let width := fuel++aux++fuel++[false]
  let cfg : Config := (nativeContext lam (nativeField 1 norm) (nativeField 3 w) (nativeField 4 w) aux ctx,cap,width)
  let frame := ppsFrame fuel.length (nativeField 1 w) (nativeField 2 w)
  (fuel,cfg,frame)

private theorem replayParts_poly (A : RestrictedDec.Adversary) (pE pK out : ℕ[X]) :
    Poly (replayParts A pE pK out) := by
  let ctx (w : Str) := nativeField 0 w
  let norm (w : Str) := nativeField 0 (ctx w)
  let lam (w : Str) := (nativeField 0 (norm w)).drop 1
  have hCtx : Poly ctx := executeField_poly 0
  have hNorm : Poly norm := Poly.comp (executeField_poly 0) hCtx
  have hLam : Poly lam := dropBits_poly (Poly.comp (executeField_poly 0) hNorm) (Automatic.Poly.const 1)
  have hFuel := Poly.comp (f:=fun w : Str => List.replicate (A.p.eval w.length) false) (poly_falseClock_eval A.p) hLam
  have hCap := Poly.comp (f:=fun w : Str => List.replicate ((frameBound A out).eval w.length) false)
    (poly_falseClock_eval _) hCtx
  have hAux := Poly.comp (f:=fun w : Str => List.replicate ((auxBound A pE pK).eval w.length) false)
    (poly_falseClock_eval _) hCtx
  let cat := fun z : Str × Str => z.1++z.2
  have ht : Poly cat := Poly.list_append
  have hWidth := Poly.comp (f:=cat) ht (Poly.pair
    (Poly.comp (f:=cat) ht (Poly.pair (Poly.comp (f:=cat) ht (Poly.pair hFuel hAux)) hFuel)) (Automatic.Poly.const [false]))
  let nCtor := fun p : Str × Str × Str × Str × Str × Str => nativeContext p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  have hNC : Poly nCtor := by unfold nCtor nativeContext; fun_prop
  have hRaw := Poly.comp (f:=nCtor) hNC (Poly.pair hLam (Poly.pair (Poly.comp (executeField_poly 1) hNorm)
    (Poly.pair (executeField_poly 3) (Poly.pair (executeField_poly 4) (Poly.pair hAux hCtx)))))
  have hCfg := Poly.pair hRaw (Poly.pair hCap hWidth)
  have hFrame : Poly (fun p : Str × Str × Str => ppsFrame p.1.length p.2.1 p.2.2) := by
    unfold ppsFrame
    have hN := Poly.comp poly_binaryDigits (show Poly (fun p : Str × Str × Str => p.1.length) by fun_prop)
    exact Poly.comp (f:=BeyondDS.tup) tupleBits_poly
      (Poly.comp (f:=fun p : Str × Str × Str => [p.1,p.2.1,p.2.2]) (by fun_prop) (Poly.pair hN Poly.snd))
  have hPacked := Poly.pair hFuel (Poly.pair hCfg (Poly.comp hFrame (Poly.pair hFuel
    (Poly.pair (executeField_poly 1) (executeField_poly 2)))))
  exact ⟨hPacked.program.congr _ (fun _ => rfl)⟩

private noncomputable def replayOnTape (A : RestrictedDec.Adversary) (e k : Str × Str → Str)
    (pE pK out : ℕ[X]) (w : Str) : Str :=
  let p := replayParts A pE pK out (nativeField 0 w)
  let width := p.1.length*p.2.1.2.2.length+1
  let tape := (nativeField 1 w).take width
  [run (nativeStep A (encKernel e) (keyKernel k) rejectKernel)
    (p.1,p.2.1,(false,false,p.2.2),tape)]

private theorem replayOnTape_poly (A : RestrictedDec.Adversary) (hA : Poly A.f) (e k : Str × Str → Str)
    (he : Poly e) (hk : Poly k) (pE pK out : ℕ[X]) :
    Poly (replayOnTape A e k pE pK out) := by
  have hParts : Poly (fun w : Str => replayParts A pE pK out (nativeField 0 w)) :=
    Poly.comp (f:=replayParts A pE pK out) (replayParts_poly A pE pK out) (executeField_poly 0)
  have hLen := Poly.comp (show Poly (fun p : Str × Config × Str => p.1.length*p.2.1.2.2.length+1) by fun_prop) hParts
  have hTape := takeBits_poly (executeField_poly 1) hLen
  have hFrame := Poly.comp (show Poly (fun p : Str × Config × Str => (false,false,p.2.2)) by fun_prop) hParts
  have hArg := Poly.pair (Poly.comp Poly.fst hParts)
    (Poly.pair (Poly.comp (Poly.comp Poly.fst Poly.snd) hParts) (Poly.pair hFrame hTape))
  have hStep := nativeStep_poly A hA _ (encKernel_poly e he) _ (keyKernel_poly k hk) _ rejectKernel_poly
  have hRun := Poly.comp (f:=run (nativeStep A (encKernel e) (keyKernel k) rejectKernel)) (run_poly _ hStep) hArg
  exact Poly.comp (f:=fun b : Bool => [b]) (by fun_prop) hRun

private theorem execTup_length (w : List Str) :
    (BeyondDS.tup w).length = 2*((w.map List.length).sum+w.length) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [BeyondDS.tup,List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,List.sum_cons]
    have hx : (BeyondDS.selfDelim x).length = 2*x.length+2 := by simp [BeyondDS.selfDelim,Nat.mul_comm]
    rw [hx]
    change 2*x.length+2+(BeyondDS.tup xs).length = _
    rw [ih]
    omega

private theorem encBin_mono_exec {a b : ℕ} (h : a ≤ b) : (encBin a).length ≤ (encBin b).length := by
  simpa [encBin,Nat.size_eq_bits_len] using Nat.size_le_size h

private theorem encBin_eval_len (n : ℕ) : (encBin n).length ≤ n+1 := by
  rw [encBin,Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  exact (show n < 2^n from Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))

private def ExecNormal {P : Params} (p : H56ReplayData P) : Str :=
  samplerContext p.source.lam p.source.N p.source.lifted.1 (BeyondDS.tup [p.equiv,p.gk]) p.nonce

private def ExecContext {P : Params} (p : H56ReplayData P) : Str :=
  BeyondDS.tup [ExecNormal p,(p.source.context p.gk p.equiv p.masked).code]

private def ExecInput {P : Params} (p : H56ReplayData P) : Str :=
  BeyondDS.tup [p.source.lifted.1,BeyondDS.tup [p.nonce,p.masked]]

private theorem normal_eq {P : Params} (p : H56ReplayData P) :
    nativeField 0 (ExecContext p) = ExecNormal p := by
  simp [ExecContext,nativeField,BeyondDS.untup_tup_checked]

private theorem keyContext_eq {P : Params} (p : H56ReplayData P) :
    nativeField 1 (ExecContext p) = (p.source.context p.gk p.equiv p.masked).code := by
  simp [ExecContext,nativeField,BeyondDS.untup_tup_checked]

private theorem ordinaryCode_eq {P : Params} (p : H56ReplayData P) (i : ℕ) (mu : Str) :
    ordinaryCode (ExecContext p,i,mu) =
      skEncInputCode (p.source.lam,p.source.N,p.source.lifted.1,BeyondDS.tup [p.equiv,p.gk],i,mu) := by
  unfold ordinaryCode
  rw [normal_eq]
  exact encRequest_eq _ _ _ _ _ _ _

private theorem challengeKeyCode_eq {P : Params} (p : H56ReplayData P) (raw : Str) :
    challengeKeyCode (ExecContext p,raw) = h56ContextSetCode ((p.source.context p.gk p.equiv p.masked),decSet raw) := by
  unfold challengeKeyCode h56ContextSetCode
  rw [keyContext_eq,canonicalSetWire_eq]

private theorem execCtx_size {P : Params} (p : H56ReplayData P) :
    p.source.lam ≤ (ExecContext p).length ∧ (ExecContext p).length ≤ p.code.length := by
  constructor
  · have h1 := nativeField_length 0 (ExecNormal p)
    have h2 := nativeField_length 0 (ExecContext p)
    rw [normal_eq] at h2
    have hE : nativeField 0 (ExecNormal p) = encNat p.source.lam := by
      simp [ExecNormal,samplerContext,nativeField,BeyondDS.untup_tup_checked]
    rw [hE] at h1
    have hl : (encNat p.source.lam).length = p.source.lam+1 := by simp [encNat]
    rw [hl] at h1
    omega
  · have hh := nativeField_length 0 p.code
    simpa [H56ReplayData.code,h56SetupContext,ExecContext,ExecNormal,samplerContext,nativeField,
      BeyondDS.untup_tup_checked] using hh

private theorem ordinaryCode_bound {P : Params} (p : H56ReplayData P) (i : ℕ) (mu : Str)
    (hi : i ≤ p.source.N) (hMu : mu.length = p.source.lam) :
    (ordinaryCode (ExecContext p,i,mu)).length ≤ encBound.eval (ExecContext p).length := by
  rw [ordinaryCode_eq]
  let norm := ExecNormal p
  have h0 : nativeField 0 norm = encNat p.source.lam := by simp [norm,ExecNormal,samplerContext,nativeField,BeyondDS.untup_tup_checked]
  have h1 : nativeField 1 norm = encBin p.source.N := by simp [norm,ExecNormal,samplerContext,nativeField,BeyondDS.untup_tup_checked]
  have h2 : nativeField 2 norm = p.source.lifted.1 := by simp [norm,ExecNormal,samplerContext,nativeField,BeyondDS.untup_tup_checked]
  have h3 : nativeField 3 norm = BeyondDS.tup [p.equiv,p.gk] := by simp [norm,ExecNormal,samplerContext,nativeField,BeyondDS.untup_tup_checked]
  have hF0 := nativeField_length 0 norm
  have hF1 := nativeField_length 1 norm
  have hF2 := nativeField_length 2 norm
  have hF3 := nativeField_length 3 norm
  rw [h0] at hF0
  rw [h1] at hF1
  rw [h2] at hF2
  rw [h3] at hF3
  have hCtx := nativeField_length 0 (ExecContext p)
  rw [normal_eq] at hCtx
  change norm.length ≤ _ at hCtx
  have hIF := encBin_mono_exec hi
  have hM := execCtx_size p
  unfold skEncInputCode encBound
  rw [execTup_length]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    eval_add,eval_mul,eval_X,eval_ofNat]
  omega

private theorem challengeKeyCode_bound {P : Params} (A : RestrictedDec.Adversary) (p : H56ReplayData P)
    (raw : Str) (hr : raw.length ≤ A.p.eval p.source.lam) :
    (challengeKeyCode (ExecContext p,raw)).length ≤ (keyBound A).eval (ExecContext p).length := by
  have he := (execCtx_size p).1
  have hA : A.p.eval p.source.lam ≤ A.p.eval (ExecContext p).length := polynomial_eval_mono _ he
  have hr' := (sortSize_ok raw).trans (polynomial_eval_mono _ (hr.trans hA))
  have hw := nativeField_length 1 (ExecContext p)
  unfold challengeKeyCode keyBound
  rw [execTup_length]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    eval_add,eval_mul,eval_X,eval_ofNat,eval_comp]
  omega

private theorem toExact {α : Type} {p q : PMF α} (h : EventApprox p q 0) : p = q := by
  ext x
  have hx := h {x}
  simp only [PMF.toOuterMeasure_apply_singleton,add_zero] at hx
  exact le_antisymm hx.1 hx.2

private theorem replayParts_eq {P : Params} (A : RestrictedDec.Adversary) (pE pK out : ℕ[X])
    (p : H56ReplayData P) :
    let ln := p.source.lam
    let ctx := ExecContext p
    let clock := (encNat ln).drop 1
    let n := A.p.eval ln
    let aux := List.replicate ((auxBound A pE pK).eval ctx.length) false
    let cap := List.replicate ((frameBound A out).eval ctx.length) false
    let cfg : Config := (nativeContext clock (encBin p.source.N) (encBin p.source.istar) [p.source.payload] aux ctx,
      cap,List.replicate (n+aux.length+n+1) false)
    replayParts A pE pK out p.code = (List.replicate n false,cfg,ppsFrame n p.source.state (ExecInput p)) := by
  have hT : p.code = BeyondDS.tup [ExecContext p,p.source.state,ExecInput p,encBin p.source.istar,[p.source.payload]] := rfl
  have hE (i : ℕ) : nativeField i p.code =
      ([ExecContext p,p.source.state,ExecInput p,encBin p.source.istar,[p.source.payload]] : List Str).getD i [] := by
    unfold nativeField
    rw [hT,BeyondDS.untup_tup_checked]
  have hL : ((encNat p.source.lam).drop 1).length = p.source.lam := by simp [encNat]
  have hn0 : nativeField 0 (ExecNormal p) = encNat p.source.lam := by simp [ExecNormal,samplerContext,nativeField,BeyondDS.untup_tup_checked]
  have hn1 : nativeField 1 (ExecNormal p) = encBin p.source.N := by simp [ExecNormal,samplerContext,nativeField,BeyondDS.untup_tup_checked]
  dsimp only
  simp only [replayParts,hE,List.getD_cons_zero,List.getD_cons_succ,normal_eq,hn0,hn1,hL,
    List.length_replicate,← List.replicate_add]
  rw [show [false] = List.replicate 1 false from rfl,← List.replicate_add]

/-- The complete adaptive H56 continuation after the setup draw uses a
single finite tape and the exact finite ciphertext and simulated-key laws. -/
theorem pptSampler_h56Replay (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hCompiler : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (G : Garb) (hf : F.Efficient) (hg : G.Efficient)
    (hB : G.IsBlindGarb) (A : RestrictedDec.Adversary) (hA : A.Valid) :
    PPTSampler H56ReplayData.code (fun p => (h56ReplayLaw P K sC H F G A p).map (fun b => [b])) := by
  let conv := @PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable
  have hEncPPT := pptSampler_construction46FiniteSkEnc P c hP K sC hCompiler F hf G hg
  have hKeyPPT := pptSampler_h56ContextSetKey P c hP H hH F G hf hg
  obtain ⟨e,pE,out,he,hELaw,hEBnd⟩ := pptSampler_fixedTape (fun h => conv h) _ _ hEncPPT
  obtain ⟨k,pK,_,hk,hKLaw,_⟩ := pptSampler_fixedTape (fun h => conv h) _ _ hKeyPPT
  obtain ⟨hAFun⟩ := hA
  refine ⟨replayOnTape A e k pE pK out,replayBound A pE pK,
    stock_of_listPoly (replayOnTape_poly A (conv ⟨hAFun⟩) e k he hk pE pK out),?_⟩
  intro p
  let x := p.source
  let n := A.p.eval x.lam
  let ctx := ExecContext p
  let clock := (encNat x.lam).drop 1
  let aux := List.replicate ((auxBound A pE pK).eval ctx.length) false
  let cap := List.replicate ((frameBound A out).eval ctx.length) false
  let cfg : Config := (nativeContext clock (encBin x.N) (encBin x.istar) [x.payload] aux ctx,
    cap,List.replicate (n+aux.length+n+1) false)
  let fuel := List.replicate n false
  let exactCount := fuel.length*cfg.2.2.length+1
  let msk := BeyondDS.tup [p.equiv,p.gk]
  have hL : clock.length = x.lam := by simp [clock,encNat]
  have hEncCoin (i : ℕ) (mu : Str) (hi : i ≤ x.N) (hMu : mu.length = x.lam) :
      pE.eval (ordinaryCode (ctx,i,mu)).length ≤ aux.length := by
    have hC := polynomial_eval_mono pE (ordinaryCode_bound p i mu hi hMu)
    simpa [aux,auxBound,eval_comp] using hC.trans (Nat.le_add_right _ _)
  have hKeyCoin (raw : Str) (hRaw : raw.length ≤ n) :
      pK.eval (challengeKeyCode (ctx,raw)).length ≤ aux.length := by
    have hC := polynomial_eval_mono pK (challengeKeyCode_bound A p raw hRaw)
    simpa [aux,auxBound,eval_comp] using hC.trans (Nat.le_add_left _ _)
  have hFuel : fuel.length = n := List.length_replicate
  have hCount : exactCount ≤ (replayBound A pE pK).eval p.code.length := by
    have hp := execCtx_size p
    have h1 := polynomial_eval_mono A.p hp.1
    have h2 := polynomial_eval_mono A.p hp.2
    have hAux := polynomial_eval_mono (auxBound A pE pK) hp.2
    have hWidth : cfg.2.2.length ≤ ((2*A.p+auxBound A pE pK+1 : ℕ[X]).eval p.code.length) := by
      change (List.replicate (n+aux.length+n+1) false).length ≤ _
      simp only [List.length_replicate,aux,eval_add,eval_mul,eval_ofNat,eval_one]
      change (auxBound A pE pK).eval ctx.length ≤ _ at hAux
      have ht : n ≤ A.p.eval p.code.length := h1.trans h2
      omega
    unfold exactCount replayBound
    rw [eval_add,eval_mul,eval_one,hFuel]
    exact Nat.add_le_add_right (Nat.mul_le_mul (h1.trans h2) hWidth) _
  let E := { construction46 P K sC H F G with
    skEnc := fun lam N crs msk i mu => construction46FiniteSkEnc P K F G (lam,N,crs,msk,i,mu)
    kgen := fun _ _ _ _ S => h56KeyLaw P H F G ((x.context p.gk p.equiv p.masked).preparedKey H S) }
  have hGuards (rem : ℕ) (hr : rem < fuel.length) (t : Str) (ht : t.length ≤ n) (ct : Str)
      (hct : ct.length ≤ out.eval (encBound.eval ctx.length)) :
      (ppsFrame rem t ct).length ≤ cap.length := by
    unfold ppsFrame
    rw [execTup_length]
    have hb : (encBin rem).length ≤ n := (encBin_eval_len rem).trans (by omega)
    have hn : n ≤ A.p.eval ctx.length := polynomial_eval_mono A.p (execCtx_size p).1
    simp only [cap,List.length_replicate,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      frameBound,eval_mul,eval_comp,eval_add,eval_ofNat]
    omega
  have hEpsilon0 := nativeReplay_approx_supported A E (encKernel e) (keyKernel k) rejectKernel
    clock aux cap ctx x.lifted.1 msk x.N x.istar x.payload fuel x.state (ExecInput p) 0
  have hApprox : EventApprox
      ((AvgPHETH.uniformDist exactCount).map fun coins =>
        run (nativeStep A (encKernel e) (keyKernel k) rejectKernel) (fuel,cfg,(false,false,ppsFrame fuel.length x.state (ExecInput p)),coins))
      (h56ReplayLaw P K sC H F G A p) 0 := by
    have h₀ (rem : ℕ) (hr : rem < fuel.length) (t : Str) (ht : t.length ≤ A.p.eval clock.length) :=
      hGuards rem hr t (by simpa [hL,n] using ht) [] (Nat.zero_le _)
    have h₁ (rem : ℕ) (hr : rem < fuel.length) (t : Str) (i : ℕ) (mu v : Str)
        (ht : t.length ≤ A.p.eval clock.length) (hi : i ∈ Finset.Icc 1 x.N)
        (_ : i ≠ x.istar) (hMu : mu.length = clock.length) :
        (ppsFrame rem t (encKernel e (ctx,i,mu,v))).length ≤ cap.length := by
      have hi' := (Finset.mem_Icc.mp hi).2
      have hMu' := hMu.trans hL
      exact hGuards rem hr t (by simpa [hL,n] using ht) _ ((hEBnd (ordinaryCode (ctx,i,mu)) v).trans
        (polynomial_eval_mono out (ordinaryCode_bound p i mu hi' hMu')))
    have h₂ (i : ℕ) (mu : Str) (hi : i ∈ Finset.Icc 1 x.N) (_ : i ≠ x.istar) (hMu : mu.length = clock.length) :
        EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => encKernel e (ctx,i,mu,v)))
          (E.skEnc clock.length x.N x.lifted.1 msk i mu) 0 := by
      let a : SkEncInput := (x.lam,x.N,x.lifted.1,msk,i,mu)
      have hNeed : pE.eval (skEncInputCode a).length ≤ aux.length := by
        rw [← show ordinaryCode (ctx,i,mu) = skEncInputCode a from ordinaryCode_eq p i mu]
        exact hEncCoin i mu (Finset.mem_Icc.mp hi).2 (hMu.trans hL)
      have hLaw := hELaw a aux.length hNeed
      unfold encKernel
      dsimp only [Prod.fst,Prod.snd]
      rw [show ordinaryCode (ctx,i,mu) = skEncInputCode a from ordinaryCode_eq p i mu,hLaw,hL]
      exact EventApprox.refl _ _
    have h₃ (raw : Str) (hRaw : raw.length ≤ A.p.eval clock.length)
        (_ : decSet raw ⊆ Finset.Icc 1 x.N)
        (_ : (x.payload = true ∧ x.istar ∉ decSet raw) ∨ (x.payload = false ∧ x.istar ∈ decSet raw)) :
        EventApprox ((AvgPHETH.uniformDist aux.length).map (fun v => keyKernel k (ctx,raw,v)))
          (E.kgen clock.length x.N x.lifted.1 msk (decSet raw)) 0 := by
      let a := (x.context p.gk p.equiv p.masked,decSet raw)
      have hNeed : pK.eval (h56ContextSetCode a).length ≤ aux.length := by
        rw [← show challengeKeyCode (ctx,raw) = h56ContextSetCode a from challengeKeyCode_eq p raw]
        exact hKeyCoin raw (by simpa [n,hL] using hRaw)
      have hLaw := hKLaw a aux.length hNeed
      unfold keyKernel
      dsimp only [Prod.fst,Prod.snd]
      rw [show challengeKeyCode (ctx,raw) = h56ContextSetCode a from challengeKeyCode_eq p raw,hLaw]
      exact EventApprox.refl _ _
    have hh := hEpsilon0 h₀ h₁ h₂ h₃
    have hReject (ct : Str) : rejectKernel (ctx,ct) = decide (ciphertextNonce ct = p.nonce) := by
      unfold rejectKernel
      rw [show nativeField 0 ctx = ExecNormal p from normal_eq p]
      exact nativeNonceReject_eq _ _ _ _ _ _
    simp only [hL,hFuel,mul_zero,hReject] at hh
    simpa [cfg,exactCount,hFuel,hL,x,n,E,h56ReplayLaw,msk,ExecInput] using hh
  have hExact := toExact hApprox
  dsimp only
  rw [← hExact,PMF.map_comp]
  have hTapeLaw :
      (AvgPHETH.uniformDist ((replayBound A pE pK).eval p.code.length)).map
        (fun coins => replayOnTape A e k pE pK out (BeyondDS.tup [p.code,coins])) =
      (PMF.uniformOfFintype (Fin ((replayBound A pE pK).eval p.code.length) → Bool)).map
        (fun bits => replayOnTape A e k pE pK out (BeyondDS.tup [p.code,List.ofFn bits])) := by
    unfold AvgPHETH.uniformDist
    rw [PMF.map_comp]
    rfl
  rw [← hTapeLaw]
  let f (tape : Str) : Str := [run (nativeStep A (encKernel e) (keyKernel k) rejectKernel)
    (fuel,cfg,(false,false,ppsFrame fuel.length x.state (ExecInput p)),tape)]
  have hOnTape (coins : Str) :
      replayOnTape A e k pE pK out (BeyondDS.tup [p.code,coins]) = f (coins.take exactCount) := by
    unfold replayOnTape f
    simp only [nativeField,BeyondDS.untup_tup_checked,List.getD_cons_zero,List.getD_cons_succ]
    rw [replayParts_eq]
    unfold exactCount
    rw [hFuel]
  simp_rw [hOnTape]
  change (AvgPHETH.uniformDist exactCount).map f =
    (AvgPHETH.uniformDist ((replayBound A pE pK).eval p.code.length)).map (f ∘ List.take exactCount)
  rw [← PMF.map_comp,uniformDist_take _ _ hCount]

end PPSLattice.FiniteCoins
end FILE_Hybrid56Execute

section FILE_Hybrid56CompleteSampler
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPSLattice.ReactiveTape

/-- The full finite response to a valid positive H56 challenge. -/
noncomputable def h56CompleteFiniteLaw (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (p : H56BootSource P) : PMF Bool :=
  (AvgPHETH.uniformDist p.lam).bind fun nonce =>
    hybrid56FiniteAfterCRS P K sC H F G p.payload A p.lam p.N p.istar p.state nonce p.lifted.1 p.mu p.lifted.2

private theorem replayLaw_eq_middle (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (A : RestrictedDec.Adversary) (p : H56BootSource P) :
    h56CompleteFiniteLaw P K sC H F G A p =
      (AvgPHETH.uniformDist p.lam).bind fun nonce =>
        (G.setup p.lam (sC p.lam p.N (P.n p.lam p.N) (P.q p.lam p.N)) (c46InLen P p.lam p.N)).bind fun gk =>
          (F.sim1 p.lam (c46L P sC G p.lam p.N) nonce).bind fun equiv =>
            (AvgPHETH.uniformDist (c46L P sC G p.lam p.N)).bind fun masked =>
              h56ReplayLaw P K sC H F G A ⟨p,nonce,gk,equiv,masked⟩ := by
  let q := P.q p.lam p.N
  have hQ : 1 < q := p.hGood
  let : NeZero q := ⟨by omega⟩
  have hMat : decMat q (P.n p.lam p.N) (Nat.clog 2 p.N*P.m p.lam p.N) p.lifted.1 = p.matrix :=
    decMat_encMat_checked q (P.n p.lam p.N) (Nat.clog 2 p.N*P.m p.lam p.N) p.matrix
  unfold h56CompleteFiniteLaw hybrid56FiniteAfterCRS
  simp only [runMiddleHybrid]
  congr 1
  funext nonce
  congr 1
  funext gk
  congr 1
  funext eqKey
  congr 1
  funext masked
  unfold h56ReplayLaw H56BootSource.context H56Context.preparedKey h56KeyLaw middleKeyLaw
  dsimp only
  rw [show decMat (P.q p.lam p.N) (P.n p.lam p.N)
    (Nat.clog 2 p.N * P.m p.lam p.N) p.lifted.1 = p.matrix from hMat]
  rfl

private def secondRequest (w : Str) := nativeField 1 w

private theorem secondRequest_poly : Poly secondRequest :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const 1)

/-- The finite adaptive response, including both setup and the entire oracle
continuation, is an exact stock PPT sampler on the valid response code. -/
theorem pptSampler_h56CompleteFinite (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hCompiler : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (G : Garb) (hf : F.Efficient) (hg : G.Efficient)
    (hB : G.IsBlindGarb) (A : RestrictedDec.Adversary) (hA : A.Valid) :
    PPTSampler H56BootSource.code (fun p => (h56CompleteFiniteLaw P K sC H F G A p).map (fun b => [b])) := by
  obtain ⟨exec,pExec,hExec,hExecLaw⟩ := pptSampler_h56Replay P c hP K sC hCompiler H hH F G hf hg hB A hA
  let law (w : Str) := (PMF.uniformOfFintype (Fin (pExec.eval w.length) → Bool)).map
    fun v => exec (BeyondDS.tup [w,List.ofFn v])
  have hData : PolyTimeOn (fun a : H56BootSource P × Str => BeyondDS.tup [a.1.code,a.2]) Prod.snd := by
    refine ⟨secondRequest,stock_of_listPoly secondRequest_poly,?_⟩
    intro x
    simp [secondRequest,nativeField,BeyondDS.untup_tup_checked]
  have hExec' : PPTSampler (fun a : H56BootSource P × Str => BeyondDS.tup [a.1.code,a.2]) (fun a => law a.2) :=
    pptSampler_recode _ _ _ hData ⟨exec,pExec,hExec,fun _ => rfl⟩
  have hCompose := pptSampler_bind H56BootSource.code _ (fun (_ : H56BootSource P) w => law w)
    (pptSampler_h56Setup P c hP K sC hCompiler F G hf hg hB) hExec'
  convert hCompose using 1
  funext source
  rw [replayLaw_eq_middle]
  unfold h56SetupLaw
  simp only [PMF.map_bind,PMF.bind_bind,PMF.bind_map,Function.comp_def]
  congr 1
  funext nonce
  congr 1
  funext gk
  congr 1
  funext eqKey
  congr 1
  funext masked
  exact hExecLaw ⟨source,nonce,gk,eqKey,masked⟩

end PPSLattice.FiniteCoins
end FILE_Hybrid56CompleteSampler

section FILE_NegligibleRates
open Filter Asymptotics
open scoped Topology
set_option autoImplicit false

namespace PPSLattice

theorem polynomial_eval_le_monomial (p : Polynomial ℕ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval n ≤ p.eval 1 * n ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range 1]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (by simpa [Finset.mem_range] using hi))

/-- Polynomially many trials of a probability at most `2⁻λ` incur negligible loss. -/
theorem polynomial_times_inverse_pow_two_negligible (p : Polynomial ℕ) :
    NoisyOWMPC.Negligible (fun lam => ((p.eval lam : ℕ) : ℝ) * ((2 : ℝ) ^ lam)⁻¹) := by
  refine ⟨fun _ => by positivity, ?_⟩
  intro c hc
  let d := p.natDegree
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLittle := isLittleO_rpow_exp_pos_mul_atTop ((d : ℝ) + c) hlog
  have hScaled := hLittle.const_mul_left ((p.eval 1 : ℕ) : ℝ)
  have he := hScaled.eventuallyLE.filter_mono tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 he
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have hl1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
  have hlpos : (0 : ℝ) < lam := by exact_mod_cast (Nat.zero_lt_of_lt hl1)
  have hExp : Real.exp (Real.log 2 * (lam : ℝ)) = (2 : ℝ) ^ lam := by
    simpa only [Real.rpow_natCast] using (Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)
      (lam : ℝ)).symm
  have h := hN lam (le_trans (le_max_left _ _) hlam)
  change ‖((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ ((d : ℝ) + c)‖ ≤
    ‖Real.exp (Real.log 2 * (lam : ℝ))‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    hExp, Real.rpow_add hlpos, Real.rpow_natCast, ← mul_assoc] at h
  have hPower : 0 < (lam : ℝ) ^ c := Real.rpow_pos_of_pos hlpos c
  have hTwo : 0 < (2 : ℝ) ^ lam := by positivity
  rw [Real.rpow_neg hlpos.le, ← one_div]
  apply (le_div_iff₀ hPower).mpr
  change (((p.eval lam : ℕ) : ℝ) * ((2 : ℝ)^lam)⁻¹) * (lam : ℝ)^c ≤ 1
  rw [mul_right_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hTwo).mpr
  have hp : ((p.eval lam : ℕ) : ℝ) ≤ ((p.eval 1 : ℕ) : ℝ) * (lam : ℝ) ^ d := by
    exact_mod_cast polynomial_eval_le_monomial p lam hl1
  simpa using (mul_le_mul_of_nonneg_right hp hPower.le).trans h

/-- The valid-parameter guard estimate is negligible uniformly over an adaptively
chosen nonzero population size. -/
theorem validParams_guard_rate_negligible (P : Params) (c : ℕ) (hP : P.Valid c)
    (population : ℕ → ℕ) (hPop : ∀ l, 1 ≤ population l) :
    NoisyOWMPC.Negligible (fun lam =>
      (lam : ℝ) * (4 * P.B lam (population lam) + 2) / P.q lam (population lam)) := by
  refine ⟨fun _ => by positivity, ?_⟩
  intro exponent hexp
  let k := ⌈exponent⌉₊
  have hk : exponent ≤ (k : ℝ) := Nat.le_ceil exponent
  obtain ⟨N,hN⟩ := hP.2.2.2.2 k
  refine ⟨max N 1, fun lam hlam => ?_⟩
  have h1 : 1 ≤ lam := le_trans (le_max_right _ _) hlam
  have h1R : (1 : ℝ) ≤ lam := by exact_mod_cast h1
  have hpos : (0 : ℝ) < lam := by linarith
  have hq : (0 : ℝ) < P.q lam (population lam) := by
    exact_mod_cast (hP.1 lam (population lam) (hPop lam)).1.pos
  have hp : (0 : ℝ) < (lam : ℝ) ^ exponent := Real.rpow_pos_of_pos hpos exponent
  have hb := hN lam ((le_max_left _ _).trans hlam) (population lam) (hPop lam)
  have hex : (lam : ℝ) ^ exponent ≤ (lam : ℝ) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1R hk
  rw [Real.rpow_neg hpos.le, ← one_div]
  apply (le_div_iff₀ hp).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hq).mpr
  rw [one_mul]
  calc
    _ ≤ ((lam : ℝ) * (4 * P.B lam (population lam) + 2)) * (lam : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hex (by positivity)
    _ ≤ _ := by
      calc
        _ = (lam : ℝ)^k * lam * (4 * P.B lam (population lam) + 2) := by ring
        _ ≤ _ := hb

end PPSLattice
end FILE_NegligibleRates

section FILE_Hybrid56ResponseBudget
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace PPSLattice.FiniteCoins

open QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPSLattice.ReactiveTape
open Polynomial
open scoped ENNReal

theorem h56_activate_lengths (A : RestrictedDec.Adversary) (lam : ℕ)
    (r : Str × Str) (hr : r ∈ (A.activate lam [] (BeyondDS.tup [])).support) :
    r.1.length ≤ A.p.eval lam ∧ r.2.length ≤ A.p.eval lam := by
  unfold RestrictedDec.Adversary.activate at hr
  obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  exact ⟨List.length_take_le _ _,List.length_take_le _ _⟩

private theorem h56_chosen_bits (A : RestrictedDec.Adversary) (lam : ℕ)
    (r : Str × Str) (hr : r ∈ (A.activate lam [] (BeyondDS.tup [])).support) :
    (encBin (stage56Choice r)).length ≤ A.p.eval lam+1 := by
  let w := nativeField 0 r.2
  have hw := (nativeField_length 0 r.2).trans (h56_activate_lengths A lam r hr).2
  change (encBin (max 1 (decBin w))).length ≤ A.p.eval lam+1
  by_cases hp : 1 ≤ decBin w
  · rw [max_eq_right hp,decBin_eq_wordValue]
    exact ((Word.bits_value_length w).trans hw).trans (Nat.le_succ _)
  · rw [max_eq_left (by omega : decBin w ≤ 1)]
    simp [encBin]

private theorem h56CL (n : ℕ) : Nat.clog 2 n ≤ (encBin n).length := by
  rw [Nat.clog_le_iff_le_pow (by decide)]
  simpa [encBin,Nat.size_eq_bits_len] using (Nat.lt_size_self n).le

private theorem h56_len_tup (w : List Str) :
    (BeyondDS.tup w).length = 2*((w.map List.length).sum+w.length) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [BeyondDS.tup,List.map_cons,List.flatMap_cons,List.length_append,List.length_cons,List.sum_cons]
    have hx : (BeyondDS.selfDelim x).length = 2*x.length+2 := by simp [BeyondDS.selfDelim,Nat.mul_comm]
    rw [hx]
    change 2*x.length+2+(BeyondDS.tup xs).length = _
    rw [ih]
    omega

private theorem h56_flatten_length {α : Type} {n : ℕ}
    (f : Fin n → List α) (w : ℕ) (h : ∀ i, (f i).length = w) :
    (List.ofFn f).flatten.length = n*w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,h,ih _ (fun i => h i.succ),Nat.succ_mul,Nat.add_comm]

private theorem h56_vec_length {q n : ℕ} (v : Fin n → ZMod q) :
    (encVec q v).length = n*Nat.clog 2 q :=
  h56_flatten_length _ _ (fun _ => by simp [AvoidPlast.fixedBits])

private theorem h56_mat_length {q n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod q)) :
    (encMat q M).length = n*(m*Nat.clog 2 q) :=
  h56_flatten_length _ _ (fun i => h56_vec_length (M i))

private theorem h56_polyparams (P : Params) (c : ℕ) (hP : P.Valid c)
    (A : RestrictedDec.Adversary) :
    ∃ (nB qB aB : ℕ[X]), ∀ lam r, r ∈ (A.activate lam [] (BeyondDS.tup [])).support →
    let N := stage56Choice r
    P.n lam N ≤ nB.eval lam ∧ Nat.clog 2 (P.q lam N) ≤ qB.eval lam ∧ Nat.clog 2 N*P.m lam N ≤ aB.eval lam := by
  obtain ⟨factor,hFactor⟩ := hP.2.1
  obtain ⟨qP,hQ,qEq⟩ := hP.2.2.1 P.q (by simp)
  have hQ' := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hQ
  let Q : PolyProgram id id qP := (BooleanLists.packProgram.comp hQ'.program).comp BooleanLists.unpackProgram
  let L := A.p+1
  let nB := (X+L+2)^factor
  let qB := Q.sizeBound.comp (2*X+2*L+6)
  let aB := L*nB*qB
  refine ⟨nB,qB,aB,?_⟩
  intro lam r hr
  let N := stage56Choice r
  have hN : 1 ≤ N := le_max_left _ _
  have hL : (encBin N).length ≤ L.eval lam := by simpa [L,N] using h56_chosen_bits A lam r hr
  have hClog := (h56CL N).trans hL
  have hn : P.n lam N ≤ nB.eval lam := by
    simp only [nB,eval_pow,eval_add,eval_X,eval_ofNat]
    exact ((hFactor lam N hN).1).trans (Nat.pow_le_pow_left (by omega) _)
  let w := BeyondDS.tup [encNat lam,encBin N]
  have hl : (encNat lam).length = lam+1 := by simp [encNat]
  have hw : w.length ≤ (2*X+2*L+6 : ℕ[X]).eval lam := by
    unfold w
    rw [h56_len_tup]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      eval_add,eval_mul,eval_X,eval_ofNat,hl]
    omega
  have hLength := (Q.length_bound w).trans (polynomial_eval_mono Q.sizeBound hw)
  change (qP w).length ≤ _ at hLength
  rw [show qP w = encBin (P.q lam N) from qEq (lam,N)] at hLength
  have hq : Nat.clog 2 (P.q lam N) ≤ qB.eval lam :=
    (h56CL _).trans (by simpa [qB,eval_comp] using hLength)
  have ha : Nat.clog 2 N*P.m lam N ≤ aB.eval lam := by
    simp only [aB,Params.m,eval_mul]
    exact (Nat.mul_le_mul hClog (Nat.mul_le_mul hn hq)).trans (by rw [mul_assoc])
  exact ⟨hn,hq,ha⟩

/-- Supported first moves bound all subsequent response inputs polynomially in
the security parameter, including the entire LWE challenge wire. -/
theorem h56ResponseBounds (P : Params) (c : ℕ) (hP : P.Valid c) (A : RestrictedDec.Adversary) :
    ∃ (codeCap errCap : ℕ[X]),
    (∀ (p : H56BootSource P) (r : Str × Str),
      r ∈ (A.activate p.lam [] (BeyondDS.tup [])).support →
      p.N = stage56Choice r → p.state = r.1 → p.mu = nativeField 2 r.2 →
      p.istar = decBin (nativeField 1 r.2) → p.code.length ≤ codeCap.eval p.lam) ∧
    (∀ lam r, r ∈ (A.activate lam [] (BeyondDS.tup [])).support →
      (((A.p.eval lam : ℕ) : ℝ≥0∞)*hybrid56PerCallError P lam (stage56Choice r)) ≤
        (((errCap.eval lam : ℕ) : ℝ≥0∞)*coinError lam)) := by
  obtain ⟨nB,qB,aB,hB⟩ := h56_polyparams P c hP A
  let smp := aB+X
  let codeCap := 2*X+8*A.p+4*(nB*smp*qB+smp*qB)+30
  let errCap := A.p*(nB+10*aB+2*nB*X+3*X)
  refine ⟨codeCap,errCap,?_,?_⟩
  · intro p r hr hN hs hMu hI
    obtain ⟨hn,hq,ha⟩ := hB p.lam r hr
    rw [← hN] at hn hq ha
    have hCol : Nat.clog 2 p.N*P.m p.lam p.N+p.lam ≤ smp.eval p.lam := by
      simpa [smp] using Nat.add_le_add_right ha p.lam
    have hMat := Nat.mul_le_mul hn (Nat.mul_le_mul hCol hq)
    have hVec := Nat.mul_le_mul hCol hq
    obtain ⟨hState,hMove⟩ := h56_activate_lengths A p.lam r hr
    have hMuLen : p.mu.length ≤ A.p.eval p.lam := by rw [hMu]; exact (nativeField_length 2 r.2).trans hMove
    have hILen : (encBin p.istar).length ≤ A.p.eval p.lam := by
      rw [hI,decBin_eq_wordValue]
      exact ((Word.bits_value_length _).trans (nativeField_length 1 r.2)).trans hMove
    have hNLen := h56_chosen_bits A p.lam r hr
    rw [← hN] at hNLen
    have hLamLen : (encNat p.lam).length = p.lam+1 := by simp [encNat]
    unfold H56BootSource.code
    rw [h56_len_tup]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      hLamLen,hs,lwe56Wire]
    rw [h56_len_tup]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      h56_vec_length,h56_mat_length,codeCap,eval_add,eval_mul,eval_X,eval_ofNat]
    rw [mul_assoc (nB.eval p.lam)]
    omega
  · intro lam r hr
    obtain ⟨hn,_,ha⟩ := hB lam r hr
    unfold errCap hybrid56PerCallError
    simp only [eval_add,eval_mul,eval_X,eval_ofNat]
    rw [← mul_assoc,← Nat.cast_mul]
    apply mul_le_mul'
    · apply Nat.cast_le.mpr
      exact Nat.mul_le_mul_left _ (by simp only [Nat.mul_assoc]; gcongr)
    · exact le_rfl

end PPSLattice.FiniteCoins
end FILE_Hybrid56ResponseBudget

section FILE_Hybrid56FinishSecurity
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace PPSLattice.FiniteCoins

open QAlgorithms.Complexity
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPSLattice.ReactiveTape
open Polynomial
open scoped ENNReal

private def responseCode (payload : Bool) (p : Str × Str × Str × Str × Str) : Str :=
  let lam := p.1.length
  let mv := p.2.2.1
  let N := max 1 (decBin (nativeField 0 mv))
  let i := decBin (nativeField 1 mv)
  BeyondDS.tup [encNat lam,encBin N,encBin i,p.2.1,nativeField 2 mv,[payload],p.2.2.2.1]

private def responseValid (payload : Bool) (p : Str × Str × Str × Str × Str) : Bool :=
  let mv := p.2.2.1
  let n := decBin (nativeField 0 mv)
  let i := decBin (nativeField 1 mv)
  decide (1 ≤ p.1.length) && decide (1 ≤ i) && decide (i ≤ n) &&
    (!payload || decide ((nativeField 2 mv).length = p.1.length))

@[local fun_prop] private theorem respField_poly (i : ℕ) : Poly (nativeField i) :=
  Poly.list_getD_comp [] untupleBits_poly (Automatic.Poly.const i)
attribute [local fun_prop] poly_decBin poly_binaryDigits

private theorem responseCode_poly (payload : Bool) : Poly (responseCode payload) := by
  have hClock : Poly (fun p : Str × Str × Str × Str × Str => encNat p.1.length) := Poly.comp (g:=Prod.fst) encNatLength_poly Poly.fst
  have hN₀ : Poly (fun p : Str × Str × Str × Str × Str => decBin (nativeField 0 p.2.2.1)) := by fun_prop
  have hN := Poly.comp (f:=encBin) (show Poly encBin from poly_binaryDigits)
    (Poly.comp (f:=fun n : ℕ => max 1 n) (by simp only [max_def]; fun_prop) hN₀)
  have hI := Poly.comp (f:=encBin) (show Poly encBin from poly_binaryDigits)
    (show Poly (fun p : Str × Str × Str × Str × Str => decBin (nativeField 1 p.2.2.1)) by fun_prop)
  have hRest : Poly (fun p : Str × Str × Str × Str × Str => (p.2.1,nativeField 2 p.2.2.1,[payload],p.2.2.2.1)) := by fun_prop
  have hArgs := Poly.pair hClock (Poly.pair hN (Poly.pair hI hRest))
  exact Poly.comp (f:=BeyondDS.tup) tupleBits_poly
    (Poly.comp (f:=fun p : Str × Str × Str × Str × Str × Str × Str =>
      [p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2]) (by fun_prop) hArgs)

private theorem responseValid_poly (payload : Bool) : Poly (responseValid payload) := by
  unfold responseValid
  dsimp only
  fun_prop

private def h56ReplyProgram (payload : Bool) (play : Str × Str → Str) : Hybrid56Reply := fun p =>
  if responseValid payload p then (play (responseCode payload p,p.2.2.2.2)).headD false
  else p.2.2.2.2.headD false

private theorem h56ReplyProgram_poly (payload : Bool) (play : Str × Str → Str) (hp : Poly play) :
    Poly (h56ReplyProgram payload play) := by
  have ht : Poly (fun p : Str × Str × Str × Str × Str => p.2.2.2.2) := by fun_prop
  have hKind : Poly (fun p : Str × Str × Str × Str × Str => decide (responseValid payload p = true)) := by
    simpa using responseValid_poly payload
  have hPlay := Poly.comp (f:=play) hp (Poly.pair (responseCode_poly payload) ht)
  have hGood : Poly (fun p : Str × Str × Str × Str × Str => (play (responseCode payload p,p.2.2.2.2)).headD false) := by
    simp only [List.headD_eq_getD]
    exact Poly.list_getD_comp false hPlay (Automatic.Poly.const 0)
  have hBad : Poly (fun p : Str × Str × Str × Str × Str => p.2.2.2.2.headD false) := by
    simp only [List.headD_eq_getD]
    exact Poly.list_getD_comp false ht (Automatic.Poly.const 0)
  exact Poly.ite_prop hKind hGood hBad

private theorem responseValid_eq (payload : Bool) (p : Str × Str × Str × Str × Str) :
    responseValid payload p = true ↔
      1 ≤ p.1.length ∧
      decBin (nativeField 1 p.2.2.1) ∈ Finset.Icc 1 (decBin (nativeField 0 p.2.2.1)) ∧
        (payload = true → (nativeField 2 p.2.2.1).length = p.1.length) := by
  cases payload <;> simp [responseValid,Finset.mem_Icc,and_assoc]

private theorem eventApprox_one_exec {α : Type} (p q : PMF α) : EventApprox p q 1 := by
  intro S
  have h (a : PMF α) : a.toOuterMeasure S ≤ 1 := by
    have hU : a.toOuterMeasure Set.univ = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)
    rw [← hU]
    exact a.toOuterMeasure.mono (Set.subset_univ _)
  exact ⟨(h p).trans le_add_self,(h q).trans le_add_self⟩

private theorem uniform_head_exec (n : ℕ) (h : 1 ≤ n) :
    (AvgPHETH.uniformDist n).map (fun w => w.headD false) = PMF.uniformOfFintype Bool := by
  have he : (fun w : Str => w.headD false) = (fun w : Str => w.headD false) ∘ List.take 1 := by
    funext w
    cases w <;> rfl
  rw [he,← PMF.map_comp,uniformDist_take 1 n h]
  rw [show (1 : ℕ) = 0+1 by decide,uniformDist_succ,uniformDist_zero,PMF.map_bind]
  simp [PMF.pure_map]

private theorem eventual_guard_exec (P : Params) (c : ℕ) (hP : P.Valid c) :
    ∃ T ≥ 2, ∀ lam ≥ T, ∀ N ≥ 1, 4*P.B lam N+3 < P.q lam N := by
  obtain ⟨T,hT⟩ := hP.2.2.2.2 0
  refine ⟨max 2 T,le_max_left _ _,?_⟩
  intro lam hLam N hN
  have h2 : 2 ≤ lam := (le_max_left _ _).trans hLam
  have hT' : T ≤ lam := (le_max_right _ _).trans hLam
  have h := hT lam hT' N hN
  simp only [pow_zero,one_mul] at h
  have hNat : lam * (4*P.B lam N+2) ≤ P.q lam N := by exact_mod_cast h
  have hb := (Nat.mul_le_mul_right (4*P.B lam N+2) h2).trans hNat
  omega

/-- The actual finite, adaptive LWE reduction closes the H56 transition in
both the mode and payload experiments. -/
theorem h56Transition_negligible (P : Params) (c : ℕ) (hP : P.Valid c) (hLWE : LWEHardFor P)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hC : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (G : Garb)
    (hf : F.Efficient) (hg : G.Efficient) (hB : G.IsBlindGarb)
    (payload : Bool) (A : RestrictedDec.Adversary) (hA : A.Valid) :
    NoisyOWMPC.Negligible (fun lam =>
      |((ppsHybrid56LWE P K sC H F G payload A lam true) true).toReal -
        ((ppsHybrid56LWE P K sC H F G payload A lam false) true).toReal|) := by
  obtain ⟨cap,errCap,hCap,hErr⟩ := h56ResponseBounds P c hP A
  obtain ⟨T,hT,hGuard⟩ := eventual_guard_exec P c hP
  let conv := @PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable
  have hPPT := pptSampler_h56CompleteFinite P c hP K sC hC H hH F G hf hg hB A hA
  obtain ⟨play,p,_,hp,hLaw,_⟩ := pptSampler_fixedTape (fun h => conv h) _ _ hPPT
  let reply := h56ReplyProgram payload play
  let budget := p.comp cap+1
  let ε (lam : ℕ) : ℝ≥0∞ :=
    if lam < T then 1 else ((errCap.eval lam : ℕ) : ℝ≥0∞)*coinError lam
  have hFinite (lam : ℕ) : ε lam ≠ ⊤ := by
    unfold ε
    split
    · exact ENNReal.one_ne_top
    · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  have hNeg : NoisyOWMPC.Negligible (fun lam => (ε lam).toReal) := by
    have hh := polynomial_times_inverse_pow_two_negligible errCap
    refine ⟨fun _ => ENNReal.toReal_nonneg,?_⟩
    intro exp hpExp
    obtain ⟨U,hU⟩ := hh.2 exp hpExp
    refine ⟨max T U,?_⟩
    intro lam hLam
    have ht : T ≤ lam := (le_max_left _ _).trans hLam
    have hu : U ≤ lam := (le_max_right _ _).trans hLam
    have h : 0 ≤ 1/(2:ℝ)^lam := by positivity
    simpa [ε,not_lt.mpr ht,coinError,ENNReal.toReal_mul,ENNReal.toReal_ofReal h,one_div] using hU lam hu
  apply hybrid56_negligible_of_reply P c hP hLWE K sC H F G payload A hA reply
    (h56ReplyProgram_poly payload play hp) budget ε hFinite hNeg
  intro lam r hr ab
  let N := stage56Choice r
  let i := decBin (nativeField 1 r.2)
  let mu := nativeField 2 r.2
  let clk := (encNat lam).drop 1
  let tape := (hybrid56Adapter A reply budget).p.eval lam
  let code := lwe56Wire (P.q lam N) ab
  let raw (w : Str) := (clk,r.1,r.2,code,w)
  change EventApprox ((AvgPHETH.uniformDist tape).map (fun w => reply (raw w)))
    (hybrid56IdealReply P K sC H F G payload A lam r ab) (ε lam)
  by_cases hT' : lam < T
  · simpa only [ε,if_pos hT'] using eventApprox_one_exec
      ((AvgPHETH.uniformDist tape).map (fun w => reply (raw w)))
      (hybrid56IdealReply P K sC H F G payload A lam r ab)
  have hPos : 1 ≤ lam := by omega
  have hc : clk.length = lam := by simp [clk,encNat]
  have hTape : (p.eval (cap.eval lam))+1 ≤ tape := by
    unfold tape hybrid56Adapter budget
    dsimp only
    simp only [eval_add,eval_mul,eval_ofNat,eval_one,eval_comp]
    omega
  have hN : 1 ≤ N := le_max_left _ _
  have hQ : 1 < P.q lam N := (hP.1 lam N hN).1.one_lt
  let honest : Prop := i ∈ Finset.Icc 1 (decBin (nativeField 0 r.2)) ∧ (payload = true → mu.length = lam)
  have hRespValid (w : Str) : responseValid payload (raw w) = true ↔ honest := by
    rw [responseValid_eq]
    dsimp only [raw]
    rw [hc]
    exact and_iff_right hPos
  have hErrBound := hErr lam r hr
  by_cases hv : honest
  · let src : H56BootSource P := ⟨lam,N,i,hPos,hN,hQ,r.1,mu,payload,ab⟩
    have hCode (w : Str) : responseCode payload (raw w) = src.code := by
      unfold responseCode H56BootSource.code
      dsimp only [raw,src]
      rw [hc]
      rfl
    have hReal (w : Str) : reply (raw w) = (play (src.code,w)).headD false := by
      unfold reply h56ReplyProgram
      rw [if_pos ((hRespValid w).2 hv),hCode]
    have hSrcBound : src.code.length ≤ cap.eval lam := hCap src r hr rfl rfl rfl rfl
    have hCoins : p.eval src.code.length ≤ tape :=
      (polynomial_eval_mono p hSrcBound).trans ((Nat.le_succ _).trans hTape)
    let compiled := (AvgPHETH.uniformDist tape).map (fun w => play (src.code,w))
    have hCompile : compiled = (h56CompleteFiniteLaw P K sC H F G A src).map (fun b => [b]) := hLaw src tape hCoins
    have hBool : (AvgPHETH.uniformDist tape).map (fun w => reply (raw w)) =
        h56CompleteFiniteLaw P K sC H F G A src := by
      have he : (fun w => reply (raw w)) = (fun w => w.headD false) ∘ fun w => play (src.code,w) := by
        funext w
        exact hReal w
      rw [he,← PMF.map_comp]
      change compiled.map _ = _
      rw [hCompile,PMF.map_comp]
      exact PMF.map_id _
    rw [hBool]
    have hGuard' : 4*P.B lam N+3 < P.q lam N := hGuard lam (Nat.le_of_not_gt hT') N hN
    have hGap := hybrid56FiniteReply_approx P c hP K sC H F G payload A lam r ab hGuard'
    have hLawEq : hybrid56FiniteReply P K sC H F G payload A lam r ab =
      h56CompleteFiniteLaw P K sC H F G A src := by
      unfold hybrid56FiniteReply
      dsimp only
      have hv' := hv
      unfold honest i mu nativeField at hv'
      rw [if_pos hv']
      rfl
    rw [← hLawEq]
    apply EventApprox.weaken_here hGap
    simpa only [ε,if_neg hT'] using hErrBound
  · have hReal (w : Str) : reply (raw w) = w.headD false := by
      unfold reply h56ReplyProgram
      rw [if_neg ((hRespValid w).not.mpr hv)]
    have he : (fun w => reply (raw w)) = fun w => w.headD false := funext hReal
    rw [he,uniform_head_exec tape (by omega)]
    unfold hybrid56IdealReply
    dsimp only
    unfold honest i mu nativeField at hv
    rw [if_neg hv]
    exact EventApprox.refl _ _

end PPSLattice.FiniteCoins
end FILE_Hybrid56FinishSecurity

open QAlgorithms.Complexity PPSLattice
set_option autoImplicit false

theorem solution (P : Params) (c : ℕ) (hP : P.Valid c) (hLWE : LWEHardFor P)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hC : FigCompilerValid K sC)
    (H : HomEval) (hH : H.Efficient) (F : SEPRF) (G : Garb)
    (hf : F.Efficient) (hg : G.Efficient) (hB : G.IsBlindGarb)
    (payload : Bool) (A : RestrictedDec.Adversary) (hA : A.Valid) :
    NoisyOWMPC.Negligible (fun lam =>
      |((ppsHybrid56LWE P K sC H F G payload A lam true) true).toReal -
        ((ppsHybrid56LWE P K sC H F G payload A lam false) true).toReal|) := by
  exact PPSLattice.FiniteCoins.h56Transition_negligible P c hP hLWE K sC hC H hH F G hf hg hB payload A hA
