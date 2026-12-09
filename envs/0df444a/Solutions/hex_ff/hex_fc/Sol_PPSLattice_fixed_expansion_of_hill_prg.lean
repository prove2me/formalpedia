-- Prove2me | solution 1 for PPSLattice.fixed_expansion_of_hill_prg
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-09T00:50:51.345658+00:00
-- url     : https://prove2.me/submissions/b35ceb8a-679a-4d0b-97fb-5239936dafd1

import Definitions.hex_be.hex_9a.Def_PPSLattice_TwoKeySEPRFConstruction
import Definitions.hex_e0.hex_9c.Def_PPSLattice_OWFExists
import Definitions.hex_fd.hex_67.Def_HILL_PRG_Model
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable

set_option autoImplicit false
set_option maxHeartbeats 4500000
open Polynomial QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPSLattice

namespace BeyondDS

private theorem untupAux_consField (w cur rest : Str) :
    untupAux cur (selfDelim w ++ rest) = (cur.reverse ++ w) :: untupAux [] rest := by
  induction w generalizing cur with
  | nil => simp [selfDelim, untupAux]
  | cons b w ih =>
    change untupAux cur (b :: b :: (selfDelim w ++ rest)) = _
    simpa [untupAux, List.append_assoc] using ih (b :: cur)

@[simp] private theorem untup_tup_checked (fields : List Str) : untup (tup fields) = fields := by
  unfold untup
  induction fields with
  | nil => rfl
  | cons w fields ih =>
    change untupAux [] (selfDelim w ++ tup fields) = w :: fields
    rw [untupAux_consField, ih]
    rfl

@[simp] private theorem decNat_encNat_checked (n : ℕ) : decNat (encNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [decNat, encNat]

end BeyondDS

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
private noncomputable def program : PolyProgram id (encodeList id) untup :=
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
private noncomputable def untupPolyProgram : PolyProgram id (encodeList id) untup :=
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
private noncomputable def tupPolyProgram : PolyProgram (encodeList id) id tup :=
  tupleEncodeTransducer.program.recode (encodeList id) (fun _ => rfl) run_tupleEncode

/-- The published tuple parser in the stock element-wise Boolean list encoding. -/
private noncomputable def untupPolyProgramPacked : PolyProgram id
    (encodeList (encodeList encodeBool)) untup :=
  (untupPolyProgram.comp (BooleanLists.packProgram.listMap [])).congr _ (fun w => List.map_id (untup w))

/-- Serialize a tuple held in the stock element-wise Boolean list encoding. -/
private noncomputable def tupPolyProgramPacked : PolyProgram (encodeList (encodeList encodeBool)) id tup :=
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

private noncomputable def decNatPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decNat :=
  (((BooleanLists.unpackProgram.comp unaryScan.program).comp BooleanLists.packProgram).comp
    (PolyProgram.listLength encodeBool false)).congr _ (fun w => by
      change (unaryScan.run true w).length = _
      rw [run_unaryScan]
      rfl)

@[fun_prop] private theorem poly_decNat : Poly decNat := ⟨decNatPolyProgram⟩

end BeyondDS

namespace BeyondDS

private theorem decNat_le_length (w : Str) : decNat w ≤ w.length := by
  unfold decNat
  exact List.Sublist.length_le (List.takeWhile_sublist (l := w) id)

end BeyondDS

namespace PPSLattice

@[fun_prop] private theorem poly_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩

@[fun_prop] private theorem poly_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩

@[fun_prop] private theorem poly_getD {α : Type} [Coding α] (a : α) :
    Poly (fun x : List α × ℕ => x.1.getD x.2 a) := by
  simpa only [List.getD_eq_getElem?_getD] using Poly.list_getD a

@[fun_prop] private theorem poly_tup : Poly BeyondDS.tup :=
  ⟨BeyondDS.tupPolyProgramPacked.comp BooleanLists.packProgram⟩

@[fun_prop] private theorem poly_untup : Poly BeyondDS.untup :=
  ⟨BooleanLists.unpackProgram.comp BeyondDS.untupPolyProgramPacked⟩

/-- Use the first `n` positions of a clock to write at most `n` copies of a bit. -/
private def boundedReplicate (clock : Str) (n : ℕ) (b : Bool) : Str := (clock.take n).map fun _ => b

private theorem boundedReplicate_of_le (clock : Str) (n : ℕ) (b : Bool) (h : n ≤ clock.length) :
    boundedReplicate clock n b = List.replicate n b := by
  simp [boundedReplicate, List.map_const', Nat.min_eq_left h]

@[fun_prop] private theorem poly_boundedReplicate :
    Poly (fun x : Str × ℕ × Bool => boundedReplicate x.1 x.2.1 x.2.2) := by
  unfold boundedReplicate
  refine Poly.list_map (f := fun (x : Str × ℕ × Bool) (_ : Bool) => x.2.2)
    (as := fun (x : Str × ℕ × Bool) => x.1.take x.2.1) ?_ ?_
  · exact Poly.comp Poly.snd (Poly.comp Poly.snd Poly.fst)
  · exact Poly.comp poly_take (Poly.pair Poly.fst (Poly.comp Poly.fst Poly.snd))

namespace NativeTupleMachines

private def decodePair (w : Str) : Str × Str :=
  ((BeyondDS.untup w).getD 0 [], (BeyondDS.untup w).getD 1 [])

@[fun_prop] private theorem poly_decodePair : Poly decodePair := by
  unfold decodePair
  fun_prop

@[simp] private theorem decodePair_tup (x : Str × Str) : decodePair (BeyondDS.tup [x.1,x.2]) = x := by
  simp [decodePair]

private theorem raw_of_poly {f : Str → Str} (hf : Poly f) : PolyTimeComputable f := by
  obtain ⟨M⟩ := hf
  let P : PolyProgram (id : Str → Str) (id : Str → Str) f :=
    ((BooleanLists.packProgram.comp M).comp BooleanLists.unpackProgram).congr f (fun _ => rfl)
  exact ⟨P.stock⟩

end NativeTupleMachines
end PPSLattice

namespace PPSLattice
namespace UniformCoins

/-- Reindexing a finite uniform sample by an equivalence preserves uniformity. -/
private theorem map_equiv {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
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
private theorem prod {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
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
private theorem map_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  rw [← prod]
  simp [PMF.map, PMF.bind_bind, Function.comp_def, PMF.bind_pure]

/-- Restricting a uniformly sampled Boolean word to its first `a` positions is exactly uniform. -/
private theorem map_prefix (a b : ℕ) :
    (PMF.uniformOfFintype (Fin (a+b) → Bool)).map (fun w (i : Fin a) => w (Fin.castAdd b i)) =
      PMF.uniformOfFintype (Fin a → Bool) := by
  let e₁ : (Fin (a+b) → Bool) ≃ (Fin a ⊕ Fin b → Bool) := Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)
  let e₂ : (Fin a ⊕ Fin b → Bool) ≃ ((Fin a → Bool) × (Fin b → Bool)) := Equiv.sumArrowEquivProdArrow _ _ _
  let e := e₁.trans e₂
  have he : (Prod.fst ∘ e) = (fun w (i : Fin a) => w (Fin.castAdd b i)) := rfl
  rw [← he, ← PMF.map_comp, map_equiv, map_fst]

end UniformCoins
end PPSLattice

namespace PPSLattice
namespace UniformCoins

private theorem map_prefix_of_le {n m : ℕ} (h : n ≤ m) :
    (PMF.uniformOfFintype (Fin m → Bool)).map (fun c (i : Fin n) => c (Fin.castLE h i)) =
      PMF.uniformOfFintype (Fin n → Bool) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact map_prefix n k

private theorem ofFn_take_prefix {n m : ℕ} (h : n ≤ m) (c : Fin m → Bool) :
    (List.ofFn c).take n = List.ofFn (fun i : Fin n => c (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    simp

end UniformCoins

/-- A uniform sampler may reserve a polynomial upper bound on its fair-coin budget, provided
its native program uses only the stated number of coins on each coded input. -/
private theorem PPTSampler.of_native_prefix {ι : Type} (code : ι → Str) (need : ι → ℕ) (law : ι → PMF Str)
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

namespace PPSLattice

/-- A fixed polynomial with natural coefficients is a polynomial-time binary operation. -/
private theorem poly_eval_fixed (p : ℕ[X]) : Poly (fun n : ℕ => p.eval n) := by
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

private theorem natPolynomial_eval_mono (p : ℕ[X]) {n m : ℕ} (h : n ≤ m) :
    p.eval n ≤ p.eval m := by
  simp only [Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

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

private theorem decBin_eq_value (w : Str) : decBin w = Word.value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change Nat.bit b (decBin w) = b.toNat + 2 * Word.value w
    rw [ih, Nat.bit_val, Nat.add_comm]

noncomputable def decBinPolyProgram : PolyProgram (encodeList encodeBool) Nat.bits decBin :=
  BooleanLists.valueProgram.congr _ (fun w => (decBin_eq_value w).symm)

@[fun_prop] theorem poly_decBin : Poly decBin := ⟨decBinPolyProgram⟩

end PPSLattice

namespace PPSLattice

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

end PPSLattice

namespace HILLPowerBounds

/-- Compose a natural-coefficient polynomial bound with a power bound for the input size.
The lower bound on the base absorbs all fixed coefficients into one exponent. -/
theorem uniformPowBound_of_polynomial {ι : Type*}
    (p : Polynomial ℕ) (inputSize outputSize base : ι → ℕ) (d : ℕ)
    (hbase : ∀ a, 2 ≤ base a)
    (hinput : ∀ a, inputSize a ≤ base a ^ d)
    (houtput : ∀ a, outputSize a ≤ p.eval (inputSize a)) :
    ∃ c : ℕ, ∀ a, outputSize a ≤ base a ^ c := by
  classical
  refine ⟨p.eval 1 + d*p.natDegree, ?_⟩
  intro a
  have hcap (i : ℕ) (hi : i ∈ Finset.range (p.natDegree+1)) :
      inputSize a ^ i ≤ base a ^ (d*p.natDegree) := by
    calc
      _ ≤ (base a ^ d)^i := Nat.pow_le_pow_left (hinput a) i
      _ ≤ (base a ^ d)^p.natDegree :=
        Nat.pow_le_pow_right (Nat.pow_pos ((by decide : 0 < 2).trans_le (hbase a)))
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      _ = _ := (pow_mul (base a) d p.natDegree).symm
  have hsum : (∑ i ∈ Finset.range (p.natDegree+1), p.coeff i) = p.eval 1 := by
    rw [Polynomial.eval_eq_sum_range]
    simp
  have hcoeff : p.eval 1 ≤ base a ^ p.eval 1 :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hbase a) _)
  calc
    outputSize a ≤ p.eval (inputSize a) := houtput a
    _ = ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * inputSize a ^ i :=
      Polynomial.eval_eq_sum_range _
    _ ≤ ∑ i ∈ Finset.range (p.natDegree+1), p.coeff i * base a ^ (d*p.natDegree) :=
      Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hcap i hi)
    _ = p.eval 1 * base a ^ (d*p.natDegree) := by rw [←Finset.sum_mul,hsum]
    _ ≤ base a ^ p.eval 1 * base a ^ (d*p.natDegree) := Nat.mul_le_mul_right _ hcoeff
    _ = _ := (pow_add _ _ _).symm

end HILLPowerBounds

namespace PPSLattice.GarbRows
abbrev Label (n : ℕ) := Fin n → Bool
private def splitWord (a b : ℕ) :
    Label (a+b) ≃ Label a × Label b :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem uniformDist_bind_append (a b : ℕ) :
    ((AvgPHETH.uniformDist a).bind fun x => (AvgPHETH.uniformDist b).map (x ++ ·)) =
      AvgPHETH.uniformDist (a+b) := by
  let q := fun p : Label a × Label b => List.ofFn p.1 ++ List.ofFn p.2
  have he (w : Label (a+b)) : List.ofFn w = q (splitWord a b w) := List.ofFn_add
  simp only [AvgPHETH.uniformDist]
  conv_rhs => arg 1; ext w; rw [he]
  change _ = (PMF.uniformOfFintype (Label (a+b))).map (q ∘ splitWord a b)
  rw [← PMF.map_comp, UniformCoins.map_equiv, ← UniformCoins.prod, PMF.map_bind]
  simp [q, PMF.map, PMF.bind_bind]

theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ x ∈ p.support, f x = g x) : p.bind f = p.bind g := by
  classical
  ext b
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [PMF.mem_support_iff] at ha
    simp [ha]

theorem uniform_length (n : ℕ) (w : Str) (h : w ∈ (AvgPHETH.uniformDist n).support) :
    w.length = n := by
  obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp

end PPSLattice.GarbRows

set_option maxHeartbeats 7500000
open PPSLattice QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Polynomial

namespace PPSLattice.HILLBridge

/-- A fixed-reserve machine guesses the intended number of coins from a binary prefix.
The guess itself is not given to the simulated adversary. -/
def guessedCoins (B : ℕ) (r : Str) : Str :=
  ((r.drop B.size).take B).take (decBin (r.take B.size))

@[fun_prop] theorem poly_natSize : Poly Nat.size := by
  have hb : Poly Nat.bits := ⟨PolyProgram.natAsList⟩
  have h : Poly (fun n : ℕ => n.bits.length) := Poly.comp Poly.list_length hb
  simpa only [Nat.size_eq_bits_len] using h

@[fun_prop] theorem poly_guessedCoins : Poly (fun p : ℕ × Str => guessedCoins p.1 p.2) := by
  unfold guessedCoins
  have hs : Poly (fun p : ℕ × Str => p.1.size) := Poly.comp poly_natSize Poly.fst
  have hg := Poly.comp poly_decBin (Poly.comp poly_take (Poly.pair Poly.snd hs))
  have hbody : Poly (fun p : ℕ × Str => (p.2.drop p.1.size).take p.1) :=
    Poly.comp poly_take (Poly.pair (Poly.comp poly_drop (Poly.pair Poly.snd hs)) Poly.fst)
  exact Poly.comp poly_take (Poly.pair hbody hg)

theorem guessedCoins_prefix (B : ℕ) (r : Str) :
    guessedCoins B (r.take (B.size+B)) = guessedCoins B r := by
  simp [guessedCoins,List.take_take,List.drop_take]

theorem two_pow_size_le (B : ℕ) : 2^B.size ≤ 2*(B+1) := by
  cases h : B.size with
  | zero => omega
  | succ k =>
    have hk : k < B.size := by rw [h]; omega
    have hb := Nat.lt_size.mp hk
    rw [pow_succ]
    omega

theorem size_le_budget (B : ℕ) : B.size ≤ B := Nat.size_le.mpr Nat.lt_two_pow_self

/-- Keeping the prefix of a uniformly random word gives the uniform law of the shorter
length, including an empty prefix. -/
theorem uniformDist_take {B k : ℕ} (h : k ≤ B) :
    (AvgPHETH.uniformDist B).map (List.take k) = AvgPHETH.uniformDist k := by
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  have hf : List.take k ∘ (List.ofFn : (Fin B → Bool) → Str) =
      List.ofFn ∘ (fun (r : Fin B → Bool) (i : Fin k) => r (Fin.castLE h i)) := by
    funext r
    exact UniformCoins.ofFn_take_prefix h r
  rw [hf,← PMF.map_comp,UniformCoins.map_prefix_of_le h]

private theorem fixedBits_to_ofFn (w k : ℕ) :
    AvoidPlast.fixedBits w k = List.ofFn (fun i : Fin w => k.testBit i.val) := by
  apply List.ext_getElem
  · simp [AvoidPlast.fixedBits]
  · intro i hi hj
    simp [AvoidPlast.fixedBits]

theorem mass_fixedBits_ge (w k : ℕ) :
    ((2^w : ℕ) : ENNReal)⁻¹ ≤ (AvgPHETH.uniformDist w) (AvoidPlast.fixedBits w k) := by
  classical
  let f : (Fin w → Bool) → Str := List.ofFn
  let z : Fin w → Bool := fun i => k.testBit i.val
  rw [fixedBits_to_ofFn]
  change _ ≤ ((PMF.uniformOfFintype (Fin w → Bool)).map f) (f z)
  rw [PMF.map_apply]
  refine le_trans ?_ (ENNReal.le_tsum z)
  simp [PMF.uniformOfFintype_apply]

/-- A polynomial-size range of guessed coin counts costs only a polynomial factor in
success probability. This is independent of whether the original count is efficiently
computable, and uses the nonnegativity of a success probability. -/
theorem guess_success_bound (B k : ℕ) (hk : k ≤ B) (K : Str → PMF Bool) :
    let fixed := (AvgPHETH.uniformDist k).bind K
    let guessed := (AvgPHETH.uniformDist (B.size+B)).bind (fun r => K (guessedCoins B r))
    (fixed true).toReal ≤ (2*(B+1) : ℝ)*(guessed true).toReal := by
  let fixed := (AvgPHETH.uniformDist k).bind K
  let G := fun guess =>
    (AvgPHETH.uniformDist B).bind (fun coins => K (coins.take (decBin guess)))
  let guessed := (AvgPHETH.uniformDist B.size).bind G
  have hguess : ((AvgPHETH.uniformDist (B.size+B)).bind (fun r => K (guessedCoins B r))) = guessed := by
    rw [← GarbRows.uniformDist_bind_append B.size B,PMF.bind_bind]
    apply GarbRows.bind_congr_support
    intro a ha
    rw [PMF.bind_map]
    apply GarbRows.bind_congr_support
    intro b hb
    have hal := GarbRows.uniform_length B.size a ha
    have hbl := GarbRows.uniform_length B b hb
    have hAt : (a++b).take B.size = a := hal ▸ List.take_left
    have hAd : (a++b).drop B.size = b := hal ▸ List.drop_left
    simp [Function.comp_apply,guessedCoins,hAt,hAd,List.take_of_length_le hbl.le]
  let code := AvoidPlast.fixedBits B.size k
  have hbin : decBin code = k :=
    decBin_fixedBits_of_lt _ _ (hk.trans_lt (Nat.lt_size_self B))
  have hG : G code = fixed := by
    unfold G fixed
    rw [hbin]
    change (AvgPHETH.uniformDist B).bind (K ∘ List.take k) = _
    rw [← PMF.bind_map, uniformDist_take hk]
  have hmass : (((2^B.size : ℕ) : ENNReal)⁻¹)*(fixed true) ≤ guessed true := by
    have hle := mass_fixedBits_ge B.size k
    change (((2^B.size : ℕ) : ENNReal)⁻¹)*(fixed true) ≤ ((AvgPHETH.uniformDist B.size).bind G) true
    rw [PMF.bind_apply]
    calc
      _ ≤ (AvgPHETH.uniformDist B.size) code * (G code) true := by rw [hG]; exact mul_le_mul' hle le_rfl
      _ ≤ _ := ENNReal.le_tsum code
  have hr := ENNReal.toReal_mono (PMF.apply_ne_top guessed true) hmass
  have hpow : 0 < ((2^B.size : ℕ) : ℝ) := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hr
  have ht : (fixed true).toReal ≤ ((2^B.size : ℕ) : ℝ)*(guessed true).toReal := by
    rw [← div_eq_inv_mul] at hr
    simpa only [mul_comm] using (div_le_iff₀ hpow).mp hr
  change (fixed true).toReal ≤ _
  rw [hguess]
  exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast two_pow_size_le B) ENNReal.toReal_nonneg)

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

/-- Rewrite the HILL finite counting law as the mission's PMF success event. -/
theorem uniformProb_image {α β : Type} [Fintype α] [Nonempty α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (P : β → Prop) [DecidablePred P] :
    HILL.PRG.uniformProb (Finset.univ.image f) P =
      (((PMF.uniformOfFintype α).map (fun r => decide (P (f r)))) true).toReal := by
  classical
  unfold HILL.PRG.uniformProb
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hf,Finset.card_univ,
    PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · calc
      _ = ∑ a : α, if P (f a) then ((Fintype.card α : ℝ)⁻¹) else 0 := by
        rw [← Finset.sum_filter,Finset.sum_const]
        simp [div_eq_mul_inv]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a ha
        by_cases hp : P (f a) <;> simp [hp,PMF.uniformOfFintype_apply,ENNReal.toReal_inv]
  · intro r hr
    split
    · exact PMF.apply_ne_top _ _
    · simp

theorem uniformProb_cube_prod (n m : ℕ) (P : Str × Str → Prop) [DecidablePred P] :
    HILL.PRG.uniformProb (Levin2003.cube n ×ˢ Levin2003.cube m) P =
      (((AvgPHETH.uniformDist n).bind fun x =>
        (AvgPHETH.uniformDist m).map fun r => decide (P (x,r))) true).toReal := by
  classical
  let f := fun p : (Fin n → Bool) × (Fin m → Bool) => (List.ofFn p.1, List.ofFn p.2)
  have hf : Function.Injective f := by
    intro x y he
    exact Prod.ext (List.ofFn_injective (congrArg Prod.fst he)) (List.ofFn_injective (congrArg Prod.snd he))
  have hg : (Finset.univ.image f) = Levin2003.cube n ×ˢ Levin2003.cube m := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, Levin2003.cube]
    constructor
    · rintro ⟨⟨x,r⟩,rfl⟩
      exact ⟨⟨x,rfl⟩,⟨r,rfl⟩⟩
    · rintro ⟨⟨x,hx⟩,⟨r,hr⟩⟩
      exact ⟨(x,r),Prod.ext hx hr⟩
  rw [← hg,uniformProb_image f hf P]
  unfold AvgPHETH.uniformDist
  rw [← UniformCoins.prod,PMF.map_bind, PMF.bind_map]
  simp [PMF.map_comp,Function.comp_def,f]

/-- The specific HILL inverter probability in a uniform bit-word PMF form. -/
theorem invSucc_as_pmf (E : HILL.PRG.FunEns) (A : HILL.PRG.Adv) (n : ℕ) :
    HILL.PRG.invSucc E A n =
      (((AvgPHETH.uniformDist (E.t n)).bind fun x =>
        (AvgPHETH.uniformDist (A.coins n)).map fun r =>
          let out := A.run (HILL.PRG.enc n (E.f 0 n x ++ r))
          decide (out ∈ Levin2003.cube (E.t n) ∧ E.f 0 n out = E.f 0 n x)) true).toReal := by
  unfold HILL.PRG.invSucc
  exact uniformProb_cube_prod _ _ _

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

private theorem decide_eq_mass {α : Type} [DecidableEq α] (p : PMF α) (y : α) :
    (p.map (fun z => decide (z=y))) true = p y := by
  rw [PMF.map_apply,tsum_eq_single y]
  · simp
  · intro a ha
    simp [ha]

/-- Convert a HILL generator's probability weight at one output word to PMF mass. -/
theorem lawOn_cube_mass (n : ℕ) (g : Str → Str) (y : Str) :
    HILL.PRG.lawOn (Levin2003.cube n) g y = (((AvgPHETH.uniformDist n).map g) y).toReal := by
  have h := uniformProb_image (List.ofFn : (Fin n → Bool) → Str) List.ofFn_injective
    (fun x => g x = y)
  unfold HILL.PRG.lawOn
  change HILL.PRG.uniformProb (Levin2003.cube n) (fun x => g x = y) = _
  rw [Levin2003.cube, h]
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  change (((PMF.uniformOfFintype (Fin n → Bool)).map
    ((fun z : Str => decide (z=y)) ∘ (g ∘ List.ofFn))) true).toReal =
      (((PMF.uniformOfFintype (Fin n → Bool)).map (g ∘ List.ofFn)) y).toReal
  rw [← PMF.map_comp,decide_eq_mass]

noncomputable def acceptLaw (A : HILL.PRG.Adv) (n : ℕ) (a : ℕ → ℕ) (y : Str) : PMF Bool :=
  (AvgPHETH.uniformDist (A.coins n)).map (fun r =>
    decide (A.run (HILL.PRG.encAdvice n (a n) (y++r)) = [true]))

theorem acceptProb_as_pmf (A : HILL.PRG.Adv) (n : ℕ) (a : ℕ → ℕ) (y : Str) :
    HILL.PRG.acceptProb A n a y = ((acceptLaw A n a y) true).toReal := by
  unfold HILL.PRG.acceptProb acceptLaw AvgPHETH.uniformDist
  rw [PMF.map_comp]
  exact uniformProb_image _ List.ofFn_injective _

private theorem bind_sum_support {α : Type} (s : Finset α) (p : PMF α) (q : α → PMF Bool)
    (h : ∀ a ∈ p.support, a ∈ s) :
    ((p.bind q) true).toReal =
      ∑ a ∈ s, (p a).toReal * (q a true).toReal := by
  classical
  rw [PMF.bind_apply,tsum_eq_sum (s := s)]
  · rw [ENNReal.toReal_sum]
    · simp only [ENNReal.toReal_mul]
    · intro a ha
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  · intro a ha
    have hno : a ∉ p.support := fun ha' => ha (h a ha')
    simp [PMF.mem_support_iff] at hno
    simp [hno]

private theorem cube_uniform_support (n : ℕ) (w : Str) (h : w ∈ (AvgPHETH.uniformDist n).support) :
    w ∈ Levin2003.cube n := by
  obtain ⟨u,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩

/-- Evaluate the exact HILL advantage as a difference of the corresponding two PMF
experiments. The length hypothesis selects the common finite output space. -/
theorem advantage_as_pmf (A : HILL.PRG.Adv) (a : ℕ → ℕ) (G : HILL.PRG.FunEns) (n : ℕ)
    (hG : ∀ x ∈ Levin2003.cube (G.t n), (G.f (a n) n x).length = G.ℓ n) :
    HILL.PRG.advantage A n a (G.ℓ n) (G.law a n)
      (HILL.PRG.uniformBits (G.ℓ n)) =
      |(((AvgPHETH.uniformDist (G.t n)).bind fun x => acceptLaw A n a (G.f (a n) n x)) true).toReal -
       (((AvgPHETH.uniformDist (G.ℓ n)).bind (acceptLaw A n a)) true).toReal| := by
  let P := (AvgPHETH.uniformDist (G.t n)).map (G.f (a n) n)
  let Q := AvgPHETH.uniformDist (G.ℓ n)
  let s := Levin2003.cube (G.ℓ n)
  have hp (y : Str) (hy : y ∈ P.support) : y ∈ s := by
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    have hl := hG x (cube_uniform_support _ _ hx)
    let y := G.f (a n) n x
    have h : y.length = G.ℓ n := hl
    have hs : List.ofFn (fun i : Fin y.length => y[i.val]) = y := List.ofFn_getElem
    have hh : y ∈ Levin2003.cube y.length :=
      Finset.mem_image.mpr ⟨fun i : Fin y.length => y[i.val],Finset.mem_univ _,hs⟩
    simpa only [h] using hh
  have hq (y : Str) (hy : y ∈ Q.support) : y ∈ s := cube_uniform_support _ _ hy
  have hP := bind_sum_support s P (acceptLaw A n a) hp
  have hQ := bind_sum_support s Q (acceptLaw A n a) hq
  unfold P at hP
  rw [PMF.bind_map] at hP
  simp only [Function.comp_def] at hP
  rw [hP,hQ,← Finset.sum_sub_distrib]
  unfold HILL.PRG.advantage
  congr 1
  apply Finset.sum_congr rfl
  intro y hy
  have h := lawOn_cube_mass (G.t n) (G.f (a n) n) y
  have hu := lawOn_cube_mass (G.ℓ n) id y
  rw [PMF.map_id] at hu
  simp only [HILL.PRG.FunEns.law,HILL.PRG.uniformBits,HILL.PRG.advantage,
    h,hu,acceptProb_as_pmf,sub_mul, P,Q]

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

open HILL.PRG

def lengthClock (k : ℕ → ℕ) (x : Str) : Str := List.replicate (k x.length) true

private def cutMachine (T L run : Str → Str) (w : Str) : Str :=
  let n := BeyondDS.decNat w
  let unary := w.take n
  let needed := (T unary).length+1
  let message := w.drop (n+2)
  let selected := message.take needed
  let coins := message.drop (L unary).length
  run (unary ++ [false,false] ++ (selected++coins))

private theorem poly_cutMachine (T L M : Str → Str) (ht : Poly T) (hl : Poly L)
    (hm : Poly M) : Poly (cutMachine T L M) := by
  unfold cutMachine
  dsimp only
  let n := BeyondDS.decNat
  let unary (w : Str) := w.take (n w)
  let src (w : Str) := w.drop (n w+2)
  have hn : Poly n := BeyondDS.poly_decNat
  have hu : Poly unary := Poly.comp poly_take (Poly.pair Poly.identity hn)
  have hplus (c : ℕ) : Poly (fun w : Str => n w+c) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1+p.2) Poly.nat_add
      (Poly.pair hn (OAI.MetricKMedian.Binary.Automatic.Poly.const c))
  have hs : Poly src := Poly.comp poly_drop (Poly.pair Poly.identity (hplus 2))
  have htu := Poly.comp Poly.list_length (Poly.comp ht hu)
  have hlu := Poly.comp Poly.list_length (Poly.comp hl hu)
  have hneed : Poly (fun w : Str => (T (unary w)).length+1) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1+p.2) Poly.nat_add
      (Poly.pair htu (OAI.MetricKMedian.Binary.Automatic.Poly.const 1))
  have hp := Poly.comp poly_take (Poly.pair hs hneed)
  have hr := Poly.comp poly_drop (Poly.pair hs hlu)
  have hhead := Poly.comp Poly.list_append (Poly.pair hu
    (OAI.MetricKMedian.Binary.Automatic.Poly.const [false,false]))
  exact Poly.comp hm (Poly.comp Poly.list_append (Poly.pair hhead
    (Poly.comp Poly.list_append (Poly.pair hp hr))))

private theorem cutMachine_enc (t l : ℕ → ℕ) (A : Adv) (n : ℕ)
    (word coins : Str) (hw : word.length = l n) (hlt : t n+1 ≤ l n) :
    cutMachine (lengthClock t) (lengthClock l) A.run (encAdvice n 0 (word++coins)) =
      A.run (encAdvice n 0 (word.take (t n+1)++coins)) := by
  let u : Str := List.replicate n true
  have hu : u.length = n := by simp [u]
  have henc (w : Str) : encAdvice n 0 w = u ++ [false,false] ++ w := by
    simp [encAdvice,HILL.PRG.enc,u,List.append_assoc]
  have hlead (m : ℕ) (tail : Str) :
      BeyondDS.decNat (List.replicate m true ++ false::tail) = m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ,List.cons_append,BeyondDS.decNat] at ih ⊢
      exact congrArg (·+1) ih
  have hdec : BeyondDS.decNat (u ++ [false,false] ++ (word++coins)) = n := by
    rw [List.append_assoc]
    exact hlead n (false::(word++coins))
  have htake : (u ++ [false,false] ++ (word++coins)).take n = u := by
    rw [List.append_assoc]
    exact hu ▸ List.take_left
  have hdrop : (u ++ [false,false] ++ (word++coins)).drop (n+2) = word++coins := by
    have hh : (u ++ [false,false]).length = n+2 := by simp [hu]
    exact hh ▸ List.drop_left
  rw [henc,henc]
  unfold cutMachine
  rw [hdec]
  dsimp only
  rw [htake,hdrop]
  simp only [lengthClock,List.length_replicate,hu]
  rw [← hw,List.drop_left]
  have hp : (word++coins).take (t n+1) = word.take (t n+1) := by
    simp [List.take_append,Nat.sub_eq_zero_of_le (hlt.trans_eq hw.symm)]
  rw [hp]

private noncomputable def liftCut (t l : ℕ → ℕ)
    (ht : PTimeParam t) (hl : PTimeParam l) (A : Adv) : Adv where
  run := cutMachine (lengthClock t) (lengthClock l) A.run
  polyTime := NativeTupleMachines.raw_of_poly (poly_cutMachine _ _ _
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable ht.2)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hl.2)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable A.polyTime))
  coins := A.coins
  coinsPoly := A.coinsPoly

private theorem liftCut_accept (t l : ℕ → ℕ) (ht : PTimeParam t) (hl : PTimeParam l)
    (A : Adv) (n : ℕ) (word : Str) (hw : word.length = l n) (hle : t n+1 ≤ l n) :
    acceptLaw (liftCut t l ht hl A) n (fun _ => 0) word =
      acceptLaw A n (fun _ => 0) (word.take (t n+1)) := by
  unfold acceptLaw liftCut
  simp_rw [cutMachine_enc t l A n word _ hw hle]

/-- A HILL generator's first t(n)+1 output bits are pseudorandom under the same ensemble
parameter and adversary model. This does not yet normalize t(n) to the parameter n. -/
theorem secure_prefix_of_prg (G : FunEns) (hG : IsPRG G (fun _ => 0)) :
    ∀ A : Adv, Negligible fun n =>
      |(((AvgPHETH.uniformDist (G.t n)).bind fun x =>
        acceptLaw A n (fun _ => 0) ((G.f 0 n x).take (G.t n+1))) true).toReal -
       (((AvgPHETH.uniformDist (G.t n+1)).bind (acceptLaw A n (fun _ => 0))) true).toReal| := by
  intro A k
  let D := liftCut G.t G.ℓ hG.1.1 hG.1.2.1 A
  obtain ⟨N,hN⟩ := hG.2.2 D k
  refine ⟨max N 1,?_⟩
  intro n hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hpos : 1 ≤ n := (le_max_right _ _).trans hn
  have hout (x : Str) (hx : x ∈ Levin2003.cube (G.t n)) :
      (G.f 0 n x).length = G.ℓ n := by
    obtain ⟨M,hM,he⟩ := hG.1.2.2.2
    exact (he n x hx).2
  have hwidth : G.t n+1 ≤ G.ℓ n := hG.2.1 n hpos
  have he := hN n hnN
  dsimp only at he ⊢
  rw [advantage_as_pmf D (fun _ => 0) G n hout] at he
  have hReal :
      (AvgPHETH.uniformDist (G.t n)).bind (fun x => acceptLaw D n (fun _ => 0) (G.f 0 n x)) =
      (AvgPHETH.uniformDist (G.t n)).bind (fun x =>
        acceptLaw A n (fun _ => 0) ((G.f 0 n x).take (G.t n+1))) := by
    apply GarbRows.bind_congr_support
    intro x hx
    have hx' : x ∈ Levin2003.cube (G.t n) := by
      obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
    exact liftCut_accept G.t G.ℓ hG.1.1 hG.1.2.1 A n _ (hout x hx') hwidth
  have hIdeal :
      (AvgPHETH.uniformDist (G.ℓ n)).bind (acceptLaw D n (fun _ => 0)) =
      (AvgPHETH.uniformDist (G.t n+1)).bind (acceptLaw A n (fun _ => 0)) := by
    rw [← uniformDist_take hwidth,PMF.bind_map]
    apply GarbRows.bind_congr_support
    intro y hy
    exact liftCut_accept G.t G.ℓ hG.1.1 hG.1.2.1 A n y (GarbRows.uniform_length _ _ hy) hwidth
  rw [hReal,hIdeal] at he
  exact he

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

open HILL.PRG

private theorem ptimeParam_succ (t : ℕ → ℕ) (h : PTimeParam t) :
    PTimeParam (fun n => t n+1) := by
  obtain ⟨⟨c,hc,hb⟩,hT⟩ := h
  refine ⟨⟨c+1,by omega,?_⟩,?_⟩
  · intro n hn
    have hRn : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hC : (1 : ℝ) ≤ (c+1 : ℕ) := by exact_mod_cast (show 1 ≤ c+1 by omega)
    have hpow : (1 : ℝ) ≤ (n : ℝ)^c := one_le_pow₀ hRn
    have hpow' : (1 : ℝ) ≤ (n : ℝ)^(c+1) := one_le_pow₀ hRn
    have hdom : (1 : ℝ) ≤ ((c+1 : ℕ) : ℝ)*(n : ℝ)^(c+1) := one_le_mul_of_one_le_of_one_le hC hpow'
    have hup := (hb n hn).2
    simp only [Nat.cast_add, Nat.cast_one] at hup ⊢
    constructor
    · have hs : 1 / (((c+1 : ℕ) : ℝ)*(n : ℝ)^(c+1)) ≤ 1 :=
        (div_le_one (by positivity)).mpr hdom
      rw [Nat.cast_add,Nat.cast_one] at hs
      have htn : (0 : ℝ) ≤ t n := by positivity
      exact hs.trans (by linarith)
    · calc
        _ ≤ (c : ℝ)*(n : ℝ)^c+1 := by linarith
        _ ≤ ((c : ℝ)+1)*(n : ℝ)^c := by linarith
        _ ≤ ((c : ℝ)+1)*(n : ℝ)^(c+1) := by
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hRn (by omega)) (by positivity)
  · let old := lengthClock t
    have hp : Poly old := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hT
    have hcons : Poly (fun w : Str => true :: old w) :=
      Poly.comp (f := fun p : Bool × Str => p.1::p.2) Poly.list_cons
        (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const true) hp)
    exact NativeTupleMachines.raw_of_poly (by simpa [old,lengthClock,List.replicate_succ] using hcons)

/-- Normalize any stretching HILL ensemble to a publicly computable one-bit stretch
at the same parameter. The width at zero is filled with a fixed output. -/
def stretchOne (G : FunEns) : FunEns where
  t := G.t
  ℓ n := G.t n+1
  f _ n x := if n = 0 then List.replicate (G.t n+1) false else (G.f 0 n x).take (G.t n+1)

private def shortenMachine (T M : Str → Str) (w : Str) : Str :=
  let n := BeyondDS.decNat w
  let sizeWord := T (w.take n)
  if n = 0 then false :: sizeWord.map (fun _ => false) else (M w).take (sizeWord.length+1)

private theorem poly_shortenMachine (T M : Str → Str) (hT : Poly T) (hM : Poly M) :
    Poly (shortenMachine T M) := by
  unfold shortenMachine
  dsimp only
  have hn := BeyondDS.poly_decNat
  have ht := Poly.comp hT (Poly.comp poly_take (Poly.pair Poly.identity hn))
  have hlen := Poly.comp Poly.list_length ht
  have hb : Poly (fun w : Str => (T (w.take (BeyondDS.decNat w))).map (fun _ => false)) :=
    Poly.list_map (f := fun (_ : Str) (_ : Bool) => false)
      (OAI.MetricKMedian.Binary.Automatic.Poly.const false) ht
  have hz : Poly (fun w : Str => false :: (T (w.take (BeyondDS.decNat w))).map (fun _ => false)) :=
    Poly.comp (f := fun p : Bool × Str => p.1::p.2) Poly.list_cons
      (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const false) hb)
  have hp := Poly.comp (f := fun p : ℕ × ℕ => p.1+p.2) Poly.nat_add
    (Poly.pair hlen (OAI.MetricKMedian.Binary.Automatic.Poly.const 1))
  exact Poly.ite_prop (p := fun w => BeyondDS.decNat w = 0)
    (Poly.comp (f := fun p : ℕ × ℕ => decide (p.1=p.2)) Poly.nat_eq
      (Poly.pair hn (OAI.MetricKMedian.Binary.Automatic.Poly.const 0)))
    hz (Poly.comp poly_take (Poly.pair hM hp))

private theorem decNat_encAdvice (n : ℕ) (x : Str) :
    BeyondDS.decNat (encAdvice n 0 x) = n := by
  unfold encAdvice HILL.PRG.enc
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,BeyondDS.decNat]
    exact congrArg (·+1) ih

private theorem take_encAdvice_length (n : ℕ) (x : Str) :
    ((encAdvice n 0 x).take n).length = n := by
  unfold encAdvice HILL.PRG.enc
  simp

private theorem stretchOne_ptime (G : FunEns) (h : IsPRG G (fun _ => 0)) :
    (stretchOne G).PTime (fun _ => 0) := by
  obtain ⟨ht,hℓ,hA,M,hM,he⟩ := h.1
  let T := lengthClock G.t
  have hT : Poly T := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable ht.2
  have hMp : Poly M := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM
  refine ⟨ht,ptimeParam_succ _ ht,hA,shortenMachine T M,
    NativeTupleMachines.raw_of_poly (poly_shortenMachine T M hT hMp),?_⟩
  intro n x hx
  have hd := decNat_encAdvice n x
  have hl := take_encAdvice_length n x
  obtain ⟨hm,hmLen⟩ := he n x hx
  unfold shortenMachine stretchOne
  dsimp only
  rw [hd,hm]
  have hT' : T ((encAdvice n 0 x).take n) = List.replicate (G.t n) true := by
    simp [T,lengthClock,hl]
  rw [hT']
  by_cases h0 : n = 0
  · simp [h0,List.map_replicate,List.replicate_succ]
  · have hi := h.2.1 n (by omega : 1 ≤ n)
    simp [h0, List.length_take, hmLen, Nat.min_eq_left hi]

theorem stretchOne_isPRG (G : FunEns) (hG : IsPRG G (fun _ => 0)) :
    IsPRG (stretchOne G) (fun _ => 0) := by
  have hp := stretchOne_ptime G hG
  refine ⟨hp, (fun n _ => Nat.lt_succ_self (G.t n)), ?_⟩
  intro A k
  obtain ⟨N,hN⟩ := secure_prefix_of_prg G hG A k
  refine ⟨max N 1,?_⟩
  intro n hn
  have hnN := (le_max_left N 1).trans hn
  have hp' : 1 ≤ n := (le_max_right N 1).trans hn
  have h0 : n ≠ 0 := by omega
  have hLen (x : Str) (hx : x ∈ Levin2003.cube ((stretchOne G).t n)) :
      ((stretchOne G).f 0 n x).length = (stretchOne G).ℓ n := by
    obtain ⟨M,hM,h⟩ := hp.2.2.2
    exact (h n x hx).2
  dsimp only
  rw [advantage_as_pmf A (fun _ => 0) (stretchOne G) n hLen]
  simpa [stretchOne,h0] using hN n hnN

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

/-- Iterate a one-bit generator. The retained seed goes first and the emitted bits follow
in reverse chronological order. -/
def iterateStretch (g : Str → Str) (seedWidth : ℕ) : ℕ → Str → Str
  | 0,s => s
  | k+1,s =>
    let y := g s
    iterateStretch g seedWidth k (y.take seedWidth) ++ y.drop seedWidth

/-- After the first j generator calls are replaced, their bits are independent uniform
suffix bits and the remaining calls start at a fresh uniform seed. -/
noncomputable def stretchHybrid (g : Str → Str) (seedWidth calls j : ℕ) : PMF Str :=
  (AvgPHETH.uniformDist seedWidth).bind fun s =>
    (AvgPHETH.uniformDist j).map (fun r => iterateStretch g seedWidth (calls-j) s ++ r)

/-- Embed a single generator challenge after j replaced calls. -/
noncomputable def stretchAdjacent (g : Str → Str) (seedWidth calls j : ℕ) (challenge : PMF Str) : PMF Str :=
  challenge.bind fun y =>
    (AvgPHETH.uniformDist j).map fun r =>
      iterateStretch g seedWidth (calls-(j+1)) (y.take seedWidth) ++ y.drop seedWidth ++ r

private theorem uniform_zero : AvgPHETH.uniformDist 0 = PMF.pure [] := by
  change (PMF.uniformOfFintype (Fin 0 → Bool)).map (Function.const _ []) = _
  exact PMF.map_const _ _

theorem stretchHybrid_start (g : Str → Str) (seedWidth calls : ℕ) :
    stretchHybrid g seedWidth calls 0 =
      (AvgPHETH.uniformDist seedWidth).map (iterateStretch g seedWidth calls) := by
  unfold stretchHybrid
  simp [uniform_zero,PMF.map,Function.comp_def]

theorem stretchHybrid_end (g : Str → Str) (seedWidth calls : ℕ) :
    stretchHybrid g seedWidth calls calls = AvgPHETH.uniformDist (seedWidth+calls) := by
  simpa [stretchHybrid,iterateStretch, Nat.sub_self] using
    GarbRows.uniformDist_bind_append seedWidth calls

theorem stretchAdjacent_real (g : Str → Str) (seedWidth calls j : ℕ) (h : j < calls) :
    stretchAdjacent g seedWidth calls j ((AvgPHETH.uniformDist seedWidth).map g) =
      stretchHybrid g seedWidth calls j := by
  rw [stretchAdjacent,PMF.bind_map]
  unfold stretchHybrid
  rw [show calls-j = calls-(j+1)+1 by omega]
  rfl

theorem stretchAdjacent_ideal (g : Str → Str) (seedWidth calls j : ℕ) :
    stretchAdjacent g seedWidth calls j (AvgPHETH.uniformDist (seedWidth+1)) =
      stretchHybrid g seedWidth calls (j+1) := by
  rw [stretchAdjacent,← GarbRows.uniformDist_bind_append seedWidth 1,PMF.bind_bind]
  unfold stretchHybrid
  apply GarbRows.bind_congr_support
  intro s hs
  have hlen := GarbRows.uniform_length seedWidth s hs
  rw [PMF.bind_map]
  have hb (r : Str) : (s++r).take seedWidth = s := hlen ▸ List.take_left
  have hd (r : Str) : (s++r).drop seedWidth = r := hlen ▸ List.drop_left
  simp only [Function.comp_def,hb,hd,List.append_assoc]
  let p := iterateStretch g seedWidth (calls-(j+1)) s
  change ((AvgPHETH.uniformDist 1).bind fun b => (AvgPHETH.uniformDist j).map
    (fun r => p ++ (b++r))) = (AvgPHETH.uniformDist (j+1)).map (p ++ ·)
  rw [show j+1 = 1+j by omega]
  rw [← GarbRows.uniformDist_bind_append 1 j,PMF.map_bind]
  simp [PMF.map_comp,Function.comp_def]

/-- Each adjacent stretch hybrid is therefore an exact image of either the short
generator law or its uniform counterpart, even for a nonregular generator. -/
theorem stretch_hybrid_adjacent (g : Str → Str) (seedWidth calls j : ℕ) (h : j < calls) :
    stretchAdjacent g seedWidth calls j ((AvgPHETH.uniformDist seedWidth).map g) =
      stretchHybrid g seedWidth calls j ∧
    stretchAdjacent g seedWidth calls j (AvgPHETH.uniformDist (seedWidth+1)) =
      stretchHybrid g seedWidth calls (j+1) :=
  ⟨stretchAdjacent_real g seedWidth calls j h,stretchAdjacent_ideal g seedWidth calls j⟩

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

open HILL.PRG

abbrev LoopState := Str × Str × Str

def growStep (M : Str → Str) (st : LoopState) : LoopState :=
  let y := M (st.1++st.2.1)
  let k := st.2.1.length
  (st.1,y.take k,y.getD k false :: st.2.2)

private theorem poly_growStep (M : Str → Str) (hM : Poly M) : Poly (growStep M) := by
  unfold growStep
  dsimp only
  have hargs : Poly (fun st : LoopState => st.1++st.2.1) := by fun_prop
  have hy := Poly.comp hM hargs
  have hk : Poly (fun st : LoopState => st.2.1.length) := by fun_prop
  have hseed := Poly.comp poly_take (Poly.pair hy hk)
  have hbit := Poly.comp (poly_getD false) (Poly.pair hy hk)
  have hsuffix : Poly (fun st : LoopState => (M (st.1++st.2.1)).getD st.2.1.length false :: st.2.2) :=
    Poly.comp (f := fun p : Bool × Str => p.1::p.2) Poly.list_cons
      (Poly.pair hbit (by fun_prop))
  exact Poly.pair Poly.fst (Poly.pair hseed hsuffix)

def growWord (M : Str → Str) (ticks : Str) (header seed : Str) : Str :=
  let endState := ticks.foldl (fun st _ => growStep M st) (header,seed,[])
  endState.2.1 ++ endState.2.2

private theorem loopState_code_len (s : LoopState) :
    (OAI.MetricKMedian.Binary.Automatic.enc s).length =
      6*s.1.length+6*s.2.1.length+3*s.2.2.length+2 := by
  change (encodePair (encodeList encodeBool)
      (encodePair (encodeList encodeBool) (encodeList encodeBool)) s).length = _
  rw [encodePair_length, encodePair_length, BooleanLists.length, BooleanLists.length, BooleanLists.length]
  omega

theorem poly_growWord (M : Str → Str) (hM : Poly M) :
    Poly (fun p : Str × Str × Str => growWord M p.1 p.2.1 p.2.2) := by
  let step : PolyProgram (encodePair enc enc) enc (fun p : LoopState × Bool => growStep M p.1) :=
    (Poly.comp (poly_growStep M hM) Poly.fst).program
  have hb : ∀ s : LoopState, ∀ b : Bool,
      (enc (growStep M s)).length ≤ (enc s).length+1*(2*(enc b).length+1) := by
    intro s b
    rw [loopState_code_len,loopState_code_len]
    simp only [growStep,List.length_take,List.length_cons]
    change 6*s.1.length+6*min s.2.1.length (M (s.1++s.2.1)).length+3*(s.2.2.length+1)+2 ≤
      6*s.1.length+6*s.2.1.length+3*s.2.2.length+2+1*(2*(encodeBool b).length+1)
    cases b <;> simp [encodeBool] <;> omega
  have hargs : Poly (fun p : Str × Str × Str => (p.1,(p.2.1,p.2.2,([] : Str)))) := by fun_prop
  have hfold : Poly (fun p : Str × LoopState => p.1.foldl (fun s _ => growStep M s) p.2) :=
    ⟨step.listFoldLinear false 1 hb⟩
  have hout : Poly (fun s : LoopState => s.2.1 ++ s.2.2) := by fun_prop
  unfold growWord
  exact Poly.comp hout (Poly.comp hfold hargs)

theorem growWord_exact (M g : Str → Str) (n : ℕ) (ticks header seed : Str)
    (hM : ∀ s : Str, s.length = n → M (header++s) = g s)
    (hw : ∀ s : Str, s.length = n → (g s).length = n+1)
    (hs : seed.length = n) :
    growWord M ticks header seed = iterateStretch g n ticks.length seed := by
  have hrun (ticks seed suffix : Str) (hs : seed.length = n) :
      let t := ticks.foldl (fun z _ => growStep M z) (header,seed,suffix)
      t.2.1 ++ t.2.2 = iterateStretch g n ticks.length seed ++ suffix := by
    induction ticks generalizing seed suffix with
    | nil => rfl
    | cons b bs ih =>
      dsimp only
      rw [List.foldl_cons]
      have he : growStep M (header,seed,suffix) =
          (header,(g seed).take n,(g seed).getD n false :: suffix) := by
        simp only [growStep,hs,hM seed hs]
      rw [he]
      have hn : ((g seed).take n).length = n := by simp [hw seed hs]
      have hbit : [(g seed).getD n false] = (g seed).drop n := by
        apply List.ext_getElem
        · simp [hw seed hs]
        · intro i h1 h2
          have him : i < 1 := by simpa using h1
          have hi : i = 0 := by omega
          subst i
          have hr : n < (g seed).length := by simp [hw seed hs]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
      have hh := ih ((g seed).take n) ((g seed).getD n false :: suffix) hn
      rw [show (g seed).getD n false :: suffix = [(g seed).getD n false] ++ suffix by rfl,
        hbit] at hh ⊢
      simpa only [List.length_cons,iterateStretch,List.append_assoc] using hh
  simpa [growWord] using hrun ticks seed [] hs

theorem iterateStretch_length (g : Str → Str) (n rounds : ℕ) (seed : Str)
    (hG : ∀ s : Str, s.length = n → (g s).length = n+1) (hs : seed.length = n) :
    (iterateStretch g n rounds seed).length = n+rounds := by
  induction rounds generalizing seed with
  | zero => simpa [iterateStretch]
  | succ k ih =>
    have htake : ((g seed).take n).length = n := by simp [hG seed hs]
    simp [iterateStretch,ih _ htake,hG seed hs,Nat.add_assoc]

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

private theorem decBin_bound (w : Str) : decBin w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    change Nat.bit b (decBin bs) < 2^(bs.length+1)
    exact Nat.bit_lt_two_pow_succ_iff.mpr ih

private theorem fixedBits_as_ofFn (k d : ℕ) :
    List.ofFn (fun i : Fin d => k.testBit i.val) = AvoidPlast.fixedBits d k := by
  apply List.ext_getElem
  · simp [AvoidPlast.fixedBits]
  · intro i hi hj
    simp [AvoidPlast.fixedBits]

/-- Fixed-width little-endian decoding indexes exactly the fair coin sample space. -/
noncomputable def bitsIndex (d : ℕ) : (Fin d → Bool) ≃ Fin (2^d) := by
  let f : (Fin d → Bool) → Fin (2^d) := fun r =>
    ⟨decBin (List.ofFn r), by simpa using decBin_bound (List.ofFn r)⟩
  have hs : Function.Surjective f := by
    intro k
    refine ⟨fun i => k.val.testBit i.val,?_⟩
    apply Fin.ext
    exact (congrArg decBin (fixedBits_as_ofFn k.val d)).trans (decBin_fixedBits_of_lt d k.val k.isLt)
  apply Equiv.ofBijective f
  exact (Fintype.bijective_iff_surjective_and_card f).2 ⟨hs,by simp⟩

theorem bitsIndex_value (d : ℕ) (r : Fin d → Bool) :
    (bitsIndex d r).val = decBin (List.ofFn r) := rfl

theorem uniform_decBin (d : ℕ) :
    (AvgPHETH.uniformDist d).map decBin = (PMF.uniformOfFintype (Fin (2^d))).map Fin.val := by
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  have he : decBin ∘ List.ofFn = Fin.val ∘ bitsIndex d := by
    funext r
    exact (bitsIndex_value d r).symm
  rw [he,← PMF.map_comp,UniformCoins.map_equiv]

end PPSLattice.HILLBridge

namespace PPSLattice
namespace HybridAverages

/-- A signed, uniformly averaged adjacent gap telescopes to the endpoint gap divided
by the number of hybrid positions. -/
theorem adjacent_average (L : ℕ) (A : ℕ → ℝ) :
    (∑ j ∈ Finset.range L, (A (j+1)-A j)) / (L : ℝ) = (A L-A 0) / (L : ℝ) := by
  congr 1
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih]; ring

/-- Round an arbitrary positive number of positions to a fair-bit sample space at most twice
as large. This supports exact hybrid-index selection with a bounded number of coins. -/
theorem fair_positions_bound (t : ℕ) :
    t+1 ≤ 2^(Nat.clog 2 (t+1)) ∧ 2^(Nat.clog 2 (t+1)) ≤ 2*(t+1) := by
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  cases he : Nat.clog 2 (t+1) with
  | zero => simp <;> omega
  | succ k =>
    have hk : k < Nat.clog 2 (t+1) := by rw [he]; omega
    have hi := Nat.pow_lt_of_lt_clog hk
    rw [pow_succ]
    omega

/-- Polynomial loss in the number of hybrid positions preserves negligibility. -/
theorem negligible_mul_of_polyBounded {a : ℕ → ℕ} {v : ℕ → ℝ}
    (ha : NoisyOWMPC.PolyBounded a) (hv : NoisyOWMPC.Negligible v) :
    NoisyOWMPC.Negligible (fun n => (a n : ℝ) * v n) := by
  obtain ⟨d,hd⟩ := ha
  refine ⟨fun n => mul_nonneg (Nat.cast_nonneg _) (hv.1 n), ?_⟩
  intro c hc
  obtain ⟨N, hN⟩ := hv.2 (c+2*d) (by positivity)
  refine ⟨max N 2, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsq : n+2 ≤ n*n := by nlinarith
  have hda : a n ≤ n^(2*d) := by
    calc
      _ ≤ (n+2)^d := hd n
      _ ≤ (n*n)^d := Nat.pow_le_pow_left hsq d
      _ = _ := by rw [← pow_two, pow_mul]
  have hcast : (a n : ℝ) ≤ (n : ℝ)^(2*d : ℕ) := by exact_mod_cast hda
  calc
    _ ≤ (n : ℝ)^(2*d : ℕ) * (n : ℝ)^(-(c+2*d)) :=
      mul_le_mul hcast (hN n hnN) (hv.1 n) (by positivity)
    _ = (n : ℝ)^((2*d : ℕ) + (-(c+2*d))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hnpos]
    _ = _ := by push_cast; congr 1; ring

end HybridAverages
end PPSLattice

namespace PPSLattice.HILLBridge

/-- A fair bit index selects one adjacent stretch hybrid, discarding indices beyond
the number of calls. No divisibility assumption on the number of calls is needed. -/
noncomputable def averagedChallenge (g : Str → Str) (seedWidth calls : ℕ)
    (D : PMF Str) (judge : Str → PMF Bool) : PMF Bool :=
  ((AvgPHETH.uniformDist calls.size).map decBin).bind fun j =>
    if j < calls then (stretchAdjacent g seedWidth calls j D).bind judge else PMF.pure false

theorem uniformFin_bind_mass (d : ℕ) (q : Fin (2^d) → PMF Bool) :
    (((PMF.uniformOfFintype (Fin (2^d))).bind q) true).toReal =
      (∑ i, ((q i) true).toReal)/((2^d : ℕ) : ℝ) := by
  rw [PMF.bind_apply,tsum_fintype,ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul,PMF.uniformOfFintype_apply,Fintype.card_fin,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · intro i hi
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

private theorem sum_range_cut (cap cut : ℕ) (h : cut ≤ cap) (f : ℕ → ℝ) :
    (∑ i ∈ Finset.range cap, if i < cut then f i else 0) = ∑ i ∈ Finset.range cut, f i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

/-- The uniform short-generator distinguisher has exactly the signed endpoint gap
divided by a dyadic factor bounded by twice the number of calls plus two. -/
theorem averagedChallenge_gap (g : Str → Str) (seedWidth calls : ℕ) (judge : Str → PMF Bool) :
    let real := (AvgPHETH.uniformDist seedWidth).map g
    let ideal := AvgPHETH.uniformDist (seedWidth+1)
    (((averagedChallenge g seedWidth calls real judge) true).toReal -
      ((averagedChallenge g seedWidth calls ideal judge) true).toReal) =
      ((((AvgPHETH.uniformDist seedWidth).map (iterateStretch g seedWidth calls)).bind judge true).toReal -
        (((AvgPHETH.uniformDist (seedWidth+calls)).bind judge) true).toReal) / ((2^calls.size : ℕ) : ℝ) := by
  let H := fun j => (stretchHybrid g seedWidth calls j).bind judge
  let real := (AvgPHETH.uniformDist seedWidth).map g
  let ideal := AvgPHETH.uniformDist (seedWidth+1)
  let R := fun (j : Fin (2^calls.size)) => if j.val < calls then H j.val else PMF.pure false
  let I := fun (j : Fin (2^calls.size)) => if j.val < calls then H (j.val+1) else PMF.pure false
  have hr : averagedChallenge g seedWidth calls real judge =
      (PMF.uniformOfFintype (Fin (2^calls.size))).bind R := by
    unfold averagedChallenge
    rw [uniform_decBin,PMF.bind_map]
    congr 1
    funext j
    by_cases h : j.val < calls
    · simp [R,H,h,real,stretchAdjacent_real _ _ _ _ h]
    · simp [R,h]
  have hi : averagedChallenge g seedWidth calls ideal judge =
      (PMF.uniformOfFintype (Fin (2^calls.size))).bind I := by
    unfold averagedChallenge
    rw [uniform_decBin,PMF.bind_map]
    congr 1
    funext j
    by_cases h : j.val < calls
    · simp [I,H,h,ideal,stretchAdjacent_ideal]
    · simp [I,h]
  change ((averagedChallenge g seedWidth calls real judge) true).toReal -
    ((averagedChallenge g seedWidth calls ideal judge) true).toReal = _
  rw [hr,hi,uniformFin_bind_mass,uniformFin_bind_mass,← sub_div]
  have hle : calls ≤ 2^calls.size := (Nat.lt_size_self calls).le
  have hR : (∑ j, ((R j) true).toReal) = ∑ j ∈ Finset.range calls, ((H j) true).toReal := by
    have h (j : Fin (2^calls.size)) : ((R j) true).toReal =
        if j.val < calls then ((H j.val) true).toReal else 0 := by
      by_cases hj : j.val < calls <;> simp [R,hj,PMF.pure_apply]
    simp_rw [h]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < calls then ((H j) true).toReal else 0),
      sum_range_cut _ _ hle]
  have hI : (∑ j, ((I j) true).toReal) = ∑ j ∈ Finset.range calls, ((H (j+1)) true).toReal := by
    have h (j : Fin (2^calls.size)) : ((I j) true).toReal =
        if j.val < calls then ((H (j.val+1)) true).toReal else 0 := by
      by_cases hj : j.val < calls <;> simp [I,hj,PMF.pure_apply]
    simp_rw [h]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < calls then ((H (j+1)) true).toReal else 0),
      sum_range_cut _ _ hle]
  rw [hR,hI,← Finset.sum_sub_distrib]
  have htel (F : ℕ → ℝ) (n : ℕ) :
      (∑ j ∈ Finset.range n, (F j - F (j+1))) = F 0 - F n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have ht := htel (fun j => ((H j) true).toReal) calls
  rw [ht]
  simp only [H,stretchHybrid_start,stretchHybrid_end]

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

open HILL.PRG

theorem ptimeParam_sum (t r : ℕ → ℕ) (ht : PTimeParam t) (hr : PTimeParam r) :
    PTimeParam (fun n => t n+r n) := by
  obtain ⟨c,hc,ht'⟩ := ht.1
  obtain ⟨b,hb,hr'⟩ := hr.1
  let C := c+b
  have hC : 0 < C := by omega
  refine ⟨⟨C,hC,?_⟩,?_⟩
  · intro n hn
    have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hcC : c ≤ C := by unfold C; omega
    have hbC : b ≤ C := by unfold C; omega
    have ha := ht' n hn
    have hd := hr' n hn
    constructor
    · have hpos : 0 < (t n : ℝ) := lt_of_lt_of_le (by positivity) ha.1
      have htN : 1 ≤ t n := by exact_mod_cast hpos
      have hc1 : (1:ℝ) ≤ C := by exact_mod_cast hC
      have hscale : (1:ℝ) ≤ (C:ℝ)*(n:ℝ)^C :=
        one_le_mul_of_one_le_of_one_le hc1 (one_le_pow₀ hN)
      have hn' : (1:ℝ) ≤ ((t n+r n : ℕ):ℝ) := by
        exact_mod_cast (show 1 ≤ t n+r n by omega)
      exact ((div_le_one (by positivity)).mpr hscale).trans hn' 
    · push_cast
      calc
        _ ≤ (c:ℝ)*(n:ℝ)^c + (b:ℝ)*(n:ℝ)^b := add_le_add ha.2 hd.2
        _ ≤ (c:ℝ)*(n:ℝ)^C + (b:ℝ)*(n:ℝ)^C :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN hcC) (by positivity))
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN hbC) (by positivity))
        _ = _ := by unfold C; push_cast; ring
  · have htc : Poly (lengthClock t) := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable ht.2
    have hrc : Poly (lengthClock r) := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hr.2
    have hp : Poly (fun w => lengthClock t w ++ lengthClock r w) :=
      Poly.comp Poly.list_append (Poly.pair htc hrc)
    have he : (fun w => lengthClock t w ++ lengthClock r w) =
        (fun w : Str => List.replicate (t w.length+r w.length) true) := by
      funext w
      exact (List.replicate_add (t w.length) (r w.length) true).symm
    exact NativeTupleMachines.raw_of_poly (he ▸ hp)

/-- An ensemble that appends a publicly computable number of bits by iterating
a uniform one-bit generator and retaining the final seed. -/
def stretchMany (G : FunEns) (calls : ℕ → ℕ) : FunEns where
  t := G.t
  ℓ n := G.t n+calls n
  f _ n x := iterateStretch (G.f 0 n) (G.t n) (calls n) x

def evalStretchMany (M C : Str → Str) (w : Str) : Str :=
  let n := BeyondDS.decNat w
  let header := w.take (n+2)
  let seed := w.drop (n+2)
  growWord M (C (w.take n)) header seed

private theorem poly_evalStretchMany (M C : Str → Str) (hm : Poly M) (hc : Poly C) :
    Poly (evalStretchMany M C) := by
  unfold evalStretchMany
  dsimp only
  have hn : Poly BeyondDS.decNat := BeyondDS.poly_decNat
  have hin : Poly (fun w : Str => w.take (BeyondDS.decNat w)) :=
    Poly.comp poly_take (Poly.pair Poly.identity hn)
  have hplus : Poly (fun w : Str => BeyondDS.decNat w+2) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1+p.2) Poly.nat_add
      (Poly.pair hn (OAI.MetricKMedian.Binary.Automatic.Poly.const 2))
  have hhead := Poly.comp poly_take (Poly.pair (Poly.identity : Poly (id : Str → Str)) hplus)
  have hseed := Poly.comp poly_drop (Poly.pair (Poly.identity : Poly (id : Str → Str)) hplus)
  exact Poly.comp (poly_growWord M hm) (Poly.pair (Poly.comp hc hin) (Poly.pair hhead hseed))

theorem header_split (n : ℕ) (x : Str) : encAdvice n 0 x = encAdvice n 0 [] ++ x := by
  simp [encAdvice,HILL.PRG.enc,List.append_assoc]

theorem header_length (n : ℕ) : (encAdvice n 0 []).length = n+2 := by
  simp [encAdvice,HILL.PRG.enc]

theorem header_decNat (n : ℕ) (x : Str) : BeyondDS.decNat (encAdvice n 0 x) = n := by
  unfold encAdvice HILL.PRG.enc
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,BeyondDS.decNat]
    exact congrArg (·+1) ih

theorem cube_of_length (n : ℕ) (w : Str) (hw : w.length = n) : w ∈ Levin2003.cube n := by
  have hc : w ∈ Levin2003.cube w.length :=
    Finset.mem_image.mpr ⟨fun i : Fin w.length => w[i.val],Finset.mem_univ _,List.ofFn_getElem⟩
  rwa [hw] at hc

theorem length_of_cube (n : ℕ) (w : Str) (hw : w ∈ Levin2003.cube n) :
    w.length = n := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hw
  simp

/-- Iteration preserves uniform runtime even when the seed length differs from the
security parameter, which is carried in the public code. -/
theorem stretchMany_ptime (G : FunEns) (hG : G.PTime (fun _ => 0))
    (hwidth : ∀ n, G.ℓ n = G.t n+1) (calls : ℕ → ℕ) (hc : PTimeParam calls) :
    (stretchMany G calls).PTime (fun _ => 0) := by
  obtain ⟨ht,hout,hA,M,hm,h⟩ := hG
  let C := lengthClock calls
  have hC : Poly C := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hc.2
  have hmP : Poly M := PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hm
  refine ⟨ht,ptimeParam_sum _ _ ht hc,hA,evalStretchMany M C,
    NativeTupleMachines.raw_of_poly (poly_evalStretchMany M C hmP hC),?_⟩
  intro n x hx
  have hxlen : x.length = G.t n := length_of_cube _ _ hx
  have hM (w : Str) (hw : w.length = G.t n) :
      M (encAdvice n 0 [] ++ w) = G.f 0 n w := by
    rw [← header_split]
    exact (h n w (cube_of_length _ _ hw)).1
  have hl (w : Str) (hw : w.length = G.t n) : (G.f 0 n w).length = G.t n+1 := by
    rw [← hwidth n]
    exact (h n w (cube_of_length _ _ hw)).2
  have htake : ((encAdvice n 0 x).take n).length = n := by
    rw [header_split,List.length_take,List.length_append,header_length,Nat.min_eq_left (by omega)]
  have hhead : (encAdvice n 0 x).take (n+2) = encAdvice n 0 [] := by
    rw [header_split, List.take_left' (header_length n)]
  have hseed : (encAdvice n 0 x).drop (n+2) = x := by
    rw [header_split]
    exact header_length n ▸ List.drop_left
  refine ⟨?_,iterateStretch_length _ _ _ _ hl hxlen⟩
  simp only [evalStretchMany,header_decNat]
  rw [hhead, hseed, growWord_exact _ _ _ _ _ _ hM hl hxlen]
  change iterateStretch (G.f 0 n) (G.t n) ((C ((encAdvice n 0 x).take n)).length) x = _
  simp [C,lengthClock,htake,stretchMany]

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

open HILL.PRG

/-- The simulator leaves the judge's coin suffix untouched. It interprets its own
declared fair-coin prefix as a hybrid index and a supply of uniform prior bits. -/
def hybridMachine (T C M D : Str → Str) (w : Str) : Str :=
  let n := BeyondDS.decNat w
  let head := w.take (n+2)
  let clock := w.take n
  let width := (T clock).length
  let tick := C clock
  let k := tick.length
  let payload := w.drop (n+2)
  let challenge := payload.take (width+1)
  let coins := payload.drop (width+1)
  let j := decBin (coins.take k.size)
  if j < k then
    let current := challenge.take width
    let last := challenge.drop width
    let earlier := (coins.drop k.size).take j
    let judgeCoins := coins.drop (k.size+k)
    let suffix := growWord M (tick.take (k-(j+1))) head current
    D (head++(suffix++last++earlier)++judgeCoins)
  else [false]

theorem poly_hybridMachine (T C M D : Str → Str) (hT : Poly T) (hC : Poly C)
    (hM : Poly M) (hD : Poly D) : Poly (hybridMachine T C M D) := by
  unfold hybridMachine
  dsimp only
  let n := BeyondDS.decNat
  let clock (w : Str) := w.take (n w)
  let t (w : Str) := (T (clock w)).length
  let tick (w : Str) := C (clock w)
  let size (w : Str) := (tick w).length
  let payload (w : Str) := w.drop (n w+2)
  let coins (w : Str) := (payload w).drop (t w+1)
  let j (w : Str) := decBin ((coins w).take (size w).size)
  have hn : Poly n := BeyondDS.poly_decNat
  have hclock : Poly clock := Poly.comp poly_take (Poly.pair Poly.identity hn)
  have ht : Poly t := Poly.comp Poly.list_length (Poly.comp hT hclock)
  have hTick : Poly tick := Poly.comp hC hclock
  have hsize : Poly size := Poly.comp Poly.list_length hTick
  have hplus (f : Str → ℕ) (hf : Poly f) (k : ℕ) : Poly (fun w : Str => f w+k) :=
    Poly.comp (f := fun p : ℕ × ℕ => p.1+p.2) Poly.nat_add
      (Poly.pair hf (OAI.MetricKMedian.Binary.Automatic.Poly.const k))
  have hhead : Poly (fun w : Str => w.take (n w+2)) :=
    Poly.comp poly_take (Poly.pair Poly.identity (hplus n hn 2))
  have hpay : Poly payload := Poly.comp poly_drop (Poly.pair Poly.identity (hplus n hn 2))
  have hchallenge : Poly (fun w : Str => (payload w).take (t w+1)) :=
    Poly.comp poly_take (Poly.pair hpay (hplus t ht 1))
  have hcoins : Poly coins := Poly.comp poly_drop (Poly.pair hpay (hplus t ht 1))
  have hBits : Poly (fun w : Str => (size w).size) := Poly.comp poly_natSize hsize
  have hj : Poly j := Poly.comp poly_decBin (Poly.comp poly_take (Poly.pair hcoins hBits))
  have hcur := Poly.comp poly_take (Poly.pair hchallenge ht)
  have hlast := Poly.comp poly_drop (Poly.pair hchallenge ht)
  have hearlier := Poly.comp poly_take (Poly.pair (Poly.comp poly_drop (Poly.pair hcoins hBits)) hj)
  have hJudgeCoins := Poly.comp poly_drop (Poly.pair hcoins (Poly.comp Poly.nat_add (Poly.pair hBits hsize)))
  have hrest := Poly.comp Poly.nat_sub (Poly.pair hsize (hplus j hj 1))
  have hgrow := Poly.comp (poly_growWord M hM)
    (Poly.pair (Poly.comp poly_take (Poly.pair hTick hrest)) (Poly.pair hhead hcur))
  have hbody := Poly.comp Poly.list_append
    (Poly.pair (Poly.comp Poly.list_append (Poly.pair hgrow hlast)) hearlier)
  have hout := Poly.comp hD (Poly.comp Poly.list_append
    (Poly.pair (Poly.comp Poly.list_append (Poly.pair hhead hbody)) hJudgeCoins))
  exact Poly.ite_prop (p := fun w : Str => j w < size w)
    (Poly.comp Poly.nat_lt (Poly.pair hj hsize)) hout
    (OAI.MetricKMedian.Binary.Automatic.Poly.const [false])

private theorem bounded_coins_of_param (f : ℕ → ℕ) (h : PTimeParam f) : IsPoly f := by
  obtain ⟨c,hc,hp⟩ := h.1
  let C := c+f 0
  refine ⟨C,?_⟩
  intro n
  by_cases hz : n = 0
  · subst n
    unfold C
    omega
  · have hn : 1 ≤ n := by omega
    have hu0 := (hp n hn).2
    dsimp only at hu0
    have hu : f n ≤ c*n^c := by exact_mod_cast hu0
    have hC : c ≤ C := by unfold C; omega
    exact hu.trans ((Nat.mul_le_mul hC (Nat.pow_le_pow_right hn hC)).trans (Nat.le_add_right _ _))

private theorem isPoly_add' (f g : ℕ → ℕ) (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n => f n+g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  let C := a+b
  refine ⟨C,?_⟩
  intro n
  have hfa := ha n
  have hgb := hb n
  by_cases h0 : n = 0
  · subst n
    by_cases hz : a = 0
    · simp [hz,C] at hfa ⊢
      omega
    · by_cases hz' : b = 0
      · simp [hz',C] at hgb ⊢
        omega
      · have hn : C ≠ 0 := by unfold C; omega
        simp [zero_pow hz,zero_pow hz',zero_pow hn] at hfa hgb ⊢
        unfold C
        omega
  · have hn : 1 ≤ n := by omega
    have hCa : a ≤ C := by unfold C; omega
    have hCb : b ≤ C := by unfold C; omega
    have hA := Nat.mul_le_mul_left a (Nat.pow_le_pow_right hn hCa)
    have hB := Nat.mul_le_mul_left b (Nat.pow_le_pow_right hn hCb)
    dsimp only [C] at hA hB
    simp only [C,Nat.add_mul]
    omega

/-- A valid HILL distinguisher for one call, using a uniformly sampled adjacent
stretch hybrid and no advice about which hybrid to choose. -/
noncomputable def liftStretch (G : FunEns) (hG : G.PTime (fun _ => 0))
    (calls : ℕ → ℕ) (hc : PTimeParam calls)
    (M : Str → Str) (hM : HILL.PRG.PolyTimeComputable M) (D : Adv) : Adv where
  run := hybridMachine (lengthClock G.t) (lengthClock calls) M D.run
  polyTime := NativeTupleMachines.raw_of_poly (poly_hybridMachine _ _ _ _
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hG.1.2)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hc.2)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable D.polyTime))
  coins n := (calls n).size+calls n+D.coins n
  coinsPoly := by
    have hb := bounded_coins_of_param calls hc
    have hsize : IsPoly (fun n => (calls n).size) := by
      obtain ⟨c,h⟩ := hb
      exact ⟨c,fun n => (size_le_budget (calls n)).trans (h n)⟩
    exact isPoly_add' _ _ (isPoly_add' _ _ hsize hb) D.coinsPoly

end PPSLattice.HILLBridge


namespace PPSLattice.HILLBridge

open HILL.PRG

private theorem reduce_hybrid_on_code (G : FunEns) (calls : ℕ → ℕ) (M : Str → Str)
    (D : Adv) (n : ℕ) (y pick reserved judgeCoins : Str)
    (hy : y.length = G.t n+1) (hp : pick.length = (calls n).size) (hr : reserved.length = calls n)
    (hm : ∀ w, w.length = G.t n → M (encAdvice n 0 w) = G.f 0 n w)
    (hg : ∀ w, w.length = G.t n → (G.f 0 n w).length = G.t n+1) :
    let j := decBin pick
    hybridMachine (lengthClock G.t) (lengthClock calls) M D.run
      (encAdvice n 0 (y++(pick++reserved++judgeCoins))) =
      if j < calls n then
        D.run (encAdvice n 0
          (iterateStretch (G.f 0 n) (G.t n) (calls n-(j+1)) (y.take (G.t n)) ++
            y.drop (G.t n) ++ reserved.take j ++ judgeCoins))
      else [false] := by
  let packet := y++(pick++reserved++judgeCoins)
  let head := encAdvice n 0 []
  let u := (encAdvice n 0 packet).take n
  have hh := header_length n
  have hU : u.length = n := by
    unfold u
    rw [header_split, List.length_take,List.length_append,hh,Nat.min_eq_left (by omega)]
  have hhead : (encAdvice n 0 packet).take (n+2) = head := by rw [header_split,List.take_left' hh]
  have hpay : (encAdvice n 0 packet).drop (n+2) = packet := by
    rw [header_split]
    exact hh ▸ List.drop_left
  have hY : packet.take (G.t n+1) = y := List.take_left' hy
  have hcoins : packet.drop (G.t n+1) = pick++reserved++judgeCoins := hy ▸ List.drop_left
  have hPick : (pick++reserved++judgeCoins).take (calls n).size = pick := by
    rw [List.append_assoc,List.take_left' hp]
  have hReserve : (pick++reserved++judgeCoins).drop (calls n).size = reserved++judgeCoins := by
    rw [List.append_assoc]
    exact hp ▸ List.drop_left
  have hJudge : (pick++reserved++judgeCoins).drop ((calls n).size+calls n) = judgeCoins := by
    have hLen : (pick++reserved).length = (calls n).size+calls n := by simp [hp,hr]
    exact hLen ▸ List.drop_left
  have hT : (lengthClock G.t u).length = G.t n := by simp [lengthClock,hU]
  have hC : (lengthClock calls u).length = calls n := by simp [lengthClock,hU]
  have hbound (j : ℕ) : calls n-(j+1) ≤ (lengthClock calls u).length := by rw [hC]; omega
  have hSeed : (y.take (G.t n)).length = G.t n := by simp [hy]
  have hExec (s : Str) (hs : s.length = G.t n) : M (head++s) = G.f 0 n s := by
    rw [← header_split]
    exact hm s hs
  let j := decBin pick
  change hybridMachine _ _ _ _ (encAdvice n 0 packet) = _
  have hDataT : (lengthClock G.t ((encAdvice n 0 packet).take n)).length = G.t n := hT
  have hDataC : (lengthClock calls ((encAdvice n 0 packet).take n)).length = calls n := hC
  simp only [hybridMachine,header_decNat,hhead,hpay,hDataT,hDataC,hY,hcoins,hPick,hReserve,hJudge]
  change (if j < calls n then _ else [false]) = _
  by_cases hj : j < calls n
  · simp only [if_pos hj]
    have hTake : (reserved++judgeCoins).take j = reserved.take j := by
      simp [List.take_append,Nat.sub_eq_zero_of_le (hj.le.trans_eq hr.symm)]
    rw [hTake, growWord_exact M (G.f 0 n) (G.t n) _ head _ hExec hg hSeed]
    rw [List.length_take,Nat.min_eq_left (hbound j)]
    conv_rhs => rw [header_split]
    have hj' : decBin pick < calls n := hj
    simp [head,List.append_assoc,hj',j]
  · simp [hj,j]

private theorem uniform_three_append (a b c : ℕ) :
    (AvgPHETH.uniformDist (a+b+c)) =
      (AvgPHETH.uniformDist a).bind (fun x =>
        (AvgPHETH.uniformDist b).bind (fun y =>
          (AvgPHETH.uniformDist c).map (fun z => x++y++z))) := by
  rw [← GarbRows.uniformDist_bind_append (a+b) c, ← GarbRows.uniformDist_bind_append a b,
    PMF.bind_bind]
  simp [PMF.bind_map,Function.comp_def]

/-- Exact acceptance law for the compiled hybrid distinguisher, conditioned on the
challenge word having the advertised one-bit-stretch width. -/
theorem liftStretch_accept (G : FunEns) (hG : G.PTime (fun _ => 0))
    (calls : ℕ → ℕ) (hc : PTimeParam calls) (M : Str → Str) (hM : HILL.PRG.PolyTimeComputable M)
    (D : Adv) (n : ℕ) (y : Str) (hy : y.length = G.t n+1)
    (hm : ∀ w, w.length = G.t n → M (encAdvice n 0 w) = G.f 0 n w)
    (hg : ∀ w, w.length = G.t n → (G.f 0 n w).length = G.t n+1) :
    acceptLaw (liftStretch G hG calls hc M hM D) n (fun _ => 0) y =
      (AvgPHETH.uniformDist (calls n).size).bind fun pick =>
        let j := decBin pick
        if j < calls n then
          (AvgPHETH.uniformDist j).bind fun prior =>
            acceptLaw D n (fun _ => 0)
              (iterateStretch (G.f 0 n) (G.t n) (calls n-(j+1)) (y.take (G.t n)) ++
                y.drop (G.t n) ++ prior)
        else PMF.pure false := by
  unfold acceptLaw
  change (AvgPHETH.uniformDist ((calls n).size+calls n+D.coins n)).map
      (fun r => decide (hybridMachine _ _ _ _ (encAdvice n 0 (y++r)) = [true])) = _
  rw [uniform_three_append,PMF.map_bind]
  apply GarbRows.bind_congr_support
  intro pick hPick
  have hp := GarbRows.uniform_length _ _ hPick
  rw [PMF.map_bind]
  simp only [PMF.map_comp]
  let j := decBin pick
  by_cases hj : j < calls n
  · change _ = if j < _ then _ else _
    rw [if_pos hj,← uniformDist_take hj.le,PMF.bind_map]
    apply GarbRows.bind_congr_support
    intro reserve hr
    have hres := GarbRows.uniform_length _ _ hr
    congr 1
    funext judgeCoins
    simp only [Function.comp_apply,List.append_assoc]
    have he := reduce_hybrid_on_code G calls M D n y pick reserve judgeCoins hy hp hres hm hg
    simp only [List.append_assoc] at he
    rw [he,if_pos hj]
  · change _ = if j < _ then _ else _
    rw [if_neg hj]
    have hz (reserve : Str) (hr : reserve ∈ (AvgPHETH.uniformDist (calls n)).support) :
        (AvgPHETH.uniformDist (D.coins n)).map
          ((fun r => decide (hybridMachine (lengthClock G.t) (lengthClock calls) M D.run
            (encAdvice n 0 (y++r)) = [true])) ∘ (fun z => pick++reserve++z)) = PMF.pure false := by
      have hres := GarbRows.uniform_length _ _ hr
      have hfun :
          (fun r => decide (hybridMachine (lengthClock G.t) (lengthClock calls) M D.run
            (encAdvice n 0 (y++r)) = [true])) ∘ (fun z => pick++reserve++z) =
          Function.const Str false := by
        funext z
        have he := reduce_hybrid_on_code G calls M D n y pick reserve z hy hp hres hm hg
        simp only [List.append_assoc] at he
        simp [List.append_assoc,he,hj,j]
      rw [hfun,PMF.map_const]
    rw [GarbRows.bind_congr_support _ _ (fun _ => PMF.pure false) hz,PMF.bind_const]

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

open HILL.PRG

/-- The implemented HILL distinguisher is exactly the averaged adjacent-hybrid law. -/
theorem liftStretch_average (G : FunEns) (hG : G.PTime (fun _ => 0))
    (calls : ℕ → ℕ) (hc : PTimeParam calls) (M : Str → Str) (hM : HILL.PRG.PolyTimeComputable M)
    (D : Adv) (n : ℕ) (challenge : PMF Str)
    (hchallenge : ∀ w ∈ challenge.support, w.length = G.t n+1)
    (hm : ∀ w, w.length = G.t n → M (encAdvice n 0 w) = G.f 0 n w)
    (hg : ∀ w, w.length = G.t n → (G.f 0 n w).length = G.t n+1) :
    challenge.bind (acceptLaw (liftStretch G hG calls hc M hM D) n (fun _ => 0)) =
      averagedChallenge (G.f 0 n) (G.t n) (calls n) challenge (acceptLaw D n (fun _ => 0)) := by
  let choose := AvgPHETH.uniformDist (calls n).size
  let run (y pick : Str) :=
    let j := decBin pick
    if j < calls n then
      (AvgPHETH.uniformDist j).bind fun prior => acceptLaw D n (fun _ => 0)
        (iterateStretch (G.f 0 n) (G.t n) (calls n-(j+1)) (y.take (G.t n)) ++ y.drop (G.t n) ++ prior)
    else PMF.pure false
  calc
    _ = challenge.bind (fun y => choose.bind (run y)) := by
      apply GarbRows.bind_congr_support
      intro y hy
      exact liftStretch_accept G hG calls hc M hM D n y (hchallenge y hy) hm hg
    _ = choose.bind (fun pick => challenge.bind (fun y => run y pick)) := PMF.bind_comm _ _ _
    _ = _ := by
      unfold averagedChallenge
      rw [PMF.bind_map]
      congr 1
      funext pick
      let j := decBin pick
      change (challenge.bind fun y => run y pick) =
        if j < calls n then _ else _
      by_cases h : j < calls n
      · simp only [run, ← show j = decBin pick from rfl,if_pos h,stretchAdjacent,PMF.bind_bind,
          PMF.bind_map,Function.comp_def]
      · simp [run,j,h,PMF.bind_const]

/-- Uniform stretch amplification for the actual HILL ensemble model. The security
parameter is unchanged and every publicly computable polynomial stretch is supported. -/
theorem stretchMany_isPRG (G : FunEns) (hG : IsPRG G (fun _ => 0))
    (hwidth : ∀ n, G.ℓ n = G.t n+1)
    (calls : ℕ → ℕ) (hc : PTimeParam calls)
    (hp : ∀ n, 1 ≤ n → 0 < calls n) :
    IsPRG (stretchMany G calls) (fun _ => 0) := by
  have hpTime := stretchMany_ptime G hG.1 hwidth calls hc
  refine ⟨hpTime,?_ ,?_⟩
  · intro n hn
    exact Nat.lt_add_of_pos_right (hp n hn)
  intro D k
  obtain ⟨c,hcpos,hcb⟩ := hc.1
  obtain ⟨M,hM,hMr⟩ := hG.1.2.2.2
  let lifted := liftStretch G hG.1 calls hc M hM D
  obtain ⟨N,hN⟩ := hG.2.2 lifted (k+c+1)
  refine ⟨max N (2*(c+1)),?_⟩
  intro n hn
  have hnN := (le_max_left N (2*(c+1))).trans hn
  have hnC := (le_max_right N (2*(c+1))).trans hn
  have hn1 : 1 ≤ n := by omega
  have hGen (x : Str) (hx : x ∈ Levin2003.cube (G.t n)) :
      (G.f 0 n x).length = G.ℓ n := (hMr n x hx).2
  have hLong (x : Str) (hx : x ∈ Levin2003.cube ((stretchMany G calls).t n)) :
      ((stretchMany G calls).f 0 n x).length = (stretchMany G calls).ℓ n := by
    obtain ⟨MM,hMM,hrun⟩ := hpTime.2.2.2
    exact (hrun n x hx).2
  have hMarg (w : Str) (hw : w.length = G.t n) : M (encAdvice n 0 w) = G.f 0 n w :=
    (hMr n w (cube_of_length _ _ hw)).1
  have hOut (w : Str) (hw : w.length = G.t n) : (G.f 0 n w).length = G.t n+1 :=
    (hGen w (cube_of_length _ _ hw)).trans (hwidth n)
  let R := (AvgPHETH.uniformDist (G.t n)).map (G.f 0 n)
  let I := AvgPHETH.uniformDist (G.t n+1)
  have hR (w : Str) (hw : w ∈ R.support) : w.length = G.t n+1 := by
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    exact hOut x (GarbRows.uniform_length _ _ hx)
  have hI (w : Str) (hw : w ∈ I.support) : w.length = G.t n+1 := GarbRows.uniform_length _ _ hw
  have hr := liftStretch_average G hG.1 calls hc M hM D n R hR hMarg hOut
  have hi := liftStretch_average G hG.1 calls hc M hM D n I hI hMarg hOut
  rw [PMF.bind_map] at hr
  simp only [Function.comp_def] at hr
  have hLow := hN n hnN
  dsimp only at hLow ⊢
  rw [advantage_as_pmf lifted (fun _ => 0) G n hGen, hwidth n, hr, hi] at hLow
  rw [advantage_as_pmf D (fun _ => 0) (stretchMany G calls) n hLong]
  have hgap := congrArg abs (averagedChallenge_gap (G.f 0 n) (G.t n) (calls n)
    (acceptLaw D n (fun _ => 0)))
  have hfactor : (0 : ℝ) < ((2^(calls n).size : ℕ) : ℝ) := by positivity
  rw [abs_div,abs_of_pos hfactor] at hgap
  rw [hgap] at hLow
  have hGrown :
      |(((AvgPHETH.uniformDist ((stretchMany G calls).t n)).bind fun x =>
          acceptLaw D n (fun _ => 0) ((stretchMany G calls).f 0 n x)) true).toReal -
        (((AvgPHETH.uniformDist ((stretchMany G calls).ℓ n)).bind (acceptLaw D n (fun _ => 0))) true).toReal| /
          ((2^(calls n).size : ℕ) : ℝ) < 1 / (n : ℝ)^(k+c+1) := by
    rw [PMF.bind_map] at hLow
    exact hLow
  have hdiv := (div_lt_iff₀ hfactor).mp hGrown
  have hcallR := (hcb n hn1).2
  dsimp only at hcallR
  have hcall : calls n ≤ c*n^c := by exact_mod_cast hcallR
  have hnz : (0 : ℝ) < n := by positivity
  have hf : 2^(calls n).size ≤ n^(c+1) := by
    calc
      _ ≤ 2*(calls n+1) := two_pow_size_le _
      _ ≤ (2*(c+1))*n^c := by
        have hpow : 1 ≤ n^c := Nat.one_le_pow _ _ (by omega)
        calc
          _ ≤ 2*(c*n^c+1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ hcall)
          _ ≤ _ := by
            have hb := Nat.add_le_add_left hpow (c*n^c)
            calc
              _ ≤ 2*(c*n^c+n^c) := Nat.mul_le_mul_left _ hb
              _ = _ := by ring
      _ ≤ _ := by
        rw [pow_succ, Nat.mul_comm (2*(c+1))]
        exact Nat.mul_le_mul_left _ hnC
  have hfR : ((2^(calls n).size : ℕ) : ℝ) ≤ (n : ℝ)^(c+1) := by exact_mod_cast hf
  apply hdiv.trans_le
  calc
    _ ≤ (1/(n:ℝ)^(k+c+1))*(n:ℝ)^(c+1) :=
      mul_le_mul_of_nonneg_left hfR (by positivity)
    _ = 1/(n:ℝ)^k := by
      rw [show k+c+1 = k+(c+1) by omega, pow_add]
      field_simp

end PPSLattice.HILLBridge

set_option maxHeartbeats 7500000
open PPSLattice QAlgorithms.Complexity OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic Polynomial

namespace PPSLattice.GarbRows

private def readLabel (n : ℕ) (raw : Str) : Label n := fun i => raw.getD i.val false

end PPSLattice.GarbRows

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


end PPSLattice

namespace PPSLattice.HILLBridge

open HILL.PRG

/-- The monotone polynomial budget used to fit ensemble seed bits in a mission key. -/
def seedCap (d n : ℕ) : ℕ := (n+2)^d

private theorem seedCap_strict (d : ℕ) (hd : 0 < d) : StrictMono (seedCap d) := by
  intro i j hij
  unfold seedCap
  exact Nat.pow_lt_pow_left (by omega) (by omega)

private theorem seedCap_gt (d n : ℕ) (hd : 0 < d) : n < seedCap d n := by
  unfold seedCap
  calc
    n < n+2 := by omega
    _ = (n+2)^1 := by simp
    _ ≤ (n+2)^d := Nat.pow_le_pow_right (by omega) hd

/-- Compute the largest security parameter whose entire seed budget fits in a
mission key of length λ. Before the first admissible key width the answer is zero. -/
def seedParameter (d width : ℕ) : ℕ :=
  ((List.range (width+1)).findIdx (fun n => decide (width < seedCap d n)))-1

theorem seedParameter_bound (d width : ℕ) : seedParameter d width ≤ width := by
  unfold seedParameter
  have h := List.findIdx_le_length (xs := List.range (width+1))
    (p := fun n => decide (width < seedCap d n))
  simp only [List.length_range] at h
  omega

theorem seedParameter_interval (d width : ℕ) (hd : 0 < d) (hcap : seedCap d 0 ≤ width) :
    seedCap d (seedParameter d width) ≤ width ∧
      width < seedCap d (seedParameter d width+1) := by
  let xs := List.range (width+1)
  let p := fun n => decide (width < seedCap d n)
  let j := xs.findIdx p
  have hj : j < xs.length := List.findIdx_lt_length_of_exists
    ⟨width, by simp [xs], by simpa [p] using seedCap_gt d width hd⟩
  have hf := List.findIdx_getElem (xs := xs) (p := p) (w := hj)
  have hh : width < seedCap d j := by simpa [xs,p,j] using hf
  have hpos : 0 < j := by
    by_contra hneg
    have hj0 : j = 0 := by omega
    exact (Nat.not_lt_of_ge hcap) (by simpa only [hj0] using hh)
  have hlt : j-1 < j := by omega
  have hfirst := List.not_of_lt_findIdx (xs := xs) (p := p) hlt
  have hle : seedCap d (j-1) ≤ width := by
    simpa [xs,p] using hfirst
  have hval : seedParameter d width = j-1 := rfl
  rw [hval]
  exact ⟨hle,by simpa only [show j-1+1=j by omega] using hh⟩

/-- Reindexing tends to infinity, and each fiber has an explicit polynomial upper
bound on its mission key widths. -/
theorem seedParameter_tends (d width m : ℕ) (hd : 0 < d)
    (h : seedCap d m ≤ width) : m ≤ seedParameter d width := by
  have hStrict := seedCap_strict d hd
  have hm0 : seedCap d 0 ≤ width := (hStrict.monotone (Nat.zero_le m)).trans h
  have hi := (seedParameter_interval d width hd hm0).2
  by_contra hn
  have hh : seedParameter d width+1 ≤ m := by omega
  exact (Nat.not_lt_of_ge ((hStrict.monotone hh).trans h)) hi

theorem poly_seedParameter (d : ℕ) : Poly (fun w : Str => seedParameter d w.length) := by
  unfold seedParameter
  have hl : Poly (fun w : Str => List.range (w.length+1)) := by
    have hcons : Poly (fun w : Str => false::w) :=
      Poly.comp (f := fun p : Bool × Str => p.1::p.2) Poly.list_cons
        (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const false) Poly.identity)
    exact Poly.comp (f := fun w : Str => List.range w.length) (g := fun w : Str => false::w)
      Poly.list_indices hcons
  have hCap : Poly (seedCap d) := by
    let p : ℕ[X] := (X+2)^d
    have he : (fun n => p.eval n) = seedCap d := by funext n; simp [p,seedCap]
    exact he ▸ poly_eval_fixed p
  have hp : Poly (fun p : Str × ℕ => decide (p.1.length < seedCap d p.2)) :=
    Poly.comp Poly.nat_lt (Poly.pair (by fun_prop) (Poly.comp hCap Poly.snd))
  have h := Poly.list_findIdx (f := fun (w : Str) n => decide (w.length < seedCap d n)) hp hl
  exact Poly.comp (f := fun p : ℕ × ℕ => p.1-p.2) Poly.nat_sub
    (Poly.pair h (OAI.MetricKMedian.Binary.Automatic.Poly.const 1))

theorem exists_seedCap (t : ℕ → ℕ) (ht : PTimeParam t) :
    ∃ d : ℕ, 0 < d ∧ ∀ n, t n ≤ seedCap d n := by
  obtain ⟨c,hc,ht'⟩ := ht.1
  let d := c+c+t 0+1
  refine ⟨d,by unfold d; omega,?_⟩
  intro n
  by_cases h0 : n = 0
  · subst n
    unfold seedCap
    have h : t 0 < 2^t 0 := Nat.lt_two_pow_self
    exact h.le.trans (Nat.pow_le_pow_right (by decide) (by unfold d; omega))
  · have hn : 1 ≤ n := by omega
    have hup := (ht' n hn).2
    dsimp only at hup
    have hn' : t n ≤ c*n^c := by exact_mod_cast hup
    unfold seedCap
    calc
      _ ≤ c*n^c := hn'
      _ ≤ (n+2)^c*(n+2)^c :=
        Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c))
          (Nat.pow_le_pow_left (by omega) c)
      _ = (n+2)^(c+c) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by unfold d; omega)

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

open HILL.PRG GarbRows TwoKeyTree

/-- Absorb a shorter uniformly sampled ensemble seed into the leading bits of a
fixed-width mission seed and emit exactly two child words. -/
def normalizedWord (G : FunEns) (d : ℕ) (w : Str) : Str :=
  let width := w.length
  let n := seedParameter d width
  let ℓ := 2*(width+1)
  if seedCap d 0 ≤ width then (G.f 0 n (w.take (G.t n))).take ℓ
  else List.replicate ℓ false

private def normMachine (d : ℕ) (T M : Str → Str) (w : Str) : Str :=
  let n := seedParameter d w.length
  let clock := boundedReplicate w n true
  let seed := w.take (T clock).length
  let wanted := 2*(w.length+1)
  if seedCap d 0 ≤ w.length then
    (M (clock++[false,false]++seed)).take wanted
  else (w++w++[false,false]).map (fun _ => false)

private theorem poly_normMachine (d : ℕ) (T M : Str → Str) (hT : Poly T) (hM : Poly M) :
    Poly (normMachine d T M) := by
  unfold normMachine
  dsimp only
  have hn := poly_seedParameter d
  have hclock : Poly (fun w : Str => boundedReplicate w (seedParameter d w.length) true) :=
    Poly.comp (f := fun p : Str × ℕ × Bool => boundedReplicate p.1 p.2.1 p.2.2) poly_boundedReplicate
      (Poly.pair Poly.identity (Poly.pair hn (OAI.MetricKMedian.Binary.Automatic.Poly.const true)))
  have hwidth := Poly.comp Poly.list_length (Poly.comp hT hclock)
  have hseed := Poly.comp poly_take (Poly.pair (Poly.identity : Poly (id : Str → Str)) hwidth)
  have hhalt := OAI.MetricKMedian.Binary.Automatic.Poly.const (α := Str) ([false,false] : Str)
  have hhead := Poly.comp Poly.list_append (Poly.pair hclock hhalt)
  have hinput := Poly.comp Poly.list_append (Poly.pair hhead hseed)
  have htotal : Poly (fun w : Str => 2*(w.length+1)) := by fun_prop
  have hr := Poly.comp poly_take (Poly.pair (Poly.comp hM hinput) htotal)
  have hzbits : Poly (fun w : Str => w++w++[false,false]) :=
    Poly.comp Poly.list_append (Poly.pair (Poly.comp Poly.list_append
      (Poly.pair Poly.identity Poly.identity)) hhalt)
  have hz : Poly (fun w : Str => (w++w++[false,false]).map (fun _ => false)) :=
    Poly.list_map (f := fun (_ : Str) (_ : Bool) => false)
      (OAI.MetricKMedian.Binary.Automatic.Poly.const false) hzbits
  have hp : Poly (fun w : Str => decide (seedCap d 0 ≤ w.length)) :=
    Poly.comp Poly.nat_le (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const (seedCap d 0))
      Poly.list_length)
  exact Poly.ite_prop (p := fun w : Str => seedCap d 0 ≤ w.length) hp hr hz

private theorem normMachine_exact (G : FunEns) (d : ℕ) (hd : 0 < d)
    (hseed : ∀ n, G.t n ≤ seedCap d n)
    (M : Str → Str)
    (hM : ∀ n w, w ∈ Levin2003.cube (G.t n) → M (encAdvice n 0 w) = G.f 0 n w) (w : Str) :
    normMachine d (lengthClock G.t) M w = normalizedWord G d w := by
  let n := seedParameter d w.length
  have hn := seedParameter_bound d w.length
  have hclock : boundedReplicate w n true = List.replicate n true :=
    boundedReplicate_of_le _ _ _ hn
  unfold normMachine normalizedWord
  dsimp only
  rw [hclock]
  simp only [lengthClock,List.length_replicate]
  by_cases hcap : seedCap d 0 ≤ w.length
  · simp only [if_pos hcap]
    have ht := (hseed n).trans (seedParameter_interval d w.length hd hcap).1
    have hl : (w.take (G.t n)).length = G.t n := by simp [List.length_take,Nat.min_eq_left ht]
    have haddr : List.replicate n true ++ [false,false] ++ w.take (G.t n) =
        encAdvice n 0 (w.take (G.t n)) := by simp [encAdvice,HILL.PRG.enc,List.append_assoc]
    rw [haddr,hM n _ (cube_of_length _ _ hl)]
  · simp only [if_neg hcap,List.map_const',List.length_append,List.length_cons,List.length_nil]
    congr 1
    omega

theorem normalizedWord_length (G : FunEns) (d : ℕ) (hd : 0 < d)
    (hseed : ∀ n, G.t n ≤ seedCap d n)
    (hout : ∀ n, 2*(seedCap d (n+1)+1) ≤ G.ℓ n)
    (hG : ∀ n w, w ∈ Levin2003.cube (G.t n) → (G.f 0 n w).length = G.ℓ n)
    (w : Str) : (normalizedWord G d w).length = 2*(w.length+1) := by
  let n := seedParameter d w.length
  unfold normalizedWord
  dsimp only
  by_cases hcap : seedCap d 0 ≤ w.length
  · simp only [if_pos hcap]
    have hi := seedParameter_interval d w.length hd hcap
    have hlen : (w.take (G.t n)).length = G.t n := by
      simp [List.length_take,Nat.min_eq_left ((hseed n).trans hi.1)]
    have hl := hG n _ (cube_of_length _ _ hlen)
    have hc := hout n
    have hw : 2*(w.length+1) ≤ G.ℓ n := by
      have hb := hi.2
      change w.length < seedCap d (n+1) at hb
      omega
    rw [List.length_take,hl,Nat.min_eq_left hw]
  · simp [hcap]

/-- Coerce a fixed-length two-word expansion into the mission's typed two-child family. -/
def expansionOfWord (word : Str → Str) : ExpansionFamily :=
  fun n seed side =>
    let raw := word (List.ofFn seed)
    let slice := if side then raw.drop (n+1) else raw
    (readLabel n slice,slice.getD n false)

private theorem encodeLabel_exact (w : Str) (n : ℕ) (h : n ≤ w.length) :
    List.ofFn (readLabel n w) = w.take n := by
  apply List.ext_getElem
  · simp [List.length_take,Nat.min_eq_left h]
  · intro i hi hj
    have hiw : i < w.length := by simp at hi; omega
    simp only [List.getElem_ofFn,List.getElem_take,readLabel,List.getD_eq_getElem _ _ hiw]

private theorem encodeNode_exact (w : Str) (n : ℕ) (h : n+1 ≤ w.length) :
    nodeWord (readLabel n w,w.getD n false) = w.take (n+1) := by
  have hN : n < w.length := h
  unfold nodeWord
  rw [encodeLabel_exact _ _ hN.le]
  rw [List.getD_eq_getElem _ _ hN]
  exact (List.take_succ_eq_append_getElem hN).symm

theorem expansionOfWord_exact (f : Str → Str) (h : ∀ w, (f w).length = 2*(w.length+1)) :
    expansionWord (expansionOfWord f) = f := by
  funext w
  let n := w.length
  let k : Label n := readLabel n w
  have hw : List.ofFn k = w := by
    exact (encodeLabel_exact w n (Nat.le_refl n)).trans List.take_length
  unfold expansionWord expansionOfWord
  change nodeWord (readLabel n (f (List.ofFn k)),(f (List.ofFn k)).getD n false) ++
    nodeWord (readLabel n ((f (List.ofFn k)).drop (n+1)),((f (List.ofFn k)).drop (n+1)).getD n false) = _
  rw [hw]
  have hlen : (f w).length = 2*(n+1) := h w
  have h₁ : n+1 ≤ (f w).length := by omega
  have h₂ : ((f w).drop (n+1)).length = n+1 := by simp [hlen]; omega
  rw [encodeNode_exact _ _ h₁,encodeNode_exact _ _ h₂.ge,
    List.take_of_length_le h₂.le,List.take_append_drop]

/-- The analytic seed reindex preserves the fixed-length syntax and uniform runtime of
the mission expansion. Its computational transfer is separate from this exact adapter. -/
theorem fixedExpansion_runtime (G : FunEns) (hG : G.PTime (fun _ => 0)) (d : ℕ) (hd : 0 < d)
    (hseed : ∀ n, G.t n ≤ seedCap d n)
    (hout : ∀ n, 2*(seedCap d (n+1)+1) ≤ G.ℓ n) :
    Poly (expansionWord (expansionOfWord (normalizedWord G d))) := by
  obtain ⟨ht,hℓ,hA,M,hM,h⟩ := hG
  have hnorm := funext (normMachine_exact G d hd hseed M (fun n w hw => (h n w hw).1))
  have hl := normalizedWord_length G d hd hseed hout (fun n w hw => (h n w hw).2)
  rw [expansionOfWord_exact _ hl, ← hnorm]
  exact poly_normMachine d _ _ (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable ht.2)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM)

end PPSLattice.HILLBridge

namespace PPSLattice.HybridAverages

private theorem bool_mass_sum (p : PMF Bool) : (p true).toReal+(p false).toReal = 1 := by
  have ht := p.tsum_coe
  rw [tsum_fintype,Fintype.univ_bool] at ht
  simp only [Finset.sum_pair (by decide : true ≠ false)] at ht
  have h := congrArg ENNReal.toReal ht
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), ENNReal.toReal_one] at h
  exact h

theorem bind_true_bool (p : PMF Bool) (q : Bool → PMF Bool) :
    ((p.bind q) true).toReal =
      (p true).toReal*(q true true).toReal + (p false).toReal*(q false true).toReal := by
  rw [PMF.bind_apply,tsum_fintype,Fintype.univ_bool]
  simp only [Finset.sum_pair (by decide : true ≠ false)]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  simp only [ENNReal.toReal_mul]

/-- Use one independent trial from each reference distribution to align the
distinguishing sign without nonuniform advice. When they agree, output a fair bit. -/
noncomputable def align (P Q candidate : PMF Bool) : PMF Bool :=
  P.bind fun a => Q.bind fun b =>
    if a = b then PMF.uniformOfFintype Bool
    else candidate.map (fun x => if a then x else !x)

private theorem not_mass (p : PMF Bool) : (p.map not) true = p false := by
  rw [PMF.map_apply,tsum_fintype,Fintype.univ_bool]
  simp [Finset.sum_pair (by decide : true ≠ false)]

/-- With two reference samples, the signed output gap is the square of the original
gap. An average over polynomially many parameter values therefore cannot cancel. -/
theorem align_gap (P Q : PMF Bool) :
    ((align P Q P) true).toReal - ((align P Q Q) true).toReal =
      ((P true).toReal-(Q true).toReal)^2 := by
  unfold align
  simp only [bind_true_bool]
  have hid (p : PMF Bool) : p.map (fun x : Bool => x) = p := PMF.map_id _
  simp only [Bool.true_eq_false, Bool.false_eq_true, if_false, if_true, hid, not_mass]
  have hP := bool_mass_sum P
  have hQ := bool_mass_sum Q
  have ha : (P false).toReal = 1-(P true).toReal := by linarith
  have hb : (Q false).toReal = 1-(Q true).toReal := by linarith
  rw [ha,hb]
  ring

end PPSLattice.HybridAverages

namespace PPSLattice.HILLBridge

open HILL.PRG

/-- Read the last decision bit of one mission adversary activation. -/
noncomputable def acceptMission (A : RestrictedDec.Adversary) (width : ℕ) (y : Str) : PMF Bool :=
  (A.activate width [] y).map fun r => r.2.headD false

/-- Apply the mission distinguisher to prefixes of the long real challenge law. -/
noncomputable def acceptLongReal (G : FunEns) (A : RestrictedDec.Adversary)
    (n width : ℕ) : PMF Bool :=
  (AvgPHETH.uniformDist (G.t n)).bind fun seed =>
    acceptMission A width ((G.f 0 n seed).take (2*(width+1)))

/-- Apply the mission distinguisher to prefixes of the long uniform law. -/
noncomputable def acceptLongIdeal (G : FunEns) (A : RestrictedDec.Adversary)
    (n width : ℕ) : PMF Bool :=
  (AvgPHETH.uniformDist (G.ℓ n)).bind fun y =>
    acceptMission A width (y.take (2*(width+1)))

/-- The average sign-aligned test over the reindex fiber, with a fair result outside
the fiber. Both reference samples are independent of the actual challenge. -/
noncomputable def signAlignedReindex (G : FunEns) (d : ℕ) (A : RestrictedDec.Adversary)
    (n : ℕ) (candidate : PMF Str) : PMF Bool :=
  (PMF.uniformOfFintype (Fin (2^(seedCap d (n+1)).size))).bind fun choose =>
    let width := choose.val
    if seedCap d 0 ≤ width ∧ seedParameter d width = n then
      HybridAverages.align (acceptLongReal G A n width) (acceptLongIdeal G A n width)
        (candidate.bind fun y => acceptMission A width (y.take (2*(width+1))))
    else PMF.uniformOfFintype Bool

/-- Average sign-alignment removes cancellation between different widths in one fiber.
Every valid width contributes its squared distinguishing gap with exactly the
dyadic sampling probability. -/
theorem signAlignedReindex_gap (G : FunEns) (d : ℕ) (A : RestrictedDec.Adversary)
    (n width : ℕ) (hwidth : width < 2^(seedCap d (n+1)).size)
    (hcap : seedCap d 0 ≤ width) (hidx : seedParameter d width = n) :
    let R := (AvgPHETH.uniformDist (G.t n)).map (G.f 0 n)
    let I := AvgPHETH.uniformDist (G.ℓ n)
    ((acceptLongReal G A n width true).toReal - (acceptLongIdeal G A n width true).toReal)^2 ≤
      ((2^(seedCap d (n+1)).size : ℕ) : ℝ) *
      (((signAlignedReindex G d A n R) true).toReal - ((signAlignedReindex G d A n I) true).toReal) := by
  let K := (seedCap d (n+1)).size
  let R := (AvgPHETH.uniformDist (G.t n)).map (G.f 0 n)
  let I := AvgPHETH.uniformDist (G.ℓ n)
  let f (w : ℕ) :=
    if seedCap d 0 ≤ w ∧ seedParameter d w = n then
      ((acceptLongReal G A n w true).toReal-(acceptLongIdeal G A n w true).toReal)^2
    else (0 : ℝ)
  have hsum :
      (((signAlignedReindex G d A n R) true).toReal - ((signAlignedReindex G d A n I) true).toReal) =
        (∑ j : Fin (2^K), f j.val) / ((2^K : ℕ) : ℝ) := by
    unfold signAlignedReindex
    rw [uniformFin_bind_mass,uniformFin_bind_mass,← sub_div,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only
    by_cases hc : seedCap d 0 ≤ j.val ∧ seedParameter d j.val = n
    · simp only [if_pos hc,f]
      have hRacc :
          (R.bind fun y => acceptMission A j.val (y.take (2*(j.val+1)))) =
            acceptLongReal G A n j.val := by
        unfold R
        rw [PMF.bind_map]
        rfl
      simp only [hRacc, I, acceptLongIdeal]
      exact HybridAverages.align_gap _ _
    · simp [f,hc]
  change _ ≤ ((2^K : ℕ) : ℝ) *
    (((signAlignedReindex G d A n R) true).toReal - ((signAlignedReindex G d A n I) true).toReal)
  rw [hsum]
  let index : Fin (2^K) := ⟨width,hwidth⟩
  have hQ : (0:ℝ) < ((2^K : ℕ) : ℝ) := by positivity
  have hsingle : f index.val ≤ ∑ j : Fin (2^K), f j.val :=
    Finset.single_le_sum (f := fun j : Fin (2^K) => f j.val)
      (fun j _ => by unfold f; split <;> positivity) (Finset.mem_univ index)
  have hNorm : ((2^K : ℕ) : ℝ)*(∑ j : Fin (2^K), f j.val)/((2^K : ℕ) : ℝ) =
      ∑ j : Fin (2^K), f j.val := by field_simp
  rw [← mul_div_assoc,hNorm]
  simpa [f,index,hcap,hidx] using hsingle

/-- The normalized word law uses a uniformly random seed prefix, which preserves the
exact reference acceptance law at any admissible width. -/
theorem normalizedWord_accept_real (G : FunEns) (d : ℕ) (A : RestrictedDec.Adversary)
    (width : ℕ) (hd : 0 < d) (hcap : seedCap d 0 ≤ width) (hSeed : ∀ n, G.t n ≤ seedCap d n) :
    ((AvgPHETH.uniformDist width).bind fun seed => acceptMission A width (normalizedWord G d seed)) =
      acceptLongReal G A (seedParameter d width) width := by
  let n := seedParameter d width
  let q : Str → PMF Bool := fun s => acceptMission A width ((G.f 0 n s).take (2*(width+1)))
  have hl : G.t n ≤ width := (hSeed n).trans (seedParameter_interval d width hd hcap).1
  calc
    _ = (AvgPHETH.uniformDist width).bind (q ∘ List.take (G.t n)) := by
      apply GarbRows.bind_congr_support
      intro w hw
      have hlen := GarbRows.uniform_length width w hw
      simp [normalizedWord, q,n,hlen,hcap]
    _ = _ := by
      rw [← PMF.bind_map,uniformDist_take hl]
      rfl

/-- The normalized ideal law is exactly uniform at the shorter mission output width. -/
theorem normalizedWord_accept_ideal (G : FunEns) (d : ℕ) (A : RestrictedDec.Adversary)
    (width : ℕ) (hd : 0 < d) (hcap : seedCap d 0 ≤ width)
    (hOut : ∀ n, 2*(seedCap d (n+1)+1) ≤ G.ℓ n) :
    acceptLongIdeal G A (seedParameter d width) width =
      (AvgPHETH.uniformDist (2*(width+1))).bind (acceptMission A width) := by
  let n := seedParameter d width
  have hi := (seedParameter_interval d width hd hcap).2
  have hO := hOut n
  have h : 2*(width+1) ≤ G.ℓ n := by
    change width < seedCap d (n+1) at hi
    omega
  unfold acceptLongIdeal
  change (AvgPHETH.uniformDist (G.ℓ n)).bind (acceptMission A width ∘ List.take (2*(width+1))) = _
  rw [← PMF.bind_map,uniformDist_take h]

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

/-- One mission decision, with a bounded unary clock for the requested security
parameter and an explicitly supplied tape. -/
def trial (M : Str → Str) (p : ℕ[X]) (clock : Str) (width : ℕ) (word coins : Str) : Bool :=
  let f := boundedReplicate clock width true ++ [false]
  let out := BeyondDS.untup (M (BeyondDS.tup [f,[],word,coins.take (p.eval width)]))
  ((out.getD 1 []).take (p.eval width)).headD false

abbrev TrialArgs := Str × ℕ × Str × Str

theorem poly_trial (M : Str → Str) (hM : Poly M) (p : ℕ[X]) :
    Poly (fun q : TrialArgs => trial M p q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  unfold trial
  dsimp only
  have hwidth : Poly (fun q : TrialArgs => q.2.1) := by fun_prop
  have hnum := Poly.comp (poly_eval_fixed p) hwidth
  have hc := Poly.comp poly_boundedReplicate (Poly.pair (Poly.fst : Poly (Prod.fst : TrialArgs → Str))
    (Poly.pair hwidth (OAI.MetricKMedian.Binary.Automatic.Poly.const true)))
  have hhead := Poly.comp Poly.list_append (Poly.pair hc (OAI.MetricKMedian.Binary.Automatic.Poly.const [false]))
  have hword : Poly (fun q : TrialArgs => q.2.2.1) := by fun_prop
  have hcoins : Poly (fun q : TrialArgs => q.2.2.2) := by fun_prop
  have hFair := Poly.comp poly_take (Poly.pair hcoins hnum)
  have htuple : Poly (fun q : TrialArgs =>
      [boundedReplicate q.1 q.2.1 true ++ [false],[],q.2.2.1,q.2.2.2.take (p.eval q.2.1)]) :=
    Poly.comp Poly.list_cons (Poly.pair hhead (Poly.comp Poly.list_cons
      (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const [])
        (Poly.comp Poly.list_cons (Poly.pair hword
          (Poly.comp Poly.list_cons (Poly.pair hFair (OAI.MetricKMedian.Binary.Automatic.Poly.const []))))))))
  have hdec := Poly.comp poly_untup (Poly.comp hM (Poly.comp poly_tup htuple))
  have hm := Poly.comp (poly_getD ([] : Str))
    (Poly.pair hdec (OAI.MetricKMedian.Binary.Automatic.Poly.const 1))
  have hd := Poly.comp poly_take (Poly.pair hm hnum)
  simpa only [List.headD_eq_head?_getD] using Poly.comp (Poly.list_head false) hd

theorem trial_exact (A : RestrictedDec.Adversary) (clock : Str) (width : ℕ) (word coins : Str)
    (hc : width ≤ clock.length) :
    trial A.f A.p clock width word coins =
      ((((BeyondDS.untup (A.f (BeyondDS.tup
        [encNat width,[],word,coins.take (A.p.eval width)]))).getD 1 []).take (A.p.eval width)).headD false) := by
  unfold trial
  rw [boundedReplicate_of_le _ _ _ hc]
  rfl

theorem trial_random (A : RestrictedDec.Adversary) (clock : Str) (width B : ℕ) (word : Str)
    (hc : width ≤ clock.length) (hB : A.p.eval width ≤ B) :
    (AvgPHETH.uniformDist B).map (trial A.f A.p clock width word) = acceptMission A width word := by
  have he : trial A.f A.p clock width word = fun coins =>
      ((((BeyondDS.untup (A.f (BeyondDS.tup
        [encNat width,[],word,coins.take (A.p.eval width)]))).getD 1 []).take (A.p.eval width)).headD false) := by
    funext coins
    exact trial_exact A clock width word coins hc
  rw [he]
  change (AvgPHETH.uniformDist B).map
    ((fun r : Str => (List.take (A.p.eval width)
      ((BeyondDS.untup (A.f (BeyondDS.tup [encNat width,[],word,r]))).getD 1 [])).headD false)
      ∘ List.take (A.p.eval width)) = _
  rw [← PMF.map_comp,uniformDist_take hB]
  unfold acceptMission RestrictedDec.Adversary.activate AvgPHETH.uniformDist
  rw [PMF.map_comp,PMF.map_comp]
  rfl

/-- Deterministic Boolean sign-alignment when its independent tie bit is explicit. -/
def pickSign (real ideal challenge tie : Bool) : Bool :=
  if real = ideal then tie else if real then challenge else !challenge

@[fun_prop] theorem poly_pickSign : Poly (fun p : Bool × Bool × Bool × Bool =>
    pickSign p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold pickSign
  have h (a b : Bool) : decide (a = b) = !(a ^^ b) := by cases a <;> cases b <;> decide
  have hx : Poly (fun p : Bool × Bool => xor p.1 p.2) :=
    ⟨OAI.MetricKMedian.Binary.PolyProgram.boolXor⟩
  have ha : Poly (fun p : Bool × Bool × Bool × Bool => (p.1,p.2.1)) := by fun_prop
  have ht : Poly (fun p : Bool × Bool × Bool × Bool => !(p.1 ^^ p.2.1)) :=
    Poly.comp Poly.bool_not (Poly.comp (f := fun x : Bool × Bool => x.1 ^^ x.2) hx ha)
  exact Poly.ite_prop (p := fun p : Bool × Bool × Bool × Bool => p.1=p.2.1)
    (by simpa only [h] using ht) (by fun_prop) (by fun_prop)

theorem pickSign_law (P Q C : PMF Bool) :
    (P.bind fun a => Q.bind fun b => C.bind fun x =>
      (PMF.uniformOfFintype Bool).map (pickSign a b x)) =
      HybridAverages.align P Q C := by
  unfold HybridAverages.align
  congr 1
  funext a
  congr 1
  funext b
  by_cases h : a=b
  · have hf (x : Bool) : pickSign a b x = id := by
      funext tie
      simp [pickSign,h]
    simp only [hf,PMF.map_id,PMF.bind_const,if_pos h]
  · have hf (x : Bool) : pickSign a b x = Function.const Bool (if a then x else !x) := by
      funext tie
      simp [pickSign,h]
    simp only [hf,PMF.map_const,if_neg h]
    rfl

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

open HILL.PRG

/-- One compiled trial chooses a key width, and obtains the two independent
reference decisions and actual decision using disjoint fair-coin blocks. -/
def reindexMachine (d : ℕ) (p : ℕ[X]) (T L G A : Str → Str) (w : Str) : Str :=
  let n := BeyondDS.decNat w
  let head := w.take (n+2)
  let clock := w.take n
  let t := (T clock).length
  let l := (L clock).length
  let upper := seedCap d (n+1)
  let budget := p.eval upper
  let packet := w.drop (n+2)
  let challenge := packet.take l
  let r0 := packet.drop l
  let width := decBin (r0.take upper.size)
  let r1 := r0.drop upper.size
  let refSeed := r1.take t
  let r2 := r1.drop t
  let refIdeal := r2.take l
  let r3 := r2.drop l
  let r4 := r3.drop budget
  let r5 := r4.drop budget
  let r6 := r5.drop budget
  let tie := r6.headD false
  if seedCap d n ≤ width ∧ width < upper then
    let wanted := 2*(width+1)
    let refReal := (G (head ++ refSeed)).take wanted
    let a := trial A p refIdeal width refReal (r3.take budget)
    let b := trial A p refIdeal width (refIdeal.take wanted) (r4.take budget)
    let c := trial A p refIdeal width (challenge.take wanted) (r5.take budget)
    [pickSign a b c tie]
  else [tie]

theorem poly_reindexMachine (d : ℕ) (p : ℕ[X]) (T L G A : Str → Str)
    (hT : Poly T) (hL : Poly L) (hG : Poly G) (hA : Poly A) :
    Poly (reindexMachine d p T L G A) := by
  unfold reindexMachine
  dsimp only
  let n := BeyondDS.decNat
  let U (w : Str) := w.take (n w)
  let t (w : Str) := (T (U w)).length
  let l (w : Str) := (L (U w)).length
  let upper (w : Str) := seedCap d (n w+1)
  let B (w : Str) := p.eval (upper w)
  let packet (w : Str) := w.drop (n w+2)
  let r0 (w : Str) := (packet w).drop (l w)
  let width (w : Str) := decBin ((r0 w).take (upper w).size)
  let r1 (w : Str) := (r0 w).drop (upper w).size
  let r2 (w : Str) := (r1 w).drop (t w)
  let I (w : Str) := (r2 w).take (l w)
  let r3 (w : Str) := (r2 w).drop (l w)
  let r4 (w : Str) := (r3 w).drop (B w)
  let r5 (w : Str) := (r4 w).drop (B w)
  let r6 (w : Str) := (r5 w).drop (B w)
  let wanted (w : Str) := 2*(width w+1)
  have hn : Poly n := BeyondDS.poly_decNat
  have hplus (f : Str → ℕ) (hf : Poly f) (k : ℕ) : Poly (fun w : Str => f w+k) :=
    Poly.comp (f := fun q : ℕ × ℕ => q.1+q.2) Poly.nat_add
      (Poly.pair hf (OAI.MetricKMedian.Binary.Automatic.Poly.const k))
  have htake (f : Str → Str) (k : Str → ℕ) (hf : Poly f) (hk : Poly k) :
      Poly (fun w : Str => (f w).take (k w)) :=
    Poly.comp poly_take (Poly.pair hf hk)
  have hdrop (f : Str → Str) (k : Str → ℕ) (hf : Poly f) (hk : Poly k) :
      Poly (fun w : Str => (f w).drop (k w)) :=
    Poly.comp poly_drop (Poly.pair hf hk)
  have hcap : Poly (seedCap d) := by
    let p : ℕ[X] := (X+2)^d
    have he : (fun n => p.eval n) = seedCap d := by funext n; simp [p,seedCap]
    exact he ▸ poly_eval_fixed p
  have hU : Poly U := htake id n Poly.identity hn
  have ht : Poly t := Poly.comp Poly.list_length (Poly.comp hT hU)
  have hl : Poly l := Poly.comp Poly.list_length (Poly.comp hL hU)
  have hupper : Poly upper := Poly.comp hcap (hplus n hn 1)
  have hB : Poly B := Poly.comp (poly_eval_fixed p) hupper
  have hhead : Poly (fun w : Str => w.take (n w+2)) :=
    htake id _ Poly.identity (hplus n hn 2)
  have hpacket : Poly packet := hdrop id _ Poly.identity (hplus n hn 2)
  have hchal := htake packet l hpacket hl
  have hr0 : Poly r0 := hdrop packet l hpacket hl
  have hbits : Poly (fun w : Str => (upper w).size) := Poly.comp poly_natSize hupper
  have hw : Poly width := Poly.comp poly_decBin (htake r0 _ hr0 hbits)
  have hr1 : Poly r1 := hdrop r0 _ hr0 hbits
  have hseed := htake r1 t hr1 ht
  have hr2 : Poly r2 := hdrop r1 t hr1 ht
  have hI : Poly I := htake r2 l hr2 hl
  have hr3 : Poly r3 := hdrop r2 l hr2 hl
  have hr4 : Poly r4 := hdrop r3 B hr3 hB
  have hr5 : Poly r5 := hdrop r4 B hr4 hB
  have hr6 : Poly r6 := hdrop r5 B hr5 hB
  have hTie : Poly (fun w : Str => (r6 w).headD false) := by
    simpa only [List.headD_eq_head?_getD] using Poly.comp (Poly.list_head false) hr6
  have hWanted : Poly wanted :=
    Poly.comp (f := fun q : ℕ × ℕ => q.1*q.2) Poly.nat_mul
      (Poly.pair (OAI.MetricKMedian.Binary.Automatic.Poly.const 2) (hplus width hw 1))
  have hReal := Poly.comp hG (Poly.comp Poly.list_append (Poly.pair hhead hseed))
  have hJudge (f r : Str → Str) (hf : Poly f) (hr : Poly r) :
      Poly (fun w : Str => trial A p (I w) (width w) ((f w).take (wanted w)) ((r w).take (B w))) :=
    Poly.comp (poly_trial A hA p)
      (Poly.pair hI (Poly.pair hw (Poly.pair (htake f wanted hf hWanted) (htake r B hr hB))))
  have ha := hJudge _ r3 hReal hr3
  have hb := hJudge I r4 hI hr4
  have hc := hJudge _ r5 hchal hr5
  have hres := Poly.comp poly_pickSign (Poly.pair ha (Poly.pair hb (Poly.pair hc hTie)))
  have hs (f : Str → Bool) (hf : Poly f) : Poly (fun w : Str => [f w]) :=
    Poly.comp Poly.list_cons (Poly.pair hf (OAI.MetricKMedian.Binary.Automatic.Poly.const ([] : Str)))
  have he (a b : ℕ) (c e : ℕ) :
      decide (a ≤ b ∧ c < e) = (decide (a ≤ b) && decide (c < e)) := by
    by_cases h₁ : a ≤ b <;> by_cases h₂ : c < e <;> simp [h₁,h₂]
  have hcond : Poly (fun w : Str => decide (seedCap d (n w) ≤ width w ∧ width w < upper w)) := by
    simp only [he]
    exact Poly.comp (f := fun q : Bool × Bool => q.1 && q.2) ⟨PolyProgram.boolAnd⟩
      (Poly.pair (Poly.comp Poly.nat_le (Poly.pair (Poly.comp hcap hn) hw))
        (Poly.comp Poly.nat_lt (Poly.pair hw hupper)))
  exact Poly.ite_prop (p := fun w : Str => seedCap d (n w) ≤ width w ∧ width w < upper w)
    hcond (hs _ hres) (hs _ hTie)

/-- The executable interval test for membership in the reindexing fiber. -/
theorem seedParameter_fiber (d n width : ℕ) (hd : 0 < d) :
    (seedCap d n ≤ width ∧ width < seedCap d (n+1)) ↔
    (seedCap d 0 ≤ width ∧ seedParameter d width = n) := by
  have hm : Monotone (seedCap d) := by
    intro i j hij
    unfold seedCap
    exact Nat.pow_le_pow_left (by omega) _
  constructor
  · rintro ⟨hlo,hhi⟩
    have h0 := (hm (Nat.zero_le n)).trans hlo
    refine ⟨h0, le_antisymm ?_ (seedParameter_tends d width n hd hlo)⟩
    have hFit := (seedParameter_interval d width hd h0).1
    by_contra h
    exact (Nat.not_lt_of_ge ((hm (by omega)).trans hFit)) hhi
  · rintro ⟨h0,hn⟩
    simpa only [hn] using seedParameter_interval d width hd h0

def reindexBudget (p : ℕ[X]) (d n : ℕ) : ℕ := p.eval (seedCap d (n+1))

def reindexCoins (F : FunEns) (p : ℕ[X]) (d n : ℕ) : ℕ :=
  (seedCap d (n+1)).size + F.t n + F.ℓ n + reindexBudget p d n +
    reindexBudget p d n + reindexBudget p d n + 1

theorem isPoly_of_cap (f : ℕ → ℕ) (c : ℕ) (h : ∀ n, f n ≤ seedCap c n) :
    IsPoly f := by
  refine ⟨3^c+c,fun n => (h n).trans ?_⟩
  by_cases h0 : n = 0
  · subst n
    have h' := Nat.pow_le_pow_left (show 2≤3 by decide) c
    have h'' : 3^c ≤ 3^c+c := Nat.le_add_right _ _
    exact h'.trans (h''.trans (Nat.le_add_left _ _))
  · have hn : 1 ≤ n := by omega
    unfold seedCap
    calc
      (n+2)^c ≤ (3*n)^c := Nat.pow_le_pow_left (by omega) _
      _ = 3^c*n^c := mul_pow _ _ _
      _ ≤ (3^c+c)*n^(3^c+c) := Nat.mul_le_mul (Nat.le_add_right _ _)
        (Nat.pow_le_pow_right hn (Nat.le_add_left _ _))
      _ ≤ _ := Nat.le_add_right _ _

private theorem reindex_isPoly_add (f g : ℕ → ℕ) (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n => f n+g n) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  let C := a+b
  refine ⟨C,?_⟩
  intro n
  have hfa := ha n
  have hgb := hb n
  by_cases h0 : n = 0
  · subst n
    by_cases hz : a = 0
    · simp [hz,C] at hfa ⊢
      omega
    · by_cases hz' : b = 0
      · simp [hz',C] at hgb ⊢
        omega
      · have hn : C ≠ 0 := by unfold C; omega
        simp [zero_pow hz,zero_pow hz',zero_pow hn] at hfa hgb ⊢
        unfold C
        omega
  · have hn : 1 ≤ n := by omega
    have hCa : a ≤ C := by unfold C; omega
    have hCb : b ≤ C := by unfold C; omega
    have hA := Nat.mul_le_mul_left a (Nat.pow_le_pow_right hn hCa)
    have hB := Nat.mul_le_mul_left b (Nat.pow_le_pow_right hn hCb)
    dsimp only [C] at hA hB
    simp only [C,Nat.add_mul]
    omega

theorem poly_nat_eval_cap (p : ℕ[X]) : ∃ d, ∀ n, p.eval n ≤ seedCap d n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨a,ha⟩ := hp
      obtain ⟨b,hb⟩ := hq
      let m := max a b
      refine ⟨m+1,fun n => ?_⟩
      have h₁ := (ha n).trans (Nat.pow_le_pow_right (show 1 ≤ n+2 by omega) (le_max_left a b))
      have h₂ := (hb n).trans (Nat.pow_le_pow_right (show 1 ≤ n+2 by omega) (le_max_right a b))
      unfold seedCap at h₁ h₂ ⊢
      rw [eval_add,pow_succ]
      have hh := Nat.mul_le_mul_left ((n+2)^m) (show 2 ≤ n+2 by omega)
      dsimp only [m] at hh ⊢
      omega
  | monomial m c =>
      refine ⟨m+c,fun n => ?_⟩
      rw [eval_monomial,seedCap,pow_add]
      rw [mul_comm c]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) m)
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) c))

private theorem shiftedSeedCap_le (d n : ℕ) : seedCap d (n+1) ≤ seedCap (2*d) n := by
  unfold seedCap
  rw [pow_mul]
  have h : n+1+2 ≤ (n+2)^2 := by nlinarith
  exact Nat.pow_le_pow_left h d

theorem reindexCoins_isPoly (F : FunEns) (p : ℕ[X]) (d : ℕ)
    (hT : PTimeParam F.t) (hL : PTimeParam F.ℓ) : IsPoly (reindexCoins F p d) := by
  obtain ⟨eT,_,ht⟩ := exists_seedCap _ hT
  obtain ⟨eL,_,hl⟩ := exists_seedCap _ hL
  obtain ⟨eP,hp⟩ := poly_nat_eval_cap p
  have hB : IsPoly (reindexBudget p d) := by
    apply isPoly_of_cap _ ((2*d+2)*eP)
    intro n
    apply (hp (seedCap d (n+1))).trans
    unfold seedCap
    rw [pow_mul]
    apply Nat.pow_le_pow_left _ eP
    have h := shiftedSeedCap_le d n
    unfold seedCap at h
    have hpow : 1 ≤ (n+2)^(2*d) := Nat.one_le_pow _ _ (by omega)
    rw [pow_add]
    have hthree : 3 ≤ (n+2)^2 :=
      (show 3 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_left (by omega) 2)
    have hm := Nat.mul_le_mul_left ((n+2)^(2*d)) hthree
    omega
  have hsize : IsPoly (fun n => (seedCap d (n+1)).size) :=
    isPoly_of_cap _ (2*d) (fun n => (size_le_budget _).trans (shiftedSeedCap_le d n))
  have hOne : HILL.PRG.IsPoly (fun _ => 1) := ⟨1,by simp⟩
  exact reindex_isPoly_add _ _ (reindex_isPoly_add _ _ (reindex_isPoly_add _ _
    (reindex_isPoly_add _ _ (reindex_isPoly_add _ _ (reindex_isPoly_add _ _ hsize (isPoly_of_cap _ eT ht))
      (isPoly_of_cap _ eL hl)) hB) hB) hB) hOne

/-- Uniform HILL adversary that implements the reindexing reduction. -/
noncomputable def liftReindex (F : FunEns) (d : ℕ) (A : RestrictedDec.Adversary)
    (hF : F.PTime (fun _ => 0)) (hA : A.Valid)
    (M : Str → Str) (hM : HILL.PRG.PolyTimeComputable M) : Adv where
  run := reindexMachine d A.p (lengthClock F.t) (lengthClock F.ℓ) M A.f
  polyTime := NativeTupleMachines.raw_of_poly (poly_reindexMachine d A.p _ _ _ _
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hF.1.2)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hF.2.1.2)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hM)
    (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hA))
  coins := reindexCoins F A.p d
  coinsPoly := reindexCoins_isPoly F A.p d hF.1 hF.2.1

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

open HILL.PRG

private theorem drop_block (b rs : Str) (k : ℕ) (hk : b.length=k) :
    (b++rs).drop k = rs := hk ▸ List.drop_left

private theorem reindexMachine_exact (F : FunEns) (d : ℕ) (A : RestrictedDec.Adversary)
    (M : Str → Str) (n : ℕ) (y choose seed ideal ra rb rc tie : Str)
    (hy : y.length = F.ℓ n) (hp : choose.length = (seedCap d (n+1)).size)
    (ht : seed.length = F.t n) (hl : ideal.length = F.ℓ n)
    (ha : ra.length = reindexBudget A.p d n) (hb : rb.length = reindexBudget A.p d n)
    (hc : rc.length = reindexBudget A.p d n)
    (hm : ∀ w, w.length = F.t n → M (encAdvice n 0 w) = F.f 0 n w) :
    let width := decBin choose
    let wanted := 2*(width+1)
    reindexMachine d A.p (lengthClock F.t) (lengthClock F.ℓ) M A.f
      (encAdvice n 0 (y++(choose++seed++ideal++ra++rb++rc++tie))) =
      if seedCap d n ≤ width ∧ width < seedCap d (n+1) then
        [pickSign (trial A.f A.p ideal width ((F.f 0 n seed).take wanted) ra)
          (trial A.f A.p ideal width (ideal.take wanted) rb)
          (trial A.f A.p ideal width (y.take wanted) rc) (tie.headD false)]
      else [tie.headD false] := by
  let payload := y++(choose++seed++ideal++ra++rb++rc++tie)
  let packet := encAdvice n 0 payload
  let head := encAdvice n 0 []
  have hh := header_length n
  have hClock : (packet.take n).length = n := by
    unfold packet
    rw [header_split,List.length_take,List.length_append,hh,Nat.min_eq_left (by omega)]
  have hhead : packet.take (n+2) = head := by
    unfold packet head
    rw [header_split,List.take_left' hh]
  have hpay : packet.drop (n+2) = payload := by
    unfold packet
    rw [header_split]
    exact drop_block _ _ _ hh
  have hT : (lengthClock F.t (packet.take n)).length = F.t n := by simp [lengthClock,hClock]
  have hL : (lengthClock F.ℓ (packet.take n)).length = F.ℓ n := by simp [lengthClock,hClock]
  have hExec : M (head++seed) = F.f 0 n seed := by
    unfold head
    rw [← header_split]
    exact hm seed ht
  change reindexMachine _ _ _ _ _ _ packet = _
  have hn : BeyondDS.decNat packet = n := header_decNat n payload
  have hpt : (choose++(seed++(ideal++(ra++(rb++(rc++tie)))))).take (seedCap d (n+1)).size = choose := List.take_left' hp
  have hpd : (choose++(seed++(ideal++(ra++(rb++(rc++tie)))))).drop (seedCap d (n+1)).size = seed++(ideal++(ra++(rb++(rc++tie)))) := List.drop_left' hp
  have htt : (seed++(ideal++(ra++(rb++(rc++tie))))).take (F.t n) = seed := List.take_left' ht
  have htd : (seed++(ideal++(ra++(rb++(rc++tie))))).drop (F.t n) = ideal++(ra++(rb++(rc++tie))) := List.drop_left' ht
  have hlt : (ideal++(ra++(rb++(rc++tie)))).take (F.ℓ n) = ideal := List.take_left' hl
  have hld : (ideal++(ra++(rb++(rc++tie)))).drop (F.ℓ n) = ra++(rb++(rc++tie)) := List.drop_left' hl
  have hat : (ra++(rb++(rc++tie))).take (A.p.eval (seedCap d (n+1))) = ra := List.take_left' ha
  have had : (ra++(rb++(rc++tie))).drop (A.p.eval (seedCap d (n+1))) = rb++(rc++tie) := List.drop_left' ha
  have hbt : (rb++(rc++tie)).take (A.p.eval (seedCap d (n+1))) = rb := List.take_left' hb
  have hbd : (rb++(rc++tie)).drop (A.p.eval (seedCap d (n+1))) = rc++tie := List.drop_left' hb
  have hct : (rc++tie).take (A.p.eval (seedCap d (n+1))) = rc := List.take_left' hc
  have hcd : (rc++tie).drop (A.p.eval (seedCap d (n+1))) = tie := List.drop_left' hc
  simp only [reindexMachine,hn,hhead,hpay,hT,hL,payload,List.append_assoc,List.take_left' hy,List.drop_left' hy,
    hpt,hpd,htt,htd,hlt,hld,hat,had,hbt,hbd,hct,hcd,hExec]

private theorem uniform_append_bind {α : Type} (a b : ℕ) (f : Str → PMF α) :
    (AvgPHETH.uniformDist (a+b)).bind f =
      (AvgPHETH.uniformDist a).bind fun x =>
        (AvgPHETH.uniformDist b).bind fun y => f (x++y) := by
  rw [← GarbRows.uniformDist_bind_append a b,PMF.bind_bind]
  simp only [PMF.bind_map,Function.comp_def]

private theorem uniform_append_map {α : Type} (a b : ℕ) (f : Str → α) :
    (AvgPHETH.uniformDist (a+b)).map f =
      (AvgPHETH.uniformDist a).bind fun x =>
        (AvgPHETH.uniformDist b).map fun y => f (x++y) := by
  rw [← GarbRows.uniformDist_bind_append a b,PMF.map_bind]
  simp only [PMF.map_comp,Function.comp_def]

private theorem head_one_uniform :
    (AvgPHETH.uniformDist 1).map (fun w => w.headD false) = PMF.uniformOfFintype Bool := by
  unfold AvgPHETH.uniformDist
  rw [PMF.map_comp]
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have he : (fun (w : Str) => w.headD false) ∘ List.ofFn = e := by
    funext r
    simp [e,Equiv.funUnique]
  rw [he,UniformCoins.map_equiv]

private theorem independentTape {α : Type} (q t l B : ℕ) (f : Str → α) :
    (AvgPHETH.uniformDist (q+t+l+B+B+B+1)).map f =
      (AvgPHETH.uniformDist q).bind fun cp =>
        (AvgPHETH.uniformDist t).bind fun st =>
          (AvgPHETH.uniformDist l).bind fun iz =>
            (AvgPHETH.uniformDist B).bind fun a =>
              (AvgPHETH.uniformDist B).bind fun b =>
                (AvgPHETH.uniformDist B).bind fun c =>
                  (AvgPHETH.uniformDist 1).map fun tie => f (cp++st++iz++a++b++c++tie) := by
  simp only [Nat.add_assoc,uniform_append_map,List.append_assoc]

private theorem decide_singleton_true (b : Bool) : decide ([b] = [true]) = b := by
  cases b <;> decide

private theorem flatten_refs (F : FunEns) (A : RestrictedDec.Adversary) (n width B : ℕ)
    (y : Str) (hl : width ≤ F.ℓ n) (hp : A.p.eval width ≤ B) :
    let wanted := 2*(width+1)
    ((AvgPHETH.uniformDist (F.t n)).bind fun s =>
      (AvgPHETH.uniformDist (F.ℓ n)).bind fun i =>
        (AvgPHETH.uniformDist B).bind fun a =>
          (AvgPHETH.uniformDist B).bind fun b =>
            (AvgPHETH.uniformDist B).bind fun c =>
              (AvgPHETH.uniformDist 1).map fun tie =>
                pickSign (trial A.f A.p i width ((F.f 0 n s).take wanted) a)
                  (trial A.f A.p i width (i.take wanted) b)
                  (trial A.f A.p i width (y.take wanted) c) (tie.headD false)) =
      HybridAverages.align (acceptLongReal F A n width) (acceptLongIdeal F A n width)
        (acceptMission A width (y.take wanted)) := by
  let wanted := 2*(width+1)
  let flip := PMF.uniformOfFintype Bool
  have hinner (s i : Str) (hi : i ∈ (AvgPHETH.uniformDist (F.ℓ n)).support) :
      ((AvgPHETH.uniformDist B).bind fun a =>
        (AvgPHETH.uniformDist B).bind fun b =>
          (AvgPHETH.uniformDist B).bind fun c =>
            (AvgPHETH.uniformDist 1).map fun tie =>
              pickSign (trial A.f A.p i width ((F.f 0 n s).take wanted) a)
                (trial A.f A.p i width (i.take wanted) b)
                (trial A.f A.p i width (y.take wanted) c) (tie.headD false)) =
      (acceptMission A width ((F.f 0 n s).take wanted)).bind fun a =>
        (acceptMission A width (i.take wanted)).bind fun b =>
          (acceptMission A width (y.take wanted)).bind fun c =>
            flip.map (pickSign a b c) := by
    have hlen := GarbRows.uniform_length _ _ hi
    have hw : width ≤ i.length := hlen ▸ hl
    dsimp only [flip]
    rw [← trial_random A i width B ((F.f 0 n s).take wanted) hw hp,
      ← trial_random A i width B (i.take wanted) hw hp,
      ← trial_random A i width B (y.take wanted) hw hp,
      ← head_one_uniform]
    simp only [PMF.bind_map,PMF.map_comp,Function.comp_def]

  simp only
  calc
    _ = (AvgPHETH.uniformDist (F.t n)).bind (fun s =>
        (AvgPHETH.uniformDist (F.ℓ n)).bind fun i =>
          (acceptMission A width ((F.f 0 n s).take wanted)).bind fun a =>
            (acceptMission A width (i.take wanted)).bind fun b =>
              (acceptMission A width (y.take wanted)).bind fun c => flip.map (pickSign a b c)) := by
        congr 1
        funext s
        exact GarbRows.bind_congr_support _ _ _ (hinner s)
    _ = _ := by
      rw [← pickSign_law]
      unfold acceptLongReal acceptLongIdeal
      simp only [PMF.bind_bind]
      congr 1
      funext s
      exact PMF.bind_comm (AvgPHETH.uniformDist (F.ℓ n))
        (acceptMission A width ((F.f 0 n s).take wanted)) _

/-- Exact fair-coin law of the executable challenge reduction. -/
theorem liftReindex_accept (F : FunEns) (d : ℕ) (A : RestrictedDec.Adversary)
    (hF : F.PTime (fun _ => 0)) (hA : A.Valid)
    (M : Str → Str) (hM : HILL.PRG.PolyTimeComputable M)
    (n : ℕ) (y : Str) (hy : y.length = F.ℓ n) (hd : 0 < d)
    (hOut : 2*(seedCap d (n+1)+1) ≤ F.ℓ n)
    (hm : ∀ w, w.length = F.t n → M (encAdvice n 0 w) = F.f 0 n w) :
    acceptLaw (liftReindex F d A hF hA M hM) n (fun _ => 0) y =
      signAlignedReindex F d A n (PMF.pure y) := by
  let q := (seedCap d (n+1)).size
  let B := reindexBudget A.p d n
  let decideRun := fun r => decide (reindexMachine d A.p (lengthClock F.t) (lengthClock F.ℓ)
    M A.f (encAdvice n 0 (y++r)) = [true])
  change (AvgPHETH.uniformDist (q+F.t n+F.ℓ n+B+B+B+1)).map decideRun = _
  rw [independentTape]
  let test (width : ℕ) :=
    if seedCap d n ≤ width ∧ width < seedCap d (n+1) then
      HybridAverages.align (acceptLongReal F A n width) (acceptLongIdeal F A n width)
        (acceptMission A width (y.take (2*(width+1))))
    else PMF.uniformOfFintype Bool
  calc
    _ = (AvgPHETH.uniformDist q).bind (test ∘ decBin) := by
      apply GarbRows.bind_congr_support
      intro cp hcp
      have hP : cp.length = q := GarbRows.uniform_length _ _ hcp
      let w := decBin cp
      have hlocal :
          ((AvgPHETH.uniformDist (F.t n)).bind fun st =>
            (AvgPHETH.uniformDist (F.ℓ n)).bind fun iz =>
              (AvgPHETH.uniformDist B).bind fun a =>
                (AvgPHETH.uniformDist B).bind fun b =>
                  (AvgPHETH.uniformDist B).bind fun c =>
                    (AvgPHETH.uniformDist 1).map fun tie => decideRun (cp++st++iz++a++b++c++tie)) =
          (AvgPHETH.uniformDist (F.t n)).bind (fun st =>
            (AvgPHETH.uniformDist (F.ℓ n)).bind fun iz =>
              (AvgPHETH.uniformDist B).bind fun a =>
                (AvgPHETH.uniformDist B).bind fun b =>
                  (AvgPHETH.uniformDist B).bind fun c =>
                    (AvgPHETH.uniformDist 1).map fun tie =>
                      if seedCap d n ≤ w ∧ w < seedCap d (n+1) then
                        pickSign (trial A.f A.p iz w ((F.f 0 n st).take (2*(w+1))) a)
                          (trial A.f A.p iz w (iz.take (2*(w+1))) b)
                          (trial A.f A.p iz w (y.take (2*(w+1))) c) (tie.headD false)
                      else tie.headD false) := by
        apply GarbRows.bind_congr_support
        intro st hst
        apply GarbRows.bind_congr_support
        intro iz hiz
        apply GarbRows.bind_congr_support
        intro a ha
        apply GarbRows.bind_congr_support
        intro b hb
        apply GarbRows.bind_congr_support
        intro c hc
        congr 1
        funext tie
        unfold decideRun
        rw [reindexMachine_exact F d A M n y cp st iz a b c tie hy hP
          (GarbRows.uniform_length _ _ hst) (GarbRows.uniform_length _ _ hiz)
          (GarbRows.uniform_length _ _ ha) (GarbRows.uniform_length _ _ hb)
          (GarbRows.uniform_length _ _ hc) hm]
        by_cases h : seedCap d n ≤ decBin cp ∧ decBin cp < seedCap d (n+1)
        · simp only [w,if_pos h,decide_singleton_true]
        · simp only [w,if_neg h,decide_singleton_true]
      rw [hlocal]
      change _ = test w
      by_cases hw : seedCap d n ≤ w ∧ w < seedCap d (n+1)
      · have hw' : w ≤ F.ℓ n := by have hcap := hw.2; omega
        have hbudget : A.p.eval w ≤ B := natPolynomial_eval_mono _ hw.2.le
        simp only [test,if_pos hw]
        exact flatten_refs F A n w B y hw' hbudget
      · simp only [test,if_neg hw,head_one_uniform,PMF.bind_const]
    _ = _ := by
      rw [← PMF.bind_map,uniform_decBin,PMF.bind_map]
      unfold signAlignedReindex
      congr 1
      funext cp
      simp only [test,Function.comp_apply, seedParameter_fiber d n cp.val hd,PMF.pure_bind]

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

open HILL.PRG

private theorem signAlignedReindex_bind (F : FunEns) (d : ℕ) (A : RestrictedDec.Adversary)
    (n : ℕ) (P : PMF Str) :
    (P.bind fun y => signAlignedReindex F d A n (PMF.pure y)) =
      signAlignedReindex F d A n P := by
  unfold signAlignedReindex
  rw [PMF.bind_comm P (PMF.uniformOfFintype (Fin (2^(seedCap d (n+1)).size)))]
  congr 1
  funext index
  dsimp only
  by_cases h : seedCap d 0 ≤ index.val ∧ seedParameter d index.val = n
  · simp only [if_pos h,PMF.pure_bind,HybridAverages.align]
    rw [PMF.bind_comm P (acceptLongReal F A n index.val)]
    congr 1
    funext a
    rw [PMF.bind_comm P (acceptLongIdeal F A n index.val)]
    congr 1
    funext b
    by_cases hab : a = b
    · simp [hab]
    · simp only [if_neg hab,PMF.map_bind]
  · simp [h]

private theorem reindexAdvantage (F : FunEns) (d : ℕ) (A : RestrictedDec.Adversary)
    (hF : F.PTime (fun _ => 0)) (hA : A.Valid)
    (M : Str → Str) (hM : HILL.PRG.PolyTimeComputable M)
    (n : ℕ) (hd : 0 < d) (hOut : 2*(seedCap d (n+1)+1) ≤ F.ℓ n)
    (hm : ∀ w, w ∈ Levin2003.cube (F.t n) →
      M (encAdvice n 0 w) = F.f 0 n w ∧ (F.f 0 n w).length = F.ℓ n) :
    let R := (AvgPHETH.uniformDist (F.t n)).map (F.f 0 n)
    let I := AvgPHETH.uniformDist (F.ℓ n)
    advantage (liftReindex F d A hF hA M hM) n (fun _ => 0) (F.ℓ n)
      (F.law (fun _ => 0) n) (uniformBits (F.ℓ n)) =
        |((signAlignedReindex F d A n R) true).toReal-((signAlignedReindex F d A n I) true).toReal| := by
  let R := (AvgPHETH.uniformDist (F.t n)).map (F.f 0 n)
  let I := AvgPHETH.uniformDist (F.ℓ n)
  let D := liftReindex F d A hF hA M hM
  let accept := acceptLaw D n (fun _ => 0)
  have hAccept (P : PMF Str) (hP : ∀ y ∈ P.support, y.length = F.ℓ n) :
      P.bind accept = signAlignedReindex F d A n P := by
    rw [← signAlignedReindex_bind]
    apply GarbRows.bind_congr_support
    intro y hy
    exact liftReindex_accept F d A hF hA M hM n y (hP y hy) hd hOut
      (fun w hw => (hm w (cube_of_length _ _ hw)).1)
  have hR : ∀ y ∈ R.support, y.length = F.ℓ n := by
    intro y hy
    obtain ⟨s,hs,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    exact (hm s (cube_of_length _ _ (GarbRows.uniform_length _ _ hs))).2
  have hI : ∀ y ∈ I.support, y.length = F.ℓ n := GarbRows.uniform_length _
  have hAdv := advantage_as_pmf D (fun _ => 0) F n (fun s hs => (hm s hs).2)
  change advantage D n (fun _ => 0) (F.ℓ n) (F.law (fun _ => 0) n)
    (uniformBits (F.ℓ n)) = _
  rw [hAdv]
  rw [← show R.bind accept = ((AvgPHETH.uniformDist (F.t n)).bind
    fun x => accept (F.f 0 n x)) by rw [PMF.bind_map]; rfl]
  change |((R.bind accept) true).toReal-((I.bind accept) true).toReal| = _
  rw [hAccept R hR,hAccept I hI]

private theorem reindex_cap_poly (d n : ℕ) (hn : 3 ≤ n) :
    seedCap d (n+1) ≤ n^(2*d) := by
  unfold seedCap
  rw [pow_mul]
  have h : n+1+2 ≤ n^2 := by
    have h2 := Nat.mul_le_mul_right n (show 2 ≤ n by omega)
    rw [pow_two]
    omega
  exact Nat.pow_le_pow_left h d

private theorem reindex_sample_poly (d n : ℕ) (hn : 3 ≤ n) :
    2^(seedCap d (n+1)).size ≤ n^(2*d+2) := by
  let cap := seedCap d (n+1)
  have hp : 0 < cap := Nat.pow_pos (show 0 < n+1+2 by omega)
  have hs : 0 < cap.size := Nat.size_pos.mpr hp
  have hi : 2^(cap.size-1) ≤ cap := Nat.lt_size.mp (by omega)
  have he : cap.size = (cap.size-1)+1 := by omega
  change 2^cap.size ≤ _
  calc
    2^cap.size = 2^(cap.size-1)*2 := by conv_lhs => rw [he,pow_succ]
    _ ≤ cap*2 := Nat.mul_le_mul_right 2 hi
    _ ≤ n^(2*d)*(n^2) := Nat.mul_le_mul (reindex_cap_poly d n hn)
      ((show 2≤3^2 by decide).trans (Nat.pow_le_pow_left hn 2))
    _ = _ := (pow_add _ _ _).symm

private theorem abs_le_inv_pow_reindexed (δ adv : ℝ) (n width d k : ℕ)
    (hn : 3 ≤ n) (hw : 0 < width) (hwidth : width ≤ n^(2*d))
    (hδ : δ^2 ≤ ((2^(seedCap d (n+1)).size : ℕ) : ℝ)*adv)
    (ha0 : 0 ≤ adv) (ha : adv ≤ 1/(n:ℝ)^(2*d+2+4*d*k)) :
    |δ| ≤ 1/(width:ℝ)^k := by
  have hN : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hW : (0:ℝ) < width := by exact_mod_cast hw
  have hpow : (0:ℝ) < (n:ℝ)^(4*d*k) := pow_pos hN _
  have hpow' : (0:ℝ) < (n:ℝ)^(2*d+2) := pow_pos hN _
  have hbound : ((2^(seedCap d (n+1)).size : ℕ) : ℝ) ≤ (n:ℝ)^(2*d+2) := by
    exact_mod_cast reindex_sample_poly d n hn
  have hcalc : δ^2 ≤ 1/(width:ℝ)^(k+k) := calc
    _ ≤ ((2^(seedCap d (n+1)).size : ℕ) : ℝ)*adv := hδ
    _ ≤ (n:ℝ)^(2*d+2) * (1/(n:ℝ)^(2*d+2+4*d*k)) :=
      mul_le_mul hbound ha ha0 hpow'.le
    _ = 1/(n:ℝ)^(4*d*k) := by
      rw [pow_add (n:ℝ) (2*d+2) (4*d*k)]
      field_simp
    _ ≤ 1/(width:ℝ)^(k+k) := by
      apply one_div_le_one_div_of_le (pow_pos hW _)
      have hbase : (width:ℝ) ≤ (n:ℝ)^(2*d) := by exact_mod_cast hwidth
      have hineq := pow_le_pow_left₀ hW.le hbase (k+k)
      rw [← pow_mul] at hineq
      convert hineq using 1 <;> ring
  have hpowW : (0:ℝ) < (width:ℝ)^k := pow_pos hW _
  have hsq : (1/(width:ℝ)^k)^2 = 1/(width:ℝ)^(k+k) := by
    rw [pow_add,div_pow,pow_two]
    ring
  rw [← hsq,← sq_abs] at hcalc
  nlinarith [abs_nonneg δ, (show (0:ℝ) < 1/(width:ℝ)^k by positivity)]

/-- Normalize arbitrary public polynomial HILL seed widths to a single mission
security parameter, with a quantitative uniform indistinguishability reduction. -/
theorem fixedExpansion_secure (F : FunEns) (hF : IsPRG F (fun _ => 0)) (d : ℕ) (hd : 0 < d)
    (hSeed : ∀ n, F.t n ≤ seedCap d n)
    (hOut : ∀ n, 2*(seedCap d (n+1)+1) ≤ F.ℓ n) :
    TwoKeyTree.ExpansionPseudorandom (expansionOfWord (normalizedWord F d)) := by
  let g := expansionOfWord (normalizedWord F d)
  intro A hA
  obtain ⟨hT,hL,hAdvice,M,hM,hMachine⟩ := hF.1
  have hExact : TwoKeyTree.expansionWord g = normalizedWord F d := by
    apply expansionOfWord_exact
    intro w
    exact normalizedWord_length F d hd hSeed hOut
      (fun n w hw => (hMachine n w hw).2) w
  rw [hExact]
  change NoisyOWMPC.Negligible (fun width =>
    |(((AvgPHETH.uniformDist width).bind fun seed => acceptMission A width
        (normalizedWord F d seed)) true).toReal -
     (((AvgPHETH.uniformDist (2*(width+1))).bind (acceptMission A width)) true).toReal|)
  refine ⟨fun _ => abs_nonneg _,?_⟩
  intro c hc
  let k := ⌈c⌉₊
  let D := liftReindex F d A hF.1 hA M hM
  obtain ⟨N,hN⟩ := hF.2.2 D (2*d+2+4*d*k)
  refine ⟨seedCap d (max N 3),?_⟩
  intro width hwidth
  let n := seedParameter d width
  have hn := seedParameter_tends d width _ hd hwidth
  have hn3 : 3 ≤ n := (le_max_right N 3).trans hn
  have hNn : N ≤ n := (le_max_left N 3).trans hn
  have hcap0 : seedCap d 0 ≤ width := by
    unfold seedCap at hwidth ⊢
    exact (Nat.pow_le_pow_left (show 0+2 ≤ max N 3+2 by omega) d).trans hwidth
  have hinter := (seedParameter_interval d width hd hcap0).2
  have hdir : width ≤ n^(2*d) := hinter.le.trans (reindex_cap_poly d n hn3)
  have hw : 0 < width := (Nat.pow_pos (show 0<2 by decide) : 0 < seedCap d 0).trans_le hcap0
  have hAreal := normalizedWord_accept_real F d A width hd hcap0 hSeed
  have hAideal := normalizedWord_accept_ideal F d A width hd hcap0 hOut
  dsimp only
  rw [hAreal,← hAideal]
  let δ := (acceptLongReal F A n width true).toReal-(acceptLongIdeal F A n width true).toReal
  let adv := advantage D n (fun _ => 0) (F.ℓ n) (F.law (fun _ => 0) n)
    (uniformBits (F.ℓ n))
  have hAdv := reindexAdvantage F d A hF.1 hA M hM n hd (hOut n) (hMachine n)
  have hs : width < 2^(seedCap d (n+1)).size := hinter.trans (Nat.lt_size_self _)
  have hg := signAlignedReindex_gap F d A n width hs hcap0 rfl
  have hδ : δ^2 ≤ ((2^(seedCap d (n+1)).size : ℕ) : ℝ)*adv := by
    unfold adv D
    rw [hAdv]
    exact hg.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  have ha : adv ≤ 1/(n:ℝ)^(2*d+2+4*d*k) := (hN n hNn).le
  have ha0 : 0 ≤ adv := abs_nonneg _
  have hK : c ≤ (k:ℝ) := Nat.le_ceil c
  calc
    |δ| ≤ 1/(width:ℝ)^k := abs_le_inv_pow_reindexed δ adv n width d k hn3 hw hdir hδ ha0 ha
    _ = (width:ℝ)^(-(k:ℝ)) := by
      rw [Real.rpow_neg (by positivity),Real.rpow_natCast,one_div]
    _ ≤ (width:ℝ)^(-c) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hw) (neg_le_neg hK)

end PPSLattice.HILLBridge

namespace PPSLattice.HILLBridge

open HILL.PRG

/-- A positive natural polynomial gives a public unary-computable HILL parameter. -/
private theorem ptimeParam_eval (p : ℕ[X]) (hp : ∀ n, 1 ≤ n → 0 < p.eval n) :
    PTimeParam (fun n => p.eval n) := by
  refine ⟨?_,?_⟩
  · obtain ⟨d,hd⟩ := poly_nat_eval_cap p
    let C : ℕ := 3^d+d+1
    have hC : 0 < C := Nat.succ_pos _
    refine ⟨C,hC,?_⟩
    intro n hn
    have hD : d ≤ C := (Nat.le_add_left d (3^d)).trans (Nat.le_succ _)
    have hE : 3^d ≤ C := (Nat.le_add_right (3^d) d).trans (Nat.le_succ _)
    have hnC : 1 ≤ C*n^C := Nat.mul_pos hC (Nat.pow_pos hn)
    have hEval : 1 ≤ p.eval n := hp n hn
    have hbound : p.eval n ≤ C*n^C := calc
      _ ≤ seedCap d n := hd n
      _ ≤ (3*n)^d := Nat.pow_le_pow_left (by omega) _
      _ = 3^d*n^d := mul_pow _ _ _
      _ ≤ C*n^C := Nat.mul_le_mul hE (Nat.pow_le_pow_right hn hD)
    have hR : (1:ℝ) ≤ ((C*n^C : ℕ):ℝ) := by exact_mod_cast hnC
    have hEp : (1:ℝ) ≤ ((p.eval n : ℕ) : ℝ) := by exact_mod_cast hEval
    have hbound' : ((p.eval n : ℕ):ℝ) ≤ ((C*n^C : ℕ):ℝ) := by exact_mod_cast hbound
    constructor
    · have hLow : 1/((C*n^C:ℕ):ℝ) ≤ ((p.eval n : ℕ) : ℝ) :=
        ((div_le_one (by linarith)).mpr hR).trans hEp
      simpa only [Nat.cast_mul,Nat.cast_pow,Real.rpow_natCast] using hLow
    · simpa only [Nat.cast_mul,Nat.cast_pow,Real.rpow_natCast] using hbound'
  · obtain ⟨f,hf,he⟩ := nativeUnaryClock p
    have hmap : OAI.MetricKMedian.Binary.Automatic.Poly (fun w : Str => (f w).map fun _ => true) :=
      OAI.MetricKMedian.Binary.Automatic.Poly.list_map (f := fun (_ : Str) (_ : Bool) => true)
        (OAI.MetricKMedian.Binary.Automatic.Poly.const true) hf
    exact NativeTupleMachines.raw_of_poly (by simpa [he,List.map_const'] using hmap)

/-- A uniform HILL pseudorandom generator suffices for the mission's exact
fixed-width binary seed expansion. The reduction preserves one uniform
adversary per experiment and does not assume advice about a successful width. -/
theorem fixed_expansion_of_hill_prg (G : FunEns) (hG : IsPRG G (fun _ => 0)) :
    ∃ g : TwoKeyTree.ExpansionFamily,
      QAlgorithms.Complexity.PolyTimeComputable (TwoKeyTree.expansionWord g) ∧ TwoKeyTree.ExpansionPseudorandom g := by
  obtain ⟨d,hd,hSeed⟩ := exists_seedCap G.t hG.1.1
  let p : ℕ[X] := 2*((X+3)^d+1)
  let calls (n : ℕ) := 2*(seedCap d (n+1)+1)
  have he : (fun n => p.eval n) = calls := by
    funext n
    simp [p,calls,seedCap,Nat.add_assoc]
  have hpos (n : ℕ) : 0 < calls n := by unfold calls; omega
  have hp : PTimeParam calls := he ▸ ptimeParam_eval p (fun n _ => by rw [congrFun he n]; exact hpos n)
  let H := stretchMany (stretchOne G) calls
  have hH : IsPRG H (fun _ => 0) :=
    stretchMany_isPRG (stretchOne G) (stretchOne_isPRG G hG) (fun n => rfl) calls hp (fun n _ => hpos n)
  have hT : ∀ n, H.t n ≤ seedCap d n := hSeed
  have hL : ∀ n, 2*(seedCap d (n+1)+1) ≤ H.ℓ n := by
    intro n
    change calls n ≤ (stretchOne G).t n + calls n
    omega
  exact ⟨expansionOfWord (normalizedWord H d),
    NativeTupleMachines.raw_of_poly (fixedExpansion_runtime H hH.1 d hd hT hL),
    fixedExpansion_secure H hH d hd hT hL⟩

end PPSLattice.HILLBridge

theorem solution (G : HILL.PRG.FunEns) (hG : HILL.PRG.IsPRG G (fun _ => 0)) :
    ∃ g : PPSLattice.TwoKeyTree.ExpansionFamily,
      QAlgorithms.Complexity.PolyTimeComputable (PPSLattice.TwoKeyTree.expansionWord g) ∧
      PPSLattice.TwoKeyTree.ExpansionPseudorandom g :=
  PPSLattice.HILLBridge.fixed_expansion_of_hill_prg G hG
