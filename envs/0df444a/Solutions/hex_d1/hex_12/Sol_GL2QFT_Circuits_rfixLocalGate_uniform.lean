-- Prove2me | solution 1 for GL2QFT.Circuits.rfixLocalGate_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T02:01:51.593823+00:00
-- url     : https://prove2.me/submissions/2945f59c-0b21-495c-a57b-295a82f1beee

import Definitions.hex_f8.hex_28.Def_GL2QFT_Circuits_LabelFixing
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_0c.hex_f8.Thm_GL2QFT_Circuits_sk_uniform_u2
import Theorems.hex_24.hex_30.Thm_GL2QFT_Circuits_uniformlyImplementsOn_branch

-- The binary parsers and integer-square-root program adapt the verified Prove2Me
-- proofs of fieldWidths_poly and sk_uniform_u2 (Apache-2.0).
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.LabelFixing QAlgorithms QAlgorithms.Complexity
namespace FixingGateSynthesis
namespace Width
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open Polynomial

inductive ParseState
  | pStart | pBit | pEnd | rStart | rBit | done
  deriving DecidableEq

instance : Fintype ParseState :=
  ⟨{.pStart, .pBit, .pEnd, .rStart, .rBit, .done}, by intro s; cases s <;> simp⟩

def parsePR : Transducer where
  Q := ParseState
  initial := .pStart
  next q b := match q with
    | .pStart => if b then (.pBit, []) else (.pEnd, [false])
    | .pBit => (.pStart, [true, b])
    | .pEnd => (.rStart, [])
    | .rStart => if b then (.rBit, []) else (.done, [])
    | .rBit => (.rStart, [b])
    | .done => (.done, [])
  finish q := match q with
    | .pStart => [false]
    | .pBit => [false]
    | _ => []

def parseP : List Bool → List Bool × List Bool
  | true :: b :: xs => let res := parseP xs; (b :: res.1, res.2)
  | false :: _ :: xs => ([], xs)
  | _ => ([], [])

def parseR : List Bool → List Bool
  | true :: b :: xs => b :: parseR xs
  | _ => []

lemma parsePR_done (xs : List Bool) : parsePR.run .done xs = [] := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      change (parsePR.next .done b).2 ++ parsePR.run (parsePR.next .done b).1 xs = []
      simpa [parsePR] using ih

lemma parsePR_rStart (xs : List Bool) : parsePR.run .rStart xs = parseR xs := by
  match xs with
  | [] => rfl
  | [false] =>
      change [] ++ parsePR.run .done [] = []
      rw [parsePR_done]
      rfl
  | [true] => rfl
  | false :: b :: xs' =>
      change [] ++ parsePR.run .done (b :: xs') = []
      rw [parsePR_done]
      rfl
  | true :: b :: xs' =>
      change [] ++ ([b] ++ parsePR.run .rStart xs') = b :: parseR xs'
      rw [parsePR_rStart xs']
      rfl
termination_by xs.length

lemma parsePR_pStart (xs : List Bool) :
    parsePR.run .pStart xs = encodePair id id ((parseP xs).1, parseR (parseP xs).2) := by
  match xs with
  | [] => rfl
  | [false] => rfl
  | [true] => rfl
  | false :: b :: xs' =>
      change [false] ++ ([] ++ parsePR.run .rStart xs') = quote [] ++ parseR xs'
      rw [parsePR_rStart xs']
      rfl
  | true :: b :: xs' =>
      change [] ++ ([true, b] ++ parsePR.run .pStart xs') =
        quote (b :: (parseP xs').1) ++ parseR (parseP xs').2
      rw [parsePR_pStart xs']
      rfl
termination_by xs.length

lemma parseP_fst_length (xs : List Bool) : (parseP xs).1.length ≤ xs.length := by
  match xs with
  | [] => simp [parseP]
  | [_] => simp [parseP]
  | false :: _ :: _ => simp [parseP]
  | true :: b :: xs' =>
      have ih := parseP_fst_length xs'
      simp only [parseP, List.length_cons]
      omega
termination_by xs.length

lemma parseP_encBin_bits (bs tail : List Bool) :
    parseP ((bs.flatMap (fun β => [true, β]) ++ [false, false]) ++ tail) = (bs, tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simpa [List.flatMap_cons, List.append_assoc, parseP] using
        congrArg (fun p => (b :: p.1, p.2)) ih

lemma parseR_encBin_bits (bs tail : List Bool) :
    parseR ((bs.flatMap (fun β => [true, β]) ++ [false, false]) ++ tail) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simpa [List.flatMap_cons, List.append_assoc, parseR] using congrArg (List.cons b) ih

lemma parseP_encBin (m : ℕ) (tail : List Bool) :
    parseP (LocalHamiltonian.encBin m ++ tail) = (m.bits, tail) :=
  parseP_encBin_bits m.bits tail

lemma parseR_encBin (m : ℕ) (tail : List Bool) :
    parseR (LocalHamiltonian.encBin m ++ tail) = m.bits :=
  parseR_encBin_bits m.bits tail

def pVal (xs : List Bool) : ℕ := Word.value (parseP xs).1
def rVal (xs : List Bool) : ℕ := Word.value (parseR (parseP xs).2)

lemma pVal_encData (D : FieldData) : pVal D.encData = D.p := by
  unfold pVal FieldData.encData
  simp only [List.append_assoc]
  rw [parseP_encBin, Word.value_bits]

lemma rVal_encData (D : FieldData) : rVal D.encData = D.r := by
  unfold rVal FieldData.encData
  simp only [List.append_assoc]
  rw [parseP_encBin, parseR_encBin, Word.value_bits]

lemma flatMap_encBin_length (ls : List ℕ) (g : ℕ → ℕ) :
    ls.length ≤ (ls.flatMap fun j => LocalHamiltonian.encBin (g j)).length := by
  induction ls with
  | nil => simp
  | cons x ls ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        LocalHamiltonian.encBin] at ih ⊢
      omega

lemma r_le_encData_length (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h := flatMap_encBin_length (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  rw [List.length_range] at h
  simp only [List.length_append]
  omega

lemma pVal_bits_length (xs : List Bool) : (pVal xs).bits.length ≤ xs.length :=
  (Word.bits_value_length (parseP xs).1).trans (parseP_fst_length xs)

noncomputable def parseNatPairProg :
    PolyProgram id (encodePair Nat.bits Nat.bits) (fun xs => (pVal xs, rVal xs)) :=
  (parsePR.program.recode id (fun _ => rfl) parsePR_pStart).comp
    (PolyProgram.product PolyProgram.toBits PolyProgram.toBits)

@[fun_prop] theorem parseNatPair_poly : Automatic.Poly (fun xs : List Bool => (pVal xs, rVal xs)) :=
  ⟨(BooleanLists.unpackProgram.comp parseNatPairProg).congr _ (fun _ => rfl)⟩

@[fun_prop] theorem pVal_poly : Automatic.Poly pVal :=
  Automatic.Poly.comp (f := Prod.fst) Automatic.Poly.fst parseNatPair_poly

@[fun_prop] theorem rVal_poly : Automatic.Poly rVal :=
  Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd parseNatPair_poly

@[fun_prop] theorem nat_size_poly : Automatic.Poly Nat.size := ⟨PolyProgram.natSize⟩

def powStep (st : ℕ × (ℕ × ℕ)) (_ : Bool) : ℕ × (ℕ × ℕ) :=
  if st.2.1 = 0 then st else (st.1, (st.2.1 - 1, st.2.2 * st.1))

@[fun_prop] theorem powStep_poly :
    Automatic.Poly (fun x : (ℕ × (ℕ × ℕ)) × Bool => powStep x.1 x.2) := by
  unfold powStep
  exact Automatic.Poly.ite_prop
    (Automatic.Poly.nat_eq_comp
      (Automatic.Poly.comp (f := Prod.fst) Automatic.Poly.fst
        (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd Automatic.Poly.fst))
      (Automatic.Poly.const 0))
    (by fun_prop) (by fun_prop)

lemma powStep_fold_eq (ls : List Bool) (p2 r acc : ℕ) :
    ls.foldl (fun st a => powStep st a) (p2, r, acc) =
      (p2, r - ls.length, acc * p2 ^ min r ls.length) := by
  induction ls generalizing r acc with
  | nil => simp
  | cons a ls ih =>
      simp only [List.foldl_cons, List.length_cons]
      cases r with
      | zero =>
          have h0 : powStep (p2, 0, acc) a = (p2, 0, acc) := rfl
          rw [h0]
          simpa using ih 0 acc
      | succ r' =>
          have h1 : powStep (p2, r' + 1, acc) a = (p2, r', acc * p2) := by simp [powStep]
          rw [h1, ih r' (acc * p2)]
          have hmin : min (r' + 1) (ls.length + 1) = min r' ls.length + 1 := by omega
          rw [hmin, pow_succ']
          simp [mul_assoc]

lemma powStep_fold_bound (pre : List Bool) (st : ℕ × (ℕ × ℕ)) :
    let res := pre.foldl (fun s a => powStep s a) st
    res.1 = st.1 ∧ res.2.1 ≤ st.2.1 ∧
      res.2.2.bits.length ≤ st.2.2.bits.length + pre.length * st.1.bits.length := by
  induction pre generalizing st with
  | nil => simp
  | cons a pre ih =>
      simp only [List.foldl_cons, List.length_cons]
      by_cases hz : st.2.1 = 0
      · have h0 : powStep st a = st := by simp [powStep, hz]
        rw [h0]
        have h := ih st
        exact ⟨h.1, h.2.1, h.2.2.trans (by nlinarith)⟩
      · have h1 : powStep st a = (st.1, (st.2.1 - 1, st.2.2 * st.1)) := by simp [powStep, hz]
        rw [h1]
        have h := ih (st.1, (st.2.1 - 1, st.2.2 * st.1))
        have hm := NatBinary.mul_length st.2.2 st.1
        refine ⟨h.1, h.2.1.trans (Nat.sub_le _ _), ?_⟩
        calc
          (pre.foldl (fun s a => powStep s a) (st.1, st.2.1 - 1, st.2.2 * st.1)).2.2.bits.length
              ≤ (st.2.2 * st.1).bits.length + pre.length * st.1.bits.length := h.2.2
          _ ≤ (st.2.2.bits.length + st.1.bits.length) + pre.length * st.1.bits.length :=
              Nat.add_le_add_right hm _
          _ = st.2.2.bits.length + (pre.length + 1) * st.1.bits.length := by
              rw [Nat.add_mul, one_mul]; omega

noncomputable def powFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (encodePair Nat.bits (encodePair Nat.bits Nat.bits)))
      (encodePair Nat.bits (encodePair Nat.bits Nat.bits))
      (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl (fun s a => powStep s a) x.2) := by
  refine PolyProgram.listFold powStep_poly.program false (X + X ^ 2) (fun as st pre suf he => ?_)
  have hb := powStep_fold_bound pre st
  have hlen := NatBinary.length_mono hb.2.1
  have hpre : pre.length ≤ (encodeList encodeBool as).length := by
    have h1 : pre.length ≤ as.length := by rw [he, List.length_append]; omega
    exact h1.trans (EncodedList.length_le encodeBool as)
  let N := (encodePair (encodeList encodeBool) (encodePair Nat.bits (encodePair Nat.bits Nat.bits)) (as, st)).length
  have hN_list : (encodeList encodeBool as).length ≤ N := by
    simp only [N, encodePair_length]; omega
  have hN_st : (encodePair Nat.bits (encodePair Nat.bits Nat.bits) st).length ≤ N := by
    simp only [N, encodePair_length]; omega
  have hst1 : st.1.bits.length ≤ N := by
    have h0 : st.1.bits.length ≤ (encodePair Nat.bits (encodePair Nat.bits Nat.bits) st).length := by
      simp only [encodePair_length]; omega
    exact h0.trans hN_st
  have hmul : pre.length * st.1.bits.length ≤ N ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (hpre.trans hN_list) hst1
  change (encodePair Nat.bits (encodePair Nat.bits Nat.bits) (pre.foldl (fun s a => powStep s a) st)).length ≤
    (X + X ^ 2).eval N
  simp only [eval_add, eval_X, eval_pow]
  simp only [encodePair_length, hb.1]
  have h_res22 := hb.2.2
  simp only [encodePair_length] at hN_st
  omega

@[fun_prop] theorem powFold_poly :
    Automatic.Poly (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl (fun s a => powStep s a) x.2) :=
  ⟨powFoldProg⟩

def q2Raw (xs : List Bool) : ℕ :=
  (xs.foldl (fun s a => powStep s a) (pVal xs * pVal xs, rVal xs, 1)).2.2

@[fun_prop] theorem q2Raw_poly : Automatic.Poly q2Raw := by
  unfold q2Raw
  exact Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
    (Automatic.Poly.comp (f := Prod.snd) Automatic.Poly.snd
      (Automatic.Poly.comp powFold_poly
        (Automatic.Poly.pair Automatic.Poly.identity
          (Automatic.Poly.pair
            (Automatic.Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) Automatic.Poly.nat_mul
              (Automatic.Poly.pair pVal_poly pVal_poly))
            (Automatic.Poly.pair rVal_poly (Automatic.Poly.const 1))))))

lemma q2Raw_eq (xs : List Bool) : q2Raw xs = (pVal xs * pVal xs) ^ min (rVal xs) xs.length := by
  unfold q2Raw
  rw [powStep_fold_eq, one_mul]

lemma q2Raw_encData (D : FieldData) : q2Raw D.encData = D.q ^ 2 := by
  rw [q2Raw_eq, pVal_encData, rVal_encData, min_eq_left (r_le_encData_length D)]
  unfold FieldData.q
  ring
end Width
namespace Num
open scoped BigOperators
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic OAI.MetricKMedian.Binary.Automatic.Poly
open Polynomial

@[fun_prop] theorem int_add : Poly (fun x : ℤ × ℤ => x.1 + x.2) := ⟨PolyProgram.intAdd⟩
@[fun_prop] theorem int_sub : Poly (fun x : ℤ × ℤ => x.1 - x.2) := ⟨PolyProgram.intSub⟩
@[fun_prop] theorem int_mul : Poly (fun x : ℤ × ℤ => x.1 * x.2) := ⟨PolyProgram.intMul⟩
@[fun_prop] theorem int_neg : Poly (fun x : ℤ => -x) := ⟨PolyProgram.intNeg⟩
@[fun_prop] theorem int_abs : Poly Int.natAbs := ⟨PolyProgram.intAbs⟩
@[fun_prop] theorem int_ofNat : Poly (fun n : ℕ => (n : ℤ)) := ⟨PolyProgram.intOfNat⟩
@[fun_prop] theorem int_lt : Poly (fun x : ℤ × ℤ => decide (x.1 < x.2)) := ⟨PolyProgram.intLT⟩
@[fun_prop] theorem int_eq : Poly (fun x : ℤ × ℤ => decide (x.1 = x.2)) := ⟨PolyProgram.intEQ⟩
@[fun_prop] theorem int_lt_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x < g x)) := Poly.comp int_lt (Poly.pair hf hg)
@[fun_prop] theorem int_le_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x ≤ g x)) := by
  have h : (fun x => decide (f x ≤ g x)) = fun x => !(decide (g x < f x)) := by
    funext x; by_cases hlt : f x ≤ g x
    · simp [hlt, not_lt.mpr hlt]
    · simp [hlt, not_le.mp hlt]
  rw [h]; exact Poly.comp Poly.bool_not (int_lt_comp hg hf)
@[fun_prop] theorem int_eq_comp {α : Type} [Coding α] {f g : α → ℤ} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => decide (f x = g x)) := Poly.comp int_eq (Poly.pair hf hg)
@[fun_prop] theorem nat_div : Poly (fun x : ℕ × ℕ => x.1 / x.2) := ⟨PolyProgram.natDiv⟩
@[fun_prop] theorem nat_mod : Poly (fun x : ℕ × ℕ => x.1 % x.2) := ⟨PolyProgram.natMod⟩
@[fun_prop] theorem list_reverse {α : Type} [Coding α] [Inhabited α] :
    Poly (List.reverse : List α → List α) := ⟨PolyProgram.listReverse enc default⟩
@[fun_prop] theorem list_drop {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.drop x.2) := ⟨PolyProgram.listDrop enc default⟩
@[fun_prop] theorem list_take {α : Type} [Coding α] [Inhabited α] :
    Poly (fun x : List α × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake enc default⟩
@[fun_prop] theorem word_value_poly : Poly Word.value := ⟨BooleanLists.valueProgram⟩
@[fun_prop] theorem nat_asList_poly : Poly Nat.bits := ⟨PolyProgram.natAsList⟩

lemma enc_pair_len {α β : Type} [Coding α] [Coding β] (a : α) (b : β) :
    (enc (a, b)).length = 2 * (enc a).length + 1 + (enc b).length :=
  encodePair_length enc enc (a, b)

lemma enc_bool_len (b : Bool) : (enc b).length = 1 := rfl

lemma enc_nat_len (n : ℕ) : (enc n).length = n.bits.length := rfl

lemma enc_int_len (z : ℤ) : (enc z).length = 3 + z.natAbs.bits.length :=
  Signed.encode_length z

/-! ### splitFun -/

def splitStep (st : ℕ × (List Bool × List Bool)) (b : Bool) : ℕ × (List Bool × List Bool) :=
  if st.1 = 0 then (if b then 3 else 1, st.2)
  else if st.1 = 1 then (if b then (1, (true :: st.2.1, st.2.2)) else (2, (st.2.1, false :: st.2.2)))
  else if st.1 = 2 then (2, (st.2.1, b :: st.2.2))
  else st

@[fun_prop] theorem splitStep_poly :
    Poly (fun x : (ℕ × (List Bool × List Bool)) × Bool => splitStep x.1 x.2) := by
  unfold splitStep
  fun_prop

noncomputable def splitFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (List Bool × List Bool))))
      (enc (α := ℕ × (List Bool × List Bool)))
      (fun x : List Bool × (ℕ × (List Bool × List Bool)) => x.1.foldl splitStep x.2) := by
  refine PolyProgram.listFoldLinear splitStep_poly.program false 10 (fun st a => ?_)
  have henc : ∀ (n : ℕ) (p : List Bool × List Bool),
      (enc (n, p)).length = 2 * n.bits.length + 1 + (2 * (enc p.1).length + 1 + (enc p.2).length) := by
    intro n p; simp only [enc, Coding.encode, encodePair_length]
  rcases st with ⟨ph, ⟨xs, ys⟩⟩
  change (enc (splitStep (ph, (xs, ys)) a)).length ≤
    (enc (ph, (xs, ys))).length + 10 * (2 * (enc a).length + 1)
  have hb : (enc a).length = 1 := rfl
  have h0 : (0 : ℕ).bits.length = 0 := rfl
  have h1 : (1 : ℕ).bits.length = 1 := rfl
  have h2 : (2 : ℕ).bits.length = 2 := rfl
  have h3 : (3 : ℕ).bits.length = 2 := rfl
  have hcon : ∀ (x : Bool) (zs : List Bool), (enc (x :: zs)).length = 2 * 1 + 1 + (enc zs).length :=
    fun x zs => EncodedList.cons_length encodeBool x zs
  by_cases c0 : ph = 0
  · cases a <;> simp [splitStep, c0, henc, h3, hb] <;> try omega
  · by_cases c1 : ph = 1
    · cases a <;> simp [splitStep, c1, henc, h2, hcon, hb] <;> try omega
    · by_cases c2 : ph = 2
      · simp [splitStep, c2, henc, h2, hcon, hb]; omega
      · simp [splitStep, c0, c1, c2]

@[fun_prop] theorem splitFold_poly :
    Poly (fun x : List Bool × (ℕ × (List Bool × List Bool)) => x.1.foldl splitStep x.2) :=
  ⟨splitFoldProg⟩

@[fun_prop] theorem splitFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (List Bool × List Bool)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl splitStep (init x)) :=
  Poly.comp splitFold_poly (Poly.pair hxs hinit)

def splitFun (s : List Bool) : List Bool × List Bool :=
  (s.reverse.foldl splitStep (0, ([], []))).2

@[fun_prop] theorem splitFun_poly : Poly splitFun := by
  unfold splitFun; fun_prop

lemma splitStep_rep_true (k : ℕ) (xs ys : List Bool) :
    (List.replicate k true).foldl splitStep (1, (xs, ys)) = (1, (List.replicate k true ++ xs, ys)) := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
      calc (List.replicate (k + 1) true).foldl splitStep (1, (xs, ys))
          = (List.replicate k true).foldl splitStep (1, (true :: xs, ys)) := by
            simp [List.replicate_succ, List.foldl_cons, splitStep]
        _ = (1, (List.replicate k true ++ (true :: xs), ys)) := ih (true :: xs)
        _ = (1, (List.replicate (k + 1) true ++ xs, ys)) := by
            rw [List.replicate_succ', List.append_assoc, List.singleton_append]

lemma splitStep_phase2 (ps xs ys : List Bool) :
    ps.foldl splitStep (2, (xs, ys)) = (2, (xs, ps.reverse ++ ys)) := by
  induction ps generalizing ys with
  | nil => simp
  | cons b ps ih =>
      simp only [List.foldl_cons, splitStep, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
        ih, List.reverse_cons, List.append_assoc, List.singleton_append]

lemma encBin_ends_false (m : ℕ) : ∃ p : List Bool, LocalHamiltonian.encBin m = p ++ [false] :=
  ⟨(Nat.bits m).flatMap (fun β => [true, β]) ++ [false], by simp [LocalHamiltonian.encBin, List.append_assoc]⟩

lemma fieldData_encData_ends_false (D : FieldData) : ∃ p : List Bool, D.encData = p ++ [false] := by
  have hr : 0 < D.r := D.hr
  obtain ⟨u, hd⟩ : ∃ u, List.range D.r = u ++ [D.r - 1] :=
    ⟨List.range (D.r - 1), by rw [show D.r = (D.r - 1) + 1 by omega, List.range_succ]; simp⟩
  unfold FieldData.encData
  rw [show List.range 2 = [0, 1] by rfl, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, hd]
  simp only [List.flatMap_append, List.flatMap_singleton]
  obtain ⟨q, hq⟩ := encBin_ends_false (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) (D.r - 1))
  rw [hq]
  simp only [← List.append_assoc]
  exact ⟨_, rfl⟩

lemma splitFun_spec (D : FieldData) (k : ℕ) :
    splitFun (D.encData ++ encNat k) = (List.replicate k true, D.encData) := by
  obtain ⟨p, hp⟩ := fieldData_encData_ends_false D
  have hrev : (D.encData ++ encNat k).reverse =
      false :: (List.replicate k true ++ [false] ++ p.reverse) := by
    rw [hp, encNat]
    simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
  unfold splitFun
  rw [hrev, List.foldl_cons]
  have h0 : splitStep (0, ([], [])) false = (1, ([], [])) := by simp [splitStep]
  rw [h0, List.append_assoc, List.foldl_append, splitStep_rep_true, List.append_nil,
    List.singleton_append, List.foldl_cons]
  have h1 : splitStep (1, (List.replicate k true, [])) false = (2, (List.replicate k true, [false])) := by
    simp [splitStep]
  rw [h1, splitStep_phase2, List.reverse_reverse, ← hp]

/-! ### sqrtNat -/

def sqrtStep (st : ℕ × (ℕ × ℕ)) (_ : Bool) : ℕ × (ℕ × ℕ) :=
  if st.2.1 + 1 < st.2.2 then
    let mid := (st.2.1 + st.2.2) / 2
    if mid * mid ≤ st.1 then (st.1, (mid, st.2.2)) else (st.1, (st.2.1, mid))
  else st

@[fun_prop] theorem sqrtStep_poly :
    Poly (fun x : (ℕ × (ℕ × ℕ)) × Bool => sqrtStep x.1 x.2) := by
  unfold sqrtStep
  fun_prop

noncomputable def sqrtFoldProg :
    PolyProgram (encodePair (encodeList encodeBool) (enc (α := ℕ × (ℕ × ℕ))))
      (enc (α := ℕ × (ℕ × ℕ)))
      (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl sqrtStep x.2) := by
  refine PolyProgram.listFold sqrtStep_poly.program false (10 * X + 20) (fun as st pre suf _ => ?_)
  have hinv : ∀ (ls : List Bool) (s : ℕ × (ℕ × ℕ)),
      (ls.foldl sqrtStep s).1 = s.1 ∧
      (ls.foldl sqrtStep s).2.1 ≤ max s.2.1 s.2.2 ∧
      (ls.foldl sqrtStep s).2.2 ≤ max s.2.1 s.2.2 := by
    intro ls
    induction ls with
    | nil => intro s; simp
    | cons b ls ih =>
        intro s
        simp only [List.foldl_cons]
        have hstep : (sqrtStep s b).1 = s.1 ∧
            (sqrtStep s b).2.1 ≤ max s.2.1 s.2.2 ∧
            (sqrtStep s b).2.2 ≤ max s.2.1 s.2.2 := by
          dsimp only [sqrtStep]
          split_ifs with h1 h2
          · exact ⟨rfl, le_trans (Nat.div_le_of_le_mul (by omega)) (le_max_right _ _), le_max_right _ _⟩
          · exact ⟨rfl, le_max_left _ _, le_trans (Nat.div_le_of_le_mul (by omega)) (le_max_right _ _)⟩
          · exact ⟨rfl, le_max_left _ _, le_max_right _ _⟩
        have hrec := ih (sqrtStep s b)
        refine ⟨hrec.1.trans hstep.1, hrec.2.1.trans (max_le hstep.2.1 hstep.2.2),
          hrec.2.2.trans (max_le hstep.2.1 hstep.2.2)⟩
  rcases st with ⟨k, ⟨lo, hi⟩⟩
  obtain ⟨h1, h2, h3⟩ := hinv pre (k, (lo, hi))
  dsimp only at h1 h2 h3
  change (enc (pre.foldl sqrtStep (k, (lo, hi)))).length ≤
    (10 * X + 20).eval (enc (as, (k, (lo, hi)))).length
  have henc_st : ∀ s : ℕ × (ℕ × ℕ),
      (enc s).length = 2 * s.1.bits.length + 1 + (2 * s.2.1.bits.length + 1 + s.2.2.bits.length) := by
    intro s; simp only [enc, Coding.encode, encodePair_length]
  have hm1 := NatBinary.length_mono h2
  have hm2 := NatBinary.length_mono h3
  have hmmax : (max lo hi).bits.length ≤ lo.bits.length + hi.bits.length := by
    rcases le_total lo hi with h | h <;> simp [h]
  rw [henc_st (pre.foldl sqrtStep (k, (lo, hi))), enc_pair_len, henc_st (k, (lo, hi)), h1]
  simp only [eval_add, eval_mul, eval_ofNat, eval_X]
  omega

@[fun_prop] theorem sqrtFold_poly :
    Poly (fun x : List Bool × (ℕ × (ℕ × ℕ)) => x.1.foldl sqrtStep x.2) :=
  ⟨sqrtFoldProg⟩

@[fun_prop] theorem sqrtFold_poly_comp {α : Type} [Coding α]
    {xs : α → List Bool} {init : α → ℕ × (ℕ × ℕ)}
    (hxs : Poly xs) (hinit : Poly init) :
    Poly (fun x => (xs x).foldl sqrtStep (init x)) :=
  Poly.comp sqrtFold_poly (Poly.pair hxs hinit)

def sqrtNat (K : ℕ) : ℕ :=
  ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1

@[fun_prop] theorem sqrtNat_poly : Poly sqrtNat := by
  unfold sqrtNat; fun_prop

lemma sqrtNat_eq (K : ℕ) : sqrtNat K = Nat.sqrt K := by
  have hinv : ∀ (ls : List Bool) (lo hi : ℕ),
      lo ^ 2 ≤ K → K < hi ^ 2 → lo < hi →
      let res := ls.foldl sqrtStep (K, (lo, hi))
      res.1 = K ∧ res.2.1 ^ 2 ≤ K ∧ K < res.2.2 ^ 2 ∧ res.2.1 < res.2.2 ∧
        res.2.2 - res.2.1 - 1 ≤ (hi - lo - 1) / 2 ^ ls.length := by
    intro ls
    induction ls with
    | nil => intro lo hi h1 h2 h3; simp [h1, h2, h3]
    | cons b ls ih =>
        intro lo hi h1 h2 h3
        simp only [List.foldl_cons, List.length_cons]
        by_cases hgap : lo + 1 < hi
        · set mid := (lo + hi) / 2
          have hlo_lt_mid : lo < mid := by omega
          have hmid_lt_hi : mid < hi := by omega
          by_cases hsq : mid * mid ≤ K
          · have hs : sqrtStep (K, (lo, hi)) b = (K, (mid, hi)) := by
              simp [sqrtStep, hgap, mid, hsq]
            rw [hs]
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih mid hi (by simpa [sq] using hsq) h2 hmid_lt_hi
            refine ⟨r1, r2, r3, r4, r5.trans ?_⟩
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_right (by omega)
          · have hs : sqrtStep (K, (lo, hi)) b = (K, (lo, mid)) := by
              simp [sqrtStep, hgap, mid, hsq]
            rw [hs]
            have hmid_gt : K < mid ^ 2 := by rw [sq]; omega
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih lo mid h1 hmid_gt hlo_lt_mid
            refine ⟨r1, r2, r3, r4, r5.trans ?_⟩
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
            exact Nat.div_le_div_right (by omega)
        · have heq : hi = lo + 1 := by omega
          have hs : sqrtStep (K, (lo, hi)) b = (K, (lo, hi)) := by simp [sqrtStep, hgap]
          rw [hs]
          obtain ⟨r1, r2, r3, r4, r5⟩ := ih lo hi h1 h2 h3
          refine ⟨r1, r2, r3, r4, ?_⟩
          have : hi - lo - 1 = 0 := by omega
          rw [this, Nat.zero_div] at r5 ⊢
          exact r5
  obtain ⟨_, h1, h2, h3, h4⟩ := hinv (true :: K.bits) 0 (K + 1) (by simp) (by nlinarith) (by omega)
  simp only [List.length_cons, Nat.sub_zero, Nat.add_sub_cancel] at h4
  have hpow : K < 2 ^ (K.size + 1) := (Nat.lt_size_self K).trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hzero : K / 2 ^ (K.bits.length + 1) = 0 :=
    Nat.div_eq_of_lt (by simpa only [Nat.size_eq_bits_len] using hpow)
  rw [hzero] at h4
  have hgap : ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.2 =
      ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1 := by omega
  rw [Nat.eq_sqrt]
  change ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 *
      ((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 ≤ K ∧
    K < (((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1) *
      (((true :: K.bits).foldl sqrtStep (K, (0, K + 1))).2.1 + 1)
  refine ⟨by simpa only [sq] using h1, ?_⟩
  rw [← hgap]
  simpa only [sq] using h2
end Num

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic

def precisionScale (u : List Bool) : ℕ := Word.value (u.map (fun _ => false) ++ [true])

lemma scale_eq (u : List Bool) : precisionScale u = 2 ^ u.length := by
  have hz : Word.value (u.map (fun _ => false)) = 0 := Word.value_zero _ |>.2 (by simp)
  rw [precisionScale, Word.value_append, hz, List.length_map]
  simp [Word.value]

@[fun_prop] theorem scale_poly : Poly precisionScale := by
  unfold precisionScale
  apply Poly.comp Num.word_value_poly
  fun_prop

def rootNum (a d t : ℕ) : ℕ := Num.sqrtNat (a * (t * t) / d)

lemma rootNum_error (a d t : ℕ) (hd : 0 < d) (ht : 0 < t) :
    |Real.sqrt ((a : ℝ) / d) - (rootNum a d t : ℝ) / t| ≤ 1 / t := by
  let n := rootNum a d t
  have hn : n = Nat.sqrt (a * (t * t) / d) := Num.sqrtNat_eq _
  have hlo : n ^ 2 * d ≤ a * (t * t) := (Nat.le_div_iff_mul_le hd).mp (hn ▸ Nat.sqrt_le' _)
  have hhi : a * (t * t) < (n + 1) ^ 2 * d := (Nat.div_lt_iff_lt_mul hd).mp (hn ▸ Nat.lt_succ_sqrt' _)
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hT : (0 : ℝ) < t := by exact_mod_cast ht
  have hl : (n : ℝ) ^ 2 * d ≤ (a : ℝ) * (t * t) := by exact_mod_cast hlo
  have hu : (a : ℝ) * (t * t) < ((n : ℝ) + 1) ^ 2 * d := by exact_mod_cast hhi
  have h1 : (n : ℝ) / t ≤ Real.sqrt ((a : ℝ) / d) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hT) hD]
    simpa [sq] using hl
  have h2 : Real.sqrt ((a : ℝ) / d) ≤ ((n : ℝ) + 1) / t := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ hD (sq_pos_of_pos hT)]
    simpa [sq] using hu.le
  change |Real.sqrt ((a : ℝ) / d) - (n : ℝ) / t| ≤ 1 / t
  rw [abs_of_nonneg (sub_nonneg.mpr h1), add_div] at *
  linarith

def fieldOrder (x : List Bool) : ℕ := Num.sqrtNat (Width.q2Raw (Num.splitFun x).2)

lemma fieldOrder_eq (D : FieldData) (b : ℕ) : fieldOrder (D.encData ++ encNat b) = D.q := by
  rw [fieldOrder, Num.splitFun_spec, Width.q2Raw_encData, Num.sqrtNat_eq, sq, Nat.sqrt_eq]

@[fun_prop] lemma fieldOrder_poly : Poly fieldOrder := by
  unfold fieldOrder
  exact Poly.comp Num.sqrtNat_poly (Poly.comp Width.q2Raw_poly (Poly.comp Poly.snd Num.splitFun_poly))

def encodedEntries (c s : ℕ) : List Bool :=
  encU2Approx ((c : ℤ),0) ((s : ℤ),0) ((s : ℤ),0) (-(c : ℤ),0)

@[fun_prop] lemma encBinP : Poly LocalHamiltonian.encBin := by
  unfold LocalHamiltonian.encBin
  fun_prop

@[fun_prop] lemma signedP : Poly encSignedNat := by
  unfold encSignedNat
  fun_prop

@[fun_prop] lemma entriesP : Poly (fun p : ℕ × ℕ => encodedEntries p.1 p.2) := by
  unfold encodedEntries encU2Approx encDyadicC
  fun_prop

def numerator (fixed plus : Bool) (q : ℕ) :=
  if fixed then (if plus then q + 1 else q - 1) else 1

def denominator (fixed : Bool) (q : ℕ) := if fixed then 2*q else 2

def rootPrinter (fixed plus : Bool) (x : List Bool) :=
  rootNum (numerator fixed plus (fieldOrder x)) (denominator fixed (fieldOrder x))
    (precisionScale (Num.splitFun x).1)

@[fun_prop] lemma rootPrinter_poly (fixed plus : Bool) : Poly (rootPrinter fixed plus) := by
  have ht : Poly (fun x => precisionScale (Num.splitFun x).1) :=
    Poly.comp scale_poly (Poly.comp Poly.fst Num.splitFun_poly)
  unfold rootPrinter rootNum
  apply Poly.comp Num.sqrtNat_poly
  cases fixed <;> cases plus <;> simp only [numerator, denominator, Bool.false_eq_true,
    if_false, if_true] <;> fun_prop

def printer (fixed : Bool) (x : List Bool) : List Bool :=
  encodedEntries (rootPrinter fixed true x) (rootPrinter fixed false x)

lemma printer_pt (fixed : Bool) : PolyTimeComputable (printer fixed) := by
  have hf := Poly.comp entriesP (Poly.pair (rootPrinter_poly fixed true) (rootPrinter_poly fixed false))
  rcases hf with ⟨p⟩
  exact ⟨((BooleanLists.packProgram.comp p).comp BooleanLists.unpackProgram).stock⟩

def ideal (fixed plus : Bool) (q : ℕ) : ℝ :=
  Real.sqrt ((numerator fixed plus q : ℝ) / denominator fixed q)

def entry {R : Type} [Neg R] (c s : R) (o i : Bool) : R :=
  match o, i with
  | false, false => c
  | true, true => -c
  | _, _ => s

lemma oneBit_entry (D : FieldData) (fixed : Bool) (o i : Qubits 1) :
    oneBit D fixed o i =
      (entry (ideal fixed true D.q) (ideal fixed false D.q) (o 0) (i 0) : ℝ) := by
  have hq : 1 ≤ D.q := D.one_lt_q.le
  cases fixed <;> cases ho : o 0 <;> cases hi : i 0 <;>
    simp [oneBit, ho, hi, entry, ideal, numerator, denominator, FieldData.isqrt,
      Nat.cast_sub hq, Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1)]

lemma ideal_sq (fixed : Bool) (D : FieldData) :
    ideal fixed true D.q ^ 2 + ideal fixed false D.q ^ 2 = 1 := by
  have hq : (0 : ℝ) < D.q := by exact_mod_cast Nat.zero_lt_of_lt D.one_lt_q
  have hq1 : (1 : ℝ) ≤ D.q := by exact_mod_cast D.one_lt_q.le
  cases fixed <;> unfold ideal <;> rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  · norm_num [numerator, denominator]
  · simp only [numerator, denominator, if_true, Bool.false_eq_true, if_false, Nat.cast_add,
      Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub D.one_lt_q.le]
    field_simp
    ring

def bitVectors : Bool ≃ Qubits 1 where
  toFun b := fun _ => b
  invFun u := u 0
  left_inv _ := rfl
  right_inv u := funext fun i => congrArg u (Subsingleton.elim 0 i)

lemma oneBit_unitary (D : FieldData) (f : Bool) : oneBit D f ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, ← bitVectors.sum_comp, Fintype.sum_bool, Matrix.one_apply]
  have heq : i = j ↔ i 0 = j 0 := ⟨fun h => congrFun h 0, fun h => funext (fun k => by rw [Subsingleton.elim k 0]; exact h)⟩
  rw [if_congr heq rfl rfl]
  simp only [Matrix.conjTranspose_apply, oneBit_entry, Complex.star_def, Complex.conj_ofReal,
    bitVectors, Equiv.coe_fn_mk]
  have hs : (ideal f true D.q : ℂ) ^ 2 + (ideal f false D.q : ℂ) ^ 2 = 1 := by
    exact_mod_cast ideal_sq f D
  cases hi : i 0 <;> cases hj : j 0 <;> simp [entry, hi, hj] <;> first | linear_combination hs | ring

lemma printer_value (f p : Bool) (D : FieldData) (b : ℕ) :
    rootPrinter f p (D.encData ++ encNat b) =
      rootNum (numerator f p D.q) (denominator f D.q) (2^b) := by
  simp [rootPrinter, fieldOrder_eq, Num.splitFun_spec, scale_eq]

lemma printer_error (f p : Bool) (D : FieldData) (b : ℕ) :
    |ideal f p D.q - (rootPrinter f p (D.encData ++ encNat b) : ℝ) / 2^b| ≤ (1/2 : ℝ)^b := by
  have hd : 0 < denominator f D.q := by
    cases f <;> simp [denominator, Nat.zero_lt_of_lt D.one_lt_q]
  have h := rootNum_error (numerator f p D.q) (denominator f D.q) (2^b) hd (by positivity)
  simpa only [ideal, printer_value, Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow] using h

lemma dyadic_real (b : ℕ) (z : ℤ) :
    dyadicC b (z,0) = (((z : ℝ) / 2^b : ℝ) : ℂ) := by simp [dyadicC]

lemma oneBit_approx (f : Bool) : IsPolyApproxU2 (fun D => 2 < D.q) (fun D => oneBit D f) := by
  refine ⟨printer f, printer_pt f, fun D _ b => ?_⟩
  let c := rootPrinter f true (D.encData ++ encNat b)
  let s := rootPrinter f false (D.encData ++ encNat b)
  refine ⟨fun o i => (entry (c : ℤ) (s : ℤ) (o 0) (i 0), 0), rfl, ?_⟩
  intro o i
  change ‖oneBit D f o i - dyadicC b (entry (c : ℤ) (s : ℤ) (o 0) (i 0), 0)‖ ≤ _
  rw [oneBit_entry, dyadic_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hc : |ideal f true D.q - (c : ℝ) / 2^b| ≤ (1/2 : ℝ)^b := printer_error f true D b
  have hs : |ideal f false D.q - (s : ℝ) / 2^b| ≤ (1/2 : ℝ)^b := printer_error f false D b
  cases ho : o 0 <;> cases hi : i 0 <;>
    simp only [entry, Int.cast_natCast, Int.cast_neg, neg_div, neg_sub_neg] <;>
    first | exact hc | exact hs | simpa only [abs_sub_comm] using hc

end FixingGateSynthesis

open FixingGateSynthesis in
theorem solution : UniformlyImplementsOn (fun D => 2 < D.q)
    (fun _ => boolAppCode (fun z : Qubits 1 => z))
    (fun _ => boolAppCode (fun z : Qubits 1 => z)) localGate := by
  have gate (b : Bool) := sk_uniform_u2 (fun D => oneBit D b) (fun D _ => oneBit_unitary D b)
    (oneBit_approx b)
  exact uniformlyImplementsOn_branch (gate false) (gate true)
