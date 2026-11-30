-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.lemma_7_1_G0_machine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:44:56.604866+00:00
-- url     : https://prove2.me/submissions/43742a8a-ee16-40d8-b916-01a93b6dc579

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
import Definitions.hex_09.hex_ea.Def_STOC2027BoolCSP_Approximation_ScoreFactor
import Definitions.hex_82.hex_92.Def_STOC2027BoolCSP_Approximation_Sampler
import Definitions.hex_e2.hex_4f.Def_STOC2027BoolCSP_Approximation_RawDataU
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists
import Theorems.hex_f9.hex_7f.Thm_STOC2027BoolCSP_Approximation_det_machine_of_polytime

-- ===== Solutions/Sol_e32_Codec.lean =====
section

/-!
# Parsing request codes in polynomial time

Reusable codecs for the self-delimiting codes of `Def_STOC2027BoolCSP_Approximation_Encoding`
(namespace `STOC2027BoolCSP.Approximation.Codec`):
* `leadTrue` (unary codes), `readNat` (natCode), `readTok` (natCode streams), `readRat` (ratCode),
  `readCons` (constraintCode), with polynomial-time certificates `*_pt` and inversion lemmas
  `leadTrue_unaryCode`, `readNat_natCode`, `iterate_readTok`, `readRat_ratCode`,
  `readCons_constraintCode`, `iterate_readCons`;
* the request parser `parseReq`, `parseReq_pt`, `parseReq_requestCode`;
* writers `unaryCode_pt`, `natCode_pt`, `intCode_pt`, `ratCode_pt` (tidy layer), `ratCode_polytime`.
-/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

namespace STOC2027BoolCSP.Approximation.Codec

def leadTrue (u : List Bool) : ℕ := (u.takeWhile id).length

def ltStep (s : Bool × ℕ) (b : Bool) : Bool × ℕ := if s.1 && b then (true, s.2 + 1) else (false, s.2)

lemma foldl_ltStep_false (u : List Bool) (c : ℕ) : u.foldl ltStep (false, c) = (false, c) := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [ltStep, ih]

lemma foldl_ltStep (u : List Bool) (c : ℕ) : u.foldl ltStep (true, c) = ((u.all id), c + leadTrue u) := by
  induction u generalizing c with
  | nil => simp [leadTrue]
  | cons b u ih =>
    cases b
    · simp [ltStep, foldl_ltStep_false, leadTrue]
    · simp only [List.foldl_cons, ltStep, Bool.and_self, if_true, ih, leadTrue, List.takeWhile_cons,
        id_eq, List.length_cons, List.all_cons, Bool.true_and]
      simp; omega

lemma leadTrue_eq (u : List Bool) : leadTrue u = (u.foldl ltStep (true, 0)).2 := by
  rw [foldl_ltStep]; simp

theorem leadTrue_pt : ComputableTidilyInPolyTime leadTrue encBits encUnary := by
  have hstep : ComputableTidilyInPolyTime (fun p : (Bool × ℕ) × Bool => ltStep p.1 p.2)
      (encPair (encPair encBool encUnary) encBool) (encPair encBool encUnary) := by
    unfold ltStep; fun_prop
  have h := foldl_of_bounded_growth (encA := encBool) (encL := encBits) (list := fun u : List Bool => u)
    (init := fun _ => ((true, 0) : Bool × ℕ)) id' (const _) hstep (growth := 1) (by
      intro s b
      unfold ltStep
      split_ifs <;> simp [encUnary_apply])
  have h2 := (snd encBool encUnary).comp h
  simpa [Function.comp_def, ← leadTrue_eq] using h2

@[fun_prop]
theorem leadTrue_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableTidilyInPolyTime f encIn encBits) :
    ComputableTidilyInPolyTime (fun a => leadTrue (f a)) encIn encUnary := leadTrue_pt.comp hf

@[fun_prop]
theorem bitsDrop' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool} {c : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encBits) (hc : ComputableTidilyInPolyTime c encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (f a).drop (c a)) encIn encBits :=
  (dropUnary (encA := encBool) (encL := encBits)).comp (hf.prod hc)

@[fun_prop]
theorem bitsTake' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool} {c : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encBits) (hc : ComputableTidilyInPolyTime c encIn encUnary) :
    ComputableTidilyInPolyTime (fun a => (f a).take (c a)) encIn encBits :=
  listToBits.comp (listTakeWithInput (bitsToList.comp hf) hc)

@[fun_prop]
theorem ofBits' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → List Bool}
    (hf : ComputableTidilyInPolyTime f encIn encBits) :
    ComputableTidilyInPolyTime (fun a => ofBits (f a)) encIn encNat := bitsToNat.comp hf

/-- Read one `natCode` from the front of a word: its value and the remaining word. -/
def readNat (w : List Bool) : ℕ × List Bool :=
  (ofBits ((w.drop (leadTrue w + 1)).take (leadTrue w)), w.drop (2 * leadTrue w + 1))

theorem readNat_pt : ComputableTidilyInPolyTime readNat encBits (encPair encNat encBits) := by
  unfold readNat
  fun_prop


lemma ofBits_bits' (a : ℕ) : ofBits a.bits = a := Nat.foldr_bit_bits a

lemma natCode_eq (a : ℕ) : natCode a = List.replicate a.bits.length true ++ false :: a.bits := by
  simp [natCode, unaryCode]

lemma leadTrue_replicate (k : ℕ) (rest : List Bool) :
    leadTrue (List.replicate k true ++ false :: rest) = k := by
  unfold leadTrue
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ]

lemma leadTrue_unaryCode (k : ℕ) (rest : List Bool) : leadTrue (unaryCode k ++ rest) = k := by
  simpa [unaryCode] using leadTrue_replicate k rest

lemma leadTrue_natCode (a : ℕ) (rest : List Bool) : leadTrue (natCode a ++ rest) = a.bits.length := by
  rw [natCode_eq]; simpa using leadTrue_replicate a.bits.length (a.bits ++ rest)

theorem readNat_natCode (a : ℕ) (rest : List Bool) : readNat (natCode a ++ rest) = (a, rest) := by
  unfold readNat
  simp only [leadTrue_natCode]
  rw [natCode_eq]
  have h1 : (List.replicate a.bits.length true ++ false :: a.bits ++ rest).drop
      (2 * a.bits.length + 1) = rest := by
    apply List.drop_left'
    simp; omega
  have h2 : ((List.replicate a.bits.length true ++ false :: a.bits ++ rest).drop
      (a.bits.length + 1)).take a.bits.length = a.bits := by
    rw [show List.replicate a.bits.length true ++ false :: a.bits ++ rest =
      (List.replicate a.bits.length true ++ [false]) ++ (a.bits ++ rest) by simp]
    rw [List.drop_left' (by simp)]
    simp
  rw [h1, h2, ofBits_bits']

lemma natCode_length (a : ℕ) : (natCode a).length = 2 * a.bits.length + 1 := by
  simp [natCode, unaryCode]; omega

/-- Read one natCode and append it to an accumulator. -/
def readTok (s : List Bool × List ℕ) : List Bool × List ℕ :=
  ((readNat s.1).2, s.2 ++ [(readNat s.1).1])

theorem readTok_pt : ComputableTidilyInPolyTime readTok (encPair encBits (encList encNat))
    (encPair encBits (encList encNat)) := by
  unfold readTok
  fun_prop

lemma iterate_readTok (l : List ℕ) (rest : List Bool) (acc : List ℕ) :
    readTok^[l.length] (l.flatMap natCode ++ rest, acc) = (rest, acc ++ l) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc]
    simp only [readTok, readNat_natCode]
    rw [ih]; simp

lemma bits_ofBits_length_le (w : List Bool) : (ofBits w).bits.length ≤ w.length := by
  rw [bits_ofBits]
  exact (List.rdropWhile_prefix (p := fun b => !b) (l := w)).length_le

/-- Size facts for `readNat`: the value has at most `leadTrue` bits and the rest is the suffix after
`2 * leadTrue + 1` bits. -/
lemma readNat_fst_bits_le (w : List Bool) :
    (readNat w).1.bits.length ≤ min (leadTrue w) (w.length - (leadTrue w + 1)) := by
  unfold readNat
  have := bits_ofBits_length_le ((w.drop (leadTrue w + 1)).take (leadTrue w))
  simp only [List.length_take, List.length_drop] at this
  omega

lemma readNat_snd (w : List Bool) : (readNat w).2 = w.drop (2 * leadTrue w + 1) := rfl

lemma readNat_suffix (w : List Bool) : (readNat w).2 <:+ w := List.drop_suffix _ _

lemma readNat_size (w : List Bool) :
    2 * (readNat w).1.bits.length + 1 + (readNat w).2.length ≤ w.length + 1 := by
  have h := readNat_fst_bits_le w
  rw [readNat_snd, List.length_drop]
  omega

/-- Potential of a token-reading state: it never increases. -/
lemma readTok_pot (s : List Bool × List ℕ) :
    (encList encNat (readTok s).2).length + 2 * (readTok s).1.length ≤
      (encList encNat s.2).length + 2 * s.1.length + 2 := by
  have h := readNat_size s.1
  simp only [readTok, length_encList, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, encNat_apply]
  omega


/-- The rational with sign bit `s`, absolute numerator `a` and denominator `d`. -/
def ratOf (s : Bool) (a d : ℕ) : ℚ := (if s then -(a : ℚ) else (a : ℚ)) / (d : ℚ)

theorem ratOf_pt : ComputableTidilyInPolyTime (fun p : Bool × ℕ × ℕ => ratOf p.1 p.2.1 p.2.2)
    (encPair encBool (encPair encNat encNat)) Encoding.encRat := by
  unfold ratOf
  apply ComputableInPolyTime.tidy
  fun_prop

/-- Read one `ratCode` (sign bit, natCode of `|num|`, natCode of `den`). -/
def readRat (w : List Bool) : ℚ × List Bool :=
  (ratOf ((w.take 1).any id) (readNat (w.drop 1)).1 (readNat (readNat (w.drop 1)).2).1,
    (readNat (readNat (w.drop 1)).2).2)

theorem readRat_pt : ComputableTidilyInPolyTime readRat encBits (encPair Encoding.encRat encBits) := by
  unfold readRat
  have h1 : ComputableTidilyInPolyTime (fun w : List Bool => (w.take 1).any id) encBits encBool := by
    fun_prop
  have h2 : ComputableTidilyInPolyTime (fun w : List Bool => readNat (w.drop 1)) encBits
      (encPair encNat encBits) := readNat_pt.comp (by fun_prop)
  have h3 : ComputableTidilyInPolyTime (fun w : List Bool => readNat (readNat (w.drop 1)).2) encBits
      (encPair encNat encBits) := readNat_pt.comp ((snd _ _).comp h2)
  have hq := ratOf_pt.comp (h1.prod (((fst _ _).comp h2).prod ((fst _ _).comp h3)))
  exact hq.prod ((snd _ _).comp h3)

theorem readRat_ratCode (q : ℚ) (rest : List Bool) : readRat (ratCode q ++ rest) = (q, rest) := by
  unfold readRat
  simp only [ratCode, intCode, List.cons_append, List.append_assoc, List.take_succ_cons, List.take_zero,
    List.any_cons, List.any_nil, id_eq, Bool.or_false, List.drop_succ_cons, List.drop_zero,
    readNat_natCode]
  refine Prod.ext ?_ rfl
  unfold ratOf
  conv_rhs => rw [← Rat.num_div_den q]
  congr 1
  by_cases h : q.num < 0
  · simp [h]
    rw [abs_of_neg (by exact_mod_cast h), neg_neg]
  · simp [h]
    exact Rat.num_nonneg.mp (by omega)


@[fun_prop]
theorem minUB' {γ : Type} {encIn : γ ↪ List Bool} {c v : γ → ℕ}
    (hc : ComputableTidilyInPolyTime c encIn encUnary) (hv : ComputableTidilyInPolyTime v encIn encNat) :
    ComputableTidilyInPolyTime (fun a => min (c a) (v a)) encIn encUnary :=
  (ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.of_tidy hc)
    (ComputableInPolyTime.of_tidy hv)).tidy

/-- Read `count` natCodes from the front of a word, accumulating their values. -/
theorem iterate_readTok_pt {γ : Type} {encIn : γ ↪ List Bool} {count : γ → ℕ}
    {init : γ → List Bool × List ℕ}
    (hc : ComputableTidilyInPolyTime count encIn encUnary)
    (hi : ComputableTidilyInPolyTime init encIn (encPair encBits (encList encNat))) :
    ComputableTidilyInPolyTime (fun a => readTok^[count a] (init a)) encIn
      (encPair encBits (encList encNat)) :=
  iterate_of_bounded_growth hc hi readTok_pt (growth := 2) (by
    intro s
    have := readTok_pot s
    simp only [length_encPair, encBits_apply]
    omega)

lemma iterate_readTok_pot (k : ℕ) (s : List Bool × List ℕ) :
    (encList encNat (readTok^[k] s).2).length + 2 * (readTok^[k] s).1.length ≤
      (encList encNat s.2).length + 2 * s.1.length + 2 * k := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have := ih (readTok s)
    have := readTok_pot s
    omega

lemma iterate_readTok_suffix (k : ℕ) (s : List Bool × List ℕ) : (readTok^[k] s).1 <:+ s.1 := by
  induction k generalizing s with
  | zero => exact List.suffix_refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (readTok s)).trans (readNat_suffix s.1)

/-- Raw constraint: (scope, truth table bits), weight. -/
abbrev RawCons := (List ℕ × List Bool) × ℚ

abbrev encRawCons : RawCons ↪ List Bool :=
  encPair (encPair (encList encNat) encBits) Encoding.encRat

/-- The scope read for a constraint whose arity code starts the word. -/
def scopeRead (w : List Bool) : List Bool × List ℕ :=
  readTok^[min (readNat w).2.length (readNat w).1] ((readNat w).2, [])

theorem scopeRead_pt : ComputableTidilyInPolyTime scopeRead encBits (encPair encBits (encList encNat)) := by
  unfold scopeRead
  apply iterate_readTok_pt
  · fun_prop
  · have := readNat_pt
    fun_prop

/-- Number of truth-table bits to read. -/
def ttLen (w : List Bool) : ℕ :=
  min (scopeRead w).1.length (2 ^ min (scopeRead w).1.length (readNat w).1)

/-- Read one constraint code. -/
def readCons (s : List Bool × List RawCons) : List Bool × List RawCons :=
  ((readRat ((scopeRead s.1).1.drop (ttLen s.1))).2,
    s.2 ++ [(((scopeRead s.1).2, (scopeRead s.1).1.take (ttLen s.1)),
      (readRat ((scopeRead s.1).1.drop (ttLen s.1))).1)])

theorem readCons_pt : ComputableTidilyInPolyTime readCons (encPair encBits (encList encRawCons))
    (encPair encBits (encList encRawCons)) := by
  have hw : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => s.1)
    (encPair encBits (encList encRawCons)) encBits := fst _ _
  have hsr := scopeRead_pt.comp hw
  have hrn := readNat_pt.comp hw
  have htl : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => ttLen s.1)
      (encPair encBits (encList encRawCons)) encUnary := by
    unfold ttLen
    have hl : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => (scopeRead s.1).1.length)
      (encPair encBits (encList encRawCons)) encUnary := length_bits.comp ((fst _ _).comp hsr)
    exact minUB' hl (binary_two_pow.comp (minUB' hl ((fst _ _).comp hrn)))
  have hr2 : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => (scopeRead s.1).1)
    (encPair encBits (encList encRawCons)) encBits := (fst _ _).comp hsr
  have hrr := readRat_pt.comp (bitsDrop' hr2 htl)
  unfold readCons
  have hrr1 : ComputableTidilyInPolyTime
      (fun s : List Bool × List RawCons => (readRat ((scopeRead s.1).1.drop (ttLen s.1))).1)
      (encPair encBits (encList encRawCons)) Encoding.encRat := (fst _ _).comp hrr
  have hrr2 : ComputableTidilyInPolyTime
      (fun s : List Bool × List RawCons => (readRat ((scopeRead s.1).1.drop (ttLen s.1))).2)
      (encPair encBits (encList encRawCons)) encBits := (snd _ _).comp hrr
  have hsc : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => (scopeRead s.1).2)
    (encPair encBits (encList encRawCons)) (encList encNat) := (snd _ _).comp hsr
  have htt : ComputableTidilyInPolyTime
      (fun s : List Bool × List RawCons => (scopeRead s.1).1.take (ttLen s.1))
      (encPair encBits (encList encRawCons)) encBits := bitsTake' hr2 htl
  have hel := (hsc.prod htt).prod hrr1
  exact hrr2.prod (listAppend' (snd _ _) (cons' hel (const [])))


theorem encRat_length (q : ℚ) :
    (Encoding.encRat q).length = 2 * (q.num.natAbs.bits.length + 1) + 1 + q.den.bits.length := by
  have : Encoding.encRat q = Encoding.frame (decide (q.num < 0) :: q.num.natAbs.bits) ++ q.den.bits := rfl
  rw [this]
  simp [Encoding.frame]
  ring

theorem intDivNat_bounds (z : ℤ) (d : ℕ) :
    ((z : ℚ) / (d : ℚ)).num.natAbs ≤ z.natAbs ∧ ((z : ℚ) / (d : ℚ)).den ≤ max d 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have e : (z : ℚ) / (d : ℚ) = Rat.divInt z d := by rw [Rat.divInt_eq_div]; simp
  rw [e]
  constructor
  · rcases eq_or_ne z 0 with rfl | hz
    · simp
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd z hd'))
  · have := Rat.den_dvd z d
    have h2 : (Rat.divInt z d).den ∣ d := by exact_mod_cast this
    exact (Nat.le_of_dvd hd h2).trans (le_max_left _ _)

lemma bits_length_mono {a b : ℕ} (h : a ≤ b) : a.bits.length ≤ b.bits.length := by
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]; exact Nat.size_le_size h

theorem ratOf_bounds (s : Bool) (a d : ℕ) :
    (ratOf s a d).num.natAbs ≤ a ∧ (ratOf s a d).den ≤ max d 1 := by
  have e : ratOf s a d = (((if s then -(a : ℤ) else (a : ℤ)) : ℤ) : ℚ) / (d : ℚ) := by
    unfold ratOf; split <;> simp
  rw [e]
  have := intDivNat_bounds (if s then -(a : ℤ) else (a : ℤ)) d
  cases s <;> simpa using this

lemma readRat_suffix (w : List Bool) : (readRat w).2 <:+ w :=
  ((readNat_suffix _).trans (readNat_suffix _)).trans (List.drop_suffix _ _)

theorem readRat_size (w : List Bool) : (Encoding.encRat (readRat w).1).length ≤ 3 * w.length + 4 := by
  rw [encRat_length]
  obtain ⟨h1, h2⟩ := ratOf_bounds ((w.take 1).any id) (readNat (w.drop 1)).1
    (readNat (readNat (w.drop 1)).2).1
  have hb1 := bits_length_mono h1
  have hb2 := bits_length_mono h2
  have ha := readNat_fst_bits_le (w.drop 1)
  have hd := readNat_fst_bits_le (readNat (w.drop 1)).2
  have hs := (readNat_suffix (w.drop 1)).length_le
  have hmax : (max (readNat (readNat (w.drop 1)).2).1 1).bits.length ≤
      (readNat (readNat (w.drop 1)).2).1.bits.length + 1 := by
    rcases le_total (readNat (readNat (w.drop 1)).2).1 1 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]; omega
  simp only [readRat, List.length_drop] at *
  omega

lemma scopeRead_suffix (w : List Bool) : (scopeRead w).1 <:+ w :=
  (iterate_readTok_suffix _ _).trans (readNat_suffix w)

lemma scopeRead_size (w : List Bool) : (encList encNat (scopeRead w).2).length ≤ 4 * w.length := by
  have := iterate_readTok_pot (min (readNat w).2.length (readNat w).1) ((readNat w).2, [])
  have hs := (readNat_suffix w).length_le
  have hm : min (readNat w).2.length (readNat w).1 ≤ (readNat w).2.length := Nat.min_le_left _ _
  simp only [scopeRead] at *
  simp only [encList_nil, List.length_nil] at this
  omega

lemma readCons_suffix (s : List Bool × List RawCons) : (readCons s).1 <:+ s.1 :=
  ((readRat_suffix _).trans (List.drop_suffix _ _)).trans (scopeRead_suffix _)

/-- The element appended by `readCons`. -/
lemma readCons_snd (s : List Bool × List RawCons) : ∃ e, (readCons s).2 = s.2 ++ [e] ∧
    (encRawCons e).length ≤ 25 * s.1.length + 10 := by
  refine ⟨_, rfl, ?_⟩
  have h1 := scopeRead_size s.1
  have h2 := (scopeRead_suffix s.1).length_le
  have h3 := readRat_size ((scopeRead s.1).1.drop (ttLen s.1))
  simp only [List.length_drop] at h3 ⊢
  simp only [encRawCons, length_encPair, encBits_apply, List.length_take]
  have : min (ttLen s.1) (scopeRead s.1).1.length ≤ (scopeRead s.1).1.length := Nat.min_le_right _ _
  omega


lemma length_le_flatMap_natCode (l : List ℕ) : l.length ≤ (l.flatMap natCode).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, natCode_length]; omega

/-- The raw form of one constraint, as in `rawInst`. -/
def consRaw {n : ℕ} (c : Constraint n) : RawCons :=
  ((List.ofFn fun j => (c.scope j).val, truthTableCode c.arity c.pred), c.weight)

lemma truthTableCode_length (r : ℕ) (P : (Fin r → Bool) → Bool) :
    (truthTableCode r P).length = 2 ^ r := by simp [truthTableCode]

theorem readCons_constraintCode {n : ℕ} (c : Constraint n) (rest : List Bool) (acc : List RawCons) :
    readCons (constraintCode c ++ rest, acc) = (rest, acc ++ [consRaw c]) := by
  set l : List ℕ := List.ofFn fun j => (c.scope j).val with hl
  have hflat : (List.ofFn c.scope).flatMap (fun v => natCode v.val) = l.flatMap natCode := by
    rw [hl, show (List.ofFn fun j => ((c.scope j) : ℕ)) = (List.ofFn c.scope).map Fin.val from
      List.map_ofFn.symm, List.flatMap_map]
  have hlen : l.length = c.arity := by simp [hl]
  set tt := truthTableCode c.arity c.pred with htt
  have htl : tt.length = 2 ^ c.arity := truthTableCode_length _ _
  have hcode : constraintCode c ++ rest =
      natCode c.arity ++ (l.flatMap natCode ++ (tt ++ (ratCode c.weight ++ rest))) := by
    simp [constraintCode, hflat, htt]
  have hsr : scopeRead (constraintCode c ++ rest) = (tt ++ (ratCode c.weight ++ rest), l) := by
    unfold scopeRead
    rw [hcode, readNat_natCode]
    have h1 := length_le_flatMap_natCode l
    have hm : min (l.flatMap natCode ++ (tt ++ (ratCode c.weight ++ rest))).length c.arity = l.length := by
      simp only [List.length_append]; omega
    simp only
    rw [hm]
    have := iterate_readTok l (tt ++ (ratCode c.weight ++ rest)) []
    simpa using this
  have hpow : c.arity ≤ 2 ^ c.arity := (Nat.lt_two_pow_self).le
  have hT : ttLen (constraintCode c ++ rest) = 2 ^ c.arity := by
    unfold ttLen
    rw [hsr]
    have hra : (readNat (constraintCode c ++ rest)).1 = c.arity := by rw [hcode, readNat_natCode]
    rw [hra]
    have hL : 2 ^ c.arity ≤ (tt ++ (ratCode c.weight ++ rest)).length := by
      simp only [List.length_append]; omega
    have h1 : min (tt ++ (ratCode c.weight ++ rest)).length c.arity = c.arity := Nat.min_eq_right (by omega)
    rw [h1, Nat.min_eq_right hL]
  unfold readCons
  simp only [hsr, hT]
  rw [← htl, List.drop_left, List.take_left, readRat_ratCode]
  rfl

theorem iterate_readCons {n : ℕ} (l : List (Constraint n)) (rest : List Bool) (acc : List RawCons) :
    readCons^[l.length] (l.flatMap constraintCode ++ rest, acc) = (rest, acc ++ l.map consRaw) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      readCons_constraintCode, ih]
    simp


/-! ### The request parser -/

/-- The word after the unary variable count. -/
def afterN (w : List Bool) : List Bool := w.drop (leadTrue w + 1)

/-- Read the constraint list: its length code, then that many constraint codes (at most `|w|`). -/
def consRead (w : List Bool) : List Bool × List RawCons :=
  readCons^[min w.length (readNat (afterN w)).1] ((readNat (afterN w)).2, [])

/-- The parser of request codes. -/
def parseReq (w : List Bool) : Raw.RawInst × ℚ :=
  ((leadTrue w, (consRead w).2), (readRat (consRead w).1).1)

theorem consRead_pt : ComputableTidilyInPolyTime consRead encBits (encPair encBits (encList encRawCons)) := by
  have hc : ComputableTidilyInPolyTime (fun w : List Bool => min w.length (readNat (afterN w)).1)
      encBits encUnary := by
    unfold afterN
    have := readNat_pt
    fun_prop
  have hi : ComputableTidilyInPolyTime (fun w : List Bool =>
      (((readNat (afterN w)).2, []) : List Bool × List RawCons)) encBits
      (encPair encBits (encList encRawCons)) := by
    unfold afterN
    have := readNat_pt
    fun_prop
  refine (iterate_spec hc hi readCons_pt
    (fun w i st => st.1 <:+ w ∧ st.2.length ≤ i ∧
      ∀ e ∈ st.2, (encRawCons e).length ≤ 25 * w.length + 10)
    (fun w => ⟨(readNat_suffix _).trans (List.drop_suffix _ _), by simp, by simp⟩) ?_
    (size := fun w => 2 * w.length + 1 + w.length * (50 * w.length + 21))
    (PolyBounded.of_forall_le 100 2 (fun w => by
      simp only [encBits_apply]
      nlinarith)) ?_).1
  · intro w i st _ ⟨hsuf, hlen, hall⟩
    obtain ⟨e, he, hbd⟩ := readCons_snd st
    refine ⟨(readCons_suffix st).trans hsuf, ?_, ?_⟩
    · rw [he]; simp; omega
    · intro x hx
      rw [he, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hall x hx
      · have := hsuf.length_le; omega
  · intro w i st hi ⟨hsuf, hlen, hall⟩
    have hsum : (encList encRawCons st.2).length ≤ st.2.length * (50 * w.length + 21) := by
      rw [length_encList]
      have : ∀ x ∈ st.2.map (fun a => 2 * (encRawCons a).length + 1), x ≤ 50 * w.length + 21 := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have := hall e he; omega
      simpa using List.sum_le_card_nsmul _ _ this
    have hi' : st.2.length ≤ w.length := by
      have : min w.length (readNat (afterN w)).1 ≤ w.length := Nat.min_le_left _ _
      omega
    have := Nat.mul_le_mul_right (50 * w.length + 21) hi'
    have := hsuf.length_le
    simp only [length_encPair, encBits_apply]
    omega

theorem parseReq_pt : ComputableTidilyInPolyTime parseReq encBits
    (encPair Raw.encRawInst Encoding.encRat) := by
  unfold parseReq
  have h := consRead_pt
  have hr := readRat_pt.comp ((fst _ _).comp h)
  have h1 : ComputableTidilyInPolyTime (fun w : List Bool => leadTrue w) encBits encUnary :=
    leadTrue_pt
  exact (h1.prod ((snd _ _).comp h)).prod ((fst _ _).comp hr)

theorem parseReq_requestCode (I : Instance) (ε : ℚ) : parseReq (requestCode I ε) = (Raw.rawInst I, ε) := by
  have hw : requestCode I ε = unaryCode I.n ++
      (natCode I.cons.length ++ (I.cons.flatMap constraintCode ++ ratCode ε)) := by
    simp [requestCode, instanceCode, listCode]
  have hlt : leadTrue (requestCode I ε) = I.n := by rw [hw, leadTrue_unaryCode]
  have haf : afterN (requestCode I ε) = natCode I.cons.length ++ (I.cons.flatMap constraintCode ++ ratCode ε) := by
    unfold afterN
    rw [hlt, hw]
    exact List.drop_left' (by simp [unaryCode])
  have hcount : min (requestCode I ε).length (readNat (afterN (requestCode I ε))).1 = I.cons.length := by
    rw [haf, readNat_natCode]
    apply Nat.min_eq_right
    have : I.cons.length ≤ (I.cons.flatMap constraintCode).length := by
      clear hw hlt haf
      induction I.cons with
      | nil => simp
      | cons c l ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have : 1 ≤ (constraintCode c).length := by
          simp only [constraintCode, List.length_append, natCode_length]; omega
        omega
    rw [hw]; simp only [List.length_append]; omega
  have hcr : consRead (requestCode I ε) = (ratCode ε, I.cons.map consRaw) := by
    unfold consRead
    rw [hcount, haf, readNat_natCode]
    have := iterate_readCons I.cons (ratCode ε) []
    simpa using this
  unfold parseReq
  rw [hcr, hlt]
  have := readRat_ratCode ε []
  simp only [List.append_nil] at this
  rw [this]
  rfl


/-! ### Writers -/

theorem unaryCode_pt : ComputableTidilyInPolyTime unaryCode encUnary encBits := by
  unfold unaryCode
  have h : ComputableTidilyInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
    id'.of_enc_eq (fun _ => rfl)
  exact bitsAppend h (const _)

theorem natCode_pt : ComputableTidilyInPolyTime natCode encNat encBits := by
  unfold natCode
  have hb : ComputableTidilyInPolyTime (fun x : ℕ => Nat.bits x) encNat encBits :=
    id'.of_enc_eq (fun _ => rfl)
  exact bitsAppend (unaryCode_pt.comp (length_bits.comp hb)) hb

@[fun_prop]
theorem natCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encNat) :
    ComputableTidilyInPolyTime (fun a => natCode (f a)) encIn encBits := natCode_pt.comp hf

theorem intCode_pt : ComputableTidilyInPolyTime intCode encIntBin encBits := by
  unfold intCode
  exact bitsCons intBin_isNeg (natCode_pt.comp intBin_natAbs)

@[fun_prop]
theorem intCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℤ}
    (hf : ComputableTidilyInPolyTime f encIn encIntBin) :
    ComputableTidilyInPolyTime (fun a => intCode (f a)) encIn encBits := intCode_pt.comp hf

theorem ratCode_pt : ComputableTidilyInPolyTime ratCode Encoding.encRat encBits := by
  unfold ratCode
  exact bitsAppend (intCode_pt.comp (ComputableInPolyTime.rat_num.tidy))
    (natCode_pt.comp (ComputableInPolyTime.rat_den.tidy))

@[fun_prop]
theorem ratCode_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℚ}
    (hf : ComputableTidilyInPolyTime f encIn Encoding.encRat) :
    ComputableTidilyInPolyTime (fun a => ratCode (f a)) encIn encBits := ratCode_pt.comp hf

/-- Plain-layer form of the ratCode writer. -/
theorem ratCode_polytime : ComputableInPolyTime ratCode Encoding.encRat encBits :=
  ComputableInPolyTime.of_tidy ratCode_pt

/-- Plain-layer form of the unary-code reader: `leadTrue (unaryCode b ++ rest) = b`. -/
theorem leadTrue_polytime : ComputableInPolyTime leadTrue encBits encUnary :=
  ComputableInPolyTime.of_tidy leadTrue_pt

end STOC2027BoolCSP.Approximation.Codec

end

-- ===== Solutions/Sol_e32_Parse.lean =====
section

/-!
# Parsing conjunction-instance codes and writing Gram codes in polynomial time
-/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw

namespace STOC2027BoolCSP.Approximation.E32

open Codec

/-- Read one clause code: `k` natCodes (variables), `k` sign bits, the weight. -/
def readClause (k : ℕ) (s : List Bool × List RawCons) : List Bool × List RawCons :=
  ((readRat ((readTok^[k] (s.1, [])).1.drop k)).2,
    s.2 ++ [(((readTok^[k] (s.1, [])).2, (readTok^[k] (s.1, [])).1.take k),
      (readRat ((readTok^[k] (s.1, [])).1.drop k)).1)])

theorem readClause_pt (k : ℕ) : ComputableTidilyInPolyTime (readClause k)
    (encPair encBits (encList encRawCons)) (encPair encBits (encList encRawCons)) := by
  have hw : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => s.1)
    (encPair encBits (encList encRawCons)) encBits := fst _ _
  have hr : ComputableTidilyInPolyTime (fun s : List Bool × List RawCons => readTok^[k] (s.1, []))
      (encPair encBits (encList encRawCons)) (encPair encBits (encList encNat)) :=
    iterate_readTok_pt (const k) (hw.prod (const []))
  have hr1 := (fst _ _).comp hr
  have hr2 := (snd _ _).comp hr
  have hk : ComputableTidilyInPolyTime (fun _ : List Bool × List RawCons => k)
    (encPair encBits (encList encRawCons)) encUnary := const k
  have hrr := readRat_pt.comp (bitsDrop' hr1 hk)
  have hel := ((hr2.prod (bitsTake' hr1 hk)).prod ((fst _ _).comp hrr))
  unfold readClause
  exact ((snd _ _).comp hrr).prod (listAppend' (snd _ _) (cons' hel (const [])))

lemma readClause_suffix (k : ℕ) (s : List Bool × List RawCons) : (readClause k s).1 <:+ s.1 :=
  (readRat_suffix _).trans ((List.drop_suffix _ _).trans (iterate_readTok_suffix k _))

lemma readClause_snd (k : ℕ) (s : List Bool × List RawCons) : ∃ e, (readClause k s).2 = s.2 ++ [e] ∧
    (encRawCons e).length ≤ 25 * s.1.length + 8 * k + 10 := by
  refine ⟨_, rfl, ?_⟩
  have h1 := iterate_readTok_pot k (s.1, [])
  have hsuf := (iterate_readTok_suffix k (s.1, [])).length_le
  have h2 := readRat_size ((readTok^[k] (s.1, [])).1.drop k)
  have h3 : ((readTok^[k] (s.1, [])).1.drop k).length ≤ s.1.length := by
    simp only [List.length_drop]; simp only at hsuf; omega
  have h4 : ((readTok^[k] (s.1, [])).1.take k).length ≤ s.1.length := by
    simp only [List.length_take]; simp only at hsuf; omega
  simp only [encRawCons, length_encPair, encBits_apply]
  simp only [encList_nil, List.length_nil] at h1
  omega

/-- Read the clause list: count code, then that many clause codes (at most `|w|`). -/
def clausesRead (k : ℕ) (w : List Bool) : List Bool × List RawCons :=
  (readClause k)^[min w.length (readNat w).1] ((readNat w).2, [])

theorem clausesRead_pt (k : ℕ) : ComputableTidilyInPolyTime (clausesRead k) encBits
    (encPair encBits (encList encRawCons)) := by
  have hc : ComputableTidilyInPolyTime (fun w : List Bool => min w.length (readNat w).1)
      encBits encUnary := by
    have := readNat_pt
    fun_prop
  have hi : ComputableTidilyInPolyTime (fun w : List Bool =>
      (((readNat w).2, []) : List Bool × List RawCons)) encBits
      (encPair encBits (encList encRawCons)) := by
    have := readNat_pt
    fun_prop
  refine (iterate_spec hc hi (readClause_pt k)
    (fun w i st => st.1 <:+ w ∧ st.2.length ≤ i ∧
      ∀ e ∈ st.2, (encRawCons e).length ≤ 25 * w.length + 8 * k + 10)
    (fun w => ⟨readNat_suffix _, by simp, by simp⟩) ?_
    (size := fun w => 2 * w.length + 1 + w.length * (50 * w.length + 16 * k + 21))
    (PolyBounded.of_forall_le (100 + 16 * k) 2 (fun w => by
      simp only [encBits_apply]
      have h1 : w.length ≤ (w.length + 1) ^ 2 := by nlinarith
      have h2 := Nat.mul_le_mul_left k h1
      nlinarith)) ?_).1
  · intro w i st _ ⟨hsuf, hlen, hall⟩
    obtain ⟨e, he, hbd⟩ := readClause_snd k st
    refine ⟨(readClause_suffix k st).trans hsuf, ?_, ?_⟩
    · rw [he]; simp; omega
    · intro x hx
      rw [he, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hall x hx
      · have := hsuf.length_le; omega
  · intro w i st hi ⟨hsuf, hlen, hall⟩
    have hsum : (encList encRawCons st.2).length ≤ st.2.length * (50 * w.length + 16 * k + 21) := by
      rw [length_encList]
      have : ∀ x ∈ st.2.map (fun a => 2 * (encRawCons a).length + 1), x ≤ 50 * w.length + 16 * k + 21 := by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have := hall e he; omega
      simpa using List.sum_le_card_nsmul _ _ this
    have hi' : st.2.length ≤ w.length := by
      have : min w.length (readNat w).1 ≤ w.length := Nat.min_le_left _ _
      omega
    have := Nat.mul_le_mul_right (50 * w.length + 16 * k + 21) hi'
    have := hsuf.length_le
    simp only [length_encPair, encBits_apply]
    omega

/-- After the `natCode k` and the unary variable count. -/
def afterNK (w : List Bool) : List Bool :=
  (readNat w).2.drop (leadTrue (readNat w).2 + 1)

/-- The parser of `C.code ++ ratCode τ`. -/
def parseConj (k : ℕ) (w : List Bool) : RawInst × ℚ :=
  ((leadTrue (readNat w).2, (clausesRead k (afterNK w)).2),
    (readRat (clausesRead k (afterNK w)).1).1)

theorem parseConj_pt (k : ℕ) : ComputableTidilyInPolyTime (parseConj k) encBits
    (encPair Raw.encRawInst Encoding.encRat) := by
  have hrn : ComputableTidilyInPolyTime (fun w : List Bool => (readNat w).2) encBits encBits :=
    (snd _ _).comp readNat_pt
  have hn : ComputableTidilyInPolyTime (fun w : List Bool => leadTrue (readNat w).2) encBits
      encUnary := leadTrue_pt.comp hrn
  have ha : ComputableTidilyInPolyTime afterNK encBits encBits := by
    unfold afterNK
    have h1 : ComputableTidilyInPolyTime (fun w : List Bool => leadTrue (readNat w).2 + 1) encBits
        encUnary := by fun_prop
    exact bitsDrop' hrn h1
  have h := (clausesRead_pt k).comp ha
  have hr := readRat_pt.comp ((fst _ _).comp h)
  unfold parseConj
  exact (hn.prod ((snd _ _).comp h)).prod ((fst _ _).comp hr)

/-- The code of one clause. -/
def clauseCode {k : ℕ} (C : ConjInstance k) (c : Fin C.M) : List Bool :=
  (List.ofFn (C.clause c).vars).flatMap (fun v => natCode v.val) ++
    List.ofFn (C.clause c).sign ++ ratCode (C.w c)

theorem readClause_code {k : ℕ} (C : ConjInstance k) (c : Fin C.M) (rest : List Bool)
    (acc : List RawCons) :
    readClause k (clauseCode C c ++ rest, acc) =
      (rest, acc ++ [((List.ofFn fun j => ((C.clause c).vars j).val, List.ofFn (C.clause c).sign),
        C.w c)]) := by
  have hv : (List.ofFn (C.clause c).vars).flatMap (fun v => natCode v.val) =
      (List.ofFn fun j => ((C.clause c).vars j).val).flatMap natCode := by
    rw [show (List.ofFn fun j => ((C.clause c).vars j).val) = (List.ofFn (C.clause c).vars).map Fin.val
      from (List.map_ofFn).symm, List.flatMap_map]
  have hlen : (List.ofFn fun j => ((C.clause c).vars j).val).length = k := List.length_ofFn
  have hit := iterate_readTok (List.ofFn fun j => ((C.clause c).vars j).val)
    (List.ofFn (C.clause c).sign ++ ratCode (C.w c) ++ rest) []
  rw [hlen] at hit
  unfold readClause clauseCode
  simp only
  rw [hv, List.append_assoc, List.append_assoc, ← List.append_assoc (List.ofFn _) (ratCode _),
    hit]
  simp only [List.nil_append]
  have hs : (List.ofFn (C.clause c).sign).length = k := List.length_ofFn
  rw [List.append_assoc (List.ofFn _) (ratCode _) rest, List.drop_left' hs, List.take_left' hs,
    readRat_ratCode]

theorem iterate_readClause {k : ℕ} (C : ConjInstance k) (l : List (Fin C.M)) (rest : List Bool)
    (acc : List RawCons) :
    (readClause k)^[l.length] (l.flatMap (clauseCode C) ++ rest, acc) =
      (rest, acc ++ l.map fun c =>
        ((List.ofFn fun j => ((C.clause c).vars j).val, List.ofFn (C.clause c).sign), C.w c)) := by
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc,
      readClause_code, ih]
    simp

theorem parseConj_gen {k : ℕ} (C : ConjInstance k) (rest : List Bool) :
    parseConj k (C.code ++ rest) = (rawConj C, (readRat rest).1) := by
  have hcode : C.code ++ rest = natCode k ++ (unaryCode C.n ++
      (natCode C.M ++ ((List.finRange C.M).flatMap (clauseCode C) ++ rest))) := by
    have hcl : clauseCode C = fun c => (List.ofFn (C.clause c).vars).flatMap (fun v => natCode v.val) ++
        (List.ofFn (C.clause c).sign ++ ratCode (C.w c)) := by
      funext c; simp [clauseCode, List.append_assoc]
    rw [hcl]
    simp only [ConjInstance.code, listCode, List.append_assoc, List.length_finRange]
  have h1 : (readNat (C.code ++ rest)).2 = unaryCode C.n ++
      (natCode C.M ++ ((List.finRange C.M).flatMap (clauseCode C) ++ rest)) := by
    rw [hcode, readNat_natCode]
  have h2 : leadTrue (readNat (C.code ++ rest)).2 = C.n := by
    rw [h1, leadTrue_unaryCode]
  have h3 : afterNK (C.code ++ rest) =
      natCode C.M ++ ((List.finRange C.M).flatMap (clauseCode C) ++ rest) := by
    unfold afterNK
    rw [h2, h1]
    exact List.drop_left' (by simp [unaryCode])
  have hcount : ∀ w : List Bool, w = natCode C.M ++
      ((List.finRange C.M).flatMap (clauseCode C) ++ rest) → min w.length (readNat w).1 = C.M := by
    intro w hw
    rw [hw, readNat_natCode]
    apply Nat.min_eq_right
    have : C.M ≤ ((List.finRange C.M).flatMap (clauseCode C)).length := by
      have : ∀ c, 1 ≤ (clauseCode C c).length := by
        intro c; simp only [clauseCode, List.length_append, ratCode, intCode, List.length_cons]
        omega
      calc C.M = (List.finRange C.M).length := (List.length_finRange).symm
        _ ≤ _ := by
          clear hw hcode h1 h2 h3
          induction (List.finRange C.M) with
          | nil => simp
          | cons c l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons]
                           have := this c; omega
    simp only [List.length_append]; omega
  have hcr : clausesRead k (afterNK (C.code ++ rest)) =
      (rest, (List.finRange C.M).map fun c =>
        ((List.ofFn fun j => ((C.clause c).vars j).val, List.ofFn (C.clause c).sign), C.w c)) := by
    unfold clausesRead
    rw [hcount _ h3, h3, readNat_natCode]
    have := iterate_readClause C (List.finRange C.M) (rest) []
    rw [List.length_finRange] at this
    simpa using this
  unfold parseConj
  rw [hcr, h2]
  simp [rawConj, List.ofFn_eq_map]

theorem parseConj_code {k : ℕ} (C : ConjInstance k) (τ : ℚ) :
    parseConj k (C.code ++ ratCode τ) = (rawConj C, τ) := by
  rw [parseConj_gen]
  have hr : readRat (ratCode τ) = (τ, []) := by simpa using readRat_ratCode τ []
  rw [hr]

/-- Writing a raw matrix row by row as rational codes. -/
def encM (M : RawMat) : List Bool := M.flatMap fun row => row.flatMap ratCode

theorem encM_pt : Turing.MultiTapeTM.ComputableInPolyTime encM encRawMat encBits := by
  have hrow : ComputableTidilyInPolyTime (fun row : List ℚ => row.flatMap ratCode)
      (encList Encoding.encRat) encBits :=
    flatMapToBitsWithInput (f := fun _ q => ratCode q) id' (ratCode_pt.comp (snd _ _))
  exact .of_tidy (flatMapToBitsWithInput (f := fun _ (row : List ℚ) => row.flatMap ratCode) id'
    (hrow.comp (snd _ _)))

theorem encM_rawGram {n M : ℕ} (G : Matrix (Idx n M) (Idx n M) ℚ) :
    encM (rawGram G) = gramCode G := by
  simp [encM, rawGram, gramCode, List.flatMap_map]



lemma haltsWithin_mono {M : CoinMachine} {input tape out : List Bool} {T T' : ℕ}
    (h : M.HaltsWithin input tape T out) (hT : T ≤ T') : M.HaltsWithin input tape T' out := by
  obtain ⟨s, c, hs, h1, h2, h3⟩ := h
  exact ⟨s, c, hs.trans hT, h1, h2, h3⟩

lemma eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)


end STOC2027BoolCSP.Approximation.E32

end

-- ===== Solutions/Sol_sdppt_Defs.lean =====
section

/-!
# Raw (list-based) ellipsoid solver: shared definitions for the proof of `Raw.sdp_polytime`

Everything is computed on lists of rationals indexed by natural numbers (`getE`, `getV`, `mk`,
`mkV`). Loop states are protected by a clipping guard `clip b` that replaces a rational of height
above `2^b` by `0`; on valid inputs the guard never fires (proved separately).
-/

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT

/-! ## Generic list helpers -/

def getE (M : RawMat) (i j : ℕ) : ℚ := (M.getD i []).getD j 0
def getV (v : List ℚ) (i : ℕ) : ℚ := v.getD i 0
def mk (N : ℕ) (g : ℕ → ℕ → ℚ) : RawMat :=
  (List.range N).map fun i => (List.range N).map fun j => g i j
def mkV (N : ℕ) (g : ℕ → ℚ) : List ℚ := (List.range N).map g

/-- `q` has height at most `2^b`: `|q| ≤ 2^b` and denominator at most `2^b`. -/
def small (b : ℕ) (q : ℚ) : Prop := |q| ≤ 2 ^ b ∧ (q.den : ℚ) ≤ 2 ^ b

/-- The clipping guard. -/
def clip (b : ℕ) (q : ℚ) : ℚ :=
  if (decide (|q| ≤ 2 ^ b) && decide ((q.den : ℚ) ≤ 2 ^ b)) = true then q else 0

/-- Raw slot-indexed matrix of a matrix over an enumeration `es`. -/
def rmE {σ : Type} (es : List σ) (Q : Matrix σ σ ℚ) : RawMat :=
  es.map fun i => es.map fun j => Q i j

/-! ## Exact pivoting test on raw matrices -/

/-- State of the forward pass: current size, current matrix, recorded lifts (`(0, [])` for a
deleted zero row, `(a, b)` for a pivot), termination flag, base witness. -/
abbrev PState := ℕ × RawMat × List (ℚ × List ℚ) × Bool × List ℚ

/-- Index of the first nonzero entry in row `0`, columns `1 … m-1` (shifted by one). -/
def pivIdx (B : RawMat) (m : ℕ) : ℕ :=
  ((List.range (m - 1)).map fun j => decide (getE B 0 (j + 1) ≠ 0)).idxOf true

def fwd (b : ℕ) (st : PState) : PState :=
  if (st.2.2.2.1 || st.1 == 0) = true then st else
  if getE st.2.1 0 0 < 0 then
    (st.1, st.2.1, st.2.2.1, true, mkV st.1 fun i => if i = 0 then 1 else 0)
  else if getE st.2.1 0 0 = 0 then
    if pivIdx st.2.1 st.1 < st.1 - 1 then
      (st.1, st.2.1, st.2.2.1, true, mkV st.1 fun i =>
        if i = 0 then
          clip b (-(getE st.2.1 (pivIdx st.2.1 st.1 + 1) (pivIdx st.2.1 st.1 + 1) + 1) /
            (2 * getE st.2.1 0 (pivIdx st.2.1 st.1 + 1)))
        else if i = pivIdx st.2.1 st.1 + 1 then 1 else 0)
    else
      (st.1 - 1, mk (st.1 - 1) (fun i j => getE st.2.1 (i + 1) (j + 1)), (0, []) :: st.2.2.1,
        false, [])
  else
    (st.1 - 1, mk (st.1 - 1) (fun i j => clip b (getE st.2.1 (i + 1) (j + 1) -
        getE st.2.1 (i + 1) 0 * getE st.2.1 0 (j + 1) / getE st.2.1 0 0)),
      (getE st.2.1 0 0, mkV (st.1 - 1) fun j => getE st.2.1 0 (j + 1)) :: st.2.2.1, false, [])

/-- Back-substitution step. -/
def liftStep (b : ℕ) (v : List ℚ) (e : ℚ × List ℚ) : List ℚ :=
  if e.1 = 0 then 0 :: v
  else clip b (-((List.range e.2.length).map fun j => getV e.2 j * getV v j).sum / e.1) :: v

def psdInit (b : ℕ) (A : RawMat) : PState :=
  (A.length, mk A.length (fun i j => clip b (getE A i j)), [], false, [])

/-- Raw version of `psdWitness`. -/
def psdRaw (b : ℕ) (A : RawMat) : Option (List ℚ) :=
  if ((fwd b)^[A.length] (psdInit b A)).2.2.2.1 = true then
    some (((fwd b)^[A.length] (psdInit b A)).2.2.1.foldl (liftStep b)
      ((fwd b)^[A.length] (psdInit b A)).2.2.2.2)
  else none

/-- Every matrix met by the recursion of `psdWitness` has all entries satisfying `P`. -/
def TraceAll (P : ℚ → Prop) : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Prop
  | 0, _ => True
  | m + 1, A => (∀ i j, P (A i j)) ∧
      (A 0 0 = 0 → (∀ j : Fin m, A 0 j.succ = 0) →
        TraceAll P m (fun i j => A i.succ j.succ)) ∧
      (0 < A 0 0 → TraceAll P m (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0))

/-! ## Rounding, square root, central cut -/

def sqrtStep (n t m : ℕ) : ℕ := if (2 * t + 1) ^ 2 ≤ n / 2 ^ (2 * m) then 2 * t + 1 else 2 * t
def sqrtR (n M : ℕ) : ℕ := (List.range M).reverse.foldl (fun t m => sqrtStep n t m) 0

def sqrtLowR (m : ℕ) (x : ℚ) : ℚ :=
  (sqrtR (x.num.toNat * x.den * 4 ^ m) (x.num.toNat * x.den * 4 ^ m).size : ℚ) /
    (2 ^ m * x.den)

def dyRoundR (p : ℕ) (x : ℚ) : ℚ := (⌊x * 2 ^ p⌋ : ℚ) / 2 ^ p

/-- Raw central cut (`cutUpdate`) on `d`-dimensional data. -/
def cutR (p d : ℕ) (c : List ℚ) (Q : RawMat) (a : List ℚ) : List ℚ × RawMat :=
  if ((List.range d).map fun i => getV a i *
      ((List.range d).map fun j => getE Q i j * getV a j).sum).sum ≤ 0 then (c, Q) else
  (mkV d fun i => dyRoundR p (getV c i +
      ((List.range d).map fun j => getE Q i j * getV a j).sum /
        (((d : ℚ) + 1) * sqrtLowR p ((List.range d).map fun i => getV a i *
          ((List.range d).map fun j => getE Q i j * getV a j).sum).sum)),
    mk d fun i j => dyRoundR p ((1 + 2 * (1 / (12 * (d : ℚ) ^ 2))) *
      ((d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1) * (getE Q i j - 2 / ((d : ℚ) + 1) *
        (((List.range d).map fun l => getE Q i l * getV a l).sum *
          ((List.range d).map fun l => getE Q j l * getV a l).sum) /
        ((List.range d).map fun i => getV a i *
          ((List.range d).map fun j => getE Q i j * getV a j).sum).sum))))

/-! ## The instance -/

/-- Raw input: `((n, clauses), τ)`. -/
abbrev RIn := RawInst × ℚ

def nR (x : RIn) : ℕ := x.1.1
def MR (x : RIn) : ℕ := x.1.2.length
def DR (x : RIn) : ℕ := nR x + 1 + MR x
def clR (x : RIn) (c : ℕ) : (List ℕ × List Bool) × ℚ := x.1.2.getD c (([], []), 0)
def wR (x : RIn) (c : ℕ) : ℚ := (clR x c).2

/-- `link C c a` on raw data. -/
def linkR (k : ℕ) (x : RIn) (c a : ℕ) : ℚ :=
  if a = 0 then 1 else
    ((List.range k).map fun j => if (clR x c).1.1.getD j 0 + 1 = a then
      sgnQ ((clR x c).1.2.getD j false) else 0).sum

/-- `linked C c a` on raw data. -/
def linkedR (k : ℕ) (x : RIn) (c a : ℕ) : Bool :=
  decide (a = 0) || (List.range k).any fun j => decide ((clR x c).1.1.getD j 0 + 1 = a)

def ipColR (k : ℕ) (x : RIn) (c a : ℕ) : ℚ := (1 / (2 * ((k : ℚ) + 1))) * linkR k x c a

/-- `G0mat` at positions (`i ≤ n`: shared vector `i`; `i > n`: clause `i - (n+1)`). -/
def G0R (k : ℕ) (x : RIn) (i j : ℕ) : ℚ :=
  if i ≤ nR x then
    (if j ≤ nR x then (if i = j then 1 else 0) else ipColR k x (j - (nR x + 1)) i)
  else if j ≤ nR x then ipColR k x (i - (nR x + 1)) j
  else ((List.range (nR x + 1)).map fun a =>
      ipColR k x (i - (nR x + 1)) a * ipColR k x (j - (nR x + 1)) a).sum +
    (if i = j then 1 / (4 * ((k : ℚ) + 1)) else 0)

/-- Free positions (`slotB`) at positions. -/
def slotR (k : ℕ) (x : RIn) (i j : ℕ) : Bool :=
  if i ≤ nR x then
    (if j ≤ nR x then decide (i < j) else !linkedR k x (j - (nR x + 1)) i)
  else if j ≤ nR x then false else decide (i ≤ j)

/-- The list of free coordinates, as position pairs. -/
def slots (k : ℕ) (x : RIn) : List (ℕ × ℕ) :=
  (List.range (DR x)).flatMap fun i =>
    ((List.range (DR x)).filter fun j => slotR k x i j).map fun j => (i, j)

/-- Coordinate vector read at a position pair (`yAt`). -/
def yAtR (sl : List (ℕ × ℕ)) (y : List ℚ) (i j : ℕ) : ℚ := y.getD (sl.idxOf (i, j)) 0

def deltaR (k : ℕ) (x : RIn) (sl : List (ℕ × ℕ)) (y : List ℚ) (i j : ℕ) : ℚ :=
  if i ≤ nR x then
    (if j ≤ nR x then
      (if i < j then yAtR sl y i j else if j < i then yAtR sl y j i else 0)
    else if linkedR k x (j - (nR x + 1)) i = true then
      linkR k x (j - (nR x + 1)) i * yAtR sl y j j else yAtR sl y i j)
  else if j ≤ nR x then
    (if linkedR k x (i - (nR x + 1)) j = true then
      linkR k x (i - (nR x + 1)) j * yAtR sl y i i else yAtR sl y j i)
  else (if i ≤ j then yAtR sl y i j else yAtR sl y j i)

def gramR (k : ℕ) (x : RIn) (sl : List (ℕ × ℕ)) (y : List ℚ) (i j : ℕ) : ℚ :=
  G0R k x i j + deltaR k x sl y i j

def gramM (k : ℕ) (x : RIn) (sl : List (ℕ × ℕ)) (y : List ℚ) : RawMat :=
  mk (DR x) (gramR k x sl y)

def cutVecR (k : ℕ) (x : RIn) (sl : List (ℕ × ℕ)) (v : List ℚ) : List ℚ :=
  sl.map fun l => if l.1 = l.2 then
      getV v l.1 * getV v l.1 + 2 * getV v l.1 * ((List.range (nR x + 1)).map fun a =>
        if linkedR k x (l.1 - (nR x + 1)) a = true then
          linkR k x (l.1 - (nR x + 1)) a * getV v a else 0).sum
    else 2 * getV v l.1 * getV v l.2

def objVecR (x : RIn) (sl : List (ℕ × ℕ)) : List ℚ :=
  sl.map fun l => if l.1 = l.2 then wR x (l.1 - (nR x + 1)) else 0

def objQR (k : ℕ) (x : RIn) (sl : List (ℕ × ℕ)) (y : List ℚ) : ℚ :=
  ((List.range (MR x)).map fun c =>
    wR x c * gramR k x sl y (nR x + 1 + c) (nR x + 1 + c)).sum

/-! ## Counts and the iteration -/

def dR (k : ℕ) (x : RIn) : ℕ := (slots k x).length

def volR (k : ℕ) (x : RIn) : ℚ :=
  (4 * (DR x : ℚ) ^ 2 * (dR k x : ℚ)) /
    ((x.2 / 8) * ((1 / (2 * (MR x : ℚ) + 4 * ((k : ℚ) + 1))) / (2 * (DR x : ℚ) * k))) ^ 2

def itersR (k : ℕ) (x : RIn) : ℕ :=
  (2 * dR k x + 2) * (dR k x * (Nat.log 2 ⌈volR k x⌉₊ + 1))

def precR (k : ℕ) (x : RIn) : ℕ := 2 * itersR k x + 16 + 5 * dR k x

/-- The clipping bound. -/
def bndR (k : ℕ) (x : RIn) : ℕ := 64 * (DR x + 2) * (precR k x + k + DR x + 10)

abbrev RState := List ℚ × RawMat × List ℚ

def initR (k : ℕ) (x : RIn) : RState :=
  (mkV (dR k x) fun _ => 0,
    mk (dR k x) (fun i j => if i = j then 4 * (DR x : ℚ) ^ 2 * (dR k x : ℚ) else 0),
    mkV (dR k x) fun _ => 0)

/-- One raw iteration (`b`: clip bound, `p`: precision). -/
def stepR (k : ℕ) (x : RIn) (sl : List (ℕ × ℕ)) (b p : ℕ) (st : RState) : RState :=
  if (psdRaw b (gramM k x sl st.1)).isSome = true then
    ((cutR p sl.length st.1 st.2.1
        (cutVecR k x sl ((psdRaw b (gramM k x sl st.1)).getD []))).1.map (clip b),
      (cutR p sl.length st.1 st.2.1
        (cutVecR k x sl ((psdRaw b (gramM k x sl st.1)).getD []))).2.map (List.map (clip b)),
      st.2.2)
  else
    ((cutR p sl.length st.1 st.2.1 (objVecR x sl)).1.map (clip b),
      (cutR p sl.length st.1 st.2.1 (objVecR x sl)).2.map (List.map (clip b)),
      if objQR k x sl st.2.2 < objQR k x sl st.1 then st.1 else st.2.2)

/-- The raw solver. -/
def fR (k : ℕ) (x : RIn) : RawMat :=
  gramM k x (slots k x)
    ((stepR k x (slots k x) (bndR k x) (precR k x))^[itersR k x] (initR k x)).2.2

/-! ## Spec-side vocabulary -/

/-- Position of an index of the Gram matrix (order `e, d_1, …, d_n, z_1, …, z_M`). -/
def posIdx {n M : ℕ} : Idx n M → ℕ
  | Sum.inl a => a.val
  | Sum.inr c => n + 1 + c.val

/-- The spec-side clip bound. -/
def bndS {k : ℕ} (C : ConjInstance k) (τ : ℚ) : ℕ :=
  64 * (gramDim C + 2) * (prec C τ + k + gramDim C + 10)

/-- The Gram matrix reindexed by `Fin (n + 1 + M)` (as in `gramWitness`). -/
def finGram {k : ℕ} (C : ConjInstance k) (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ) :
    Matrix (Fin (C.n + 1 + C.M)) (Fin (C.n + 1 + C.M)) ℚ :=
  G.submatrix finSumFinEquiv.symm finSumFinEquiv.symm

end SPT

end

-- ===== Solutions/Sol_sdppt_Cut.lean =====
section

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
open Encoding (encRat)

namespace SPT.Cut

theorem sqrt_rec (n : ℕ) : Nat.sqrt n =
    if (2 * Nat.sqrt (n / 4) + 1) ^ 2 ≤ n then 2 * Nat.sqrt (n / 4) + 1 else 2 * Nat.sqrt (n / 4) := by
  set r := Nat.sqrt (n / 4)
  have h1 : r * r ≤ n / 4 := Nat.sqrt_le _
  have h2 : n / 4 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have h1' : 4 * (r * r) ≤ n := by omega
  have h2' : n < 4 * ((r + 1) * (r + 1)) := by omega
  split_ifs with h
  · symm; rw [Nat.eq_sqrt]; constructor
    · nlinarith
    · nlinarith
  · symm; rw [Nat.eq_sqrt]; constructor
    · nlinarith
    · push Not at h; nlinarith

theorem sqrtStep_eq (n m : ℕ) : sqrtStep n (Nat.sqrt (n / 4 ^ (m + 1))) m = Nat.sqrt (n / 4 ^ m) := by
  have e1 : n / 4 ^ (m + 1) = n / 4 ^ m / 4 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have e2 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [sqrt_rec (n / 4 ^ m), sqrtStep, e1, e2]

theorem sqrtR_fold (n : ℕ) : ∀ M, (List.range M).reverse.foldl (fun t m => sqrtStep n t m)
    (Nat.sqrt (n / 4 ^ M)) = Nat.sqrt n := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, sqrtStep_eq, ih]

theorem sqrtR_of_lt (n M : ℕ) (h : n < 4 ^ M) : sqrtR n M = Nat.sqrt n := by
  have h0 : n / 4 ^ M = 0 := Nat.div_eq_of_lt h
  have := sqrtR_fold n M
  rw [h0, Nat.sqrt_zero] at this
  exact this

theorem sqrtR_size (n : ℕ) : sqrtR n n.size = Nat.sqrt n := by
  apply sqrtR_of_lt
  calc n < 2 ^ n.size := Nat.lt_size_self n
    _ ≤ 4 ^ n.size := Nat.pow_le_pow_left (by norm_num) _

theorem sqrtLowR_eq (m : ℕ) (x : ℚ) : sqrtLowR m x = sqrtLow m x := by
  unfold sqrtLowR sqrtLow; rw [sqrtR_size]

theorem range_map_eq {σ β : Type} (es : List σ) (F : ℕ → β) (G : σ → β)
    (h : ∀ j (hj : j < es.length), F j = G es[j]) : (List.range es.length).map F = es.map G := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  simp at h1
  exact h _ h1

theorem getV_map {σ : Type} (es : List σ) (a : σ → ℚ) (j : ℕ) (hj : j < es.length) :
    getV (es.map a) j = a es[j] := by
  unfold getV; simp [hj]

theorem getE_rmE {σ : Type} (es : List σ) (Q : Matrix σ σ ℚ) (i j : ℕ) (hi : i < es.length)
    (hj : j < es.length) : getE (rmE es Q) i j = Q es[i] es[j] := by
  unfold getE rmE; simp [hi, hj]

theorem card_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) : Fintype.card σ = es.length := by
  rw [← Finset.card_univ, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x; simp [hall]

theorem sum_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) (f : σ → ℚ) : ∑ i, f i = (es.map f).sum := by
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext x; simp [hall]

theorem row_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) (a : σ → ℚ) (Q : Matrix σ σ ℚ) (i : ℕ) (hi : i < es.length) :
    ((List.range es.length).map fun j => getE (rmE es Q) i j * getV (es.map a) j).sum =
      (Matrix.mulVec Q a) es[i] := by
  rw [range_map_eq es _ (fun j => Q es[i] j * a j), Matrix.mulVec, dotProduct, sum_eq es hnd hall]
  intro j hj
  rw [getE_rmE es Q i j hi hj, getV_map es a j hj]

theorem quad_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) (a : σ → ℚ) (Q : Matrix σ σ ℚ) :
    ((List.range es.length).map fun i => getV (es.map a) i *
      ((List.range es.length).map fun j => getE (rmE es Q) i j * getV (es.map a) j).sum).sum =
      a ⬝ᵥ (Matrix.mulVec Q a) := by
  rw [range_map_eq es _ (fun i => a i * (Matrix.mulVec Q a) i), dotProduct, sum_eq es hnd hall]
  intro j hj
  rw [getV_map es a j hj, row_eq es hnd hall a Q j hj]

end SPT.Cut

namespace SPT.Cut

theorem sqrtStep_growth (n t m : ℕ) : (encNat (sqrtStep n t m)).length ≤ (encNat t).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  unfold sqrtStep
  split_ifs
  · rw [Nat.size_le]
    have := Nat.lt_size_self t
    rw [pow_succ]; omega
  · rw [Nat.size_le]
    have := Nat.lt_size_self t
    rw [pow_succ]; omega

abbrev eS := encPair (encPair (encPair encNat encUnary) encNat) encUnary

theorem sqrtStep_pt :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => sqrtStep p.1.1.1 p.1.2 p.2) eS encNat := by
  have h1 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.1.2 + 1) eS encNat := by
    fun_prop
  have h0 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.1.2) eS encNat := by
    fun_prop
  have h2 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (2 * p.1.2 + 1) ^ 2) eS encNat :=
    ComputableTidilyInPolyTime.binary_pow' h1 (ComputableTidilyInPolyTime.const 2)
  have h3 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.2) eS encUnary := by
    fun_prop
  have h4 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) eS encNat := by
    fun_prop
  have h5 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1 / 2 ^ (2 * p.2)) eS
      encNat :=
    ComputableTidilyInPolyTime.binary_div' h4 (ComputableTidilyInPolyTime.binary_two_pow.comp h3)
  exact .of_tidy (ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' h2 h5) h1 h0)

theorem sqrtR_pt : ComputableInPolyTime (fun p : ℕ × ℕ => sqrtR p.1 p.2) (encPair encNat encUnary) encNat := by
  have hl : ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.2).reverse) (encPair encNat encUnary)
      (encList encUnary) := by
    fun_prop
  unfold sqrtR
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (par := id)
    (step := fun (p : ℕ × ℕ) t m => sqrtStep p.1 t m) id' hl (const 0) sqrtStep_pt
    (growth := fun _ => 1) (.const 1) (fun x state value _ => sqrtStep_growth _ _ _)

@[fun_prop] theorem sqrtR_pt' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => sqrtR (f a) (g a)) input encNat :=
  sqrtR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

@[fun_prop] theorem toNat_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℤ}
    (hf : ComputableInPolyTime f input encIntBin) :
    ComputableInPolyTime (fun a => (f a).toNat) input encNat :=
  intBin_toNat.comp hf

theorem sqrtLowR_pt : ComputableInPolyTime (fun p : ℕ × ℚ => sqrtLowR p.1 p.2)
    (encPair encUnary encRat) encRat := by
  unfold sqrtLowR
  fun_prop

@[fun_prop] theorem sqrtLowR_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => sqrtLowR (f a) (g a)) input encRat :=
  sqrtLowR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem dyRoundR_pt : ComputableInPolyTime (fun p : ℕ × ℚ => dyRoundR p.1 p.2)
    (encPair encUnary encRat) encRat := by
  unfold dyRoundR
  fun_prop

@[fun_prop] theorem dyRoundR_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => dyRoundR (f a) (g a)) input encRat :=
  dyRoundR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

end SPT.Cut

namespace SPT

theorem cutR_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) (p : ℕ) (c a : σ → ℚ) (Q : Matrix σ σ ℚ) :
    cutR p es.length (es.map c) (rmE es Q) (es.map a) =
      (es.map (cutUpdate p c Q a).1, rmE es (cutUpdate p c Q a).2) := by
  unfold cutR
  rw [Cut.quad_eq es hnd hall]
  simp only [cutUpdate, qStar, slack, Cut.card_eq es hnd hall, Cut.sqrtLowR_eq]
  split_ifs with h
  · rfl
  · refine Prod.ext ?_ ?_
    · simp only [mkV]
      apply Cut.range_map_eq
      intro j hj
      rw [Cut.getV_map es c j hj, Cut.row_eq es hnd hall a Q j hj, dyRoundR, dyRound]
    · simp only [mk]
      conv_rhs => rw [rmE]
      apply Cut.range_map_eq
      intro i hi
      apply Cut.range_map_eq
      intro j hj
      rw [Cut.getE_rmE es Q i j hi hj, Cut.row_eq es hnd hall a Q i hi,
        Cut.row_eq es hnd hall a Q j hj, Matrix.of_apply, Matrix.of_apply, dyRoundR, dyRound]


theorem cutR_pt : ComputableInPolyTime
    (fun z : (ℕ × ℕ) × (List ℚ × RawMat × List ℚ) => cutR z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
    (encPair (encPair encUnary encUnary)
      (encPair (encList Encoding.encRat) (encPair encRawMat (encList Encoding.encRat))))
    (encPair (encList Encoding.encRat) encRawMat) := by
  unfold cutR mkV mk getE getV encRawMat
  fun_prop

end SPT


end

-- ===== Solutions/Sol_sdppt_Inst.lean =====
section

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT

variable {k : ℕ} (C : ConjInstance k) (τ : ℚ)

/-- An enumeration of the free coordinates matching the raw slot list. -/
def IsEnum (es : List (Slot C)) : Prop :=
  es.Nodup ∧ (∀ l, l ∈ es) ∧
    es.map (fun l => (posIdx l.1.1, posIdx l.1.2)) = slots k (rawConj C, τ)

namespace Inst

theorem sum_range_eq (k : ℕ) (f : ℕ → ℚ) : ((List.range k).map f).sum = ∑ j : Fin k, f j := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.sum_range_succ, Fin.sum_univ_castSucc, ih]; simp

theorem idxList_eq (n M : ℕ) :
    idxList n M = (List.finRange (n + 1 + M)).map finSumFinEquiv.symm := by
  apply List.ext_getElem
  · simp [idxList]
  · intro i h1 h2
    simp only [idxList, List.getElem_map, List.getElem_finRange]
    rw [List.getElem_append]
    split_ifs with h
    · simp only [List.getElem_map, List.getElem_finRange]
      rw [Equiv.eq_symm_apply]; ext; simp
    · simp only [List.getElem_map, List.getElem_finRange]
      rw [Equiv.eq_symm_apply]; simp at h ⊢; omega

theorem posIdx_symm {n M : ℕ} (p : Fin (n + 1 + M)) : posIdx (finSumFinEquiv.symm p) = p.val := by
  rcases h : finSumFinEquiv.symm p with a | c
  · have := congrArg finSumFinEquiv h; simp at this; subst this; simp [posIdx]
  · have := congrArg finSumFinEquiv h; simp at this; subst this; simp [posIdx]

theorem posIdx_eq {n M : ℕ} (i : Idx n M) : posIdx i = (finSumFinEquiv i).val := by
  rw [← posIdx_symm]; simp

theorem posIdx_lt {n M : ℕ} (i : Idx n M) : posIdx i < n + 1 + M := by
  rw [posIdx_eq]; exact Fin.isLt _

theorem posIdx_inj {n M : ℕ} {i j : Idx n M} (h : posIdx i = posIdx j) : i = j := by
  rw [posIdx_eq, posIdx_eq] at h; exact finSumFinEquiv.injective (Fin.ext h)

theorem map_posIdx (n M : ℕ) : (idxList n M).map posIdx = List.range (n + 1 + M) := by
  rw [idxList_eq, List.map_map]
  rw [show posIdx ∘ (finSumFinEquiv.symm : Fin (n+1+M) → Idx n M) = Fin.val from funext posIdx_symm]
  exact List.map_coe_finRange_eq_range

theorem idxList_nodup (n M : ℕ) : (idxList n M).Nodup := by
  rw [idxList_eq]; exact (List.nodup_finRange _).map finSumFinEquiv.symm.injective

theorem mem_idxList {n M : ℕ} (i : Idx n M) : i ∈ idxList n M := by
  rw [idxList_eq]; simp only [List.mem_map, List.mem_finRange, true_and]; exact ⟨_, finSumFinEquiv.symm_apply_apply i⟩



theorem nR_raw : nR (rawConj C, τ) = C.n := rfl
theorem MR_raw : MR (rawConj C, τ) = C.M := by simp [MR, rawConj]
theorem DR_raw : DR (rawConj C, τ) = C.n + 1 + C.M := by simp [DR, nR_raw, MR_raw]

theorem clR_raw (c : Fin C.M) : clR (rawConj C, τ) c.val =
    ((List.ofFn fun j => ((C.clause c).vars j).val, List.ofFn (C.clause c).sign), C.w c) := by
  simp [clR, rawConj]

theorem wR_raw (c : Fin C.M) : wR (rawConj C, τ) c.val = C.w c := by
  simp [wR, clR_raw]

theorem linkR_raw (c : Fin C.M) (a : Fin (C.n + 1)) :
    linkR k (rawConj C, τ) c.val a.val = link C c a := by
  unfold linkR link
  rw [clR_raw, sum_range_eq]
  by_cases ha : a = 0
  · simp [ha]
  · have ha' : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
    simp only [ha', ha, if_false]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Fin.ext_iff]

theorem linkedR_raw (c : Fin C.M) (a : Fin (C.n + 1)) :
    linkedR k (rawConj C, τ) c.val a.val = linked C c a := by
  unfold linkedR linked
  rw [clR_raw]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  refine or_congr (by rw [Fin.ext_iff, Fin.val_zero]) ⟨fun ⟨j, hj, h⟩ => ⟨⟨j, hj⟩, ?_⟩, fun ⟨j, h⟩ => ⟨j, j.2, ?_⟩⟩
  · simp [hj, Fin.ext_iff] at h ⊢; omega
  · simp [Fin.ext_iff] at h ⊢; omega

theorem ipColR_raw (c : Fin C.M) (a : Fin (C.n + 1)) :
    ipColR k (rawConj C, τ) c.val a.val = ipCol C c a := by
  rw [ipColR, linkR_raw]; rfl

@[simp] theorem posIdx_inl {n M : ℕ} (a : Fin (n + 1)) : posIdx (Sum.inl a : Idx n M) = a.val := rfl
@[simp] theorem posIdx_inr {n M : ℕ} (c : Fin M) : posIdx (Sum.inr c : Idx n M) = n + 1 + c.val := rfl

theorem sub_pos_eq (n c : ℕ) : n + 1 + c - (n + 1) = c := by omega

theorem G0R_pos (i j : Idx C.n C.M) :
    G0R k (rawConj C, τ) (posIdx i) (posIdx j) = G0mat C i j := by
  rcases i with a | c <;> rcases j with b | c'
  · have ha := a.2; have hb := b.2
    have h1 : (a : ℕ) ≤ C.n := by omega
    have h2 : (b : ℕ) ≤ C.n := by omega
    simp [G0R, nR_raw, G0mat, Fin.ext_iff, h1, h2]
    split_ifs <;> simp_all
  · have ha := a.2
    have h1 : (a : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c' : ℕ) ≤ C.n := by omega
    simp only [G0R, posIdx_inl, posIdx_inr, nR_raw, G0mat, h1, h2, if_true, if_false, sub_pos_eq,
      ipColR_raw]
  · have hb := b.2
    have h1 : (b : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c : ℕ) ≤ C.n := by omega
    simp only [G0R, posIdx_inl, posIdx_inr, nR_raw, G0mat, h1, h2, if_true, if_false, sub_pos_eq,
      ipColR_raw]
  · have h1 : ¬ C.n + 1 + (c : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c' : ℕ) ≤ C.n := by omega
    simp only [G0R, posIdx_inr, nR_raw, G0mat, h1, h2, if_false, sub_pos_eq, sum_range_eq]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [ipColR_raw, ipColR_raw]
    · simp [Fin.ext_iff]


theorem slotR_pos (i j : Idx C.n C.M) :
    slotR k (rawConj C, τ) (posIdx i) (posIdx j) = slotB C (i, j) := by
  rcases i with a | c <;> rcases j with b | c'
  · have h1 : (a : ℕ) ≤ C.n := by omega
    have h2 : (b : ℕ) ≤ C.n := by omega
    simp only [slotR, posIdx_inl, nR_raw, h1, h2, if_true, slotB, Fin.lt_def]
    exact decide_eq_decide.mpr Iff.rfl
  · have h1 : (a : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c' : ℕ) ≤ C.n := by omega
    simp only [slotR, posIdx_inl, posIdx_inr, nR_raw, h1, h2, if_true, if_false, sub_pos_eq,
      linkedR_raw, slotB]
  · have h1 : (b : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c : ℕ) ≤ C.n := by omega
    simp only [slotR, posIdx_inl, posIdx_inr, nR_raw, h1, h2, if_true, if_false, slotB]
  · have h1 : ¬ C.n + 1 + (c : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c' : ℕ) ≤ C.n := by omega
    simp only [slotR, posIdx_inr, nR_raw, h1, h2, if_false, slotB, Fin.le_def]
    simp

theorem flatMap_filter_eq {α β : Type} (l1 : List α) (l2 : List β) (P : α → β → Bool) :
    l1.flatMap (fun i => (l2.filter (P i)).map (Prod.mk i)) =
      (l1 ×ˢ l2).filter (fun p => P p.1 p.2) := by
  show _ = (l1.flatMap fun a => l2.map (Prod.mk a)).filter _
  rw [List.filter_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.filter_map]; rfl

/-- The slot list on the spec side. -/
def L : List (Idx C.n C.M × Idx C.n C.M) := (idxList C.n C.M ×ˢ idxList C.n C.M).filter (slotB C)

def pp {n M : ℕ} (p : Idx n M × Idx n M) : ℕ × ℕ := (posIdx p.1, posIdx p.2)

theorem product_map {α β : Type} (l1 l2 : List α) (f : α → β) :
    (l1.map f) ×ˢ (l2.map f) = (l1 ×ˢ l2).map (fun p => (f p.1, f p.2)) := by
  show (l1.map f).flatMap (fun a => (l2.map f).map (Prod.mk a)) =
    (l1.flatMap fun a => l2.map (Prod.mk a)).map _
  rw [List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  simp [List.map_map, Function.comp_def]

theorem L_map : (L C).map pp = slots k (rawConj C, τ) := by
  unfold slots
  rw [DR_raw, ← map_posIdx, flatMap_filter_eq, product_map, List.filter_map, L]
  congr 1
  exact List.filter_congr fun p _ => (slotR_pos C τ p.1 p.2).symm

theorem L_nodup : (L C).Nodup := ((idxList_nodup _ _).product (idxList_nodup _ _)).filter _

theorem mem_L (p : Idx C.n C.M × Idx C.n C.M) : p ∈ L C ↔ slotB C p = true := by
  rcases p with ⟨i, j⟩
  simp [L, List.mem_product, mem_idxList]

def esL : List (Slot C) := (L C).pmap Subtype.mk (fun p hp => (mem_L C p).mp hp)

theorem esL_val : (esL C).map Subtype.val = L C := by
  rw [esL, List.map_pmap]; exact List.pmap_eq_self.mpr fun _ _ => rfl

theorem pp_inj {n M : ℕ} : Function.Injective (pp : Idx n M × Idx n M → ℕ × ℕ) := by
  intro p q h
  simp only [pp, Prod.mk.injEq] at h
  exact Prod.ext (posIdx_inj h.1) (posIdx_inj h.2)


theorem yAt_single (l : Slot C) (r : Idx C.n C.M × Idx C.n C.M) :
    yAt (Pi.single l (1 : ℚ)) r = if r = l.1 then 1 else 0 := by
  unfold yAt
  split_ifs with h1 h2 h2
  · subst h2; simp
  · rw [Pi.single_apply, if_neg]; intro e; exact h2 (congrArg Subtype.val e)
  · exact absurd (h2 ▸ l.2) h1
  · rfl

theorem delta_offdiag (l : Slot C) (hl : l.1.1 ≠ l.1.2) (i j : Idx C.n C.M) :
    delta C (Pi.single l (1 : ℚ)) i j =
      (if (i, j) = l.1 then 1 else 0) + (if (j, i) = l.1 then 1 else 0) := by
  obtain ⟨⟨p, q⟩, hs⟩ := l
  simp only at hl ⊢
  rcases p with a | c <;> rcases q with b | c' <;> simp [slotB] at hs <;>
    rcases i with a' | c'' <;> rcases j with b' | c''' <;>
    simp only [delta, yAt_single, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      false_and, and_false] <;> split_ifs <;> first | (simp_all; done) | (simp_all [Fin.ext_iff]; done) | (simp_all [Fin.ext_iff]; omega)


theorem cutVec_offdiag (l : Slot C) (hl : l.1.1 ≠ l.1.2) (w : Idx C.n C.M → ℚ) :
    cutVec C w l = 2 * w l.1.1 * w l.1.2 := by
  unfold cutVec
  simp only [dotProduct, Matrix.mulVec, delta_offdiag C l hl]
  obtain ⟨⟨p, q⟩, hs⟩ := l
  simp only [Prod.mk.injEq, ite_and, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_add, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq', Finset.sum_ite_irrel]; ring

/-- The linked part of a clause column. -/
def gL (c : Fin C.M) : Idx C.n C.M → ℚ
  | Sum.inl a => if linked C c a then link C c a else 0
  | Sum.inr _ => 0

theorem delta_diag (c : Fin C.M) (hl : slotB C (Sum.inr c, Sum.inr c) = true) (i j : Idx C.n C.M) :
    delta C (Pi.single (⟨(Sum.inr c, Sum.inr c), hl⟩ : Slot C) (1 : ℚ)) i j =
      (if i = Sum.inr c ∧ j = Sum.inr c then 1 else 0) + (if j = Sum.inr c then gL C c i else 0) +
        (if i = Sum.inr c then gL C c j else 0) := by
  rcases i with a' | c1 <;> rcases j with b' | c2 <;>
    simp only [delta, yAt_single, gL, Prod.mk.injEq, Sum.inr.injEq, reduceCtorEq,
      false_and, and_false] <;> split_ifs <;> simp_all

theorem cutVec_diag (c : Fin C.M) (hl : slotB C (Sum.inr c, Sum.inr c) = true) (w : Idx C.n C.M → ℚ) :
    cutVec C w ⟨(Sum.inr c, Sum.inr c), hl⟩ = w (Sum.inr c) * w (Sum.inr c) +
      2 * w (Sum.inr c) * ∑ a : Fin (C.n + 1),
        (if linked C c a then link C c a * w (Sum.inl a) else 0) := by
  unfold cutVec
  simp only [dotProduct, Matrix.mulVec, delta_diag C c hl]
  simp only [ite_and, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_add]
  have hg : ∀ u : Idx C.n C.M → ℚ, ∑ i, u i * gL C c i =
      ∑ a : Fin (C.n + 1), (if linked C c a then link C c a * u (Sum.inl a) else 0) := by
    intro u
    rw [Fintype.sum_sum_type]
    simp only [gL, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have e1 : ∑ x, w x * (gL C c x * w (Sum.inr c)) = (∑ x, w x * gL C c x) * w (Sum.inr c) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ x, gL C c x * w x = ∑ x, w x * gL C c x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e1, e2, hg]
  ring

theorem getV_pos (v : Fin (C.n + 1 + C.M) → ℚ) (i : Idx C.n C.M) :
    getV (List.ofFn v) (posIdx i) = (v ∘ finSumFinEquiv) i := by
  unfold getV
  rw [List.getD_eq_getElem _ _ (by simpa using posIdx_lt i), List.getElem_ofFn]
  simp only [Function.comp_apply]
  congr 1
  exact Fin.ext (posIdx_eq i)

theorem getD_idxOf_map {α β γ : Type} [BEq β] [LawfulBEq β] (es : List α) (f : α → β)
    (hf : Function.Injective f) (y : α → γ) (d : γ) (a : α) (ha : a ∈ es) :
    (es.map y).getD ((es.map f).idxOf (f a)) d = y a := by
  induction es with
  | nil => simp at ha
  | cons b t ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hb : b = a
    · subst hb; simp
    · have hne : (f b == f a) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hb (hf h)
      rw [hne]
      simp only [cond_false, List.getD_cons_succ]
      exact ih (by simpa [Ne.symm hb] using ha)

theorem getD_idxOf_not {β γ : Type} [BEq β] [LawfulBEq β] (sl : List β) (ys : List γ)
    (hl : ys.length = sl.length) (d : γ) (b : β) (hb : b ∉ sl) :
    ys.getD (sl.idxOf b) d = d := by
  rw [List.idxOf_eq_length hb]
  exact List.getD_eq_default _ _ hl.le


end Inst

open Inst in
theorem exists_enum : ∃ es, IsEnum C τ es := by
  refine ⟨esL C, ?_, ?_, ?_⟩
  · exact List.Nodup.of_map Subtype.val (by rw [esL_val]; exact L_nodup C)
  · intro l
    have : l.1 ∈ L C := (mem_L C l.1).mpr l.2
    rw [← esL_val] at this
    obtain ⟨l', h, e⟩ := List.mem_map.mp this
    exact (Subtype.ext e : l' = l) ▸ h
  · rw [← L_map C τ, ← esL_val, List.map_map]; rfl

open Inst in
theorem DR_rawConj : DR (rawConj C, τ) = gramDim C := DR_raw C τ

open Inst in
theorem MR_rawConj : MR (rawConj C, τ) = C.M := MR_raw C τ

open Inst in
theorem rawGram_eq (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℚ) : rawGram G = rawMat (finGram C G) := by
  simp [rawGram, rawMat, idxList_eq, List.ofFn_eq_map, finGram, List.map_map, Function.comp_def]

namespace Inst

theorem yAtR_pos (es : List (Slot C)) (h : IsEnum C τ es) (y : Slot C → ℚ) (i j : Idx C.n C.M) :
    yAtR (slots k (rawConj C, τ)) (es.map y) (posIdx i) (posIdx j) = yAt y (i, j) := by
  rw [← h.2.2]
  unfold yAtR yAt
  have hinj : Function.Injective (fun l : Slot C => (posIdx l.1.1, posIdx l.1.2)) :=
    fun l l' e => Subtype.ext (pp_inj e)
  split_ifs with hs
  · exact getD_idxOf_map es _ hinj y 0 ⟨(i, j), hs⟩ (h.2.1 _)
  · refine getD_idxOf_not _ _ (by simp) _ _ ?_
    intro hm
    obtain ⟨l, _, e⟩ := List.mem_map.mp hm
    have : l.1 = (i, j) := pp_inj e
    exact hs (this ▸ l.2)

theorem deltaR_pos (es : List (Slot C)) (h : IsEnum C τ es) (y : Slot C → ℚ) (i j : Idx C.n C.M) :
    deltaR k (rawConj C, τ) (slots k (rawConj C, τ)) (es.map y) (posIdx i) (posIdx j) =
      delta C y i j := by
  have hy := yAtR_pos C τ es h y
  rcases i with a | c <;> rcases j with b | c'
  · have h1 : (a : ℕ) ≤ C.n := by omega
    have h2 : (b : ℕ) ≤ C.n := by omega
    have e1 := hy (Sum.inl a) (Sum.inl b)
    have e2 := hy (Sum.inl b) (Sum.inl a)
    simp only [posIdx_inl] at e1 e2
    simp only [deltaR, posIdx_inl, nR_raw, h1, h2, if_true, delta, e1, e2, Fin.lt_def]
  · have h1 : (a : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c' : ℕ) ≤ C.n := by omega
    have e1 := hy (Sum.inl a) (Sum.inr c')
    have e2 := hy (Sum.inr c') (Sum.inr c')
    simp only [posIdx_inl, posIdx_inr] at e1 e2
    simp only [deltaR, posIdx_inl, posIdx_inr, nR_raw, h1, h2, if_true, if_false, delta, e1, e2,
      sub_pos_eq, linkedR_raw, linkR_raw, Rat.cast_id]
  · have h1 : (b : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c : ℕ) ≤ C.n := by omega
    have e1 := hy (Sum.inl b) (Sum.inr c)
    have e2 := hy (Sum.inr c) (Sum.inr c)
    simp only [posIdx_inl, posIdx_inr] at e1 e2
    simp only [deltaR, posIdx_inl, posIdx_inr, nR_raw, h1, h2, if_true, if_false, delta, e1, e2,
      sub_pos_eq, linkedR_raw, linkR_raw, Rat.cast_id]
  · have h1 : ¬ C.n + 1 + (c : ℕ) ≤ C.n := by omega
    have h2 : ¬ C.n + 1 + (c' : ℕ) ≤ C.n := by omega
    have e1 := hy (Sum.inr c) (Sum.inr c')
    have e2 := hy (Sum.inr c') (Sum.inr c)
    simp only [posIdx_inr] at e1 e2
    simp only [deltaR, posIdx_inr, nR_raw, h1, h2, if_false, delta, e1, e2, Fin.le_def,
      Nat.add_le_add_iff_left]

theorem gramR_pos (es : List (Slot C)) (h : IsEnum C τ es) (y : Slot C → ℚ) (i j : Idx C.n C.M) :
    gramR k (rawConj C, τ) (slots k (rawConj C, τ)) (es.map y) (posIdx i) (posIdx j) =
      gramOf C y i j := by
  rw [gramR, G0R_pos, deltaR_pos C τ es h]; rfl

end Inst

open Inst in
theorem gramM_eq (es : List (Slot C)) (h : IsEnum C τ es) (y : Slot C → ℚ) :
    gramM k (rawConj C, τ) (slots k (rawConj C, τ)) (es.map y) = rawGram (gramOf C y) := by
  unfold gramM mk rawGram
  rw [DR_raw, ← map_posIdx C.n C.M, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  exact gramR_pos C τ es h y i j

open Inst in
theorem cutVecR_eq (es : List (Slot C)) (h : IsEnum C τ es) (v : Fin (C.n + 1 + C.M) → ℚ) :
    cutVecR k (rawConj C, τ) (slots k (rawConj C, τ)) (List.ofFn v) =
      es.map (cutVec C (v ∘ finSumFinEquiv)) := by
  rw [cutVecR, ← h.2.2, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  obtain ⟨⟨p, q⟩, hl⟩ := l
  simp only [Function.comp_apply]
  by_cases hpq : p = q
  · subst hpq
    rcases p with a | c
    · simp [slotB] at hl
    · rw [if_pos rfl, cutVec_diag, getV_pos]
      simp only [posIdx_inr, nR_raw, sub_pos_eq, sum_range_eq]
      congr 2
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [linkedR_raw, linkR_raw]
      have := getV_pos C v (Sum.inl a)
      simp only [posIdx_inl] at this
      rw [this]
  · rw [if_neg (fun e => hpq (posIdx_inj e)), cutVec_offdiag C _ hpq, getV_pos, getV_pos]

open Inst in
theorem objVecR_eq (es : List (Slot C)) (h : IsEnum C τ es) :
    objVecR (rawConj C, τ) (slots k (rawConj C, τ)) = es.map (objVec C) := by
  rw [objVecR, ← h.2.2, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  obtain ⟨⟨p, q⟩, hl⟩ := l
  rcases p with a | c <;> rcases q with b | c'
  · have hab : (a : ℕ) < b := by simpa [slotB] using hl
    simp [objVec, show (a : ℕ) ≠ b by omega]
  · have := a.2
    simp [objVec, show (a : ℕ) ≠ C.n + 1 + c' by omega]
  · simp [slotB] at hl
  · simp only [Function.comp_apply, posIdx_inr, Nat.add_left_cancel_iff, objVec, Fin.ext_iff]
    split_ifs with hc
    · rw [nR_raw, sub_pos_eq, wR_raw]
    · rfl

open Inst in
theorem objQR_eq (es : List (Slot C)) (h : IsEnum C τ es) (y : Slot C → ℚ) :
    objQR k (rawConj C, τ) (slots k (rawConj C, τ)) (es.map y) = objQ C y := by
  rw [objQR, MR_raw, sum_range_eq, objQ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [wR_raw]
  congr 1
  exact gramR_pos C τ es h y (Sum.inr c) (Sum.inr c)

end SPT

end

-- ===== Solutions/Sol_sdppt_PT.lean =====
section

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
open Encoding (encRat)

namespace SPT.PT

theorem encRat_length (q : ℚ) : (encRat q).length = 2 * q.num.natAbs.size + q.den.size + 3 := by
  have h : ∀ n, (Encoding.encNat n).length = n.size := fun n => Nat.size_eq_bits_len n
  have h2 : ∀ z : ℤ, (Encoding.encInt z).length = z.natAbs.size + 1 := fun z => by
    show (decide (z < 0) :: Encoding.encNat z.natAbs).length = _
    simp [h]
  simp [Encoding.encRat, Encoding.encPair, Encoding.frame, h, h2]
  ring

theorem small_len {b : ℕ} {q : ℚ} (h : small b q) : (encRat q).length ≤ 5 * b + 6 := by
  obtain ⟨h1, h2⟩ := h
  have hden : q.den ≤ 2 ^ b := by exact_mod_cast h2
  have hnum : q.num.natAbs ≤ 2 ^ b * 2 ^ b := by
    have e : (q.num.natAbs : ℚ) = |q| * q.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul]
      simp
    have : (q.num.natAbs : ℚ) ≤ 2 ^ b * 2 ^ b := by
      rw [e]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
    exact_mod_cast this
  have s1 : q.den.size ≤ b + 1 := by
    rw [Nat.size_le]; calc q.den ≤ 2 ^ b := hden
      _ < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have s2 : q.num.natAbs.size ≤ 2 * b + 1 := by
    rw [Nat.size_le]; calc q.num.natAbs ≤ 2 ^ b * 2 ^ b := hnum
      _ = 2 ^ (2 * b) := by rw [← pow_add]; ring_nf
      _ < 2 ^ (2 * b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [encRat_length]; omega

theorem small_zero (b : ℕ) : small b 0 := by
  refine ⟨by simp, ?_⟩
  simp; exact one_le_pow₀ (by norm_num)

theorem small_one (b : ℕ) : small b 1 := by
  refine ⟨by simp; exact one_le_pow₀ (by norm_num), ?_⟩
  simp; exact one_le_pow₀ (by norm_num)

theorem small_clip (b : ℕ) (q : ℚ) : small b (clip b q) := by
  unfold clip
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  · exact small_zero b

/-- list bounded in length and entries. -/
def SL (b N : ℕ) (l : List ℚ) : Prop := l.length ≤ N ∧ ∀ q ∈ l, small b q
def SM (b N : ℕ) (B : RawMat) : Prop := B.length ≤ N ∧ ∀ r ∈ B, SL b N r

theorem getV_small {b N : ℕ} {l : List ℚ} (h : SL b N l) (i : ℕ) : small b (getV l i) := by
  unfold getV
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact small_zero b
  | some q => exact h.2 q (List.mem_of_getElem? hi)

theorem row_SL {b N : ℕ} {B : RawMat} (h : SM b N B) (i : ℕ) : SL b N (B.getD i []) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : B[i]? with
  | none => exact ⟨by simp, by simp⟩
  | some r => exact h.2 r (List.mem_of_getElem? hi)

theorem getE_small {b N : ℕ} {B : RawMat} (h : SM b N B) (i j : ℕ) : small b (getE B i j) :=
  getV_small (row_SL h i) j

theorem mkV_SL {b N n : ℕ} {g : ℕ → ℚ} (hn : n ≤ N) (hg : ∀ i, small b (g i)) :
    SL b N (mkV n g) := by
  refine ⟨by simp [mkV]; exact hn, fun q hq => ?_⟩
  simp only [mkV, List.mem_map] at hq
  obtain ⟨i, -, rfl⟩ := hq; exact hg i

theorem mk_SM {b N n : ℕ} {g : ℕ → ℕ → ℚ} (hn : n ≤ N) (hg : ∀ i j, small b (g i j)) :
    SM b N (mk n g) := by
  refine ⟨by simp [mk]; exact hn, fun r hr => ?_⟩
  simp only [mk, List.mem_map] at hr
  obtain ⟨i, -, rfl⟩ := hr
  exact mkV_SL hn (hg i)

def Inv (b N i : ℕ) (st : PState) : Prop :=
  st.1 ≤ N ∧ SM b N st.2.1 ∧ st.2.2.1.length ≤ i ∧
    (∀ e ∈ st.2.2.1, small b e.1 ∧ SL b N e.2) ∧ SL b N st.2.2.2.2

theorem fwd_inv {b N i : ℕ} {st : PState} (h : Inv b N i st) : Inv b N (i + 1) (fwd b st) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold fwd
  split_ifs
  · exact ⟨h1, h2, by omega, h4, h5⟩
  · refine ⟨h1, h2, by first | omega | (dsimp only; omega), h4, mkV_SL h1 fun i => ?_⟩
    split_ifs
    · exact small_one b
    · exact small_zero b
  · refine ⟨h1, h2, by first | omega | (dsimp only; omega), h4, mkV_SL h1 fun i => ?_⟩
    split_ifs
    · exact small_clip _ _
    · exact small_one b
    · exact small_zero b
  · refine ⟨by simp; omega, mk_SM (by omega) fun i j => getE_small h2 _ _, by simp; omega,
      ?_, ⟨by simp, by simp⟩⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨small_zero b, by simp [SL]⟩
    · exact h4 e he
  · refine ⟨by simp; omega, mk_SM (by omega) fun i j => small_clip _ _, by simp; omega,
      ?_, ⟨by simp, by simp⟩⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨getE_small h2 _ _, mkV_SL (by omega) fun j => getE_small h2 _ _⟩
    · exact h4 e he


abbrev encM : RawMat ↪ List Bool := encList (encList encRat)

theorem clip_pt : ComputableInPolyTime (fun p : ℕ × ℚ => clip p.1 p.2) (encPair encUnary encRat) encRat := by
  unfold clip
  fun_prop

@[fun_prop] theorem clip_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => clip (f a) (g a)) input encRat :=
  clip_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem getE_pt : ComputableInPolyTime (fun p : RawMat × ℕ × ℕ => getE p.1 p.2.1 p.2.2)
    (encPair encM (encPair encUnary encUnary)) encRat := by
  unfold getE
  fun_prop

@[fun_prop] theorem getE_pt' {α : Type} {input : α ↪ List Bool} {M : α → RawMat} {f g : α → ℕ}
    (hM : ComputableInPolyTime M input encM)
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => getE (M a) (f a) (g a)) input encRat :=
  getE_pt.comp (g := fun a => (M a, f a, g a)) (hM.prod (hf.prod hg))

theorem getV_pt : ComputableInPolyTime (fun p : List ℚ × ℕ => getV p.1 p.2)
    (encPair (encList encRat) encUnary) encRat := by
  unfold getV
  fun_prop

@[fun_prop] theorem getV_pt' {α : Type} {input : α ↪ List Bool} {M : α → List ℚ} {f : α → ℕ}
    (hM : ComputableInPolyTime M input (encList encRat))
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => getV (M a) (f a)) input encRat :=
  getV_pt.comp (g := fun a => (M a, f a)) (hM.prod hf)

theorem pivIdx_pt : ComputableInPolyTime (fun p : RawMat × ℕ => pivIdx p.1 p.2)
    (encPair encM encUnary) encUnary := by
  unfold pivIdx
  fun_prop

@[fun_prop] theorem pivIdx_pt' {α : Type} {input : α ↪ List Bool} {M : α → RawMat} {f : α → ℕ}
    (hM : ComputableInPolyTime M input encM)
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => pivIdx (M a) (f a)) input encUnary :=
  pivIdx_pt.comp (g := fun a => (M a, f a)) (hM.prod hf)

abbrev encPS : PState ↪ List Bool :=
  encPair encUnary (encPair encM (encPair (encList (encPair encRat (encList encRat)))
    (encPair encBool (encList encRat))))

theorem fwd_pt : ComputableInPolyTime (fun p : ℕ × PState => fwd p.1 p.2)
    (encPair encUnary encPS) encPS := by
  unfold fwd mk mkV
  fun_prop


theorem inv_init (b : ℕ) (A : RawMat) : Inv b A.length 0 (psdInit b A) :=
  ⟨le_rfl, mk_SM le_rfl fun _ _ => small_clip _ _, by simp [psdInit], by simp [psdInit],
    ⟨by simp [psdInit], by simp [psdInit]⟩⟩

def sizeP (b N : ℕ) : ℕ :=
  2 * N + 1 + (2 * (N * (2 * (N * (2 * (5 * b + 6) + 1)) + 1)) + 1 +
    (2 * (N * (2 * (2 * (5 * b + 6) + 1 + N * (2 * (5 * b + 6) + 1)) + 1)) + 1 +
      (2 * 1 + 1 + N * (2 * (5 * b + 6) + 1))))

theorem SL_len {b N : ℕ} {l : List ℚ} (h : SL b N l) :
    (encList encRat l).length ≤ N * (2 * (5 * b + 6) + 1) :=
  (length_encList_le _ _ (fun q hq => small_len (h.2 q hq))).trans (Nat.mul_le_mul_right _ h.1)

theorem inv_size {b N i : ℕ} {st : PState} (h : Inv b N i st) (hi : i ≤ N) :
    (encPS st).length ≤ sizeP b N := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hB : (encM st.2.1).length ≤ N * (2 * (N * (2 * (5 * b + 6) + 1)) + 1) :=
    (length_encList_le _ _ (fun r hr => SL_len (h2.2 r hr))).trans (Nat.mul_le_mul_right _ h2.1)
  have hL : (encList (encPair encRat (encList encRat)) st.2.2.1).length ≤
      N * (2 * (2 * (5 * b + 6) + 1 + N * (2 * (5 * b + 6) + 1)) + 1) := by
    refine (length_encList_le _ _ (fun e he => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    rw [length_encPair]
    have := small_len (h4 e he).1
    have := SL_len (h4 e he).2
    omega
  have hv := SL_len h5
  simp only [encPS, length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
    List.length_singleton, sizeP]
  omega

theorem sizeP_pb : PolyBounded (fun z : ℕ × RawMat => (encPair encUnary encM z).length)
    (fun z => sizeP z.1 z.2.length) := by
  have h : ComputableInPolyTime (fun z : ℕ × RawMat => sizeP z.1 z.2.length)
      (encPair encUnary encM) encUnary := by
    unfold sizeP; fun_prop
  exact h.polyBounded

theorem iterP_pt : ComputableInPolyTime (fun z : ℕ × RawMat => (fwd z.1)^[z.2.length] (psdInit z.1 z.2))
    (encPair encUnary encM) encPS := by
  have hinit : ComputableInPolyTime (fun z : ℕ × RawMat => psdInit z.1 z.2)
      (encPair encUnary encM) encPS := by
    unfold psdInit mk; fun_prop
  exact (iterateWith_spec (par := fun z : ℕ × RawMat => z.1) (fst _ _) (by fun_prop) hinit fwd_pt
    (fun z i st => Inv z.1 z.2.length i st) (fun z => inv_init z.1 z.2)
    (fun z i st _ h => fwd_inv h) sizeP_pb (fun z i st hi h => inv_size h hi)).1

theorem liftStep_pt : ComputableInPolyTime (fun p : (ℕ × List ℚ) × (ℚ × List ℚ) => liftStep p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary (encList encRat)) (encPair encRat (encList encRat))) (encList encRat) := by
  unfold liftStep; fun_prop

def psdPost (b : ℕ) (st : PState) : Option (List ℚ) :=
  if st.2.2.2.1 = true then some (st.2.2.1.foldl (liftStep b) st.2.2.2.2) else none

theorem liftStep_growth (b : ℕ) (v : List ℚ) (e : ℚ × List ℚ) :
    (encList encRat (liftStep b v e)).length ≤ (encList encRat v).length + (2 * (5 * b + 6) + 1) := by
  unfold liftStep
  split_ifs
  · simp only [encList_cons, List.length_append, length_frame]
    have := small_len (small_zero b); omega
  · simp only [encList_cons, List.length_append, length_frame]
    have := small_len (small_clip b (-((List.range e.2.length).map fun j => getV e.2 j * getV v j).sum / e.1))
    omega

theorem psdPost_pt : ComputableInPolyTime (fun y : ℕ × PState => psdPost y.1 y.2)
    (encPair encUnary encPS) (encOption (encList encRat)) := by
  have hf : ComputableInPolyTime (fun y : ℕ × PState => y.2.2.2.1.foldl (liftStep y.1) y.2.2.2.2.2)
      (encPair encUnary encPS) (encList encRat) := by
    refine foldlWith_of_bounded_growth (par := fun y : ℕ × PState => y.1)
      (list := fun y => y.2.2.2.1) (init := fun y => y.2.2.2.2.2) (step := liftStep)
      (by fun_prop) (by fun_prop) (by fun_prop) liftStep_pt
      (growth := fun y => 2 * (5 * y.1 + 6) + 1) ?_ (fun y st v _ => liftStep_growth _ _ _)
    have h : ComputableInPolyTime (fun y : ℕ × PState => 2 * (5 * y.1 + 6) + 1)
        (encPair encUnary encPS) encUnary := by fun_prop
    exact h.polyBounded
  unfold psdPost
  exact ite' (by fun_prop) ((optionSome _).comp hf) (const none)

end SPT.PT

namespace SPT

theorem psdRaw_pt : ComputableInPolyTime (fun z : ℕ × RawMat => psdRaw z.1 z.2)
    (encPair encUnary encRawMat) (encOption (encList Encoding.encRat)) := by
  have h := PT.psdPost_pt.comp (g := fun z : ℕ × RawMat => (z.1, (fwd z.1)^[z.2.length] (psdInit z.1 z.2)))
    ((fst _ _).prod PT.iterP_pt)
  exact h

end SPT

namespace SPT.PT

abbrev encX : RIn ↪ List Bool :=
  encPair (encPair encUnary (encList (encPair (encPair (encList encNat) encBits) encRat))) encRat

theorem nR_pt : ComputableInPolyTime nR encX encUnary := by unfold nR; fun_prop
theorem MR_pt : ComputableInPolyTime MR encX encUnary := by unfold MR; fun_prop
theorem DR_pt : ComputableInPolyTime DR encX encUnary := by unfold DR nR MR; fun_prop

@[fun_prop] theorem nR_pt' {α : Type} {input : α ↪ List Bool} {f : α → RIn}
    (hf : ComputableInPolyTime f input encX) : ComputableInPolyTime (fun a => nR (f a)) input encUnary :=
  nR_pt.comp hf
@[fun_prop] theorem MR_pt' {α : Type} {input : α ↪ List Bool} {f : α → RIn}
    (hf : ComputableInPolyTime f input encX) : ComputableInPolyTime (fun a => MR (f a)) input encUnary :=
  MR_pt.comp hf
@[fun_prop] theorem DR_pt' {α : Type} {input : α ↪ List Bool} {f : α → RIn}
    (hf : ComputableInPolyTime f input encX) : ComputableInPolyTime (fun a => DR (f a)) input encUnary :=
  DR_pt.comp hf

theorem clR_pt : ComputableInPolyTime (fun p : RIn × ℕ => clR p.1 p.2) (encPair encX encUnary)
    (encPair (encPair (encList encNat) encBits) encRat) := by unfold clR; fun_prop

@[fun_prop] theorem clR_pt' {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => clR (f a) (g a)) input (encPair (encPair (encList encNat) encBits) encRat) :=
  clR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem wR_pt : ComputableInPolyTime (fun p : RIn × ℕ => wR p.1 p.2) (encPair encX encUnary) encRat := by
  unfold wR; fun_prop

theorem sgnQ_pt : ComputableInPolyTime sgnQ encBool encRat := by unfold sgnQ; fun_prop

@[fun_prop] theorem sgnQ_pt' {α : Type} {input : α ↪ List Bool} {f : α → Bool}
    (hf : ComputableInPolyTime f input encBool) : ComputableInPolyTime (fun a => sgnQ (f a)) input encRat :=
  sgnQ_pt.comp hf

theorem eqU_pt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 + 1 = p.2)) (encPair encNat encUnary)
    encBool := by
  have h1 : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1 + 1) (encPair encNat encUnary) encNat :=
    ComputableTidilyInPolyTime.binary_add' (ComputableTidilyInPolyTime.fst _ _)
      (ComputableTidilyInPolyTime.const 1)
  have h2 : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encNat encUnary) encNat :=
    ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.snd _ _)
  exact .of_tidy (ComputableTidilyInPolyTime.decide_eq' h1 h2)

@[fun_prop] theorem eqU_pt' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => decide (f a + 1 = g a)) input encBool :=
  eqU_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem linkR_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × ℕ × ℕ => linkR k p.1 p.2.1 p.2.2)
    (encPair encX (encPair encUnary encUnary)) encRat := by
  unfold linkR; fun_prop


@[fun_prop] theorem wR_pt' {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => wR (f a) (g a)) input encRat :=
  wR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

@[fun_prop] theorem linkR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => linkR k (f a) (g a) (h a)) input encRat :=
  (linkR_pt k).comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

@[fun_prop] theorem anyConst' {γ ι : Type} {encIn : γ ↪ List Bool} (l : List ι) {f : γ → ι → Bool}
    (hf : ∀ i ∈ l, ComputableInPolyTime (fun x => f x i) encIn encBool) :
    ComputableInPolyTime (fun x => l.any (f x)) encIn encBool := by
  induction l with
  | nil => simpa using (const false : ComputableInPolyTime (fun _ : γ => false) encIn encBool)
  | cons a l ih =>
    simp only [List.any_cons]
    exact bool_or.comp (g := fun x => (f x a, l.any (f x)))
      ((hf a List.mem_cons_self).prod (ih fun b hb => hf b (List.mem_cons_of_mem _ hb)))

theorem linkedR_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × ℕ × ℕ => linkedR k p.1 p.2.1 p.2.2)
    (encPair encX (encPair encUnary encUnary)) encBool := by
  unfold linkedR; fun_prop

@[fun_prop] theorem linkedR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => linkedR k (f a) (g a) (h a)) input encBool :=
  (linkedR_pt k).comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem ipColR_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × ℕ × ℕ => ipColR k p.1 p.2.1 p.2.2)
    (encPair encX (encPair encUnary encUnary)) encRat := by
  unfold ipColR; fun_prop

@[fun_prop] theorem ipColR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => ipColR k (f a) (g a) (h a)) input encRat :=
  (ipColR_pt k).comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem G0R_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × ℕ × ℕ => G0R k p.1 p.2.1 p.2.2)
    (encPair encX (encPair encUnary encUnary)) encRat := by
  unfold G0R; fun_prop

@[fun_prop] theorem G0R_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => G0R k (f a) (g a) (h a)) input encRat :=
  (G0R_pt k).comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem slotR_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × ℕ × ℕ => slotR k p.1 p.2.1 p.2.2)
    (encPair encX (encPair encUnary encUnary)) encBool := by
  unfold slotR; fun_prop

@[fun_prop] theorem slotR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encX) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => slotR k (f a) (g a) (h a)) input encBool :=
  (slotR_pt k).comp (g := fun a => (f a, g a, h a)) (hf.prod (hg.prod hh))

abbrev encSl : List (ℕ × ℕ) ↪ List Bool := encList (encPair encUnary encUnary)

theorem slots_pt (k : ℕ) : ComputableInPolyTime (slots k) encX encSl := by
  unfold slots; fun_prop


@[fun_prop] theorem slots_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn}
    (hf : ComputableInPolyTime f input encX) : ComputableInPolyTime (fun a => slots k (f a)) input encSl :=
  (slots_pt k).comp hf

theorem beqProd_eq : (instBEqProd : BEq (ℕ × ℕ)) = instBEqOfDecidableEq := by
  have : ∀ a b : ℕ × ℕ, (instBEqProd.beq a b) = (instBEqOfDecidableEq.beq a b) := by
    intro a b
    rw [show (instBEqOfDecidableEq.beq a b) = decide (a = b) from rfl]
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    show (a1 == b1 && a2 == b2) = _
    simp [Prod.ext_iff]; rfl
  cases h1 : (instBEqProd : BEq (ℕ × ℕ)) with
  | mk f =>
    cases h2 : (instBEqOfDecidableEq : BEq (ℕ × ℕ)) with
    | mk g =>
      congr; funext a b; have := this a b; rw [h1, h2] at this; exact this

theorem yAtR_pt : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => yAtR p.1.1 p.1.2 p.2.1 p.2.2)
    (encPair (encPair encSl (encList encRat)) (encPair encUnary encUnary)) encRat := by
  unfold yAtR
  have hi : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => p.1.1.idxOf (p.2.1, p.2.2))
      (encPair (encPair encSl (encList encRat)) (encPair encUnary encUnary)) encUnary := by
    have h1 : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => p.1.1)
      (encPair (encPair encSl (encList encRat)) (encPair encUnary encUnary)) encSl := by fun_prop
    have h2 : ComputableInPolyTime (fun p : (List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => (p.2.1, p.2.2))
      (encPair (encPair encSl (encList encRat)) (encPair encUnary encUnary)) (encPair encUnary encUnary) := by
      fun_prop
    rw [beqProd_eq]
    exact .of_tidy (ComputableTidilyInPolyTime.idxOfWithInput h1.tidy h2.tidy)
  fun_prop

@[fun_prop] theorem yAtR_pt' {α : Type} {input : α ↪ List Bool} {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    {g h : α → ℕ} (hsl : ComputableInPolyTime sl input encSl) (hy : ComputableInPolyTime y input (encList encRat))
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => yAtR (sl a) (y a) (g a) (h a)) input encRat :=
  yAtR_pt.comp (g := fun a => ((sl a, y a), g a, h a)) ((hsl.prod hy).prod (hg.prod hh))

abbrev encG : RIn × List (ℕ × ℕ) × List ℚ ↪ List Bool := encPair encX (encPair encSl (encList encRat))

theorem gramR_pt (k : ℕ) : ComputableInPolyTime
    (fun p : (RIn × List (ℕ × ℕ) × List ℚ) × ℕ × ℕ => gramR k p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (encPair encG (encPair encUnary encUnary)) encRat := by
  unfold gramR deltaR; fun_prop

@[fun_prop] theorem gramR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {x : α → RIn}
    {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    {g h : α → ℕ} (hx : ComputableInPolyTime x input encX) (hsl : ComputableInPolyTime sl input encSl)
    (hy : ComputableInPolyTime y input (encList encRat))
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a => gramR k (x a) (sl a) (y a) (g a) (h a)) input encRat :=
  (gramR_pt k).comp (g := fun a => ((x a, sl a, y a), g a, h a)) ((hx.prod (hsl.prod hy)).prod (hg.prod hh))

theorem gramM_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × List (ℕ × ℕ) × List ℚ => gramM k p.1 p.2.1 p.2.2)
    encG encM := by
  unfold gramM mk; fun_prop

@[fun_prop] theorem gramM_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {x : α → RIn}
    {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    (hx : ComputableInPolyTime x input encX) (hsl : ComputableInPolyTime sl input encSl)
    (hy : ComputableInPolyTime y input (encList encRat)) :
    ComputableInPolyTime (fun a => gramM k (x a) (sl a) (y a)) input encM :=
  (gramM_pt k).comp (g := fun a => (x a, sl a, y a)) (hx.prod (hsl.prod hy))

theorem cutVecR_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × List (ℕ × ℕ) × List ℚ => cutVecR k p.1 p.2.1 p.2.2)
    encG (encList encRat) := by
  unfold cutVecR
  refine mapWithInput (encA := encPair encUnary encUnary) (by fun_prop) ?_
  fun_prop

@[fun_prop] theorem cutVecR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {x : α → RIn}
    {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    (hx : ComputableInPolyTime x input encX) (hsl : ComputableInPolyTime sl input encSl)
    (hy : ComputableInPolyTime y input (encList encRat)) :
    ComputableInPolyTime (fun a => cutVecR k (x a) (sl a) (y a)) input (encList encRat) :=
  (cutVecR_pt k).comp (g := fun a => (x a, sl a, y a)) (hx.prod (hsl.prod hy))

theorem objVecR_pt : ComputableInPolyTime (fun p : RIn × List (ℕ × ℕ) => objVecR p.1 p.2)
    (encPair encX encSl) (encList encRat) := by
  unfold objVecR; fun_prop

@[fun_prop] theorem objVecR_pt' {α : Type} {input : α ↪ List Bool} {x : α → RIn}
    {sl : α → List (ℕ × ℕ)} (hx : ComputableInPolyTime x input encX) (hsl : ComputableInPolyTime sl input encSl) :
    ComputableInPolyTime (fun a => objVecR (x a) (sl a)) input (encList encRat) :=
  objVecR_pt.comp (g := fun a => (x a, sl a)) (hx.prod hsl)

theorem objQR_pt (k : ℕ) : ComputableInPolyTime (fun p : RIn × List (ℕ × ℕ) × List ℚ => objQR k p.1 p.2.1 p.2.2)
    encG encRat := by
  unfold objQR; fun_prop

@[fun_prop] theorem objQR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {x : α → RIn}
    {sl : α → List (ℕ × ℕ)} {y : α → List ℚ}
    (hx : ComputableInPolyTime x input encX) (hsl : ComputableInPolyTime sl input encSl)
    (hy : ComputableInPolyTime y input (encList encRat)) :
    ComputableInPolyTime (fun a => objQR k (x a) (sl a) (y a)) input encRat :=
  (objQR_pt k).comp (g := fun a => (x a, sl a, y a)) (hx.prod (hsl.prod hy))


theorem dR_pt (k : ℕ) : ComputableInPolyTime (dR k) encX encUnary := by unfold dR; fun_prop

@[fun_prop] theorem dR_pt' (k : ℕ) {α : Type} {input : α ↪ List Bool} {f : α → RIn}
    (hf : ComputableInPolyTime f input encX) : ComputableInPolyTime (fun a => dR k (f a)) input encUnary :=
  (dR_pt k).comp hf

@[fun_prop] theorem unaryCast_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f input encUnary) : ComputableInPolyTime (fun a => (f a : ℚ)) input encRat :=
  rat_natCast' ((ComputableInPolyTime.of_tidy ComputableTidilyInPolyTime.unary_to_binary).comp hf)

theorem volR_pt (k : ℕ) : ComputableInPolyTime (volR k) encX encRat := by unfold volR; fun_prop

theorem natCeil_pt : ComputableInPolyTime (fun q : ℚ => ⌈q⌉₊) encRat encNat := by
  have h : ComputableInPolyTime (fun q : ℚ => (-⌊-q⌋).toNat) encRat encNat :=
    intBin_toNat.comp (.of_tidy (ComputableTidilyInPolyTime.intBin_neg.comp (rat_floor' (rat_neg' id')).tidy))
  refine h.of_enc_eq fun q => ?_
  rw [Int.floor_neg, neg_neg, Int.ceil_toNat]

theorem logv_pt (k : ℕ) : ComputableInPolyTime (fun x => Nat.log 2 ⌈volR k x⌉₊) encX encUnary :=
  binary_log_two.comp (natCeil_pt.comp (volR_pt k))

theorem itersR_pt (k : ℕ) : ComputableInPolyTime (itersR k) encX encUnary := by
  have := logv_pt k
  unfold itersR; fun_prop

theorem precR_pt (k : ℕ) : ComputableInPolyTime (precR k) encX encUnary := by
  have := itersR_pt k
  unfold precR; fun_prop

theorem bndR_pt (k : ℕ) : ComputableInPolyTime (bndR k) encX encUnary := by
  have := precR_pt k
  unfold bndR; fun_prop

abbrev encRS : RState ↪ List Bool := encPair (encList encRat) (encPair encM (encList encRat))

theorem initR_pt (k : ℕ) : ComputableInPolyTime (initR k) encX encRS := by
  unfold initR mk mkV; fun_prop


@[fun_prop] theorem psdRaw_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → RawMat}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encM) :
    ComputableInPolyTime (fun a => psdRaw (f a) (g a)) input (encOption (encList encRat)) :=
  SPT.psdRaw_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

@[fun_prop] theorem cutR_pt' {α : Type} {input : α ↪ List Bool} {p d : α → ℕ} {c a : α → List ℚ}
    {Q : α → RawMat}
    (hp : ComputableInPolyTime p input encUnary) (hd : ComputableInPolyTime d input encUnary)
    (hc : ComputableInPolyTime c input (encList encRat)) (hQ : ComputableInPolyTime Q input encM)
    (ha : ComputableInPolyTime a input (encList encRat)) :
    ComputableInPolyTime (fun x => cutR (p x) (d x) (c x) (Q x) (a x)) input
      (encPair (encList encRat) encM) :=
  cutR_pt.comp (g := fun x => ((p x, d x), c x, Q x, a x)) ((hp.prod hd).prod (hc.prod (hQ.prod ha)))

abbrev encP : RIn × List (ℕ × ℕ) × ℕ × ℕ ↪ List Bool :=
  encPair encX (encPair encSl (encPair encUnary encUnary))

theorem stepR_pt (k : ℕ) : ComputableInPolyTime
    (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => stepR k q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (encPair encP encRS) encRS := by
  have hg : ComputableInPolyTime
      (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => psdRaw q.1.2.2.1 (gramM k q.1.1 q.1.2.1 q.2.1))
      (encPair encP encRS) (encOption (encList encRat)) := by fun_prop
  have hd : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => q.1.2.1.length)
    (encPair encP encRS) encUnary := (length_list _).comp (by fun_prop)
  have hp : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => q.1.2.2.2)
    (encPair encP encRS) encUnary := by fun_prop
  have hc0 : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => q.2.1)
    (encPair encP encRS) (encList encRat) := by fun_prop
  have hQ : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => q.2.2.1)
    (encPair encP encRS) encM := by fun_prop
  have hA : ComputableInPolyTime
      (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => cutR q.1.2.2.2 q.1.2.1.length q.2.1 q.2.2.1
        (cutVecR k q.1.1 q.1.2.1 ((psdRaw q.1.2.2.1 (gramM k q.1.1 q.1.2.1 q.2.1)).getD [])))
      (encPair encP encRS) (encPair (encList encRat) encM) := by
    have hv := optionGetDWithInput hg (const (encIn := encPair encP encRS) ([] : List ℚ))
    have hc : ComputableInPolyTime
      (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => cutVecR k q.1.1 q.1.2.1 ((psdRaw q.1.2.2.1 (gramM k q.1.1 q.1.2.1 q.2.1)).getD []))
      (encPair encP encRS) (encList encRat) := cutVecR_pt' k (by fun_prop) (by fun_prop) hv
    exact cutR_pt' hp hd hc0 hQ hc
  have hB : ComputableInPolyTime
      (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => cutR q.1.2.2.2 q.1.2.1.length q.2.1 q.2.2.1
        (objVecR q.1.1 q.1.2.1))
      (encPair encP encRS) (encPair (encList encRat) encM) :=
    cutR_pt' hp hd hc0 hQ (by fun_prop)
  have hpost : ComputableInPolyTime (fun r : ℕ × (List ℚ × RawMat) × List ℚ =>
      ((r.2.1.1.map (clip r.1), r.2.1.2.map (List.map (clip r.1)), r.2.2) : RState))
      (encPair encUnary (encPair (encPair (encList encRat) encM) (encList encRat))) encRS := by fun_prop
  have hb : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => q.1.2.2.1)
      (encPair encP encRS) encUnary := by fun_prop
  have hc2 : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState => q.2.2.2)
      (encPair encP encRS) (encList encRat) := by fun_prop
  have hbest : ComputableInPolyTime (fun q : (RIn × List (ℕ × ℕ) × ℕ × ℕ) × RState =>
      if decide (objQR k q.1.1 q.1.2.1 q.2.2.2 < objQR k q.1.1 q.1.2.1 q.2.1) = true then q.2.1 else q.2.2.2)
      (encPair encP encRS) (encList encRat) := by fun_prop
  have hA' := hpost.comp (hb.prod (hA.prod hc2))
  have hB' := hpost.comp (hb.prod (hB.prod hbest))
  have h := ite' (optionIsSome hg) hA' hB'
  refine h.of_enc_eq fun q => ?_
  simp only [stepR, Function.comp_apply, decide_eq_true_eq]



/-! ### The main loop -/

def BL (d E : ℕ) (l : List ℚ) : Prop := l.length ≤ d ∧ ∀ q ∈ l, (encRat q).length ≤ E
def BM (d E : ℕ) (M : RawMat) : Prop := M.length ≤ d ∧ ∀ r ∈ M, BL d E r

theorem BL_len {d E : ℕ} {l : List ℚ} (h : BL d E l) : (encList encRat l).length ≤ d * (2 * E + 1) :=
  (length_encList_le _ _ h.2).trans (Nat.mul_le_mul_right _ h.1)

theorem BM_len {d E : ℕ} {M : RawMat} (h : BM d E M) :
    (encM M).length ≤ d * (2 * (d * (2 * E + 1)) + 1) :=
  (length_encList_le _ _ (fun r hr => BL_len (h.2 r hr))).trans (Nat.mul_le_mul_right _ h.1)

def ER (k : ℕ) (x : RIn) : ℕ :=
  5 * bndR k x + 6 + (encRat (4 * (DR x : ℚ) ^ 2 * (dR k x : ℚ))).length

theorem ER_pt (k : ℕ) : ComputableInPolyTime (ER k) encX encUnary := by
  have h1 := bndR_pt k
  have h2 : ComputableInPolyTime (fun x => (encRat (4 * (DR x : ℚ) ^ 2 * (dR k x : ℚ))).length) encX encUnary :=
    (encoding_length encRat).comp (by fun_prop)
  unfold ER; fun_prop

def RInv (k : ℕ) (x : RIn) (st : RState) : Prop :=
  BL (dR k x) (ER k x) st.1 ∧ BM (dR k x) (ER k x) st.2.1 ∧ BL (dR k x) (ER k x) st.2.2

theorem clip_le (k : ℕ) (x : RIn) (q : ℚ) : (encRat (clip (bndR k x) q)).length ≤ ER k x := by
  have := small_len (small_clip (bndR k x) q); unfold ER; omega

theorem RInv_init (k : ℕ) (x : RIn) : RInv k x (initR k x) := by
  have h0 : (encRat 0).length ≤ ER k x := by
    have := small_len (small_zero (bndR k x)); unfold ER; omega
  have hz : BL (dR k x) (ER k x) (mkV (dR k x) fun _ => 0) :=
    ⟨by simp [mkV], fun q hq => by simp only [mkV, List.mem_map] at hq; obtain ⟨_, _, rfl⟩ := hq; exact h0⟩
  unfold RInv initR
  refine ⟨hz, ⟨by simp [mk], fun r hr => ?_⟩, hz⟩
  simp only [mk, List.mem_map] at hr
  obtain ⟨i, _, rfl⟩ := hr
  refine ⟨by simp, fun q hq => ?_⟩
  simp only [List.mem_map] at hq
  obtain ⟨j, _, rfl⟩ := hq
  split_ifs
  · unfold ER; omega
  · exact h0

theorem cutR_fst {p d : ℕ} {c : List ℚ} {Q : RawMat} {a : List ℚ} (hc : c.length ≤ d) :
    (cutR p d c Q a).1.length ≤ d := by
  unfold cutR; split_ifs
  · exact hc
  · simp [mkV]

theorem cutR_snd {p d : ℕ} {c : List ℚ} {Q : RawMat} {a : List ℚ}
    (hQ : Q.length ≤ d ∧ ∀ r ∈ Q, r.length ≤ d) :
    (cutR p d c Q a).2.length ≤ d ∧ ∀ r ∈ (cutR p d c Q a).2, r.length ≤ d := by
  unfold cutR; split_ifs
  · exact hQ
  · refine ⟨by simp [mk], fun r hr => ?_⟩
    simp only [mk, List.mem_map] at hr
    obtain ⟨i, _, rfl⟩ := hr
    simp

theorem post_inv (k : ℕ) (x : RIn) (st : RState) (h : RInv k x st) (a : List ℚ) :
    BL (dR k x) (ER k x) ((cutR (precR k x) (slots k x).length st.1 st.2.1 a).1.map (clip (bndR k x))) ∧
    BM (dR k x) (ER k x) ((cutR (precR k x) (slots k x).length st.1 st.2.1 a).2.map
      (List.map (clip (bndR k x)))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs := cutR_snd (p := precR k x) (c := st.1) (a := a)
    (d := (slots k x).length) ⟨h2.1, fun r hr => (h2.2 r hr).1⟩
  refine ⟨⟨by rw [List.length_map]; exact cutR_fst h1.1, fun q hq => ?_⟩,
    ⟨by rw [List.length_map]; exact hs.1, fun r hr => ?_⟩⟩
  · simp only [List.mem_map] at hq
    obtain ⟨q, _, rfl⟩ := hq
    exact clip_le k x q
  · simp only [List.mem_map] at hr
    obtain ⟨r, hr, rfl⟩ := hr
    refine ⟨by rw [List.length_map]; exact hs.2 r hr, fun q hq => ?_⟩
    simp only [List.mem_map] at hq
    obtain ⟨q, _, rfl⟩ := hq
    exact clip_le k x q

theorem RInv_step (k : ℕ) (x : RIn) (st : RState) (h : RInv k x st) :
    RInv k x (stepR k x (slots k x) (bndR k x) (precR k x) st) := by
  unfold stepR
  split_ifs
  · have := post_inv k x st h (cutVecR k x (slots k x) ((psdRaw (bndR k x) (gramM k x (slots k x) st.1)).getD []))
    exact ⟨this.1, this.2, h.2.2⟩
  · have := post_inv k x st h (objVecR x (slots k x))
    exact ⟨this.1, this.2, h.1⟩
  · have := post_inv k x st h (objVecR x (slots k x))
    exact ⟨this.1, this.2, h.2.2⟩

def SR (k : ℕ) (x : RIn) : ℕ :=
  2 * (dR k x * (2 * ER k x + 1)) + 1 +
    (2 * (dR k x * (2 * (dR k x * (2 * ER k x + 1)) + 1)) + 1 + dR k x * (2 * ER k x + 1))

theorem RInv_size (k : ℕ) (x : RIn) (st : RState) (h : RInv k x st) : (encRS st).length ≤ SR k x := by
  have h1 := BL_len h.1
  have h2 := BM_len h.2.1
  have h3 := BL_len h.2.2
  simp only [encRS, length_encPair, SR]
  omega

theorem SR_pb (k : ℕ) : PolyBounded (fun x => (encX x).length) (SR k) := by
  have h1 := ER_pt k
  have h : ComputableInPolyTime (SR k) encX encUnary := by
    have h2 : ComputableInPolyTime (fun x => ER k x) encX encUnary := h1
    unfold SR; fun_prop
  exact h.polyBounded

theorem par_pt (k : ℕ) : ComputableInPolyTime (fun x : RIn => (x, slots k x, bndR k x, precR k x)) encX encP :=
  id'.prod ((slots_pt k).prod ((bndR_pt k).prod (precR_pt k)))

theorem iterR_pt (k : ℕ) : ComputableInPolyTime
    (fun x => (stepR k x (slots k x) (bndR k x) (precR k x))^[itersR k x] (initR k x)) encX encRS :=
  (iterateWith_spec (par := fun x : RIn => (x, slots k x, bndR k x, precR k x))
    (step := fun q st => stepR k q.1 q.2.1 q.2.2.1 q.2.2.2 st)
    (par_pt k) (itersR_pt k) (initR_pt k) (stepR_pt k)
    (fun x _ st => RInv k x st) (fun x => RInv_init k x) (fun x _ st _ h => RInv_step k x st h)
    (SR_pb k) (fun x _ st _ h => RInv_size k x st h)).1

end SPT.PT

namespace SPT

theorem fR_pt (k : ℕ) : ComputableInPolyTime (fR k) (encPair encRawInst Encoding.encRat) encRawMat := by
  have h : ComputableInPolyTime (fun x : RIn => gramM k x (slots k x)
      ((stepR k x (slots k x) (bndR k x) (precR k x))^[itersR k x] (initR k x)).2.2) PT.encX PT.encM :=
    PT.gramM_pt' k id' (PT.slots_pt k) ((snd _ _).comp ((snd _ _).comp (PT.iterR_pt k)))
  exact h

end SPT

end

-- ===== Solutions/Sol_g0m_Mach.lean =====
section

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT.G0M

def G0raw (k : ℕ) (x : RIn) : RawMat := mk (DR x) (G0R k x)

theorem G0raw_pt (k : ℕ) : ComputableInPolyTime (G0raw k) (encPair encRawInst Encoding.encRat)
    encRawMat := by
  unfold G0raw mk encRawMat
  have hD : ComputableInPolyTime (fun x : RIn => DR x) PT.encX encUnary := PT.DR_pt
  have hrow : ComputableInPolyTime (fun p : RIn × ℕ => (List.range (DR p.1)).map fun j => G0R k p.1 p.2 j)
      (encPair PT.encX encUnary) (encList Encoding.encRat) := by
    fun_prop
  exact ComputableInPolyTime.mapWithInput (by fun_prop) (hrow)

theorem G0raw_eq {k : ℕ} (C : ConjInstance k) (τ : ℚ) : G0raw k (rawConj C, τ) = rawGram (G0mat C) := by
  obtain ⟨es, h⟩ := exists_enum C τ
  have h1 := gramM_eq C τ es h (fun _ => 0)
  have hz : gramOf C (fun _ : Slot C => (0 : ℚ)) = G0mat C := by
    ext i j
    simp only [gramOf]
    rcases i with a | c <;> rcases j with b | c' <;> simp [delta, yAt]
  rw [hz] at h1
  rw [← h1]
  unfold G0raw gramM gramR
  congr 1; funext i j
  have : deltaR k (rawConj C, τ) (slots k (rawConj C, τ)) (es.map fun _ => 0) i j = 0 := by
    have hy : ∀ (n a b : ℕ), yAtR (slots k (rawConj C, τ)) (List.replicate n (0:ℚ)) a b = 0 := by
      intro n a b; unfold yAtR
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    unfold deltaR; simp [hy]
  rw [this, add_zero]

end SPT.G0M

open STOC2027BoolCSP.Approximation.E32 SPT.G0M in
theorem solution (k : ℕ) (hk : 5 ≤ k) :
    ∃ (Mach : CoinMachine) (P : Polynomial ℕ), ∀ C : ConjInstance k,
      Mach.HaltsWithin C.code [] (P.eval (1 + C.code.length)) (gramCode (G0mat C)) := by
  have hF : ComputableInPolyTime (fun w => encM (G0raw k (parseConj k w)))
      (Function.Embedding.refl _) (Function.Embedding.refl _) :=
    encM_pt.comp ((G0raw_pt k).comp (ComputableInPolyTime.of_tidy (parseConj_pt k)))
  obtain ⟨M, p, hM⟩ := det_machine_of_polytime _ hF
  refine ⟨M, p, fun C => ?_⟩
  have h := hM C.code
  have hp : parseConj k C.code = (rawConj C, (Codec.readRat []).1) := by
    simpa using parseConj_gen C []
  rw [hp, G0raw_eq, encM_rawGram] at h
  exact haltsWithin_mono h (eval_mono p (by omega))

end
