-- Prove2me | solution 1 for FuzzyExtractors.ImprovedJSFull.sketch_tape
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T02:32:31.105219+00:00
-- url     : https://prove2.me/submissions/524f2223-82fb-4ba9-b4b0-df58171813cf

import Mathlib
import Definitions.hex_20.hex_7e.Def_FuzzyExtractors_ImprovedJSFull_Refinement
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Theorems.hex_f9.hex_cd.Thm_FuzzyExtractors_ImprovedJSFull_multitape_transfer

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace FuzzyBits
open FuzzyExtractors.ImprovedJSFull FuzzyExtractors.ImprovedJS
open Turing.MultiTapeTM
open ComputableTidilyInPolyTime

abbrev D := ℕ × ℕ × ℕ × Bits
abbrev encD := encPair encNat (encPair encUnary (encPair encUnary encBits))
abbrev B := List Bits
abbrev encB := encList encBits
variable {γ : Type} {E : γ ↪ List Bool}


def chunk (w : ℕ) (x : Bits) (i : ℕ) := (x.drop (i*w)).take w

def digit (w : ℕ) (x : Bits) (i : ℕ) := ofBits (chunk w x i)

def write (k w : ℕ) (f : ℕ → ℕ) := (List.range k).flatMap fun i => fixedBits w (f i)

def mulStep (d : D) (y r : Bits) (b : ℕ) : Bits :=
  let p := d.1
  let k := d.2.1
  let w := d.2.2.1
  let a := d.2.2.2
  write k w fun i =>
    ((if i = 0 then 0 else digit w r (i-1)) + b * digit w y i +
      (p - digit w r (k-1)) * digit w a i) % p

def mul (d : D) (x y : Bits) : Bits :=
  ((List.range d.2.1).map (digit d.2.2.1 x)).reverse.foldl
    (mulStep d y) (write d.2.1 d.2.2.1 (fun _ => 0))

def sub (d : D) (x y : Bits) : Bits :=
  write d.2.1 d.2.2.1 fun i =>
    (digit d.2.2.1 x i + (d.1 - digit d.2.2.1 y i)) % d.1

lemma fixed_eq (w x : ℕ) : fixedBits w x = (List.range w).map x.testBit := by
  apply List.ext_getElem <;> simp [fixedBits]

@[fun_prop] lemma pt_fixed {w x : γ → ℕ}
    (hw : ComputableTidilyInPolyTime w E encUnary) (hx : ComputableTidilyInPolyTime x E encNat) :
    ComputableTidilyInPolyTime (fun a => fixedBits (w a) (x a)) E encBits := by
  simp only [fixed_eq]
  apply listToBits.comp
  apply mapWithInput (encA := encUnary) (f := fun a i => (x a).testBit i) (list := fun a => List.range (w a))
  · exact ComputableTidilyInPolyTime.range.comp hw
  · exact binary_testBit (hx.comp (fst _ _)) (snd _ _)

@[fun_prop] lemma pt_digit {w i : γ → ℕ} {x : γ → Bits}
    (hw : ComputableTidilyInPolyTime w E encUnary) (hx : ComputableTidilyInPolyTime x E encBits)
    (hi : ComputableTidilyInPolyTime i E encUnary) :
    ComputableTidilyInPolyTime (fun a => digit (w a) (x a) (i a)) E encNat := by
  unfold digit chunk
  exact bitsToNat.comp (bitsTakeWithInput (bitsDropWithInput hx (show
    ComputableTidilyInPolyTime (fun a => i a * w a) E encUnary by fun_prop)) hw)

@[fun_prop] lemma pt_write {k w : γ → ℕ} {f : γ → ℕ → ℕ}
    (hk : ComputableTidilyInPolyTime k E encUnary)
    (hw : ComputableTidilyInPolyTime w E encUnary)
    (hf : ComputableTidilyInPolyTime (fun p : γ × ℕ => f p.1 p.2) (encPair E encUnary) encNat) :
    ComputableTidilyInPolyTime (fun a => write (k a) (w a) (f a)) E encBits := by
  apply flatMapToBitsWithInput (enc := encUnary)
    (f := fun a i => fixedBits (w a) (f a i)) (list := fun a => List.range (k a))
  · exact ComputableTidilyInPolyTime.range.comp hk
  · exact pt_fixed (hw.comp (fst _ _)) hf

lemma pt_mulStep :
    ComputableTidilyInPolyTime (fun a : ((D × Bits) × Bits) × ℕ =>
      mulStep a.1.1.1 a.1.1.2 a.1.2 a.2)
      (encPair (encPair (encPair encD encBits) encBits) encNat) encBits := by
  unfold mulStep
  fun_prop

lemma pt_sub :
    ComputableTidilyInPolyTime (fun a : (D × Bits) × Bits =>
      sub a.1.1 a.1.2 a.2) (encPair (encPair encD encBits) encBits) encBits := by
  unfold sub
  fun_prop

lemma write_len (k w : ℕ) (f : ℕ → ℕ) : (write k w f).length = k*w := by
  induction k with
  | zero => simp [write]
  | succ k ih =>
    unfold write at *
    simp [List.range_succ, Nat.succ_mul,fixedBits] at *

lemma mul_fold_len (d : D) (y : Bits) (l : List ℕ) :
    (l.foldl (mulStep d y) (write d.2.1 d.2.2.1 (fun _ => 0))).length = d.2.1*d.2.2.1 := by
  induction l using List.reverseRecOn with
  | nil => exact write_len _ _ _
  | append_singleton l i _ => simp [List.foldl_append,mulStep,write_len]

lemma pt_mul :
    ComputableTidilyInPolyTime (fun a : (D × Bits) × Bits =>
      mul a.1.1 a.1.2 a.2) (encPair (encPair encD encBits) encBits) encBits := by
  unfold mul
  apply foldlWith (γ := (D × Bits) × Bits) (encA := encNat) (encP := encPair encD encBits) (encL := encList encNat)
    (step := fun p r b => mulStep p.1 p.2 r b)
    (par := fun a => (a.1.1,a.2)) (B := fun a => a.1.1.2.1 * a.1.1.2.2.1)
  · fun_prop
  · fun_prop
  · fun_prop
  · exact pt_mulStep
  · apply ComputableTidilyInPolyTime.polyBounded; fun_prop
  · intro a i _
    exact (mul_fold_len _ _ _).le

@[fun_prop] lemma pt_mul' {d : γ → D} {x y : γ → Bits}
    (hd : ComputableTidilyInPolyTime d E encD)
    (hx : ComputableTidilyInPolyTime x E encBits)
    (hy : ComputableTidilyInPolyTime y E encBits) :
    ComputableTidilyInPolyTime (fun a => mul (d a) (x a) (y a)) E encBits :=
  pt_mul.comp ((hd.prod hx).prod hy)

@[fun_prop] lemma pt_sub' {d : γ → D} {x y : γ → Bits}
    (hd : ComputableTidilyInPolyTime d E encD)
    (hx : ComputableTidilyInPolyTime x E encBits)
    (hy : ComputableTidilyInPolyTime y E encBits) :
    ComputableTidilyInPolyTime (fun a => sub (d a) (x a) (y a)) E encBits :=
  pt_sub.comp ((hd.prod hx).prod hy)

def one (d : D) := write d.2.1 d.2.2.1 fun j => if j = 0 then 1 else 0
def start (d : D) (s : ℕ) : B :=
  one d :: List.replicate s (write d.2.1 d.2.2.1 (fun _ => 0))
def acc (d : D) (s : ℕ) (r : B) (x : Bits) : B :=
  one d :: (List.range s).map fun i =>
    sub d (r.getD (i+1) []) (mul d x (r.getD i []))

@[fun_prop] lemma pt_getD {r : γ → B} {i : γ → ℕ}
    (hr : ComputableTidilyInPolyTime r E encB)
    (hi : ComputableTidilyInPolyTime i E encUnary) :
    ComputableTidilyInPolyTime (fun a => (r a).getD (i a) []) E encBits :=
  (listGetD (encA := encBits) (encL := encB) []).comp (hr.prod hi)

lemma pt_acc :
    ComputableTidilyInPolyTime (fun a : ((D × ℕ) × B) × Bits =>
      acc a.1.1.1 a.1.1.2 a.1.2 a.2)
      (encPair (encPair (encPair encD encUnary) encB) encBits) encB := by
  unfold acc one
  fun_prop

def coefs (d : D) (s : ℕ) (xs : B) := xs.foldl (acc d s) (start d s)

lemma coefs_len (d : D) (s : ℕ) (xs : B) :
    (coefs d s xs).length = s+1 ∧ ∀ x ∈ coefs d s xs, x.length = d.2.1 * d.2.2.1 := by
  induction xs using List.reverseRecOn with
  | nil =>
    simp [coefs,start,one,write_len]
  | append_singleton xs x _ =>
    simp [coefs,List.foldl_append,acc,one,sub,write_len]

lemma pt_coefs :
    ComputableTidilyInPolyTime (fun a : (D × ℕ) × B => coefs a.1.1 a.1.2 a.2)
      (encPair (encPair encD encUnary) encB) encB := by
  unfold coefs
  apply foldlWith (γ := (D × ℕ) × B) (encA := encBits) (encP := encPair encD encUnary)
    (encL := encB) (step := fun p r b => acc p.1 p.2 r b) (par := Prod.fst)
    (B := fun a => (a.1.2+1)*(2*(a.1.1.2.1*a.1.1.2.2.1)+1))
  · fun_prop
  · fun_prop
  · unfold start one; fun_prop
  · exact pt_acc
  · apply ComputableTidilyInPolyTime.polyBounded; fun_prop
  · intro a i _
    have h := coefs_len a.1.1 a.1.2 (a.2.take i)
    rw [← h.1]
    exact length_encList_le encBits _ (fun x hx => (h.2 x hx).le)

@[fun_prop] lemma pt_coefs' {d : γ → D} {s : γ → ℕ} {xs : γ → B}
    (hd : ComputableTidilyInPolyTime d E encD)
    (hs : ComputableTidilyInPolyTime s E encUnary)
    (hx : ComputableTidilyInPolyTime xs E encB) :
    ComputableTidilyInPolyTime (fun a => coefs (d a) (s a) (xs a)) E encB :=
  pt_coefs.comp ((hd.prod hs).prod hx)

def param (x : Bits) := ((x.drop (x.idxOf false + 1)).take (x.idxOf false))
def next (x : Bits) := x.drop (x.idxOf false + 1 + x.idxOf false)
def val (x : Bits) := ofBits (param x)
def limitVal (x : Bits) (c : ℕ) := min c (val x)
def width (p : ℕ) := (p - 1).size
def parseD (x : Bits) : D :=
  (val x,limitVal (next x) x.length,width (val x),param (next (next x)))
def chunks (s w : ℕ) (x : Bits) := (List.range s).map (chunk w x)

def sketchBits (x : Bits) :=
  let d := parseD (param x)
  let s := limitVal (next x) x.length
  let t := limitVal (next (next x)) x.length
  let xs := chunks s (d.2.1*d.2.2.1) (param (next (next (next x))))
  (((coefs d s xs).tail).take t).flatten

@[fun_prop] lemma pt_idx {x : γ → Bits}
    (hx : ComputableTidilyInPolyTime x E encBits) :
    ComputableTidilyInPolyTime (fun a => (x a).idxOf false) E encUnary :=
  idxOfWithInput (bitsToList.comp hx) (const _)
@[fun_prop] lemma pt_param {x : γ → Bits}
    (hx : ComputableTidilyInPolyTime x E encBits) :
    ComputableTidilyInPolyTime (fun a => param (x a)) E encBits := by
  unfold param; fun_prop
@[fun_prop] lemma pt_next {x : γ → Bits}
    (hx : ComputableTidilyInPolyTime x E encBits) :
    ComputableTidilyInPolyTime (fun a => next (x a)) E encBits := by
  unfold next; fun_prop
@[fun_prop] lemma pt_val {x : γ → Bits}
    (hx : ComputableTidilyInPolyTime x E encBits) :
    ComputableTidilyInPolyTime (fun a => val (x a)) E encNat :=
  bitsToNat.comp (pt_param hx)
@[fun_prop] lemma pt_limitVal {x : γ → Bits} {c : γ → ℕ}
    (hx : ComputableTidilyInPolyTime x E encBits)
    (hc : ComputableTidilyInPolyTime c E encUnary) :
    ComputableTidilyInPolyTime (fun a => limitVal (x a) (c a)) E encUnary :=
  (ComputableInPolyTime.binary_min_unary' (.of_tidy hc) (.of_tidy (pt_val hx))).tidy
@[fun_prop] lemma pt_width {p : γ → ℕ}
    (hp : ComputableTidilyInPolyTime p E encNat) :
    ComputableTidilyInPolyTime (fun a => width (p a)) E encUnary :=
  ComputableInPolyTime.binary_size.tidy.comp (binary_sub' hp (const 1))
@[fun_prop] lemma pt_parseD {x : γ → Bits}
    (hx : ComputableTidilyInPolyTime x E encBits) :
    ComputableTidilyInPolyTime (fun a => parseD (x a)) E encD := by
  exact (pt_val hx).prod ((pt_limitVal (pt_next hx) (length_bits.comp hx)).prod
    ((pt_width (pt_val hx)).prod (pt_param (pt_next (pt_next hx)))))
@[fun_prop] lemma pt_chunks {s w : γ → ℕ} {x : γ → Bits}
    (hs : ComputableTidilyInPolyTime s E encUnary)
    (hw : ComputableTidilyInPolyTime w E encUnary)
    (hx : ComputableTidilyInPolyTime x E encBits) :
    ComputableTidilyInPolyTime (fun a => chunks (s a) (w a) (x a)) E encB := by
  apply mapWithInput (encA := encUnary) (f := fun a i => chunk (w a) (x a) i)
    (list := fun a => List.range (s a)) (ComputableTidilyInPolyTime.range.comp hs)
  unfold chunk; fun_prop

lemma pt_sketchBits : ComputableInPolyTime sketchBits encBits encBits := by
  apply ComputableInPolyTime.of_tidy
  have hx : ComputableTidilyInPolyTime (fun x : Bits => x) encBits encBits := id'
  have hd := pt_parseD (pt_param hx)
  have hs := pt_limitVal (pt_next hx) length_bits
  have ht := pt_limitVal (pt_next (pt_next hx)) length_bits
  have hw : ComputableTidilyInPolyTime (fun x => (parseD (param x)).2.1 * (parseD (param x)).2.2.1) encBits encUnary := unary_mul.comp (hd.snd'.fst'.prod hd.snd'.snd'.fst')
  have hxs := pt_chunks hs hw (pt_param (pt_next (pt_next (pt_next hx))))
  exact bitsFlatten (listTakeWithInput ((listTail encBits).comp (pt_coefs' hd hs hxs)) ht)

lemma decode (w x : ℕ) (h : x < 2^w) : ofBits (fixedBits w x) = x := by
  have hp (l : Bits) (i : ℕ) : (ofBits l).testBit i = l.getI i := by
    induction l generalizing i with
    | nil =>
      change Nat.testBit 0 i = false
      simp
    | cons b l ih =>
      change (Nat.bit b (ofBits l)).testBit i = _
      cases i with
      | zero => rw [Nat.testBit_bit_zero]; rfl
      | succ i => rw [Nat.testBit_bit_succ,ih,List.getI_cons_succ]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [hp]
  by_cases hi : i < w
  · rw [List.getI_eq_getElem _ (by simp [fixedBits,hi])]
    simp [fixedBits]
  · rw [List.getI_eq_default _ (by simp [fixedBits]; omega),
      Nat.testBit_eq_false_of_lt (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    rfl

lemma dec_nat (x : ℕ) : ofBits (natBits x) = x :=
  decode _ _ (Nat.le_pow_clog (by decide : 1 < 2) (x+1))

lemma width_eq (p : ℕ) (hp : 1 < p) : width p = Nat.clog 2 p := by
  unfold width
  apply le_antisymm
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by decide : 1 < 2) p
    omega
  · exact Nat.clog_le_of_le_pow (by have := Nat.lt_size_self (p-1); omega)

lemma head_idx (n : ℕ) (xs : Bits) :
    (List.replicate n true ++ false :: xs).idxOf false = n := by
  induction n <;> simp [List.replicate_succ, *]

lemma param_pack (a : Bits) (l : List Bits) : param (pack (a :: l)) = a := by
  simp only [param,pack,List.flatMap_cons,List.append_assoc,List.cons_append,head_idx]
  rw [← List.drop_drop, List.drop_append_of_le_length (by simp)]
  simp

lemma next_pack (a : Bits) (l : List Bits) : next (pack (a :: l)) = pack l := by
  simp only [next,pack,List.flatMap_cons,List.append_assoc,List.cons_append,head_idx]
  rw [← List.drop_drop,← List.drop_drop,List.drop_append_of_le_length (by simp)]
  simp

lemma chunk_flat {α : Type} (f : α → Bits) (l : List α) (w : ℕ)
    (hw : ∀ x, (f x).length = w) (i : ℕ) (hi : i < l.length) :
    chunk w (l.flatMap f) i = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [chunk,zero_mul,List.drop_zero,List.flatMap_cons,List.getElem_cons_zero]
      simp [hw]
    | succ i =>
      simp only [chunk,List.flatMap_cons,Nat.succ_mul,Nat.add_comm (i*w),List.getElem_cons_succ]
      rw [← List.drop_drop]
      rw [show (f a ++ l.flatMap f).drop w = l.flatMap f by simp [hw]]
      exact ih i (by simpa using hi)

lemma chunks_flat {α : Type} (f : α → Bits) (l : List α) (w : ℕ)
    (hw : ∀ x, (f x).length = w) :
    chunks l.length w (l.flatMap f) = l.map f := by
  apply List.ext_getElem
  · simp [chunks]
  · intro i hi hj
    simp only [chunks,List.getElem_map,List.getElem_range]
    exact chunk_flat _ _ _ hw i (by simpa using hj)

variable {F : Type} [Field F] [Fintype F] (P : Presentation F)

def spec : D :=
  (P.p,P.k,P.digitWidth,
    (List.ofFn P.coefficients).flatMap fun j => fixedBits P.digitWidth j.val)

lemma digit_decode {n : ℕ} (f : Fin n → Fin P.p) (i : ℕ) (hi : i < n) :
    digit P.digitWidth ((List.ofFn f).flatMap fun j => fixedBits P.digitWidth j.val) i =
      (f ⟨i,hi⟩).val := by
  rw [digit,chunk_flat _ _ _ (by simp [fixedBits]) _ (by simpa using hi),List.getElem_ofFn]
  exact decode _ _ ((f ⟨i,hi⟩).isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) _))

lemma digit_elem (x : F) (i : ℕ) (hi : i < P.k) :
    digit P.digitWidth (P.encodeElement x) i = (P.coordinates x ⟨i,hi⟩).val :=
  digit_decode P _ i hi

lemma modP (x : ℕ) : ((x % P.p : ℕ) : F) = x := by
  let : Fact P.p.Prime := ⟨P.prime⟩
  have h := ZMod.natCast_zmod_val (x : ZMod P.p)
  rw [ZMod.val_natCast] at h
  simpa only [map_natCast] using congrArg P.scalar h

lemma charP : (P.p : F) = 0 := by
  simpa using (modP P P.p).symm

lemma write_ok (f : ℕ → ℕ) (x : F)
    (hb : ∀ i < P.k, f i < P.p)
    (hx : ∑ i : Fin P.k, (f i.val : F) * P.generator^i.val = x) :
    write P.k P.digitWidth f = P.encodeElement x := by
  let a : Fin P.k → Fin P.p := fun i => ⟨f i.val,hb _ i.isLt⟩
  have ha := P.reconstruct (P.coordinates.symm a)
  rw [Equiv.apply_symm_apply] at ha
  simp only [map_natCast] at ha
  have he : P.coordinates.symm a = x := ha.trans hx
  rw [← he,Presentation.encodeElement,Equiv.apply_symm_apply]
  unfold write
  rw [List.ofFn_eq_map,List.flatMap_map]
  change _ = (List.finRange P.k).flatMap
    ((fun i : ℕ => fixedBits P.digitWidth (f i)) ∘ Fin.val)
  have h : (List.finRange P.k).map Fin.val = List.range P.k := by
    apply List.ext_getElem <;> simp
  rw [← h,List.flatMap_map]; rfl

lemma eval_coords (x : F) :
    (∑ i : Fin P.k, (digit P.digitWidth (P.encodeElement x) i.val : F) *
      P.generator ^ i.val) = x := by
  simpa only [digit_elem P x _ (Fin.isLt _), map_natCast] using (P.reconstruct x).symm

lemma sub_ok (x y : F) : sub (spec P) (P.encodeElement x) (P.encodeElement y) =
    P.encodeElement (x-y) := by
  unfold sub spec
  apply write_ok
  · intro i _
    exact Nat.mod_lt _ P.prime.pos
  · conv_rhs => rw [← eval_coords P x, ← eval_coords P y, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [modP, Nat.cast_add,Nat.cast_sub (show digit P.digitWidth (P.encodeElement y) i.val ≤ P.p by
      rw [digit_elem P y _ i.isLt]; exact (P.coordinates y i).isLt.le),charP]
    ring

lemma eval_modulus :
    (∑ i : Fin P.k, (digit P.digitWidth (spec P).2.2.2 i.val : F) *
      P.generator ^ i.val) + P.generator ^ P.k = 0 := by
  have htop := P.monic.coeff_natDegree
  rw [P.degree,modulusPolynomial,Polynomial.finsetSum_coeff,Fin.sum_univ_castSucc] at htop
  have hz : ∀ i : Fin P.k, P.k ≠ i.val := fun i => i.isLt.ne'
  simp [hz] at htop
  have h := P.root
  rw [modulusPolynomial,Polynomial.eval₂_finsetSum, Fin.sum_univ_castSucc] at h
  simp only [Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X,
    Fin.val_last,Fin.val_castSucc,htop,map_one,one_mul] at h
  simp only [map_natCast] at h
  convert h using 2
  apply Finset.sum_congr rfl
  intro i _
  unfold spec
  dsimp only
  rw [digit_decode P _ i.val (by omega)]
  rfl

omit [Fintype F] in
lemma eval_shift {k : ℕ} (hk : 0 < k) (f : ℕ → F) (g : F) :
    (∑ i : Fin k, (if i.val = 0 then 0 else f (i.val - 1)) * g^i.val)
    + f (k-1) * g^k = g * ∑ i : Fin k, f i.val * g^i.val := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc (fun i : Fin (k+1) => f i.val * g^i.val)]
    simp only [Fin.val_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,if_true,zero_mul,
      Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,zero_add,mul_add,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · ring

lemma zero_ok :
    write P.k P.digitWidth (fun _ => 0) = P.encodeElement 0 :=
  write_ok P _ _ (fun _ _ => P.prime.pos) (by simp)

lemma one_ok : one (spec P) = P.encodeElement 1 := by
  unfold one spec
  apply write_ok
  · intro i _
    split
    · exact P.prime.one_lt
    · exact P.prime.pos
  · let j : Fin P.k := ⟨0,P.positiveDegree⟩
    rw [Finset.sum_eq_single j]
    · simp [j]
    · intro i _ hi
      have hh : i.val ≠ 0 := fun he => hi (Fin.ext he)
      simp [hh]
    · simp

lemma mulStep_ok (x y : F) (b : ℕ) :
    mulStep (spec P) (P.encodeElement y) (P.encodeElement x) b =
      P.encodeElement (P.generator * x + b * y) := by
  unfold mulStep
  dsimp only [spec]
  apply write_ok
  · intro i _
    exact Nat.mod_lt _ P.prime.pos
  let f (i : ℕ) : F := digit P.digitWidth (P.encodeElement x) i
  have hs := eval_shift P.positiveDegree f P.generator
  rw [show (∑ i : Fin P.k, f i.val * P.generator^i.val) = x from eval_coords P x] at hs
  have htop : digit P.digitWidth (P.encodeElement x) (P.k-1) ≤ P.p := by
    rw [digit_elem P x _ (by have := P.positiveDegree; omega)]
    exact Fin.isLt _ |>.le
  simp only [modP,Nat.cast_add,Nat.cast_mul,Nat.cast_sub htop,charP,zero_sub,Nat.cast_ite,
    Nat.cast_zero,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [eval_coords P y]
  have hm := eval_modulus P
  dsimp only [spec] at hm
  rw [eq_neg_of_add_eq_zero_left hm]
  unfold f at hs
  linear_combination hs

lemma horner_ok (n : ℕ) (f : ℕ → ℕ) (y : F) :
    ((List.range n).map f).reverse.foldl (mulStep (spec P) (P.encodeElement y))
      (P.encodeElement 0) =
    P.encodeElement ((∑ i : Fin n, (f i.val : F) * P.generator^i.val) * y) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons,List.map_map,List.reverse_cons,List.foldl_append,
      ih,List.foldl_cons,List.foldl_nil,mulStep_ok,Fin.sum_univ_succ]
    simp only [Function.comp_apply,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ,
      ← mul_assoc,← Finset.sum_mul]
    congr 1
    ring

lemma mul_ok (x y : F) : mul (spec P) (P.encodeElement x) (P.encodeElement y) =
    P.encodeElement (x*y) := by
  unfold mul
  rw [show write (spec P).2.1 (spec P).2.2.1 (fun _ => 0) = P.encodeElement 0 from zero_ok P,
    horner_ok]
  change P.encodeElement ((∑ i : Fin P.k, (digit P.digitWidth (P.encodeElement x) i.val : F) *
    P.generator ^ i.val) * y) = _
  rw [eval_coords]

open Polynomial
variable [DecidableEq F]

noncomputable def coeff (l : List F) (i : ℕ) := if i ≤ l.length then
    (charPoly l.toFinset).coeff (l.length - i) else 0

omit [Fintype F] in
lemma charAppend (l : List F) (x : F) (h : (l++[x]).Nodup) :
    charPoly (l++[x]).toFinset = charPoly l.toFinset * (X - C x) := by
  have hn : x ∉ l := fun hx => (List.nodup_append.mp h).2.2 x hx x (by simp) rfl
  have hs : (l++[x]).toFinset = insert x l.toFinset := by ext; simp
  rw [hs,charPoly,Finset.prod_insert (by simpa using hn),mul_comm]
  rfl

omit [Fintype F] in
lemma coeff_append (l : List F) (x : F) (h : (l++[x]).Nodup) (i : ℕ) :
    coeff (l++[x]) (i+1) = coeff l (i+1) - x*coeff l i := by
  simp only [coeff,List.length_append,List.length_singleton, Nat.add_le_add_iff_right,
    Nat.add_sub_add_right,charAppend l x h,mul_sub,coeff_sub,coeff_mul_C]
  by_cases hi : i < l.length
  · rw [if_pos hi.le, if_pos (show i + 1 ≤ l.length from hi),if_pos hi.le,show l.length-i = l.length-(i+1)+1 by omega,coeff_mul_X]
    ring
  · by_cases he : i = l.length
    · subst i
      simp [mul_comm]
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      ring

omit [Fintype F] in
lemma coeff_zero (l : List F) (h : l.Nodup) : coeff l 0 = 1 := by
  induction l using List.reverseRecOn with
  | nil => simp [coeff,charPoly]
  | append_singleton l x ih =>
    have hx : l.Nodup := (List.nodup_append.mp h).1
    simp only [coeff,Nat.zero_le,if_true,tsub_zero,List.length_append,List.length_singleton,
      charAppend l x h,mul_sub,coeff_sub,coeff_mul_X,coeff_mul_C]
    have hdeg : (charPoly l.toFinset).natDegree = l.length := by
      rw [charPoly,Polynomial.natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C i)]
      simp [List.toFinset_card_of_nodup hx]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (n := l.length+1) (by rw [hdeg];omega),zero_mul,sub_zero]
    simpa [coeff] using ih hx

lemma coefs_spec (l : List F) (s : ℕ) (h : l.Nodup) (i : ℕ) (hi : i ≤ s) :
    (coefs (spec P) s (l.map P.encodeElement)).getD i [] =
      P.encodeElement (coeff l i) := by
  induction l using List.reverseRecOn generalizing i with
  | nil =>
    cases i with
    | zero => exact one_ok P |>.trans (by simp [coeff,charPoly])
    | succ i =>
      simp [coefs,start,coeff,show i < s from hi]
      exact zero_ok P
  | append_singleton l x ih =>
    have hx : l.Nodup := (List.nodup_append.mp h).1
    have he : coefs (spec P) s ((l ++ [x]).map P.encodeElement) =
        acc (spec P) s (coefs (spec P) s (l.map P.encodeElement)) (P.encodeElement x) := by
      simp [coefs,List.foldl_append]
    rw [he]
    cases i with
    | zero => rw [coeff_zero _ h]; exact one_ok P
    | succ i =>
      rw [coeff_append l x h,acc,List.getD_eq_getElem _ _ (by simp;omega),List.getElem_cons_succ,
        List.getElem_map,List.getElem_range, ih hx _ hi,ih hx i (by omega),mul_ok,sub_ok]

omit [DecidableEq F] in
lemma elen (x : F) : (P.encodeElement x).length = P.k * P.digitWidth := by
  simp [Presentation.encodeElement,List.length_flatMap,fixedBits,Function.comp_def,List.ofFn_const]

omit [DecidableEq F] in
lemma desc_len :
    P.encode.length = 2*((natBits P.p).length + (natBits P.k).length +
      (P.k+1)*P.digitWidth) + 3 := by
  simp [Presentation.encode,pack,List.length_flatMap,fixedBits,Function.comp_def,List.ofFn_const]
  ring

omit [DecidableEq F] in
lemma encList_len (l : List F) : (P.encodeList l).length = l.length*(P.k*P.digitWidth) := by
  simp [Presentation.encodeList,List.length_flatMap,elen]

omit [DecidableEq F] in
lemma bits_len (s t : ℕ) (l : List F) :
    (P.sketchInput s t l).length =
      2*(P.encode.length+(natBits s).length+(natBits t).length+
        l.length*(P.k*P.digitWidth))+4 := by
  simp [Presentation.sketchInput,pack,encList_len]
  ring

omit [DecidableEq F] in
lemma desc_parse : parseD P.encode = spec P := by
  have hk : P.k ≤ P.encode.length := by
    rw [desc_len]
    have h : 0 < P.digitWidth := Nat.clog_pos (by decide : 1 < 2) P.prime.one_lt
    have h1 := Nat.le_mul_of_pos_right (P.k+1) h
    omega
  rw [parseD,limitVal,min_eq_right (show val (next P.encode) ≤ P.encode.length by
    simpa only [Presentation.encode,next_pack,val,param_pack,dec_nat] using hk)]
  simp only [spec,val,Presentation.encode,next_pack,param_pack,dec_nat,width_eq _ P.prime.one_lt,
    Presentation.digitWidth]

lemma outPart (s t : ℕ) (ht : t ≤ s) (l : List F) (hl : l.length = s) (hn : l.Nodup) :
    ((coefs (spec P) s (l.map P.encodeElement)).tail.take t) =
      (List.ofFn (sketchCoeffs s t l.toFinset)).map P.encodeElement := by
  have hlen := (coefs_len (spec P) s (l.map P.encodeElement)).1
  apply List.ext_getElem
  · simp [hlen,ht]
  · intro i hi hj
    simp only [List.getElem_take,List.getElem_tail,List.getElem_map,List.getElem_ofFn]
    have hit : i < t := by simpa using hj
    rw [← List.getD_eq_getElem _ [], coefs_spec P l s hn _ (by omega)]
    simp only [coeff,hl,if_pos (show i+1 ≤ s by omega),sketchCoeffs]
    rw [show s-(i+1) = s-1-i by omega]

lemma sketchBits_ok (s t : ℕ) (ht : t ≤ s) (l : List F) (hl : l.length = s) (hn : l.Nodup) :
    sketchBits (P.sketchInput s t l) =
      P.encodeSketch (sketchCoeffs s t l.toFinset) := by
  have hs : s ≤ (P.sketchInput s t l).length := by
    have hw : 0 < P.digitWidth := Nat.clog_pos (by decide : 1 < 2) P.prime.one_lt
    have h := Nat.le_mul_of_pos_right s (Nat.mul_pos P.positiveDegree hw)
    rw [bits_len,hl]
    omega
  have hc : chunks s (P.k*P.digitWidth) (P.encodeList l) = l.map P.encodeElement :=
    hl ▸ chunks_flat P.encodeElement l _ (elen P)
  have hs' := ht.trans hs
  unfold Presentation.sketchInput at hs hs'
  simp only [sketchBits,Presentation.sketchInput,param_pack,desc_parse,limitVal,val,next_pack,
    dec_nat,min_eq_right hs,min_eq_right hs']
  rw [show chunks s ((spec P).2.1 * (spec P).2.2.1) (P.encodeList l) = _ from hc,
    outPart P s t ht l hl hn,← List.flatMap_def]
  rfl

lemma natLen (n : ℕ) : (FuzzyExtractors.ImprovedJSFull.natBits n).length ≤ n := by
  simp only [FuzzyExtractors.ImprovedJSFull.natBits,fixedBits,List.length_ofFn]
  exact Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2))

omit [DecidableEq F] in
lemma input_len_bound (s t : ℕ) (l : List F) (hl : l.length = s) :
    (P.sketchInput s t l).length+1 ≤ 40 * (1+s+t+P.universeBits)^3 := by
  have h2 : 1 < 2 := by decide
  have hu : P.p ^ P.k ≤ 2 ^ P.universeBits := Nat.le_pow_clog h2 _
  have hk : P.k ≤ P.universeBits :=
    (Nat.pow_le_pow_iff_right h2).mp ((Nat.pow_le_pow_left P.prime.one_lt _).trans hu)
  have hw : P.digitWidth ≤ P.universeBits :=
    Nat.clog_le_of_le_pow ((Nat.le_pow P.positiveDegree).trans hu)
  have hp : (FuzzyExtractors.ImprovedJSFull.natBits P.p).length ≤ P.universeBits + 1 := by
    simp only [FuzzyExtractors.ImprovedJSFull.natBits,fixedBits,List.length_ofFn]
    apply Nat.clog_le_of_le_pow
    have := (Nat.le_pow (a := P.p) P.positiveDegree).trans hu
    rw [pow_succ]
    have := P.prime.one_lt
    omega
  rw [bits_len,desc_len,hl]
  let m := 1+s+t+P.universeBits
  have hm : 1 ≤ m := by unfold m; omega
  have hpk := natLen P.k
  have hs := natLen s
  have ht := natLen t
  have h' : (P.k+1)*P.digitWidth ≤ m*m := by unfold m; apply Nat.mul_le_mul <;> omega
  have h'' : s*(P.k*P.digitWidth) ≤ m*(m*m) := by unfold m; apply Nat.mul_le_mul <;> (try apply Nat.mul_le_mul) <;> omega
  have he : m*m ≤ m*(m*m) := Nat.le_mul_of_pos_left _ hm
  have hf : m ≤ m*m := Nat.le_mul_of_pos_left _ hm
  rw [show (1+s+t+P.universeBits)^3 = m*(m*m) by unfold m;ring]
  unfold m at *
  omega

end FuzzyBits
open FuzzyExtractors.ImprovedJSFull FuzzyExtractors.ImprovedJS
open FuzzyBits
theorem solution :
    ∃ (A : Program) (C : ℝ) (d : ℕ), Deterministic A ∧ 0 < C ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (P : Presentation F)
        (s t : ℕ), t ≤ s → s ≤ Fintype.card F →
        ∀ (w : SDifS F s) (xs : List F), Represents xs w →
          ∃ j : ℕ, firstHalt A (P.sketchInput s t xs) (fun _ => false) j ∧
            readOutput (run A (P.sketchInput s t xs) (fun _ => false) j) j =
              P.encodeSketch (sketchCoeffs s t w.val) ∧
            (j : ENNReal) ≤ timeBound C d s t P.universeBits := by
  obtain ⟨A,C,d,ha,hc,h⟩ := multitape_transfer sketchBits pt_sketchBits
  refine ⟨A, (C:ℝ)*40^d, 3*d, ha, by positivity, ?_⟩
  intro K _ _ _ Q s t ht _ w xs hxs
  have hs : xs.length = s := by
    rw [← List.toFinset_card_of_nodup hxs.1,hxs.2,w.property]
  obtain ⟨j,hj,ho,hb⟩ := h (Q.sketchInput s t xs)
  refine ⟨j,hj,?_,?_⟩
  · rw [ho,sketchBits_ok Q _ _ ht xs hs hxs.1,hxs.2]
  · rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    have hh := hb.trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_left (input_len_bound Q s t xs hs) d))
    rw [mul_pow,← mul_assoc,← pow_mul] at hh
    exact_mod_cast hh
