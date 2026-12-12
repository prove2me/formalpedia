-- Prove2me | solution 1 for CardinalMatching.Binary.market_maps
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:26:10.68935+00:00
-- url     : https://prove2.me/submissions/2ed51182-9e78-4f5c-a0e4-af112259a8ad

import Mathlib
import Definitions.hex_78.hex_87.Def_CardinalMatching_Binary_Matrices
import Definitions.hex_ef.hex_69.Def_CardinalMatching_encRatMatrix
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec
import Theorems.hex_98.hex_64.Thm_CardinalMatching_lemma_12
import Definitions.hex_6a.hex_db.Def_CardinalMatching_EFPO
import Definitions.hex_56.hex_fe.Def_CardinalMatching_ModParams_xhat
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists




/-!
Total parsers and printers for the binary codes of CardinalMatching.
The polynomial-time certificates use the public complexitylib and BuhaiPapers definitions.
The composition of rational field operations and the item loop are adapted from
LinearChoresCLS.Codec (Def_LinearChoresCLS_LinearNashCodec, Apache-2.0).
-/
namespace CardinalMatching.Binary
open Turing.MultiTapeTM QAlgorithms.LocalHamiltonian
open LinearChoresCLS.Codec (parseN parseN_spec parseN_poly parseN_rest_le)

@[simp] theorem vector_length {n : ℕ} (v : Fin n → ℚ) : (vector v).length = n := by simp [vector]
@[simp] theorem matrix_length {n : ℕ} (u : Fin n → Fin n → ℚ) : (matrix u).length = n := by simp [matrix]
@[simp] theorem matrix_row {n : ℕ} (u : Fin n → Fin n → ℚ) (i : Fin n) :
    (matrix u).getD i.val [] = vector (u i) := by simp [matrix, List.getD_eq_getElem?_getD]
@[simp] theorem vector_value {n : ℕ} (v : Fin n → ℚ) (j : Fin n) :
    (vector v).getD j.val 0 = v j := by simp [vector, List.getD_eq_getElem?_getD]

theorem writeVec_spec {n : ℕ} (v : Fin n → ℚ) : writeVec (vector v) = encRatVec n v := by
  simp [writeVec, encRatVec, vector, List.flatMap_map]

theorem writeMat_spec {n : ℕ} (u : Fin n → Fin n → ℚ) :
    writeMat (matrix u) = encRatMatrix n u := by
  rw [writeMat, matrix_length, encRatMatrix, List.flatten_eq_flatMap, List.flatMap_assoc]
  simp [matrix, vector, List.flatMap_map]

theorem vector_ofFn {n : ℕ} (v : Fin n → ℚ) : vector v = List.ofFn v :=
  List.ofFn_eq_map.symm
theorem matrix_ofFn {n : ℕ} (u : Fin n → Fin n → ℚ) :
    matrix u = List.ofFn (fun i => List.ofFn (u i)) := by
  simp only [matrix, vector, List.ofFn_eq_map]
theorem writeVec_ofFn {n : ℕ} (v : Fin n → ℚ) : writeVec (List.ofFn v) = encRatVec n v := by
  rw [← vector_ofFn, writeVec_spec]
theorem writeMat_ofFn {n : ℕ} (u : Fin n → Fin n → ℚ) :
    writeMat (List.ofFn (fun i => List.ofFn (u i))) = encRatMatrix n u := by
  rw [← matrix_ofFn, writeMat_spec]

theorem encBin_eq (n : ℕ) : encBin n = frame n.bits ++ [false] := by
  simp [encBin, frame]

def getNat (w : Word) := ofBits (unframe w)
def afterNat (w : Word) := (dropFrame w).tail
def getRat (w : Word) : ℚ :=
  let v := (getNat w.tail : ℚ) / (getNat (afterNat w.tail) : ℚ)
  if w.headD false then -v else v
def afterRat (w : Word) := afterNat (afterNat w.tail)

@[simp] theorem getNat_spec (n : ℕ) (w : Word) : getNat (encBin n ++ w) = n := by
  simp [getNat, encBin_eq, LinearChoresCLS.Codec.ofBits_bits]
@[simp] theorem afterNat_spec (n : ℕ) (w : Word) : afterNat (encBin n ++ w) = w := by
  simp [afterNat, encBin_eq]
theorem afterNat_le (w : Word) : (afterNat w).length ≤ w.length := by
  unfold afterNat
  simp only [List.length_tail]
  exact (Nat.sub_le _ _).trans (length_dropFrame_le _)
theorem afterRat_le (w : Word) : (afterRat w).length ≤ w.length :=
  (afterNat_le _).trans ((afterNat_le _).trans (by simp))

theorem encRat_eq (q : ℚ) :
    encRat q = decide (q.num < 0) :: (encBin q.num.natAbs ++ encBin q.den) := by
  by_cases h : q.num < 0 <;> simp [encRat, QAlgorithms.LocalHamiltonian.encInt, h]

theorem getRat_spec (q : ℚ) (w : Word) : getRat (encRat q ++ w) = q := by
  simp only [getRat, encRat_eq, List.cons_append, List.append_assoc, List.tail_cons,
    List.headD_cons, afterNat_spec, getNat_spec, decide_eq_true_eq]
  rw [← Int.cast_natCast (R := ℚ) q.num.natAbs]
  split
  · rename_i h
    rw [show (q.num.natAbs : ℤ) = -q.num by omega, Int.cast_neg, neg_div, neg_neg, Rat.num_div_den]
  · rename_i h
    rw [show (q.num.natAbs : ℤ) = q.num by omega, Rat.num_div_den]

theorem afterRat_spec (q : ℚ) (w : Word) : afterRat (encRat q ++ w) = w := by
  simp [afterRat, encRat_eq]

def dim (w : Word) := min (afterNat w).length (getNat w)
def readVec (w : Word) := parseN getRat afterRat (dim w) (afterNat w)
def flatRead (w : Word) := parseN getRat afterRat (dim w * dim w) (afterNat w)
def readMat (w : Word) : Mat × Word :=
  ((List.range (dim w)).map (fun i => ((flatRead w).1.drop (i * dim w)).take (dim w)),
    (flatRead w).2)

theorem enc_length (l : List ℚ) (r : Word) : l.length ≤ (l.flatMap encRat ++ r).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append] at ih ⊢
    have h : 0 < (encRat a).length := by rw [encRat_eq]; simp
    omega

theorem readVec_spec (l : List ℚ) (r : Word) : readVec (writeVec l ++ r) = (l,r) := by
  simp only [readVec, dim, writeVec, List.append_assoc, afterNat_spec, getNat_spec,
    min_eq_right (enc_length l r), LinearChoresCLS.Codec.parseN]
  rw [parseN_spec _ _ _ getRat_spec afterRat_spec, List.nil_append]

theorem mat_flat_length {n : ℕ} (u : Fin n → Fin n → ℚ) :
    (matrix u).flatten.length = n*n := by
  simp [matrix, List.length_flatten, List.map_map, Function.comp_def]

theorem dim_spec {n : ℕ} (u : Fin n → Fin n → ℚ) (r : Word) :
    dim (encRatMatrix n u ++ r) = n := by
  rw [← writeMat_spec]
  simp only [dim, writeMat, List.append_assoc, afterNat_spec, getNat_spec, matrix_length]
  apply min_eq_right
  apply le_trans _ (enc_length _ _)
  rw [mat_flat_length]
  exact Nat.le_mul_self _

theorem flatRead_spec {n : ℕ} (u : Fin n → Fin n → ℚ) (r : Word) :
    flatRead (encRatMatrix n u ++ r) = ((matrix u).flatten,r) := by
  rw [flatRead, dim_spec]
  simp only [← writeMat_spec, writeMat, List.append_assoc, afterNat_spec,
    ← mat_flat_length u, LinearChoresCLS.Codec.parseN]
  rw [parseN_spec _ _ _ getRat_spec afterRat_spec, List.nil_append]

theorem recover_rows (n : ℕ) (l : Mat) (h : ∀ v ∈ l, v.length = n) :
    (List.range l.length).map (fun i => (l.flatten.drop (i * n)).take n) = l := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.flatten_cons, Nat.zero_mul, List.drop_zero, List.take_left' (h v (by simp))]
    congr 1
    refine Eq.trans ?_ (ih (fun w hw => h w (by simp [hw])))
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Nat.succ_mul, Nat.add_comm (i*n) n, ← List.drop_drop,
      List.drop_left' (h v (by simp))]

@[simp] theorem readMat_spec {n : ℕ} (u : Fin n → Fin n → ℚ) (r : Word) :
    readMat (encRatMatrix n u ++ r) = (matrix u, r) := by
  simp only [readMat, dim_spec, flatRead_spec]
  have h := recover_rows n (matrix u) (by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    simp)
  rw [matrix_length] at h
  rw [h]

open ComputableTidilyInPolyTime in
theorem encBin_poly : ComputableTidilyInPolyTime encBin encNat encBits := by
  exact (bitsAppend ((bitsFrame encBits).comp natBits) (const [false])).of_enc_eq
    fun n => by rw [encBin_eq]; rfl

open ComputableTidilyInPolyTime in
theorem encRat_poly : ComputableTidilyInPolyTime encRat eQ encBits := by
  have hi := (bitsCons intBin_isNeg (encBin_poly.comp intBin_natAbs)).comp
    (ComputableInPolyTime.rat_num.tidy)
  exact (bitsAppend hi (encBin_poly.comp ComputableInPolyTime.rat_den.tidy)).of_enc_eq
    fun q => by rw [encRat_eq]; rfl

open ComputableTidilyInPolyTime in
theorem getNat_poly : ComputableTidilyInPolyTime getNat encBits encNat :=
  bitsToNat.comp ComputableTidilyInPolyTime.unframe
open ComputableTidilyInPolyTime in
theorem afterNat_poly : ComputableTidilyInPolyTime afterNat encBits encBits :=
  bitsTail.comp ComputableTidilyInPolyTime.dropFrame
open ComputableTidilyInPolyTime in
theorem afterRat_poly : ComputableTidilyInPolyTime afterRat encBits encBits :=
  afterNat_poly.comp (afterNat_poly.comp bitsTail)

theorem getRat_poly : ComputableTidilyInPolyTime getRat encBits eQ := by
  have a := ComputableInPolyTime.rat_natCast' (.of_tidy (getNat_poly.comp ComputableTidilyInPolyTime.bitsTail))
  have b := ComputableInPolyTime.rat_natCast' (.of_tidy
    (getNat_poly.comp (afterNat_poly.comp ComputableTidilyInPolyTime.bitsTail)))
  have v := ComputableInPolyTime.rat_div' a b
  exact ComputableTidilyInPolyTime.cond (ComputableTidilyInPolyTime.headD (encA := encBool) false)
    (ComputableInPolyTime.rat_neg' v).tidy v.tidy

theorem dim_poly : ComputableTidilyInPolyTime dim encBits encUnary :=
  (ComputableInPolyTime.binary_min_unary' (.of_tidy (ComputableTidilyInPolyTime.length_bits.comp
    afterNat_poly)) (.of_tidy getNat_poly)).tidy

theorem readVec_poly : ComputableInPolyTime readVec encBits (encPair eVec encBits) :=
  .of_tidy (parseN_poly _ _ getRat_poly afterRat_poly afterRat_le dim_poly afterNat_poly)
theorem flatRead_poly : ComputableInPolyTime flatRead encBits (encPair eVec encBits) :=
  .of_tidy (parseN_poly _ _ getRat_poly afterRat_poly afterRat_le
    (ComputableTidilyInPolyTime.unary_mul.comp (dim_poly.prod dim_poly)) afterNat_poly)

open ComputableTidilyInPolyTime in
theorem writeVec_poly : ComputableInPolyTime writeVec eVec encBits :=
  .of_tidy (bitsAppend (encBin_poly.comp (unary_to_binary.comp (length_list eQ)))
    (flatMapToBitsWithInput id' (encRat_poly.comp (snd _ _))))
open ComputableTidilyInPolyTime in
theorem writeMat_poly : ComputableInPolyTime writeMat eMat encBits := by
  refine .of_tidy (bitsAppend (encBin_poly.comp (unary_to_binary.comp (length_list eVec))) ?_)
  exact flatMapToBitsWithInput (flatten eQ) (encRat_poly.comp (snd _ _))

open ComputableTidilyInPolyTime in
theorem readMat_poly : ComputableInPolyTime readMat encBits (encPair eMat encBits) := by
  have hd := dim_poly.comp (fst encBits encUnary)
  have hf := (fst eVec encBits).comp (flatRead_poly.tidy.comp (fst encBits encUnary))
  exact .of_tidy (prod (mapWithInput (f := fun w i => ((flatRead w).1.drop
    (i * dim w)).take (dim w)) (range.comp dim_poly)
    (listTakeWithInput (listDropWithInput hf (unary_mul.comp ((snd encBits encUnary).prod hd))) hd))
    ((snd eVec encBits).comp flatRead_poly.tidy))
end CardinalMatching.Binary






namespace CardinalMatching.Binary
open Turing.MultiTapeTM

def matOf (w : Word) := (readMat w).1

theorem matOf_poly : ComputableInPolyTime matOf encBits eMat :=
  (ComputableInPolyTime.fst eMat encBits).comp readMat_poly

@[simp] theorem matOf_spec {n : ℕ} (u : Fin n → Fin n → ℚ) :
    matOf (encRatMatrix n u) = matrix u := by
  simpa [matOf] using congrArg Prod.fst (readMat_spec u [])

theorem matrix_injective {n m : ℕ} {u : Fin n → Fin n → ℚ} {v : Fin m → Fin m → ℚ}
    (h : encRatMatrix n u = encRatMatrix m v) : n = m ∧ HEq u v := by
  have hm := congrArg matOf h
  rw [matOf_spec, matOf_spec] at hm
  have hnm := congrArg List.length hm
  rw [matrix_length, matrix_length] at hnm
  subst m
  refine ⟨rfl, heq_of_eq ?_⟩
  funext i j
  simpa only [matrix_row, vector_value] using congrArg (fun r : Mat => (r.getD i.val []).getD j.val 0) hm

end CardinalMatching.Binary








namespace CardinalMatching.Binary
open Turing.MultiTapeTM

set_option maxHeartbeats 2500000
namespace Market

def copies (n : ℕ) := 5 * n^9
def limit (n : ℕ) := 5 * n^5
def total (n : ℕ) := n * copies n + copies n / n
def asQ (n : ℕ) : ℚ := n
def jump (n : ℕ) : ℚ := 1 / asQ (limit n)
def entry (u : Mat) (i j : ℕ) : ℚ := (u.getD i []).getD j 0
def indices (n : ℕ) (a b : ℚ) :=
  (List.range (limit n)).filter fun l => decide (asQ l < |b - a| / jump n)
def slide (n : ℕ) (a b : ℚ) (l : ℕ) : ℚ :=
  if asQ l < |b - a| / jump n then
    if a ≤ b then a + asQ l * jump n else a - asQ l * jump n
  else b

def rowAt (u : Mat) (i k m l : ℕ) :=
  (List.range u.length).map fun j =>
    if j < m then entry u k j else
    if j = m then slide u.length (entry u i j) (entry u k j) l else entry u i j

def segment (u : Mat) (i k m : ℕ) :=
  (indices u.length (entry u i m) (entry u k m)).map fun l => rowAt u i k m (l+1)

def path (u : Mat) (i k : ℕ) :=
  ((List.range u.length).flatMap fun m => segment u i k m).dropLast

def between (u : Mat) :=
  (List.range u.length).flatMap fun i =>
    ((List.range u.length).filter fun k => decide (i < k)).flatMap fun k => path u i k

def expanded (u : Mat) (i j : ℕ) : ℚ :=
  if i < u.length * copies u.length then
    if j < u.length * copies u.length then entry u (i / copies u.length) (j / copies u.length)
    else 2
  else if i - u.length * copies u.length < (between u).length then
    if j < u.length * copies u.length then
      entry (between u) (i - u.length * copies u.length) (j / copies u.length)
    else 2
  else 0

def enlarge (u : Mat) : Mat :=
  (List.range (total u.length)).map fun i => (List.range (total u.length)).map fun j =>
    expanded u i j

def contractAt (k : ℕ) (x : Mat) (i j : ℕ) : ℚ :=
  (1 / asQ k) * ((List.range k).map fun c =>
    ((List.range k).map fun r => entry x (c + k*i) (r + k*j)).sum).sum

def contract (p : Mat × Mat) : Mat :=
  (List.range p.1.length).map fun i => (List.range p.1.length).map fun j =>
    contractAt (copies p.1.length) p.2 i j

section Poly
variable {α : Type} {input : α ↪ List Bool}

@[fun_prop] theorem asQ_poly {n : α → ℕ} (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun x => asQ (n x)) input eQ :=
  ComputableInPolyTime.rat_natCast' (.of_tidy
    (ComputableTidilyInPolyTime.unary_to_binary.comp hn.tidy))

@[fun_prop] theorem copies_poly {n : α → ℕ} (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun x => copies (n x)) input encUnary :=
  ComputableInPolyTime.unary_mul' (by fun_prop) ((ComputableInPolyTime.unary_pow 9).comp hn)

@[fun_prop] theorem limit_poly {n : α → ℕ} (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun x => limit (n x)) input encUnary :=
  ComputableInPolyTime.unary_mul' (by fun_prop) ((ComputableInPolyTime.unary_pow 5).comp hn)

@[fun_prop] theorem div_poly {a b : α → ℕ} (ha : ComputableInPolyTime a input encUnary)
    (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun x => a x / b x) input encUnary :=
  ComputableInPolyTime.unary_div.comp (ha.prod hb)

@[fun_prop] theorem entry_poly {u : α → Mat} {i j : α → ℕ} (hu : ComputableInPolyTime u input eMat)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => entry (u x) (i x) (j x)) input eQ := by
  unfold entry
  fun_prop

@[fun_prop] theorem indices_poly {n : α → ℕ} {a b : α → ℚ} (hn : ComputableInPolyTime n input encUnary)
    (ha : ComputableInPolyTime a input eQ) (hb : ComputableInPolyTime b input eQ) :
    ComputableInPolyTime (fun x => indices (n x) (a x) (b x)) input (encList encUnary) := by
  unfold indices jump
  fun_prop

@[fun_prop] theorem slide_poly {n l : α → ℕ} {a b : α → ℚ} (hn : ComputableInPolyTime n input encUnary)
    (ha : ComputableInPolyTime a input eQ) (hb : ComputableInPolyTime b input eQ)
    (hl : ComputableInPolyTime l input encUnary) :
    ComputableInPolyTime (fun x => slide (n x) (a x) (b x) (l x)) input eQ := by
  unfold slide jump
  fun_prop

@[fun_prop] theorem rowAt_poly {u : α → Mat} {i k m l : α → ℕ} (hu : ComputableInPolyTime u input eMat)
    (hi : ComputableInPolyTime i input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hm : ComputableInPolyTime m input encUnary) (hl : ComputableInPolyTime l input encUnary) :
    ComputableInPolyTime (fun x => rowAt (u x) (i x) (k x) (m x) (l x)) input eVec := by
  unfold rowAt
  fun_prop

@[fun_prop] theorem segment_poly {u : α → Mat} {i k m : α → ℕ} (hu : ComputableInPolyTime u input eMat)
    (hi : ComputableInPolyTime i input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hm : ComputableInPolyTime m input encUnary) :
    ComputableInPolyTime (fun x => segment (u x) (i x) (k x) (m x)) input eMat := by
  unfold segment
  fun_prop

@[fun_prop] theorem path_poly {u : α → Mat} {i k : α → ℕ} (hu : ComputableInPolyTime u input eMat)
    (hi : ComputableInPolyTime i input encUnary) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun x => path (u x) (i x) (k x)) input eMat := by
  unfold path
  simp only [List.dropLast_eq_take]
  fun_prop

@[fun_prop] theorem between_poly {u : α → Mat} (hu : ComputableInPolyTime u input eMat) :
    ComputableInPolyTime (fun x => between (u x)) input eMat := by
  unfold between
  fun_prop

@[fun_prop] theorem expanded_poly {u : α → Mat} {i j : α → ℕ} (hu : ComputableInPolyTime u input eMat)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x => expanded (u x) (i x) (j x)) input eQ := by
  unfold expanded
  fun_prop

theorem enlarge_poly : ComputableInPolyTime enlarge eMat eMat := by
  unfold enlarge total
  fun_prop

@[fun_prop] theorem contractAt_poly {x : α → Mat} {i j k : α → ℕ}
    (hk : ComputableInPolyTime k input encUnary) (hx : ComputableInPolyTime x input eMat)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a => contractAt (k a) (x a) (i a) (j a)) input eQ := by
  unfold contractAt
  fun_prop

theorem contract_poly : ComputableInPolyTime contract (encPair eMat eMat) eMat := by
  unfold contract
  fun_prop

end Poly


def utilR {n : ℕ} (u : Fin n → Fin n → ℚ) (i j : Fin n) : ℝ := u i j

noncomputable def parameters {n : ℕ} (u : Fin n → Fin n → ℚ) : ModParams n where
  u := utilR u
  k := copies n
  ε := jump n
  ord := fun _ _ => Equiv.refl _
  rev := fun _ _ => false
  d := 0

theorem jump_eq (n : ℕ) : (jump n : ℝ) = 1 / (5 * (n:ℝ)^5) := by
  simp [jump, asQ, limit]

theorem parameters_admissible {n : ℕ} (u : Fin n → Fin n → ℚ) (hn : 4 ≤ n)
    (hu : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) : (parameters u).Admissible := by
  unfold ModParams.Admissible
  simp only [parameters, utilR, jump_eq, copies]
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨by omega, fun i j => by exact_mod_cast hu i j,
    by positivity, dvd_mul_of_dvd_right (dvd_pow_self n (by decide)) _, by positivity, ?_, ?_, le_rfl⟩
  · push_cast
    rw [one_div, div_inv_eq_mul]
    exact le_of_eq (by ring)
  · push_cast
    exact (pow_le_pow_right₀ h (by decide : 4 ≤ 9)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

private theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp

private theorem filter_range {k n : ℕ} (h : k ≤ n) :
    (List.range n).filter (fun l => decide (l < k)) = List.range k := by
  induction n, h using Nat.le_induction with
  | base =>
    apply List.filter_eq_self.mpr
    exact fun _ h => decide_eq_true (List.mem_range.mp h)
  | succ n h ih =>
    simp [List.range_succ, ih, not_lt.mpr h]

private theorem slide_eq (n l : ℕ) (a b : ℚ) :
    (slide n a b l : ℝ) = stepValue (jump n) a b l := by
  have h : asQ l < |b-a|/jump n ↔ l < stepCount (jump n) a b := by
    unfold stepCount asQ
    rw [Nat.lt_ceil]
    exact_mod_cast (Iff.rfl : ((l:ℚ) < |b-a|/jump n) ↔ _)
  unfold slide stepValue
  simp only [h, Rat.cast_le]
  split_ifs <;> simp [asQ]

private theorem indices_eq {n : ℕ} (hn : 4 ≤ n) {a b : ℚ} (ha : 0 ≤ a ∧ a ≤ 1)
    (hb : 0 ≤ b ∧ b ≤ 1) :
    indices n a b = List.range (stepCount (jump n) a b) := by
  have h : stepCount (jump n) a b ≤ limit n := by
    have hp : 0 < (limit n : ℝ) := by unfold limit; positivity
    have hab : |(b:ℝ)-a| ≤ 1 := by
      exact_mod_cast (show |b-a| ≤ (1:ℚ) from abs_le.mpr ⟨by linarith, by linarith⟩)
    unfold stepCount
    rw [Nat.ceil_le]
    simp only [jump, asQ, one_div, Rat.cast_inv, Rat.cast_natCast, div_inv_eq_mul]
    exact mul_le_of_le_one_left hp.le hab
  unfold indices
  rw [← filter_range h]
  apply List.filter_congr
  intro l _
  unfold stepCount asQ
  simp only [Nat.lt_ceil]
  norm_cast

def rowR (n : ℕ) (r : List ℚ) (j : Fin n) : ℝ := r.getD j.val 0

theorem rowAt_eq {n : ℕ} (u : Fin n → Fin n → ℚ) (i k m : Fin n) (l : ℕ) :
    rowR n (rowAt (matrix u) i k m l) = fun t =>
      if t < m then utilR u k t
      else if t = m then stepValue (jump n) (utilR u i t) (utilR u k t) l else utilR u i t := by
  funext t
  unfold rowR rowAt
  rw [matrix_length, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  simp only [entry, matrix_row, vector_value, utilR, Fin.val_inj, Fin.val_fin_lt]
  split <;> first | rfl | split <;> first | rfl | exact slide_eq _ _ _ _

theorem path_eq {n : ℕ} (u : Fin n → Fin n → ℚ) (hn : 4 ≤ n)
    (hu : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) (i k : Fin n) :
    (path (matrix u) i k).map (rowR n) =
    interpChain (Equiv.refl _) (jump n) (utilR u i) (utilR u k) := by
  unfold path interpChain
  rw [List.map_dropLast, matrix_length, range_eq, List.flatMap_map, List.map_flatMap]
  congr 1
  apply List.flatMap_congr
  intro m _
  simp only [segment, matrix_length, entry, matrix_row, vector_value,
    indices_eq hn (hu i m) (hu k m), List.map_map]
  apply List.map_congr_left
  intro l _
  exact rowAt_eq u i k m _

theorem between_eq {n : ℕ} (u : Fin n → Fin n → ℚ) (hn : 4 ≤ n)
    (hu : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) :
    (between (matrix u)).map (rowR n) = (parameters u).interp := by
  unfold between ModParams.interp interpVectors
  rw [matrix_length, range_eq, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  simp only [List.filter_map, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro k _
  exact path_eq u hn hu i k

private lemma chain_lower {n : ℕ} {a b v : Fin n → ℝ} (σ : Equiv.Perm (Fin n))
    {e : ℝ} (he : 0 < e) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hv : v ∈ interpChain σ e a b) (j : Fin n) : 0 ≤ v j := by
  unfold interpChain at hv
  replace hv := List.dropLast_subset _ hv
  obtain ⟨m, -, hm⟩ := List.mem_flatMap.mp hv
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hm
  dsimp
  split
  · exact hb _
  split
  · unfold stepValue
    split
    · rename_i h
      unfold stepCount at h
      have hlt := (lt_div_iff₀ he).mp (Nat.lt_ceil.mp h)
      split
      · exact add_nonneg (ha j) (by positivity)
      · rename_i hle
        rw [abs_of_neg (sub_neg.mpr (not_le.mp hle))] at hlt
        linarith [hb j]
    · exact hb _
  · exact ha _

theorem util_nonneg {n : ℕ} (P : ModParams n) (had : P.Admissible) : ∀ i j, 0 ≤ P.util i j := by
  have hu : ∀ i j, 0 ≤ P.u i j := fun i j => (had.2.1 i j).1
  have hd : 0 ≤ P.d := had.2.2.2.2.2.2.2
  rintro (⟨i,r⟩|(l|r)) (⟨j,c⟩|z)
  · exact hu i j
  · exact zero_le_two
  · change 0 ≤ P.interp.get l j
    generalize hv : P.interp.get l = v
    have hm : v ∈ P.interp := hv ▸ List.get_mem _ _
    unfold ModParams.interp interpVectors at hm
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hm
    obtain ⟨i', -, hi'⟩ := List.mem_flatMap.mp hi
    split at hi' <;> exact chain_lower _ had.2.2.2.2.1 (hu _) (hu _) hi' j
  · exact zero_le_two
  · exact hd
  · exact hd

private lemma copy_lt {n : ℕ} (i : Fin n) (c : Fin (copies n)) :
    c.val + copies n*i.val < n * copies n :=
  (finProdFinEquiv (i,c)).isLt

private lemma copy_div {n : ℕ} (i : Fin n) (c : Fin (copies n)) :
    (c.val + copies n*i.val) / copies n = i.val := by
  rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt c.isLt), Nat.div_eq_of_lt c.isLt, zero_add]

theorem enlarge_eq {n : ℕ} (u : Fin n → Fin n → ℚ) (hn : 4 ≤ n)
    (hu : ∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) :
    ∃ v : Fin (total n) → Fin (total n) → ℚ, enlarge (matrix u) = matrix v ∧
      (∀ i j, 0 ≤ v i j) ∧
      ∃ (A : (parameters u).Agent ≃ Fin (total n)) (G : (parameters u).Good ≃ Fin (total n)),
        (∀ i j, (v (A i) (G j) : ℝ) = (parameters u).util i j) ∧
        (∀ (i : Fin n) (c : Fin (copies n)), (A (.inl (i,c))).val = c.val + copies n*i.val) ∧
        ∀ (j : Fin n) (r : Fin (copies n)), (G (.inl (j,r))).val = r.val + copies n*j.val := by
  let P := parameters u
  have had := parameters_admissible u hn hu
  have hcard := (lemma_12 P had).1
  simp only [ModParams.Agent, ModParams.Good, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin] at hcard
  have he : P.interp.length + (P.k/n - P.interp.length) = P.k/n :=
    Nat.add_left_cancel hcard
  let A : P.Agent ≃ Fin (total n) :=
    (Equiv.sumCongr finProdFinEquiv (finSumFinEquiv.trans (finCongr he))).trans finSumFinEquiv
  let G : P.Good ≃ Fin (total n) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let v (i j : Fin (total n)) := expanded (matrix u) i.val j.val
  have hA (i : Fin n) (c : Fin (copies n)) : (A (.inl (i,c))).val = c.val + copies n*i.val := rfl
  have hAi (l : Fin P.interp.length) :
      (A (.inr (.inl l))).val = n * copies n + l.val := rfl
  have hAd (l : Fin (P.k/n - P.interp.length)) :
      (A (.inr (.inr l))).val = n * copies n + (P.interp.length + l.val) := rfl
  have hG (j : Fin n) (r : Fin (copies n)) :
      (G (.inl (j,r))).val = r.val + copies n*j.val := rfl
  have hGz (z : Fin (P.k/n)) : (G (.inr z)).val = n * copies n + z.val := rfl
  have hB : (between (matrix u)).map (rowR n) = P.interp := between_eq u hn hu
  have hbl : (between (matrix u)).length = P.interp.length := by
    simpa using congrArg List.length hB
  have hrow (l : Fin P.interp.length) (j : Fin n) :
      (entry (between (matrix u)) l j : ℝ) = P.interp.get l j := by
    have hl : l.val < (between (matrix u)).length := hbl.symm ▸ l.isLt
    unfold entry
    rw [List.getD_eq_getElem _ _ hl]
    have hrv : rowR n (between (matrix u))[l.val] = P.interp.get l := by
      rw [← List.getElem_map (rowR n) (h := by simpa using hl)]
      simp only [hB, List.get_eq_getElem]
    exact congrFun hrv j
  have hv (i : P.Agent) (j : P.Good) : (v (A i) (G j) : ℝ) = P.util i j := by
    unfold v expanded
    rw [matrix_length]
    rcases i with ⟨i,c⟩ | (l|l)
    · change Fin (copies n) at c
      rw [hA, if_pos (copy_lt i c)]
      rcases j with ⟨j,r⟩|z
      · change Fin (copies n) at r
        rw [hG, if_pos (copy_lt j r), copy_div i c, copy_div j r, entry, matrix_row, vector_value]
        rfl
      · rw [hGz, if_neg (by omega), Rat.cast_ofNat]
        rfl
    · rw [hAi, if_neg (by omega), Nat.add_sub_cancel_left, hbl, if_pos l.isLt]
      rcases j with ⟨j,r⟩|z
      · change Fin (copies n) at r
        rw [hG, if_pos (copy_lt j r), copy_div j r]
        exact hrow l j
      · rw [hGz, if_neg (by omega), Rat.cast_ofNat]
        rfl
    · rw [hAd, if_neg (by omega), Nat.add_sub_cancel_left, hbl, if_neg (by omega), Rat.cast_zero]
      rfl
  refine ⟨v, ?_, ?_, A, G, hv, hA, hG⟩
  · rw [enlarge, matrix_length, range_eq]
    simp only [List.map_map, matrix, vector, v, Function.comp_def]
  · intro i j
    obtain ⟨a, rfl⟩ := A.surjective i
    obtain ⟨g, rfl⟩ := G.surjective j
    have h := (util_nonneg P had a g).trans_eq (hv a g).symm
    exact_mod_cast h


private theorem pull_match {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A : I ≃ K) (G : J ≃ L) (x : K → L → ℝ) (hx : IsFracPerfectMatching x) :
    IsFracPerfectMatching (fun i j => x (A i) (G j)) := by
  exact ⟨fun i => (Equiv.sum_comp G (x (A i))).trans (hx.1 _),
    fun j => (Equiv.sum_comp A (fun i => x i (G j))).trans (hx.2.1 _),
    fun i j => hx.2.2 _ _⟩

private theorem pull_market {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (A : I ≃ K) (G : J ≃ L) (u : I → J → ℝ) (v x : K → L → ℝ)
    (h : ∀ i j, v (A i) (G j) = u i j)
    (he : IsEnvyFree v x) (hp : IsParetoOptimal v x) :
    IsEnvyFree u (fun i j => x (A i) (G j)) ∧ IsParetoOptimal u (fun i j => x (A i) (G j)) := by
  have hu (i k : I) : ∑ j, u i j * x (A k) (G j) = ∑ j, v (A i) j * x (A k) j := by
    simp only [← h]
    exact Equiv.sum_comp G (fun j => v (A i) j * x (A k) j)
  constructor
  · intro i k
    rw [hu, hu]
    exact he _ _
  · rintro ⟨y, hy, hl, i, hi⟩
    let w := fun a g => y (A.symm a) (G.symm g)
    have hw (a : I) : ∑ j, u a j * y a j = ∑ j, v (A a) j * w (A a) j := by
      rw [← Equiv.sum_comp G (fun j => v (A a) j * w (A a) j)]
      simp [h,w]
    apply hp
    refine ⟨w, pull_match A.symm G.symm y hy, ?_, A i, ?_⟩
    · intro a
      obtain ⟨k, rfl⟩ := A.surjective a
      rw [← hu, ← hw]
      exact hl k
    · rw [← hu, ← hw]
      exact hi

private theorem contract_spec {n : ℕ} (u : Fin n → Fin n → ℚ)
    (A : (parameters u).Agent ≃ Fin (total n)) (G : (parameters u).Good ≃ Fin (total n))
    (hA : ∀ (i : Fin n) (c : Fin (copies n)), (A (.inl (i,c))).val = c.val + copies n*i.val)
    (hG : ∀ (j : Fin n) (r : Fin (copies n)), (G (.inl (j,r))).val = r.val + copies n*j.val)
    (t : Fin (total n) → Fin (total n) → ℚ) :
    ∃ y : Fin n → Fin n → ℚ, matrix y = contract (matrix u, matrix t) ∧
    (fun i j => (y i j : ℝ)) = (parameters u).xhat (fun i j => (t (A i) (G j) : ℝ)) := by
  refine ⟨fun i j => contractAt (copies n) (matrix t) i j, ?_, ?_⟩
  · simp only [contract, matrix_length, range_eq, List.map_map, Function.comp_def]
    rfl
  · funext i j
    have eq (c r : Fin (copies n)) :
        entry (matrix t) (c.val + copies n*i.val) (r.val + copies n*j.val) =
        t (A (.inl (i,c))) (G (.inl (j,r))) := by
      rw [entry, ← hA, ← hG, matrix_row, vector_value]
    simp only [contractAt, range_eq, List.map_map, Function.comp_def]
    simp only [← List.ofFn_eq_map,
      List.sum_ofFn, asQ, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_sum,
      eq]
    rfl

theorem retract {n : ℕ} (u : Fin n → Fin n → ℚ)
    (v : Fin (total n) → Fin (total n) → ℚ)
    (A : (parameters u).Agent ≃ Fin (total n)) (G : (parameters u).Good ≃ Fin (total n))
    (hutil : ∀ i j, (v (A i) (G j) : ℝ) = (parameters u).util i j)
    (hA : ∀ (i : Fin n) (c : Fin (copies n)), (A (.inl (i,c))).val = c.val + copies n*i.val)
    (hG : ∀ (j : Fin n) (r : Fin (copies n)), (G (.inl (j,r))).val = r.val + copies n*j.val)
    (m : ℕ) (t : Fin m → Fin m → ℚ)
    (h : EFPO.answer (encRatMatrix (total n) v) (encRatMatrix m t)) :
    ∃ x : (parameters u).Agent → (parameters u).Good → ℝ,
      IsEnvyFree (parameters u).util x ∧ IsParetoOptimal (parameters u).util x ∧
      IsFracPerfectMatching x ∧ ∃ y : Fin n → Fin n → ℚ,
      matrix y = contract (matrix u, matrix t) ∧ (fun i j => (y i j : ℝ)) = (parameters u).xhat x := by
  obtain ⟨k, v', x, hv, ht, hx, he, hp⟩ := h
  obtain ⟨hk, hv'⟩ := matrix_injective hv
  subst k
  obtain rfl := eq_of_heq hv'
  obtain ⟨hm, ht'⟩ := matrix_injective ht
  subst m
  obtain rfl := eq_of_heq ht'
  obtain ⟨he', hp'⟩ := pull_market A G (parameters u).util (fun i j => (v i j : ℝ))
    (fun i j => (t i j : ℝ)) hutil he hp
  exact ⟨_, he', hp', pull_match A G _ hx, contract_spec u A G hA hG t⟩


end Market
open Market

end CardinalMatching.Binary

open CardinalMatching CardinalMatching.Binary CardinalMatching.Binary.Market Turing.MultiTapeTM

theorem solution :
    ∃ (f : Mat → Mat) (g : Mat × Mat → Mat),
      ComputableInPolyTime f eMat eMat ∧ ComputableInPolyTime g (encPair eMat eMat) eMat ∧
      ∀ (n : ℕ) (u : Fin n → Fin n → ℚ), 4 ≤ n → (∀ i j, 0 ≤ u i j ∧ u i j ≤ 1) →
      ∃ P : ModParams n, P.u = (fun i j => (u i j : ℝ)) ∧ P.Admissible ∧
        P.ε ≤ 1/(5*(n:ℝ)^5) ∧ EFPO.valid (writeMat (f (matrix u))) ∧
        ∀ (m : ℕ) (t : Fin m → Fin m → ℚ),
          EFPO.answer (writeMat (f (matrix u))) (encRatMatrix m t) →
          ∃ x : P.Agent → P.Good → ℝ, IsEnvyFree P.util x ∧ IsParetoOptimal P.util x ∧
            IsFracPerfectMatching x ∧ ∃ y : Fin n → Fin n → ℚ,
              matrix y = g (matrix u, matrix t) ∧ (fun i j => (y i j : ℝ)) = P.xhat x := by
  refine ⟨enlarge, contract, enlarge_poly, contract_poly, ?_⟩
  intro n u hn hu
  obtain ⟨v, hv, hpos, A, G, hutil, hA, hG⟩ := enlarge_eq u hn hu
  refine ⟨parameters u, rfl, parameters_admissible u hn hu, (jump_eq n).le, ?_, ?_⟩
  · rw [hv, writeMat_spec]
    exact ⟨total n, v, by unfold total copies; exact Nat.succ_le_of_lt (by positivity), hpos, rfl⟩
  · rw [hv, writeMat_spec]
    exact retract u v A G hutil hA hG

