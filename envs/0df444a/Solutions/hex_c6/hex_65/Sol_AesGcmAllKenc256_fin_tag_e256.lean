-- Prove2me | solution 1 for AesGcmAllKenc256.fin_tag_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:55:34.748665+00:00
-- url     : https://prove2.me/submissions/11b29303-cc06-46fd-8052-24c188f06e2e

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_50.hex_0f.Def_Kd256B002
import Theorems.hex_b7.hex_93.Thm_AesGcmDebian_montReduce_clmul_twist_eq_mul

section
-- module Solutions.AesGcmKencD256.AllFw_Vec
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi']

theorem hi_lo_self (y : BitVec 128) : hi y ++ lo y = y := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [lo, hi, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem trunc64_eq_lo (v : BitVec 128) : v.truncate 64 = lo v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllGhash_Field
/-! # GHASH math for Debian OpenSSL `ghashv8-armx` (field facts ported from our AES-GCM pilot) -/

namespace AesGcmGh

open AesGcmDebian AesGcmAllFw
open Polynomial


theorem polyOf_succ (f : ℕ → Bool) (n : ℕ) :
    polyOf f (n + 1) = polyOf f n + if f n then X ^ n else 0 := by
  simp [polyOf, Finset.sum_range_succ]

theorem coeff_polyOf (f : ℕ → Bool) (n j : ℕ) :
    (polyOf f n).coeff j = if j < n ∧ f j then 1 else 0 := by
  simp only [polyOf, finsetSum_coeff]
  have e : ∀ x, (if f x = true then (X ^ x : (ZMod 2)[X]).coeff j else 0) =
      if j = x then (if f j then 1 else 0) else 0 := by
    intro x; by_cases h : j = x <;> simp [h, coeff_X_pow]
  simp only [apply_ite (fun p : (ZMod 2)[X] => p.coeff j), coeff_zero, e, Finset.sum_ite_eq,
    Finset.mem_range]
  by_cases h : j < n <;> simp [h]

theorem coeff_poly {n : ℕ} (v : BitVec n) (j : ℕ) : (poly v).coeff j = if v.getLsbD j then 1 else 0 := by
  rw [poly, coeff_polyOf]
  by_cases h : j < n
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge v j (by omega)]

theorem poly_xor {n : ℕ} (a b : BitVec n) : poly (a ^^^ b) = poly a + poly b := by
  ext j; simp only [coeff_poly, coeff_add, BitVec.getLsbD_xor]
  cases a.getLsbD j <;> cases b.getLsbD j <;> decide

theorem poly_zero {n : ℕ} : poly (0#n) = 0 := by
  ext j; simp [coeff_poly]

theorem poly_shift (b : BitVec 64) (i : ℕ) (hi : i < 65) :
    poly ((b.zeroExtend 128) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 128
    · have : ¬ j < i := by omega
      have h3 : j - i < 128 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_polyMul (a b : BitVec 64) : poly (Arm64.polyMul 64 a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 64 → poly ((List.range k).foldl (fun res i =>
      if a.getLsbD i then res ^^^ ((b.zeroExtend 128) <<< i) else res) 0#128) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero => intro; simp [polyOf, poly_zero]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shift b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 64 le_rfl

theorem two_eq_zero' : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

theorem coeff_phi (v : BitVec 128) (j : ℕ) : (phi v).coeff j = if v.getMsbD j then 1 else 0 := by
  rw [phi, coeff_polyOf]
  by_cases h : j < 128
  · simp [h]
  · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    simp [h, this]

theorem phi_xor (a b : BitVec 128) : phi (a ^^^ b) = phi a + phi b := by
  ext j; simp only [coeff_phi, coeff_add, BitVec.getMsbD_xor]
  cases a.getMsbD j <;> cases b.getMsbD j <;> decide

theorem phi_zero : phi 0#128 = 0 := by ext j; simp [coeff_phi]

theorem Pgcm_eq : Pgcm = X ^ 128 + X ^ 7 + X ^ 2 + X + 1 := by unfold Pgcm; rfl

theorem phi_shr (v : BitVec 128) :
    phi (v >>> 1) + (if v.getLsbD 0 then X ^ 128 else 0) = X * phi v := by
  ext j
  rcases j with _ | j
  · have e0 : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff 0 = 0 := by
      split <;> simp [coeff_X_pow]
    rw [coeff_add, e0]
    simp [coeff_phi, BitVec.getMsbD_ushiftRight]
  · rw [coeff_add, coeff_X_mul, coeff_phi, coeff_phi]
    simp only [BitVec.getMsbD_ushiftRight]
    by_cases h : j + 1 = 128
    · have hj : j = 127 := by omega
      subst hj
      have : v.getMsbD 127 = v.getLsbD 0 := by simp [BitVec.getMsbD_eq_getLsbD]
      rw [this]; cases hv : v.getLsbD 0 <;> simp [coeff_X_pow]
    · have e : (if v.getLsbD 0 = true then (X ^ 128 : (ZMod 2)[X]) else 0).coeff (j + 1) = 0 := by
        split <;> simp [coeff_X_pow, h]
      rw [e, add_zero]
      by_cases h2 : j + 1 < 128
      · simp [h2]
      · have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
        simp [this]

theorem Rc_bits : ∀ j < 128, Rc.getMsbD j = (j == 0 || j == 1 || j == 2 || j == 7) := by decide

theorem phi_R : phi Rc = 1 + X + X ^ 2 + X ^ 7 := by
  ext j
  rw [coeff_phi]
  simp only [coeff_add, coeff_one, coeff_X, coeff_X_pow]
  by_cases h : j < 128
  · rw [Rc_bits j h]
    by_cases h0 : j = 0
    · subst h0; decide
    by_cases h1 : j = 1
    · subst h1; decide
    by_cases h2 : j = 2
    · subst h2; decide
    by_cases h7 : j = 7
    · subst h7; decide
    simp [h0, h1, h2, h7, Ne.symm h1]
  · have : Rc.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
    have h' : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 ∧ j ≠ 7 ∧ 1 ≠ j := by omega
    rw [this]; simp [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2]

theorem Rc_eq : Rc = Sp80038D.R := rfl

theorem phi_vstep (v : BitVec 128) : phi (vstep v) = X * phi v + if v.getLsbD 0 then Pgcm else 0 := by
  have h := phi_shr v
  unfold vstep
  cases hv : v.getLsbD 0
  · simp only [hv] at h ⊢; simpa using h
  · simp only [hv, if_true] at h ⊢
    rw [phi_xor, phi_R, Pgcm_eq]
    generalize phi (v >>> 1) = a at h ⊢
    generalize phi v = b at h ⊢
    linear_combination h + (-X ^ 128) * two_eq_zero'

theorem ι_P : ι Pgcm = 0 := AdjoinRoot.mk_self

theorem ι_vstep (v : BitVec 128) : ι (phi (vstep v)) = ι X * ι (phi v) := by
  rw [phi_vstep]; split <;> simp [ι_P]

theorem gmul_inv (A Y : BitVec 128) : ∀ k, k ≤ 128 →
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).1) =
      ι (polyOf A.getMsbD k) * ι (phi Y) ∧
    ι (phi ((List.range k).foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      let (z, v) := zv
      (if A.getMsbD i then z ^^^ v else z,
       if v.getLsbD 0 then (v >>> 1) ^^^ Sp80038D.R else v >>> 1)) (0, Y)).2) =
      ι X ^ k * ι (phi Y) := by
  intro k
  induction k with
  | zero => intro; simp [polyOf, phi_zero]
  | succ k ih =>
    intro hk
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ _ (List.range k) = r at ih1 ih2 ⊢
    obtain ⟨z, v⟩ := r
    simp only at ih1 ih2 ⊢
    constructor
    · rw [polyOf_succ]
      split
      · rw [phi_xor, map_add, ih1, ih2, map_add, map_pow]; ring
      · rw [ih1, add_zero]
    · have := ι_vstep v
      unfold vstep at this; rw [← Rc_eq, this, ih2]; ring

theorem ι_mul (A Y : BitVec 128) :
    ι (phi (Sp80038D.mul A Y)) = ι (phi A) * ι (phi Y) :=
  (gmul_inv A Y 128 le_rfl).1

/-! ## twist -/


/-! ## injectivity -/

theorem natDegree_phi (v : BitVec 128) : (phi v).natDegree ≤ 127 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
  rw [coeff_phi]
  have : v.getMsbD j = false := by simp [BitVec.getMsbD_eq_getLsbD]; omega
  simp [this]

theorem natDegree_Pgcm : Pgcm.natDegree = 128 := by
  rw [Pgcm_eq]; compute_degree!

theorem phi_inj {a b : BitVec 128} (h : phi a = phi b) : a = b := by
  apply BitVec.eq_of_getMsbD_eq; intro j hj
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_phi] at this
  cases ha : a.getMsbD j <;> cases hb : b.getMsbD j <;> simp_all

set_option maxRecDepth 20000 in
theorem eq_of_ι_phi {a b : BitVec 128} (h : ι (phi a) = ι (phi b)) : a = b := by
  apply phi_inj
  rw [AdjoinRoot.mk_eq_mk] at h
  have h128 : Pgcm.natDegree = 128 := natDegree_Pgcm
  have h1 : (phi a - phi b).natDegree ≤ max (phi a).natDegree (phi b).natDegree := natDegree_sub_le _ _
  have h2 := natDegree_phi a
  have h3 := natDegree_phi b
  have hlt : (phi a - phi b).natDegree < Pgcm.natDegree := by omega
  have h0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt h hlt
  exact sub_eq_zero.mp h0


/-! ## The code side -/


theorem lo_xor (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [lo, hi]
theorem hi_xor (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmAllFw.hi, hi']

theorem poly_split (v : BitVec 128) : poly v = poly (lo v) + X ^ 64 * poly (hi v) := by
  ext j
  rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly, coeff_poly]
  simp only [lo, hi, BitVec.getLsbD_extractLsb']
  by_cases h1 : j < 64
  · have : ¬ 64 ≤ j := by omega
    simp [h1, this]
  · have h64 : 64 ≤ j := by omega
    by_cases h3 : j < 128
    · have : j - 64 < 64 := by omega
      have e : 64 + (j - 64) = j := by omega
      simp [h1, h64, this, e]
    · have : ¬ j - 64 < 64 := by omega
      simp [h1, h64, this, BitVec.getLsbD_of_ge v j (by omega)]


end AesGcmGh
end

section
-- module Solutions.AesGcmKencD256.AllGhash_Math
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmAllFw

theorem poly_inj {n : ℕ} {a b : BitVec n} (h : poly a = poly b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro j _
  have := congrArg (fun p => p.coeff j) h
  simp only [coeff_poly] at this
  cases ha : a.getLsbD j <;> cases hb : b.getLsbD j <;> simp_all

/-! ## `polyMul` -/

theorem pm_xor_left (a b c : BitVec 64) : pm (a ^^^ b) c = pm a c ^^^ pm b c := by
  apply poly_inj; simp only [pm, poly_polyMul, poly_xor, add_mul]

/-! ## `montReduce` is linear -/

theorem extract_xor {w : ℕ} (a b : BitVec w) (s n : ℕ) :
    (a ^^^ b).extractLsb' s n = a.extractLsb' s n ^^^ b.extractLsb' s n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem append_xor_append {n m : ℕ} (a b : BitVec n) (c d : BitVec m) :
    (a ^^^ b) ++ (c ^^^ d) = (a ++ c) ^^^ (b ++ d) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor]
  split <;> rfl

theorem montReduce_xor (P Q : BitVec 256) : montReduce (P ^^^ Q) = montReduce P ^^^ montReduce Q := by
  have p : ∀ a b c, Arm64.polyMul 64 (a ^^^ b) c = Arm64.polyMul 64 a c ^^^ Arm64.polyMul 64 b c :=
    pm_xor_left
  simp only [montReduce, extract_xor, append_xor_append, p]
  ac_rfl

/-! ## The Karatsuba form of a 256-bit product -/

theorem app_congr {n m : ℕ} {a a' : BitVec n} {b b' : BitVec m} (h : a = a') (h' : b = b') :
    a ++ b = a' ++ b' := by rw [h, h']

theorem K_xor (a b c a' b' c' : BitVec 128) :
    K (a ^^^ a') (b ^^^ b') (c ^^^ c') = K a b c ^^^ K a' b' c' := by
  unfold K
  rw [← append_xor_append, ← append_xor_append, ← append_xor_append]
  simp only [lo_xor, hi_xor]
  refine app_congr (app_congr ?_ ?_) (app_congr ?_ ?_) <;> ac_rfl

theorem poly_split256 (a b c d : BitVec 64) :
    poly ((a ++ b) ++ (c ++ d)) =
      poly d + X ^ 64 * poly c + X ^ 128 * poly b + X ^ 192 * poly a := by
  have key : ∀ (n m : ℕ) (u : BitVec n) (v : BitVec m), poly (u ++ v) = poly v + X ^ m * poly u := by
    intro n m u v
    ext j
    rw [coeff_add, coeff_X_pow_mul', coeff_poly, coeff_poly]
    simp only [BitVec.getLsbD_append]
    by_cases h : j < m
    · have : ¬ m ≤ j := by omega
      simp [h, this]
    · have h' : m ≤ j := by omega
      simp [h, h', coeff_poly, BitVec.getLsbD_of_ge v j (by omega)]
  rw [key, key, key]
  ring

theorem poly_shiftL (b : BitVec 128) (i : ℕ) (hi : i < 128) :
    poly ((b.zeroExtend 256) <<< i) = X ^ i * poly b := by
  ext j
  rw [coeff_X_pow_mul', coeff_poly]
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h1 : i ≤ j
  · rw [if_pos h1, coeff_poly]
    by_cases h2 : j < 256
    · have : ¬ j < i := by omega
      have h3 : j - i < 256 := by omega
      simp [h2, this, h3]
    · have : b.getLsbD (j - i) = false := BitVec.getLsbD_of_ge b _ (by omega)
      simp [h2, this]
  · have : j < i := by omega
    simp [h1, this]

theorem poly_clmul (a b : BitVec 128) : poly (clmul a b) = poly a * poly b := by
  have key : ∀ k, k ≤ 128 → poly ((List.range k).foldl (fun acc i =>
      if a.getLsbD i then acc ^^^ (b.zeroExtend 256 <<< i) else acc) (0 : BitVec 256)) =
      polyOf a.getLsbD k * poly b := by
    intro k
    induction k with
    | zero => intro; rw [List.range_zero, List.foldl_nil, show (0 : BitVec 256) = 0#256 from rfl,
                poly_zero]; simp [polyOf]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, polyOf_succ]
      split
      · rename_i h; rw [poly_xor, ih (by omega), poly_shiftL b k (by omega)]; ring
      · rename_i h; rw [ih (by omega)]; ring
  exact key 128 le_rfl

theorem clmul_comm (a b : BitVec 128) : clmul a b = clmul b a := by
  apply poly_inj; rw [poly_clmul, poly_clmul, mul_comm]

/-- Karatsuba: the three 64-bit products of `t` and `x` make up `clmul x t`. -/
theorem K_kara (x t : BitVec 128) (a b : BitVec 64) (ha : a = lo t ^^^ hi t) (hb : b = lo x ^^^ hi x) :
    K (pm (lo t) (lo x)) (pm (hi t) (hi x)) (pm a b) = clmul x t := by
  apply poly_inj
  subst ha hb
  rw [poly_clmul, K, poly_split256, poly_split x, poly_split t]
  have h1 := congrArg poly (rfl : pm (lo t) (lo x) = pm (lo t) (lo x))
  have eA : poly (pm (lo t) (lo x)) = poly (lo t) * poly (lo x) := poly_polyMul _ _
  have eB : poly (pm (hi t) (hi x)) = poly (hi t) * poly (hi x) := poly_polyMul _ _
  have eM : poly (pm (lo t ^^^ hi t) (lo x ^^^ hi x)) =
      (poly (lo t) + poly (hi t)) * (poly (lo x) + poly (hi x)) := by
    rw [pm, poly_polyMul, poly_xor, poly_xor]
  generalize pm (lo t) (lo x) = A at *
  generalize pm (hi t) (hi x) = B at *
  generalize pm (lo t ^^^ hi t) (lo x ^^^ hi x) = M at *
  rw [poly_split A] at eA
  rw [poly_split B] at eB
  rw [poly_split M] at eM
  simp only [poly_xor, lo_xor, hi_xor]
  generalize poly (lo A) = a0 at *
  generalize poly (hi A) = a1 at *
  generalize poly (lo B) = b0 at *
  generalize poly (hi B) = b1 at *
  generalize poly (lo M) = m0 at *
  generalize poly (hi M) = m1 at *
  generalize poly (lo x) = x0 at *
  generalize poly (hi x) = x1 at *
  generalize poly (lo t) = t0 at *
  generalize poly (hi t) = t1 at *
  linear_combination (norm := skip) eA * (1 + X ^ 64) + eB * (X ^ 128 + X ^ 64) + eM * X ^ 64
  ring_nf
  simp only [two_eq_zero', mul_zero, neg_zero, sub_zero, add_zero, zero_add, zero_sub]

/-! ## The field -/

theorem gm_comm (a b : BitVec 128) : Sp80038D.mul a b = Sp80038D.mul b a :=
  eq_of_ι_phi (by rw [ι_mul, ι_mul, mul_comm])

theorem gm_assoc (a b c : BitVec 128) :
    Sp80038D.mul (Sp80038D.mul a b) c = Sp80038D.mul a (Sp80038D.mul b c) :=
  eq_of_ι_phi (by rw [ι_mul, ι_mul, ι_mul, ι_mul, mul_assoc])

theorem gm_xor_left (a b c : BitVec 128) :
    Sp80038D.mul (a ^^^ b) c = Sp80038D.mul a c ^^^ Sp80038D.mul b c :=
  eq_of_ι_phi (by rw [phi_xor, map_add, ι_mul, ι_mul, ι_mul, phi_xor, map_add, add_mul])

theorem hpow_succ (H : BitVec 128) (k : ℕ) (hk : 1 ≤ k) :
    hpow H (k + 1) = Sp80038D.mul (hpow H k) H := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rfl

/-! ## Products against the twisted table -/

/-- One block against a twisted power. -/
theorem mont_pow (x H : BitVec 128) :
    montReduce (clmul x (twist H)) = Sp80038D.mul x H :=
  AesGcmDebian.montReduce_clmul_twist_eq_mul x H

/-! ## GHASH -/

end AesGcmGh
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw

theorem pmull_eq (a b : BitVec 128) : pmull a b = pm (lo a) (lo b) := by
  simp only [pmull, evalPmull, trunc64_eq_lo, pm]; rfl
theorem pmull2_eq (a b : BitVec 128) : pmull2 a b = pm (hi a) (hi b) := by
  simp only [pmull2, evalPmull, pm, hi]; rfl
theorem ext8_lohi (n m : BitVec 128) : ext8 n m = lo m ++ hi n := ext8_eq m n

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc_KdecCtr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmAllKencMath

open AesGcmDebian Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

/-- The block (SP 800-38D) held by the 16 bytes of the register value `v` is `v` with its bytes
reversed. -/
theorem blockOfBytes_leBytes (v : BitVec 128) :
    blockOfBytes (leBytes 16 v) =
      v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++
      v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8 ++
      v.extractLsb' 64 8 ++ v.extractLsb' 72 8 ++ v.extractLsb' 80 8 ++ v.extractLsb' 88 8 ++
      v.extractLsb' 96 8 ++ v.extractLsb' 104 8 ++ v.extractLsb' 112 8 ++ v.extractLsb' 120 8 := by
  have h : leBytes 16 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8,
      v.extractLsb' 56 8, v.extractLsb' 64 8, v.extractLsb' 72 8, v.extractLsb' 80 8,
      v.extractLsb' 88 8, v.extractLsb' 96 8, v.extractLsb' 104 8, v.extractLsb' 112 8,
      v.extractLsb' 120 8] := rfl
  rw [h]
  generalize v.extractLsb' 0 8 = a0, v.extractLsb' 8 8 = a1, v.extractLsb' 16 8 = a2,
    v.extractLsb' 24 8 = a3, v.extractLsb' 32 8 = a4, v.extractLsb' 40 8 = a5,
    v.extractLsb' 48 8 = a6, v.extractLsb' 56 8 = a7, v.extractLsb' 64 8 = a8,
    v.extractLsb' 72 8 = a9, v.extractLsb' 80 8 = a10, v.extractLsb' 88 8 = a11,
    v.extractLsb' 96 8 = a12, v.extractLsb' 104 8 = a13, v.extractLsb' 112 8 = a14,
    v.extractLsb' 120 8 = a15
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases i <;> simp

/-! ## GHASH over byte strings -/

theorem bytesOfBlock_blockOfBytes (bs : List (BitVec 8)) (h : bs.length = 16) :
    bytesOfBlock (blockOfBytes bs) = bs := by
  match bs, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    unfold bytesOfBlock
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hk : k < 16 := by simpa using hk2
    rw [List.getElem_map, List.getElem_range]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', blockOfBytes, List.foldl_cons, List.foldl_nil,
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    interval_cases k <;> interval_cases j <;> simp

/-! ## Aggregated GHASH -/

theorem G_agg (H Y a : BitVec 128) (cs : List (BitVec 128)) :
    G H Y (a :: cs) = aggSum H ((Y ^^^ a) :: cs) := by
  induction cs generalizing Y a with
  | nil => simp [G, aggSum, hpow]
  | cons b cs ih =>
    have e : G H Y (a :: b :: cs) = G H (Sp80038D.mul (Y ^^^ a) H) (b :: cs) := rfl
    rw [e, ih]
    simp only [aggSum, List.length_cons]
    rw [gm_xor_left, show hpow H (cs.length + 1 + 1) = Sp80038D.mul H (hpow H (cs.length + 1)) by
      rw [gm_comm]; exact hpow_succ H (cs.length + 1) (by omega), ← gm_assoc, BitVec.xor_assoc]

end AesGcmAllKencMath
end

section
-- module Solutions.AesGcmKencD256.AllKenc_KdecAgg
/-! # The eight-block GHASH of the unroll8 kernels

The kernels hold a block in a vector register with the halves swapped relative to `blockOfBytes`;
their three accumulators are, in terms of the blocks `x_j` and twisted powers `t_j`, `L = ⊕ lo x_j ⊗ lo t_j`
(register `v17`), `H = ⊕ hi x_j ⊗ hi t_j` (`v19`) and `M = ⊕ (kara x_j) ⊗ (kara t_j)` (`v18`).
`red8` is the reduction at `+0xad8 … +0xbbc` of the 128-bit kernel (and its copies). -/

namespace AesGcmAllKencMath

open AesGcmDebian AesGcmAllFw AesGcmGh Sp80038D

theorem red8_eq (L H M : BitVec 128) : red8 L H M = montReduce (K L H M) := by
  have hz : ∀ i : Nat, (K L H M).extractLsb' (64 * i) 64 = (K L H M).extractLsb' (64 * i) 64 := fun _ => rfl
  generalize hN : M ^^^ L ^^^ H = N
  have e4 : ∀ a b c d : BitVec 64,
      ((a ++ b) ++ (c ++ d)).extractLsb' 0 64 = d ∧ ((a ++ b) ++ (c ++ d)).extractLsb' 64 64 = c ∧
      ((a ++ b) ++ (c ++ d)).extractLsb' 128 64 = b ∧ ((a ++ b) ++ (c ++ d)).extractLsb' 192 64 = a := by
    intro a b c d
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
      rw [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and] <;>
      simp only [BitVec.getLsbD_append]
    · rw [if_pos (by omega), if_pos (by omega), Nat.zero_add]
    · rw [if_pos (by omega), if_neg (by omega), show 64 + i - 64 = i by omega]
    · rw [if_neg (by omega), if_pos (by omega), show 128 + i - (64 + 64) = i by omega]
    · rw [if_neg (by omega), if_neg (by omega), show 192 + i - (64 + 64) - 64 = i by omega]
  have zz := e4 (hi H) (lo H ^^^ hi N) (hi L ^^^ lo N) (lo L)
  have hKdef : K L H M = (hi H ++ (lo H ^^^ hi N)) ++ ((hi L ^^^ lo N) ++ lo L) := by
    unfold K; rw [hN]
  rw [← hKdef] at zz
  obtain ⟨z0, z1, z2, z3⟩ := zz
  unfold red8 montReduce
  simp only [Nat.mul_zero, Nat.mul_one, show 64 * 2 = 128 from rfl, show 64 * 3 = 192 from rfl,
    z0, z1, z2, z3, hN]
  show _ = _
  set P := pm (lo L) c64 with hP
  have hP' : Arm64.polyMul 64 (lo L) 0xc200000000000000#64 = P := rfl
  simp only [hP']
  have hT : N ^^^ P ^^^ swap64 L =
      ((lo L ++ (hi L ^^^ lo N)) ^^^ P) ^^^ (hi N ++ 0#64) := by
    unfold swap64
    rw [← hi_lo_self P]
    conv_lhs => rw [← hi_lo_self N]
    have e2 : ∀ a b c d e f : BitVec 64,
        (a ++ b) ^^^ (c ++ d) ^^^ (e ++ f) = (a ^^^ c ^^^ e) ++ (b ^^^ d ^^^ f) := by
      intro a b c d e f
      rw [append_xor_append (a ^^^ c), append_xor_append a]
    refine (e2 _ _ _ _ _ _).trans (Eq.trans ?_ (e2 _ _ _ _ _ _).symm)
    refine app_congr ?_ ?_
    · ac_rfl
    · rw [BitVec.xor_zero]; ac_rfl
  rw [hT]
  generalize (lo L ++ (hi L ^^^ lo N)) ^^^ P = T
  have hlo : lo (T ^^^ (hi N ++ 0#64)) = lo T := by
    rw [lo_xor, lo_append, BitVec.xor_zero]
  have hsw : swap64 (T ^^^ (hi N ++ 0#64)) = swap64 T ^^^ (0#64 ++ hi N) := by
    unfold swap64
    rw [hlo, hi_xor, hi_append, ← append_xor_append, BitVec.xor_zero]
  rw [hlo, hsw]
  have hH : H ^^^ (0#64 ++ hi N) = hi H ++ (lo H ^^^ hi N) := by
    conv_lhs => rw [← hi_lo_self H]
    rw [← append_xor_append, BitVec.xor_zero]
  show H ^^^ pm (lo T) c64 ^^^ (swap64 T ^^^ (0#64 ++ hi N)) =
    pm (lo T) c64 ^^^ swap64 T ^^^ (hi H ++ (lo H ^^^ hi N))
  rw [← hH]
  ac_rfl

theorem montReduce_acc (H : BitVec 128) (cs : List (BitVec 128)) :
    montReduce (K (accL H cs) (accH H cs) (accM H cs)) = aggSum H cs := by
  induction cs with
  | nil =>
    simp only [accL, accH, accM, aggSum]
    have hK : K (0 : BitVec 128) 0 0 = 0#256 := by
      have h := K_xor (0 : BitVec 128) 0 0 0 0 0
      rw [BitVec.xor_self, BitVec.xor_self] at h
      exact h
    rw [hK]
    have h := montReduce_xor 0#256 0#256
    rw [BitVec.xor_self, BitVec.xor_self] at h
    exact h
  | cons c cs ih =>
    simp only [accL, accH, accM, aggSum]
    refine (congrArg montReduce (K_xor _ _ _ _ _ _)).trans ((montReduce_xor _ _).trans ?_)
    refine congrArg₂ (· ^^^ ·) ?_ ih
    have h := K_kara (twist (hpow H (cs.length + 1))) c
      (lo c ^^^ hi c)
      (lo (twist (hpow H (cs.length + 1))) ^^^ hi (twist (hpow H (cs.length + 1)))) rfl rfl
    exact (congrArg montReduce h).trans
      ((congrArg montReduce (clmul_comm _ _)).trans (mont_pow c (hpow H (cs.length + 1))))

/-- **The kernels' aggregated GHASH.** Reducing the accumulators of the blocks `(Y ⊕ c) :: cs` (with
the powers `H^n … H^1`) gives GHASH continued from `Y` over `c :: cs`. -/
theorem red8_ghash (H Y c : BitVec 128) (cs : List (BitVec 128)) :
    red8 (accL H ((Y ^^^ c) :: cs)) (accH H ((Y ^^^ c) :: cs)) (accM H ((Y ^^^ c) :: cs)) =
      G H Y (c :: cs) := by
  rw [red8_eq, montReduce_acc, G_agg]

end AesGcmAllKencMath
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes14` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

theorem revD_eq (d : BitVec 64) : AesGcmAllFw.revD d = byteRev64 d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [AesGcmAllFw.revD, List.range', -BitVec.getLsbD_eq_getElem]
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-- The register `swap64 (rev64 v)` is the GCM block of the bytes of `v`. -/
theorem swap_rev64 (v : BitVec 128) :
    swap64 (AesGcmAllFw.rev64 v) = blockOfBytes (leBytes 16 v) := by
  rw [AesGcmAllKencMath.blockOfBytes_leBytes]
  unfold swap64 AesGcmAllFw.rev64
  rw [lo_append, hi_append, revD_eq, revD_eq]
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth]
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

/-! ## The counter -/

/-! ## The cipher -/

/-! ## The table -/

theorem red8_kdec (L H M : BitVec 128) : red8 AesGcmGh.c64 L H M = AesGcmAllKencMath.red8 L H M := rfl

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlMath
/-! # Math for the tail `+0xbe0 … +0xf24` of the 256-bit encrypt kernel

Lane lemmas for the Karatsuba products of the tail stages, the counter decrement `sub4s`, the
partial GHASH sums over the tail blocks (`sL`, `sH`, `sM`) and their reduction, GHASH over `r`
output blocks, and memory facts for single 128-bit stores. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

/-! ## Lanes -/

theorem lo_setLane0 (d e : BitVec 128) : lo (setLane d 0 e) = lo e := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [lo, setLane, this, Nat.zero_mul, BitVec.shiftLeft_zero, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one]
  simp [hi', show i < 128 by omega]

theorem lo_lane1 (x : BitVec 128) : lo (getSimdLane x 64 1) = hi x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have : ((1#128 <<< 64) - 1#128) = BitVec.ofNat 128 (2 ^ 64 - 1) := by decide
  simp only [lo, hi, getSimdLane, this, Nat.one_mul, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one,
    BitVec.getLsbD_ushiftRight]
  simp [hi', show i < 128 by omega]

theorem lo_xor8 (a b : BitVec 128) : lo (xor8 a b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [lo, xor8, hi', show i < 128 by omega]

theorem lo_swap (x : BitVec 128) : lo (swap64 x) = hi x := lo_append _ _
theorem hi_swap (x : BitVec 128) : hi (swap64 x) = lo x := hi_append _ _

theorem swap_swap (a : BitVec 128) : swap64 (swap64 a) = a := by
  unfold swap64; rw [lo_append, hi_append, hi_lo_self]

theorem ext8_self (a : BitVec 128) : ext8 a a = swap64 a := ext8_lohi a a

/-! ## The products of a tail stage, `x = rev64 v9 ^ t0`, `c = swap64 x` -/

theorem tl_L (x T : BitVec 128) : pmull2 x (ext8 T T) = pm (lo (swap64 x)) (lo T) := by
  rw [pmull2_eq, ext8_self, lo_swap, hi_swap]
theorem tl_H (x T : BitVec 128) : pmull x (ext8 T T) = pm (hi (swap64 x)) (hi T) := by
  rw [pmull_eq, ext8_self, lo_swap, hi_swap]

theorem lo_midX (w x : BitVec 128) :
    lo (xor8 (setLane w 0 (getSimdLane x 64 1)) x) = lo (swap64 x) ^^^ hi (swap64 x) := by
  rw [lo_xor8, lo_setLane0, lo_lane1, lo_swap, hi_swap]

theorem tl_Mlo (w x K : BitVec 128) :
    pmull (xor8 (setLane w 0 (getSimdLane x 64 1)) x) K =
      pm (lo (swap64 x) ^^^ hi (swap64 x)) (lo K) := by
  rw [pmull_eq, lo_midX]

/-! ## The counter decrement of the cascade -/

/-! ## Partial GHASH sums over the tail blocks

Tail block `q` (of `r`) is multiplied by `H^(r-q)`; `sL`, `sH`, `sM` are the three Karatsuba
accumulators after the first `q` blocks (registers `v17`, `v19`, `v18`). -/

theorem xz0 (x : BitVec 128) : x ^^^ 0 = x := BitVec.xor_zero
theorem zx0 (x : BitVec 128) : 0 ^^^ x = x := BitVec.zero_xor

theorem range'_cons (q n : Nat) : List.range' q (n + 1) = q :: List.range' (q + 1) n := rfl

theorem sL_acc (H : BitVec 128) (r : Nat) (c : Nat → BitVec 128) :
    ∀ q, q ≤ r → sL H r c q ^^^ AesGcmAllKencMath.accL H ((List.range' q (r - q)).map c) =
      AesGcmAllKencMath.accL H ((List.range r).map c)
  | 0, _ => by rw [sL, zx0, Nat.sub_zero, List.range_eq_range']
  | q + 1, h => by
    have ih := sL_acc H r c q (by omega)
    rw [show r - q = (r - (q + 1)) + 1 by omega, range'_cons, List.map_cons,
      AesGcmAllKencMath.accL, List.length_map, List.length_range'] at ih
    rw [sL, BitVec.xor_assoc, ← ih, show r - (q + 1) + 1 = r - q by omega]
theorem sH_acc (H : BitVec 128) (r : Nat) (c : Nat → BitVec 128) :
    ∀ q, q ≤ r → sH H r c q ^^^ AesGcmAllKencMath.accH H ((List.range' q (r - q)).map c) =
      AesGcmAllKencMath.accH H ((List.range r).map c)
  | 0, _ => by rw [sH, zx0, Nat.sub_zero, List.range_eq_range']
  | q + 1, h => by
    have ih := sH_acc H r c q (by omega)
    rw [show r - q = (r - (q + 1)) + 1 by omega, range'_cons, List.map_cons,
      AesGcmAllKencMath.accH, List.length_map, List.length_range'] at ih
    rw [sH, BitVec.xor_assoc, ← ih, show r - (q + 1) + 1 = r - q by omega]
theorem sM_acc (H : BitVec 128) (r : Nat) (c : Nat → BitVec 128) :
    ∀ q, q ≤ r → sM H r c q ^^^ AesGcmAllKencMath.accM H ((List.range' q (r - q)).map c) =
      AesGcmAllKencMath.accM H ((List.range r).map c)
  | 0, _ => by rw [sM, zx0, Nat.sub_zero, List.range_eq_range']
  | q + 1, h => by
    have ih := sM_acc H r c q (by omega)
    rw [show r - q = (r - (q + 1)) + 1 by omega, range'_cons, List.map_cons,
      AesGcmAllKencMath.accM, List.length_map, List.length_range'] at ih
    rw [sM, BitVec.xor_assoc, ← ih, show r - (q + 1) + 1 = r - q by omega]

/-- **The tail's GHASH.** Reducing the three sums over all `r` tail blocks continues GHASH from
`Y` over the blocks `b 0 … b (r-1)`. -/
theorem tail_red (H Y : BitVec 128) (b : Nat → BitVec 128) (r : Nat) (hr : 1 ≤ r) :
    red8 AesGcmGh.c64 (sL H r (tblk Y b) r) (sH H r (tblk Y b) r) (sM H r (tblk Y b) r) =
      G H Y ((List.range r).map b) := by
  have eL := sL_acc H r (tblk Y b) r le_rfl
  have eH := sH_acc H r (tblk Y b) r le_rfl
  have eM := sM_acc H r (tblk Y b) r le_rfl
  rw [Nat.sub_self, List.range'_zero, List.map_nil, AesGcmAllKencMath.accL, xz0] at eL
  rw [Nat.sub_self, List.range'_zero, List.map_nil, AesGcmAllKencMath.accH, xz0] at eH
  rw [Nat.sub_self, List.range'_zero, List.map_nil, AesGcmAllKencMath.accM, xz0] at eM
  rw [eL, eH, eM, red8_kdec]
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have e1 : (List.range (n + 1)).map (tblk Y b) = (Y ^^^ b 0) :: (List.range n).map (fun i => b (i + 1)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    all_goals (try simp [tblk])
  have e2 : (List.range (n + 1)).map b = b 0 :: (List.range n).map (fun i => b (i + 1)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; try rfl
  rw [e1, e2, AesGcmAllKencMath.red8_ghash]

/-! ## Memory -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_TlFinM
/-! # The end segment `+0xe7c … +0xf24` (`less_than_1`) in named form

`fmaskOf`: the last-block mask (all ones for whole blocks); `finRed`: the last GHASH block and
the reduction, as the segment computes them. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197
open AesGcmAllKenc256.T

theorem byteRev64_byteRev64 (d : BitVec 64) : byteRev64 (byteRev64 d) = d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [byteRev64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

theorem rev64_rev64 (v : BitVec 128) : AesGcmAllFw.rev64 (AesGcmAllFw.rev64 v) = v := by
  have e : ∀ w : BitVec 128, AesGcmAllFw.rev64 w = byteRev64 (hi w) ++ byteRev64 (lo w) := by
    intro w; unfold AesGcmAllFw.rev64; rw [revD_eq, revD_eq, trunc64_eq_lo]; rfl
  rw [e, e, hi_append, lo_append, byteRev64_byteRev64, byteRev64_byteRev64, hi_lo_self]

/-- The stored tag. -/
theorem xi_bytes (Y : BitVec 128) :
    leBytes 16 (AesGcmAllFw.rev64 (swap64 Y)) = bytesOfBlock Y := by
  have h := swap_rev64 (AesGcmAllFw.rev64 (swap64 Y))
  rw [rev64_rev64, swap_swap] at h
  conv_rhs => rw [h]
  rw [AesGcmAllKencMath.bytesOfBlock_blockOfBytes _ (by simp [leBytes])]

/-- `finRed` is the reduction of the sums with the last block added. -/
theorem finRed_red (b t0 L M Hh T k12 cc : BitVec 128) :
    finRed b t0 L M Hh T k12 cc =
      AesGcmAllFw.rev64 (swap64 (red8 (lo cc)
        (L ^^^ pm (lo (swap64 (AesGcmAllFw.rev64 b ^^^ t0))) (lo T))
        (Hh ^^^ pm (hi (swap64 (AesGcmAllFw.rev64 b ^^^ t0))) (hi T))
        (M ^^^ pm (lo (swap64 (AesGcmAllFw.rev64 b ^^^ t0)) ^^^ hi (swap64 (AesGcmAllFw.rev64 b ^^^ t0)))
          (lo k12)))) := by
  unfold finRed red8
  simp only [tl_L, tl_H, tl_Mlo]
  simp only [pmull_eq, ext8_self]

/-- **The last stage's GHASH**: the tag stored at `+0xf1c`. -/
theorem fin_tag_e256_oai (H Y : BitVec 128) (bb : Nat → BitVec 128) (r : Nat) (hr : 1 ≤ r)
    (b t0 L M Hh T k12 cc : BitVec 128)
    (hc : swap64 (AesGcmAllFw.rev64 b ^^^ t0) = tblk Y bb (r - 1))
    (hL : L = sL H r (tblk Y bb) (r - 1)) (hH : Hh = sH H r (tblk Y bb) (r - 1))
    (hM : M = sM H r (tblk Y bb) (r - 1)) (hT : T = twist (hpow H 1))
    (hk : lo k12 = lo (twist (hpow H 1)) ^^^ hi (twist (hpow H 1))) (hcc : lo cc = AesGcmGh.c64) :
    leBytes 16 (finRed b t0 L M Hh T k12 cc) = bytesOfBlock (G H Y ((List.range r).map bb)) := by
  rw [finRed_red, hc, hL, hH, hM, hT, hk, hcc, ← tail_red H Y bb r hr]
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rw [show n + 1 - 1 = n by omega, xi_bytes]
  simp only [sL, sH, sM, show n + 1 - n = 1 by omega]

end AesGcmAllKenc256
end

theorem solution : type_of% @AesGcmAllKenc256.fin_tag_e256_oai := @AesGcmAllKenc256.fin_tag_e256_oai
