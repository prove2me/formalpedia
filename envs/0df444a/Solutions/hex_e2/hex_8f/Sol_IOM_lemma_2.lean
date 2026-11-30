-- Prove2me | solution 1 for IOM.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T15:29:41.299275+00:00
-- url     : https://prove2.me/submissions/801cc2f6-0bf8-43ce-84f5-731754161fdd

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Theorems.hex_9d.hex_68.Thm_IOM_gcmPoly_irreducible
import Theorems.hex_d8.hex_12.Thm_IOM_ghash_nil_eq_sum
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Set.Finite.List

set_option maxRecDepth 100000

namespace IOM.L2

open IOM

variable {α : Type*}

/-! ## chunks -/

/-- Specification of `toChunks`. -/
def ch (n : ℕ) (l : List α) : List (List α) :=
  if h : l = [] ∨ n = 0 then (if l = [] then [] else [l]) else l.take n :: ch n (l.drop n)
termination_by l.length
decreasing_by
  simp only [not_or] at h
  have : l ≠ [] := h.1
  have : 0 < l.length := List.length_pos_iff.mpr this
  simp; omega

theorem ch_eq (n : ℕ) (hn : 0 < n) (l : List α) (hl : l ≠ []) : ch n l = l.take n :: ch n (l.drop n) := by
  rw [ch]; simp [hl, hn.ne']

theorem ch_nil (n : ℕ) : ch n ([] : List α) = [] := by rw [ch]; simp

theorem go_eq (n : ℕ) (hn : 0 < n) (xs : List α) :
    ∀ (acc1 : Array α) (acc2 : Array (List α)), 0 < acc1.size → acc1.size ≤ n →
      List.toChunks.go n xs acc1 acc2 = acc2.toList ++ ch n (acc1.toList ++ xs) := by
  induction xs with
  | nil =>
    intro acc1 acc2 h1 h2
    simp only [List.toChunks.go, List.append_nil, Array.toList_push]
    have hne : acc1.toList ≠ [] := List.ne_nil_of_length_pos (by simpa using h1)
    rw [ch_eq n hn _ hne]
    have h3 : acc1.toList.length ≤ n := by simpa using h2
    rw [List.take_of_length_le h3, List.drop_of_length_le h3, ch_nil]
  | cons x xs ih =>
    intro acc1 acc2 h1 h2
    simp only [List.toChunks.go]
    by_cases hs : acc1.size = n
    · have hb : (acc1.size == n) = true := by simpa using hs
      simp only [hb, if_true]
      rw [ih _ _ (by simp) (by simp; omega)]
      have hne : acc1.toList ++ x :: xs ≠ [] := by simp
      rw [ch_eq n hn _ hne]
      have h3 : acc1.toList.length = n := by simpa using hs
      have e1 : (acc1.toList ++ x :: xs).take n = acc1.toList := by
        rw [List.take_append_of_le_length (by omega)]; exact List.take_of_length_le (le_of_eq h3)
      have h4 : (acc1.toList ++ x :: xs).drop n = x :: xs := by
        rw [List.drop_append_of_le_length (by omega)]; simp [h3]
      rw [e1, h4]; simp
    · have hb : (acc1.size == n) = false := by simpa using hs
      simp only [hb]
      have hsz : (acc1.push x).size ≤ n := by simp; omega
      rw [ih _ _ (by simp) hsz]
      simp

theorem toChunks_eq (n : ℕ) (hn : 0 < n) (l : List α) : l.toChunks n = ch n l := by
  cases l with
  | nil => simp [List.toChunks, ch_nil]
  | cons x xs =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    show List.toChunks.go (n+1) xs #[x] #[] = _
    rw [go_eq (n+1) hn xs _ _ (by simp) (by simp)]
    simp

theorem ch_spec (n : ℕ) (hn : 0 < n) : ∀ (m : ℕ) (l : List α), l.length = n * m →
    (ch n l).length = m ∧ (∀ c ∈ ch n l, c.length = n) ∧ (ch n l).flatten = l := by
  intro m
  induction m with
  | zero => intro l hl; simp at hl; subst hl; simp [ch_nil]
  | succ m ih =>
    intro l hl
    have hne : l ≠ [] := by intro h; subst h; simp at hl; omega
    rw [ch_eq n hn l hne]
    have hd : (l.drop n).length = n * m := by simp [hl, Nat.mul_succ]
    obtain ⟨h1, h2, h3⟩ := ih _ hd
    have ht : (l.take n).length = n := by simp [hl, Nat.mul_succ]
    refine ⟨by simp [h1], ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ht
      · exact h2 c hc
    · simp [h3]


/-! ## int, str, blocks -/

theorem foldl_int (l : Bits) (acc : ℕ) :
    l.foldl (fun acc b => 2 * acc + b.toNat) acc = acc * 2 ^ l.length + int l := by
  induction l generalizing acc with
  | nil => simp [int]
  | cons b t ih =>
    have h1 : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
      unfold int
      simp only [List.foldl_cons]
      rw [ih, ih]; simp
    rw [List.foldl_cons, ih, h1]; simp only [List.length_cons, pow_succ]
    have : 2 * acc * 2 ^ t.length = acc * (2 ^ t.length * 2) := by ring
    ring

theorem int_cons (b : Bool) (t : Bits) : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
  unfold int
  simp only [List.foldl_cons]
  rw [foldl_int]; simp [int]

theorem int_lt (l : Bits) : int l < 2 ^ l.length := by
  induction l with
  | nil => simp [int]
  | cons b t ih =>
    rw [int_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem int_testBit (l : Bits) : ∀ i (hi : i < l.length),
    (int l).testBit (l.length - 1 - i) = l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons b t ih =>
    intro i hi
    have hlt := int_lt t
    rw [int_cons, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    simp only [List.length_cons]
    cases i with
    | zero =>
      have : ¬ (t.length + 1 - 1 - 0 < t.length) := by omega
      rw [if_neg this]
      have : t.length + 1 - 1 - 0 - t.length = 0 := by omega
      rw [this]; cases b <;> simp
    | succ k =>
      have h1 : t.length + 1 - 1 - (k + 1) < t.length := by simp at hi; omega
      rw [if_pos h1]
      have := ih k (by simp at hi; omega)
      have e : t.length + 1 - 1 - (k + 1) = t.length - 1 - k := by omega
      have e' : t.length - (k + 1) = t.length - 1 - k := by omega
      simpa [e, e'] using this

theorem int_inj (a b : Bits) (hl : a.length = b.length) (h : int a = int b) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have e1 := int_testBit a i h1
  have e2 := int_testBit b i h2
  rw [← e1, ← e2, h, hl]

theorem length_str (ℓ a : ℕ) : (str ℓ a).length = ℓ := by simp [str]

theorem getElem_str (ℓ a i : ℕ) (hi : i < (str ℓ a).length) :
    (str ℓ a)[i] = a.testBit (ℓ - 1 - i) := by
  simp [str]

theorem int_str (ℓ a : ℕ) : int (str ℓ a) = a % 2 ^ ℓ := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < ℓ
  · have h1 : ℓ - 1 - k < (str ℓ a).length := by rw [length_str]; omega
    have := int_testBit (str ℓ a) (ℓ - 1 - k) h1
    rw [length_str, getElem_str] at this
    have e : ℓ - 1 - (ℓ - 1 - k) = k := by omega
    rw [e] at this
    rw [this]; simp [hk]
  · have := int_lt (str ℓ a)
    rw [length_str] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hk]

theorem length_toBits (x : Block) : x.toBits.length = 128 := by unfold Block.toBits; exact List.length_ofFn

theorem getElem_toBits (x : Block) (i : ℕ) (hi : i < x.toBits.length) :
    x.toBits[i] = x.getMsbD i := by
  change (List.ofFn fun i : Fin 128 => x.getMsbD i)[i]'hi = _
  exact List.getElem_ofFn ..

theorem int_toBits (x : Block) : int x.toBits = x.toNat := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 128
  · have h1 : 127 - k < x.toBits.length := by rw [length_toBits]; omega
    have := int_testBit x.toBits (127 - k) h1
    rw [length_toBits, getElem_toBits, BitVec.getMsbD_eq_getLsbD] at this
    have e : 128 - 1 - (127 - k) = k := by omega
    rw [e] at this
    rw [this]
    have h128 : 127 - k < 128 := by omega
    simp [h128]
    rfl
  · have := int_lt x.toBits
    rw [length_toBits] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))]

theorem ofBits_toBits (x : Block) : Block.ofBits x.toBits = x := by
  unfold Block.ofBits
  rw [int_toBits]; simp

theorem toBits_ofBits (X : Bits) (hX : X.length = 128) : (Block.ofBits X).toBits = X := by
  apply int_inj _ _ (by rw [length_toBits, hX])
  rw [int_toBits]
  unfold Block.ofBits
  simp only [BitVec.toNat_ofNat]
  have := int_lt X
  rw [hX] at this
  exact Nat.mod_eq_of_lt this

theorem toBits_inj (x y : Block) (h : x.toBits = y.toBits) : x = y := by
  rw [← ofBits_toBits x, h, ofBits_toBits]

theorem length_xorBits (X Y : Bits) : (xorBits X Y).length = min X.length Y.length := by
  simp [xorBits]

theorem toBits_xor (x y : Block) : (x ^^^ y).toBits = xorBits x.toBits y.toBits := by
  apply List.ext_getElem
  · rw [length_toBits, length_xorBits, length_toBits, length_toBits]; simp
  · intro i h1 h2
    simp only [xorBits, List.getElem_zipWith, getElem_toBits, BitVec.getMsbD_xor]

/-! ## inc -/

theorem msb_len (X : Bits) (hX : X.length = 128) : (msb 96 X).length = 96 := by
  simp [msb, hX]

theorem lsb_len (X : Bits) (hX : X.length = 128) : (lsb 32 X).length = 32 := by
  simp [lsb, hX]

theorem msb_lsb (X : Bits) (hX : X.length = 128) : msb 96 X ++ lsb 32 X = X := by
  unfold msb lsb
  rw [hX]
  exact List.take_append_drop 96 X

theorem str_int (y : Bits) (hy : y.length = 32) : str 32 (int y) = y := by
  apply int_inj _ _ (by rw [length_str, hy])
  rw [int_str]
  have := int_lt y
  rw [hy] at this
  exact Nat.mod_eq_of_lt this

theorem msb_append (A B : Bits) (hA : A.length = 96) : msb 96 (A ++ B) = A := by
  simp [msb, hA]

theorem lsb_append (A B : Bits) (hB : B.length = 32) (hA : A.length = 96) : lsb 32 (A ++ B) = B := by
  unfold lsb
  simp [hA, hB]

theorem inc_iterate (X : Block) (k : ℕ) :
    inc^[k] X = Block.ofBits (msb 96 X.toBits ++
      str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)) := by
  have hA : (msb 96 X.toBits).length = 96 := msb_len _ (length_toBits X)
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id, Nat.add_zero]
    have := int_lt (lsb 32 X.toBits)
    rw [lsb_len _ (length_toBits X)] at this
    rw [Nat.mod_eq_of_lt this, str_int _ (lsb_len _ (length_toBits X)), msb_lsb _ (length_toBits X),
      ofBits_toBits]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold inc
    have hl : (msb 96 X.toBits ++ str 32 ((int (lsb 32 X.toBits) + k) % 2 ^ 32)).length = 128 := by
      simp [hA, length_str]
    rw [toBits_ofBits _ hl, msb_append _ _ hA, lsb_append _ _ (length_str _ _) hA, int_str]
    congr 3
    omega

/-! ## the collision set -/

theorem xorBits_comm (X Y : Bits) : xorBits X Y = xorBits Y X := by
  unfold xorBits
  induction X generalizing Y with
  | nil => cases Y <;> simp
  | cons a t ih =>
    cases Y with
    | nil => simp
    | cons b u => simp only [List.zipWith_cons_cons, ih u]; cases a <;> cases b <;> rfl

theorem xorBits_append (A B A' B' : Bits) (h : A.length = A'.length) :
    xorBits (A ++ B) (A' ++ B') = xorBits A A' ++ xorBits B B' := by
  unfold xorBits
  exact List.zipWith_append h

theorem xorBits_self (A : Bits) : xorBits A A = zeros A.length := by
  unfold xorBits zeros
  induction A with
  | nil => simp
  | cons a t ih => simp only [List.zipWith_cons_cons, ih, List.length_cons, List.replicate_succ]; cases a <;> rfl

theorem coll_xor (G H : Block) (r : ℕ) (hc : inc^[r] G ^^^ H = 0) :
    ∃ Y : Bits, Y.length = 32 ∧
      G ^^^ H = Block.ofBits (zeros 96 ++ xorBits (str 32 ((int Y + r) % 2 ^ 32)) Y) := by
  refine ⟨lsb 32 G.toBits, lsb_len _ (length_toBits G), ?_⟩
  have hH : H = inc^[r] G := (BitVec.xor_eq_zero_iff.mp hc).symm
  have hA : (msb 96 G.toBits).length = 96 := msb_len _ (length_toBits G)
  have hS : (str 32 ((int (lsb 32 G.toBits) + r) % 2 ^ 32)).length = 32 := length_str _ _
  have hY : (lsb 32 G.toBits).length = 32 := lsb_len _ (length_toBits G)
  apply toBits_inj
  rw [toBits_xor, hH, inc_iterate]
  have hG : G.toBits = msb 96 G.toBits ++ lsb 32 G.toBits := (msb_lsb _ (length_toBits G)).symm
  set A := msb 96 G.toBits with hAdef
  set Y := lsb 32 G.toBits with hYdef
  set S := str 32 ((int Y + r) % 2 ^ 32) with hSdef
  have hl : (A ++ S).length = 128 := by rw [List.length_append, hA, hS]
  have hl2 : (zeros 96 ++ xorBits S Y).length = 128 := by
    rw [List.length_append, length_xorBits, hS, hY]; simp [zeros]
  rw [toBits_ofBits _ hl, toBits_ofBits _ hl2]
  nth_rewrite 1 [hG]
  rw [xorBits_append _ _ _ _ rfl, xorBits_self, hA, xorBits_comm]

/-! ## polynomials -/

open Polynomial

theorem coeff_toPoly (a : Block) (k : ℕ) :
    (toPoly a).coeff k = if k < 128 ∧ a.getMsbD k = true then 1 else 0 := by
  unfold toPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < 128
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · by_cases hb : a.getMsbD k = true <;> simp [hb, hk]
    · intro j _ hj
      have : k ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      by_cases hb : a.getMsbD j = true <;> simp [hb, Polynomial.coeff_X_pow, this]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro j _
      have : k ≠ (j : ℕ) := by have := j.2; omega
      by_cases hb : a.getMsbD j = true <;> simp [hb, Polynomial.coeff_X_pow, this]

theorem toPoly_xor (a b : Block) : toPoly (a ^^^ b) = toPoly a + toPoly b := by
  ext k
  rw [Polynomial.coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, BitVec.getMsbD_xor]
  by_cases hk : k < 128
  · cases h1 : a.getMsbD k <;> cases h2 : b.getMsbD k <;> simp [hk] <;> decide
  · simp [hk]

theorem toPoly_zero : toPoly 0 = 0 := by
  ext k; rw [coeff_toPoly]; simp


theorem sum_testBit (c : ℕ → Bool) (n : ℕ) :
    ∀ j, (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0).testBit j =
      (decide (j < n) && c (n - 1 - j)) := by
  induction n with
  | zero => intro j; simp
  | succ n ih =>
    have hs : (∑ i ∈ Finset.range (n + 1), if c i = true then 2 ^ (n + 1 - 1 - i) else 0) =
        2 * (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0) +
          (if c n = true then 1 else 0) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have : ∀ i ∈ Finset.range n, (if c i = true then 2 ^ (n + 1 - 1 - i) else 0) =
          2 * (if c i = true then 2 ^ (n - 1 - i) else 0) := by
        intro i hi
        have hi := Finset.mem_range.mp hi
        have : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
        rw [this, pow_succ]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl this]
      simp
    rw [hs]
    intro j
    cases j with
    | zero =>
      rw [Nat.testBit_zero]
      cases hc : c n <;> simp [hc, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ]
      have : (2 * (∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0) +
          (if c n = true then 1 else 0)) / 2 =
          ∑ i ∈ Finset.range n, if c i = true then 2 ^ (n - 1 - i) else 0 := by
        split_ifs <;> omega
      rw [this, ih j]
      have e : n + 1 - 1 - (j + 1) = n - 1 - j := by omega
      rw [e]
      by_cases h : j < n <;> simp [h]

theorem getMsbD_ofPoly (f : (ZMod 2)[X]) (i : ℕ) (hi : i < 128) :
    (ofPoly f).getMsbD i = decide (f.coeff i = 1) := by
  unfold ofPoly
  rw [BitVec.getMsbD_eq_getLsbD]
  simp only [BitVec.getLsbD_ofNat]
  have h1 := sum_testBit (fun i => decide (f.coeff i = 1)) 128 (127 - i)
  rw [← Fin.sum_univ_eq_sum_range (fun i => if decide (f.coeff i = 1) = true then 2 ^ (128 - 1 - i) else 0)] at h1
  simp only [decide_eq_true_eq] at h1
  have e : 128 - 1 - (127 - i) = i := by omega
  have e2 : (fun i : Fin 128 => if f.coeff i = 1 then 2 ^ (128 - 1 - (i : ℕ)) else 0) =
      (fun i : Fin 128 => if f.coeff i = 1 then 2 ^ (127 - (i : ℕ)) else 0) := by
    funext i; rfl
  rw [e2] at h1
  have h127 : 127 - i < 128 := by omega
  simp [hi, h127] at h1 ⊢
  rw [h1]
  simp
  rw [show 127 - (127 - i) = i by omega]


theorem zmod2_eq (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

theorem toPoly_ofPoly (f : (ZMod 2)[X]) (hf : f.degree < 128) : toPoly (ofPoly f) = f := by
  ext k
  rw [coeff_toPoly]
  by_cases hk : k < 128
  · rw [getMsbD_ofPoly f k hk]
    rcases zmod2_eq (f.coeff k) with h | h <;> simp [h, hk]
  · have : f.coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_degree_lt
      refine lt_of_lt_of_le hf ?_
      exact_mod_cast (not_lt.mp hk)
    simp [hk, this]


/-! ## the field model -/

instance factIrr : Fact (Irreducible gcmPoly) := ⟨IOM.gcmPoly_irreducible⟩

abbrev K := AdjoinRoot gcmPoly

noncomputable def φ (a : Block) : K := AdjoinRoot.mk gcmPoly (toPoly a)

theorem gcmPoly_monic : gcmPoly.Monic := by
  unfold gcmPoly
  monicity!

theorem gcmPoly_natDegree : gcmPoly.natDegree = 128 := by
  unfold gcmPoly
  compute_degree!

theorem gcmPoly_degree : gcmPoly.degree = 128 := by
  rw [Polynomial.degree_eq_natDegree gcmPoly_monic.ne_zero, gcmPoly_natDegree]; rfl

theorem φ_xor (a b : Block) : φ (a ^^^ b) = φ a + φ b := by
  unfold φ; rw [toPoly_xor, map_add]

theorem φ_zero : φ 0 = 0 := by
  unfold φ; rw [toPoly_zero, map_zero]

theorem φ_inj (a b : Block) (h : φ a = φ b) : a = b := by
  unfold φ at h
  rw [AdjoinRoot.mk_eq_mk] at h
  have hd : (toPoly a - toPoly b).degree < gcmPoly.degree := by
    rw [gcmPoly_degree]
    have := (Polynomial.degree_lt_iff_coeff_zero (toPoly a - toPoly b) 128).mpr (by
      intro m hm
      have hm' : ¬ m < 128 := by omega
      rw [Polynomial.coeff_sub, coeff_toPoly, coeff_toPoly]; simp [hm'])
    simpa using this
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt h hd
  have h1 : toPoly a = toPoly b := sub_eq_zero.mp h0
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have := congrArg (fun p => p.coeff i) h1
  simp only [coeff_toPoly, hi, true_and] at this
  cases ha : a.getMsbD i <;> cases hb : b.getMsbD i <;> simp_all

theorem φ_ne_zero (a : Block) (h : a ≠ 0) : φ a ≠ 0 := by
  intro h0
  exact h (φ_inj a 0 (by rw [h0, φ_zero]))

theorem φ_gmul (a b : Block) : φ (gmul a b) = φ a * φ b := by
  unfold gmul φ
  have hd : ((toPoly a * toPoly b) %ₘ gcmPoly).degree < 128 := by
    have := Polynomial.degree_modByMonic_lt (toPoly a * toPoly b) gcmPoly_monic
    rwa [gcmPoly_degree] at this
  rw [toPoly_ofPoly _ hd]
  have : AdjoinRoot.mk gcmPoly ((toPoly a * toPoly b) %ₘ gcmPoly) =
      AdjoinRoot.mk gcmPoly (toPoly a * toPoly b) := by
    conv_rhs => rw [← Polynomial.modByMonic_add_div (toPoly a * toPoly b) gcmPoly]
    rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
  rw [this, map_mul]

theorem getMsbD_gone (k : ℕ) : gone.getMsbD k = decide (k = 0) := by
  by_cases hk : k = 0
  · subst hk; decide +kernel
  · unfold gone
    rw [BitVec.getMsbD_shiftLeft]
    simp [hk]

theorem φ_gone : φ gone = 1 := by
  unfold φ
  have : toPoly gone = 1 := by
    ext k
    rw [coeff_toPoly, Polynomial.coeff_one, getMsbD_gone]
    by_cases hk : k = 0 <;> simp [hk]
  rw [this, map_one]

theorem φ_gpow (L : Block) (k : ℕ) : φ (gpow L k) = φ L ^ k := by
  induction k with
  | zero => simp [gpow, φ_gone]
  | succ k ih =>
    unfold gpow at ih ⊢
    rw [Function.iterate_succ_apply', φ_gmul, ih, pow_succ, mul_comm]


/-! ## the hash polynomial -/

theorem sum_zipIdx {M : Type*} [AddCommMonoid M] {α : Type*} (l : List α) (f : α × ℕ → M) :
    (l.zipIdx.map f).sum = ∑ i : Fin l.length, f (l[i], (i : ℕ)) := by
  have : l.zipIdx = List.ofFn (fun i : Fin l.length => (l[i], (i : ℕ))) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp
  rw [this, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The polynomial `∑ φ(X[j]) T^(x-j)` over `K`. -/
noncomputable def Pl (l : List Bits) : K[X] :=
  ∑ i : Fin l.length, C (φ (Block.ofBits l[i])) * Polynomial.X ^ (l.length - (i : ℕ))

theorem φ_foldl (xs : List Block) (a : Block) :
    φ (xs.foldl (· ^^^ ·) a) = φ a + (xs.map φ).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x t ih => rw [List.foldl_cons, ih, φ_xor]; simp [add_assoc]

theorem φ_ghash_sum (L : Block) (l : List Bits) :
    φ ((l.zipIdx.map fun p => gmul (Block.ofBits p.1) (gpow L (l.length - p.2))).foldl
        (· ^^^ ·) 0) = (Pl l).eval (φ L) := by
  rw [φ_foldl, φ_zero, zero_add, List.map_map, Pl, Polynomial.eval_finsetSum]
  have : ((fun p : Bits × ℕ => φ (gmul (Block.ofBits p.1) (gpow L (l.length - p.2)))) ) =
      fun p => φ (Block.ofBits p.1) * φ L ^ (l.length - p.2) := by
    funext p; rw [φ_gmul, φ_gpow]
  have h2 : (List.map (φ ∘ fun p : Bits × ℕ => gmul (Block.ofBits p.1) (gpow L (l.length - p.2))) l.zipIdx) =
      List.map (fun p : Bits × ℕ => φ (Block.ofBits p.1) * φ L ^ (l.length - p.2)) l.zipIdx := by
    apply List.map_congr_left
    intro p _
    exact congrFun this p
  rw [h2, sum_zipIdx]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem coeff_Pl (l : List Bits) (k : ℕ) :
    (Pl l).coeff k = if h : 1 ≤ k ∧ k ≤ l.length then φ (Block.ofBits (l[l.length - k]'(by omega))) else 0 := by
  unfold Pl
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨l.length - k, by omega⟩]
    · simp; omega
    · intro j _ hj
      have : k ≠ l.length - (j : ℕ) := by
        intro e; apply hj; apply Fin.ext; simp; omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have : k ≠ l.length - (j : ℕ) := by have := j.2; omega
    simp [this]


/-! ## the chunks of a nonce -/

theorem ch_getElem (n : ℕ) (hn : 0 < n) : ∀ (i : ℕ) (l : List α) (h : i < (ch n l).length),
    (ch n l)[i] = (l.drop (n * i)).take n := by
  intro i
  induction i with
  | zero =>
    intro l h
    have hne : l ≠ [] := by intro e; subst e; simp [ch_nil] at h
    simp [ch_eq n hn l hne]
  | succ i ih =>
    intro l h
    have hne : l ≠ [] := by intro e; subst e; simp [ch_nil] at h
    have h' := h
    simp only [ch_eq n hn l hne, List.length_cons] at h'
    simp only [ch_eq n hn l hne, List.getElem_cons_succ]
    rw [ih _ (by omega), List.drop_drop]
    congr 2
    rw [Nat.mul_succ]; omega

theorem len_le_blockLen (N : Bits) : N.length ≤ 128 * blockLen 128 N := by
  unfold blockLen
  have := Nat.le_ceil ((N.length : ℚ) / 128)
  have h2 : (N.length : ℚ) ≤ 128 * (⌈(N.length : ℚ) / 128⌉₊ : ℚ) := by
    rw [div_le_iff₀ (by norm_num)] at this; linarith
  exact_mod_cast h2

/-- The padded string of a nonce. -/
def T (N : Bits) : Bits := N ++ zeros (128 * blockLen 128 N - N.length) ++ str 128 N.length

/-- The chunks of a nonce. -/
def Xs (N : Bits) : List Bits := (T N).toChunks 128

theorem length_T (N : Bits) : (T N).length = 128 * (blockLen 128 N + 1) := by
  have := len_le_blockLen N
  simp only [T, List.length_append, zeros, List.length_replicate, length_str]
  omega

theorem Xs_eq (N : Bits) : Xs N = ch 128 (T N) := toChunks_eq 128 (by norm_num) _

theorem Xs_spec (N : Bits) :
    (Xs N).length = blockLen 128 N + 1 ∧ (∀ c ∈ Xs N, c.length = 128) ∧ (Xs N).flatten = T N := by
  rw [Xs_eq]
  exact ch_spec 128 (by norm_num) (blockLen 128 N + 1) (T N) (by rw [length_T])

theorem Xs_getElem (N : Bits) (i : ℕ) (h : i < (Xs N).length) :
    (Xs N)[i] = ((T N).drop (128 * i)).take 128 := by
  have : (Xs N)[i] = (ch 128 (T N))[i]'(by rw [← Xs_eq]; exact h) := by
    congr 1; exact Xs_eq N
  rw [this, ch_getElem 128 (by norm_num)]

theorem Xs_last (N : Bits) : (Xs N)[blockLen 128 N]'(by rw [(Xs_spec N).1]; omega) = str 128 N.length := by
  rw [Xs_getElem]
  have hl : (N ++ zeros (128 * blockLen 128 N - N.length)).length = 128 * blockLen 128 N := by
    have := len_le_blockLen N
    simp only [List.length_append, zeros, List.length_replicate]; omega
  unfold T
  rw [List.drop_left' hl, List.take_of_length_le (by rw [length_str])]


/-! ## the root bound -/

theorem φ_ghash (L : Block) (N : Bits) (hN : ValidNonce N) (h96 : N.length ≠ 96) :
    φ (ghash L [] N) = (Pl (Xs N)).eval (φ L) := by
  have h : ghash L [] N = ((Xs N).zipIdx.map fun p => gmul (Block.ofBits p.1)
      (gpow L ((Xs N).length - p.2))).foldl (· ^^^ ·) 0 := IOM.ghash_nil_eq_sum L N hN h96
  rw [h]
  exact φ_ghash_sum L (Xs N)

theorem nz_pair (u v : Bits) (hu : u.length = 128) (hv : v.length = 128) (h : u ≠ v) :
    φ (Block.ofBits u) + φ (Block.ofBits v) ≠ 0 := by
  rw [← φ_xor]
  apply φ_ne_zero
  intro h0
  have := BitVec.xor_eq_zero_iff.mp h0
  apply h
  have h2 := congrArg Block.toBits this
  rwa [toBits_ofBits _ hu, toBits_ofBits _ hv] at h2

theorem natDegree_Pl (l : List Bits) : (Pl l).natDegree ≤ l.length := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_Pl, dif_neg (by omega)]

theorem coeff_Pl' (l : List Bits) (i : ℕ) (hi : i < l.length) :
    (Pl l).coeff (l.length - i) = φ (Block.ofBits l[i]) := by
  rw [coeff_Pl, dif_pos (by omega)]
  have e : l.length - (l.length - i) = i := by omega
  simp only [e]

/-- The polynomial whose roots are the colliding keys. -/
noncomputable def Q (N₁ N₂ : Bits) (c : Block) : K[X] :=
  Pl (Xs N₁) + Pl (Xs N₂) + C (φ c)

theorem coeff_Q (N₁ N₂ : Bits) (c : Block) (k : ℕ) (hk : 1 ≤ k) :
    (Q N₁ N₂ c).coeff k = (Pl (Xs N₁)).coeff k + (Pl (Xs N₂)).coeff k := by
  unfold Q
  rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega), add_zero]

theorem natDegree_Q (N₁ N₂ : Bits) (ℓN : ℕ) (hℓ₁ : blockLen 128 N₁ ≤ ℓN) (hℓ₂ : blockLen 128 N₂ ≤ ℓN)
    (c : Block) : (Q N₁ N₂ c).natDegree ≤ ℓN + 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_Q _ _ _ _ (by omega)]
  have h1 := natDegree_Pl (Xs N₁)
  have h2 := natDegree_Pl (Xs N₂)
  rw [(Xs_spec N₁).1] at h1
  rw [(Xs_spec N₂).1] at h2
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]

theorem Q_ne_zero (N₁ N₂ : Bits) (hne : N₁ ≠ N₂) (hN₁ : ValidNonce N₁) (hN₂ : ValidNonce N₂)
    (c : Block) : Q N₁ N₂ c ≠ 0 := by
  obtain ⟨hl1, hc1, hf1⟩ := Xs_spec N₁
  obtain ⟨hl2, hc2, hf2⟩ := Xs_spec N₂
  by_cases hlen : N₁.length = N₂.length
  · -- equal lengths: some chunk differs
    have hb : blockLen 128 N₁ = blockLen 128 N₂ := by unfold blockLen; rw [hlen]
    have hT : T N₁ ≠ T N₂ := by
      intro h
      apply hne
      unfold T at h
      rw [hlen, hb] at h
      exact List.append_cancel_right (List.append_cancel_right h)
    have hX : Xs N₁ ≠ Xs N₂ := by
      intro h; apply hT; rw [← hf1, ← hf2, h]
    have : ∃ i, ∃ (h1 : i < (Xs N₁).length) (h2 : i < (Xs N₂).length), (Xs N₁)[i] ≠ (Xs N₂)[i] := by
      by_contra hcon
      apply hX
      apply List.ext_getElem (by rw [hl1, hl2, hb])
      intro i h1 h2
      by_contra hn
      exact hcon ⟨i, h1, h2, hn⟩
    obtain ⟨i, h1, h2, hi⟩ := this
    intro h0
    have hk := congrArg (fun p => p.coeff ((Xs N₁).length - i)) h0
    simp only [Polynomial.coeff_zero] at hk
    rw [coeff_Q _ _ _ _ (by omega), coeff_Pl' _ _ h1] at hk
    have e : (Xs N₁).length - i = (Xs N₂).length - i := by rw [hl1, hl2, hb]
    rw [e, coeff_Pl' _ _ h2] at hk
    exact nz_pair _ _ (hc1 _ (List.getElem_mem h1)) (hc2 _ (List.getElem_mem h2)) hi hk
  · intro h0
    have hk := congrArg (fun p => p.coeff 1) h0
    simp only [Polynomial.coeff_zero] at hk
    rw [coeff_Q _ _ _ _ le_rfl] at hk
    have a1 := coeff_Pl' (Xs N₁) (blockLen 128 N₁) (by omega)
    have a2 := coeff_Pl' (Xs N₂) (blockLen 128 N₂) (by omega)
    have e1 : (Xs N₁).length - blockLen 128 N₁ = 1 := by omega
    have e2 : (Xs N₂).length - blockLen 128 N₂ = 1 := by omega
    rw [e1] at a1
    rw [e2] at a2
    rw [a1, a2] at hk
    have l1 := Xs_last N₁
    have l2 := Xs_last N₂
    simp only [l1, l2] at hk
    refine nz_pair _ _ (length_str _ _) (length_str _ _) ?_ hk
    intro he
    have := congrArg int he
    rw [int_str, int_str] at this
    have b1 := hN₁.2
    have b2 := hN₂.2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact hlen this


/-! ## counting -/

/-- The root bound. -/
theorem root_bound (N₁ N₂ : Bits) (ℓN : ℕ) (hne : N₁ ≠ N₂)
    (hN₁ : ValidNonce N₁) (hN₂ : ValidNonce N₂) (h₁ : N₁.length ≠ 96) (h₂ : N₂.length ≠ 96)
    (hℓ₁ : blockLen 128 N₁ ≤ ℓN) (hℓ₂ : blockLen 128 N₂ ≤ ℓN) (c : Block) :
    {L : Block | ghash L [] N₁ ^^^ ghash L [] N₂ ^^^ c = 0}.ncard ≤ ℓN + 1 := by
  classical
  set S : Set Block := {L : Block | ghash L [] N₁ ^^^ ghash L [] N₂ ^^^ c = 0} with hS
  have hQ0 := Q_ne_zero N₁ N₂ hne hN₁ hN₂ c
  have himg : φ '' S ⊆ ↑(Q N₁ N₂ c).roots.toFinset := by
    rintro _ ⟨L, hL, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ0,
      Polynomial.IsRoot.def]
    have h1 : φ (ghash L [] N₁ ^^^ ghash L [] N₂ ^^^ c) = 0 := by
      have : ghash L [] N₁ ^^^ ghash L [] N₂ ^^^ c = 0 := hL
      rw [this, φ_zero]
    rw [φ_xor, φ_xor, φ_ghash L N₁ hN₁ h₁, φ_ghash L N₂ hN₂ h₂] at h1
    unfold Q
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    exact h1
  have hinj : Set.InjOn φ S := fun a _ b _ h => φ_inj a b h
  calc S.ncard = (φ '' S).ncard := hinj.ncard_image.symm
    _ ≤ (↑(Q N₁ N₂ c).roots.toFinset : Set K).ncard :=
        Set.ncard_le_ncard himg (Finset.finite_toSet _)
    _ = (Q N₁ N₂ c).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (Q N₁ N₂ c).roots.card := Multiset.toFinset_card_le _
    _ ≤ (Q N₁ N₂ c).natDegree := Polynomial.card_roots' _
    _ ≤ ℓN + 1 := natDegree_Q N₁ N₂ ℓN hℓ₁ hℓ₂ c

theorem ncard_coll_le (r : ℕ) (N₁ N₂ : Bits) (ℓN : ℕ) (hne : N₁ ≠ N₂)
    (hN₁ : ValidNonce N₁) (hN₂ : ValidNonce N₂) (h₁ : N₁.length ≠ 96) (h₂ : N₂.length ≠ 96)
    (hℓ₁ : blockLen 128 N₁ ≤ ℓN) (hℓ₂ : blockLen 128 N₂ ≤ ℓN) :
    {L : Block | Coll L r N₁ N₂}.ncard ≤ alpha r * (ℓN + 1) := by
  classical
  let f : Bits → Block := fun D => Block.ofBits (zeros 96 ++ D)
  let Yr : Set Bits := {D : Bits | ∃ Y : Bits, Y.length = 32 ∧ D = xorBits (str 32 ((int Y + r) % 2 ^ 32)) Y}
  have hYfin : Yr.Finite := by
    have : Yr = (fun Y => xorBits (str 32 ((int Y + r) % 2 ^ 32)) Y) '' {Y : Bits | Y.length = 32} := by
      ext D; simp [Yr, eq_comm]
    rw [this]
    exact (List.finite_length_eq Bool 32).image _
  let Cr : Set Block := f '' Yr
  have hCfin : Cr.Finite := hYfin.image _
  have hCcard : Cr.ncard ≤ alpha r := by
    unfold alpha carrySetCard
    exact Set.ncard_image_le hYfin
  let S : Block → Set Block := fun c => {L : Block | ghash L [] N₁ ^^^ ghash L [] N₂ ^^^ c = 0}
  have hsub : {L : Block | Coll L r N₁ N₂} ⊆ ↑(hCfin.toFinset.biUnion fun c => (Set.toFinite (S c)).toFinset) := by
    intro L hL
    obtain ⟨Y, hY, hYe⟩ := coll_xor _ _ r hL
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨f (xorBits (str 32 ((int Y + r) % 2 ^ 32)) Y), ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]; exact ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
    · rw [Set.Finite.mem_toFinset]
      show ghash L [] N₁ ^^^ ghash L [] N₂ ^^^ Block.ofBits (zeros 96 ++ _) = 0
      rw [← hYe]; simp
  calc {L : Block | Coll L r N₁ N₂}.ncard
      ≤ (hCfin.toFinset.biUnion fun c => (Set.toFinite (S c)).toFinset).card := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub
    _ ≤ ∑ c ∈ hCfin.toFinset, ((Set.toFinite (S c)).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ c ∈ hCfin.toFinset, (ℓN + 1) := by
        apply Finset.sum_le_sum
        intro c _
        rw [← Set.ncard_eq_toFinset_card]
        exact root_bound N₁ N₂ ℓN hne hN₁ hN₂ h₁ h₂ hℓ₁ hℓ₂ c
    _ = Cr.ncard * (ℓN + 1) := by
        rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card _ hCfin]
    _ ≤ alpha r * (ℓN + 1) := Nat.mul_le_mul_right _ hCcard

theorem lemma_2_gen (r : ℕ) (N₁ N₂ : Bits) (ℓN : ℕ) (hne : N₁ ≠ N₂)
    (hN₁ : ValidNonce N₁) (hN₂ : ValidNonce N₂) (h₁ : N₁.length ≠ 96) (h₂ : N₂.length ≠ 96)
    (hℓ₁ : blockLen 128 N₁ ≤ ℓN) (hℓ₂ : blockLen 128 N₂ ≤ ℓN) :
    probL (fun L => Coll L r N₁ N₂) ≤ alpha r * (ℓN + 1) / 2 ^ 128 := by
  unfold probL
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := ncard_coll_le r N₁ N₂ ℓN hne hN₁ hN₂ h₁ h₂ hℓ₁ hℓ₂
  exact_mod_cast this

end IOM.L2

theorem solution (r : ℕ) (hr : r ≤ 2 ^ 32 - 1) (N₁ N₂ : IOM.Bits) (ℓN : ℕ) (hne : N₁ ≠ N₂)
    (hN₁ : IOM.ValidNonce N₁) (hN₂ : IOM.ValidNonce N₂) (h₁ : N₁.length ≠ 96) (h₂ : N₂.length ≠ 96)
    (hℓ₁ : IOM.blockLen 128 N₁ ≤ ℓN) (hℓ₂ : IOM.blockLen 128 N₂ ≤ ℓN) :
    IOM.probL (fun L => IOM.Coll L r N₁ N₂) ≤ IOM.alpha r * (ℓN + 1) / 2 ^ 128 :=
  IOM.L2.lemma_2_gen r N₁ N₂ ℓN hne hN₁ hN₂ h₁ h₂ hℓ₁ hℓ₂
