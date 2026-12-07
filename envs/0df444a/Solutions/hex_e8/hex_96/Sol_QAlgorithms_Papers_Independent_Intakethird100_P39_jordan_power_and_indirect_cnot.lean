-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P39.jordan_power_and_indirect_cnot
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:36:58.895569+00:00
-- url     : https://prove2.me/submissions/14d991f1-07d2-44c2-a063-ad9644f6f63c

import Definitions.hex_2f.hex_f8.Def_QAlgorithms_Papers_Independent_Intakethird100_P39

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P39 Matrix

theorem jp_pow_apply {R : Type*} [Semiring R] (ell m : ℕ) (i j : Fin (ell + 1)) :
    (jordanMatrix R ell ^ m) i j =
      if j.val ≤ i.val then (Nat.choose m (i.val - j.val) : R) else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have : i.val ≠ j.val := fun e => h (Fin.ext e)
      by_cases hl : j.val ≤ i.val
      · rw [if_neg h, if_pos hl, Nat.choose_eq_zero_of_lt (by omega)]; simp
      · rw [if_neg h, if_neg hl]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hJ : ∀ k : Fin (ell + 1), jordanMatrix R ell k j =
        (if k = j then 1 else 0) + (if k.val = j.val + 1 then 1 else 0) := by
      intro k
      simp only [jordanMatrix]
      by_cases h1 : k = j
      · subst h1; simp
      · have : k.val ≠ j.val := fun e => h1 (Fin.ext e)
        by_cases h2 : k.val = j.val + 1 <;> simp [h1, h2, this]
    simp_rw [hJ, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hj : j.val + 1 ≤ ell
    · rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩ (by
          intro b _ hb; rw [if_neg]; intro e; exact hb (Fin.ext e)) (by simp)]
      simp only [if_true, ih]
      by_cases h0 : j.val + 1 ≤ i.val
      · rw [if_pos h0, if_pos (by omega), if_pos (by omega)]
        have : i.val - j.val = (i.val - (j.val + 1)) + 1 := by omega
        rw [this, Nat.choose_succ_succ', Nat.cast_add, add_comm]
      · rw [if_neg h0, add_zero]
        by_cases h1 : j.val ≤ i.val
        · have : i.val = j.val := by omega
          rw [if_pos h1, if_pos h1, this]; simp
        · rw [if_neg h1, if_neg h1]
    · rw [Finset.sum_eq_zero (by
          intro b _; rw [if_neg]; omega), add_zero, ih]
      have : i.val ≤ j.val := by omega
      by_cases h1 : j.val ≤ i.val
      · have : i.val = j.val := by omega
        rw [if_pos h1, if_pos h1, this]; simp
      · rw [if_neg h1, if_neg h1]

theorem jp_endpoint (p : ℕ) :
    jordanMatrix (ZMod 2) (2 ^ p) ^ (2 ^ p) = endpointMatrix (2 ^ p) := by
  ext i j
  rw [jp_pow_apply, endpointMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
  have hi := i.isLt
  by_cases hl : j.val ≤ i.val
  · rw [if_pos hl]
    by_cases h0 : i.val - j.val = 0
    · have hij : i = j := Fin.ext (by omega)
      have : ¬ (i.val = 2 ^ p ∧ j.val = 0) := by
        rintro ⟨h1, h2⟩; have : 0 < 2 ^ p := by positivity
        omega
      rw [h0, if_pos hij, if_neg this]; simp
    · by_cases hf : i.val - j.val = 2 ^ p
      · have h1 : i.val = 2 ^ p ∧ j.val = 0 := by omega
        have hij : i ≠ j := fun e => by rw [e] at hf; omega
        rw [hf, if_neg hij, if_pos h1]; simp
      · have hij : i ≠ j := fun e => h0 (by rw [e]; simp)
        have h1 : ¬ (i.val = 2 ^ p ∧ j.val = 0) := by omega
        rw [if_neg hij, if_neg h1, add_zero]
        have hd : 2 ∣ Nat.choose (2 ^ p) (i.val - j.val) :=
          Nat.Prime.dvd_choose_pow Nat.prime_two h0 hf
        exact (ZMod.natCast_eq_zero_iff _ _).2 hd
  · have hij : i ≠ j := fun e => hl (by rw [e])
    have h1 : ¬ (i.val = 2 ^ p ∧ j.val = 0) := by omega
    rw [if_neg hl, if_neg hij, if_neg h1, add_zero]

theorem foldl_rev_involutive {α β : Type*} (f : α → β → α)
    (l : List β) (hf : ∀ b ∈ l, ∀ a, f (f a b) b = a) (x : α) :
    l.reverse.foldl f (l.foldl f x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons b t ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (fun b' hb' a => hf b' (List.mem_cons_of_mem _ hb') a)]
    exact hf b (List.mem_cons_self) x

theorem bitCnot_invol {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Qubits n) :
    bitCnot c t (bitCnot c t x) = x := by
  funext i
  simp only [bitCnot]
  by_cases hi : i = t
  · subst hi; simp only [if_true, if_neg h]; cases x c <;> cases x i <;> rfl
  · simp [hi]

theorem desc_asc (ell : ℕ) (x : Qubits (ell + 1)) :
    descendingSweep ell (ascendingSweep ell x) = x := by
  unfold descendingSweep ascendingSweep
  apply foldl_rev_involutive
  intro ct hct a
  rw [List.mem_ofFn] at hct
  obtain ⟨i, rfl⟩ := hct
  exact bitCnot_invol _ _ (fun e => by simp [Fin.ext_iff] at e) a

def jpPr (ell k : ℕ) : Fin (ell + 1) × Fin (ell + 1) :=
  (⟨min k ell, by omega⟩, ⟨min (k + 1) ell, by omega⟩)

def jpDD (ell m : ℕ) (x : Qubits (ell + 1)) : Qubits (ell + 1) :=
  (List.ofFn (fun i : Fin m => jpPr ell i.val)).reverse.foldl
    (fun y ct => bitCnot ct.1 ct.2 y) x

theorem jpDD_succ (ell m : ℕ) (x : Qubits (ell + 1)) :
    jpDD ell (m + 1) x = jpDD ell m (bitCnot (jpPr ell m).1 (jpPr ell m).2 x) := by
  rw [jpDD, jpDD, List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  rfl

theorem jpPr_eq (ell m : ℕ) (h : m + 1 ≤ ell) :
    jpPr ell m = (⟨m, by omega⟩, ⟨m + 1, by omega⟩) := by
  simp only [jpPr, Prod.mk.injEq, Fin.mk.injEq]
  omega

theorem jpDD_apply (ell m : ℕ) (hm : m ≤ ell) (x : Qubits (ell + 1)) (k : Fin (ell + 1)) :
    jpDD ell m x k = if 1 ≤ k.val ∧ k.val ≤ m then
      xor (x k) (x ⟨k.val - 1, by omega⟩) else x k := by
  induction m generalizing x with
  | zero =>
    simp only [jpDD, List.ofFn_zero, List.reverse_nil, List.foldl_nil]
    rw [if_neg (by omega)]
  | succ m ih =>
    rw [jpDD_succ, ih (by omega), jpPr_eq ell m hm]
    simp only [bitCnot, Fin.ext_iff]
    split_ifs <;> first | rfl | omega | simp_all

theorem desc_apply (ell : ℕ) (x : Qubits (ell + 1)) (k : Fin (ell + 1)) :
    descendingSweep ell x k = if 1 ≤ k.val then
      xor (x k) (x ⟨k.val - 1, by omega⟩) else x k := by
  have h : descendingSweep ell x = jpDD ell ell x := by
    unfold descendingSweep jpDD
    congr 3
    funext i
    simp only [jpPr, Prod.mk.injEq, Fin.mk.injEq]
    omega
  rw [h, jpDD_apply ell ell le_rfl]
  have := k.isLt
  by_cases h1 : 1 ≤ k.val
  · rw [if_pos ⟨h1, by omega⟩, if_pos h1]
  · rw [if_neg (by omega), if_neg h1]

def jpZ (b : Bool) : ZMod 2 := if b then 1 else 0

theorem jpZ_xor (a b : Bool) : jpZ (xor a b) = jpZ a + jpZ b := by
  cases a <;> cases b <;> decide

theorem jpZ_inj {n : ℕ} {x y : Qubits n} (h : (fun k => jpZ (x k)) = fun k => jpZ (y k)) :
    x = y := by
  funext k
  have := congrFun h k
  revert this; simp only [jpZ]; cases x k <;> cases y k <;> decide

theorem jordan_mulVec (ell : ℕ) (v : Fin (ell + 1) → ZMod 2) (k : Fin (ell + 1)) :
    (jordanMatrix (ZMod 2) ell *ᵥ v) k =
      v k + if 1 ≤ k.val then v ⟨k.val - 1, by omega⟩ else 0 := by
  have hJ : ∀ j : Fin (ell + 1), jordanMatrix (ZMod 2) ell k j =
      (if j = k then 1 else 0) + (if j.val + 1 = k.val then 1 else 0) := by
    intro j
    simp only [jordanMatrix]
    by_cases h1 : j = k
    · subst h1; simp
    · have : k.val ≠ j.val := fun e => h1 (Fin.ext e.symm)
      by_cases h2 : j.val + 1 = k.val
      · simp [h1, h2]
      · rw [if_neg (by omega), if_neg h1, if_neg h2]; simp
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [hJ, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h1 : 1 ≤ k.val
  · rw [if_pos h1, Finset.sum_eq_single ⟨k.val - 1, by omega⟩ (by
        intro b _ hb; rw [if_neg]; intro e; exact hb (Fin.ext (by simp; omega))) (by simp)]
    rw [if_pos (by simp; omega)]
  · rw [if_neg h1, Finset.sum_eq_zero (by intro b _; rw [if_neg]; omega)]

theorem endpoint_mulVec (ell : ℕ) (v : Fin (ell + 1) → ZMod 2) (k : Fin (ell + 1)) :
    (endpointMatrix ell *ᵥ v) k = v k + if k.val = ell then v 0 else 0 := by
  unfold endpointMatrix
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  by_cases h : k.val = ell
  · simp only [h, true_and, if_true]
    rw [Finset.sum_eq_single 0 (by intro b _ hb; rw [if_neg]; intro e; exact hb (Fin.ext e))
      (by simp)]
    simp
  · simp [h]

theorem desc_iter (ell m : ℕ) (x : Qubits (ell + 1)) :
    (fun k => jpZ ((descendingSweep ell)^[m] x k)) =
      (jordanMatrix (ZMod 2) ell ^ m) *ᵥ (fun k => jpZ (x k)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    funext k
    rw [desc_apply, jordan_mulVec]
    by_cases h1 : 1 ≤ k.val
    · rw [if_pos h1, if_pos h1, jpZ_xor]
    · rw [if_neg h1, if_neg h1, add_zero]

theorem endpointCnot_apply (ell : ℕ) (x : Qubits (ell + 1)) :
    (fun k => jpZ (endpointCnot ell x k)) = endpointMatrix ell *ᵥ (fun k => jpZ (x k)) := by
  funext k
  rw [endpoint_mulVec]
  simp only [endpointCnot, bitCnot, Fin.ext_iff]
  by_cases h : k.val = ell
  · rw [if_pos h, if_pos h, jpZ_xor]; rfl
  · rw [if_neg h, if_neg h, add_zero]

theorem desc_asc_iter (ell m : ℕ) (x : Qubits (ell + 1)) :
    (descendingSweep ell)^[m] ((ascendingSweep ell)^[m] x) = x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', desc_asc, ih]

theorem solution :
    (∀ (ell : ℕ) (i j : Fin (ell + 1)),
      (QAlgorithms.Papers.Independent.Intakethird100.P39.jordanMatrix ℕ ell ^ ell) i j =
        if j.val ≤ i.val then Nat.choose ell (i.val - j.val) else 0) ∧
    (∀ p : ℕ, 1 ≤ p →
      QAlgorithms.Papers.Independent.Intakethird100.P39.jordanMatrix (ZMod 2) (2 ^ p) ^ (2 ^ p) =
        QAlgorithms.Papers.Independent.Intakethird100.P39.endpointMatrix (2 ^ p) ∧
      ∀ x : QAlgorithms.Qubits (2 ^ p + 1),
        (QAlgorithms.Papers.Independent.Intakethird100.P39.ascendingSweep (2 ^ p))^[2 ^ p] x =
          QAlgorithms.Papers.Independent.Intakethird100.P39.endpointCnot (2 ^ p) x ∧
        (QAlgorithms.Papers.Independent.Intakethird100.P39.descendingSweep (2 ^ p))^[2 ^ p] x =
          QAlgorithms.Papers.Independent.Intakethird100.P39.endpointCnot (2 ^ p) x) := by
  refine ⟨fun ell i j => by rw [jp_pow_apply]; simp, fun p _ => ⟨jp_endpoint p, ?_⟩⟩
  have hd : ∀ y : Qubits (2 ^ p + 1),
      (descendingSweep (2 ^ p))^[2 ^ p] y = endpointCnot (2 ^ p) y := by
    intro y
    apply jpZ_inj
    rw [desc_iter, jp_endpoint, endpointCnot_apply]
  have he : ∀ y : Qubits (2 ^ p + 1), endpointCnot (2 ^ p) (endpointCnot (2 ^ p) y) = y := by
    intro y
    exact bitCnot_invol _ _ (fun e => by
      have := congrArg Fin.val e; simp at this; exact absurd this.symm (by positivity)) y
  intro x
  refine ⟨?_, hd x⟩
  conv_lhs => rw [← he ((ascendingSweep (2 ^ p))^[2 ^ p] x)]
  rw [← hd ((ascendingSweep (2 ^ p))^[2 ^ p] x), desc_asc_iter]
