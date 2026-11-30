-- Prove2me | solution 1 for CyclicForrelation.Even.planted_inner_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:45.910053+00:00
-- url     : https://prove2.me/submissions/f26e4c28-2ce0-477c-8ec7-e9ab1319516d

import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

namespace CyclicForrelation.Even.Aux_F1b

open CyclicForrelation.Even

theorem finRange_map_eq_range {α : Type} (k : ℕ) (g : Fin k → α) (d : α) :
    (List.finRange k).map g =
      (List.range k).map (fun j => if h : j < k then g ⟨j, h⟩ else d) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left (fun j _ => ?_)
  simp [j.isLt]

theorem weighted_shift_prod {n : ℕ} (c : ℕ → Cube n) (g : ℕ → Cube n → ℝ) (m : ℕ) :
    ((List.range m).map (fun i => (Matrix.of fun x y : Cube n => if x = y + c i then (1 : ℝ) else 0) *
      Matrix.diagonal (g i))).prod =
    Matrix.of fun x y => if x = y + ∑ l ∈ Finset.range m, c l then
      ∏ i ∈ Finset.range m, g i (y + ∑ l ∈ Finset.Ico (i + 1) m, c l) else 0 := by
  induction m with
  | zero =>
    ext x y
    simp [Matrix.one_apply]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    ext x y
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_assoc, Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    rw [Finset.sum_range_succ, Finset.prod_range_succ, Finset.Ico_self, Finset.sum_empty,
      add_zero]
    have hcond : (x = y + c m + ∑ l ∈ Finset.range m, c l) ↔
        (x = y + (∑ l ∈ Finset.range m, c l + c m)) := by
      constructor <;> intro h <;> rw [h] <;> abel
    by_cases hx : x = y + (∑ l ∈ Finset.range m, c l + c m)
    · rw [if_pos (hcond.2 hx), if_pos hx]
      congr 1
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hi' : i + 1 ≤ m := by have := Finset.mem_range.1 hi; omega
      rw [Finset.sum_Ico_succ_top hi', add_comm (∑ l ∈ Finset.Ico (i + 1) m, c l) (c m), add_assoc]
    · rw [if_neg (fun h => hx (hcond.1 h)), if_neg hx, zero_mul]

theorem cube_add_self {n : ℕ} (v : Cube n) : v + v = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize v i = a
  revert a; decide

theorem telescope {n : ℕ} (T : ℕ → Cube n) (k : ℕ) :
    ∑ l ∈ Finset.range k, (T l + T (l + 1)) = T 0 + T k := by
  induction k with
  | zero => simp [cube_add_self]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    calc T 0 + T k + (T k + T (k + 1)) = T 0 + (T k + T k) + T (k + 1) := by abel
      _ = T 0 + T (k + 1) := by rw [cube_add_self, add_zero]

theorem telescope_Ico {n : ℕ} (T : ℕ → Cube n) (a b : ℕ) (h : a ≤ b) :
    ∑ l ∈ Finset.Ico a b, (T l + T (l + 1)) = T a + T b := by
  rw [Finset.sum_Ico_eq_sub _ h, telescope, telescope, sub_eq_add_neg, neg_add]
  have hneg : ∀ v : Cube n, -v = v := fun v => by
    funext i
    simp only [Pi.neg_apply]
    generalize v i = a
    revert a; decide
  rw [hneg, hneg]
  calc T 0 + T b + (T 0 + T a) = (T 0 + T 0) + T a + T b := by abel
    _ = T a + T b := by rw [cube_add_self, zero_add]

theorem signValue_xor (a b : Bool) : signValue (Bool.xor a b) = signValue a * signValue b := by
  cases a <;> cases b <;> norm_num [signValue]

theorem signValue_sq (a : Bool) : signValue a * signValue a = 1 := by
  cases a <;> norm_num [signValue]

theorem signValue_foldl (l : List Bool) (b : Bool) :
    signValue (l.foldl Bool.xor b) = signValue b * (l.map signValue).prod := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => rw [List.foldl_cons, ih, signValue_xor, List.map_cons, List.prod_cons, mul_assoc]

theorem planted_odd {n m : ℕ} (t : Fin (m - 1) → Cube n) (A : Fin (m - 1) → Cube n → Bool)
    (B : Cube n → Bool) (i : ℕ) (hi : i < m - 1) (h2 : 2 * i + 1 < 2 * m) (y : Cube n) :
    plantedTuple t A B ⟨2 * i + 1, h2⟩ y = A ⟨i, hi⟩ y := by
  unfold plantedTuple
  simp only [show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
  simp [hi]

theorem planted_last {n m : ℕ} (t : Fin (m - 1) → Cube n) (A : Fin (m - 1) → Cube n → Bool)
    (B : Cube n → Bool) (_hm : 1 ≤ m) (h2 : 2 * (m - 1) + 1 < 2 * m) (y : Cube n) :
    plantedTuple t A B ⟨2 * (m - 1) + 1, h2⟩ y = plantedFinal t A B y := by
  unfold plantedTuple
  simp only [show (2 * (m - 1) + 1) % 2 = 1 by omega, show (2 * (m - 1) + 1) / 2 = m - 1 by omega]
  simp

theorem extendedShift_zero {n m : ℕ} (t : Fin (m - 1) → Cube n) : extendedShift t 0 = 0 := by
  unfold extendedShift; simp

theorem extendedShift_m {n m : ℕ} (t : Fin (m - 1) → Cube n) : extendedShift t m = 0 := by
  unfold extendedShift; simp

theorem extendedShift_succ {n m : ℕ} (t : Fin (m - 1) → Cube n) (i : ℕ) (hi : i < m - 1) :
    extendedShift t (i + 1) = t ⟨i, hi⟩ := by
  unfold extendedShift
  rw [dif_pos ⟨by omega, by omega⟩]
  simp

end CyclicForrelation.Even.Aux_F1b

open CyclicForrelation.Even CyclicForrelation.Even.Aux_F1b

theorem solution (n m : ℕ) (hm : 2 ≤ m) (t : Fin (m - 1) → Cube n)
    (A : Fin (m - 1) → Cube n → Bool) (B : Cube n → Bool) :
    ((List.finRange m).map (fun i : Fin m =>
        (Matrix.of fun x y : Cube n =>
          if x = y + (extendedShift t i.val + extendedShift t (i.val + 1)) then (1 : ℝ) else 0) *
          phaseOracle (plantedTuple t A B ⟨2 * i.val + 1, by have := i.isLt; omega⟩))).prod =
      phaseOracle B := by
  set g : ℕ → Cube n → ℝ := fun i y =>
    if h : i < m then signValue (plantedTuple t A B ⟨2 * i + 1, by omega⟩ y) else 1 with hg
  have e : (List.finRange m).map (fun i : Fin m =>
        (Matrix.of fun x y : Cube n =>
          if x = y + (extendedShift t i.val + extendedShift t (i.val + 1)) then (1 : ℝ) else 0) *
          phaseOracle (plantedTuple t A B ⟨2 * i.val + 1, by have := i.isLt; omega⟩)) =
      (List.range m).map (fun i =>
        (Matrix.of fun x y : Cube n =>
          if x = y + (extendedShift t i + extendedShift t (i + 1)) then (1 : ℝ) else 0) *
          Matrix.diagonal (g i)) := by
    rw [finRange_map_eq_range m _ 1]
    refine List.map_congr_left (fun i hi => ?_)
    have hi' : i < m := List.mem_range.1 hi
    rw [dif_pos hi', phaseOracle]
    congr 2
    funext y
    simp only [hg, dif_pos hi']
  rw [e, weighted_shift_prod]
  ext x y
  simp only [Matrix.of_apply]
  rw [telescope, extendedShift_zero, extendedShift_m, add_zero, add_zero, phaseOracle,
    Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, if_pos rfl]
    have hprod : ∏ i ∈ Finset.range m, g i (x + ∑ l ∈ Finset.Ico (i + 1) m,
        (extendedShift t l + extendedShift t (l + 1))) =
        ∏ i ∈ Finset.range m, g i (x + extendedShift t (i + 1)) := by
      refine Finset.prod_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      rw [telescope_Ico _ (i + 1) m (by omega), extendedShift_m, add_zero]
    rw [hprod]
    have hr : Finset.range m = insert (m - 1) (Finset.range (m - 1)) := by
      rw [← Finset.range_add_one, Nat.sub_add_cancel (by omega)]
    rw [hr, Finset.prod_insert (by simp), Nat.sub_add_cancel (by omega : 1 ≤ m), extendedShift_m,
      add_zero]
    have hlast : g (m - 1) x = signValue (B x) *
        ∏ j : Fin (m - 1), signValue (A j (x + t j)) := by
      simp only [hg, dif_pos (show m - 1 < m by omega)]
      rw [planted_last t A B (by omega), plantedFinal, signValue_xor, signValue_foldl,
        List.map_ofFn, List.prod_ofFn]
      simp [signValue]
    have hrest : ∏ i ∈ Finset.range (m - 1), g i (x + extendedShift t (i + 1)) =
        ∏ j : Fin (m - 1), signValue (A j (x + t j)) := by
      rw [Finset.prod_range]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      simp only [hg, dif_pos (show j.val < m by omega)]
      rw [planted_odd t A B j.val j.isLt, extendedShift_succ t j.val j.isLt]
    rw [hlast, hrest, mul_comm, mul_left_comm, ← Finset.prod_mul_distrib]
    simp [signValue_sq]
  · rw [if_neg hxy, if_neg hxy]
