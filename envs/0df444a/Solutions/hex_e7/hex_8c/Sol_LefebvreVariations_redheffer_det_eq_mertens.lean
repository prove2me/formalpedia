-- Prove2me | solution 1 for LefebvreVariations.redheffer_det_eq_mertens
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-11-29T13:57:53.998542+00:00
-- url     : https://prove2.me/submissions/13102c07-145c-42f1-a9c1-b28eb4612547

import Mathlib

set_option autoImplicit false

open Finset

namespace RedAux

local notation "μ" => ArithmeticFunction.moebius

theorem sum_range_succ_eq_Icc (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, f (i + 1) = ∑ d ∈ Icc 1 n, f d := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

theorem mu_sum (m : ℕ) : ∑ e ∈ m.divisors, μ (m / e) = if m = 1 then 1 else 0 := by
  rw [Nat.sum_div_divisors m (fun x => μ x)]
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact h

/-- `∑_{a ∣ d ∣ c, 1 ≤ d ≤ n} μ(c/d) = [a = c]` for `1 ≤ a`, `1 ≤ c ≤ n`. -/
theorem sum_between (n a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) (hcn : c ≤ n) :
    ∑ d ∈ (Icc 1 n).filter (fun d => a ∣ d ∧ d ∣ c), (μ (c / d) : ℝ) =
      if a = c then 1 else 0 := by
  by_cases hac : a ∣ c
  · obtain ⟨m, rfl⟩ := hac
    have hm : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h
        omega
      · exact h
    have hbij : ∑ d ∈ (Icc 1 n).filter (fun d => a ∣ d ∧ d ∣ a * m), (μ (a * m / d) : ℝ) =
        ∑ e ∈ m.divisors, (μ (m / e) : ℝ) := by
      refine Finset.sum_nbij' (fun d => d / a) (fun e => a * e) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        obtain ⟨-, ⟨e, rfl⟩, hdc⟩ := Finset.mem_filter.1 hd
        rw [Nat.mul_div_cancel_left _ (by omega), Nat.mem_divisors]
        exact ⟨Nat.dvd_of_mul_dvd_mul_left (by omega) hdc, by omega⟩
      · intro e he
        have hem := Nat.dvd_of_mem_divisors he
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos hem (by omega)
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.mul_pos (by omega) he1, ?_⟩,
          Dvd.intro _ rfl, Nat.mul_dvd_mul_left a hem⟩
        exact le_trans (Nat.mul_le_mul_left a (Nat.le_of_dvd (by omega) hem)) hcn
      · intro d hd
        obtain ⟨-, hd1, -⟩ := Finset.mem_filter.1 hd
        exact Nat.mul_div_cancel' hd1
      · intro e _
        exact Nat.mul_div_cancel_left _ (by omega)
      · intro d hd
        obtain ⟨-, ⟨e, rfl⟩, -⟩ := Finset.mem_filter.1 hd
        rw [Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_mul_left _ _ (by omega)]
    rw [hbij]
    have h := mu_sum m
    have h' : ∑ e ∈ m.divisors, (μ (m / e) : ℝ) = if m = 1 then 1 else 0 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) h
      simp only [Int.cast_sum] at this
      rw [this]
      split_ifs <;> simp
    rw [h']
    have hiff : m = 1 ↔ a = a * m := by
      constructor
      · rintro rfl
        simp
      · intro h
        have : a * 1 = a * m := by simpa using h
        exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
    by_cases h1 : m = 1
    · rw [if_pos h1, if_pos (hiff.1 h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.2 h))]
  · have hempty : (Icc 1 n).filter (fun d => a ∣ d ∧ d ∣ c) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      rintro d - ⟨h1, h2⟩
      exact hac (h1.trans h2)
    rw [hempty, Finset.sum_empty, if_neg]
    rintro rfl
    exact hac dvd_rfl

variable (n : ℕ)

/-- The divisibility matrix. -/
def Z : Matrix (Fin n) (Fin n) ℝ := fun i j => if (i.val + 1) ∣ (j.val + 1) then 1 else 0

/-- The Möbius matrix. -/
def Mo : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i.val + 1) ∣ (j.val + 1) then (μ ((j.val + 1) / (i.val + 1)) : ℝ) else 0

theorem Z_mul_Mo : Z n * Mo n = 1 := by
  ext i k
  rw [Matrix.mul_apply]
  have h1 : ∀ j : Fin n, Z n i j * Mo n j k =
      (fun x : ℕ => if (i.val + 1) ∣ (x + 1) ∧ (x + 1) ∣ (k.val + 1) then
        (μ ((k.val + 1) / (x + 1)) : ℝ) else 0) j.val := by
    intro j
    simp only [Z, Mo]
    split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun j _ => h1 j,
    Fin.sum_univ_eq_sum_range (fun x : ℕ => if (i.val + 1) ∣ (x + 1) ∧ (x + 1) ∣ (k.val + 1) then
        (μ ((k.val + 1) / (x + 1)) : ℝ) else 0) n,
    sum_range_succ_eq_Icc (fun d : ℕ => if (i.val + 1) ∣ d ∧ d ∣ (k.val + 1) then
        (μ ((k.val + 1) / d) : ℝ) else 0) n,
    ← Finset.sum_filter, sum_between n (i.val + 1) (k.val + 1) (by omega) (by omega)
      (by have := k.isLt; omega), Matrix.one_apply]
  by_cases hik : i = k
  · rw [if_pos hik, if_pos (by rw [hik])]
  · rw [if_neg hik, if_neg]
    intro h
    exact hik (Fin.ext (by omega))

theorem det_Mo : (Mo n).det = 1 := by
  have htri : (Mo n).BlockTriangular id := by
    intro i j hji
    simp only [Mo]
    rw [if_neg]
    intro hdvd
    have hlt : j.val < i.val := hji
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  rw [Matrix.det_of_upperTriangular htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [Mo]

end RedAux

open RedAux in
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    let A (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      fun i j => if j.val = 0 ∨ (i.val + 1) ∣ (j.val + 1) then 1 else 0
    (A n).det = ∑ i ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius i : ℝ) := by
  intro A
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- the rank-one correction
  let u : Fin (m + 1) → ℝ := fun i => if i.val = 0 then 0 else 1
  let w : Fin (m + 1) → ℝ := fun k => (ArithmeticFunction.moebius (k.val + 1) : ℝ)
  have hprod : A (m + 1) * Mo (m + 1) =
      1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit w := by
    let C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      fun i j => if j.val = 0 ∧ i.val ≠ 0 then (1 : ℝ) else 0
    have hA : A (m + 1) = Z (m + 1) + C := by
      ext i j
      show (if j.val = 0 ∨ (i.val + 1) ∣ (j.val + 1) then (1 : ℝ) else 0) =
        (if (i.val + 1) ∣ (j.val + 1) then (1 : ℝ) else 0) +
          (if j.val = 0 ∧ i.val ≠ 0 then (1 : ℝ) else 0)
      by_cases hj : j.val = 0
      · by_cases hi : i.val = 0
        · have hd : (i.val + 1) ∣ (j.val + 1) := by rw [hi, hj]
          rw [if_pos (Or.inl hj), if_pos hd, if_neg (fun h => h.2 hi)]
          norm_num
        · have hnd : ¬ (i.val + 1) ∣ (j.val + 1) := by
            rw [hj]
            intro h
            have := Nat.le_of_dvd (by omega) h
            omega
          rw [if_pos (Or.inl hj), if_neg hnd, if_pos ⟨hj, hi⟩]
          norm_num
      · by_cases hd : (i.val + 1) ∣ (j.val + 1)
        · rw [if_pos (Or.inr hd), if_pos hd, if_neg (fun h => hj h.1)]
          norm_num
        · rw [if_neg (fun h => h.elim hj hd), if_neg hd, if_neg (fun h => hj h.1)]
          norm_num
    rw [hA, Matrix.add_mul, Z_mul_Mo]
    congr 1
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.replicateCol_apply, Matrix.replicateRow_apply, Finset.univ_unique,
      Finset.sum_singleton]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · show (if ((0 : Fin (m + 1)).val = 0 ∧ i.val ≠ 0) then (1 : ℝ) else 0) *
          (if ((0 : Fin (m + 1)).val + 1) ∣ (k.val + 1) then
            (ArithmeticFunction.moebius ((k.val + 1) / ((0 : Fin (m + 1)).val + 1)) : ℝ) else 0) =
        (if i.val = 0 then (0 : ℝ) else 1) * (ArithmeticFunction.moebius (k.val + 1) : ℝ)
      have h0 : ((0 : Fin (m + 1)).val) = 0 := rfl
      rw [h0, zero_add, if_pos (one_dvd _), Nat.div_one]
      by_cases hi : i.val = 0
      · rw [if_neg (fun h => h.2 hi), if_pos hi]
      · rw [if_pos ⟨rfl, hi⟩, if_neg hi]
    · intro j _ hj
      have hj' : j.val ≠ 0 := fun h => hj (Fin.ext h)
      show (if j.val = 0 ∧ i.val ≠ 0 then (1 : ℝ) else 0) * Mo (m + 1) j k = 0
      rw [if_neg (fun h => hj' h.1), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hdet : (A (m + 1)).det = 1 + w ⬝ᵥ u := by
    have h1 := congrArg Matrix.det hprod
    rw [Matrix.det_mul, det_Mo, mul_one, Matrix.det_one_add_replicateCol_mul_replicateRow] at h1
    exact h1
  rw [hdet, ← sum_range_succ_eq_Icc (fun d => (ArithmeticFunction.moebius d : ℝ)) (m + 1)]
  simp only [dotProduct, u, w]
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => (ArithmeticFunction.moebius (x + 1) : ℝ) *
      (if x = 0 then 0 else 1)) (m + 1), Finset.sum_range_succ', Finset.sum_range_succ']
  simp
  ring

