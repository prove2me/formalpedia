-- Prove2me | solution 1 for ManjiJung2026RS.lemma_6_simple
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:08:14.776167+00:00
-- url     : https://prove2.me/submissions/bdacf6d6-f40e-4f86-8a03-eae3de1e7099

import Mathlib
import Definitions.hex_b9.hex_96.Def_ManjiJung2026RS_Defs

set_option autoImplicit false

open Polynomial

namespace ManjiJung2026RS

/-! ## Recurrence (1) -/

theorem grs_two_mul (m : ℕ) : grs (2 * m) = grs m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
    rw [hk, grs]
    have h1 : (k + 1) % 2 = 0 := by omega
    have h2 : (k + 1) / 2 = m := by omega
    simp [h1, h2]

theorem grs_two_mul_add_one (m : ℕ) : grs (2 * m + 1) = (-1) ^ m * grs m := by
  rw [grs]
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [h2]

theorem wt_two_mul (m : ℕ) : wt (2 * m) = wt m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · have := Nat.digits_add 2 (by norm_num) 0 m (by norm_num) (Or.inr hm.ne')
    simp only [zero_add] at this
    simp [wt, this]

theorem wt_two_mul_add_one (m : ℕ) : wt (2 * m + 1) = wt m + 1 := by
  have := Nat.digits_add 2 (by norm_num) 1 m (by norm_num) (Or.inl one_ne_zero)
  rw [wt, add_comm (2 * m) 1, this]
  simp [wt, add_comm]

theorem sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m), f j = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ]
    abel

/-- The companion polynomial `Q_n = ∑_{j < 2^n} (-1)^j GRS(j) y^{wt(j)}`. -/
noncomputable def Qc (n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (2 ^ n), C (((-1) ^ j * grs j : ℤ) : ℝ) * X ^ wt j

theorem P_succ (n : ℕ) : P (n + 1) = P n + X * Qc n := by
  rw [P, pow_succ, mul_comm, sum_range_two_mul, P, Qc, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [grs_two_mul, grs_two_mul_add_one, wt_two_mul, wt_two_mul_add_one]
  push_cast
  ring

theorem Qc_succ (n : ℕ) : Qc (n + 1) = P n - X * Qc n := by
  rw [Qc, pow_succ, mul_comm, sum_range_two_mul, P, Qc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [grs_two_mul, grs_two_mul_add_one, wt_two_mul, wt_two_mul_add_one]
  push_cast
  rw [pow_succ, pow_mul]
  ring_nf
  simp
  ring

theorem P_zero : P 0 = 1 := by
  simp [P, grs, wt]

theorem Qc_zero : Qc 0 = 1 := by
  simp [Qc, grs, wt]

theorem P_one : P 1 = 1 + X := by
  rw [P_succ, P_zero, Qc_zero, mul_one]

theorem P_rec (n : ℕ) : P (n + 2) = (1 - X) * P (n + 1) + 2 * X * P n := by
  have h1 := P_succ (n + 1)
  have h2 := Qc_succ n
  have h3 := P_succ n
  rw [h1, h2]
  have : X * Qc n = P (n + 1) - P n := by rw [h3]; ring
  linear_combination (-X) * this

/-! ## `P_n(0) = 1`, Lemma 2 -/

theorem P_eval_zero (n : ℕ) : (P n).eval 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [P_zero]
    | 1, _ => simp [P_one]
    | n + 2, ih => simp [P_rec, ih (n + 1) (by omega)]

theorem P_ne_zero (n : ℕ) : P n ≠ 0 := by
  intro h
  have := P_eval_zero n
  rw [h, eval_zero] at this
  exact zero_ne_one this

theorem lemma_2 (n : ℕ) (y : ℝ) (hy : y < 0) :
    (P n).eval y = Real.sqrt (-2 * y) ^ n *
      ((Chebyshev.S ℝ n).eval ((1 - y) / Real.sqrt (-2 * y)) -
        Real.sqrt (-2 * y) * (Chebyshev.S ℝ ((n : ℤ) - 1)).eval ((1 - y) / Real.sqrt (-2 * y))) := by
  set t := Real.sqrt (-2 * y) with ht
  set x := (1 - y) / t with hx
  have htpos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = -2 * y := Real.sq_sqrt (by linarith)
  have htx : t * x = 1 - y := by rw [hx]; field_simp
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [P_zero]
    | 1, _ =>
      simp only [P_one, eval_add, eval_one, eval_X, pow_one, Nat.cast_one, sub_self,
        Chebyshev.S_one, Chebyshev.S_zero]
      nlinarith
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hS : (Chebyshev.S ℝ ((n + 2 : ℕ) : ℤ)).eval x =
          x * (Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ)).eval x - (Chebyshev.S ℝ (n : ℤ)).eval x := by
        have := Chebyshev.S_add_two ℝ (n : ℤ)
        push_cast at this ⊢
        rw [this]; simp
      have hS' : (Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ)).eval x =
          x * (Chebyshev.S ℝ (n : ℤ)).eval x - (Chebyshev.S ℝ ((n : ℤ) - 1)).eval x := by
        have := Chebyshev.S_add_one ℝ (n : ℤ)
        push_cast at this ⊢
        rw [this]; simp
      have e1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      have e2 : ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1] at h1
      rw [P_rec, eval_add, eval_mul, eval_mul, eval_mul, eval_sub, eval_one, eval_X, eval_ofNat,
        h1, h0, e2, hS, hS']
      have : (2 : ℝ) * y = -t ^ 2 := by linarith
      rw [show (1 : ℝ) - y = t * x from htx.symm, this]
      ring

/-! ## Lemma 3 -/

theorem S_ratio_bounds (x : ℝ) (hx : 2 ≤ x) (n : ℕ) (hn : 1 ≤ n) :
    0 < (Chebyshev.S ℝ ((n : ℤ) - 1)).eval x ∧
      (Chebyshev.S ℝ ((n : ℤ) - 1)).eval x < (Chebyshev.S ℝ n).eval x ∧
      (Chebyshev.S ℝ n).eval x ≤ x * (Chebyshev.S ℝ ((n : ℤ) - 1)).eval x := by
  induction n, hn using Nat.le_induction with
  | base => simp; linarith
  | succ n hn ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    have hS : (Chebyshev.S ℝ ((n + 1 : ℕ) : ℤ)).eval x =
        x * (Chebyshev.S ℝ (n : ℤ)).eval x - (Chebyshev.S ℝ ((n : ℤ) - 1)).eval x := by
      have := Chebyshev.S_add_one ℝ (n : ℤ)
      push_cast at this ⊢
      rw [this]; simp
    rw [e, hS]
    refine ⟨by linarith, by nlinarith, by linarith⟩

theorem lemma_3 (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy : y ≤ L ∨ (R ≤ y ∧ y ≤ 0)) :
    ¬ (P n).IsRoot y := by
  intro hroot
  rw [IsRoot.def] at hroot
  have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have s0 : 0 < Real.sqrt 2 := by positivity
  have s1 : Real.sqrt 2 < 3 / 2 := by nlinarith
  have s1' : 1 < Real.sqrt 2 := by nlinarith
  rcases eq_or_lt_of_le (show y ≤ 0 by rcases hy with h | h <;> [ (unfold L at h; linarith); exact h.2 ]) with h0 | hneg
  · rw [h0, P_eval_zero] at hroot; exact one_ne_zero hroot
  rw [lemma_2 n y hneg] at hroot
  set t := Real.sqrt (-2 * y) with ht
  set x := (1 - y) / t with hx
  have htpos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht2 : t ^ 2 = -2 * y := Real.sq_sqrt (by linarith)
  have htx : t * x = 1 - y := by rw [hx]; field_simp
  have hcase : (2 + Real.sqrt 2 ≤ t) ∨ (t ≤ 2 - Real.sqrt 2) := by
    rcases hy with h | h
    · left; unfold L at h
      by_contra hc; push Not at hc
      nlinarith
    · right; unfold R at h
      by_contra hc; push Not at hc
      nlinarith
  have hx2 : 2 ≤ x := by
    have : t * x - 2 * t = (t - 2) ^ 2 / 2 - 1 := by rw [htx]; nlinarith
    rcases hcase with h | h <;> nlinarith
  obtain ⟨h0, h1, h2⟩ := S_ratio_bounds x hx2 n hn
  have hz : (Chebyshev.S ℝ n).eval x - t * (Chebyshev.S ℝ ((n : ℤ) - 1)).eval x = 0 := by
    rcases mul_eq_zero.mp hroot with h | h
    · exact absurd h (pow_ne_zero _ htpos.ne')
    · exact h
  rcases hcase with h | h
  · have hxt : x < t := by nlinarith
    nlinarith
  · have : t < 1 := by linarith
    nlinarith

/-! ## Lemma 6: positive `y` -/

theorem binet (y a b : ℝ) (hab : a + b = 1 - y) (hab' : a * b = -2 * y) (n : ℕ) :
    (P n).eval y * (a - b) = a ^ (n + 1) * (1 - b) + b ^ (n + 1) * (a - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [P_zero]; ring
    | 1, _ =>
      simp only [P_one, eval_add, eval_one, eval_X]
      linear_combination (-(a - b)) * hab + (a - b) * hab'
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have ha : a ^ 2 = (1 - y) * a + 2 * y := by
        have : b = 1 - y - a := by linarith
        subst this; nlinarith
      have hb : b ^ 2 = (1 - y) * b + 2 * y := by
        have : a = 1 - y - b := by linarith
        subst this; nlinarith
      rw [P_rec]
      simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_ofNat]
      linear_combination (1 - y) * h1 + 2 * y * h0 - (a ^ (n + 1) * (1 - b)) * ha -
        (b ^ (n + 1) * (a - 1)) * hb

/-- The two roots of `r^2 - (1-y) r - 2y` for `y > 0`. -/
theorem roots_pos (y : ℝ) (hy : 0 < y) :
    ∃ a b : ℝ, a + b = 1 - y ∧ a * b = -2 * y ∧ 1 < a ∧ a < 2 ∧ b < 0 := by
  set D := (1 - y) ^ 2 + 8 * y
  have hD : 0 ≤ D := by positivity
  have hs := Real.sq_sqrt hD
  have hs0 := Real.sqrt_nonneg D
  refine ⟨((1 - y) + Real.sqrt D) / 2, ((1 - y) - Real.sqrt D) / 2, by ring, by nlinarith, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (Real.sqrt D - (1 + y))]
  · nlinarith [sq_nonneg (Real.sqrt D - (3 + y))]
  · nlinarith [sq_nonneg (Real.sqrt D - (1 - y))]

theorem lemma_6_odd (n : ℕ) (hn : Odd n) (y : ℝ) (hy : 0 < y) : ¬ (P n).IsRoot y := by
  intro h
  obtain ⟨a, b, h1, h2, ha1, ha2, hb⟩ := roots_pos y hy
  have hB := binet y a b h1 h2 n
  rw [IsRoot.def.mp h, zero_mul] at hB
  have he : Even (n + 1) := hn.add_one
  have : 0 < b ^ (n + 1) := he.pow_pos hb.ne
  have : 0 < a ^ (n + 1) := pow_pos (by linarith) _
  nlinarith

/-- For `1 < ρ < 2` put `y = ρ(ρ-1)/(2-ρ)`; then `P_n(y) = 0` (n even) iff
`2^{n+1} (ρ-1)^{n+2} = ρ^{n+2} (2-ρ)^n`. -/
theorem root_iff_rho (n : ℕ) (hn : Even n) (y ρ u : ℝ) (hρ1 : 1 < ρ) (hρ2 : ρ < 2) (hu : 0 < u)
    (h1 : ρ - u = 1 - y) (h2 : ρ * u = 2 * y) :
    (P n).IsRoot y ↔ 2 ^ (n + 1) * (ρ - 1) ^ (n + 2) = ρ ^ (n + 2) * (2 - ρ) ^ n := by
  have hB := binet y ρ (-u) (by linarith) (by linarith) n
  have hodd : Odd (n + 1) := hn.add_one
  rw [hodd.neg_pow] at hB
  have hu' : u * (2 - ρ) = 2 * (ρ - 1) := by nlinarith
  have hpos : 0 < ρ + u := by linarith
  have h2ρ : 0 < 2 - ρ := by linarith
  have key : (ρ ^ (n + 1) * (1 + u) - u ^ (n + 1) * (ρ - 1)) * (2 - ρ) ^ (n + 1) =
      ρ ^ (n + 2) * (2 - ρ) ^ n - 2 ^ (n + 1) * (ρ - 1) ^ (n + 2) := by
    have e1 : (1 + u) * (2 - ρ) = ρ := by linarith
    have e2 : u ^ (n + 1) * (2 - ρ) ^ (n + 1) = 2 ^ (n + 1) * (ρ - 1) ^ (n + 1) := by
      rw [← mul_pow, hu', mul_pow]
    calc (ρ ^ (n + 1) * (1 + u) - u ^ (n + 1) * (ρ - 1)) * (2 - ρ) ^ (n + 1)
        = ρ ^ (n + 1) * ((1 + u) * (2 - ρ)) * (2 - ρ) ^ n -
            (u ^ (n + 1) * (2 - ρ) ^ (n + 1)) * (ρ - 1) := by ring
      _ = _ := by rw [e1, e2]; ring
  constructor
  · intro h
    rw [IsRoot.def.mp h, zero_mul] at hB
    have : ρ ^ (n + 1) * (1 + u) - u ^ (n + 1) * (ρ - 1) = 0 := by linarith
    rw [this, zero_mul] at key
    linarith
  · intro h
    rw [IsRoot.def]
    have hz : ρ ^ (n + 1) * (1 + u) - u ^ (n + 1) * (ρ - 1) = 0 := by
      have : (ρ ^ (n + 1) * (1 + u) - u ^ (n + 1) * (ρ - 1)) * (2 - ρ) ^ (n + 1) = 0 := by
        rw [key]; linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ h2ρ.ne')
    have : (P n).eval y * (ρ + u) = 0 := by rw [show ρ + u = ρ - -u by ring, hB]; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith


/-! ## Lemma 6: positive roots are simple -/

theorem G_eq (n : ℕ) (hn : Even n) (ρ : ℝ) (hρ1 : 1 < ρ) (hρ2 : ρ < 2) :
    (P n).eval (ρ * (ρ - 1) / (2 - ρ)) * ((ρ + 2 * (ρ - 1) / (2 - ρ)) * (2 - ρ) ^ (n + 1))
      = -(2 ^ (n + 1) * (ρ - 1) ^ (n + 2) - ρ ^ (n + 2) * (2 - ρ) ^ n) := by
  have h2ρ : 0 < 2 - ρ := by linarith
  set y := ρ * (ρ - 1) / (2 - ρ) with hy
  set u := 2 * (ρ - 1) / (2 - ρ) with hu
  have e1 : ρ - u = 1 - y := by rw [hy, hu]; field_simp; ring
  have e2 : ρ * u = 2 * y := by rw [hy, hu]; field_simp
  have hB := binet y ρ (-u) (by linarith) (by linarith) n
  have hodd : Odd (n + 1) := hn.add_one
  rw [hodd.neg_pow] at hB
  have hu' : u * (2 - ρ) = 2 * (ρ - 1) := by rw [hu]; field_simp
  have e1' : (1 + u) * (2 - ρ) = ρ := by linarith
  have e2' : u ^ (n + 1) * (2 - ρ) ^ (n + 1) = 2 ^ (n + 1) * (ρ - 1) ^ (n + 1) := by
    rw [← mul_pow, hu', mul_pow]
  have hB' : (P n).eval y * (ρ + u) = ρ ^ (n + 1) * (1 + u) - u ^ (n + 1) * (ρ - 1) := by
    rw [show ρ + u = ρ - -u by ring, hB]; ring
  calc (P n).eval y * ((ρ + u) * (2 - ρ) ^ (n + 1))
      = ((P n).eval y * (ρ + u)) * (2 - ρ) ^ (n + 1) := by ring
    _ = (ρ ^ (n + 1) * (1 + u) - u ^ (n + 1) * (ρ - 1)) * (2 - ρ) ^ (n + 1) := by rw [hB']
    _ = ρ ^ (n + 1) * ((1 + u) * (2 - ρ)) * (2 - ρ) ^ n -
          (u ^ (n + 1) * (2 - ρ) ^ (n + 1)) * (ρ - 1) := by ring
    _ = _ := by rw [e1', e2']; ring

theorem f_hasDerivAt (k : ℕ) (ρ : ℝ) :
    HasDerivAt (fun r : ℝ => 2 ^ (k + 2) * (r - 1) ^ (k + 3) - r ^ (k + 3) * (2 - r) ^ (k + 1))
      (2 ^ (k + 2) * ((k + 3) * (ρ - 1) ^ (k + 2)) -
        ((k + 3) * ρ ^ (k + 2) * (2 - ρ) ^ (k + 1) - ρ ^ (k + 3) * ((k + 1) * (2 - ρ) ^ k))) ρ := by
  have h1 : HasDerivAt (fun r : ℝ => (r - 1) ^ (k + 3)) ((k + 3) * (ρ - 1) ^ (k + 2)) ρ := by
    refine (((hasDerivAt_id ρ).sub_const 1).fun_pow (k + 3)).congr_deriv ?_
    simp only [id, mul_one]; push_cast; ring
  have h2 : HasDerivAt (fun r : ℝ => r ^ (k + 3)) ((k + 3) * ρ ^ (k + 2)) ρ := by
    refine (hasDerivAt_pow (k + 3) ρ).congr_deriv ?_
    rw [show k + 3 - 1 = k + 2 by omega]; push_cast; ring
  have h3 : HasDerivAt (fun r : ℝ => (2 - r) ^ (k + 1)) (-((k + 1) * (2 - ρ) ^ k)) ρ := by
    refine (((hasDerivAt_id ρ).const_sub 2).fun_pow (k + 1)).congr_deriv ?_
    rw [show k + 1 - 1 = k by omega]; simp only [id]; push_cast; ring
  refine ((h1.const_mul (2 ^ (k + 2))).sub (h2.mul h3)).congr_deriv ?_
  ring

theorem f_deriv_pos (k : ℕ) (ρ : ℝ) (h1 : 1 < ρ) (h2 : ρ < 2)
    (e : 2 ^ (k + 2) * (ρ - 1) ^ (k + 3) = ρ ^ (k + 3) * (2 - ρ) ^ (k + 1)) :
    0 < 2 ^ (k + 2) * ((k + 3) * (ρ - 1) ^ (k + 2)) -
        ((k + 3) * ρ ^ (k + 2) * (2 - ρ) ^ (k + 1) - ρ ^ (k + 3) * ((k + 1) * (2 - ρ) ^ k)) := by
  have hA : 0 < ρ ^ (k + 2) := pow_pos (by linarith) _
  have hS : 0 < (2 - ρ) ^ k := pow_pos (by linarith) _
  have hr1 : 0 < ρ - 1 := by linarith
  have key : (ρ - 1) * (2 ^ (k + 2) * ((k + 3) * (ρ - 1) ^ (k + 2)) -
        ((k + 3) * ρ ^ (k + 2) * (2 - ρ) ^ (k + 1) - ρ ^ (k + 3) * ((k + 1) * (2 - ρ) ^ k)))
      = (k + 3) * ρ ^ (k + 2) * (2 - ρ) ^ k * (2 - ρ)
        + (k + 1) * ρ ^ (k + 2) * ρ * (2 - ρ) ^ k * (ρ - 1) := by
    have ea : (ρ - 1) ^ (k + 3) = (ρ - 1) ^ (k + 2) * (ρ - 1) := pow_succ _ _
    have eb : ρ ^ (k + 3) = ρ ^ (k + 2) * ρ := pow_succ _ _
    have ec : (2 - ρ) ^ (k + 1) = (2 - ρ) ^ k * (2 - ρ) := pow_succ _ _
    rw [ea, eb, ec] at e
    rw [eb, ec]
    linear_combination ((k : ℝ) + 3) * e
  have hpos : 0 < (k + 3) * ρ ^ (k + 2) * (2 - ρ) ^ k * (2 - ρ)
      + (k + 1) * ρ ^ (k + 2) * ρ * (2 - ρ) ^ k * (ρ - 1) := by
    have : (0 : ℝ) < 2 - ρ := by linarith
    have : (0 : ℝ) < ρ := by linarith
    positivity
  rw [← key] at hpos
  exact pos_of_mul_pos_right hpos hr1.le

theorem lemma_6_simple_arch (n : ℕ) (y : ℝ) (hy : 0 < y) (hr : (P n).IsRoot y) :
    (P n).rootMultiplicity y = 1 := by
  have hP := P_ne_zero n
  have hpos : 0 < (P n).rootMultiplicity y := (rootMultiplicity_pos hP).2 hr
  suffices h : ¬ 1 < (P n).rootMultiplicity y by omega
  intro h
  obtain ⟨-, hd⟩ := (one_lt_rootMultiplicity_iff_isRoot hP).1 h
  rcases Nat.even_or_odd n with he | ho
  swap
  · exact lemma_6_odd n ho y hy hr
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have := IsRoot.def.mp hr
    simp [P_zero] at this
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, b, h1, h2, ha1, ha2, hb⟩ := roots_pos y hy
  have h2a : (2 : ℝ) - a ≠ 0 := by linarith
  have ha : a ^ 2 = (1 - y) * a + 2 * y := by
    have : b = 1 - y - a := by linarith
    subst this; nlinarith
  have hya : y = a * (a - 1) / (2 - a) := by
    field_simp; linarith
  have e := (root_iff_rho (k + 1) he y a (-b) ha1 ha2 (by linarith) (by linarith) (by linarith)).mp hr
  have e' : 2 ^ (k + 2) * (a - 1) ^ (k + 3) = a ^ (k + 3) * (2 - a) ^ (k + 1) := e
  -- the parametrised function and its derivative at `a`
  have hφ : DifferentiableAt ℝ (fun r : ℝ => r * (r - 1) / (2 - r)) a :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) h2a
  have hc : DifferentiableAt ℝ (fun r : ℝ => (r + 2 * (r - 1) / (2 - r)) * (2 - r) ^ (k + 1 + 1)) a :=
    DifferentiableAt.mul (DifferentiableAt.add (by fun_prop)
      (DifferentiableAt.div (by fun_prop) (by fun_prop) h2a)) (by fun_prop)
  have hG := (((P (k + 1)).hasDerivAt (a * (a - 1) / (2 - a))).comp a hφ.hasDerivAt).mul hc.hasDerivAt
  have hy' : a * (a - 1) / (2 - a) = y := hya.symm
  have hEq : (fun r : ℝ => -(2 ^ (k + 2) * (r - 1) ^ (k + 3) - r ^ (k + 3) * (2 - r) ^ (k + 1)))
      =ᶠ[nhds a] ((fun x => (P (k + 1)).eval x) ∘ (fun r : ℝ => r * (r - 1) / (2 - r)) *
        fun r : ℝ => (r + 2 * (r - 1) / (2 - r)) * (2 - r) ^ (k + 1 + 1)) := by
    filter_upwards [Ioo_mem_nhds ha1 ha2] with r hr'
    exact (G_eq (k + 1) he r hr'.1 hr'.2).symm
  have hF := (hG.congr_of_eventuallyEq hEq)
  have hF' := (f_hasDerivAt k a).neg
  have hu := hF.unique hF'
  have := f_deriv_pos k a ha1 ha2 e'
  simp only [Function.comp_apply, hy', IsRoot.def.mp hd, IsRoot.def.mp hr, zero_mul,
    add_zero] at hu
  linarith

end ManjiJung2026RS

open Polynomial

open ManjiJung2026RS in
theorem solution (n : ℕ) (y : ℝ) (hy : 0 < y) (hr : (P n).IsRoot y) :
    (P n).rootMultiplicity y = 1 :=
  ManjiJung2026RS.lemma_6_simple_arch n y hy hr
