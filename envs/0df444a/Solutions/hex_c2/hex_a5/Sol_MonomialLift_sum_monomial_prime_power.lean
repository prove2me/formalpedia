-- Prove2me | solution 1 for MonomialLift.sum_monomial_prime_power
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T10:37:01.263333+00:00
-- url     : https://prove2.me/submissions/7388c8e5-9a6a-4e57-ba29-a23f4edac616

import Mathlib

open scoped BigOperators

namespace MonomialLift

/-- The small digit has size less than `m`, and the large digit less than `n`. -/
def digitEquiv (n m : ℕ) [NeZero (n * m)] : Fin n × Fin m ≃ ZMod (n * m) :=
  finProdFinEquiv.trans (ZMod.finEquiv (n * m)).toEquiv

theorem finEquiv_eq_natCast {n : ℕ} [NeZero n] (u : Fin n) :
    ZMod.finEquiv n u = (u.val : ZMod n) := by
  have h : (ZMod.finEquiv n u).val = u.val := by
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => rfl
  rw [← h, ZMod.natCast_zmod_val]

theorem digitEquiv_apply {n m : ℕ} [NeZero (n * m)] (z : Fin n) (y : Fin m) :
    digitEquiv n m (z, y) =
      (y.val : ZMod (n * m)) + (m : ZMod (n * m)) * (z.val : ZMod (n * m)) := by
  change ZMod.finEquiv (n * m) (finProdFinEquiv (z, y)) = _
  rw [finEquiv_eq_natCast, finProdFinEquiv_apply_val]
  push_cast
  rfl

theorem sum_digit_equiv {n m : ℕ} [NeZero (n * m)] {G : Type*} [AddCommMonoid G]
    (f : ZMod (n * m) → G) :
    ∑ x, f x = ∑ y : Fin m, ∑ z : Fin n,
      f ((y.val : ZMod (n * m)) + (m : ZMod (n * m)) * (z.val : ZMod (n * m))) := by
  rw [← (digitEquiv n m).sum_comp f, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [digitEquiv_apply]

theorem stdAddChar_natCast {n : ℕ} [NeZero n] (a : ℕ) :
    ZMod.stdAddChar ((a : ℕ) : ZMod n) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * a / n) := by
  exact_mod_cast (ZMod.stdAddChar_coe (N := n) (a : ℤ))

theorem stdAddChar_mul_natCast {n m : ℕ} [NeZero n] [NeZero m] [NeZero (n * m)]
    (c : ℕ) : ZMod.stdAddChar ((m : ZMod (n * m)) * (c : ZMod (n * m))) =
      ZMod.stdAddChar (c : ZMod n) := by
  rw [← Nat.cast_mul, stdAddChar_natCast, stdAddChar_natCast]
  push_cast
  have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  congr 1
  field_simp

/-- First-order expansion in a square-zero increment. -/
theorem add_pow_succ_of_sq_eq_zero {R : Type*} [CommRing R]
    (y t : R) (ht : t ^ 2 = 0) (d : ℕ) :
    (y + t) ^ (d + 1) = y ^ (d + 1) + ((d + 1 : ℕ) : R) * y ^ d * t := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      (y + t) ^ (d + 1 + 1) =
          (y ^ (d + 1) + ((d + 1 : ℕ) : R) * y ^ d * t) * (y + t) := by
        rw [pow_succ, ih]
      _ = y ^ (d + 1 + 1) + ((d + 1 + 1 : ℕ) : R) * y ^ (d + 1) * t
            + ((d + 1 : ℕ) : R) * y ^ d * t ^ 2 := by
        push_cast
        rw [pow_succ y (d + 1), pow_succ y d]
        ring
      _ = _ := by rw [ht, mul_zero, add_zero]


private theorem sum_stdAddChar_fin_mul (n b : ℕ) [NeZero n] :
    (∑ z : Fin n, ZMod.stdAddChar ((b * z.val : ℕ) : ZMod n)) =
      if n ∣ b then (n : ℂ) else 0 := by
  calc
    _ = ∑ x : ZMod n, ZMod.stdAddChar (x * (b : ZMod n)) := by
      apply Fintype.sum_equiv (ZMod.finEquiv n).toEquiv
      intro x
      change ZMod.stdAddChar ((b * x.val : ℕ) : ZMod n) =
        ZMod.stdAddChar (ZMod.finEquiv n x * (b : ZMod n))
      rw [finEquiv_eq_natCast, Nat.cast_mul, mul_comm]
    _ = _ := by
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n)]
      simp [ZMod.natCast_eq_zero_iff, ZMod.card]

/-- Orthogonality on a fiber of reduction modulo `m`, when `n` divides `m`. -/
theorem sum_monomial_fiber {n m : ℕ} [NeZero n] [NeZero m] [NeZero (n * m)]
    (hm : n ∣ m) (a y d : ℕ) :
    (∑ z : Fin n, ZMod.stdAddChar ((a : ZMod (n * m)) *
      ((y : ZMod (n * m)) + (m : ZMod (n * m)) * (z.val : ZMod (n * m))) ^ (d + 1))) =
      if n ∣ a * (d + 1) * y ^ d then
        (n : ℂ) * ZMod.stdAddChar ((a : ZMod (n * m)) * (y : ZMod (n * m)) ^ (d + 1))
      else 0 := by
  have hsq : (m : ZMod (n * m)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, pow_two]
    exact Nat.mul_dvd_mul hm dvd_rfl
  have hsplit (z : Fin n) :
      ZMod.stdAddChar ((a : ZMod (n * m)) *
        ((y : ZMod (n * m)) + (m : ZMod (n * m)) * (z.val : ZMod (n * m))) ^ (d + 1)) =
        ZMod.stdAddChar ((a : ZMod (n * m)) * (y : ZMod (n * m)) ^ (d + 1)) *
          ZMod.stdAddChar ((a * (d + 1) * y ^ d * z.val : ℕ) : ZMod n) := by
    have ht : ((m : ZMod (n * m)) * (z.val : ZMod (n * m))) ^ 2 = 0 := by
      rw [mul_pow, hsq, zero_mul]
    rw [add_pow_succ_of_sq_eq_zero _ _ ht, mul_add, AddChar.map_add_eq_mul]
    have hcoeff :
        (a : ZMod (n * m)) * (((d + 1 : ℕ) : ZMod (n * m)) *
          (y : ZMod (n * m)) ^ d * ((m : ZMod (n * m)) * (z.val : ZMod (n * m)))) =
          (m : ZMod (n * m)) * ((a * (d + 1) * y ^ d * z.val : ℕ) : ZMod (n * m)) := by
      push_cast
      ring
    rw [hcoeff, stdAddChar_mul_natCast]
  simp_rw [hsplit]
  rw [← Finset.mul_sum, sum_stdAddChar_fin_mul]
  by_cases h : n ∣ a * (d + 1) * y ^ d <;> simp [mul_comm]

private theorem sum_fin_ite_dvd (n m : ℕ) [NeZero n] :
    (∑ y : Fin (m * n), if n ∣ y.val then (n : ℂ) else 0) = ((m * n : ℕ) : ℂ) := by
  rw [← (finProdFinEquiv (m := m) (n := n)).sum_comp _, Fintype.sum_prod_type]
  have hdvd (i : Fin m) (j : Fin n) : n ∣ (finProdFinEquiv (i, j)).val ↔ j = 0 := by
    rw [finProdFinEquiv_apply_val, ← Nat.dvd_add_iff_left (dvd_mul_right n i.val)]
    constructor
    · intro h
      apply Fin.ext
      rw [Fin.val_zero]
      exact Nat.eq_zero_of_dvd_of_lt h j.isLt
    · intro h
      rw [h, Fin.val_zero]
      exact dvd_zero n
  simp_rw [hdvd]
  simp

private theorem sum_monomial_aux {n : ℕ} [NeZero n] (hsq : Squarefree n)
    (k d a : ℕ) (hkd : k + 2 ≤ d + 1) (h : n.Coprime (a * (d + 1))) :
    (∑ x : ZMod (n * n ^ (k + 1)), ZMod.stdAddChar
      ((a : ZMod (n * n ^ (k + 1))) * x ^ (d + 1))) = ((n ^ (k + 1) : ℕ) : ℂ) := by
  have hd : d ≠ 0 := by omega
  have hm : n ∣ n ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right n (n ^ k)
  rw [sum_digit_equiv (fun x : ZMod (n * n ^ (k + 1)) =>
    ZMod.stdAddChar ((a : ZMod (n * n ^ (k + 1))) * x ^ (d + 1)))]
  simp_rw [sum_monomial_fiber hm]
  have hterm (y : Fin (n ^ (k + 1))) :
      (if n ∣ a * (d + 1) * y.val ^ d then
        (n : ℂ) * ZMod.stdAddChar ((a : ZMod (n * n ^ (k + 1))) *
          (y.val : ZMod (n * n ^ (k + 1))) ^ (d + 1))
        else 0) = if n ∣ y.val then (n : ℂ) else 0 := by
    simp only [h.dvd_mul_left, hsq.dvd_pow_iff_dvd hd]
    by_cases hy : n ∣ y.val
    · rw [if_pos hy, if_pos hy]
      have hpow : n ^ (k + 2) ∣ y.val ^ (d + 1) :=
        (Nat.pow_dvd_pow n hkd).trans (pow_dvd_pow_of_dvd hy (d + 1))
      have hzero : (y.val : ZMod (n * n ^ (k + 1))) ^ (d + 1) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        simpa only [pow_succ' n (k + 1)] using hpow
      rw [hzero, mul_zero, AddChar.map_zero_eq_one, mul_one]
    · rw [if_neg hy, if_neg hy]
  simp_rw [hterm, pow_succ n k]
  exact sum_fin_ite_dvd n (n ^ k)

/-- Low lifts of a monomial complete additive-character sum at a squarefree base. -/
theorem sum_monomial_prime_power {n : ℕ} [NeZero n] (hsq : Squarefree n)
    (k d a : ℕ) (hk : 2 ≤ k) (hkd : k ≤ d) (h : n.Coprime (a * d)) :
    (∑ x : ZMod (n ^ k), ZMod.stdAddChar ((a : ZMod (n ^ k)) * x ^ d)) =
      ((n ^ (k - 1) : ℕ) : ℂ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, d = s + 1 := ⟨d - 1, by omega⟩
  have hj : j + 2 - 1 = j + 1 := by omega
  rw [hj]
  have htransport (m : ℕ) (hm : m = n * n ^ (j + 1)) [NeZero m] :
      (∑ x : ZMod m, ZMod.stdAddChar ((a : ZMod m) * x ^ (s + 1))) =
      ((n ^ (j + 1) : ℕ) : ℂ) := by
    subst m
    exact sum_monomial_aux hsq j s a hkd h
  exact htransport _ (pow_succ' n (j + 1))


/-- The same evaluation in complex exponential notation using least residue representatives. -/
theorem sum_monomial_prime_power_exp {n : ℕ} [NeZero n] (hsq : Squarefree n)
    (k d a : ℕ) (hk : 2 ≤ k) (hkd : k ≤ d) (h : n.Coprime (a * d)) :
    (∑ x : ZMod (n ^ k), Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((a * x.val ^ d : ℕ) : ℂ) / ((n ^ k : ℕ) : ℂ))) =
      ((n ^ (k - 1) : ℕ) : ℂ) := by
  calc
    _ = ∑ x : ZMod (n ^ k), ZMod.stdAddChar ((a : ZMod (n ^ k)) * x ^ d) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← ZMod.natCast_zmod_val x, ← Nat.cast_pow, ← Nat.cast_mul, stdAddChar_natCast]
      rw [ZMod.val_natCast_of_lt x.val_lt]
    _ = _ := sum_monomial_prime_power hsq k d a hk hkd h

end MonomialLift

theorem solution {n : ℕ} [NeZero n] (hsq : Squarefree n)
    (k d a : ℕ) (hk : 2 ≤ k) (hkd : k ≤ d) (h : n.Coprime (a * d)) :
    (∑ x : ZMod (n ^ k), ZMod.stdAddChar ((a : ZMod (n ^ k)) * x ^ d)) =
      ((n ^ (k - 1) : ℕ) : ℂ) := by
  exact MonomialLift.sum_monomial_prime_power hsq k d a hk hkd h
