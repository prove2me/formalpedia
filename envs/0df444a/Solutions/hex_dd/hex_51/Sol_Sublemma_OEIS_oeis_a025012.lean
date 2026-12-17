-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a025012
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:09:35.744344+00:00
-- url     : https://prove2.me/submissions/2f4da502-620a-45df-9aa1-2dd5a00bb153

import Mathlib
import Definitions.hex_5e.hex_52.Def_Sublemma_Rem_oeis_a025012

set_option autoImplicit false

open Problem

namespace A025012

open Polynomial

def w : ℕ → ℤ → ℕ
  | 0, z => if z = 0 then 1 else 0
  | n + 1, z => w n (z + 3) + w n (z + 2) + w n (z + 1) + w n z + w n (z - 1) + w n (z - 2) + w n (z - 3)

theorem ws (n : ℕ) (z : ℤ) : w n (-z) = w n z := by
  induction n generalizing z with
  | zero => simp [w]
  | succ n ih =>
    have hp (i : ℤ) : w n (-z + i) = w n (z - i) := by rw [← ih]; ring_nf
    have hm (i : ℤ) : w n (-z - i) = w n (z + i) := by rw [← ih]; ring_nf
    simp only [w, hp, hm, ih z]
    ac_rfl

theorem wa (n : ℕ) : Antitone (fun d : ℕ => w n d) := by
  induction n with
  | zero =>
    intro i j hij
    simp only [w]
    split_ifs <;> omega
  | succ n ih =>
    refine antitone_nat_of_succ_le fun d => ?_
    have h : w n (d + 4) ≤ w n (d - 3) := by
      by_cases hd : 3 ≤ d
      · simpa [Nat.cast_sub hd] using ih (a := d - 3) (b := d + 4) (by omega)
      · simpa only [Nat.cast_add, Nat.cast_ofNat, show ((3 - d : ℕ) : ℤ) = -(d - 3) by omega, ws] using
          ih (a := 3 - d) (b := d + 4) (by omega)
    simp only [w, Nat.cast_succ, sub_eq_add_neg, add_assoc] at *
    norm_num at h ⊢
    omega

theorem wm (n : ℕ) (z : ℤ) : w n z ≤ w n 0 := by
  by_cases hz : 0 ≤ z
  · simpa only [Nat.cast_zero, Int.toNat_of_nonneg hz] using wa n (Nat.zero_le z.toNat)
  · simpa only [Nat.cast_zero, Int.toNat_of_nonneg (by omega : 0 ≤ -z), ws] using wa n (Nat.zero_le (-z).toNat)

noncomputable def zc (p : ℕ[X]) (z : ℤ) : ℕ := if 0 ≤ z then p.coeff z.toNat else 0

theorem zw (n : ℕ) (z : ℤ) : zc ((∑ i ∈ Finset.range 7, X ^ i) ^ n) z = w n (z - 3 * n) := by
  induction n generalizing z with
  | zero =>
    simp only [pow_zero, zc, coeff_one, w, Nat.cast_zero, mul_zero, sub_zero]
    split_ifs <;> omega
  | succ n ih =>
    have hs (q : ℕ[X]) (i : ℕ) : zc (q * X ^ i) z = zc q (z - i) := by
      simp only [zc, coeff_mul_X_pow']
      split_ifs <;> first | rfl | omega | congr 1; omega
    have ha (q r : ℕ[X]) (z : ℤ) : zc (q + r) z = zc q z + zc r z := by
      by_cases h : 0 ≤ z <;> simp [zc, h]
    rw [pow_succ]
    generalize (∑ i ∈ Finset.range 7, X ^ i : ℕ[X]) ^ n = P at ih ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_add, zero_add, ha, hs, ih, w,
      Nat.cast_succ]
    norm_num
    ring_nf

noncomputable def p : ℤ[X] := 1 + X + X^2 + X^3 + X^4 + X^5 + X^6

theorem ae (n : ℕ) : (Problem.a n : ℤ) = (p ^ n).coeff (3 * n) := by
  have h (k : ℕ) := zw n k
  simp only [zc, Nat.cast_nonneg, if_true, Int.toNat_natCast] at h
  have hp : (∑ i ∈ Finset.range 7, X ^ i : ℕ[X]).map (Nat.castRingHom ℤ) = p := by
    norm_num [Finset.sum_range_succ, p]
  rw [← hp, ← Polynomial.map_pow, coeff_map, Problem.a]
  congr 1
  refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.le_sup (Finset.mem_range.2 (by omega)))
  rw [h, h]
  simpa using wm n _

noncomputable def q (n : ℤ) : ℤ[X] :=
    C (-9*n^2+9*n-2) * (1 - X^36) +
    C (-57*n^2+56*n-12) * (X - X^35) +
    C (-211*n^2+202*n-42) * (X^2 - X^34) +
    C (-610*n^2+778*n-264) * (X^3 - X^33) +
    C (-1498*n^2+2464*n-1050) * (X^4 - X^32) +
    C (-3268*n^2+6376*n-3012) * (X^5 - X^31) +
    C (-5627*n^2+9857*n-1666) * (X^6 - X^30) +
    C (-8195*n^2+9484*n+8700) * (X^7 - X^29) +
    C (-10403*n^2+817*n+35190) * (X^8 - X^28) +
    C (-9992*n^2-39308*n+143696) * (X^9 - X^27) +
    C (-4966*n^2-125367*n+362634) * (X^10 - X^26) +
    C (7798*n^2-277270*n+726516) * (X^11 - X^25) +
    C (10321*n^2-327981*n+862254) * (X^12 - X^24) +
    C (19267*n^2-419850*n+1078056) * (X^13 - X^23) +
    C (34137*n^2-547801*n+1367460) * (X^14 - X^22) +
    C (19586*n^2-387918*n+1004840) * (X^15 - X^21) +
    C (23843*n^2-370887*n+932736) * (X^16 - X^20) +
    C (12629*n^2-197016*n+496872) * (X^17 - X^19)

noncomputable def t (j : ℕ) (b : ℤ) : ℤ[X] := C b * X^(3*j) * p^(7-j)

noncomputable def L (n : ℤ) : ℤ[X] :=
    t 0 (3*n*(3*n-1)*(3*n-2)) +
    t 1 (41*n^3-723*n^2+1132*n-456) +
    t 2 (7*(-383*n^3+2607*n^2-5992*n+4608)) +
    t 3 (49*(-83*n^3+1317*n^2-6706*n+10512)) +
    t 4 (343*(199*n^3-2487*n^2+10394*n-14496)) +
    t 5 (2401*(n-4)*(43*n^2-437*n+1116)) +
    t 6 (-(16807*(n-4)*(n-5)*(5*n-24))) +
    t 7 (-(117649*(n-5)*(n-6)*(n-4)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem cert (n : ℤ) :
    L n = p * X * (q n).derivative + (C (n-6) * X * p.derivative - C (3*n) * p) * q n := by
  unfold L t p q
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    derivative_one, zero_mul, zero_add]
  simp only [map_mul, map_pow, map_sub, map_add, map_neg, map_ofNat, map_one, Nat.cast_ofNat]
  norm_num1
  ring

theorem cl (m : ℕ) : (p^m * L (m+7)).coeff (3*(m+7)) = 0 := by
  let f := p^(m+1) * q (m+7)
  have h : p^m * L (m+7) = X * f.derivative - C (↑(3*(m+7)) : ℤ) * f := by
    rw [cert]
    dsimp only [f]
    rw [derivative_mul, derivative_pow_succ, pow_succ]
    push_cast
    ring_nf
  rw [h, show 3 * (m + 7) = 3 * m + 20 + 1 by ring, coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
  push_cast
  ring_nf

theorem ct (m j : ℕ) (b : ℤ) (hj : j ≤ 7) :
    (p^m * t j b).coeff (3*(m+7)) = b * Problem.a (m + 7 - j) := by
  rw [t, show p^m * (C b * X^(3*j) * p^(7-j)) = C b * (p^(m+7-j) * X^(3*j)) by
    rw [show m + 7 - j = m + (7 - j) by omega, pow_add]; ring, coeff_C_mul, show 3*(m+7) = 3*(m+7-j)+3*j by omega,
    coeff_mul_X_pow, ae]

end A025012

theorem solution : ∀ n : ℕ, 7 ≤ n →
    3 * (n : ℤ) * (3 * n - 1) * (3 * n - 2) * a n
      + (41 * (n : ℤ) ^ 3 - 723 * n ^ 2 + 1132 * n - 456) * a (n - 1)
      + 7 * (-383 * (n : ℤ) ^ 3 + 2607 * n ^ 2 - 5992 * n + 4608) * a (n - 2)
      + 49 * (-83 * (n : ℤ) ^ 3 + 1317 * n ^ 2 - 6706 * n + 10512) * a (n - 3)
      + 343 * (199 * (n : ℤ) ^ 3 - 2487 * n ^ 2 + 10394 * n - 14496) * a (n - 4)
      + 2401 * ((n : ℤ) - 4) * (43 * n ^ 2 - 437 * n + 1116) * a (n - 5)
      - 16807 * ((n : ℤ) - 4) * (n - 5) * (5 * n - 24) * a (n - 6)
      - 117649 * ((n : ℤ) - 5) * (n - 6) * (n - 4) * a (n - 7) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := A025012.cl m
  simp (disch := omega) only [A025012.L, mul_add (A025012.p ^ m), Polynomial.coeff_add, A025012.ct] at h
  push_cast at h ⊢
  linear_combination h
