-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a195562
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:32:53.396832+00:00
-- url     : https://prove2.me/submissions/eae84101-9b32-494c-a8bf-baa467923fff

import Mathlib
import Definitions.hex_f2.hex_16.Def_Sublemma_Rem_oeis_a195562

set_option autoImplicit false

open Problem
open PowerSeries

namespace Problem

abbrev P := ℕ × ℕ

def step (q : ℕ) (p : P) : P := (q * p.1 + p.2, p.1)

def S : ℕ → P × P × P
  | 0 => ((1,0), (1,0), (1,0))
  | n+1 => (step 1 (S n).2.1, step 3 (S n).2.2, step 1 (S n).1)

lemma pair_eq (n : ℕ) : pair n = (S n).1 := by
  let r := Real.sqrt 17
  let x := (1+r)/4
  let y := (3+r)/2
  let z := (3+r)/4
  have h : r^2 = 17 := Real.sq_sqrt (by norm_num)
  have lo : 3 < r := by nlinarith [Real.sqrt_nonneg 17]
  have hi : r < 5 := by nlinarith
  have fx : ⌊x⌋₊ = 1 := by
    apply (Nat.floor_eq_iff (by dsimp [x]; linarith)).2
    norm_num [x]; constructor <;> linarith
  have fy : ⌊y⌋₊ = 3 := by
    apply (Nat.floor_eq_iff (by dsimp [y]; linarith)).2
    norm_num [y]; constructor <;> linarith
  have fz : ⌊z⌋₊ = 1 := by
    apply (Nat.floor_eq_iff (by dsimp [z]; linarith)).2
    norm_num [z]; constructor <;> linarith
  have xy : (x-1)⁻¹ = y := by
    apply inv_eq_of_mul_eq_one_right; dsimp [x,y]; linear_combination h/8
  have yz : (y-3)⁻¹ = z := by
    apply inv_eq_of_mul_eq_one_right; dsimp [y,z]; linear_combination h/8
  have zx : (z-1)⁻¹ = x := by
    apply inv_eq_of_mul_eq_one_right; dsimp [z,x]; linear_combination h/16
  suffices conv x n = (S n).1 ∧ conv y n = (S n).2.1 ∧ conv z n = (S n).2.2 from this.1
  induction n with
  | zero => simp [conv, S]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    simp [conv, S, step, fx, fy, fz, xy, yz, zx, a, b, c]

def Inv (p : P) := p.1.Coprime p.2 ∧ p.2 ≤ p.1

lemma inv_step (q : ℕ) (p : P) (hq : 1 ≤ q) (hp : Inv p) : Inv (step q p) :=
  ⟨by simpa [step] using hp.1.symm, by dsimp [step]; nlinarith⟩

lemma invS (n : ℕ) : Inv (S n).1 ∧ Inv (S n).2.1 ∧ Inv (S n).2.2 := by
  induction n with
  | zero => simp [S, Inv]
  | succ n ih => exact ⟨inv_step _ _ (by decide) ih.2.1, inv_step _ _ (by decide) ih.2.2,
      inv_step _ _ (by decide) ih.1⟩

def value (u v : ℕ) := if (u+v)%2 = 1 then 2*(u*v) else u*v

lemma red (u v : ℕ) (cop : u.Coprime v) (hle : v ≤ u) : reduced (u,v) = value u v := by
  have hs := Nat.pow_le_pow_left hle 2
  have hp := (cop.pow_left 2).pow_right 2
  have cu := (Nat.coprime_self_sub_right hs).2 hp
  have cv := (Nat.coprime_sub_self_right hs).2 hp.symm
  have hc := (cu.of_dvd_left (dvd_pow_self u (by decide : 2 ≠ 0))).mul_left
    (cv.of_dvd_left (dvd_pow_self v (by decide : 2 ≠ 0)))
  simp only [reduced, Nat.Coprime.gcd_mul_right_cancel 2 hc, value]
  have par (a : ℕ) : a^2%2 = a%2 := by
    rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> simp [ha]
  have := par u
  have := par v
  rw [Nat.gcd_rec]
  split_ifs with h
  · rw [show (u^2-v^2)%2 = 1 by omega]; simp
  · rw [show (u^2-v^2)%2 = 0 by omega]; simp

abbrev p (n : ℕ) := (S n).1

lemma term (n : ℕ) (hn : 1 ≤ n) : a n = value (p n).1 (p n).2 := by
  rw [a, if_neg (by omega), pair_eq]
  exact red _ _ (invS n).1.1 (invS n).1.2

lemma three (n : ℕ) : p (n+3) = (5*(p n).1+4*(p n).2, 4*(p n).1+3*(p n).2) := by
  simp only [p,S,step]; congr 1 <;> ring

lemma parity (n : ℕ) : ((p (n+3)).1+(p (n+3)).2)%2 = ((p n).1+(p n).2)%2 := by
  rw [three]; dsimp; omega

lemma rec_ok : recurrence := by
  intro n hn
  simp only [term (n+9) (by omega), term n hn, term (n+6) (by omega), term (n+3) (by omega), value]
  simp only [show n+9 = n+6+3 by rfl, show n+6 = n+3+3 by rfl, parity]
  split_ifs <;> simp only [three] <;> ring

open PowerSeries in
lemma gf_ok : generatingFunction := by
  unfold generatingFunction
  have h2 : ((X^9-65*X^6-65*X^3+1) : PowerSeries ℤ) * PowerSeries.mk (fun n => (a n : ℤ))
      = PowerSeries.mk (fun n => (a n : ℤ)) - PowerSeries.C (65:ℤ) * (X^3 * PowerSeries.mk (fun n => (a n : ℤ)))
        - PowerSeries.C (65:ℤ) * (X^6 * PowerSeries.mk (fun n => (a n : ℤ)))
        + X^9 * PowerSeries.mk (fun n => (a n : ℤ)) := by
    rw [map_ofNat PowerSeries.C 65]; ring
  have h3 : (X * (X^6+24*X^5+40*X^4-2*X^3+40*X^2+24*X+1) : PowerSeries ℤ)
      = X + PowerSeries.C (24:ℤ) * X^2 + PowerSeries.C (40:ℤ) * X^3 - PowerSeries.C (2:ℤ) * X^4
        + PowerSeries.C (40:ℤ) * X^5 + PowerSeries.C (24:ℤ) * X^6 + X^7 := by
    rw [map_ofNat PowerSeries.C 24, map_ofNat PowerSeries.C 40, map_ofNat PowerSeries.C 2]; ring
  rw [h2, h3]
  ext n
  have hr := rec_ok
  simp only [map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_C_mul]
  by_cases hn : n ≤ 9
  · interval_cases n <;> simp [a, pair_eq] <;> decide +kernel
  · have h := hr (n - 9) (by omega)
    rw [show n - 9 + 9 = n by omega, show n - 9 + 6 = n - 3 by omega, show n - 9 + 3 = n - 6 by omega] at h
    have h' : (a n : ℤ) + a (n - 9) = 65 * a (n - 3) + 65 * a (n - 6) := by
      have : a n + a (n - 9) = 65 * a (n - 3) + 65 * a (n - 6) := by
        have := h; omega
      exact_mod_cast this
    split_ifs <;> omega

end Problem

theorem solution : recurrence ∧ generatingFunction :=
  ⟨Problem.rec_ok, Problem.gf_ok⟩
