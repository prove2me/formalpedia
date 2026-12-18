-- Prove2me | solution 1 for Han2026Stern.psi_mahler
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:06:00.822313+00:00
-- url     : https://prove2.me/submissions/0dbd0f03-b01f-4fb1-883f-d1fb5f5689ee

import Theorems.hex_28.hex_a3.Thm_Han2026Stern_stern_rec
import Theorems.hex_21.hex_72.Thm_Han2026Stern_psi_spec

open Han2026Stern PowerSeries

private theorem rho_coeff (F : PowerSeries ℤ) (n : ℕ) :
    coeff n ((1 + X + X ^ 2) * F) = coeff n F +
      (if 1 ≤ n then coeff (n - 1) F else 0) + (if 2 ≤ n then coeff (n - 2) F else 0) := by
  rw [add_mul, add_mul, one_mul, map_add, map_add, coeff_X_pow_mul',
    ← pow_one (X : PowerSeries ℤ), coeff_X_pow_mul']

private theorem inverse_eq :
    (1 + X + X ^ 2) * invOfUnit G 1 = expand 2 (by decide) (invOfUnit G 1) := by
  have hg : G = (1 + X + X ^ 2) * expand 2 (by decide) G := by
    ext n
    rw [rho_coeff]
    simp only [coeff_expand, G, coeff_mk]
    rcases n with _ | _ | n
    · norm_num
    · norm_num [stern_rec.2.2 1 le_rfl |>.1]
    · have he := stern_rec.2.2 (n / 2 + 1) (by omega)
      have ho := stern_rec.2.2 (n / 2 + 2) (by omega)
      split_ifs <;> try omega
      all_goals
        simp only [add_zero, zero_add]
        first
        | rw [add_comm (stern _)]
          convert he.2 using 1 <;> congr 2 <;> omega
        | convert ho.1 using 1 <;> congr 1 <;> omega
  have h := mul_invOfUnit G 1 (by exact stern_rec.2.1)
  have hex := congrArg (expand 2 (by decide) (R := ℤ)) h
  rw [map_mul, map_one] at hex
  calc
    _ = (1 + X + X ^ 2) * invOfUnit G 1 *
        (expand 2 (by decide) G * expand 2 (by decide) (invOfUnit G 1)) := by rw [hex, mul_one]
    _ = ((1 + X + X ^ 2) * expand 2 (by decide) G * invOfUnit G 1) *
        expand 2 (by decide) (invOfUnit G 1) := by ring
    _ = _ := by rw [← hg, h, one_mul]

theorem solution (k : ℕ) :
    psi k + (if 1 ≤ k then psi (k - 1) else 0) + (if 2 ≤ k then psi (k - 2) else 0) =
      (if k = 0 then 1 else 0) + (if 3 ≤ k ∧ (k - 3) % 2 = 0 then psi ((k - 3) / 2) else 0) := by
  have h := inverse_eq
  rw [psi_spec] at h
  simp only [map_add, map_sub, map_one, map_mul, map_pow, map_ofNat, expand_X] at h
  have hh : (1 + X + X ^ 2) * mk psi = 1 + X ^ 3 * expand 2 (by decide) (mk psi) := by
    apply mul_left_cancel₀ (show (2 * X ^ 3 : PowerSeries ℤ) ≠ 0 by
      apply mul_ne_zero _ (pow_ne_zero _ X_ne_zero)
      intro e
      have e' := congrArg (constantCoeff (R := ℤ)) e
      norm_num [map_ofNat] at e')
    linear_combination h
  have hc := congrArg (coeff k) hh
  simp only [rho_coeff, map_add, coeff_X_pow_mul', coeff_expand, Nat.dvd_iff_mod_eq_zero,
    coeff_one, coeff_mk] at hc
  split_ifs at * <;> omega
