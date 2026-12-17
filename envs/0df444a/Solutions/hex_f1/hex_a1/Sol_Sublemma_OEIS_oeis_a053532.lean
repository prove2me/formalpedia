-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a053532
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:10:00.366728+00:00
-- url     : https://prove2.me/submissions/9deca9fb-9e81-4b62-822d-8484eecf6552

import Mathlib
import Definitions.hex_de.hex_08.Def_Sublemma_Rem_oeis_a053532

set_option autoImplicit false

open Problem
open PowerSeries

-- Same ODE argument as the merged proof by @justusklocke-cloud: (2 - 2X) Y' = Y from the
-- central binomial recurrence, E' = E P', hence (2 - 2X) egf' = X^3 egf; read off coefficient m + 3.

namespace A053532

open Problem PowerSeries

lemma key (k : ℕ) :
    2 * ((Nat.centralBinom (k + 1) : ℚ) / (4 : ℚ) ^ (k + 1) * ((k : ℚ) + 1))
      = (2 * (k : ℚ) + 1) * ((Nat.centralBinom k : ℚ) / (4 : ℚ) ^ k) := by
  have hc : ((k : ℚ) + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  rw [pow_succ]
  field_simp
  linear_combination 2 * hc

lemma hg : (C 2 - C 2 * X) * (derivative ℚ) egf = X ^ 3 * egf := by
  have hY : (C 2 - C 2 * X) * (derivative ℚ) Y = Y := by
    ext n
    rw [sub_mul, mul_assoc, map_sub, coeff_C_mul, coeff_C_mul]
    rcases n with _ | m
    · have h := key 0
      rw [coeff_zero_X_mul, coeff_derivative]
      simp only [Y, coeff_mk]
      push_cast at h ⊢
      linear_combination h
    · have h := key (m + 1)
      rw [coeff_succ_X_mul, coeff_derivative, coeff_derivative]
      simp only [Y, coeff_mk]
      push_cast at h ⊢
      linear_combination h
  have dP : (derivative ℚ) P = C (-1 / 2) * (1 + X + X ^ 2) := by
    ext n
    rw [coeff_derivative]
    rcases n with _ | _ | _ | n <;>
      simp [P, mul_add, ← mul_assoc, coeff_mul_X_pow', coeff_C_mul, ← map_ofNat C] <;> norm_num
  have dE : (derivative ℚ) E = E * (derivative ℚ) P := by
    rw [E, derivative_subst (HasSubst.of_constantCoeff_zero' (by simp [P])), derivative_exp]
  have hcc : (C 2 : PowerSeries ℚ) * C (-1 / 2) = -1 := by
    rw [← map_mul]
    norm_num
  rw [egf, Derivation.leibniz, smul_eq_mul, smul_eq_mul, dE, dP]
  linear_combination E * hY + Y * E * (1 - X ^ 3) * hcc

end A053532

open Problem PowerSeries in
theorem solution : ∀ n : ℕ, 4 ≤ n →
    2*a n+2*(-(n:ℚ)+1)*a (n-1)-((n:ℚ)-1)*((n:ℚ)-2)*((n:ℚ)-3)*a (n-4)=0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h := congrArg (coeff (m + 3)) A053532.hg
  rw [sub_mul, mul_assoc, map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_derivative,
    coeff_derivative, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel] at h
  simp only [add_assoc, Nat.reduceAdd] at h
  simp only [a, show m + 4 - 1 = m + 3 by omega, show m + 4 - 4 = m by omega, Nat.factorial_succ]
  push_cast at h ⊢
  linear_combination ((m.factorial : ℚ) * (m + 1) * (m + 2) * (m + 3)) * h
