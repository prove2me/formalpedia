-- Prove2me | solution 1 for ElliottHalberstam.norm_sum_char_Ico_add_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:15:23.798083+00:00
-- url     : https://prove2.me/submissions/4fdc93a3-0e4c-4c4b-b055-1fac3a3e2209

import Mathlib
import Theorems.hex_73.hex_ea.Thm_ElliottHalberstam_sum_Ico_period

section
open Finset

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- A non-principal character sums to zero over `q` consecutive integers. -/
theorem sum_char_Ico_period {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (N : ℕ) :
    ∑ n ∈ Ico N (N + q), χ (n : ZMod q) = 0 := by
  rw [sum_Ico_period (fun j ↦ χ j) N]
  exact MulChar.sum_eq_zero_of_ne_one hχ

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a L : ℕ) :
    ‖∑ n ∈ Ico a (a + L), χ (n : ZMod q)‖ ≤ q := by
  induction L using Nat.strong_induction_on generalizing a with
  | _ L ih =>
    by_cases hL : L < q
    · refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ Ico a (a + L), ‖χ (n : ZMod q)‖ ≤ ∑ _n ∈ Ico a (a + L), (1 : ℝ) :=
            sum_le_sum fun n _ ↦ χ.norm_le_one _
        _ ≤ q := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
            exact_mod_cast (by omega : a + L - a ≤ q)
    · have hq : 0 < q := NeZero.pos q
      have h := ih (L - q) (by omega) (a + q)
      rw [← sum_Ico_consecutive _ (show a ≤ a + q by omega) (show a + q ≤ a + L by omega),
        sum_char_Ico_period hχ, zero_add]
      rwa [show a + q + (L - q) = a + L by omega] at h
