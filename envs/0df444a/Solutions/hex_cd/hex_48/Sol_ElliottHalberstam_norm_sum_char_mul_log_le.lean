-- Prove2me | solution 1 for ElliottHalberstam.norm_sum_char_mul_log_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:18:46.017411+00:00
-- url     : https://prove2.me/submissions/708ac12f-d892-4282-ace9-1c6aed10f931

import Mathlib
import Theorems.hex_d7.hex_6b.Thm_ElliottHalberstam_norm_sum_char_Ico_add_le
import Theorems.hex_3f.hex_ee.Thm_ElliottHalberstam_norm_sum_mul_le_of_tail

section
open Finset

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- The sum of a non-principal character over any interval `[a, b)` is at most `q` in absolute
value. -/
theorem norm_sum_char_Ico_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Ico a b, χ (n : ZMod q)‖ ≤ q := by
  by_cases hab : a ≤ b
  · have h := norm_sum_char_Ico_add_le hχ a (b - a)
    rwa [show a + (b - a) = b by omega] at h
  · rw [Ico_eq_empty (by omega), sum_empty, norm_zero]
    exact Nat.cast_nonneg q

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (Y : ℕ) :
    ‖∑ m ∈ Ico 1 (Y + 1), χ (m : ZMod q) * (Real.log m : ℂ)‖ ≤ q * Real.log Y := by
  rcases Nat.eq_zero_or_pos Y with rfl | hY
  · simp
  have hmono : Monotone fun n : ℕ ↦ Real.log n := by
    intro m n hmn
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using Real.log_natCast_nonneg n
    · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast hmn)
  have h := norm_sum_mul_le_of_tail (fun n ↦ χ (n : ZMod q)) q (Y + 1)
    (fun k ↦ norm_sum_char_Ico_le hχ k (Y + 1)) (Y - 1) 1 (fun n : ℕ ↦ Real.log n) hmono
    (by simp) (by omega)
  simpa using h
