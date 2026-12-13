-- Prove2me | solution 1 for ElliottHalberstam.norm_coupled_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:18:46.192813+00:00
-- url     : https://prove2.me/submissions/c8c0631e-4966-4bdc-883b-436a07246b2f

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling
import Theorems.hex_24.hex_d6.Thm_ElliottHalberstam_sum_range_eq_dft
import Theorems.hex_25.hex_44.Thm_ElliottHalberstam_geom_stdAddChar

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]
theorem solution (u v : ℕ → ℂ) (D : ℕ) (K : ℕ → ℕ) (hK : ∀ d, K d < P) :
    ‖∑ d ∈ range D, u d * ∑ k ∈ range (K d + 1), v k‖ ≤
      ‖∑ d ∈ range D, u d * (((K d + 1 : ℕ) : ℂ) / P)‖ * ‖∑ k ∈ range P, v k‖ +
        ∑ t ∈ univ.erase (0 : ZMod P), ‖(1 - ZMod.stdAddChar (-t) : ℂ)⁻¹‖ / P *
          (‖∑ d ∈ range D, u d‖ * ‖∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P))‖ +
            ‖∑ d ∈ range D, u d * ZMod.stdAddChar (-(t * ((K d + 1 : ℕ) : ZMod P)))‖ *
              ‖∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P))‖) := by
  set V : ZMod P → ℂ := fun t ↦ ∑ k ∈ range P, v k * ZMod.stdAddChar (t * (k : ZMod P)) with hV
  have hV0 : V 0 = ∑ k ∈ range P, v k := by simp [hV]
  have hexp : ∑ d ∈ range D, u d * ∑ k ∈ range (K d + 1), v k =
      (∑ d ∈ range D, u d * (((K d + 1 : ℕ) : ℂ) / P)) * V 0 +
        ∑ t ∈ univ.erase (0 : ZMod P), ((1 - ZMod.stdAddChar (-t) : ℂ)⁻¹ / P) *
          ((∑ d ∈ range D, u d -
            ∑ d ∈ range D, u d * ZMod.stdAddChar (-(t * ((K d + 1 : ℕ) : ZMod P)))) * V t) := by
    have h1 : ∀ d ∈ range D, u d * ∑ k ∈ range (K d + 1), v k =
        ∑ t : ZMod P, u d * (((∑ j ∈ range (K d + 1),
          ZMod.stdAddChar (-(t * (j : ZMod P)))) / P) * V t) := fun d _ ↦ by
      rw [sum_range_eq_dft v (hK d), mul_sum]
    rw [sum_congr rfl h1, sum_comm, ← add_sum_erase _ _ (mem_univ (0 : ZMod P))]
    congr 1
    · rw [sum_mul]
      refine sum_congr rfl fun d _ ↦ ?_
      simp
      ring
    · refine sum_congr rfl fun t ht ↦ ?_
      have ht0 : t ≠ 0 := (mem_erase.1 ht).1
      simp_rw [geom_stdAddChar ht0]
      rw [← sum_sub_distrib, sum_mul, mul_sum]
      refine sum_congr rfl fun d _ ↦ ?_
      ring
  rw [hexp, ← hV0]
  refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ ↦ ?_)
  rw [norm_mul, norm_div, Complex.norm_natCast, norm_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
