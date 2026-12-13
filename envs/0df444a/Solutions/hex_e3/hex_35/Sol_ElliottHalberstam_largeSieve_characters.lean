-- Prove2me | solution 1 for ElliottHalberstam.largeSieve_characters
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:26:01.574242+00:00
-- url     : https://prove2.me/submissions/80d1b71d-6201-4abe-926d-e30277781bfd

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters
import Theorems.hex_68.hex_d1.Thm_ElliottHalberstam_largeSieve_characters_inv

open Finset
open ElliottHalberstam
open scoped Classical
theorem solution {Q : ℕ} (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q)‖ ^ 2 ≤
      (4 * N + 5 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  have h := largeSieve_characters_inv hQ M N (fun n ↦ (starRingEnd ℂ) (a n))
  simp only [RCLike.norm_conj] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun q hq ↦ ?_
  congr 1
  refine sum_congr rfl fun χ _ ↦ ?_
  congr 1
  have h1 : ∑ n ∈ range N, (starRingEnd ℂ) (a n) * χ⁻¹ (-((M + n : ℤ) : ZMod q)) =
      χ⁻¹ (-1) * (starRingEnd ℂ) (∑ n ∈ range N, a n * χ ((M + n : ℤ) : ZMod q)) := by
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, ← MulChar.star_apply' χ, ← MulChar.star_apply' χ,
      show (-((M + n : ℤ) : ZMod q)) = -1 * ((M + n : ℤ) : ZMod q) by ring, map_mul, star_mul']
    simp only [RCLike.star_def]
    ring
  have h2 : ‖χ⁻¹ (-1 : ZMod q)‖ = 1 := by
    have : IsUnit (-1 : ZMod q) := isUnit_one.neg
    obtain ⟨u, hu⟩ := this
    rw [← hu]; exact χ⁻¹.unit_norm_eq_one u
  rw [h1, norm_mul, h2, one_mul, RCLike.norm_conj]
