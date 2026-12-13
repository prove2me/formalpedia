-- Prove2me | solution 1 for ElliottHalberstam.totient_mul_psiMod
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:16:10.633143+00:00
-- url     : https://prove2.me/submissions/8f558eaa-41b4-43c3-a251-d3d181cad038

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion
import Theorems.hex_75.hex_66.Thm_ElliottHalberstam_sum_conj_char_mul_char

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {q : ℕ} [NeZero q] (x : ℝ) (a : (ZMod q)ˣ) :
    (q.totient : ℂ) * (psiMod x q a : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * psiChar x χ := by
  simp only [psiChar, mul_sum]
  rw [sum_comm, psiMod, Complex.ofReal_sum, sum_filter, mul_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  have h := sum_conj_char_mul_char (a : ZMod q) (n : ZMod q)
  calc _ = (Λ n : ℂ) * ∑ χ : DirichletCharacter ℂ q,
        (starRingEnd ℂ) (χ a) * χ (n : ZMod q) := by
        rw [h]
        by_cases hn : (n : ZMod q) = a
        · simp [hn, a.isUnit, mul_comm]
        · have hn' : ¬ ((a : ZMod q) = n) := fun h ↦ hn h.symm
          simp [hn, hn']
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun χ _ ↦ by ring
