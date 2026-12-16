-- Prove2me | solution 1 for Liu2026.hq_normsq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:25:15.097763+00:00
-- url     : https://prove2.me/submissions/357c8ffa-3497-4e65-81e4-70926a0bab61

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
namespace Liu2026

open Matrix

theorem _root_.solution (α β : ℂ) :
    let h : Matrix (Fin 2) (Fin 2) ℂ := !![α, β; -(starRingEnd ℂ) β, (starRingEnd ℂ) α]
    hᴴ * h = ((Complex.normSq α + Complex.normSq β : ℝ) : ℂ) • 1 ∧
      h * hᴴ = ((Complex.normSq α + Complex.normSq β : ℝ) : ℂ) • 1 := by
  intro h
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [h, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ext_iff,
      Complex.normSq_apply]
  all_goals (try ring_nf)
  all_goals (try simp)

end Liu2026

