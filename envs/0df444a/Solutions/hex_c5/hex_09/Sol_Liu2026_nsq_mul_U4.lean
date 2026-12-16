-- Prove2me | solution 1 for Liu2026.nsq_mul_U4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:23:47.142025+00:00
-- url     : https://prove2.me/submissions/ce499372-0fe4-45f5-ab5f-646dd033963a

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
namespace Liu2026

open Matrix

theorem _root_.solution (p : ℕ) (X : Matrix (Fin p) (Fin 2) ℂ) (u : Fin 4) :
    nsq (X * U4 u) = nsq X := by
  have hU : U4 u * (U4 u)ᴴ = 1 := by
    fin_cases u <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [U4, σ1, σ2, σ3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])
  unfold nsq
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hU, Matrix.mul_one]

end Liu2026

