-- Prove2me | solution 1 for Sublemma.MO.mo_303008
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T02:14:26.031212+00:00
-- url     : https://prove2.me/submissions/cf93a184-cc97-44eb-82fb-89a16955c7cc

import Mathlib
import Definitions.hex_61.hex_4d.Def_Sublemma_Rem_mo_303008

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Problem

/-- `U a b c` is the block matrix `[[I, S], [0, I]]` with `S = !![a,c;c,b]` symmetric,
and `J` is `[[0, I], [-I, 0]]`.  Then `Uᵀ J U = [[0, I], [-I, S - Sᵀ]] = J`, and
symmetrically `U J Uᵀ = J`; symmetry of `S` is exactly what makes the corner vanish. -/
theorem solution : ∀ a b c : ℝ,
    (U a b c).transpose * J * U a b c = J ∧
    U a b c * J * (U a b c).transpose = J := by
  intro a b c
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, J, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
