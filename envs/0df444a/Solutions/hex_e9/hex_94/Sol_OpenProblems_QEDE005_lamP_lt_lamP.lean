-- Prove2me | solution 1 for OpenProblems.QEDE005.lamP_lt_lamP
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-30T18:24:33.135166+00:00
-- url     : https://prove2.me/submissions/26998114-01cf-403e-bc06-ce1aad163da1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c0.hex_15.Def_QED_E005
import Theorems.hex_d2.hex_a7.Thm_OpenProblems_QEDE005_lamP_hasDerivAt
import Theorems.hex_81.hex_f3.Thm_OpenProblems_QEDE005_lamP_deriv_pos
import Theorems.hex_54.hex_7f.Thm_OpenProblems_QEDE005_lamP_two_lt

open OpenProblems.QEDE005

/-- Strict monotonicity of the area-normalised first Dirichlet eigenvalue of the
superellipse family on `[2,∞)`, obtained from differentiability with positive derivative
on `(2,∞)` together with strictness at the disk endpoint `p = 2`. -/
theorem solution {p q : ℝ} (hp : 2 ≤ p) (hpq : p < q) :
    OpenProblems.QEDE005.LamP p < OpenProblems.QEDE005.LamP q := by
  rcases lt_or_eq_of_le hp with hp2 | rfl
  · have hcont : ContinuousOn OpenProblems.QEDE005.LamP (Set.Ioi (2 : ℝ)) := by
      intro x hx
      exact (OpenProblems.QEDE005.lamP_hasDerivAt hx).continuousAt.continuousWithinAt
    have hderiv : ∀ x ∈ interior (Set.Ioi (2 : ℝ)),
        0 < deriv OpenProblems.QEDE005.LamP x := by
      intro x hx
      rw [interior_Ioi] at hx
      exact OpenProblems.QEDE005.lamP_deriv_pos hx
    have hmono : StrictMonoOn OpenProblems.QEDE005.LamP (Set.Ioi (2 : ℝ)) :=
      strictMonoOn_of_deriv_pos (convex_Ioi (2 : ℝ)) hcont hderiv
    exact hmono (by simpa using hp2) (by simp only [Set.mem_Ioi]; linarith) hpq
  · exact OpenProblems.QEDE005.lamP_two_lt hpq
