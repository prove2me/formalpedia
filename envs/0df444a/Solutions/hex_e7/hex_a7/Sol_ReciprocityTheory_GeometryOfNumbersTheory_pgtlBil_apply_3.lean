-- Prove2me | solution 3 for ReciprocityTheory.GeometryOfNumbersTheory.pgtlBil_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:39.923648+00:00
-- url     : https://prove2.me/submissions/d1745465-d2c6-4101-bdbb-b91961649512

import Mathlib
import Definitions.hex_f2.hex_5d.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_TaylorLeviSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open Complex
variable {D : ℕ}
theorem solution (B : (Fin D → ℂ) →L[ℝ] (Fin D → ℂ) →L[ℝ] ℝ) (z w : Fin D → ℂ) :
    pgtlBil B z w = pgtlCx (pgtlDz B z) w := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold pgtlBil; try unfold pgtlCx; try unfold pgtlDz; first | rfl | simp_all | ring | omega | grind | aesop)
