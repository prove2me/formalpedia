-- Prove2me | solution 2 for ReciprocityTheory.GeometryOfNumbersTheory.pgtlBil_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:59.667421+00:00
-- url     : https://prove2.me/submissions/0327dfbe-b9d2-4c29-a1a4-a4122f856afc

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
  rfl
