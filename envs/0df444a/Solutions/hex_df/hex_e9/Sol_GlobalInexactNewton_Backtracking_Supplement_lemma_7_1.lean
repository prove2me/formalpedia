-- Prove2me | solution 1 for GlobalInexactNewton.Backtracking.Supplement.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:22:04.942115+00:00
-- url     : https://prove2.me/submissions/6095130a-2f38-408e-bbc0-fb11b0d9c139

import Mathlib
import Definitions.hex_26.hex_f1.Def_GlobalInexactNewton_Backtracking_Method
import Definitions.hex_99.hex_4c.Def_GlobalInexactNewton_Backtracking_Supplement_EqualityCurves

open GlobalInexactNewton
open GlobalInexactNewton.Backtracking
open GlobalInexactNewton.Backtracking.Supplement

open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem solution (F : E → E) (hF : ContDiff ℝ 1 F) (x s : E)
    (h : ‖F x + fderiv ℝ F x s‖ < ‖F x‖) :
    inner ℝ ((fderiv ℝ F x).adjoint (F x)) s < 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      set a := F x
      set b := fderiv ℝ F x s
      have h2 : ‖a + b‖ ^ 2 < ‖a‖ ^ 2 := by
        have := norm_nonneg (a + b)
        nlinarith
      rw [norm_add_sq_real] at h2
      have hb : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
      linarith
