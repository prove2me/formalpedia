-- Prove2me | solution 1 for HKOT23.GKKT.unit_quadratic_perturbation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:35.81761+00:00
-- url     : https://prove2.me/submissions/e8e8dfee-a15f-44e1-8849-f81e95edf1b5

import Mathlib
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {d : ℕ}
    (T : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (u v : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hv : ‖v‖=1) :
    |(inner ℂ u (T u)).re-(inner ℂ v (T v)).re| ≤ 2*‖T‖*‖u-v‖ := by
  have he : inner ℂ u (T u)-inner ℂ v (T v) =
      inner ℂ (u-v) (T u)+inner ℂ v (T (u-v)) := by
    rw [inner_sub_left,map_sub,inner_sub_right]
    ring
  calc
    _ = |(inner ℂ u (T u)-inner ℂ v (T v)).re| := by rw [Complex.sub_re]
    _ ≤ ‖inner ℂ u (T u)-inner ℂ v (T v)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖inner ℂ (u-v) (T u)‖+‖inner ℂ v (T (u-v))‖ := by rw [he]; exact norm_add_le _ _
    _ ≤ ‖u-v‖*‖T u‖+‖v‖*‖T (u-v)‖ := add_le_add
      (norm_inner_le_norm (𝕜 := ℂ) _ _) (norm_inner_le_norm (𝕜 := ℂ) _ _)
    _ ≤ ‖u-v‖*(‖T‖*‖u‖)+‖v‖*(‖T‖*‖u-v‖) := by gcongr <;> exact T.le_opNorm _
    _ = _ := by rw [hu,hv]; ring
