-- Prove2me | solution 1 for FRBSplitting.Inertial.eq_37
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:10.853162+00:00
-- url     : https://prove2.me/submissions/d97e474b-eddd-4b85-89dc-68bd1f9c3a15

import Theorems.hex_b8.hex_62.Thm_FRBSplitting_Weak_proposition_2_3

set_option autoImplicit false
open InnerProductSpace ThreeOpSplitting.Accel

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → Set H) (hF : IsMonotoneOp F) (JF : H → H) (hJF : IsResolvent 1 F JF)
    (d1 u1 v1 u0 : H) (x u : H) (hu : -u ∈ F x) :
    ‖JF (d1 - u1 - (v1 - u0)) - x‖ ^ 2 + 2 * ⟪u - u1, x - JF (d1 - u1 - (v1 - u0))⟫_ℝ ≤
      ‖d1 - x‖ ^ 2 + 2 * ⟪v1 - u0, x - d1⟫_ℝ
        + 2 * ⟪v1 - u0, d1 - JF (d1 - u1 - (v1 - u0))⟫_ℝ
        - ‖d1 - JF (d1 - u1 - (v1 - u0))‖ ^ 2 := by
  have h := FRBSplitting.Weak.proposition_2_3 F hF JF hJF d1 u u1 v1 u0
    (JF (d1 - u1 - (v1 - u0))) rfl x u hu
  simpa only [sub_self, inner_zero_left, mul_zero, sub_zero] using h
