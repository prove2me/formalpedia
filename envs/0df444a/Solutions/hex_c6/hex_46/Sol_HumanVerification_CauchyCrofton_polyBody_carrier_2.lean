-- Prove2me | solution 2 for HumanVerification.CauchyCrofton.polyBody_carrier
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:53.790316+00:00
-- url     : https://prove2.me/submissions/85647444-e60d-4de7-bb5a-47ed7dd9f812

import Mathlib
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}
theorem solution (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    ((polyBody K A h0 : Body) : Set Point2) = polySet K A := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Point2; try unfold polySet; first | rfl | ring | abel | norm_num | simp_all | grind)
