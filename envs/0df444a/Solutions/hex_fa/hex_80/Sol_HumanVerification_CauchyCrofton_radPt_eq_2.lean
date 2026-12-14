-- Prove2me | solution 2 for HumanVerification.CauchyCrofton.radPt_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:32.584268+00:00
-- url     : https://prove2.me/submissions/2d19e66f-d9e9-4e22-92f5-41f88234f614

import Mathlib
import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
theorem solution (K : Body) (θ : ℝ) : radPt K θ = rad K θ • circleVec θ := by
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
  | (try unfold radPt; try unfold rad; try unfold circleVec; first | rfl | ring | abel | norm_num | simp_all | grind)
