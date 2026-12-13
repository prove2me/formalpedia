-- Prove2me | solution 3 for SpherePacking.Alternative.schwartzDilation_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.725793+00:00
-- url     : https://prove2.me/submissions/234b9a82-4c8b-436a-aa53-1990a8d0b44d

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory
open scoped FourierTransform Real Topology
open SpherePacking SpherePacking.Alternative
theorem solution {d : ℕ} (a : ℝ) (ha : a ≠ 0)
    (f : Schwartz d) (x : Ambient d) :
    schwartzDilation a ha f x = f (a • x) := by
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
  | (try unfold schwartzDilation; first | rfl | simp_all | ring | omega | grind | aesop)
