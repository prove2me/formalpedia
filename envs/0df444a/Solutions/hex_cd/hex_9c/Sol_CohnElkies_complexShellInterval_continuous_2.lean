-- Prove2me | solution 2 for CohnElkies.complexShellInterval_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:58:36.899476+00:00
-- url     : https://prove2.me/submissions/f952aaf3-518b-47cf-9259-b787877a6c2a

import Mathlib
import Definitions.hex_6a.hex_34.Def_SpherePacking
set_option autoImplicit true
open CohnElkies
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
noncomputable section
open Filter Set MeasureTheory intervalIntegral
open scoped ContDiff FourierTransform Interval RealInnerProductSpace Topology
theorem solution
    (w : ℝ → ℝ) (hw : Continuous w)
    {a b : ℝ} (hab : a ≤ b) :
    Continuous (fun z : ℂ =>
      ∫ x in a..b,
        (w x : ℂ) * (Complex.cos ((x : ℂ) * z) - 1)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
