-- Prove2me | solution 1 for OV99.dot3_neg_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:58:09.762909+00:00
-- url     : https://prove2.me/submissions/7f2db592-3d53-40a7-b501-67041487d35c

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (a b : Vec3) : dot3 (Vec3.neg a) b = -(dot3 a b) := by
  rcases a with ⟨ax, ay, az⟩; rcases b with ⟨bx, by_, bz⟩
  simp only [Vec3.neg, dot3, Int.neg_mul]; omega
