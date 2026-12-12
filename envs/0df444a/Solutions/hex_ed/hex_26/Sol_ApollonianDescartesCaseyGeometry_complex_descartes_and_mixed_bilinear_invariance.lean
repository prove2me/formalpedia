-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.complex_descartes_and_mixed_bilinear_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:13:09.96699+00:00
-- url     : https://prove2.me/submissions/672d725f-196b-4978-a482-0b55a8b2dc42

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution
    (b1 b2 b3 b4 u1 u2 u3 u4 v1 v2 v3 v4 : Int) :
    let b4' := 2 * (b1 + b2 + b3) - b4;
    let u4' := 2 * (u1 + u2 + u3) - u4;
    let v4' := 2 * (v1 + v2 + v3) - v4;
    let cRe := fun x1 x2 x3 x4 y1 y2 y3 y4 : Int =>
      2 * ((x1 ^ 2 - y1 ^ 2) + (x2 ^ 2 - y2 ^ 2) + (x3 ^ 2 - y3 ^ 2) + (x4 ^ 2 - y4 ^ 2))
      - ((x1 + x2 + x3 + x4) ^ 2 - (y1 + y2 + y3 + y4) ^ 2);
    let cIm := fun x1 x2 x3 x4 y1 y2 y3 y4 : Int =>
      4 * (x1 * y1 + x2 * y2 + x3 * y3 + x4 * y4) - 2 * (x1 + x2 + x3 + x4) * (y1 + y2 + y3 + y4);
    let mBil := fun p1 p2 p3 p4 q1 q2 q3 q4 : Int =>
      2 * (p1 * q1 + p2 * q2 + p3 * q3 + p4 * q4) - (p1 + p2 + p3 + p4) * (q1 + q2 + q3 + q4);
    cRe u1 u2 u3 u4' v1 v2 v3 v4' = cRe u1 u2 u3 u4 v1 v2 v3 v4 ∧
    cIm u1 u2 u3 u4' v1 v2 v3 v4' = cIm u1 u2 u3 u4 v1 v2 v3 v4 ∧
    mBil b1 b2 b3 b4' u1 u2 u3 u4' = mBil b1 b2 b3 b4 u1 u2 u3 u4 ∧
    mBil b1 b2 b3 b4' v1 v2 v3 v4' = mBil b1 b2 b3 b4 v1 v2 v3 v4 := by
  dsimp only
  refine ⟨by grind, by grind, by grind, by grind⟩
