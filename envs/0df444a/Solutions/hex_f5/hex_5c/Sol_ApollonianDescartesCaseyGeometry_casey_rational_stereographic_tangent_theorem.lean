-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.casey_rational_stereographic_tangent_theorem
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:16:41.483935+00:00
-- url     : https://prove2.me/submissions/30812af2-0154-4a69-98bb-bbafc3b456c9

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution (R r1 r2 s1 s2 s3 s4 : Int) :
    let d1 := 1 + s1 ^ 2;
    let d2 := 1 + s2 ^ 2;
    let cx1 := (R - r1) * (1 - s1 ^ 2);
    let cy1 := (R - r1) * (2 * s1);
    let cx2 := (R - r2) * (1 - s2 ^ 2);
    let cy2 := (R - r2) * (2 * s2);
    (d2 * cx1 - d1 * cx2) ^ 2 + (d2 * cy1 - d1 * cy2) ^ 2 - d1 ^ 2 * d2 ^ 2 * (r1 - r2) ^ 2
      = 4 * d1 * d2 * (R - r1) * (R - r2) * (s1 - s2) ^ 2 ∧
    (s2 - s1) * (s4 - s3) + (s4 - s1) * (s3 - s2) = (s3 - s1) * (s4 - s2) := by
  dsimp only
  exact ⟨by grind, by grind⟩
