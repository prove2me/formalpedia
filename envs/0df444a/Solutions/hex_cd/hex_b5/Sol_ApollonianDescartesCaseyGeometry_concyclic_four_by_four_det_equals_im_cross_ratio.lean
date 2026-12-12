-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.concyclic_four_by_four_det_equals_im_cross_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:16:08.192898+00:00
-- url     : https://prove2.me/submissions/6f35656b-d346-4352-9e0c-fae32abf7e89

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution (x1 y1 x2 y2 x3 y3 x4 y4 : Int) :
    let u := cmul (csub (x1, y1) (x2, y2)) (csub (x3, y3) (x4, y4));
    let v := cmul (csub (x1, y1) (x4, y4)) (csub (x2, y2) (x3, y3));
    det4 (x1 ^ 2 + y1 ^ 2) x1 y1 1
         (x2 ^ 2 + y2 ^ 2) x2 y2 1
         (x3 ^ 2 + y3 ^ 2) x3 y3 1
         (x4 ^ 2 + y4 ^ 2) x4 y4 1
      = (cmul u (cconj v)).2 := by
  dsimp only [det4, det3, cmul, csub, cconj]
  grind
