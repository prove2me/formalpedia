-- Prove2me | solution 1 for Immanant2QuotientRG.non_column_content_jump
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:13:47.136861+00:00
-- url     : https://prove2.me/submissions/078e47de-e5e0-4778-94b8-274ef159a489

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (w : Int) :
    (-(w - 1) * (w - 2) + 2) - (-(w * (w - 1))) = 2 * w := by
  have h1 : (w - 1) * (w - 2) = w * w - 3 * w + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : w * (w - 1) = w * w - w := by
    rw [Int.mul_sub]; omega
  have h3 : -(w - 1) * (w - 2) = -((w - 1) * (w - 2)) := Int.neg_mul (w - 1) (w - 2)
  rw [h3, h1, h2]
  omega
