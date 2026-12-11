-- Prove2me | solution 1 for NonAbelianADERicciChasms.nonneg_mul4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:46:23.674395+00:00
-- url     : https://prove2.me/submissions/4605fb6b-4703-48fb-95eb-fa358e03c98b

import Definitions.hex_f9.hex_0d.Def_NonAbelianADERicciChasms_9H3T5C

open NonAbelianADERicciChasms

theorem solution {u v w z : Int}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hz : 0 ≤ z) :
    0 ≤ u * v * w * z :=
  Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg hu hv) hw) hz
