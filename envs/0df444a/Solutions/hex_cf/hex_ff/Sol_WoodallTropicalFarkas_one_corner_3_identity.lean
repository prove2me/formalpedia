-- Prove2me | solution 1 for WoodallTropicalFarkas.one_corner_3_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:53:19.615328+00:00
-- url     : https://prove2.me/submissions/ea2e6dd0-749f-4e95-b0ca-9ccff69cd698

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution
    (m30 m31 m32 f0_3 f1_3 b0 b1 b2 b3 : Int)
    (hf0 : f0_3 = b0 + b1 + b2 + b3)
    (hf1 : f1_3 = b0 + b1 + b2 + b3)
    (ht0 : m30 = 3 * b0) (ht1 : m31 = 3 * b1) (ht2 : m32 = 3 * b2) :
    (m30 + m31 + m32) + b1 + b2 + 2 * b3 - (f0_3 + f1_3) = b0 + 2 * b1 + 2 * b2 := by
  omega
