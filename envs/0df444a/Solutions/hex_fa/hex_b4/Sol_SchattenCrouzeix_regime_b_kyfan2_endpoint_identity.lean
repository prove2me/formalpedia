-- Prove2me | solution 1 for SchattenCrouzeix.regime_b_kyfan2_endpoint_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:47:18.353366+00:00
-- url     : https://prove2.me/submissions/53f32232-f5e6-487d-b9d5-71012e5ff111

import Definitions.hex_3d.hex_bb.Def_SchattenCrouzeixCore_87XAZ9

open SchattenCrouzeix

theorem solution (r c : Int) :
    4 * (r * r) + (c * c) * (r * r) = (4 + c * c) * (r * r) := by
  rw [Int.add_mul]
