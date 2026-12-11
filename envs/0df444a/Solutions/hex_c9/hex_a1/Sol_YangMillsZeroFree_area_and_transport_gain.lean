-- Prove2me | solution 1 for YangMillsZeroFree.area_and_transport_gain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:00:30.102782+00:00
-- url     : https://prove2.me/submissions/c3c4b362-8aa0-42c1-b02d-38cd3ced919f

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    (171 * 171 : Nat) * 100 = 361 * (90 * 90) ∧
    (171 : Nat) ^ 4 > 13 * (90 : Nat) ^ 4 ∧
    (175 : Nat) ^ 4 > 14 * (90 : Nat) ^ 4 := by
  refine ⟨by decide, by decide, by decide⟩
