-- Prove2me | solution 2 for YangMillsZeroFree.area_and_transport_gain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:03:16.689077+00:00
-- url     : https://prove2.me/submissions/0dd67e8e-1cad-4485-a0a7-1e76594005d9

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    (171 * 171 : Nat) * 100 = 361 * (90 * 90) ∧
    (171 : Nat) ^ 4 > 13 * (90 : Nat) ^ 4 ∧
    (175 : Nat) ^ 4 > 14 * (90 : Nat) ^ 4 := by
  decide
