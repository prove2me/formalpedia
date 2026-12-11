-- Prove2me | solution 1 for YangMillsZeroFree.cert_su2_5d_L3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:01:58.840919+00:00
-- url     : https://prove2.me/submissions/3c1d692a-9d1d-4cdd-9913-81cc26359180

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    checkSU2Cert 8 24 9 true
      60395811 3595857 3 55000000 250000000 1120000000 1340000000 1120000000 = true := by
  decide
