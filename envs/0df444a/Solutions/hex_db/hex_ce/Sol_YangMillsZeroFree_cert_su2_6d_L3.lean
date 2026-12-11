-- Prove2me | solution 1 for YangMillsZeroFree.cert_su2_6d_L3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:02:10.219672+00:00
-- url     : https://prove2.me/submissions/fc6f7cea-d68c-4df2-9d0d-876ba56e2ebd

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    checkSU2Cert 10 40 9 true
      45250917 2021156 3 55000000 250000000 1135000000 1380000000 1135000000 = true := by
  decide
