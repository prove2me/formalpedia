-- Prove2me | solution 1 for YangMillsZeroFree.cert_su2_4d_nocube
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:00:57.533971+00:00
-- url     : https://prove2.me/submissions/786c7ee2-be84-4afe-9ac5-6b9d4bdf81b9

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem solution :
    checkSU2Cert 6 12 6 false
      85170820 3443790 15 78000000 350000000 1083000000 1269000000 1083000000 = true := by
  decide
