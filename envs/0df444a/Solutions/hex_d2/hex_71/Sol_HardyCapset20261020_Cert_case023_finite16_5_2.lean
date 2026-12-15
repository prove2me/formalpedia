-- Prove2me | solution 2 for HardyCapset20261020.Cert.case023_finite16_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:43:27.490238+00:00
-- url     : https://prove2.me/submissions/09c602e2-0160-40d5-95b5-1f8d719baf37

import Definitions.hex_f6.hex_42.Def_HardyCapsetCertificate02320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 80+j.val < certificate023.rows.size then rowB certificate023 certificate023.rows[80+j.val]! else true) &&
    (if 80+j.val < certificate023.pool.size then localCoverB certificate023 (80+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
