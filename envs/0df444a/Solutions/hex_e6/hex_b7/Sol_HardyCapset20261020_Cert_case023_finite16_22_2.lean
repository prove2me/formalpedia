-- Prove2me | solution 2 for HardyCapset20261020.Cert.case023_finite16_22
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:48:34.511668+00:00
-- url     : https://prove2.me/submissions/e6f79960-35dc-4d6c-860a-04a8d6b2eda3

import Definitions.hex_f6.hex_42.Def_HardyCapsetCertificate02320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 352+j.val < certificate023.rows.size then rowB certificate023 certificate023.rows[352+j.val]! else true) &&
    (if 352+j.val < certificate023.pool.size then localCoverB certificate023 (352+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
