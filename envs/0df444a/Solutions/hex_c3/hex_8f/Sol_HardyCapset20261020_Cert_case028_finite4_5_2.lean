-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:42:31.259669+00:00
-- url     : https://prove2.me/submissions/e291fc26-73cc-455d-8fc2-21dbc7a5a0cd

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 20+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[20+j.val]! else true) &&
    (if 20+j.val < certificate028.pool.size then localCoverB certificate028 (20+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
