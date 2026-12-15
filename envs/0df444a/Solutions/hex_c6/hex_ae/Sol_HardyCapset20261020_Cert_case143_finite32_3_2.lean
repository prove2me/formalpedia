-- Prove2me | solution 2 for HardyCapset20261020.Cert.case143_finite32_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:44:59.059484+00:00
-- url     : https://prove2.me/submissions/104c53c0-bbe3-498f-96d2-b4d8fb93ed94

import Definitions.hex_12.hex_8d.Def_HardyCapsetCertificate14320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 96+j.val < certificate143.rows.size then rowB certificate143 certificate143.rows[96+j.val]! else true) &&
    (if 96+j.val < certificate143.pool.size then localCoverB certificate143 (96+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
