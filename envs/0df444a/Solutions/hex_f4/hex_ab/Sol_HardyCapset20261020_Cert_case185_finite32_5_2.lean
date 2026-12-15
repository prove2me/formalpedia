-- Prove2me | solution 2 for HardyCapset20261020.Cert.case185_finite32_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:42:31.899582+00:00
-- url     : https://prove2.me/submissions/64de9907-dcb9-403a-8889-0a1a47158691

import Definitions.hex_59.hex_43.Def_HardyCapsetCertificate18520261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 160+j.val < certificate185.rows.size then rowB certificate185 certificate185.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate185.pool.size then localCoverB certificate185 (160+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
