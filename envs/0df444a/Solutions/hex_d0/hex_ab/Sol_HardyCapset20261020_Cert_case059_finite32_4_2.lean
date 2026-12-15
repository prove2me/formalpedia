-- Prove2me | solution 2 for HardyCapset20261020.Cert.case059_finite32_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:45:38.504812+00:00
-- url     : https://prove2.me/submissions/666c5219-607d-4c47-b767-00aad9b23821

import Definitions.hex_38.hex_59.Def_HardyCapsetCertificate05920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 128+j.val < certificate059.rows.size then rowB certificate059 certificate059.rows[128+j.val]! else true) &&
    (if 128+j.val < certificate059.pool.size then localCoverB certificate059 (128+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
