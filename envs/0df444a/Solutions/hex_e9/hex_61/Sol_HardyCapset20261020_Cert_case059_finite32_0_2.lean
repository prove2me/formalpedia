-- Prove2me | solution 2 for HardyCapset20261020.Cert.case059_finite32_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:45:50.422226+00:00
-- url     : https://prove2.me/submissions/e6ef7c4c-4ca7-44a4-9b4c-c229ee1cc67c

import Definitions.hex_38.hex_59.Def_HardyCapsetCertificate05920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 0+j.val < certificate059.rows.size then rowB certificate059 certificate059.rows[0+j.val]! else true) &&
    (if 0+j.val < certificate059.pool.size then localCoverB certificate059 (0+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
