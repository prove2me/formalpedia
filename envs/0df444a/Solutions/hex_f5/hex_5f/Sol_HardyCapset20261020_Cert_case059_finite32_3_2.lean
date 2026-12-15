-- Prove2me | solution 2 for HardyCapset20261020.Cert.case059_finite32_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:45:38.69486+00:00
-- url     : https://prove2.me/submissions/8590060a-83ee-4244-a13a-09c6e61fb2ca

import Definitions.hex_38.hex_59.Def_HardyCapsetCertificate05920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 96+j.val < certificate059.rows.size then rowB certificate059 certificate059.rows[96+j.val]! else true) &&
    (if 96+j.val < certificate059.pool.size then localCoverB certificate059 (96+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
