-- Prove2me | solution 2 for HardyCapset20261020.Cert.case178_finite32_12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:49:03.711032+00:00
-- url     : https://prove2.me/submissions/fc42777d-8a7e-4155-a838-ff485685e0db

import Definitions.hex_6a.hex_70.Def_HardyCapsetCertificate17820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 384+j.val < certificate178.rows.size then rowB certificate178 certificate178.rows[384+j.val]! else true) &&
    (if 384+j.val < certificate178.pool.size then localCoverB certificate178 (384+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
