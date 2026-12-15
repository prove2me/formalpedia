-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite32_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:47:17.395572+00:00
-- url     : https://prove2.me/submissions/3da89f0c-85de-48b9-b113-9b20b4b64b01

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 160+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[160+j.val]! else true) &&
    (if 160+j.val < certificate010.pool.size then localCoverB certificate010 (160+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
