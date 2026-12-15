-- Prove2me | solution 2 for HardyCapset20261020.Cert.case010_finite16_22
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:50:41.968362+00:00
-- url     : https://prove2.me/submissions/25bd834f-0cf7-41cb-a14a-11f342dcfd2f

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 352+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[352+j.val]! else true) &&
    (if 352+j.val < certificate010.pool.size then localCoverB certificate010 (352+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
