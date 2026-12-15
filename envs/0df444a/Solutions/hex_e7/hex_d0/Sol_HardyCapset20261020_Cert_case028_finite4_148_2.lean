-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_148
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:51:24.285153+00:00
-- url     : https://prove2.me/submissions/9dc4bb2f-4cf3-4fb2-8a51-af9e525895ec

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 592+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[592+j.val]! else true) &&
    (if 592+j.val < certificate028.pool.size then localCoverB certificate028 (592+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
