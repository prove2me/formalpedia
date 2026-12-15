-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_95
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:47:18.078111+00:00
-- url     : https://prove2.me/submissions/e35ee3cf-c66e-4f48-8feb-2b4cec4e1ad1

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 380+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[380+j.val]! else true) &&
    (if 380+j.val < certificate028.pool.size then localCoverB certificate028 (380+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
