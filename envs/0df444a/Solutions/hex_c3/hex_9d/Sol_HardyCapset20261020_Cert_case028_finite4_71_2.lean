-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_71
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:47:38.740513+00:00
-- url     : https://prove2.me/submissions/3ef7b315-d120-4a5d-a86e-7dd95489a853

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 284+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[284+j.val]! else true) &&
    (if 284+j.val < certificate028.pool.size then localCoverB certificate028 (284+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
