-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_32
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:48:10.208049+00:00
-- url     : https://prove2.me/submissions/95918b07-f25f-436d-8993-9244c1416a8c

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 128+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[128+j.val]! else true) &&
    (if 128+j.val < certificate028.pool.size then localCoverB certificate028 (128+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
