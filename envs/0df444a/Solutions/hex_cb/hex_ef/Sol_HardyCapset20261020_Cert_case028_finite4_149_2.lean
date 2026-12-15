-- Prove2me | solution 2 for HardyCapset20261020.Cert.case028_finite4_149
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:51:24.191476+00:00
-- url     : https://prove2.me/submissions/c86bf9c8-2300-4235-9275-1bc4ee78bf22

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 4) :
    ((if 596+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[596+j.val]! else true) &&
    (if 596+j.val < certificate028.pool.size then localCoverB certificate028 (596+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
