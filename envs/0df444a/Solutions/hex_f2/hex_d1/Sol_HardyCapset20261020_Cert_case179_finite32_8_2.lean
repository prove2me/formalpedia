-- Prove2me | solution 2 for HardyCapset20261020.Cert.case179_finite32_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:43:26.699663+00:00
-- url     : https://prove2.me/submissions/c9e638af-85df-463d-b1f4-7b8a518f707a

import Definitions.hex_6e.hex_c2.Def_HardyCapsetCertificate17920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 256+j.val < certificate179.rows.size then rowB certificate179 certificate179.rows[256+j.val]! else true) &&
    (if 256+j.val < certificate179.pool.size then localCoverB certificate179 (256+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
