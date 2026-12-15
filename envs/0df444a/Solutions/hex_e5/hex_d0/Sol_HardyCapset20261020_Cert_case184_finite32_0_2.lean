-- Prove2me | solution 2 for HardyCapset20261020.Cert.case184_finite32_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:43:26.245099+00:00
-- url     : https://prove2.me/submissions/1d834363-38b2-4b4a-bf29-3f6528c4a0e8

import Definitions.hex_aa.hex_f7.Def_HardyCapsetCertificate18420261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 32) :
    ((if 0+j.val < certificate184.rows.size then rowB certificate184 certificate184.rows[0+j.val]! else true) &&
    (if 0+j.val < certificate184.pool.size then localCoverB certificate184 (0+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
