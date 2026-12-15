-- Prove2me | solution 2 for HardyCapset20261020.Cert.case011_finite16_8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T07:45:58.371922+00:00
-- url     : https://prove2.me/submissions/77f2c267-e944-477a-8a46-88d1becf2a25

import Definitions.hex_e3.hex_67.Def_HardyCapsetCertificate01120261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace HardyCapset20261020.Cert
theorem _root_.solution (j : Fin 16) :
    ((if 128+j.val < certificate011.rows.size then rowB certificate011 certificate011.rows[128+j.val]! else true) &&
    (if 128+j.val < certificate011.pool.size then localCoverB certificate011 (128+j.val) else true)) = true := by
  revert j; decide
end HardyCapset20261020.Cert
