-- Prove2me | Theorems.hex_44.hex_d8.Thm_HardyCapset20261020_Cert_case017_finite32_4
-- name    : HardyCapset20261020.Cert.case017_finite32_4
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T01:55:33.022987+00:00
-- url     : https://prove2.me/theorems/44d88ec3-43a2-4fc0-bb81-884d537bec0e
-- title:
--   Finite row and cover checks for orbit 017, block 5
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [128, 160) for the original orbit 017 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_fc.hex_2f.Def_HardyCapsetCertificate01720261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case017_finite32_4 (j : Fin 32) :
    ((if 128+j.val < certificate017.rows.size then rowB certificate017 certificate017.rows[128+j.val]! else true) &&
    (if 128+j.val < certificate017.pool.size then localCoverB certificate017 (128+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
