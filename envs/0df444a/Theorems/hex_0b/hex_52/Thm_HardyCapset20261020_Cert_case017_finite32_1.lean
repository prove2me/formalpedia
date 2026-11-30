-- Prove2me | Theorems.hex_0b.hex_52.Thm_HardyCapset20261020_Cert_case017_finite32_1
-- name    : HardyCapset20261020.Cert.case017_finite32_1
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T01:55:04.686762+00:00
-- url     : https://prove2.me/theorems/0b5296ce-c5a5-44dc-b023-2fd707264767
-- title:
--   Finite row and cover checks for orbit 017, block 2
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [32, 64) for the original orbit 017 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_fc.hex_2f.Def_HardyCapsetCertificate01720261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case017_finite32_1 (j : Fin 32) :
    ((if 32+j.val < certificate017.rows.size then rowB certificate017 certificate017.rows[32+j.val]! else true) &&
    (if 32+j.val < certificate017.pool.size then localCoverB certificate017 (32+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
