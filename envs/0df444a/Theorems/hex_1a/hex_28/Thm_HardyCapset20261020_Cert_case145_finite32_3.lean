-- Prove2me | Theorems.hex_1a.hex_28.Thm_HardyCapset20261020_Cert_case145_finite32_3
-- name    : HardyCapset20261020.Cert.case145_finite32_3
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:56:20.813735+00:00
-- url     : https://prove2.me/theorems/1a288364-d216-4ad2-b0f5-a3042898c372
-- title:
--   Finite row and cover checks for orbit 145, block 4
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [96, 128) for the original orbit 145 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_f6.hex_b6.Def_HardyCapsetCertificate14520261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case145_finite32_3 (j : Fin 32) :
    ((if 96+j.val < certificate145.rows.size then rowB certificate145 certificate145.rows[96+j.val]! else true) &&
    (if 96+j.val < certificate145.pool.size then localCoverB certificate145 (96+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
