-- Prove2me | Theorems.hex_44.hex_0f.Thm_HardyCapset20261020_Cert_case069_finite32_10
-- name    : HardyCapset20261020.Cert.case069_finite32_10
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:47:49.658143+00:00
-- url     : https://prove2.me/theorems/440f6a62-2322-4df9-a3d5-c8fb6bad1720
-- title:
--   Finite row and cover checks for orbit 069, block 11
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [320, 352) for the original orbit 069 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_ae.hex_f7.Def_HardyCapsetCertificate06920261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case069_finite32_10 (j : Fin 32) :
    ((if 320+j.val < certificate069.rows.size then rowB certificate069 certificate069.rows[320+j.val]! else true) &&
    (if 320+j.val < certificate069.pool.size then localCoverB certificate069 (320+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
