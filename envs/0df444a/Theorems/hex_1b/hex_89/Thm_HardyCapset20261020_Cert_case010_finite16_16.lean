-- Prove2me | Theorems.hex_1b.hex_89.Thm_HardyCapset20261020_Cert_case010_finite16_16
-- name    : HardyCapset20261020.Cert.case010_finite16_16
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:09:50.508563+00:00
-- url     : https://prove2.me/theorems/1b8952b1-0be2-4ee2-ac37-fbad71fc0927
-- title:
--   Finite row and cover checks for orbit 010, block 17
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [256, 272) for the original orbit 010 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case010_finite16_16 (j : Fin 16) :
    ((if 256+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[256+j.val]! else true) &&
    (if 256+j.val < certificate010.pool.size then localCoverB certificate010 (256+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
