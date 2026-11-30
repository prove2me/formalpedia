-- Prove2me | Theorems.hex_31.hex_16.Thm_HardyCapset20261020_Cert_case010_finite16_17
-- name    : HardyCapset20261020.Cert.case010_finite16_17
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:10:01.351993+00:00
-- url     : https://prove2.me/theorems/3116cf28-5eca-46f4-bbf2-9d3ceb91f10a
-- title:
--   Finite row and cover checks for orbit 010, block 18
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [272, 288) for the original orbit 010 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_f7.hex_b1.Def_HardyCapsetCertificate01020261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case010_finite16_17 (j : Fin 16) :
    ((if 272+j.val < certificate010.rows.size then rowB certificate010 certificate010.rows[272+j.val]! else true) &&
    (if 272+j.val < certificate010.pool.size then localCoverB certificate010 (272+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
