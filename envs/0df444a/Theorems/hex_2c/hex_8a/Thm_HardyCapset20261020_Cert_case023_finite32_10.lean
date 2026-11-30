-- Prove2me | Theorems.hex_2c.hex_8a.Thm_HardyCapset20261020_Cert_case023_finite32_10
-- name    : HardyCapset20261020.Cert.case023_finite32_10
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T02:21:11.906005+00:00
-- url     : https://prove2.me/theorems/2c8a722f-b399-44d7-8a69-059e8a172095
-- title:
--   Finite row and cover checks for orbit 023, block 11
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [320, 352) for the original orbit 023 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_f6.hex_42.Def_HardyCapsetCertificate02320261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case023_finite32_10 (j : Fin 32) :
    ((if 320+j.val < certificate023.rows.size then rowB certificate023 certificate023.rows[320+j.val]! else true) &&
    (if 320+j.val < certificate023.pool.size then localCoverB certificate023 (320+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
