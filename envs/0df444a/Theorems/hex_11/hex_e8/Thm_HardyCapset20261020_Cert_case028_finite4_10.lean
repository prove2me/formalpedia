-- Prove2me | Theorems.hex_11.hex_e8.Thm_HardyCapset20261020_Cert_case028_finite4_10
-- name    : HardyCapset20261020.Cert.case028_finite4_10
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-21T05:11:33.66421+00:00
-- url     : https://prove2.me/theorems/11e8a586-123e-49e7-8284-0b68d232f056
-- title:
--   Finite row and cover checks for orbit 028, block 11
-- statement:
--   Check every row capacity and every candidate weighted cover at indices [40, 44) for the original orbit 028 certificate. Out-of-range indices are padded with true; all original in-range checks are retained.
-- source:
--   Private source: 八维 cap 的超平面补点定理, 2026-10-13, sections 2–5. The exact baseline is the previously uploaded HardyCapsetModel20261020. This is a conditional fixed-core theorem for that baseline.

import Definitions.hex_4e.hex_e3.Def_HardyCapsetCertificate02820261021
import Definitions.hex_d9.hex_c1.Def_HardyCapsetBooleanVerifier20261020

namespace HardyCapset20261020.Cert
theorem case028_finite4_10 (j : Fin 4) :
    ((if 40+j.val < certificate028.rows.size then rowB certificate028 certificate028.rows[40+j.val]! else true) &&
    (if 40+j.val < certificate028.pool.size then localCoverB certificate028 (40+j.val) else true)) = true := by sorry
end HardyCapset20261020.Cert
