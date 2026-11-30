-- Prove2me | Theorems.hex_30.hex_d1.Thm_Pr73ProfileCertificate_rank_mass
-- name    : Pr73ProfileCertificate.rank_mass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T08:44:10.688206+00:00
-- url     : https://prove2.me/theorems/30d1ee32-0d8a-4e59-af11-8d5b52ac4e02
-- title:
--   Pr73ProfileCertificate: Rank mass
-- statement:
--   Exact rational certificate data for the pinned PR73 profile. These results retain their stated hypotheses and do not establish the complete fixed-tape multiplication algorithm.
--
--   [Original Lean source](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/machine-transfer-verification/full-transfer/latest-analytic/Pr73ProfileCertificate.lean#L64-L64). Imported from CrocSwap/integer-mult-bounds at `7c49fe32c55d`. Original authorship and assistance credits are retained in the upstream NOTICE and package documentation. [Attribution notice](https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/NOTICE). Apache-2.0. Imported by marwahaha using lean-splitter.
-- source:
--   https://github.com/CrocSwap/integer-mult-bounds/blob/7c49fe32c55de02c2c873655c804b16e4c3fef0a/research/machine-transfer-verification/full-transfer/latest-analytic/Pr73ProfileCertificate.lean#L64-L64 | Apache-2.0 | CrocSwap contributors; see pinned NOTICE | lean-splitter import, independently validated on Hetzner

import Definitions.hex_d5.hex_fc.Def_AnalyticEnclosures
import Definitions.hex_15.hex_8f.Def_Pr73ProfileCertificate
set_option autoImplicit true
open Pr73ProfileCertificate
open AnalyticEnclosures
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem Pr73ProfileCertificate.rank_mass : (rows.map (fun r => r.width * r.multiplicity)).sum = 77666660475 := by sorry
