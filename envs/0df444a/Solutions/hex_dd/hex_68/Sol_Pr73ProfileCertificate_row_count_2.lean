-- Prove2me | solution 2 for Pr73ProfileCertificate.row_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:15.760862+00:00
-- url     : https://prove2.me/submissions/65512968-e719-40cc-9367-dea1f9866d04

import Definitions.hex_d5.hex_fc.Def_AnalyticEnclosures
import Definitions.hex_15.hex_8f.Def_Pr73ProfileCertificate
set_option autoImplicit true
open Pr73ProfileCertificate
open AnalyticEnclosures
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution : rows.length = 26 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
