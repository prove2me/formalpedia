-- Prove2me | solution 2 for KnodelPrimeCordial.knodel_3_8_edge_count__p2m_730717b0_dc72_4b0f_b59f_ead0370cbb16_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:42.839052+00:00
-- url     : https://prove2.me/submissions/aa845da4-3270-485b-9a2c-a32b6e1fcb8a

import Mathlib
import Definitions.hex_d8.hex_f0.Def_KnodelPrimeCordial_knodel
theorem solution : (KnodelPrimeCordial.knodel 3 8).edgeFinset.card = 12 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
