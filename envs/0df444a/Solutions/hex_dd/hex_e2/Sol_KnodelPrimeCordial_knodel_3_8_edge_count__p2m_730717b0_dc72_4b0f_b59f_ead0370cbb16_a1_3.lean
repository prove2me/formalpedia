-- Prove2me | solution 3 for KnodelPrimeCordial.knodel_3_8_edge_count__p2m_730717b0_dc72_4b0f_b59f_ead0370cbb16_a1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:18.240794+00:00
-- url     : https://prove2.me/submissions/4be08503-f21e-450c-9e89-b1ef750dea0f

import Mathlib
import Definitions.hex_d8.hex_f0.Def_KnodelPrimeCordial_knodel
theorem solution : (KnodelPrimeCordial.knodel 3 8).edgeFinset.card = 12 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold KnodelPrimeCordial.knodel; try unfold edgeFinset.card; first | rfl | omega | ring | norm_num | simp_all | grind)
