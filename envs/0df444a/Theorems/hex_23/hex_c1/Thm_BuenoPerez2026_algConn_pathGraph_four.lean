-- Prove2me | Theorems.hex_23.hex_c1.Thm_BuenoPerez2026_algConn_pathGraph_four
-- name    : BuenoPerez2026.algConn_pathGraph_four
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:28:57.537285+00:00
-- url     : https://prove2.me/theorems/23c12fc4-896b-5cd7-9fa8-50579d715c00
-- title:
--   lambda_2(P_4) = 2 - sqrt 2
-- statement:
--   The path on four vertices has algebraic connectivity 2 - sqrt 2.
-- source:
--   M. I. Bueno and J. Pérez, Algebraic connectivity of complementary graphs at fixed order, arXiv:2612.17055 (2026), Section 1

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib

namespace BuenoPerez2026

open Matrix

theorem algConn_pathGraph_four : algConn (SimpleGraph.pathGraph 4) = 2 - Real.sqrt 2 := by
  sorry

end BuenoPerez2026
