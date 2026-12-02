-- Prove2me | solution 1 for PPN.static_isotropic_metric_gr
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-12-01T10:55:58.242834+00:00
-- url     : https://prove2.me/submissions/6d2b305f-1063-4117-8109-11790b3cd097

import Mathlib
import Definitions.hex_84.hex_68.Def_PPN

theorem solution (u : ℝ) :
    PPN.A_static PPN.grPPN u = 1 - 2 * u ∧ PPN.B_static PPN.grPPN u = 1 + 2 * u := by
  simp [PPN.A_static, PPN.B_static, PPN.grPPN]
