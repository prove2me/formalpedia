-- Prove2me | solution 1 for KarimiPL.Rel.wsc_of_esc
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:56.653301+00:00
-- url     : https://prove2.me/submissions/ce111b4f-7318-4ed1-985e-e364ae153eba

import Mathlib
import Definitions.hex_e2.hex_77.Def_ShiOptrates_FunctionClass
import Definitions.hex_95.hex_4b.Def_KarimiPL_Rel_Conditions

open KarimiPL.Rel

theorem solution {d : ℕ} (f : E d → ℝ) (p : E d → E d) (hp : IsProjSel f p)
    (μ : ℝ) (hμ : 0 < μ) (hESC : ESC f p μ) :
    WSC f p μ := by
  intro x
  have hz : ‖p x - p (p x)‖ = 0 :=
    (hp (p x)).2.trans (Metric.infDist_zero_of_mem (hp x).1)
  have hfix : p x = p (p x) := sub_eq_zero.mp (norm_eq_zero.mp hz)
  exact hESC x (p x) hfix
