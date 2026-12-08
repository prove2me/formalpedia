-- Prove2me | solution 3 for Sqrt6KissingBound.upper_profile_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:45:38.666081+00:00
-- url     : https://prove2.me/submissions/d4dd9ab3-2f9e-4fd7-bc7e-52f54938535b

import Definitions.hex_bd.hex_cc.Def_Sqrt6KissingBound_StandardGeometry
import Definitions.hex_89.hex_fc.Def_Sqrt6KissingBound_ProfileVolume
import Definitions.hex_ed.hex_72.Def_Sqrt6KissingBound_BiconeGeometry
set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
open Set Metric MeasureTheory
theorem solution {t : ℝ} (ht : t ≤ 1) :
    0 ≤ upperSlope_bg * (1 - t) := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold upperSlope_bg; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
