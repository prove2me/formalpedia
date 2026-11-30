-- Prove2me | solution 1 for Sqrt6KissingBound.planePoint_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T06:24:03.015279+00:00
-- url     : https://prove2.me/submissions/84823d1f-91fc-4bd4-9def-77b309c1e164

import Definitions.hex_90.hex_01.Def_Sqrt6KissingBound_KissingBound
import Definitions.hex_bd.hex_cc.Def_Sqrt6KissingBound_StandardGeometry
import Definitions.hex_93.hex_1f.Def_Sqrt6KissingBound_Optimality
import Theorems.hex_3f.hex_2e.Thm_Sqrt6KissingBound_inner_standardAxis_standardCoordinates
import Theorems.hex_b0.hex_b7.Thm_Sqrt6KissingBound_mem_tailBall
import Theorems.hex_2b.hex_fc.Thm_Sqrt6KissingBound_norm_standardAxis
attribute [local simp] Sqrt6KissingBound.inner_standardAxis_standardCoordinates
attribute [local simp] Sqrt6KissingBound.mem_tailBall
attribute [local simp] Sqrt6KissingBound.norm_standardAxis



set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
namespace Sqrt6KissingBound
theorem _root_.solution (x y u v : ℝ) :
    inner ℝ (planePoint x y) (planePoint u v) = x * u + y * v := by
  simp [planePoint, standardCoordinates, PiLp.inner_apply, Fin.sum_univ_succ, mul_comm]
end Sqrt6KissingBound
