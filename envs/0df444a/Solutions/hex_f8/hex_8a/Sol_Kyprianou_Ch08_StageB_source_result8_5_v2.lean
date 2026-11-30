-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_result8_5_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-20T07:19:06.056792+00:00
-- url     : https://prove2.me/submissions/0f15ab64-0fc8-4b6c-bfb5-670de9e7ad7e

import Mathlib
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_47.hex_43.Def_Kyprianou_Ch08_ScaleConvolutionPower
import Theorems.hex_2b.hex_ba.Thm_Kyprianou_Ch08_StageB_source_zscale_convolution_series_entire
import Theorems.hex_04.hex_5c.Thm_Kyprianou_Ch08_StageB_source_zscale_convolution_series_agrees
set_option autoImplicit false

open Kyprianou.Ch08.StageB MeasureTheory

theorem solution : sourceCertificate_result8_5 := by
  intro ψ W hW x hx
  refine ⟨(fun z : ℂ => 1 + z * ∑' n : ℕ,
    z ^ n * (((∫ y in (0 : ℝ)..x,
      scaleConvolutionPower (W 0) n y) : ℝ) : ℂ)), ?_, ?_⟩
  · exact source_zscale_convolution_series_entire ψ W hW x hx
  · intro q hq
    exact source_zscale_convolution_series_agrees ψ W hW x hx q hq
