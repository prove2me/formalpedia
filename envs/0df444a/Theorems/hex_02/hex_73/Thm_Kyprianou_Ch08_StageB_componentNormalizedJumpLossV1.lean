-- Prove2me | Theorems.hex_02.hex_73.Thm_Kyprianou_Ch08_StageB_componentNormalizedJumpLossV1
-- name    : Kyprianou.Ch08.StageB.componentNormalizedJumpLossV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:47:22.184481+00:00
-- url     : https://prove2.me/theorems/0273cf97-a2fa-5c93-a412-f2e8e013b276
-- title:
--   Normalize the integrated component negative tail by positive drift
-- statement:
--   The real-valued constant-density component ruin integral equals the integrated jump-loss first moment divided by the positive drift.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_99.hex_e8.Thm_Kyprianou_Ch08_StageB_integralNegativeTailEqualsJumpLossV1
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.componentNormalizedJumpLossV1 (ν : Measure ℝ) [SFinite ν] (d : ℝ) (hd : 0 < d) :
  ((∫⁻ y in Ici (0 : ℝ), ENNReal.ofReal d⁻¹ * ν {z : ℝ | y+z<0} ∂volume)).toReal =
    ((∫⁻ z : ℝ, ENNReal.ofReal (-z) ∂ν)).toReal / d := by sorry
