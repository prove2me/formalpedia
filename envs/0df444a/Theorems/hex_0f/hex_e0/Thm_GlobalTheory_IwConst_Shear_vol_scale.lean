-- Prove2me | Theorems.hex_0f.hex_e0.Thm_GlobalTheory_IwConst_Shear_vol_scale
-- name    : GlobalTheory.IwConst.Shear.vol_scale
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:04:49.195394+00:00
-- url     : https://prove2.me/theorems/0fe02718-9a24-5143-9c28-14142444e59f
-- title:
--   Shear: vol scale
-- statement:
--   The Shear construction uses the vol scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeShearedBalls.lean#L40-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeShearedBalls.lean#L40-L56

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeShearedBalls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.Shear

theorem GlobalTheory.IwConst.Shear.vol_scale (a : ℕ) (q : ℝ) :
    volume {w : Fin a → ℝ | q + ∑ i, w i ^ 2 / 2 ≤ 1} =
      ENNReal.ofReal ((2 : ℝ) ^ ((a : ℝ) / 2)) * volume {w : Fin a → ℝ | q + ∑ i, w i ^ 2 ≤ 1} := by sorry
