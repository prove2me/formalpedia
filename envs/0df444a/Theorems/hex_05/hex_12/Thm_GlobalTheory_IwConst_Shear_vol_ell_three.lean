-- Prove2me | Theorems.hex_05.hex_12.Thm_GlobalTheory_IwConst_Shear_vol_ell_three
-- name    : GlobalTheory.IwConst.Shear.vol_ell_three
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:04:41.691457+00:00
-- url     : https://prove2.me/theorems/05120f76-7aa2-5973-8751-015b2a80d19f
-- title:
--   Shear: vol ell three
-- statement:
--   The Shear construction uses the vol ell three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeShearedBalls.lean#L58-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeShearedBalls.lean#L58-L72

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

theorem GlobalTheory.IwConst.Shear.vol_ell_three (a b : ℕ) :
    volume {p : ((Fin a → ℝ) × (Fin b → ℝ)) × (Fin a → ℝ) |
      ∑ i, p.1.1 i ^ 2 + ∑ i, p.1.2 i ^ 2 + ∑ i, p.2 i ^ 2 / 2 ≤ 1} =
      ENNReal.ofReal ((2 : ℝ) ^ ((a : ℝ) / 2)) * ballVol (2 * a + b) := by sorry
