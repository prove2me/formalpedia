-- Prove2me | Theorems.hex_12.hex_1a.Thm_GlobalTheory_ZetaHalfPlane_norm_cutFract_le
-- name    : GlobalTheory.ZetaHalfPlane.norm_cutFract_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T22:04:48.806654+00:00
-- url     : https://prove2.me/theorems/121a31c4-52c6-4555-bacc-986bee74b6cc
-- title:
--   Zeta Half Plane: norm cut Fract le
-- statement:
--   The Zeta Half Plane construction uses the norm cut Fract le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DifferentiableAtFractInt.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/DifferentiableAtFractInt.lean#L17-L18

import Mathlib
import Definitions.hex_25.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZetaEqSubIntegralFract
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DifferentiableAtFractInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open Set Filter Topology
open GlobalTheory GlobalTheory.ZetaHalfPlane

theorem GlobalTheory.ZetaHalfPlane.norm_cutFract_le (t : ℝ) : ‖cutFract t‖ ≤ 1 := by sorry
