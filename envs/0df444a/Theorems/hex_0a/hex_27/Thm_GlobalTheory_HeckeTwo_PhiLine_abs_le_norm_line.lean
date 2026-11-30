-- Prove2me | Theorems.hex_0a.hex_27.Thm_GlobalTheory_HeckeTwo_PhiLine_abs_le_norm_line
-- name    : GlobalTheory.HeckeTwo.PhiLine.abs_le_norm_line
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:01:46.228852+00:00
-- url     : https://prove2.me/theorems/0a27e0c8-a2db-4e3d-84d5-d915260b4a0b
-- title:
--   Phi Line: abs le norm line
-- statement:
--   The Phi Line construction uses the abs le norm line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeWeightTwoKernelPhiLineContinuousIntegrable.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeWeightTwoKernelPhiLineContinuousIntegrable.lean#L11-L13

import Mathlib
import Definitions.hex_6d.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFacDifferentiable
import Definitions.hex_0d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeWeightTwoKernelPhiLineContinuousIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex MeasureTheory
open GlobalTheory GlobalTheory.HeckeTwo GlobalTheory.HeckeTwo.PhiLine

theorem GlobalTheory.HeckeTwo.PhiLine.abs_le_norm_line (t y : ℝ) : |y| ≤ ‖((t : ℂ) + (y : ℂ) * Complex.I)‖ := by sorry
