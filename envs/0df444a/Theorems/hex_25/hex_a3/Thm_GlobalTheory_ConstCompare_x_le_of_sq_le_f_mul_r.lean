-- Prove2me | Theorems.hex_25.hex_a3.Thm_GlobalTheory_ConstCompare_x_le_of_sq_le_f_mul_r
-- name    : GlobalTheory.ConstCompare.x_le_of_sq_le_f_mul_r
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:34:44.667214+00:00
-- url     : https://prove2.me/theorems/25a3ad76-e79c-58c3-b3e4-aedf51f5da63
-- title:
--   Const Compare: x le of sq le f mul r
-- statement:
--   The Const Compare construction uses the x le of sq le f mul r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L155-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L155-L157

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}

theorem GlobalTheory.ConstCompare.x_le_of_sq_le_f_mul_r (L : SizeData₂ D) (h : L.sc.x ^ 2 ≤ (D.R.f : ℝ) * (D.R.r : ℝ)) : L.sc.x ≤ (D.R.f : ℝ) * D.R.r := by sorry
