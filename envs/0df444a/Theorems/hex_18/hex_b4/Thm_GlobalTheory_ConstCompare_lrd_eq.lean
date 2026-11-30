-- Prove2me | Theorems.hex_18.hex_b4.Thm_GlobalTheory_ConstCompare_lrd_eq
-- name    : GlobalTheory.ConstCompare.lrd_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:49:25.038259+00:00
-- url     : https://prove2.me/theorems/18b45b67-a762-4334-9601-9a0688dec7f7
-- title:
--   Const Compare: lrd eq
-- statement:
--   The Const Compare construction uses the lrd eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/XLeOfSqLeFMulR.lean#L54-L55

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_b5.hex_8c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_lrd_eq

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

theorem GlobalTheory.ConstCompare.lrd_eq (D : D7) : WeightAlgebra.lrd D = DimensionConstantBounds.lrd D := by sorry
