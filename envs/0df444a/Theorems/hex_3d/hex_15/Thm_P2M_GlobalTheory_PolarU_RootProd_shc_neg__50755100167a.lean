-- Prove2me | Theorems.hex_3d.hex_15.Thm_P2M_GlobalTheory_PolarU_RootProd_shc_neg__50755100167a
-- name    : P2M_GlobalTheory_PolarU_RootProd_shc_neg__50755100167a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:09:42.846278+00:00
-- url     : https://prove2.me/theorems/3d151652-3cc5-513f-8375-98a277b2f162
-- title:
--   P2 M Global Theory Polar U Root Prod shc neg  50755100167a: P2 M Global Theory Polar U Root Prod shc neg  50755100167a
-- statement:
--   The P2 M Global Theory Polar U Root Prod shc neg  50755100167a construction uses the P2 M Global Theory Polar U Root Prod shc neg  50755100167a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdSinhcRootValueOfMatrixUnitP.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdSinhcRootValueOfMatrixUnitP.lean#L9-L13

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_49.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdSinhcRootValueOfMatrixUnitP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open GlobalTheory GlobalTheory.PolarU GlobalTheory.PolarU.RootProd

theorem P2M_GlobalTheory_PolarU_RootProd_shc_neg__50755100167a (x : ℝ) : shc (-x) = shc x := by sorry

alias «GlobalTheory».«PolarU».«RootProd».«shc_neg'» := P2M_GlobalTheory_PolarU_RootProd_shc_neg__50755100167a
