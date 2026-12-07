-- Prove2me | Theorems.hex_2f.hex_e2.Thm_GlobalTheory_CxForm_RealPull_cjCoef_pull
-- name    : GlobalTheory.CxForm.RealPull.cjCoef_pull
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:19:15.454006+00:00
-- url     : https://prove2.me/theorems/2fe2c4be-5dea-5a5a-8fa0-beae5e6f01e4
-- title:
--   Real Pull: cj Coef pull
-- statement:
--   The Real Pull construction uses the cj Coef pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesRealForm.lean#L78-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesRealForm.lean#L78-L89

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_59.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealForm
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.CxForm Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.RealPull
variable {n m : ℕ}

theorem GlobalTheory.CxForm.RealPull.cjCoef_pull (L : V n →L[ℂ] V m) (α : Alt m) : cjCoef n (pull L α) = pullConj L (cjCoef m α) := by sorry
