-- Prove2me | Theorems.hex_26.hex_e0.Thm_P2M_GlobalTheory_CxForm_DelVanish_delAt_pull_fderiv___f0b46da4097e
-- name    : P2M_GlobalTheory_CxForm_DelVanish_delAt_pull_fderiv___f0b46da4097e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:25:40.353831+00:00
-- url     : https://prove2.me/theorems/26e03a37-7dc1-541d-9f61-107cd918a65c
-- title:
--   P2 M Global Theory Cx Form Del Vanish del At pull fderiv   f0b46da4097e: P2 M Global Theory Cx Form Del Vanish del At pull fderiv   f0b46da4097e
-- statement:
--   The P2 M Global Theory Cx Form Del Vanish del At pull fderiv   f0b46da4097e construction uses the P2 M Global Theory Cx Form Del Vanish del At pull fderiv   f0b46da4097e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelPullbackFderivFormEqZero.lean#L73-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelPullbackFderivFormEqZero.lean#L73-L124

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtReprPullbackHolomorphicFderiv
import Definitions.hex_37.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelPullbackFderivFormEqZero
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
open Set Matrix MeasureTheory Filter Topology
open GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff ComplexConjugate
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DelVanish
variable {n : ℕ}

theorem P2M_GlobalTheory_CxForm_DelVanish_delAt_pull_fderiv___f0b46da4097e {φ : V n → V n} {v : V n} (hφ : ContDiffAt ℂ 2 φ v) (m : Fin n ⊕ Fin n → ℂ) :
    delAt (fun w => pull (fderiv ℂ φ w) (ExteriorAlgebra.ι ℂ m)) v = 0 := by sorry

alias «GlobalTheory».«CxForm».«DelVanish».«delAt_pull_fderiv_ι» := P2M_GlobalTheory_CxForm_DelVanish_delAt_pull_fderiv___f0b46da4097e
