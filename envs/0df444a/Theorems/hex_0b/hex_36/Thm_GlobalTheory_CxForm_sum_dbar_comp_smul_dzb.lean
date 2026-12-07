-- Prove2me | Theorems.hex_0b.hex_36.Thm_GlobalTheory_CxForm_sum_dbar_comp_smul_dzb
-- name    : GlobalTheory.CxForm.sum_dbar_comp_smul_dzb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:19:26.391564+00:00
-- url     : https://prove2.me/theorems/0b363a67-bba2-5da5-b5d6-80ba4d0cb1cb
-- title:
--   Cx Form: sum dbar comp smul dzb
-- statement:
--   The Cx Form construction uses the sum dbar comp smul dzb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarCompHolomorphic.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarCompHolomorphic.lean#L12-L27

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_1a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCompHolomorphic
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
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm
open scoped ComplexConjugate ContDiff
open GlobalTheory GlobalTheory.CxForm

theorem GlobalTheory.CxForm.sum_dbar_comp_smul_dzb {n m : ℕ} {φ : V n → V m} {c : V m → ℂ} {v : V n}
    (hφ : DifferentiableAt ℂ φ v) (hc : DifferentiableAt ℝ c (φ v)) :
    ∑ a, GlobalTheory.dbar (fun x => c (φ x)) v (coordVec a) • dzb a =
      pull (fderiv ℂ φ v) (∑ b, GlobalTheory.dbar c (φ v) (coordVec b) • dzb b) := by sorry
