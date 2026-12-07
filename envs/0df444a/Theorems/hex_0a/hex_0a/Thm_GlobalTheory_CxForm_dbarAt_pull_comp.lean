-- Prove2me | Theorems.hex_0a.hex_0a.Thm_GlobalTheory_CxForm_dbarAt_pull_comp
-- name    : GlobalTheory.CxForm.dbarAt_pull_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:25:34.369404+00:00
-- url     : https://prove2.me/theorems/0a0a2cae-0acf-5830-b095-196eb88d3fe8
-- title:
--   Cx Form: dbar At pull comp
-- statement:
--   The Cx Form construction uses the dbar At pull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormDbar.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFormDbar.lean#L33-L48

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_64.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnDbarCoefficientsStatement
import Definitions.hex_5c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSumLeibnizStatement
import Definitions.hex_76.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCompHolomorphicStatement
import Definitions.hex_39.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtPullbackFormStatement
import Definitions.hex_4b.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPullbackHolomorphicZeroStatement
import Definitions.hex_23.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormDbar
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
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
open Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexConjugate ContDiff
open GlobalTheory GlobalTheory.CxForm

theorem GlobalTheory.CxForm.dbarAt_pull_comp {n m : ℕ} {φ : V n → V m} {U : Set (V n)} (hU : IsOpen U)
    (hφ : DifferentiableOn ℂ φ U) {v : V n} (hv : v ∈ U) {β : V m → Alt m}
    (hβ : ∀ S, DifferentiableAt ℝ (fun w => (bas m).repr (β w) S) (φ v)) :
    dbarAt (fun x => pull (fderiv ℂ φ x) (β (φ x))) v = pull (fderiv ℂ φ v) (dbarAt β (φ v)) := by sorry
