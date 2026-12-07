-- Prove2me | Theorems.hex_20.hex_47.Thm_GlobalTheory_CxForm_contDiffOn_dbar_const_dir
-- name    : GlobalTheory.CxForm.contDiffOn_dbar_const_dir
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:19:09.637195+00:00
-- url     : https://prove2.me/theorems/20474cc2-f94e-5786-9a95-8baa6d63e647
-- title:
--   Cx Form: cont Diff On dbar const dir
-- statement:
--   The Cx Form construction uses the cont Diff On dbar const dir property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnDbarCoefficients.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnDbarCoefficients.lean#L11-L16

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_50.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnDbarCoefficients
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

theorem GlobalTheory.CxForm.contDiffOn_dbar_const_dir {n : ℕ} {f : V n → ℂ} {U : Set (V n)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (w : V n) : ContDiffOn ℝ ∞ (fun v => GlobalTheory.dbar f v w) U := by sorry
