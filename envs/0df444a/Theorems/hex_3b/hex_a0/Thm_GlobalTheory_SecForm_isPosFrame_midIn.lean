-- Prove2me | Theorems.hex_3b.hex_a0.Thm_GlobalTheory_SecForm_isPosFrame_midIn
-- name    : GlobalTheory.SecForm.isPosFrame_midIn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:19:09.031684+00:00
-- url     : https://prove2.me/theorems/3ba013c7-7f14-5b42-9b78-14ac38c4f530
-- title:
--   Sec Form: is Pos Frame mid In
-- statement:
--   The Sec Form construction uses the is Pos Frame mid In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPosFrameQuotIn.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPosFrameQuotIn.lean#L55-L56

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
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
open Set Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec)
open Filter Topology
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.SecForm
variable {M : Type} [TopologicalSpace M] {n : ℕ} {A : HolAtlas M n}
variable (T : HermSeq A 1 1) (a b : T.κ) (i : A.ι)

theorem GlobalTheory.SecForm.isPosFrame_midIn : IsPosFrame (chartSet T a i) (midIn T a i) := by sorry
