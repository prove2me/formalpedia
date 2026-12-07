-- Prove2me | Theorems.hex_2c.hex_e0.Thm_GlobalTheory_SecForm_trans_eventually
-- name    : GlobalTheory.SecForm.trans_eventually
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:18:57.18369+00:00
-- url     : https://prove2.me/theorems/2ce0c5e9-2a10-537c-be9c-6dcce8178abc
-- title:
--   Sec Form: trans eventually
-- statement:
--   The Sec Form construction uses the trans eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPosFrameQuotIn.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPosFrameQuotIn.lean#L74-L83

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

theorem GlobalTheory.SecForm.trans_eventually {v : V n} (hv : v ∈ chartSet T a i ∩ chartSet T b i) :
    ∀ᶠ w in 𝓝 v, w ∈ chartSet T a i ∩ chartSet T b i ∧
      subIn T b i w = chg (gIn T a b i w).toBlocks₁₁ (subIn T a i w) ∧
      midIn T b i w = chg (gIn T a b i w) (midIn T a i w) ∧
      quotIn T b i w = chg (gIn T a b i w).toBlocks₂₂ (quotIn T a i w) ∧
      (gIn T a b i w).toBlocks₂₁ = 0 := by sorry
