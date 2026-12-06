-- Prove2me | Theorems.hex_13.hex_a1.Thm_GlobalTheory_SchwartzBox_exists_boxCLM
-- name    : GlobalTheory.SchwartzBox.exists_boxCLM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:49:47.845479+00:00
-- url     : https://prove2.me/theorems/13a1debb-4501-5045-87ad-71dc8ab25a81
-- title:
--   Schwartz Box: exists box CLM
-- statement:
--   The Schwartz Box construction uses the exists box CLM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTensorLeftFactor.lean#L50-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzTensorLeftFactor.lean#L50-L76

import Mathlib
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_12.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTensorLeftFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SchwartzBox

theorem GlobalTheory.SchwartzBox.exists_boxCLM : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (κ κ' : Type) [Fintype κ]
    [Fintype κ'] (f₁ : SchwartzMap (κ → V) ℂ),
    ∃ T : SchwartzMap (κ' → V) ℂ →L[ℂ] SchwartzMap (κ ⊕ κ' → V) ℂ,
      ∀ f x, T f x = f₁ (x ∘ Sum.inl) * f (x ∘ Sum.inr) := by sorry
