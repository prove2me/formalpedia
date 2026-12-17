-- Prove2me | Theorems.hex_3a.hex_cb.Thm_GlobalTheory_HalfGeo_linSt_norm_sum_lt_one
-- name    : GlobalTheory.HalfGeo.linSt_norm_sum_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:22:47.083464+00:00
-- url     : https://prove2.me/theorems/3acb8e0d-8269-5ad1-ac1b-2f6423191abc
-- title:
--   Half Geo: lin St norm sum lt one
-- statement:
--   The Half Geo construction uses the lin St norm sum lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearityResult.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearityResult.lean#L12-L20

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_8d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearityResult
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
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.HalfGeo

theorem GlobalTheory.HalfGeo.linSt_norm_sum_lt_one {K α : Type} [NormedField K] [IsUltrametricDist K] (S : Finset α) (g : α → K)
    (h : ∀ i ∈ S, ‖g i‖ < 1) : ‖∑ i ∈ S, g i‖ < 1 := by sorry
