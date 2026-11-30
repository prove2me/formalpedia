-- Prove2me | Theorems.hex_36.hex_1b.Thm_GlobalTheory_RatCount_CoefHt_mult_le_two
-- name    : GlobalTheory.RatCount.CoefHt.mult_le_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:26:58.524603+00:00
-- url     : https://prove2.me/theorems/361b40f7-2c8f-55bf-b91e-5c8153f1dcdf
-- title:
--   Coef Ht: mult le two
-- statement:
--   The Coef Ht construction uses the mult le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMulHeightMinpolyCoeffLeRelativeHeight.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsMulHeightMinpolyCoeffLeRelativeHeight.lean#L11-L12

import Mathlib
import Definitions.hex_01.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneLeHtE
import Definitions.hex_31.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePlaceMinpolyCoeffLePowMaxEmbeddingsStatement
import Definitions.hex_9c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NnnormMinpolyCoeffFinitePlaceLePowStatement
import Definitions.hex_d4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMulHeightMinpolyCoeffLeRelativeHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.AdelicU
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.RatCount GlobalTheory.RatCount.CoefHt

theorem GlobalTheory.RatCount.CoefHt.mult_le_two (F : Type) [Field F] [NumberField F] (w : InfinitePlace F) : w.mult ≤ 2 := by sorry
