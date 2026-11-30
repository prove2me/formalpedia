-- Prove2me | Theorems.hex_23.hex_4b.Thm_GlobalTheory_NT_Model_condNorm_one
-- name    : GlobalTheory.NT.Model.condNorm_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:57:14.616302+00:00
-- url     : https://prove2.me/theorems/234b63d4-e7da-5185-8817-483211f1eca4
-- title:
--   Model: cond Norm one
-- statement:
--   The Model construction uses the cond Norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PowEqPowIffModEqOfIsPrimitiveRoot.lean#L58-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PowEqPowIffModEqOfIsPrimitiveRoot.lean#L58-L71

import Mathlib
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_4b.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PowEqPowIffModEqOfIsPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NT GlobalTheory.NT.Model
open NumberField IsDedekindDomain GlobalTheory.NT

theorem GlobalTheory.NT.Model.condNorm_one {K : Type} [Field K] [NumberField K] (χ : (K ≃ₐ[K] K) →* ℂˣ) : condNorm K χ = 1 := by sorry
