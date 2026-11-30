-- Prove2me | Theorems.hex_19.hex_dd.Thm_GlobalTheory_NT_Model_isFrob_one
-- name    : GlobalTheory.NT.Model.isFrob_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:57:13.613613+00:00
-- url     : https://prove2.me/theorems/19ddcd16-2d99-53aa-8864-91818fce57ae
-- title:
--   Model: is Frob one
-- statement:
--   The Model construction uses the is Frob one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PowEqPowIffModEqOfIsPrimitiveRoot.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/PowEqPowIffModEqOfIsPrimitiveRoot.lean#L8-L17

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

theorem GlobalTheory.NT.Model.isFrob_one {K : Type} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K)) : IsFrob K p 1 := by sorry
