-- Prove2me | Theorems.hex_39.hex_93.Thm_Formalism_NOK_cval_gaussV_pow
-- name    : Formalism.NOK.cval_gaussV_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:03:10.675345+00:00
-- url     : https://prove2.me/theorems/3993117b-06b2-512c-9137-40b128cefba3
-- title:
--   NOK: cval gauss V pow
-- statement:
--   The NOK construction uses the cval gauss V pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/LemmaCVal.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/LemmaCVal.lean#L13-L17

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
import Definitions.hex_08.hex_bb.Def_Formalism_GaussValuationBounds_GaussValueContraction_LemmaCVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
open scoped ENNReal
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.NOK.cval_gaussV_pow (hM : GaussMul) (hU : GaussUnit) {x : ℝ} (hx : 0 < x)
    (f : PowerSeries O) (n : ℕ) : gaussV x (f ^ n) = n * gaussV x f := by sorry
