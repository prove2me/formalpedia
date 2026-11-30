-- Prove2me | Theorems.hex_15.hex_0d.Thm_Formalism_NOK_cval_gaussV_letter
-- name    : Formalism.NOK.cval_gaussV_letter
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:03:51.356816+00:00
-- url     : https://prove2.me/theorems/150d423e-f12e-406d-9dcc-50f0ac88ad59
-- title:
--   NOK: cval gauss V letter
-- statement:
--   The NOK construction uses the cval gauss V letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/LemmaCVal.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussValuationBounds/GaussValueContraction/LemmaCVal.lean#L26-L33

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

theorem Formalism.NOK.cval_gaussV_letter (hM : GaussMul) (hU : GaussUnit) (hE : GaussEis) {ϖ : O}
    (hϖ : Irreducible ϖ) {x : ℝ} (hx : 0 < x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (E : Polynomial O)
    (u : PowerSeries O) (s : ℕ) (hEis : E.IsEisensteinAt (Ideal.span {ϖ}))
    (hdeg : E.natDegree = ℓ ^ s) (hu : IsUnit u) :
    gaussV x (u * (E : PowerSeries O)) = ENNReal.ofReal (min 1 (x * (ℓ : ℝ) ^ s)) := by sorry
