-- Prove2me | Theorems.hex_2b.hex_04.Thm_Formalism_MainNotions_V_Pf_V3_wts_eq
-- name    : Formalism.MainNotions.V.Pf.V3.wts_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T17:09:13.365129+00:00
-- url     : https://prove2.me/theorems/2b04aff3-6919-599c-895a-64264354f97c
-- title:
--   V3: wts eq
-- statement:
--   The V3 construction uses the wts eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/StrictlyAntitoneWeights/SigThreeSetFiniteOverField.lean#L107-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/StrictlyAntitoneWeights/SigThreeSetFiniteOverField.lean#L107-L109

import Mathlib
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds
import Definitions.hex_a6.hex_a7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_AntitoneWeightsLemma_LiteratureFamilyBoundOfMembers
import Definitions.hex_13.hex_a0.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_SigThreeSetFiniteOverField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV NumberField IsDedekindDomain Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V3
variable {D : D7} (V : VData D)

theorem Formalism.MainNotions.V.Pf.V3.wts_eq (e : ℕ) (i : Fin 3) :
    ![(e : ℤ) + 1, 1, 1 - (e : ℤ)] i = -(![(e : ℤ), 0, -(e : ℤ)] i.rev) - (-1) := by sorry
