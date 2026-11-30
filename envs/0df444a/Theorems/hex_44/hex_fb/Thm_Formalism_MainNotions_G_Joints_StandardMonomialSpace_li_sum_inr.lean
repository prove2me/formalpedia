-- Prove2me | Theorems.hex_44.hex_fb.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_li_sum_inr
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.li_sum_inr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:43:07.226263+00:00
-- url     : https://prove2.me/theorems/44fb7294-9caa-5d96-96fb-6643eee3822f
-- title:
--   Standard Monomial Space: li sum inr
-- statement:
--   The Standard Monomial Space construction uses the li sum inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1351-L1356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1351-L1356

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.li_sum_inr {R σ τ : Type} [CommRing R] (q : MvPolynomial τ R) :
    sumAlgEquiv R σ τ (rename Sum.inr q) = C q := by sorry
