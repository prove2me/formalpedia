-- Prove2me | Theorems.hex_36.hex_35.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lMap_coefL
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.lMap_coefL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:54:02.309305+00:00
-- url     : https://prove2.me/theorems/3635f109-186f-4702-9afb-ddb370b5c777
-- title:
--   Standard Monomial Space: l Map coef L
-- statement:
--   The Standard Monomial Space construction uses the l Map coef L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L91-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L91-L92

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
variable {R R' : Type} [CommRing R] [CommRing R']

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.lMap_coefL (f : R →+* R') (n : ℕ) (a : R) : lMap f n (coefL R n a) = coefL R' n (f a) := by sorry
