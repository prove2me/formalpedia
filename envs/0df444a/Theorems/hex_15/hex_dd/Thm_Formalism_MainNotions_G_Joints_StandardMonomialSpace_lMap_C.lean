-- Prove2me | Theorems.hex_15.hex_dd.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lMap_C
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.lMap_C
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:21:12.239192+00:00
-- url     : https://prove2.me/theorems/15ddbf23-9db1-5212-8a13-0445c912704e
-- title:
--   Standard Monomial Space: l Map C
-- statement:
--   The Standard Monomial Space construction uses the l Map C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L66-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L66-L69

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.lMap_C (f : R →+* R') (n : ℕ) (x : GLCoord R n) :
    lMap f n (LaurentPolynomial.C x) = LaurentPolynomial.C (glMap f n x) := by sorry
