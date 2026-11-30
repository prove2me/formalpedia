-- Prove2me | Theorems.hex_06.hex_5c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_fourth_clause_of_lemmas
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.fourth_clause_of_lemmas
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:47:19.737046+00:00
-- url     : https://prove2.me/theorems/065ce920-fcbc-4497-933c-967ed9b38ca0
-- title:
--   Standard Monomial Space: fourth clause of lemmas
-- statement:
--   The Standard Monomial Space construction uses the fourth clause of lemmas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2552-L2561
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2552-L2561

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
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.fourth_clause_of_lemmas (D : Formalism.BasicNotions.D7) (hB1 : RotatedSumBound D) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (h3 : StandardBasisAllData O) (hB3 : LastInequalityClause O) : FourthClauseAtRing O := by sorry
