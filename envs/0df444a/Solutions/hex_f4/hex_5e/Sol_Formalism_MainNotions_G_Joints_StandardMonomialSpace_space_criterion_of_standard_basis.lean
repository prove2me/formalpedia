-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.space_criterion_of_standard_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:09:32.665578+00:00
-- url     : https://prove2.me/submissions/5e8c2ce9-9459-4339-91e1-f468c1880e46

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_34.hex_fc.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_crit_words
import Theorems.hex_c7.hex_31.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_first_clause_segment_rename
import Theorems.hex_92.hex_5a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_space_statement_sixth_clause
import Theorems.hex_90.hex_a9.Thm_Formalism_MainNotions_SelectionLemmas_space_criterion_clause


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
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hA3 : DefiniteRankOne D) : Formalism.MainNotions.SourceCleaning.SpaceCriterionModuloUniformiser D := by
  intro p _ O _ _ _ S n' r K _ _ _ Fr j m th o
  have h3 : StandardBasisAllData O := fun N n _ LL B th M => (hA3 p O S N n LL B th M).1
  have h3F : StandardBasisAllData (FF O) := fun N n _ LL B th M => (hA3 p O S N n LL B th M).2
  exact ⟨fun A G M hA hG hc ho => space_criterion_clause O n' r K Fr j m th o A G M hA hG hc ho,
    space_statement_sixth_clause O n' r K Fr j m th o (first_clause_segment_rename (K := K) Fr j O h3 m th o)
      (fun A G M hA hG hc ho => crit_words Fr j (FF O) h3F m th o A G M hA hG hc ho)⟩
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
