-- Prove2me | Theorems.hex_02.hex_85.Thm_GlobalTheory_NLink_BoundAtTwoThreeFamilyFonAlt_of_all
-- name    : GlobalTheory.NLink.BoundAtTwoThreeFamilyFonAlt.of_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:15:36.250696+00:00
-- url     : https://prove2.me/theorems/028562d4-6d2f-56f3-b60b-052cc1b665bf
-- title:
--   Bound At Two Three Family Fon Alt: of all
-- statement:
--   The Bound At Two Three Family Fon Alt construction uses the of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/BoundAtTwoThreeFamilyFon.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/BoundAtTwoThreeFamilyFon.lean#L29-L31

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_c8.hex_26.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NormChoiceFacts
import Definitions.hex_8a.hex_d9.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LocalGlobalCompatibility
import Definitions.hex_9f.hex_7c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_BoundAtTwoThreeFamilyFon
import Theorems.hex_38.hex_61.Thm_GlobalTheory_NLink_BoundAtTwoAndThreeForFamily_of_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.NLink
variable {D : D7}

theorem GlobalTheory.NLink.BoundAtTwoThreeFamilyFonAlt.of_all {eps : ℝ} {Fm : FamP eps} (h : BoundAtTwoThreeFamily Fm) : _root_.GlobalTheory.NLink.BoundAtTwoThreeFamilyFonAlt Fm := by sorry
