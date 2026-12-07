-- Prove2me | solution 1 for GlobalTheory.T.integralityFromMetric_of_designConditionAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:54.959112+00:00
-- url     : https://prove2.me/submissions/6bfd99a3-b9d9-490b-ba4b-f6385c9b2b83

import Mathlib
import Definitions.hex_3c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundAtPointAllLocalisationsOfObjectConditionsAl
import Definitions.hex_7b.hex_75.Def_Formalism_AdmissibleDesigns_RestrictedSevenEightOfFull
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_7a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundAtPointAllLocalisationsOfObjectConditionsAlStatement
import Theorems.hex_42.hex_0a.Thm_GlobalTheory_LocalisationBoundAtPoint_boundAtPoint_all_localisations_of_objectConditions


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ D : D7, Formalism.MainNotions.N.K.Rows.AllDesignConditions D → TruncatedSeriesCountingIdentities.IntegralityFromMetric D := by
  first | exact @GlobalTheory.LocalisationBoundAtPoint.boundAtPoint_all_localisations_of_objectConditions | exact GlobalTheory.LocalisationBoundAtPoint.boundAtPoint_all_localisations_of_objectConditions | (intros; apply GlobalTheory.LocalisationBoundAtPoint.boundAtPoint_all_localisations_of_objectConditions <;> assumption)
end _root_.GlobalTheory.T
