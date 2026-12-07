-- Prove2me | Theorems.hex_42.hex_0a.Thm_GlobalTheory_LocalisationBoundAtPoint_boundAtPoint_all_localisations_of_objectConditions
-- name    : GlobalTheory.LocalisationBoundAtPoint.boundAtPoint_all_localisations_of_objectConditions
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:03:15.6949+00:00
-- url     : https://prove2.me/theorems/420ad928-806b-5c73-94f7-668a8e9225a5
-- title:
--   Localisation Bound At Point: bound At Point all localisations of object Conditions
-- statement:
--   The Localisation Bound At Point construction uses the bound At Point all localisations of object Conditions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BoundAtPointAllLocalisationsOfObjectConditionsAl.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BoundAtPointAllLocalisationsOfObjectConditionsAl.lean#L15-L22

import Mathlib
import Definitions.hex_4e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoFiniteTrivialRepUnramifiedColumnPlacesAStatement
import Definitions.hex_ad.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerLengthBoundAtPointStatement
import Definitions.hex_e5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoAnnihilatorAllOfTateDualityEulerCharStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateFinitenessAllOfLocalTateDualityStatement
import Definitions.hex_7b.hex_75.Def_Formalism_AdmissibleDesigns_RestrictedSevenEightOfFull
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_3c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundAtPointAllLocalisationsOfObjectConditionsAl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.LocalisationBoundAtPoint

theorem GlobalTheory.LocalisationBoundAtPoint.boundAtPoint_all_localisations_of_objectConditions : GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ D : D7, Formalism.MainNotions.N.K.Rows.AllDesignConditions D → TruncatedSeriesCountingIdentities.IntegralityFromMetric D := by sorry
