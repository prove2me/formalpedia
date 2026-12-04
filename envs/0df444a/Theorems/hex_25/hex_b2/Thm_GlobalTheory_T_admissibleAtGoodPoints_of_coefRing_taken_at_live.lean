-- Prove2me | Theorems.hex_25.hex_b2.Thm_GlobalTheory_T_admissibleAtGoodPoints_of_coefRing_taken_at_live
-- name    : GlobalTheory.T.admissibleAtGoodPoints_of_coefRing_taken_at_live
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T03:18:31.419142+00:00
-- url     : https://prove2.me/theorems/25b2e179-fc33-5b2f-9a39-0d2b3efa70e9
-- title:
--   T: admissible At Good Points of coef Ring taken at live
-- statement:
--   The T construction uses the admissible At Good Points of coef Ring taken at live property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleAtGoodPointsOfCoefRingTakenAtLiveStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleAtGoodPointsOfCoefRingTakenAtLiveStatement.lean#L10-L11

import Mathlib
import Definitions.hex_66.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleAtGoodPointsOfCoefRingTakenAtLive
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ef.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleAtGoodPointsOfCoefRingTakenAtLiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admissibleAtGoodPoints_of_coefRing_taken_at_live : GlobalTheory.TwSys.Cheb → ∀ (D : D7) (X : KillingConditions.HubData D), GlobalTheory.CoefDuty.TakenAll D → GlobalTheory.PtCore.ResAbsIrr D → GlobalTheory.PtCore.PtFam D X.r X.ρ → ∀ i : D.nd.Loc, ∀ π ∈ D.nd.Zgood i, LargeLevelLemmas.adm51 (D := D) i (X.r i) (X.ρ i) π := by sorry
