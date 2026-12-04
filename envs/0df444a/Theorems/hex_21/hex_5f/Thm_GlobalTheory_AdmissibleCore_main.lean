-- Prove2me | Theorems.hex_21.hex_5f.Thm_GlobalTheory_AdmissibleCore_main
-- name    : GlobalTheory.AdmissibleCore.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:01:19.708819+00:00
-- url     : https://prove2.me/theorems/215f983a-1b8f-538c-a552-8e38518320d4
-- title:
--   Admissible Core: main
-- statement:
--   The Admissible Core construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleAtGoodPointsOfCoefRingTakenAtLive.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleAtGoodPointsOfCoefRingTakenAtLive.lean#L9-L20

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_2f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGlobalObjectsEveryFamilyWildStatement
import Definitions.hex_66.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleAtGoodPointsOfCoefRingTakenAtLive
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_3d.hex_96.Thm_GlobalTheory_BlockDet_main
import Theorems.hex_d1.hex_6d.Thm_GlobalTheory_CharCancel_main
import Theorems.hex_5c.hex_e8.Thm_GlobalTheory_ConsEveryFamilyWild_main
import Theorems.hex_4e.hex_e8.Thm_GlobalTheory_LenUnitPow_main
import Theorems.hex_cd.hex_fd.Thm_GlobalTheory_PointRepConj_main
import Theorems.hex_04.hex_86.Thm_GlobalTheory_Proof_BlockDeterminant_main
import Theorems.hex_6a.hex_a2.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_main
import Theorems.hex_71.hex_9b.Thm_GlobalTheory_SplittingAlgebra_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal

theorem GlobalTheory.AdmissibleCore.main : GlobalTheory.TwSys.Cheb → ∀ (D : D7) (X : KillingConditions.HubData D), GlobalTheory.CoefDuty.TakenAll D → GlobalTheory.PtCore.ResAbsIrr D → GlobalTheory.PtCore.PtFam D X.r X.ρ → ∀ i : D.nd.Loc, ∀ π ∈ D.nd.Zgood i, LargeLevelLemmas.adm51 (D := D) i (X.r i) (X.ρ i) π := by sorry
