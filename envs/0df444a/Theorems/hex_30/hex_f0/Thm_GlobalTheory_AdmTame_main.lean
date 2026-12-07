-- Prove2me | Theorems.hex_30.hex_f0.Thm_GlobalTheory_AdmTame_main
-- name    : GlobalTheory.AdmTame.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:10.128489+00:00
-- url     : https://prove2.me/theorems/30f03e84-a672-5e26-8d0a-02965a27d210
-- title:
--   Adm Tame: main
-- statement:
--   The Adm Tame construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsBisSide.lean#L16-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsBisSide.lean#L16-L52

import Mathlib
import Definitions.hex_7c.hex_0d.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleThreePrime
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSumOfInputs
import Definitions.hex_26.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointParOfTwist
import Definitions.hex_79.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistInvOfCharLawsMultOne
import Definitions.hex_6d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FirstCharacterTrivialWildInertiaTypePrimeStatement
import Definitions.hex_05.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisSide
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_79.hex_af.Thm_GlobalTheory_ChiTame_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_93.hex_a2.Thm_GlobalTheory_WildAdditive_main
import Theorems.hex_7e.hex_d8.Thm_GlobalTheory_WildSetSQ_main
import Theorems.hex_92.hex_71.Thm_GlobalTheory_WildUnipotent_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.AdmTame
open Polynomial

theorem GlobalTheory.AdmTame.main : ∀ D : D7, SumRepresentations.tie0 D → SumRepresentations.adm2 D → SumRepresentations.adm5 D → GlobalTheory.RowTie.LabTame D.nd D.naut → AdmissibleThreePrime.LabelDegreeHypotheses D := by sorry
