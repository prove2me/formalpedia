-- Prove2me | Theorems.hex_1f.hex_dc.Thm_GlobalTheory_LocalFieldsQD_main
-- name    : GlobalTheory.LocalFieldsQD.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:35:25.919888+00:00
-- url     : https://prove2.me/theorems/1fdc3eb6-8f23-57ac-b2b4-3945bce2b8bc
-- title:
--   Local Fields QD: main
-- statement:
--   The Local Fields QD construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalFieldsAtAuxiliaryPrimes.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalFieldsAtAuxiliaryPrimes.lean#L19-L28

import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_02.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationTwoAndConjugationAtQAndDStatement
import Definitions.hex_7c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionOverQOrDEqUnramifiedSupSqrtStatement
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqrtNegPrimeMemPadicCyclotomicStatement
import Definitions.hex_d2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqrtNegPrimeNotMemMaxUnramifiedStatement
import Definitions.hex_f6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StructureUnramifiedAdjoinSqrtNegPrimeStatement
import Definitions.hex_49.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldsAtAuxiliaryPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.LocalFieldsQD

theorem GlobalTheory.LocalFieldsQD.main : ∀ D : D7, EmbeddingTypeJumps.Conclusion0 D ∧ EmbeddingTypeJumps.Conclusion1 D := by sorry
