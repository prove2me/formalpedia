-- Prove2me | Theorems.hex_03.hex_02.Thm_GlobalTheory_T_sqrt_neg_prime_mem_padic_cyclotomic
-- name    : GlobalTheory.T.sqrt_neg_prime_mem_padic_cyclotomic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:50:23.075479+00:00
-- url     : https://prove2.me/theorems/03021840-93e5-5122-b09d-3ce20ca2284d
-- title:
--   T: sqrt neg prime mem padic cyclotomic
-- statement:
--   The T construction uses the sqrt neg prime mem padic cyclotomic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SqrtNegPrimeMemPadicCyclotomicStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SqrtNegPrimeMemPadicCyclotomicStatement.lean#L13-L14

import Mathlib
import Definitions.hex_85.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqrtNegPrimeMemPadicCyclotomic
import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqrtNegPrimeMemPadicCyclotomicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sqrt_neg_prime_mem_padic_cyclotomic : ∀ (l : ℕ) [Fact l.Prime], l % 4 = 3 → ∀ y : Om l, y ^ 2 = -(l : Om l) → y ∈ IntermediateField.adjoin ℚ_[l] {x : Om l | x ^ (l ^ 1) = 1} := by sorry
