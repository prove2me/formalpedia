-- Prove2me | Theorems.hex_06.hex_54.Thm_GlobalTheory_PrimesQD_ramification_two_and_conjugation_at_q_and_d
-- name    : GlobalTheory.PrimesQD.ramification_two_and_conjugation_at_q_and_d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:23:46.657985+00:00
-- url     : https://prove2.me/theorems/06545405-4cf7-5eb3-af81-5964262edf8e
-- title:
--   Primes QD: ramification two and conjugation at q and d
-- statement:
--   The Primes QD construction uses the ramification two and conjugation at q and d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationTwoAndConjugationAtQAndD.lean#L85-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RamificationTwoAndConjugationAtQAndD.lean#L85-L129

import Mathlib
import Definitions.hex_82.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ImageMemOfGens
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_c1.hex_75.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Inertia
import Definitions.hex_4c.hex_bf.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Decomp
import Definitions.hex_a8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationTwoAndConjugationAtQAndD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.PrimesQD
open Formalism.FrobeniusOrbits Formalism.MainNotions.EmbeddingTypeJumps
open scoped Pointwise

theorem GlobalTheory.PrimesQD.ramification_two_and_conjugation_at_q_and_d : ∀ D : D7, EmbeddingTypeJumps.Conclusion1 D := by sorry
