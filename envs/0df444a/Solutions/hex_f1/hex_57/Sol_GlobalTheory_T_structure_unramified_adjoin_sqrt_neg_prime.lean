-- Prove2me | solution 1 for GlobalTheory.T.structure_unramified_adjoin_sqrt_neg_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:05:06.364095+00:00
-- url     : https://prove2.me/submissions/479c5297-e760-454c-94ed-6a5e1affb4a3

import Mathlib
import Definitions.hex_50.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StructureUnramifiedAdjoinSqrtNegPrime
import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_f6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StructureUnramifiedAdjoinSqrtNegPrimeStatement
import Theorems.hex_72.hex_32.Thm_GlobalTheory_SqrtNegL_structure_sqrt_neg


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (K : FinExt l) (M : IntermediateField ℚ_[l] (Om l)) (y : Om l), M ≤ MaximalUnramifiedExtension l → y ^ 2 = -(l : Om l) → y ∉ MaximalUnramifiedExtension l → y ∈ IntermediateField.adjoin ℚ_[l] {x : Om l | x ^ (l ^ 1) = 1} → K.1 = M ⊔ IntermediateField.adjoin ℚ_[l] {y} → K.1 = K0 K ⊔ IntermediateField.adjoin ℚ_[l] {y} ∧ K.1 ≤ Ks K 1 ∧ Module.finrank ↥(K0 K) ↥K.1 = 2 ∧ Module.finrank ℚ_[l] ↥(Ks K 1) = (l - 1) / 2 * Module.finrank ℚ_[l] ↥K.1 := by
  first | exact @GlobalTheory.SqrtNegL.structure_sqrt_neg | exact GlobalTheory.SqrtNegL.structure_sqrt_neg | (intros; apply GlobalTheory.SqrtNegL.structure_sqrt_neg <;> assumption)
end _root_.GlobalTheory.T
