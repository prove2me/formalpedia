-- Prove2me | solution 1 for GlobalTheory.TheoremB.closingIneq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:08:49.990658+00:00
-- url     : https://prove2.me/submissions/135db0dc-009a-4d89-8e20-5739b750c064

import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_7d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleShapeAndEpsilonAtEveryLocalisation
import Definitions.hex_05.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldsAtAuxiliaryPrimesStatement
import Definitions.hex_00.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowPlacesSatisfyRowHypothesisAtQAndDStatement
import Definitions.hex_73.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockBoundQdPlacesUniformConstStatement
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoHypothesisGlobalStepAtQdStatement
import Definitions.hex_a2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulLtFinrankCyclotomicAtQAndDStatement
import Definitions.hex_84.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremBRamifiedPrimesNeTypePrimesStatement
import Definitions.hex_7c.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremBLocalDegreeSumBoundsStatement
import Definitions.hex_53.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosingNumericalInequalityTheoremBStatement
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_e0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremBOfAdmittedHypotheses
import Theorems.hex_2d.hex_43.Thm_GlobalTheory_T_closing_numerical_inequality_theoremB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TheoremB
namespace GlobalTheory.TheoremB
theorem _root_.solution : ∀ (CA C b l S η Rw Tb Vd : ℝ) (f r t m p : ℕ), 13 * max CA 0 ≤ C → 260 * f ^ 2 * t ^ 2 * (r + t) ≤ p → 1 ≤ t → 1 ≤ f → m ≤ r → 3 ≤ l → 0 ≤ S → 0 ≤ η → 0 < b → 1 < Real.log b → Rw ≤ max CA 0 * (3 * (f : ℝ) * r * (4 * b / l + 2 * S + 2 * Real.logb l (2 * b) + 1 + η + t) + 6 * (f : ℝ) * m * (2 * b + 1)) + f → Tb ≤ 240 * (t : ℝ) ^ 2 * (f : ℝ) ^ 2 * ((r : ℝ) + t) * Real.log b → Vd ≤ 4 * ((r : ℝ) + t) * t → Rw + Tb + Vd ≤ C * f * (r * (b / l + S + t + η + Real.log b) + m * b) + (p : ℝ) * Real.log b := GlobalTheory.T.closing_numerical_inequality_theoremB
end GlobalTheory.TheoremB
