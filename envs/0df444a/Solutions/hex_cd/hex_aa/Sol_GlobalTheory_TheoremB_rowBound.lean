-- Prove2me | solution 1 for GlobalTheory.TheoremB.rowBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:10:29.914154+00:00
-- url     : https://prove2.me/submissions/22028621-04bc-42bb-86d2-f2fb5a283e00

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
import Theorems.hex_00.hex_3a.Thm_GlobalTheory_NFacts_Core_admA
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1
import Theorems.hex_43.hex_eb.Thm_GlobalTheory_T_rowPlaces_satisfy_rowHypothesis_at_q_and_d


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
theorem _root_.solution : ∀ (D : D7) (r : ∀ i : D.nd.Loc, D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : ∀ i : D.nd.Loc, D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (large₂ : SizeData₂ D) (ep : Bool) (CA : ℝ), EmbeddingTypeJumps.Conclusion0 D → EmbeddingTypeJumps.Conclusion1 D → EmbeddingTypeJumps.admA (D := D) CA → EmbeddingTypeJumps.HodgeJumpWindowsAtDistinguishedPrimes r ep large₂ → EmbeddingTypeJumps.FontaineSubOfSumsAtDistinguishedPrimes r ρ → EmbeddingTypeJumps.admG2 r ρ → EmbeddingTypeJumps.iwahoriAdmissibleSet r ρ → EmbeddingTypeJumps.LiteratureHypotheses (D := D) → EmbeddingTypeJumps.ParametersPolynomiallyBounded large₂ → ∀ i : D.nd.Loc, EmbeddingTypeJumps.AtQD i → ∀ π ∈ D.nd.Zgood i, ∀ dc : TruncatedSeriesCountingIdentities.Decl D i, ∃ lenRow : HeightOneSpectrum (𝓞 D.host.E) → ℚ, TruncatedSeriesCountingIdentities.LengthBoundAtPlaces i (r i) (ρ i) π dc lenRow ∧ ∀ w ∈ dc.row, (lenRow w : ℝ) ≤ max CA 0 * (((locDeg D.host.E w : ℕ) + 1 : ℝ) * (D.R.r : ℝ) * (4 * large₂.sc.b / (D.nd.l i : ℝ) + 2 * large₂.Sc + 2 * Real.logb (D.nd.l i : ℝ) (2 * large₂.sc.b) + 1 + large₂.etaSz + (D.R.t : ℝ)) + 3 * ((locDeg D.host.E w : ℕ) : ℝ) * (D.R.m : ℝ) * (2 * large₂.sc.b + 1)) + 1 := GlobalTheory.T.rowPlaces_satisfy_rowHypothesis_at_q_and_d
end GlobalTheory.TheoremB
