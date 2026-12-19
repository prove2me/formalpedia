-- Prove2me | Theorems.hex_15.hex_a4.Thm_GlobalTheory_TheoremBQD_main_of
-- name    : GlobalTheory.TheoremBQD.main_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:30:10.342119+00:00
-- url     : https://prove2.me/theorems/15a4896a-fa9a-5fd3-8444-e73a7be77819
-- title:
--   Theorem BQD: main of
-- statement:
--   The Theorem BQD construction uses the main of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PolynomialBoundSetup.lean#L37-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PolynomialBoundSetup.lean#L37-L73

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_b0.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_NuHost
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_54.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitBoundOfParamsStatement
import Definitions.hex_77.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmJumpSetupStatement
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetPointGoodStatement
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthBoundOfRowConditionsAndDualityTheoremsStatement
import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StatementJAll
import Definitions.hex_12.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisLast
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_2c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LNotMemGset
import Definitions.hex_dc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedPlaceSelmerLengthBoundOfLocalDualityStatement
import Definitions.hex_29.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolynomialBoundSetup
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.TheoremBQD
open MvPolynomial

theorem GlobalTheory.TheoremBQD.main_of (hc : GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), ∀ (r : ∀ i : D.nd.Loc, D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))) (ρ : ∀ i : D.nd.Loc, D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (large₂ : SizeData₂ D) (ep : Bool) (C : ℝ) (Qp : MvPolynomial (Fin 3) ℕ), 2080 ≤ C → (∀ f r t : ℕ, 260 * f ^ 2 * t ^ 2 * (r + t) ≤ EmbeddingTypeJumps.polyVal Qp f r t) → EmbeddingTypeJumps.GlobalIndexAwayFromTypes r ρ → EmbeddingTypeJumps.admG1 r → EmbeddingTypeJumps.admG2 r ρ → EmbeddingTypeJumps.admG3 r ρ → EmbeddingTypeJumps.admG4 r → EmbeddingTypeJumps.admG5 r → EmbeddingTypeJumps.admG6 r → EmbeddingTypeJumps.iwahoriAdmissibleSet r ρ → EmbeddingTypeJumps.KillingTwistedPlaces ρ → EmbeddingTypeJumps.HodgeJumpWindowsAtDistinguishedPrimes r ep large₂ → EmbeddingTypeJumps.FontaineSubOfSumsAtDistinguishedPrimes r ρ → (∀ i : D.nd.Loc, EmbeddingTypeJumps.AtQD i → TruncatedSeriesCountingIdentities.TameGeneratorConditions i) → EmbeddingTypeJumps.ParametersPolynomiallyBounded large₂ → EmbeddingTypeJumps.Conclusion0 D ∧ EmbeddingTypeJumps.Conclusion1 D ∧ EmbeddingTypeJumps.Conclusion2 ρ large₂ C Qp) : ∃ (constantFirstHub : ℝ) (Q : MvPolynomial (Fin 3) ℕ), Hypotheses₂ → ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (nch : NChoice D) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (X : KillingConditions.HubData D) (C₂ : ℝ), Setup L nch HW X C₂ → EmbeddingTypeJumps.Conclusion2 X.ρ L constantFirstHub Q := by sorry
