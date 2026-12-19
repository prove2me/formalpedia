-- Prove2me | Theorems.hex_1d.hex_51.Thm_GlobalTheory_NLink_splitPrime_hyps
-- name    : GlobalTheory.NLink.splitPrime_hyps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:03:30.565215+00:00
-- url     : https://prove2.me/theorems/1d51a02e-a863-5d94-9e6b-5f261288869a
-- title:
--   NLink: split Prime hyps
-- statement:
--   The NLink construction uses the split Prime hyps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedPlacesDeclared.lean#L30-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedPlacesDeclared.lean#L30-L62

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_54.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitBoundOfParamsStatement
import Definitions.hex_d1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetPointGoodStatement
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmG2TwistSetupStatement
import Definitions.hex_08.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmG5SetupStatement
import Definitions.hex_8b.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftColumnRowSetupStatement
import Definitions.hex_2e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmH0SetupStatement
import Definitions.hex_4e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AmbientSubContinuitySetupStatement
import Definitions.hex_34.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBlochKatoConditionOfWachModulesStatement
import Definitions.hex_43.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeWachModuleExistsProofStatement
import Definitions.hex_7f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremTbOfLocalBlochKatoDualityEulerStatement
import Definitions.hex_e5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoAnnihilatorAllOfTateDualityEulerCharStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateFinitenessAllOfLocalTateDualityStatement
import Definitions.hex_c8.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StatementJAll
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrysOnCondOfEveryDatum
import Definitions.hex_0f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolySpanAndHomRelationsOfAdmissible
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_a9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedPlacesDeclared
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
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
open GlobalTheory GlobalTheory.NLink

theorem GlobalTheory.NLink.splitPrime_hyps : Hypotheses₂ → ∀ (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (nch : NChoice D) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (X : KillingConditions.HubData D) (C₂ : ℝ), Setup L nch HW X C₂ → ∀ i, TwistedPlaces.TwLoc D i → D.nd.l i ∉ TwistedPlaces.gset D → KillingConditions.RangeAD L X.exc (D.nd.l i) → TwistedPlaces.SplitK D (D.nd.l i) → ∃ ep, EmbeddingTypes.hypDecl i (X.dc i) ep ∧ (∀ v ∈ placesOver D.host.E (D.nd.l i), v.asIdeal.ramificationIdx ℤ = 1) ∧ ∀ π ∈ D.nd.Zgood i, EmbeddingTypes.admitted i (X.r i) (X.ρ i) π (X.dc i) ep (X.eS i) (X.c0 i) (X.cB i) := by sorry
