-- Prove2me | Theorems.hex_3c.hex_6e.Thm_GlobalTheory_TheoremBQD_polyB_val
-- name    : GlobalTheory.TheoremBQD.polyB_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:31:11.398828+00:00
-- url     : https://prove2.me/theorems/3c6ef67b-685f-5643-b8b7-8a54b7f3ce08
-- title:
--   Theorem BQD: poly B val
-- statement:
--   The Theorem BQD construction uses the poly B val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PolynomialBoundSetup.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PolynomialBoundSetup.lean#L30-L31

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

theorem GlobalTheory.TheoremBQD.polyB_val (f r t : ℕ) : 260 * f ^ 2 * t ^ 2 * (r + t) ≤ EmbeddingTypeJumps.polyVal polyB f r t := by sorry
