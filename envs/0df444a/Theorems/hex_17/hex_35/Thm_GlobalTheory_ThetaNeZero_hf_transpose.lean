-- Prove2me | Theorems.hex_17.hex_35.Thm_GlobalTheory_ThetaNeZero_hf_transpose
-- name    : GlobalTheory.ThetaNeZero.hf_transpose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:45:12.020314+00:00
-- url     : https://prove2.me/theorems/17358b96-ba98-5dc9-8a0a-dc79e8e0afb5
-- title:
--   Theta Ne Zero: hf transpose
-- statement:
--   The Theta Ne Zero construction uses the hf transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/MemPerGrpOfIntegral.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/MemPerGrpOfIntegral.lean#L40-L41

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_f4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FockHxDifferentiable
import Definitions.hex_8f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaValueStandardLatticeEqClassicalThetaStatement
import Definitions.hex_cc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsTorusOfSelfD
import Definitions.hex_3b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIntegralHarmonicNeZeroAndIsHomogeneous
import Definitions.hex_a9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaRuleExistsAndEval
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAnalyticDataUnitFrameFramedPointStatement
import Definitions.hex_09.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaFunctionIsogenyRestrictionStatement
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_c9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemPerGrpOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.ThetaNeZero
variable {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ)

theorem GlobalTheory.ThetaNeZero.hf_transpose (a v : Fin g → ℂ) : star v ⬝ᵥ Hmᵀ *ᵥ a = hermForm Hm a v := by sorry
