-- Prove2me | Theorems.hex_0c.hex_9f.Thm_P2M_GlobalTheory_Dict_ReadAll_isSB_smul__b2f7d29cfabb
-- name    : P2M_GlobalTheory_Dict_ReadAll_isSB_smul__b2f7d29cfabb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:34:46.385947+00:00
-- url     : https://prove2.me/theorems/0c9f22c5-bf24-53c5-92d7-8482de8d0ce2
-- title:
--   P2 M Global Theory Dict Read All is SB smul  b2f7d29cfabb: P2 M Global Theory Dict Read All is SB smul  b2f7d29cfabb
-- statement:
--   The P2 M Global Theory Dict Read All is SB smul  b2f7d29cfabb construction uses the P2 M Global Theory Dict Read All is SB smul  b2f7d29cfabb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ShortSeriesReadingsEqClassicalThetaSeries.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ShortSeriesReadingsEqClassicalThetaSeries.lean#L31-L34

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinear
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeight
import Definitions.hex_05.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConstOfNormFactorUnitFr
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_35.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CastFrMemDom
import Definitions.hex_9f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsStabiliserInvariantPullBoundedSection
import Definitions.hex_1e.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnalyticFibreUnitFrameUniformisation
import Definitions.hex_b6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IteratedFDerivSmulAll
import Definitions.hex_0d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortSeriesReadingsEqClassicalThetaSeries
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
open Formalism.L2.Pj hiding Unf GoodEmb IsUnf rdU laU perFr
open Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.ReadAll
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}

theorem P2M_GlobalTheory_Dict_ReadAll_isSB_smul__b2f7d29cfabb (a : ℂ) {φ : TF n g} (h : IsSB φ) : IsSB (a • φ) := by sorry

alias «GlobalTheory».«Dict».«ReadAll».«isSB_smul'» := P2M_GlobalTheory_Dict_ReadAll_isSB_smul__b2f7d29cfabb
