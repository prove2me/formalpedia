-- Prove2me | Theorems.hex_15.hex_cf.Thm_GlobalTheory_RefLevel_vV_pos
-- name    : GlobalTheory.RefLevel.vV_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:23:15.20504+00:00
-- url     : https://prove2.me/theorems/15cfb165-5dd8-533a-8c97-b620d91cc23d
-- title:
--   Ref Level: v V pos
-- statement:
--   The Ref Level construction uses the v V pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupLatticeReferenceExponentThetaWeightLevelLeOne.lean#L48-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupLatticeReferenceExponentThetaWeightLevelLeOne.lean#L48-L64

import Mathlib
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PolyBetween
import Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LocalValuationColumns
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_38.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaGeneratorsLeastValueOverLevelPrime
import Definitions.hex_49.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsProductDataCopiesTrivialisationValuation
import Definitions.hex_51.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharacters
import Definitions.hex_0d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIsNabUncond
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_f3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionUniformisedChartScaleStatement
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShortPeriodLatticeBasisBalancedSlopeStatement
import Definitions.hex_3e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaRuleBoundedBelow
import Definitions.hex_0b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormClearDenominatorsAwayFromPlaceStatement
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaRulesExistAndCusp
import Definitions.hex_b7.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelHalfSplit
import Definitions.hex_44.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupLatticeReferenceExponentThetaWeightLevelLeOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_5f.hex_9d.Thm_GlobalTheory_AlgLawsCompare_vV_pos
import Theorems.hex_9d.hex_b6.Thm_GlobalTheory_IntegralPull_vV_pos
import Theorems.hex_ba.hex_fd.Thm_GlobalTheory_PlaceExtField_vV_pos
import Theorems.hex_b3.hex_be.Thm_GlobalTheory_ThetaBound_Prep_vV_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.PGsh
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum GlobalTheory.FactorDepth GlobalTheory.CharDepth GlobalTheory.FGDepth GlobalTheory.PtTie GlobalTheory.PlaceInt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.RefLevel

theorem GlobalTheory.RefLevel.vV_pos {K : Type} [Field K] [NumberField K] {p : ℕ} (hp : p ≠ 0) {la : HeightOneSpectrum (𝓞 K)}
    (hla : (p : 𝓞 K) ∈ la.asIdeal) {T : CDVR} {io : K →+* T.Fr} {k : ℕ} (ho : OverLa la T.V io k) :
    0 < vV T.V (p : T.Fr) := by sorry
