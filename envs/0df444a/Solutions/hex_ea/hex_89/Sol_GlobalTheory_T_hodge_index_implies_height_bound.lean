-- Prove2me | solution 1 for GlobalTheory.T.hodge_index_implies_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:40:26.173292+00:00
-- url     : https://prove2.me/submissions/98758487-422b-4b66-bae6-7a308667856c

import Mathlib
import Definitions.hex_8c.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeIndexImpliesHeightBound
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_2b.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegGeomDeg
import Definitions.hex_0a.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeIndexImpliesHeightBoundStatement
import Theorems.hex_d9.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_Small_smallCountUpper_of_moriwaki
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.Small Filter Topology
set_option maxHeartbeats 1000000
theorem solution : MoriwakiHSStatement → ArithmeticHilbertSamuelUpperBound := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Small.smallCountUpper_of_moriwaki | exact GlobalTheory.CompanionTheory.Ar.Small.smallCountUpper_of_moriwaki | (intros; apply GlobalTheory.CompanionTheory.Ar.Small.smallCountUpper_of_moriwaki <;> assumption)
