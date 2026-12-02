-- Prove2me | solution 1 for Formalism.MainNotions.G.loc8All_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:16:04.031486+00:00
-- url     : https://prove2.me/submissions/c0f65ed0-d451-459c-8316-2263a72cb9ef

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow
import Definitions.hex_a4.hex_eb.Def_Lemmata_GeneralBFactUpperBis_Imports
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Theorems.hex_a3.hex_b9.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b15
import Theorems.hex_02.hex_b1.Thm_Formalism_MainNotions_G_CountingStatementReduction_exponent_bound_eventually
import Theorems.hex_6b.hex_bb.Thm_Formalism_MainNotions_G_CountingStatementReduction_key_positivity_condition
import Theorems.hex_a5.hex_f1.Thm_Formalism_MainNotions_G_CountingStatementReduction_positivity_condition_eventually
import Theorems.hex_8d.hex_53.Thm_Formalism_MainNotions_G_CountingStatementReduction_weight_condition_from_integral_form
import Theorems.hex_4e.hex_f3.Thm_Formalism_MainNotions_G_GLWeightTheory_key_positivity_condition
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form
import Theorems.hex_c3.hex_58.Thm_Formalism_MainNotions_G_PolBridge_combined_weight_of_nested_sets


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
open Formalism.BasicNotions
namespace Formalism.MainNotions.G
theorem _root_.solution (h70 : ExtremalProjectorTools) (h6 : Loc6) (h : Loc8) : Loc8All where
  p13B := h.p13B
  p13A := h.p13A
  p15 := h.p15
  windowClauseTwo := h.windowClauseTwo
  windowClauseThree := h.windowClauseThree
  lWeylV := h.lWeylV
  lWitt := h6.wittIdent
  tFlatTop := h6.flatTop
  tFlatHH := h.tFlatHH
  hyperLatticeBasis := h6.dualHeightBasis
  hyperDualInclusion := h6.dualInclusionLattices
  tBePerfect := h6.bePerfect
  tHLSpans := h6.hlSpans
  tTestSide := h6.testSide
  tLPOneEvery := h6.lpOneEvery
  tCartanDomain := h.tCartanDomain
  tCartanOnto := h.tCartanOnto
  tKP1 := CountingStatementReduction.key_positivity_condition
  tKP2 := h.tKP2
  tKP3 := h.tKP3
  tRES := h.tRES
  thresholdClauseOne := CountingStatementReduction.positivity_condition_eventually
  thresholdClauseThree := CountingStatementReduction.exponent_bound_eventually
  instanceClauseEight := fun D X => PolBridge.combined_weight_of_nested_sets D X (GLWeightTheory.weight_condition_from_integral_form D) (ColumnFamilies.Top.b15 D)
end Formalism.MainNotions.G
