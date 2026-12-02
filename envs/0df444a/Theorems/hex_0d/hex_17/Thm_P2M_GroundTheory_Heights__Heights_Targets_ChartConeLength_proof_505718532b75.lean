-- Prove2me | Theorems.hex_0d.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartConeLength_proof_505718532b75
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ChartConeLength_proof_505718532b75
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:15:29.238702+00:00
-- url     : https://prove2.me/theorems/0d177218-17a4-5968-8a61-ed6755a3acea
-- title:
--   P2 M Ground Theory Heights  Heights Targets Chart Cone Length proof 505718532b75: P2 M Ground Theory Heights  Heights Targets Chart Cone Length proof 505718532b75
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Chart Cone Length proof 505718532b75 construction uses the P2 M Ground Theory Heights  Heights Targets Chart Cone Length proof 505718532b75 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartConeLength.lean#L110-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartConeLength.lean#L110-L222

import Mathlib
import Definitions.hex_fa.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartConeLength
import Definitions.hex_31.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StConeRingLaurent
import Definitions.hex_f1.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartDehomIdeal
import Definitions.hex_f3.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLocalMultComap
import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_82.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPrimeComplexRadical
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_26.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartConeLength
import Theorems.hex_ab.hex_82.Thm_P2M_GroundTheory_Heights__Heights_FundCycleBaseChange_proof_63fe28d8b32b
import Theorems.hex_f8.hex_40.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PrimeComplexRadical_proof_585253e2adbe
import Theorems.hex_32.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_RadicalBaseChange_proof_fda9669ff964
import Theorems.hex_da.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_Targets_LocalMultComap_proof_04be5379acb4
import Theorems.hex_7e.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_localMult_map_of_flat_9840763cb348
import Theorems.hex_73.hex_61.Thm_P2M_GroundTheory_Heights__Heights_mem_segreChartComponents_1a9d50ef3666
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog IsMultiHomogIdeal divSuppArith)
open GroundTheory.Heights₂.Heights (localMult localMult_map_of_flat segreChartIdeal segreChartComponents
  mem_segreChartComponents)
open ChartConeLength

theorem P2M_GroundTheory_Heights__Heights_Targets_ChartConeLength_proof_505718532b75 (hT : ConeRingLaurent.Statement) (hN : ChartDehomIdeal.Statement) :
    ChartConeLength.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ChartConeLength».«proof» := P2M_GroundTheory_Heights__Heights_Targets_ChartConeLength_proof_505718532b75
