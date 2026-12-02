-- Prove2me | Theorems.hex_29.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Targets_segreChartSet_mono_c875d66b0b84
-- name    : P2M_GroundTheory_Heights__Heights_Targets_segreChartSet_mono_c875d66b0b84
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:13:09.325894+00:00
-- url     : https://prove2.me/theorems/293be927-77c5-5648-b008-517c683e659b
-- title:
--   P2 M Ground Theory Heights  Heights Targets segre Chart Set mono c875d66b0b84: P2 M Ground Theory Heights  Heights Targets segre Chart Set mono c875d66b0b84
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets segre Chart Set mono c875d66b0b84 construction uses the P2 M Ground Theory Heights  Heights Targets segre Chart Set mono c875d66b0b84 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartDivisorCompare.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartDivisorCompare.lean#L20-L24

import Mathlib
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a4.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartDivisor
import Definitions.hex_d8.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartIntegral
import Definitions.hex_5d.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartDivisorComponents
import Definitions.hex_c1.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartDivisorLength
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartIntegralPoints
import Definitions.hex_62.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartDivisorCompare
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
open MvPolynomial Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm IsArithVar IsSectionOn ptsIntegral pot segre divSupp IsHorizontal
  multAt divSupp_finite divSuppArith)
open GroundTheory.Heights₂.Heights (varInt localMult IsDegZeroSmooth segreChartSet segreChartComponents chartLift
  SegreChartIntegral.Statement)

theorem P2M_GroundTheory_Heights__Heights_Targets_segreChartSet_mono_c875d66b0b84 {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {P W : Ideal (MRing ι)}
    (h : P ≤ W) {m : ℕ} (σ : Fin m ≃ ((k : K) → ι k)) (i : (k : K) → ι k) :
    segreChartSet W σ i ⊆ segreChartSet P σ i := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«segreChartSet_mono» := P2M_GroundTheory_Heights__Heights_Targets_segreChartSet_mono_c875d66b0b84
