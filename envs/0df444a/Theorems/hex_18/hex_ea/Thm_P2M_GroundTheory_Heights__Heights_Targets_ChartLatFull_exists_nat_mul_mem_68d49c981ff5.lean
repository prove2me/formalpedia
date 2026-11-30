-- Prove2me | Theorems.hex_18.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartLatFull_exists_nat_mul_mem_68d49c981ff5
-- name    : P2M_GroundTheory_Heights__Heights_Targets_ChartLatFull_exists_nat_mul_mem_68d49c981ff5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:04:53.139688+00:00
-- url     : https://prove2.me/theorems/18ea9edb-4ed7-537d-a02c-ddab7ada6abe
-- title:
--   P2 M Ground Theory Heights  Heights Targets Chart Lat Full exists nat mul mem 68d49c981ff5: P2 M Ground Theory Heights  Heights Targets Chart Lat Full exists nat mul mem 68d49c981ff5
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Chart Lat Full exists nat mul mem 68d49c981ff5 construction uses the P2 M Ground Theory Heights  Heights Targets Chart Lat Full exists nat mul mem 68d49c981ff5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartLatFull.lean#L41-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PChartLatFull.lean#L41-L57

import Mathlib
import Definitions.hex_95.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartLatFull
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_50.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartLatFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.ChartLatFull
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_ChartLatFull_exists_nat_mul_mem_68d49c981ff5 [NumberField Ω] {y : (Σ k, ι k) → Ω} (hy : Birational y) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (t : Ω) : ∃ n : ℕ, 0 < n ∧ (n : Ω) * t ∈ chartRingZ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«ChartLatFull».«exists_nat_mul_mem» := P2M_GroundTheory_Heights__Heights_Targets_ChartLatFull_exists_nat_mul_mem_68d49c981ff5
