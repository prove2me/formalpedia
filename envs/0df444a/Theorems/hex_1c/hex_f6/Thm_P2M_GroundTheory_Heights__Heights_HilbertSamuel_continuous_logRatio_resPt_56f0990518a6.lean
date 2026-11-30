-- Prove2me | Theorems.hex_1c.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_continuous_logRatio_resPt_56f0990518a6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_continuous_logRatio_resPt_56f0990518a6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:36.366668+00:00
-- url     : https://prove2.me/theorems/1cf6f66d-b561-59e5-887f-5d4a36a3624e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel continuous log Ratio res Pt 56f0990518a6: P2 M Ground Theory Heights  Heights Hilbert Samuel continuous log Ratio res Pt 56f0990518a6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel continuous log Ratio res Pt 56f0990518a6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel continuous log Ratio res Pt 56f0990518a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResolutionPotentials.lean#L98-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResolutionPotentials.lean#L98-L114

import Mathlib
import Definitions.hex_68.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionMetricObjects
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_63.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMixSt
import Definitions.hex_9c.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResolutionPotentials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M Filter Topology
open scoped ContDiff
noncomputable section
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_continuous_logRatio_resPt_56f0990518a6 (d : HSMDatum D Ω κ) {m₀ m₁ : ConeMetric ℂ (Ix κ)}
    (h₀ : IsSmoothMetric m₀) (h₁ : IsSmoothMetric m₁) :
    Continuous fun y => logRatio m₀ m₁ (resPt d y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«continuous_logRatio_resPt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_continuous_logRatio_resPt_56f0990518a6
