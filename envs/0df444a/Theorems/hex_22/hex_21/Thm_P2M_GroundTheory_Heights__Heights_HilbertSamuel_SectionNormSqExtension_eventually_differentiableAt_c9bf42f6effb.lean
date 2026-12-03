-- Prove2me | Theorems.hex_22.hex_21.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_eventually_differentiableAt_c9bf42f6effb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_eventually_differentiableAt_c9bf42f6effb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:15:10.861154+00:00
-- url     : https://prove2.me/theorems/22211928-63f8-5549-88bf-57f420a74f5e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension eventually differentiable At c9bf42f6effb: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension eve
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension eventually differentiable At c9bf42f6effb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension eventually differentiable At c9bf42f6effb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L109-L111

import Mathlib
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_eventually_differentiableAt_c9bf42f6effb {f : (J → ℂ) → ℝ} {z : J → ℂ} (hf : ContDiffAt ℝ 2 f z) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ f y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«eventually_differentiableAt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_eventually_differentiableAt_c9bf42f6effb
