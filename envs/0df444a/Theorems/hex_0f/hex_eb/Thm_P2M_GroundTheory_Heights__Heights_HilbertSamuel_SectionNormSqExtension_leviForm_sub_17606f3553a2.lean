-- Prove2me | Theorems.hex_0f.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_leviForm_sub_17606f3553a2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_leviForm_sub_17606f3553a2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T01:15:09.541643+00:00
-- url     : https://prove2.me/theorems/0febd411-2e8f-509b-9ea9-1b5ba2426a6e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension levi Form sub 17606f3553a2: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension levi Form sub 1760
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension levi Form sub 17606f3553a2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension levi Form sub 17606f3553a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L127-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L127-L135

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_leviForm_sub_17606f3553a2 {f g : (J → ℂ) → ℝ} {z : J → ℂ} (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z)
    (w : J → ℂ) : leviForm (fun x => f x - g x) z w = leviForm f z w - leviForm g z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«leviForm_sub» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_leviForm_sub_17606f3553a2
