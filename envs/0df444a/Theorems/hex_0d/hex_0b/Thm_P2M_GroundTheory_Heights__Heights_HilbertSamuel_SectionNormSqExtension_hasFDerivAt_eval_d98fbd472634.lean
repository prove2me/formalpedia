-- Prove2me | Theorems.hex_0d.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_hasFDerivAt_eval_d98fbd472634
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_hasFDerivAt_eval_d98fbd472634
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:15:10.974679+00:00
-- url     : https://prove2.me/theorems/0d0b36a1-7eaf-5c0b-838b-79ac3ad022e8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension has FDeriv At eval d98fbd472634: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension has FDeriv At
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension has FDeriv At eval d98fbd472634 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension has FDeriv At eval d98fbd472634 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L20-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L20-L65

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_hasFDerivAt_eval_d98fbd472634 (P : MvPolynomial J ℂ) (x : J → ℂ) :
    HasFDerivAt (fun y => eval y P)
      (∑ q, eval x (pderiv q P) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) q) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«hasFDerivAt_eval» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_hasFDerivAt_eval_d98fbd472634
