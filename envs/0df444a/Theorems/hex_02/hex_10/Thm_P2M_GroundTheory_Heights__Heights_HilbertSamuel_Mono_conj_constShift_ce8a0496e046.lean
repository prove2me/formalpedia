-- Prove2me | Theorems.hex_02.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_conj_constShift_ce8a0496e046
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_conj_constShift_ce8a0496e046
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:16:40.623071+00:00
-- url     : https://prove2.me/theorems/021056f6-9f2c-5794-9136-7c9aeec200e8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Mono conj const Shift ce8a0496e046: P2 M Ground Theory Heights  Heights Hilbert Samuel Mono conj const Shift ce8a0496e046
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Mono conj const Shift ce8a0496e046 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Mono conj const Shift ce8a0496e046 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L298-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L298-L300

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_conj_constShift_ce8a0496e046 {A : HermLine ι} (h : IsConjInvariantH A) (t : ℝ) :
    IsConjInvariantH (HermLine.constShift A t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Mono».«conj_constShift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_conj_constShift_ce8a0496e046
