-- Prove2me | Theorems.hex_2e.hex_81.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_mcPts_mono_a5b7c4e343b1
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_mcPts_mono_a5b7c4e343b1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:42:09.522874+00:00
-- url     : https://prove2.me/theorems/2e81738d-1653-5c33-ae37-0ca3735fc51c
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half Metric Local mc Pts mono a5b7c4e343b1: P2 M Ground Theory Heights  Heights For Second Half Metric Local mc Pts mono a5b7c4e343b1
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half Metric Local mc Pts mono a5b7c4e343b1 construction uses the P2 M Ground Theory Heights  Heights For Second Half Metric Local mc Pts mono a5b7c4e343b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/MetricLocal.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/MetricLocal.lean#L24-L25

import Mathlib
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ff.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterExtLocal
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.ForSecondHalf.MetricLocal
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_mcPts_mono_a5b7c4e343b1 {P W : Ideal (MRing ι)} (h : P ≤ W) : mcPts W ⊆ mcPts P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«MetricLocal».«mcPts_mono» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_mcPts_mono_a5b7c4e343b1
