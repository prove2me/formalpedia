-- Prove2me | Theorems.hex_45.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_heightsNonneg_1a6032eed122
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_heightsNonneg_1a6032eed122
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T01:12:58.352513+00:00
-- url     : https://prove2.me/theorems/45f80bf8-709a-51dc-bf7e-a852d464ccb6
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half fs Scaled heights Nonneg 1a6032eed122: P2 M Ground Theory Heights  Heights For Second Half fs Scaled heights Nonneg 1a6032eed122
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half fs Scaled heights Nonneg 1a6032eed122 construction uses the P2 M Ground Theory Heights  Heights For Second Half fs Scaled heights Nonneg 1a6032eed122 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PFSSmallCountBound.lean#L33-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PFSSmallCountBound.lean#L33-L58

import Mathlib
import Definitions.hex_15.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallCountBound
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
import Definitions.hex_63.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSTopPos
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_a6.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ZcombIsConjInvariantH
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_52.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PFSSmallCountBound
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I2 GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
  Filter Topology
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_heightsNonneg_1a6032eed122 (P : Ideal (MRing ι)) {C : ℝ} (hC : 1 ≤ C) (II : IntersectionSystem)
    (hII : IsIntersectionSystem II) : HeightsNonneg II P (fsScaled ι C) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«fsScaled_heightsNonneg» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_heightsNonneg_1a6032eed122
