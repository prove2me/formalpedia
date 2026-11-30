-- Prove2me | Theorems.hex_0b.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_fsHeight_nonneg_64c67d049ece
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_fsHeight_nonneg_64c67d049ece
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:23:42.925994+00:00
-- url     : https://prove2.me/theorems/0bb72be2-2f8b-46cf-822a-84ea5df3405d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free fs Height nonneg 64c67d049ece: P2 M Ground Theory Heights  Heights Lower Bound Free fs Height nonneg 64c67d049ece
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free fs Height nonneg 64c67d049ece construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free fs Height nonneg 64c67d049ece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample/Objects.lean#L94-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/Counterexample/Objects.lean#L94-L106

import Mathlib
import Definitions.hex_22.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_IsFrameOverLine
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_53.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSmoothHermConstLine
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_8c.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_Counterexample_Objects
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Matrix ComplexOrder
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_fsHeight_nonneg_64c67d049ece (II : IntersectionSystem) (hII : IsIntersectionSystem II) :
    ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2] := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«fsHeight_nonneg» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_fsHeight_nonneg_64c67d049ece
