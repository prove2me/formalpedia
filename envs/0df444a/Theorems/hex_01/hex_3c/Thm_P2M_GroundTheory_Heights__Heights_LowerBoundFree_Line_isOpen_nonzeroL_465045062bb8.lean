-- Prove2me | Theorems.hex_01.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_isOpen_nonzeroL_465045062bb8
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_isOpen_nonzeroL_465045062bb8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:24:16.038217+00:00
-- url     : https://prove2.me/theorems/013cea5d-0c34-5174-ae7b-8a75d2395de9
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line is Open nonzero L 465045062bb8: P2 M Ground Theory Heights  Heights Lower Bound Free Line is Open nonzero L 465045062bb8
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line is Open nonzero L 465045062bb8 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line is Open nonzero L 465045062bb8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsProjLineAmple.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsProjLineAmple.lean#L17-L19

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_30.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjLineAmple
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped ContDiff
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_isOpen_nonzeroL_465045062bb8 : IsOpen {y : (Σ _ : Unit, Fin 2) → ℂ | ∃ i, y ⟨(), i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«isOpen_nonzeroL» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_isOpen_nonzeroL_465045062bb8
