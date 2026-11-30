-- Prove2me | Theorems.hex_0d.hex_20.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_valAt_line_zero_f73d453d84a3
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_valAt_line_zero_f73d453d84a3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T08:43:27.13694+00:00
-- url     : https://prove2.me/theorems/0d20f1d9-a3dc-59a2-969c-3a47d59c1109
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line val At line zero f73d453d84a3: P2 M Ground Theory Heights  Heights Lower Bound Free Line val At line zero f73d453d84a3
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line val At line zero f73d453d84a3 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line val At line zero f73d453d84a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/LineMu.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/LineMu.lean#L20-L31

import Mathlib
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_b9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Weights
import Definitions.hex_42.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineMu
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Matrix ComplexConjugate
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_valAt_line_zero_f73d453d84a3 {z : (Σ _ : Unit, Fin 2) → ℂ} : valAt yLine (0 : Ω) z = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«valAt_line_zero» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_valAt_line_zero_f73d453d84a3
