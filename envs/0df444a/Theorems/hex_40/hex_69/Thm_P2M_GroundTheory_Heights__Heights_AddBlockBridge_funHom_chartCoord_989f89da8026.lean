-- Prove2me | Theorems.hex_40.hex_69.Thm_P2M_GroundTheory_Heights__Heights_AddBlockBridge_funHom_chartCoord_989f89da8026
-- name    : P2M_GroundTheory_Heights__Heights_AddBlockBridge_funHom_chartCoord_989f89da8026
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T00:15:54.360799+00:00
-- url     : https://prove2.me/theorems/4069ddf4-e39d-4ce2-b604-32153f301681
-- title:
--   P2 M Ground Theory Heights  Heights Add Block Bridge fun Hom chart Coord 989f89da8026: P2 M Ground Theory Heights  Heights Add Block Bridge fun Hom chart Coord 989f89da8026
-- statement:
--   The P2 M Ground Theory Heights  Heights Add Block Bridge fun Hom chart Coord 989f89da8026 construction uses the P2 M Ground Theory Heights  Heights Add Block Bridge fun Hom chart Coord 989f89da8026 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/PAddHeightsridge.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/PAddHeightsridge.lean#L87-L90

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_36.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PAddHeightsridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial ReciprocityTheory.ChartRestriction.G
noncomputable section
open GroundTheory.Heights₂.Heights.AddBlockBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {Ω : Type} [Field Ω]
set_option linter.unusedSectionVars false
variable (P : ArithVariety n) (y : Coord n → Ω) (hP : P.ideal = Geo.mCoordIdeal (ι := blockIdx n) y)

theorem P2M_GroundTheory_Heights__Heights_AddBlockBridge_funHom_chartCoord_989f89da8026 (c : (k : ι) → Fin (n k + 1)) (v : Coord n) :
    funHom P y hP (P.chartCoord c v) = constMap ι (y v / y ⟨v.1, c v.1⟩) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AddBlockBridge».«funHom_chartCoord» := P2M_GroundTheory_Heights__Heights_AddBlockBridge_funHom_chartCoord_989f89da8026
