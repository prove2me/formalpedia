-- Prove2me | Theorems.hex_48.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_ne_d92e68e3609b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_ne_d92e68e3609b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:41:06.390168+00:00
-- url     : https://prove2.me/theorems/48909419-8e60-54d9-a5b9-eaefcd5c9546
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart line Lift ne d92e68e3609b: P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart line Lift ne d92e68e3609b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart line Lift ne d92e68e3609b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line Chart line Lift ne d92e68e3609b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ProjLineLaplace.lean#L61-L63

import Mathlib
import Definitions.hex_22.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineChart
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsLaplacianLogGrowth
import Definitions.hex_dd.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ProjLineLaplace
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology InnerProductSpace Laplacian MeasureTheory
open GroundTheory.Heights₂.Heights.LowerBoundFree.LineChart

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_ne_d92e68e3609b {L : (Fin (1 + 1) → ℂ) ≃ₗ[ℂ] (((k : Unit) → PBlk 2 k) → ℂ)} {v : Fin (1 + 1) → ℂ}
    (hv : v ≠ 0) : ∃ i, lineLift (L v) ⟨(), i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«LineChart».«lineLift_ne» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_LineChart_lineLift_ne_d92e68e3609b
