-- Prove2me | Theorems.hex_29.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_isOpen_blocks_5f2117e194e0
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_isOpen_blocks_5f2117e194e0
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:39:56.028304+00:00
-- url     : https://prove2.me/theorems/298d7012-c12d-4fcd-96fe-6fabd9e2942d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth is Open blocks 5f2117e194e0: P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth is Open blocks 5f2117e194e0
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth is Open blocks 5f2117e194e0 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Mu Reg Smooth is Open blocks 5f2117e194e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuRegSmooth.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuRegSmooth.lean#L57-L62

import Mathlib
import Definitions.hex_2d.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuRegSmooth
import Definitions.hex_1d.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorPos
import Definitions.hex_24.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHermExtend
import Definitions.hex_88.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsProjSmoothAlong
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_29.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTopNPoly
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuRegSmooth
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Metric Set
open GroundTheory.Heights₂.Heights.LowerBoundFree.MuRegSmooth
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_isOpen_blocks_5f2117e194e0 : IsOpen {z : (Σ k, ι k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«MuRegSmooth».«isOpen_blocks» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_MuRegSmooth_isOpen_blocks_5f2117e194e0
