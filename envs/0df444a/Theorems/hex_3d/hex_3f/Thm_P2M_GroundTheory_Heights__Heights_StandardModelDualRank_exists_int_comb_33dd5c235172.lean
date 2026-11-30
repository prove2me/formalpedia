-- Prove2me | Theorems.hex_3d.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_StandardModelDualRank_exists_int_comb_33dd5c235172
-- name    : P2M_GroundTheory_Heights__Heights_StandardModelDualRank_exists_int_comb_33dd5c235172
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T04:39:05.98281+00:00
-- url     : https://prove2.me/theorems/3d3fa56d-4256-463a-8850-20162580e7db
-- title:
--   P2 M Ground Theory Heights  Heights Standard Model Dual Rank exists int comb 33dd5c235172: P2 M Ground Theory Heights  Heights Standard Model Dual Rank exists int comb 33dd5c235172
-- statement:
--   The P2 M Ground Theory Heights  Heights Standard Model Dual Rank exists int comb 33dd5c235172 construction uses the P2 M Ground Theory Heights  Heights Standard Model Dual Rank exists int comb 33dd5c235172 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StandardModelDualRank.lean#L153-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/StandardModelDualRank.lean#L153-L166

import Mathlib
import Definitions.hex_24.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_DualStdModelField
import Definitions.hex_d0.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualArithVar
import Definitions.hex_b4.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StandardModelDualRank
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField DualArithmeticVariety
noncomputable section
open GroundTheory.Heights₂.Heights.StandardModelDualRank
variable {K : Type} [Field K] {i : ℕ}
variable [NumberField K]
variable {T : Type}

theorem P2M_GroundTheory_Heights__Heights_StandardModelDualRank_exists_int_comb_33dd5c235172 [Fintype T] (b : Module.Basis T ℤ (dualLattice (HermLattice.standard K i))) (c : T) (a : K) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ n : T → ℤ, ∑ t, (n t : dualStdModelField K i) * w b t = (N : _) * embK K i a * w b c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StandardModelDualRank».«exists_int_comb» := P2M_GroundTheory_Heights__Heights_StandardModelDualRank_exists_int_comb_33dd5c235172
