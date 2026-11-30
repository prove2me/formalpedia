-- Prove2me | Theorems.hex_35.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_mCoordIdeal_iff_1c5e13ad9b82
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_mCoordIdeal_iff_1c5e13ad9b82
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:10:18.363803+00:00
-- url     : https://prove2.me/theorems/35bbd2c4-94fb-52af-9614-36ce0fe9142b
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Surjective mem m Coord Ideal iff 1c5e13ad9b82: P2 M Ground Theory Heights  Heights Vertical Point Surjective mem m Coord Ideal iff 1c5e13ad9b82
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Surjective mem m Coord Ideal iff 1c5e13ad9b82 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Surjective mem m Coord Ideal iff 1c5e13ad9b82 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L52-L57

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointSurjective
variable {T : Type} [Fintype T]
variable {K' : Type} [Field K']

theorem P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_mCoordIdeal_iff_1c5e13ad9b82 {Ω : Type} [Field Ω] (y : (Σ _ : Unit, T) → Ω)
    {g : MRing (fun _ : Unit => T)} {d : ℕ} (hg : IsMultiHomog g (fun _ => d)) :
    g ∈ mCoordIdeal y ↔ aeval y g = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointSurjective».«mem_mCoordIdeal_iff» := P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_mCoordIdeal_iff_1c5e13ad9b82
