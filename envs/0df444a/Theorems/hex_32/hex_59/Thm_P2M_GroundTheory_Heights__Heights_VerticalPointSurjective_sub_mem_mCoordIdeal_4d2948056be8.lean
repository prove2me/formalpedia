-- Prove2me | Theorems.hex_32.hex_59.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_sub_mem_mCoordIdeal_4d2948056be8
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_sub_mem_mCoordIdeal_4d2948056be8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:36:44.17171+00:00
-- url     : https://prove2.me/theorems/32595ad2-5dd7-59a4-af33-915531ea198e
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Surjective sub mem m Coord Ideal 4d2948056be8: P2 M Ground Theory Heights  Heights Vertical Point Surjective sub mem m Coord Ideal 4d2948056be8
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Surjective sub mem m Coord Ideal 4d2948056be8 construction uses the P2 M Ground Theory Heights  Heights Vertical Point Surjective sub mem m Coord Ideal 4d2948056be8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointSurj.lean#L59-L62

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

theorem P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_sub_mem_mCoordIdeal_4d2948056be8 {Ω : Type} [Field Ω] (y : (Σ _ : Unit, T) → Ω)
    {f g : MRing (fun _ : Unit => T)} {d : ℕ} (hf : IsMultiHomog f (fun _ => d))
    (hg : IsMultiHomog g (fun _ => d)) (h : aeval y f = aeval y g) : f - g ∈ mCoordIdeal y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointSurjective».«sub_mem_mCoordIdeal» := P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_sub_mem_mCoordIdeal_4d2948056be8
