-- Prove2me | Theorems.hex_1a.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointInjective_isMultiHomogIdeal_of_mem_divSupp_55d5178d11fc
-- name    : P2M_GroundTheory_Heights__Heights_VerticalPointInjective_isMultiHomogIdeal_of_mem_divSupp_55d5178d11fc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:54:40.605917+00:00
-- url     : https://prove2.me/theorems/1a9c348f-6aa6-5a6c-8db1-e1b1b6cf1858
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Point Injective is Multi Homog Ideal of mem div Supp 55d5178d11fc: P2 M Ground Theory Heights  Heights Vertical Point Injective is Multi Homog Ideal of mem
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Point Injective is Multi Homog Ideal of mem div Supp 55d5178d11fc construction uses the P2 M Ground Theory Heights  Heights Vertical Point Injective is Multi Homog Ideal of mem div Supp 55d5178d11fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointInj.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PVertPointInj.lean#L19-L28

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_a0.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointInj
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
open GroundTheory.Heights₂.Heights.VerticalPointInjective

theorem P2M_GroundTheory_Heights__Heights_VerticalPointInjective_isMultiHomogIdeal_of_mem_divSupp_55d5178d11fc {T : Type} [Fintype T] {K' : Type} [Field K']
    (y : (Σ _ : Unit, T) → K') (s : MRing (fun _ : Unit => T)) (hA : IsArithVar (mCoordIdeal y) 1)
    (hs : IsMultiHomog s (fun _ => 1)) {W : Ideal (MRing (fun _ : Unit => T))}
    (hW : W ∈ divSupp (mCoordIdeal y) s) : IsMultiHomogIdeal W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«VerticalPointInjective».«isMultiHomogIdeal_of_mem_divSupp» := P2M_GroundTheory_Heights__Heights_VerticalPointInjective_isMultiHomogIdeal_of_mem_divSupp_55d5178d11fc
