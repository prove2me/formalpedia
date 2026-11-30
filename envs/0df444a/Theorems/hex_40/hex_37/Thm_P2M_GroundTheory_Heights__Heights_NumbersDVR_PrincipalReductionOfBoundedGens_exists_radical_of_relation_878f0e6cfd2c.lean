-- Prove2me | Theorems.hex_40.hex_37.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_exists_radical_of_relation_878f0e6cfd2c
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_exists_radical_of_relation_878f0e6cfd2c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:17:20.129241+00:00
-- url     : https://prove2.me/theorems/40375c8d-3eb0-51fe-8969-614745c6af8f
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens exists radical of relation 878f0e6cfd2c: P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Boun
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens exists radical of relation 878f0e6cfd2c construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Principal Reduction Of Bounded Gens exists radical of relation 878f0e6cfd2c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean#L57-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPrincipalReductionOfBoundedGens.lean#L57-L91

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {S : Type*} [CommRing S]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_exists_radical_of_relation_878f0e6cfd2c (y z : S) : ∀ (D α : ℕ) (c : ℕ → S), (∀ i, IsUnit (c i) ∨ c i = 0) →
    (∃ i ≤ D, IsUnit (c i)) →
    y ^ α * ∑ i ∈ Finset.range (D + 1), c i * y ^ i * z ^ (D - i) = 0 →
    ∃ D' s : ℕ, D' + s = D ∧
      y ∈ (Ideal.span {y ^ (D' + 1) +
        z * ∑ i ∈ Finset.range (D' + 1), c (i + s) * y ^ i * z ^ (D' - i)}).radical ∧
      z ∈ (Ideal.span {y ^ (D' + 1) +
        z * ∑ i ∈ Finset.range (D' + 1), c (i + s) * y ^ i * z ^ (D' - i)}).radical := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«PrincipalReductionOfBoundedGens».«exists_radical_of_relation» := P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_exists_radical_of_relation_878f0e6cfd2c
