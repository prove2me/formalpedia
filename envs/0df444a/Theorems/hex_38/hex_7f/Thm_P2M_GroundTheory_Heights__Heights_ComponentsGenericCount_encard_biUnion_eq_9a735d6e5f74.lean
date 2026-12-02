-- Prove2me | Theorems.hex_38.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_encard_biUnion_eq_9a735d6e5f74
-- name    : P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_encard_biUnion_eq_9a735d6e5f74
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:37.218157+00:00
-- url     : https://prove2.me/theorems/387f446f-2c65-57c8-a89b-10bb15136eff
-- title:
--   P2 M Ground Theory Heights  Heights Components Generic Count encard bi Union eq 9a735d6e5f74: P2 M Ground Theory Heights  Heights Components Generic Count encard bi Union eq 9a735d6e5f74
-- statement:
--   The P2 M Ground Theory Heights  Heights Components Generic Count encard bi Union eq 9a735d6e5f74 construction uses the P2 M Ground Theory Heights  Heights Components Generic Count encard bi Union eq 9a735d6e5f74 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PComponentsPairPoly.lean#L40-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PComponentsPairPoly.lean#L40-L53

import Mathlib
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_e8.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PComponentsPairPoly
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Matrix ComplexSets
open GroundTheory.Heights₂.Heights.ComponentsGenericCount

theorem P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_encard_biUnion_eq_9a735d6e5f74 {ι α : Type*} (F : Finset ι) (S : ι → Set α)
    (h : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (S i) (S j)) :
    (⋃ i ∈ F, S i).encard = ∑ i ∈ F, (S i).encard := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComponentsGenericCount».«encard_biUnion_eq» := P2M_GroundTheory_Heights__Heights_ComponentsGenericCount_encard_biUnion_eq_9a735d6e5f74
