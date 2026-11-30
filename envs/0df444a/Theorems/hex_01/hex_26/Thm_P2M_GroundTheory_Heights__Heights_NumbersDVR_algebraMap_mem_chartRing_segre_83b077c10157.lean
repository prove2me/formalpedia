-- Prove2me | Theorems.hex_01.hex_26.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_algebraMap_mem_chartRing_segre_83b077c10157
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_algebraMap_mem_chartRing_segre_83b077c10157
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:52:55.390726+00:00
-- url     : https://prove2.me/theorems/0126f6ea-fa63-46f8-8684-55f6b021f678
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR algebra Map mem chart Ring segre 83b077c10157: P2 M Ground Theory Heights  Heights Numbers DVR algebra Map mem chart Ring segre 83b077c10157
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR algebra Map mem chart Ring segre 83b077c10157 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR algebra Map mem chart Ring segre 83b077c10157 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagClosureBirational.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagClosureBirational.lean#L21-L34

import Mathlib
import Definitions.hex_f0.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagClosureBirational
import Definitions.hex_d1.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagClosureBirational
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {K : Type*} [Fintype K] {ι : K → Type*} {Ω : Type*} [Field Ω]
  {O : Type*} [CommRing O] [Algebra O Ω] {Φ : Type*} [Field Φ] [Algebra Ω Φ] [Algebra O Φ]
  [IsScalarTower O Ω Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_algebraMap_mem_chartRing_segre_83b077c10157 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) {z : Ω}
    (hz : z ∈ chartRing O (segreVec y) c) :
    algebraMap Ω Φ z ∈ chartRing O (segreVec (fun p => algebraMap Ω Φ (y p))) c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«algebraMap_mem_chartRing_segre» := P2M_GroundTheory_Heights__Heights_NumbersDVR_algebraMap_mem_chartRing_segre_83b077c10157
