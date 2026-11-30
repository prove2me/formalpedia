-- Prove2me | Theorems.hex_30.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_segre_ratio_mem_fnField_6f06d9cd0dd0
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_segre_ratio_mem_fnField_6f06d9cd0dd0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:52:41.669492+00:00
-- url     : https://prove2.me/theorems/304f2c31-d6cb-442e-ae04-85679b3600d6
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Birational Join segre ratio mem fn Field 6f06d9cd0dd0: P2 M Ground Theory Heights  Heights Numbers DVR Birational Join segre ratio mem fn Field 6f06d9cd
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Birational Join segre ratio mem fn Field 6f06d9cd0dd0 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Birational Join segre ratio mem fn Field 6f06d9cd0dd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinBirationalJoin.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinBirationalJoin.lean#L19-L25

import Mathlib
import Definitions.hex_7a.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitLine
import Definitions.hex_69.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinBirationalJoin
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (chartRing)
open IndefiniteRowSideFullHecke.NumbersDVR.Bundles (joinCoord fnField)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] {ι : K → Type} {K₂ : Type} [Fintype K₂] {ι₂ : K₂ → Type}
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_segre_ratio_mem_fnField_6f06d9cd0dd0 (y : (Σ k, ι k) → Ω) (w : (Σ k, ι₂ k) → Ω)
    (c₁ c₂ : ∀ k, ι₂ k) : segreVec w c₁ / segreVec w c₂ ∈ fnField O (joinCoord y w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BirationalJoin».«segre_ratio_mem_fnField» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_segre_ratio_mem_fnField_6f06d9cd0dd0
