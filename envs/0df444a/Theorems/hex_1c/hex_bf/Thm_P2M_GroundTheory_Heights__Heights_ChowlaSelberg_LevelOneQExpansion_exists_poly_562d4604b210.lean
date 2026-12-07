-- Prove2me | Theorems.hex_1c.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_poly_562d4604b210
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_poly_562d4604b210
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:34.403288+00:00
-- url     : https://prove2.me/theorems/1cbf2344-5245-5d28-938e-fae04c9d8d04
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion exists poly 562d4604b210: P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion exists poly 562d4604b210
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion exists poly 562d4604b210 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg Level One QExpansion exists poly 562d4604b210 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PLevelOneQExpansion.lean#L158-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PLevelOneQExpansion.lean#L158-L232

import Mathlib
import Definitions.hex_fd.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_LevelOneQExpansion
import Definitions.hex_20.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_JQExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
open scoped Real MatrixGroups Manifold
local notation "𝕢" => Function.Periodic.qParam
noncomputable section
open GroundTheory.Heights₂.Heights.ChowlaSelberg.LevelOneQExpansion

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_poly_562d4604b210 (hJ : JQExpansion.Statement) (N : ℕ) :
    ∀ f : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f → (∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ) →
    ∀ (a : PowerSeries ℤ) (B : ℝ),
      (∀ τ : ℍ, B < τ.im → HasSum (term a (𝕢 1 τ)) (𝕢 1 (τ : ℂ) ^ N * f τ)) →
      ∃ Q : ℤ[X], ∀ τ : ℍ, f τ = aeval (modularJ τ) Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«LevelOneQExpansion».«exists_poly» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_LevelOneQExpansion_exists_poly_562d4604b210
