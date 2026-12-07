-- Prove2me | Theorems.hex_11.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_image_idealLattice_spanSingleton_mul_ebf3c0c1c893
-- name    : P2M_GroundTheory_Heights__Heights_ChowlaSelberg_image_idealLattice_spanSingleton_mul_ebf3c0c1c893
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:03:30.33066+00:00
-- url     : https://prove2.me/theorems/11ff30a8-ce9b-5299-99cc-644e08d13ce8
-- title:
--   P2 M Ground Theory Heights  Heights Chowla Selberg image ideal Lattice span Singleton mul ebf3c0c1c893: P2 M Ground Theory Heights  Heights Chowla Selberg image ideal Lattice span Singleton mul ebf3c0
-- statement:
--   The P2 M Ground Theory Heights  Heights Chowla Selberg image ideal Lattice span Singleton mul ebf3c0c1c893 construction uses the P2 M Ground Theory Heights  Heights Chowla Selberg image ideal Lattice span Singleton mul ebf3c0c1c893 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/PWUnitOffPrime.lean#L31-L40

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWUnitOffPrime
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
open NumberField NumberField.InfinitePlace Module GroundTheory.Global GroundTheory.Global.Elliptic FractionalIdeal
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
variable (σ : K →+* ℂ)

theorem P2M_GroundTheory_Heights__Heights_ChowlaSelberg_image_idealLattice_spanSingleton_mul_ebf3c0c1c893 (c : ℂ) (b : K) (M : Ideal (𝓞 K)) :
    (c * ·) '' (idealLattice σ (spanSingleton (𝓞 K)⁰ b * (M : FractionalIdeal (𝓞 K)⁰ K)) : Set ℂ) =
      (fun x : 𝓞 K ↦ c * σ (b * algebraMap (𝓞 K) K x)) '' (M : Set (𝓞 K)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChowlaSelberg».«image_idealLattice_spanSingleton_mul» := P2M_GroundTheory_Heights__Heights_ChowlaSelberg_image_idealLattice_spanSingleton_mul_ebf3c0c1c893
