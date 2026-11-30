-- Prove2me | Theorems.hex_2a.hex_91.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_isIntegral_coords_b551ce6d05d2
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_isIntegral_coords_b551ce6d05d2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:21:52.803999+00:00
-- url     : https://prove2.me/theorems/2a9179cc-bf3d-5108-852e-07532c2f266d
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume exists int is Integral coords b551ce6d05d2: P2 M Ground Theory Heights  Heights Finite Covolume exists int is Integral coords b551ce6d05d2
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume exists int is Integral coords b551ce6d05d2 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume exists int is Integral coords b551ce6d05d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L172-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L172-L188

import Mathlib
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
variable {H : Matrix ι ι E}

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_isIntegral_coords_b551ce6d05d2 (hH : IsUnit H.det) (g : unitaryPoints K E H (FinAdele K)) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ y ∈ adelicLattice b H g, ∀ a, IsIntegral ℤ ((m : K) * vecCoords K b y a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«exists_int_isIntegral_coords» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_isIntegral_coords_b551ce6d05d2
