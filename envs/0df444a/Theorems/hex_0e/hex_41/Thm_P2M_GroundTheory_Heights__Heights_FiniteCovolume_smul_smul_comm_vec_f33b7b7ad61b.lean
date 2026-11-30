-- Prove2me | Theorems.hex_0e.hex_41.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_smul_comm_vec_f33b7b7ad61b
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_smul_comm_vec_f33b7b7ad61b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:21:53.85581+00:00
-- url     : https://prove2.me/theorems/0e419716-ad81-5446-9cf8-85eeb7520678
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume smul smul comm vec f33b7b7ad61b: P2 M Ground Theory Heights  Heights Finite Covolume smul smul comm vec f33b7b7ad61b
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume smul smul comm vec f33b7b7ad61b construction uses the P2 M Ground Theory Heights  Heights Finite Covolume smul smul comm vec f33b7b7ad61b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L50-L53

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
variable (H : Matrix ι ι E)
variable {H}

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_smul_comm_vec_f33b7b7ad61b (z : K ⊗[K] E) (c : K) (y : ι → K ⊗[K] E) :
    z • (c • y) = c • (z • y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«smul_smul_comm_vec» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_smul_comm_vec_f33b7b7ad61b
