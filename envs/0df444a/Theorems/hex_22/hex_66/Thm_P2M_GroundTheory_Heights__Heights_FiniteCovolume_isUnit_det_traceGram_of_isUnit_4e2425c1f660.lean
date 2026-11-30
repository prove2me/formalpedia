-- Prove2me | Theorems.hex_22.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isUnit_det_traceGram_of_isUnit_4e2425c1f660
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_isUnit_det_traceGram_of_isUnit_4e2425c1f660
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:22:10.878441+00:00
-- url     : https://prove2.me/theorems/2266934e-5fbb-51f6-9660-51d7a2ad1433
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume is Unit det trace Gram of is Unit 4e2425c1f660: P2 M Ground Theory Heights  Heights Finite Covolume is Unit det trace Gram of is Unit 4e2425c1f660
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume is Unit det trace Gram of is Unit 4e2425c1f660 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume is Unit det trace Gram of is Unit 4e2425c1f660 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L61-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L61-L112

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_isUnit_det_traceGram_of_isUnit_4e2425c1f660 (hH : IsUnit H.det) : IsUnit (traceGram H b).det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«isUnit_det_traceGram_of_isUnit» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_isUnit_det_traceGram_of_isUnit_4e2425c1f660
