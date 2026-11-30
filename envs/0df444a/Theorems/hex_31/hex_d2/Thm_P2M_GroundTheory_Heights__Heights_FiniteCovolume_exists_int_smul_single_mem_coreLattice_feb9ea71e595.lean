-- Prove2me | Theorems.hex_31.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_single_mem_coreLattice_feb9ea71e595
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_single_mem_coreLattice_feb9ea71e595
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:21:52.781599+00:00
-- url     : https://prove2.me/theorems/31d20bff-4731-53ea-9b80-8448c565f178
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume exists int smul single mem core Lattice feb9ea71e595: P2 M Ground Theory Heights  Heights Finite Covolume exists int smul single mem core Lattice fe
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume exists int smul single mem core Lattice feb9ea71e595 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume exists int smul single mem core Lattice feb9ea71e595 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L190-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/IsIntegralVecCoordsOfMemAdelicLatticeOne.lean#L190-L209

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

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_single_mem_coreLattice_feb9ea71e595 (g : unitaryPoints K E H (FinAdele K)) (i : ι) :
    ∃ n : ℤ, n ≠ 0 ∧ (n : K) • (Pi.single i (1 : K ⊗[K] E) : ι → K ⊗[K] E) ∈ coreLattice b H g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«exists_int_smul_single_mem_coreLattice» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_single_mem_coreLattice_feb9ea71e595
