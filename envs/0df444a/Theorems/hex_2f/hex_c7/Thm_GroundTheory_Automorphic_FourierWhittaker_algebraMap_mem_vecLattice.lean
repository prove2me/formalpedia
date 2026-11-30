-- Prove2me | Theorems.hex_2f.hex_c7.Thm_GroundTheory_Automorphic_FourierWhittaker_algebraMap_mem_vecLattice
-- name    : GroundTheory.Automorphic.FourierWhittaker.algebraMap_mem_vecLattice
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:00:54.500391+00:00
-- url     : https://prove2.me/theorems/2fc78249-3bba-5b88-b43e-94ce94e9f40c
-- title:
--   Fourier Whittaker: algebra Map mem vec Lattice
-- statement:
--   The Fourier Whittaker construction uses the algebra Map mem vec Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainImageOfMapVecLattice.lean#L30-L32

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_60.hex_cd.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainImageOfMapVecLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Fintype ι]
variable {K ι}

theorem GroundTheory.Automorphic.FourierWhittaker.algebraMap_mem_vecLattice (ξ : ι → K) :
    (fun i => algebraMap K 𝔸[K] (ξ i)) ∈ vecLattice K ι := by sorry
