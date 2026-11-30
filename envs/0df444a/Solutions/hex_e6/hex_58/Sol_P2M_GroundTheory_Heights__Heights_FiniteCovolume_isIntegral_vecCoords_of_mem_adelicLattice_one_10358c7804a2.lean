-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_isIntegral_vecCoords_of_mem_adelicLattice_one_10358c7804a2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:13:31.696684+00:00
-- url     : https://prove2.me/submissions/b261e6a5-169a-4ab3-93a7-0eb9db3bde87

import Mathlib
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Theorems.hex_7f.hex_d7.Thm_GroundTheory_Automorphic_isIntegral_of_algebraMap_mem
import Theorems.hex_5d.hex_97.Thm_GroundTheory_Automorphic_mem_adelicLattice
import Theorems.hex_b8.hex_12.Thm_GroundTheory_Automorphic_vecCoords_toFinAdele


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
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution {x : ι → K ⊗[K] E}
    (hx : x ∈ adelicLattice b H 1) (a : ι × κ) : IsIntegral ℤ (vecCoords K b x a) := by
  rw [mem_adelicLattice, inv_one, show unitaryMat (1 : unitaryPoints K E H (FinAdele K)) = 1 from rfl,
    one_mulVec, mem_stdLattice_iff] at hx
  have := hx a
  rw [vecCoords_toFinAdele] at this
  exact isIntegral_of_algebraMap_mem this
end GroundTheory.Heights₂.Heights.FiniteCovolume
