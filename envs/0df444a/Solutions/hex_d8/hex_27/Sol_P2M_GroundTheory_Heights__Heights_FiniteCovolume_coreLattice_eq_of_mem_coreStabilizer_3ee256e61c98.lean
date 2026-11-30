-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_coreLattice_eq_of_mem_coreStabilizer_3ee256e61c98
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:07:58.564863+00:00
-- url     : https://prove2.me/submissions/69a38ec8-246d-4f8b-a3c6-678d98e7d565

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Theorems.hex_80.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreLattice_64e605e7cd30
import Theorems.hex_c9.hex_bd.Thm_GroundTheory_Automorphic_unitaryMat_mul
import Theorems.hex_00.hex_9f.Thm_GroundTheory_Automorphic_unitaryMat_mul_inv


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
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)
variable (H : Matrix ι ι E)
variable {H}
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution {g g' : unitaryPoints K E H (FinAdele K)}
    (h : g⁻¹ * g' ∈ coreStabilizer b H) : coreLattice b H g = coreLattice b H g' := by
  obtain ⟨k, hk, rfl⟩ : ∃ k ∈ coreStabilizer b H, g' = g * k := ⟨g⁻¹ * g', h, by group⟩
  ext x
  rw [mem_coreLattice, mem_coreLattice, _root_.mul_inv_rev, unitaryMat_mul, ← mulVec_mulVec]
  constructor
  · intro hx
    exact (hk _ hx).2
  · intro hx
    have := (hk _ hx).1
    rwa [mulVec_mulVec, unitaryMat_mul_inv, one_mulVec] at this
end GroundTheory.Heights₂.Heights.FiniteCovolume
