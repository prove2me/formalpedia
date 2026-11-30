-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_mem_coreLattice_of_dual_16918a64ba62
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:24.921827+00:00
-- url     : https://prove2.me/submissions/883db25d-fbc0-4f72-9879-833ea6b62ba6

import Mathlib
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Theorems.hex_18.hex_97.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_hermTrace_eq_trace_pairE_ed2cae33633c
import Theorems.hex_7a.hex_63.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_smul_left_de3d885d1b1e
import Theorems.hex_0e.hex_41.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_smul_comm_vec_f33b7b7ad61b
import Theorems.hex_22.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isUnit_det_traceGram_of_isUnit_4e2425c1f660
import Theorems.hex_be.hex_2d.Thm_GroundTheory_Automorphic_exists_int_smul_mem_of_forall_isIntegral
import Theorems.hex_fa.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_mem_coreLattice_6108b9feed69
import Theorems.hex_18.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreLattice_iff_7b411d71168d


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
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution {H : Matrix ι ι E} (hH : IsUnit H.det) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ (g : unitaryPoints K E H (FinAdele K)) (y : ι → K ⊗[K] E),
      (∀ x ∈ coreLattice b H g, IsIntegral ℤ (pairE H y x)) → (m : K) • y ∈ coreLattice b H g := by
  obtain ⟨N, hN0, hN⟩ := exists_int_smul_mem_coreLattice b H
  obtain ⟨m, hm0, hm⟩ := exists_int_smul_mem_of_forall_isIntegral b H
    (isUnit_det_traceGram_of_isUnit b hH) (N : K) (by exact_mod_cast hN0)
  refine ⟨m, hm0, fun g y hy => ?_⟩
  rw [mem_coreLattice_iff]
  intro β
  have hyβ : ∀ x ∈ adelicLattice b H g,
      IsIntegral ℤ ((N : K) * hermTrace K H K (((1 : K) ⊗ₜ[K] (β : E)) • y) x) := by
    intro x hx
    rw [← hermTrace_smul_right, hermTrace_eq_trace_pairE, pairE_smul_left]
    refine Algebra.isIntegral_trace ((map_isIntegral_int (conj K E) β.2).mul (hy _ (hN g x hx)))
  have h2 := hm g _ hyβ
  rwa [← smul_smul_comm_vec] at h2
end GroundTheory.Heights₂.Heights.FiniteCovolume
