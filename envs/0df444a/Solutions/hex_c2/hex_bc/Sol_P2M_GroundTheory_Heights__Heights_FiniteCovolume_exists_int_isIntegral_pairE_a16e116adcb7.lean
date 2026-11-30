-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_isIntegral_pairE_a16e116adcb7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:22.373462+00:00
-- url     : https://prove2.me/submissions/fcbc4343-73ef-45e6-8379-34f4985e8d69

import Mathlib
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Theorems.hex_18.hex_97.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_hermTrace_eq_trace_pairE_ed2cae33633c
import Theorems.hex_8e.hex_57.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_pairE_smul_right_4301d9a52642
import Theorems.hex_02.hex_b3.Thm_GroundTheory_Automorphic_exists_int_isIntegral_hermTrace
import Theorems.hex_a3.hex_ed.Thm_GroundTheory_Automorphic_exists_int_isIntegral_of_trace
import Theorems.hex_6d.hex_58.Thm_GroundTheory_Automorphic_exists_int_trace_eq
import Theorems.hex_00.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_coreLattice_le_adelicLattice_089edc1e85a9
import Theorems.hex_7d.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_smul_mem_coreLattice_a3aca2a7fb8b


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
theorem _root_.solution : ∃ d : ℤ, d ≠ 0 ∧
    ∀ (g : unitaryPoints K E H (FinAdele K)) (x y : ι → K ⊗[K] E), x ∈ coreLattice b H g →
      y ∈ coreLattice b H g → IsIntegral ℤ ((d : E) * pairE H x y) := by
  obtain ⟨d₁, hd₁0, hd₁⟩ := exists_int_isIntegral_hermTrace b H
  obtain ⟨D, hD0, hD⟩ := exists_int_isIntegral_of_trace (K := E)
  refine ⟨D * d₁, mul_ne_zero hD0 hd₁0, fun g x y hx hy => ?_⟩
  have key : ∀ s, ∃ n : ℤ, Algebra.trace ℚ E (((d₁ : E) * pairE H x y) * integralBasis E s) = n := by
    intro s
    have hy' := smul_mem_coreLattice b hy (RingOfIntegers.basis E s)
    have h1 := hd₁ g x _ (coreLattice_le_adelicLattice b g hx) (coreLattice_le_adelicLattice b g hy')
    rw [hermTrace_eq_trace_pairE, pairE_smul_right] at h1
    obtain ⟨n, hn⟩ := exists_int_trace_eq h1
    refine ⟨n, ?_⟩
    rw [← hn, ← Algebra.trace_trace (S := K), integralBasis_apply, ← RingOfIntegers.coe_eq_algebraMap]
    congr 1
    rw [show (d₁ : E) = algebraMap K E (d₁ : K) by rw [map_intCast], mul_assoc, ← Algebra.smul_def,
      LinearMap.map_smul, smul_eq_mul, mul_comm (pairE H x y)]
  have := hD _ key
  rw [show ((D * d₁ : ℤ) : E) * pairE H x y = (D : E) * ((d₁ : E) * pairE H x y) by push_cast; ring]
  exact this
end GroundTheory.Heights₂.Heights.FiniteCovolume
