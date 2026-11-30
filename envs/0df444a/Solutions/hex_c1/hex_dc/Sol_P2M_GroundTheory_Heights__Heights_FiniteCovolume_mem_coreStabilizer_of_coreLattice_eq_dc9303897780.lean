-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_coreStabilizer_of_coreLattice_eq_dc9303897780
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:28.817569+00:00
-- url     : https://prove2.me/submissions/a8ece5ab-6304-4cff-8af2-b3b3c0266295

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
import Theorems.hex_41.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_closure_image_coreLattice_b18987363aa7
import Theorems.hex_10.hex_ac.Thm_GroundTheory_Automorphic_unitaryMat_inv_mul
import Theorems.hex_c9.hex_bd.Thm_GroundTheory_Automorphic_unitaryMat_mul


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
    (h : coreLattice b H g = coreLattice b H g') : g⁻¹ * g' ∈ coreStabilizer b H := by
  have hT : transCore b H g = transCore b H g' := by
    rw [← closure_image_coreLattice, ← closure_image_coreLattice, h]
  intro u hu
  constructor
  · have : unitaryMat g' *ᵥ u ∈ transCore b H g' := by
      show unitaryMat g'⁻¹ *ᵥ (unitaryMat g' *ᵥ u) ∈ integralCore ι b
      rw [mulVec_mulVec, unitaryMat_inv_mul, one_mulVec]
      exact hu
    rw [← hT] at this
    change unitaryMat g⁻¹ *ᵥ (unitaryMat g' *ᵥ u) ∈ integralCore ι b at this
    rw [mulVec_mulVec] at this
    rw [unitaryMat_mul]
    exact this
  · have : unitaryMat g *ᵥ u ∈ transCore b H g := by
      show unitaryMat g⁻¹ *ᵥ (unitaryMat g *ᵥ u) ∈ integralCore ι b
      rw [mulVec_mulVec, unitaryMat_inv_mul, one_mulVec]
      exact hu
    rw [hT] at this
    change unitaryMat g'⁻¹ *ᵥ (unitaryMat g *ᵥ u) ∈ integralCore ι b at this
    rw [mulVec_mulVec] at this
    rw [_root_.mul_inv_rev, inv_inv, unitaryMat_mul]
    exact this
end GroundTheory.Heights₂.Heights.FiniteCovolume
