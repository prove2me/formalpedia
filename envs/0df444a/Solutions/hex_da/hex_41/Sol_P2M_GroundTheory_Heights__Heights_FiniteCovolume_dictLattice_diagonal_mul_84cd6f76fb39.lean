-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_dictLattice_diagonal_mul_84cd6f76fb39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:36:39.573871+00:00
-- url     : https://prove2.me/submissions/d640a401-06ed-4452-8a7c-df6c44044ac4

import Mathlib
import Definitions.hex_92.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicLattices
import Definitions.hex_30.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsIntegralVecCoordsOfMemAdelicLatticeOne
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
import Theorems.hex_60.hex_32.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mulVec_coordEquiv_a4da30dc8f90
import Theorems.hex_6a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_adeleSplit_snd_hermitianDiagonal_5b6c90a2d714
import Theorems.hex_29.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_dictLattice_18fd8706f9f4
import Theorems.hex_51.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_smul_addSubgroup_iff_08ccf447be52
import Theorems.hex_8b.hex_80.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mulVec_mem_coreLattice_iff_f2d402261ab1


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
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ F E) (h : HermitianForm F E W)
  (v : Basis ι E W)
variable {b h v}
variable [IsTotallyReal F] [IsTotallyComplex E]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
theorem _root_.solution (d : ℤ) (γ : h.unitaryGroup)
    (g : unitaryPoints F E (gram h.toSesq v) (FinAdele F)) :
    dictLattice b h v d ((adeleSplit h v (hermitianDiagonal h v γ)).2 * g) = γ • dictLattice b h v d g := by
  ext x
  rw [mem_smul_addSubgroup_iff, mem_dictLattice, mem_dictLattice, adeleSplit_snd_hermitianDiagonal,
    ← mulVec_mem_coreLattice_iff b ((unitaryPointsRationalEquivHermitian F E h v).symm γ) g,
    mulVec_coordEquiv]
  have : ((γ : W ≃ₗ[E] W) ((d : E)⁻¹ • (γ⁻¹ • x))) = (d : E)⁻¹ • x := by
    rw [map_smul]
    congr 1
    show (γ : W ≃ₗ[E] W) (((γ⁻¹ : h.unitaryGroup) : W ≃ₗ[E] W) x) = x
    rw [Subgroup.coe_inv]
    exact LinearEquiv.apply_symm_apply _ x
  rw [this]
end GroundTheory.Heights₂.Heights.FiniteCovolume
