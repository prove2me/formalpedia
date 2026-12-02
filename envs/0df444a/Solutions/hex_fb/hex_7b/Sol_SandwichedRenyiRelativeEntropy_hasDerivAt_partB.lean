-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.hasDerivAt_partB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:45:14.868832+00:00
-- url     : https://prove2.me/submissions/1eb42c08-dba4-41ff-8801-2a6cd4d6591e

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Theorems.hex_12.hex_67.Thm_CFC_hasDerivAt_rpow_exponent_comp
import Theorems.hex_4f.hex_db.Thm_GeneralizedPerspectiveFunction_isStrictlyPositive_of_pdSet
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_17.hex_9d.Thm_QuantumState_hasDerivAt_reTrace_mul_left
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
namespace SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
section Umegaki
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ] in
private lemma alphaOne_trace_neg (A : B ℋ) :
    Tr ((-A : B ℋ) : L ℋ) = -Tr (A : L ℋ) := by
  change traceCLM (-A) = -traceCLM A
  exact map_neg traceCLM A
end Umegaki
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ρ σ : B ℋ} (hσ : σ ∈ pdSet (ℋ := ℋ)) :
    HasDerivAt (fun α =>
      (Tr ((ρ * CFC.rpow σ ((1 - α) / α) : B ℋ) : L ℋ)).re)
      (-(Tr ((ρ * CFC.log σ : B ℋ) : L ℋ)).re) 1 := by
  have hσsp : IsStrictlyPositive σ := GeneralizedPerspectiveFunction.isStrictlyPositive_of_pdSet hσ
  have hσnn : (0 : B ℋ) ≤ σ := hσsp.nonneg
  have ht : HasDerivAt (fun α : ℝ => (1 - α) / α) (-1) 1 := by
    have hu : HasDerivAt (fun α : ℝ => 1 - α) (-1) 1 := by
      refine ((hasDerivAt_id (1 : ℝ)).const_sub 1).congr_deriv ?_
      norm_num
    have hv : HasDerivAt (fun α : ℝ => α) (1) 1 := hasDerivAt_id 1
    exact (hu.div hv (by norm_num)).congr_deriv (by norm_num)
  have hchain := CFC.hasDerivAt_rpow_exponent_comp hσsp ht
  have htr := hasDerivAt_reTrace_mul_left ρ hchain
  convert htr using 1
  have h0 : ((1 : ℝ) - 1) / 1 = 0 := by norm_num
  rw [h0, show CFC.rpow σ 0 = 1 from CFC.rpow_zero σ hσnn, one_mul]
  rw [show ((-1 : ℝ) • CFC.log σ) = -(CFC.log σ) from by simp]
  rw [mul_neg]
  change -(Tr ((ρ * CFC.log σ : B ℋ) : L ℋ)).re =
      (Tr ((-(ρ * CFC.log σ) : B ℋ) : L ℋ)).re
  rw [alphaOne_trace_neg, Complex.neg_re]
end SandwichedRenyiRelativeEntropy
