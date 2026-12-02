-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.rpow_conj_affine_apply_eigenbasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:38:58.389664+00:00
-- url     : https://prove2.me/submissions/c5b12d9e-68ac-4b19-a5b9-7ea1d11099d0

import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_1a.hex_9b.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Approximation
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
import Theorems.hex_b3.hex_f8.Thm_CFCTransport_cfc_rpow_toCLM
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_bc.hex_7c.Thm_TensorCFC_cfc_real_apply_eigenvector
import Theorems.hex_7c.hex_8d.Thm_TensorCFC_mem_spectrum_real_of_eigenvector
import Theorems.hex_4a.hex_17.Thm_TensorCFC_rpow_apply_eigenvector_linear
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
section EigenvectorTransport
open QuantumState
private lemma rpow_apply_eigenvector_clm_support {ℋ : Type*} [Qudit ℋ]
    (T : B ℋ) (hT : 0 ≤ T) (p : ℝ) (v : ℋ) (μ : ℝ)
    (hv : T v = (algebraMap ℝ ℂ μ) • v) (hμ : μ ∈ spectrum ℝ T) :
    CFC.rpow T p v = (algebraMap ℝ ℂ (μ ^ p)) • v := by
  letI : IsScalarTower ℝ ℂ (B ℋ) := RestrictScalars.isScalarTower ℝ ℂ (B ℋ)
  letI : IsScalarTower ℝ ℂ (L ℋ) := RestrictScalars.isScalarTower ℝ ℂ (L ℋ)
  have hμL : μ ∈ spectrum ℝ (T : L ℋ) := by
    rw [← spectrum.preimage_algebraMap ℂ (R := ℝ)] at hμ ⊢
    simpa only [ContinuousLinearMap.spectrum_eq] using hμ
  have hp := congrArg (fun A : B ℋ => A v)
    (CFCTransport.cfc_rpow_toCLM (T : L ℋ) p)
  change CFC.rpow (T : L ℋ) p v = CFC.rpow T p v at hp
  rw [← hp]
  exact TensorCFC.rpow_apply_eigenvector_linear (T : L ℋ)
    ((ContinuousLinearMap.coe_le_coe_iff _ _).mpr hT) p v μ hv hμL
end EigenvectorTransport
namespace SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
end SandwichedRenyiRelativeEntropy
end

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ℋ)
    {P B : ℋ →L[ℂ] ℋ}
    (hP : 0 ≤ P)
    (μ : ι → ℝ)
    (hPb : ∀ k, P (b k) = (μ k : ℂ) • b k)
    (β w d : ℝ) (i : ι) :
    (CFC.rpow P β *
        (((w : ℂ) • B) + ((d : ℂ) • (1 : ℋ →L[ℂ] ℋ))) *
        CFC.rpow P β) (b i) =
      (∑ j : ι,
        (((w : ℂ) *
            ((((μ i) ^ β * (μ j) ^ β : ℝ) : ℂ)) *
            inner ℂ (b j) (B (b i))) • b j)) +
        (((d * ((μ i) ^ β) ^ 2 : ℝ) : ℂ) • b i) := by
  have hb_ne : ∀ k, b k ≠ 0 := fun k => b.orthonormal.ne_zero k
  have hspec : ∀ k, μ k ∈ spectrum ℝ P :=
    fun k => TensorCFC.mem_spectrum_real_of_eigenvector (hb_ne k) (hPb k)
  have hSb : ∀ k, CFC.rpow P β (b k) = (((μ k) ^ β : ℝ) : ℂ) • b k :=
    fun k => rpow_apply_eigenvector_clm_support P hP β (b k) (μ k)
      (hPb k) (hspec k)
  have hSB : CFC.rpow P β (B (b i)) =
      ∑ j, ((((μ j) ^ β : ℝ) : ℂ) * inner ℂ (b j) (B (b i))) • b j := by
    conv_lhs =>
      rw [show B (b i) = ∑ j, inner ℂ (b j) (B (b i)) • b j from
        (b.sum_repr' (B (b i))).symm]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, hSb j, smul_smul]
    congr 1
    ring
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hSb i,
      map_smul, map_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, map_add, map_smul, map_smul, hSB, hSb i,
      smul_add]
  congr 1
  · rw [smul_smul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]
    congr 1
    push_cast
    ring
  · rw [smul_smul, smul_smul]
    congr 1
    push_cast
    ring
end SandwichedRenyiRelativeEntropy
