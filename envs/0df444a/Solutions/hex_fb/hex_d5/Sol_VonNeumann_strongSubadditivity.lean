-- Prove2me | solution 1 for VonNeumann.strongSubadditivity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:55:50.680759+00:00
-- url     : https://prove2.me/submissions/f4964ecf-1266-44cc-837b-da4fd61c6e07

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
import Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_0e.hex_58.Thm_QuantumChannel_CPTP_traceOutLeft_toFun
import Theorems.hex_0a.hex_ca.Thm_QuantumChannel_CPTP_traceOutThird_toFun
import Theorems.hex_28.hex_10.Thm_QuantumChannel_traceOutRight_le_traceOutRight
import Theorems.hex_67.hex_a3.Thm_SandwichedRenyiRelativeEntropy_nonneg_of_pdSetLM
import Theorems.hex_10.hex_a7.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_tensorMap
import Theorems.hex_fd.hex_38.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_uniformLowerBound_iff
import Theorems.hex_fe.hex_48.Thm_SandwichedRenyiRelativeEntropy_suppLE_of_pdSetLM_right
import Theorems.hex_1e.hex_fe.Thm_VonNeumann_traceOutLeft_map
import Theorems.hex_b3.hex_8a.Thm_VonNeumann_traceOutRight_map
import Theorems.hex_5f.hex_d8.Thm_VonNeumann_umegakiNorm_state_tensor_marginals
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero
attribute [local simp] QuantumChannel.CPTP.traceOutLeft_toFun
attribute [local simp] QuantumChannel.CPTP.traceOutThird_toFun


section
namespace VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
section LinearMapCarrier
variable {ℋ₁ ℋ₂ ℋ₃ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Qudit ℋ₃]
private lemma conjugateEnd_assoc_symm_map (P : L ℋ₁) (R : L ℋ₂) (S : L ℋ₃) :
    conjugateEnd (TensorProduct.assoc ℂ ℋ₁ ℋ₂ ℋ₃).symm
      (TensorProduct.map P (TensorProduct.map R S)) =
      TensorProduct.map (TensorProduct.map P R) S := by
  apply TensorProduct.ext'
  intro xy z
  induction xy using TensorProduct.induction_on with
  | zero => simp [conjugateEnd]
  | tmul x y => simp [conjugateEnd]
  | add a b ha hb =>
      simp only [add_tmul, map_add] at ha hb ⊢
      rw [ha, hb]
private lemma traceOutThird_map (P : L ℋ₁) (Q : L (ℋ₂ ⊗[ℂ] ℋ₃)) :
    traceOutThird (TensorProduct.map P Q) =
      TensorProduct.map P
        (QuantumChannel.traceOutRight (ℋ₂ := ℋ₂) (ℋ₃ := ℋ₃) Q) := by
  obtain ⟨W, rfl⟩ :=
    (endomorphismTensorEquiv (ℋ₁ := ℋ₂) (ℋ₂ := ℋ₃)).symm.surjective Q
  induction W using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero, TensorProduct.map_zero_right]
  | tmul R S =>
      rw [endomorphismTensorEquiv_symm_tmul]
      unfold QuantumChannel.traceOutThird
      rw [LinearMap.comp_apply, conjugateEnd_assoc_symm_map,
        traceOutRight_map, traceOutRight_map, TensorProduct.map_smul_right]
  | add W₁ W₂ h₁ h₂ =>
      rw [map_add, TensorProduct.map_add_right, map_add, h₁, h₂, map_add,
        TensorProduct.map_add_right]
private lemma traceOutRight_traceOutThird (Z : L (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) :
    QuantumChannel.traceOutRight (ℋ₂ := ℋ₁) (ℋ₃ := ℋ₂)
        (traceOutThird Z) =
      QuantumChannel.traceOutRight (ℋ₂ := ℋ₁) (ℋ₃ := ℋ₂ ⊗[ℂ] ℋ₃) Z := by
  obtain ⟨W, rfl⟩ :=
    (endomorphismTensorEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂ ⊗[ℂ] ℋ₃)).symm.surjective Z
  induction W using TensorProduct.induction_on with
  | zero => simp
  | tmul P Q =>
      rw [endomorphismTensorEquiv_symm_tmul, traceOutThird_map, traceOutRight_map,
        traceOutRight_map, trace_traceOutRight]
  | add W₁ W₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂, map_add]
private lemma traceOutLeft_traceOutThird (Z : L (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) :
    QuantumChannel.traceOutLeft (traceOutThird Z) =
      QuantumChannel.traceOutRight (ℋ₂ := ℋ₂) (ℋ₃ := ℋ₃)
        (QuantumChannel.traceOutLeft Z) := by
  obtain ⟨W, rfl⟩ :=
    (endomorphismTensorEquiv (ℋ₁ := ℋ₁) (ℋ₂ := ℋ₂ ⊗[ℂ] ℋ₃)).symm.surjective Z
  induction W using TensorProduct.induction_on with
  | zero => simp
  | tmul P Q =>
      rw [endomorphismTensorEquiv_symm_tmul, traceOutThird_map, traceOutLeft_map,
        traceOutLeft_map, map_smul]
  | add W₁ W₂ h₁ h₂ =>
      simp only [map_add]
      rw [h₁, h₂]
end LinearMapCarrier
section CLMCarrier
variable {ℋ₁ ℋ₂ ℋ₃ : Type u} [Qudit ℋ₁] [Qudit ℋ₂] [Qudit ℋ₃]
private lemma traceOutThirdCLM_tensorMap (X : L ℋ₁) (Y : L (ℋ₂ ⊗[ℂ] ℋ₃)) :
    traceOutThird (TensorProduct.map X Y) =
      TensorProduct.map X (QuantumChannel.traceOutRight Y) := by
  exact traceOutThird_map _ _
private lemma traceOutRight_traceOutThirdCLM
    (ρ : L (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) :
    QuantumChannel.traceOutRight (traceOutThird ρ) =
      QuantumChannel.traceOutRight ρ := by
  exact traceOutRight_traceOutThird _
private lemma traceOutLeft_traceOutThirdCLM
    (ρ : L (ℋ₁ ⊗[ℂ] (ℋ₂ ⊗[ℂ] ℋ₃))) :
    QuantumChannel.traceOutLeft (traceOutThird ρ) =
      QuantumChannel.traceOutRight (QuantumChannel.traceOutLeft ρ) := by
  exact traceOutLeft_traceOutThird _
end CLMCarrier
section PdSetBridge
variable {ℋ : Type u} [Qudit ℋ]
private lemma traceOutRight_mem_pdSet {ℋ₁ ℋ₂ : Type u}
    [Qudit ℋ₁] [Qudit ℋ₂] [Nontrivial ℋ₁] [Nontrivial ℋ₂]
    {σ : L (ℋ₁ ⊗[ℂ] ℋ₂)} (hσ : σ ∈ pdSetLM) :
    QuantumChannel.traceOutRight σ ∈ pdSetLM := by
  apply (pdSetLM_uniformLowerBound_iff _).2
  obtain ⟨ε, hε, hεσ⟩ :=
    (pdSetLM_uniformLowerBound_iff σ).1 hσ
  refine ⟨ε * Module.finrank ℂ ℋ₂, mul_pos hε ?_, ?_⟩
  · exact_mod_cast Module.finrank_pos
  · have h := traceOutRight_le_traceOutRight hεσ
    have hleft :
        QuantumChannel.traceOutRight
            ((ε : ℂ) • (1 : L (ℋ₁ ⊗[ℂ] ℋ₂))) =
          ((ε * Module.finrank ℂ ℋ₂ : ℝ) : ℂ) • (1 : L ℋ₁) := by
      rw [map_smul, ← TensorProduct.map_one, traceOutRight_map,
        LinearMap.trace_one, smul_smul]
      norm_cast
    rwa [hleft] at h
end PdSetBridge
section FaithfulClosure
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
end FaithfulClosure
section MarginalFaithfulMix
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
variable {ℋ₃ : Type u} [Qudit ℋ₃]
end MarginalFaithfulMix
section SSA
variable {ℋA ℋB ℋC : Type u} [Qudit ℋA] [Qudit ℋB] [Qudit ℋC]
variable [Nontrivial ℋA] [Nontrivial ℋB] [Nontrivial ℋC]
end SSA
end VonNeumann
end

set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋA ℋB ℋC : Type u} [Qudit ℋA] [Qudit ℋB] [Qudit ℋC]
variable [Nontrivial ℋA] [Nontrivial ℋB] [Nontrivial ℋC]
namespace VonNeumann
theorem _root_.solution (ρ : L (ℋA ⊗[ℂ] (ℋB ⊗[ℂ] ℋC)))
    (hρ : 0 ≤ ρ)
    (hTr : Tr ρ = 1)
    (hA : QuantumChannel.traceOutRight ρ ∈ pdSetLM)
    (hBC : QuantumChannel.traceOutLeft ρ ∈ pdSetLM) :
    vonNeumannEntropy ρ +
        vonNeumannEntropy
          (QuantumChannel.traceOutRight (QuantumChannel.traceOutLeft ρ)) ≤
      vonNeumannEntropy (traceOutThird ρ) +
        vonNeumannEntropy (QuantumChannel.traceOutLeft ρ) := by
  have hB : QuantumChannel.traceOutRight
      (QuantumChannel.traceOutLeft ρ) ∈ pdSetLM :=
    traceOutRight_mem_pdSet hBC
  -- the tensor second argument `σ = ρ_A ⊗ ρ_BC` is positive definite
  have hσ_pd : TensorProduct.map (QuantumChannel.traceOutRight ρ)
      (QuantumChannel.traceOutLeft ρ) ∈ pdSetLM :=
    pdSetLM_tensorMap hA hBC
  have hσ_nonneg : (0 : L (ℋA ⊗[ℂ] (ℋB ⊗[ℂ] ℋC))) ≤
      TensorProduct.map (QuantumChannel.traceOutRight ρ)
        (QuantumChannel.traceOutLeft ρ) :=
    nonneg_of_pdSetLM hσ_pd
  have hsupp : SupportLE ρ
      (TensorProduct.map (QuantumChannel.traceOutRight ρ)
        (QuantumChannel.traceOutLeft ρ)) :=
    suppLE_of_pdSetLM_right _ hσ_pd
  -- data-processing inequality for the partial trace over ℋC
  have hDPI := UmegakiDPI.monotoneNormOnNonNeg (CPTP.traceOutThird ℋA ℋB ℋC)
    hρ hσ_nonneg hsupp
  rw [CPTP.traceOutThird_toFun, CPTP.traceOutThird_toFun,
    traceOutThirdCLM_tensorMap] at hDPI
  -- trace of the two-body marginal
  have hTrAB : Tr (traceOutThird ρ) = 1 := by
    rw [trace_traceOutThird]
    exact hTr
  -- entropy expansion of the left-hand side (marginals of ρ_AB)
  have hlhs : umegakiNorm
      (traceOutThird ρ)
      (TensorProduct.map (QuantumChannel.traceOutRight ρ)
        (QuantumChannel.traceOutRight (QuantumChannel.traceOutLeft ρ))) =
      vonNeumannEntropy (QuantumChannel.traceOutRight ρ) +
        vonNeumannEntropy
          (QuantumChannel.traceOutRight (QuantumChannel.traceOutLeft ρ)) -
        vonNeumannEntropy (traceOutThird ρ) := by
    have h := umegakiNorm_state_tensor_marginals (traceOutThird ρ)
      (by rw [traceOutRight_traceOutThirdCLM]; exact hA)
      (by rw [traceOutLeft_traceOutThirdCLM]; exact hB)
      hTrAB
    rwa [traceOutRight_traceOutThirdCLM, traceOutLeft_traceOutThirdCLM] at h
  -- entropy expansion of the right-hand side (marginals of ρ)
  have hrhs := umegakiNorm_state_tensor_marginals ρ hA hBC hTr
  rw [hlhs, hrhs] at hDPI
  linarith
end VonNeumann
