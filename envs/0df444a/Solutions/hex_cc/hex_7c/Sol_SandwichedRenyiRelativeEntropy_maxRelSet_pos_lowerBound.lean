-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.maxRelSet_pos_lowerBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:37:22.758285+00:00
-- url     : https://prove2.me/submissions/4e2b2ee3-6329-4e8f-8a6a-f450dddcc2a9

import Definitions.hex_ed.hex_b0.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Defs
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Theorems.hex_40.hex_c3.Thm_HaarUnitaryCLM_traceOutLeft_toLinearMap
import Theorems.hex_c5.hex_8e.Thm_HaarUnitaryCLM_traceOutRight_toLinearMap
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_93.hex_89.Thm_QuantumChannel_exists_re_inner_pos_of_ne_zero
import Theorems.hex_6a.hex_db.Thm_QuantumChannel_nonneg_apply_eq_zero_of_inner_self_eq_zero
import Theorems.hex_a3.hex_65.Thm_QuantumChannel_re_inner_le_of_le_smul
attribute [local simp] HaarUnitaryCLM.traceOutLeft_toLinearMap
attribute [local simp] HaarUnitaryCLM.traceOutRight_toLinearMap
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hρ0 : ρ ≠ 0)
    (hsupp : SupportLE ρ σ) :
    ∃ c > (0 : ℝ), ∀ lam ∈ maxRelSet ρ σ, c ≤ lam := by
  obtain ⟨x, hx⟩ := QuantumChannel.exists_re_inner_pos_of_ne_zero hρ hρ0
  have hσ_pos : σ.IsPositive := (LinearMap.nonneg_iff_isPositive σ).mp hσ
  -- re ⟨σ x, x⟩ > 0, else σ x = 0 ⇒ x ∈ ker σ ⊆ ker ρ ⇒ ρ x = 0 ⇒
  -- re⟨ρx,x⟩ = 0.
  have hσx_pos : 0 < RCLike.re (inner ℂ (σ x) x) := by
    rcases eq_or_lt_of_le (hσ_pos.2 x) with h_eq | h_lt
    · exfalso
      have hσx : σ x = 0 := QuantumChannel.nonneg_apply_eq_zero_of_inner_self_eq_zero hσ h_eq.symm
      have hxker : x ∈ LinearMap.ker σ := hσx
      have hρx : ρ x = 0 := hsupp hxker
      rw [hρx] at hx; simp at hx
    · exact h_lt
  refine ⟨RCLike.re (inner ℂ (ρ x) x) / RCLike.re (inner ℂ (σ x) x), div_pos hx
    hσx_pos, ?_⟩
  intro lam hlam
  have hle := QuantumChannel.re_inner_le_of_le_smul hlam.2 x
  rw [div_le_iff₀ hσx_pos]
  linarith
end SandwichedRenyiRelativeEntropy
