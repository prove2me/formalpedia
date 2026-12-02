-- Prove2me | solution 1 for UmegakiDPI.tendsto_umegakiNorm_faithful
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:40.249507+00:00
-- url     : https://prove2.me/submissions/c22d72f0-2a0e-404b-b333-95a4fc5f97b5

import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_b5.hex_85.Def_Quantum_QuantumEntropy_Common_FaithfulApproximation
import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_2d.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_Continuity
import Theorems.hex_eb.hex_48.Thm_UmegakiDPI_faithfulApprox_toFun_eq
import Theorems.hex_f0.hex_7b.Thm_UmegakiDPI_tendsto_umegakiNorm_faithful_real
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open UmegakiDPI
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace UmegakiDPI
theorem _root_.solution
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hρ0 : ρ ≠ 0)
    (hsupp : SupportLE ρ σ) :
    Filter.Tendsto
      (fun l : {l : ℝ // 0 < l ∧ l ≤ 1} =>
        umegakiNorm
          ((faithfulApprox Φ l.val l.property.1.le l.property.2).toFun ρ)
          ((faithfulApprox Φ l.val l.property.1.le l.property.2).toFun σ))
      (Filter.comap (fun l : {l : ℝ // 0 < l ∧ l ≤ 1} => l.val) (𝓝[>] (0:ℝ)))
      (𝓝 (umegakiNorm (Φ.toFun ρ)
        (Φ.toFun σ))) := by
  have heq : (fun l : {l : ℝ // 0 < l ∧ l ≤ 1} =>
        umegakiNorm
          ((faithfulApprox Φ l.val l.property.1.le l.property.2).toFun ρ)
          ((faithfulApprox Φ l.val l.property.1.le l.property.2).toFun σ))
      = (fun lam : ℝ =>
          umegakiNorm
            (((1 - lam : ℝ) : ℂ) • Φ.toFun ρ +
              ((lam * ((Tr ρ).re /
                (Module.finrank ℂ 𝒦 : ℝ)) : ℝ) : ℂ) • 1)
            (((1 - lam : ℝ) : ℂ) • Φ.toFun σ +
              ((lam * ((Tr σ).re /
                (Module.finrank ℂ 𝒦 : ℝ)) : ℝ) : ℂ) • 1))
        ∘ (fun l : {l : ℝ // 0 < l ∧ l ≤ 1} => l.val) := by
    funext l
    have hρ_eq := faithfulApprox_toFun_eq Φ l.property.1.le l.property.2 hρ
    have hσ_eq := faithfulApprox_toFun_eq Φ l.property.1.le l.property.2 hσ
    simp only [Function.comp_apply, hρ_eq, hσ_eq]
  rw [heq]
  exact (tendsto_umegakiNorm_faithful_real Φ hρ hσ hρ0 hsupp).comp
    Filter.tendsto_comap
end UmegakiDPI
