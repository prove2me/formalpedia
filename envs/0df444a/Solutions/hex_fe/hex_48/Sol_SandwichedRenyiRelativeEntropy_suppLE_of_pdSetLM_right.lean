-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.suppLE_of_pdSetLM_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:02.844706+00:00
-- url     : https://prove2.me/submissions/e7cae395-8377-43ec-996f-0cc9d2261839

import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_d1.hex_bb.Def_Quantum_QuantumEntropy_Common_Support
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_d9.hex_1d.Thm_SandwichedRenyiRelativeEntropy_isUnit_of_pdSetLM
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    (ρ : L ℋ) {σ : L ℋ} (hσ : σ ∈ pdSetLM (ℋ := ℋ)) :
    SupportLE ρ σ := by
  intro x hx
  have hker : LinearMap.ker σ = ⊥ := by
    obtain ⟨u, hu⟩ := isUnit_of_pdSetLM hσ
    rw [LinearMap.ker_eq_bot]
    intro y z hyz
    have h_invσ : (u.inv : L ℋ) * σ = 1 := by rw [← hu]; exact u.inv_val
    have h_apply : ∀ w : ℋ, (u.inv : L ℋ) (σ w) = w := fun w => by
      have : ((u.inv : L ℋ) * σ) w = w := by rw [h_invσ]; rfl
      exact this
    rw [← h_apply y, ← h_apply z, hyz]
  rw [hker, Submodule.mem_bot] at hx
  simp [hx]
end SandwichedRenyiRelativeEntropy
