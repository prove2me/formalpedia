-- Prove2me | solution 1 for GlobalTheory.SiegelMoeb.sp_block_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:45:49.900879+00:00
-- url     : https://prove2.me/submissions/581946bc-36e2-4c23-ad2c-48d29c5eb56f

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.SiegelMoeb
namespace GlobalTheory.SiegelMoeb
theorem _root_.solution {g : ℕ} (γ : Sp g) :
    γ.mat.toBlocks₂₁ᵀ * γ.mat.toBlocks₁₁ = γ.mat.toBlocks₁₁ᵀ * γ.mat.toBlocks₂₁ ∧
    γ.mat.toBlocks₂₂ᵀ * γ.mat.toBlocks₁₂ = γ.mat.toBlocks₁₂ᵀ * γ.mat.toBlocks₂₂ ∧
    γ.mat.toBlocks₂₂ᵀ * γ.mat.toBlocks₁₁ - γ.mat.toBlocks₁₂ᵀ * γ.mat.toBlocks₂₁ = 1 ∧
    γ.mat.toBlocks₁₁ᵀ * γ.mat.toBlocks₂₂ - γ.mat.toBlocks₂₁ᵀ * γ.mat.toBlocks₁₂ = 1 := by
  have h := SymplecticGroup.mem_iff'.mp γ.2
  have hm : (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) = γ.mat := rfl
  rw [hm, ← fromBlocks_toBlocks γ.mat] at h
  rw [fromBlocks_transpose, J, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, zero_add, add_zero, Matrix.neg_mul,
    Matrix.zero_mul] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero]; rw [← h1]; abel
  · rw [← sub_eq_zero]; rw [← h4]; abel
  · rw [← h3]; abel
  · rw [← neg_neg (1 : Matrix (Fin g) (Fin g) ℝ), ← h2]; abel
end GlobalTheory.SiegelMoeb
