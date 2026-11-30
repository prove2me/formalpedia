-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.nested_projection_pythagoras
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:56:17.827548+00:00
-- url     : https://prove2.me/submissions/6f0bdb51-d82d-47d0-b1a8-256f124b1a2a

import Mathlib
open Matrix
namespace QuantumOnePCA369.PauliPCA.NPaux
theorem nested_pythagoras {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ) (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (hQQ : Q * Q = Q) (hQP : Q * P = P) (v : Fin N → ℂ) :
    star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) =
      star ((1 - Q) *ᵥ v) ⬝ᵥ ((1 - Q) *ᵥ v) + star ((Q - P) *ᵥ v) ⬝ᵥ ((Q - P) *ᵥ v)
    ∧ Q - P = (1 - P) * Q := by
  have hPQ : P * Q = P := by
    have := congrArg conjTranspose hQP
    rwa [conjTranspose_mul, hP, hQ] at this
  have hcross : (1 - Q)ᴴ * (Q - P) = 0 := by
    rw [conjTranspose_sub, conjTranspose_one, hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      hQQ, hQP]
    abel
  have hcross' : (Q - P)ᴴ * (1 - Q) = 0 := by
    have := congrArg conjTranspose hcross
    rwa [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero] at this
  have hsplit : (1 - P) *ᵥ v = (1 - Q) *ᵥ v + (Q - P) *ᵥ v := by
    rw [← add_mulVec]; congr 1; abel
  have ip : ∀ A B : Matrix (Fin N) (Fin N) ℂ,
      star (A *ᵥ v) ⬝ᵥ (B *ᵥ v) = star v ⬝ᵥ ((Aᴴ * B) *ᵥ v) := by
    intro A B
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
  refine ⟨?_, ?_⟩
  · rw [hsplit, star_add, add_dotProduct, dotProduct_add, dotProduct_add, ip (1 - Q) (Q - P),
      ip (Q - P) (1 - Q), hcross, hcross', zero_mulVec, dotProduct_zero]
    ring
  · rw [Matrix.sub_mul, Matrix.one_mul, hPQ]
end QuantumOnePCA369.PauliPCA.NPaux
theorem solution :
    ∀ {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ), Pᴴ = P → Qᴴ = Q → Q * Q = Q → Q * P = P → ∀ (v : Fin N → ℂ), star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) = star ((1 - Q) *ᵥ v) ⬝ᵥ ((1 - Q) *ᵥ v) + star ((Q - P) *ᵥ v) ⬝ᵥ ((Q - P) *ᵥ v) ∧ Q - P = (1 - P) * Q := by
  intro N P Q hP hQ hQQ hQP v
  exact QuantumOnePCA369.PauliPCA.NPaux.nested_pythagoras P Q hP hQ hQQ hQP v
