-- Prove2me | Theorems.hex_01.hex_bd.Thm_PvsNP_disjointness_defect_width_after_constant_phase_shift
-- name    : PvsNP.disjointness_defect_width_after_constant_phase_shift
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:21:16.305871+00:00
-- url     : https://prove2.me/theorems/01bde1f5-be9b-5b31-a74a-e03eded4d6fb
-- title:
--   Constant phase shifts leave an exponential split-width bound for two linear defects
-- statement:
--   Work over any field. Two samples share an arbitrary neighborhood vector depending on a pair of m-bit inputs, with a constant phase vector added in each sample. Apply the same linear predictor to each neighborhood and subtract its value from the next observed tag. The first next tag is zero and the second is the indicator of disjointness of the inputs. If each resulting defect matrix is factored into a left and right matrix, the sum of the two inner dimensions plus one is at least 2^m.
-- source:
--   Linearity cancels a shared neighborhood. Full rank of disjointness follows from the tensor power of an invertible two-by-two matrix.

import Mathlib

theorem PvsNP.disjointness_defect_width_after_constant_phase_shift {F V W₀ W₁ : Type}
    [Field F] [AddCommGroup V] [Module F V] [Fintype W₀] [Fintype W₁] (m : ℕ)
    (predict : V →ₗ[F] F)
    (payload : (Fin m → Bool) → (Fin m → Bool) → V)
    (phase₀ phase₁ : V)
    (left₀ : Matrix (Fin m → Bool) W₀ F) (right₀ : Matrix W₀ (Fin m → Bool) F)
    (left₁ : Matrix (Fin m → Bool) W₁ F) (right₁ : Matrix W₁ (Fin m → Bool) F)
    (sample₀ : ∀ a b, (left₀ * right₀) a b = -predict (payload a b + phase₀))
    (sample₁ : ∀ a b, (left₁ * right₁) a b =
      (if ∀ i, ¬(a i = true ∧ b i = true) then 1 else 0) -
        predict (payload a b + phase₁)) :
    2^m ≤ Fintype.card W₀ + Fintype.card W₁ + 1 := by sorry
