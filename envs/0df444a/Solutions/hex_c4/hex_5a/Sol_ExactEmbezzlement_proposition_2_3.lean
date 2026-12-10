-- Prove2me | solution 1 for ExactEmbezzlement.proposition_2_3
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T10:17:41.252073+00:00
-- url     : https://prove2.me/submissions/b5f21ec5-85c3-4c19-8732-88b8ec1d9eac

import Mathlib

open scoped InnerProductSpace

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X Y : H →L[ℂ] H) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (ζ ξ : H) (hζ : ‖ζ‖ = 1) (hξ : ‖ξ‖ = 1) (h : ⟪Y ξ, X ζ⟫_ℂ = 1) : X ζ = Y ξ := by
  have hXζ : ‖X ζ‖ ≤ 1 := (X.unit_le_opNorm ζ hζ.le).trans hX
  have hYξ : ‖Y ξ‖ ≤ 1 := (Y.unit_le_opNorm ξ hξ.le).trans hY
  have expand := norm_sub_sq (𝕜 := ℂ) (Y ξ) (X ζ)
  rw [h, RCLike.one_re] at expand
  refine (sub_eq_zero.mp (norm_eq_zero.mp ?_)).symm
  nlinarith [norm_nonneg (X ζ), norm_nonneg (Y ξ), norm_nonneg (Y ξ - X ζ)]
