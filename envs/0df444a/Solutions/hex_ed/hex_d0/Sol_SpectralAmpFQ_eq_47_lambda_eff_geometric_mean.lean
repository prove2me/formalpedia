-- Prove2me | solution 1 for SpectralAmpFQ.eq_47_lambda_eff_geometric_mean
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:16.276068+00:00
-- url     : https://prove2.me/submissions/e9a042c6-3e8e-4ec0-91a4-62f3e4c07a14

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open scoped Matrix ComplexOrder
open SpectralAmpFQ

noncomputable section

theorem solution (η np L : ℕ) (hnp : 1 ≤ np) (Ω : ℝ) (hΩ : 0 < Ω)
    (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) (E₀ : ℝ)
    (hE₀ : AboveGround (Ham η (npGrid np) Ω ζ R) E₀) :
    lamEff (lamSOS η np Ω (∑ ℓ, ζ ℓ)) (E₀ + shiftBeta η (npGrid np) Ω ζ R) ≤
      Real.sqrt (lamSOS η np Ω (∑ ℓ, ζ ℓ) * (shiftBeta η (npGrid np) Ω ζ R + E₀)) := by
  unfold lamEff
  apply Real.sqrt_le_sqrt
  rw [add_comm E₀, sub_mul]
  exact sub_le_self _ (mul_self_nonneg _)
