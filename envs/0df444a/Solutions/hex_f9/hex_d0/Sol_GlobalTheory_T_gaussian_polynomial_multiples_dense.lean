-- Prove2me | solution 1 for GlobalTheory.T.gaussian_polynomial_multiples_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:17:13.51914+00:00
-- url     : https://prove2.me/submissions/fd22970e-25f7-49e6-98aa-194cb802d423

import Mathlib
import Definitions.hex_d2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialMultiplesDense
import Mathlib
import Definitions.hex_55.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPolynomialMultiplesDenseStatement
import Theorems.hex_ba.hex_63.Thm_GlobalTheory_GaussDense_gauss_dense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℂ), (∀ x, x ≠ 0 → 0 < (Q x x).re) →
    ∀ g : SchwartzMap V ℂ, (∀ x, g x = Complex.exp (-(Q x x))) →
    ∀ N : Submodule ℂ (SchwartzMap V ℂ), g ∈ N →
    (∀ f ∈ N, ∀ ℓ : V →ₗ[ℝ] ℝ, ∃ f₁ ∈ N, ∀ x, f₁ x = (ℓ x : ℂ) * f x) →
    Dense (N : Set (SchwartzMap V ℂ)) := by
  first | exact @GlobalTheory.GaussDense.gauss_dense | exact GlobalTheory.GaussDense.gauss_dense | (intros; apply GlobalTheory.GaussDense.gauss_dense <;> assumption)
end _root_.GlobalTheory.T
