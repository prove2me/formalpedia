-- Prove2me | solution 1 for GlobalTheory.T.gaussian_mul_multilinear_diagonal_mem_schwartzSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:52:27.931218+00:00
-- url     : https://prove2.me/submissions/e6d2b823-a5a0-4725-bba9-fb84c848d630

import Mathlib
import Definitions.hex_c0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianMulMultilinearDiagonalMemSchwartzSubmodu
import Mathlib
import Definitions.hex_76.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowForm
import Definitions.hex_1e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianMulMultilinearDiagonalMemSchwartzSubmoduStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_ff.hex_38.Thm_GlobalTheory_ConvSeries_gauss_mul_diag_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Submodule ℂ (SchwartzMap E ℂ)),
    (∀ (ℓ : E →L[ℝ] ℝ) (f f₁ : SchwartzMap E ℂ), f ∈ M → (∀ x, f₁ x = (ℓ x : ℂ) * f x) → f₁ ∈ M) →
    ∀ (c : ℝ), 0 < c →
    (∀ g : SchwartzMap E ℂ, (∀ y, g y = Complex.exp (-((c * ‖y‖ ^ 2 : ℝ) : ℂ))) → g ∈ M) →
    ∀ (k : ℕ) (B : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℂ),
      ∃ t ∈ M, ∀ y, t y = Complex.exp (-((c * ‖y‖ ^ 2 : ℝ) : ℂ)) * B (fun _ => y) := by
  first | exact @GlobalTheory.ConvSeries.gauss_mul_diag_mem | exact GlobalTheory.ConvSeries.gauss_mul_diag_mem | (intros; apply GlobalTheory.ConvSeries.gauss_mul_diag_mem <;> assumption)
end _root_.GlobalTheory.T
