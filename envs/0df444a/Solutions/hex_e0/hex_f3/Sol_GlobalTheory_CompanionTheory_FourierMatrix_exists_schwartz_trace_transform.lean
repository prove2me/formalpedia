-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FourierMatrix.exists_schwartz_trace_transform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:13:18.362121+00:00
-- url     : https://prove2.me/submissions/b1e2909c-66fe-48e2-83dc-86cc1a94c4bc

import Mathlib
import Definitions.hex_28.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_ExistsEquivInnerOfNondegenerate
import Definitions.hex_30.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFourierTransformMatrix
import Theorems.hex_5e.hex_f7.Thm_GlobalTheory_CompanionTheory_FourierMatrix_exists_schwartz_bilinear_transform
import Theorems.hex_33.hex_84.Thm_GlobalTheory_CompanionTheory_FourierMatrix_traceForm_apply
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_CompanionTheory_FourierMatrix_traceForm_nondegenerate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix SchwartzMap FourierTransform RealInnerProductSpace
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FourierMatrix
namespace GlobalTheory.CompanionTheory.FourierMatrix
theorem _root_.solution :
    ∀ (m n : ℕ) (C s : ℂ), s ≠ 0 → ∀ φ : SchwartzMap (Fin m → Fin n → ℂ) ℂ,
      ∃ ψ : SchwartzMap (Fin m → Fin n → ℂ) ℂ, ⇑ψ = fun u => C * ∫ v : Fin m → Fin n → ℂ,
        Complex.exp (2 * Real.pi * Complex.I *
          ((s * Matrix.trace ((Matrix.of u)ᴴ * Matrix.of v)).re : ℂ)) * φ v := by
  intro m n C s hs φ
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin n → ℂ)) :=
    Measure.pi.isAddHaarMeasure _
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Fin m → Fin n → ℂ)) :=
    Measure.pi.isAddHaarMeasure _
  obtain ⟨ψ, hψ⟩ := exists_schwartz_bilinear_transform (volume : Measure (Fin m → Fin n → ℂ))
    (traceForm m n s) (traceForm_nondegenerate m n s hs) φ
  refine ⟨C • ψ, ?_⟩
  funext u
  simp only [SchwartzMap.smul_apply, hψ, smul_eq_mul, traceForm_apply]
end GlobalTheory.CompanionTheory.FourierMatrix
