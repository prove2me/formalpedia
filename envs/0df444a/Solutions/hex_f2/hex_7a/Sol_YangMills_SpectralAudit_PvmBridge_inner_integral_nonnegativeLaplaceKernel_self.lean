-- Prove2me | solution 1 for YangMills.SpectralAudit.PvmBridge.inner_integral_nonnegativeLaplaceKernel_self
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:07:35.463696+00:00
-- url     : https://prove2.me/submissions/61dfef82-b5d8-4e8e-a647-c34ca7c7b71d

import Definitions.hex_d5.hex_8b.Def_YangMills_Pvm_Laplace_Defs
import Definitions.hex_26.hex_ac.Def_SpectralLaplaceCore_Defs
import Theorems.hex_dc.hex_0d.Thm_PVM_inner_integral_self

open MeasureTheory Set
open YangMills.SpectralAudit YangMills.SpectralAudit.PvmBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The cutoff Laplace spectral integral has the asserted scalar diagonal. -/
theorem solution
    [CompleteSpace E]
    (E_pvm : PVM E) (x : E) {t : ℝ} (ht : 0 ≤ t)
    (hsupport : E_pvm.scalarMeasure x (Iio 0) = 0) :
    @inner ℂ E _ x
        (E_pvm.integral (nonnegativeLaplaceKernel t)
          (measurable_nonnegativeLaplaceKernel t)
          ⟨1, norm_nonnegativeLaplaceKernel_le_one ht⟩ x) =
      (diagonalLaplace (E_pvm.scalarMeasure x) t : ℂ) := by
  have hbounded : ∃ C, ∀ r, ‖nonnegativeLaplaceKernel t r‖ ≤ C :=
    ⟨1, norm_nonnegativeLaplaceKernel_le_one ht⟩
  have hscalar : ∫ r, nonnegativeLaplaceKernel t r ∂(E_pvm.scalarMeasure x) =
      ∫ r, (Real.exp (-t * r) : ℂ) ∂(E_pvm.scalarMeasure x) := by
    apply integral_congr_ae
    filter_upwards [ae_nonneg_of_measure_Iio_zero hsupport] with r hr
    exact Set.indicator_of_mem hr _
  calc
    @inner ℂ E _ x
        (E_pvm.integral (nonnegativeLaplaceKernel t)
          (measurable_nonnegativeLaplaceKernel t) hbounded x) =
        ∫ r, nonnegativeLaplaceKernel t r ∂(E_pvm.scalarMeasure x) :=
      E_pvm.inner_integral_self _ _ hbounded x
    _ = ∫ r, (Real.exp (-t * r) : ℂ) ∂(E_pvm.scalarMeasure x) := hscalar
    _ = (diagonalLaplace (E_pvm.scalarMeasure x) t : ℂ) := by
      change _ = ((∫ r, Real.exp (-t * r) ∂(E_pvm.scalarMeasure x) : ℝ) : ℂ)
      exact integral_complex_ofReal
