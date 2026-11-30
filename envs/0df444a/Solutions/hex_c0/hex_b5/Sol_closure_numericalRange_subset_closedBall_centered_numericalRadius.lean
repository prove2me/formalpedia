-- Prove2me | solution 1 for closure_numericalRange_subset_closedBall_centered_numericalRadius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:24:02.531808+00:00
-- url     : https://prove2.me/submissions/fcb39704-305b-4d45-acef-c41bbb1571ec

import Mathlib.Analysis.Normed.Algebra.Spectrum
import Definitions.hex_48.hex_58.Def_Operator_NumericalRange_Affine
import Definitions.hex_a2.hex_0f.Def_Operator_NumericalRange_Radius
import Definitions.hex_61.hex_2e.Def_Operator_SpectralSet_SpectrumInNR
import Definitions.hex_8b.hex_6d.Def_Operator_NumericalRange_RadiusSpectrum
import Theorems.hex_cb.hex_f0.Thm_norm_le_numericalRadius
import Theorems.hex_99.hex_6b.Thm_numericalRange_sub_smul_one


set_option autoImplicit false
open Set
open scoped ENNReal InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution
    (A : E →L[ℂ] E) (c : ℂ) :
    closure (numericalRange A) ⊆
      Metric.closedBall c (numericalRadius (A - c • 1)) := by
  apply closure_minimal
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    apply norm_le_numericalRadius (A - c • 1)
    rw [numericalRange_sub_smul_one]
    exact ⟨z, hz, rfl⟩
  · exact Metric.isClosed_closedBall
