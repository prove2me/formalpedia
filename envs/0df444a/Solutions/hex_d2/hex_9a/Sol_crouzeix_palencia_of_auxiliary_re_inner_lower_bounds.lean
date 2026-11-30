-- Prove2me | solution 1 for crouzeix_palencia_of_auxiliary_re_inner_lower_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:20:56.270893+00:00
-- url     : https://prove2.me/submissions/f5df75ca-607a-45ad-9de1-ea1547a031cd

import Definitions.hex_77.hex_fd.Def_Operator_Crouzeix_AuxOperator
import Definitions.hex_09.hex_c3.Def_Operator_SpectralSet_Normal
import Definitions.hex_75.hex_74.Def_Operator_Crouzeix_Palencia
import Theorems.hex_93.hex_fb.Thm_norm_le_one_add_sqrt_two_mul_of_auxiliary_re_inner_lower_bounds
import Theorems.hex_4a.hex_a7.Thm_spectrum_subset_closure_numericalRange


set_option autoImplicit false
open scoped InnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [CompleteSpace E]
theorem _root_.solution (A : E →L[ℂ] E)
    (haux : ∀ p : Polynomial ℂ, ∃ G : E →L[ℂ] E,
      ‖Polynomial.aeval A p + star G‖ ≤
        2 * polynomialSupNorm p (closure (numericalRange A)) ∧
      ∀ x : E, ‖x‖ = 1 →
        -(polynomialSupNorm p (closure (numericalRange A)) ^ 2) ≤
          RCLike.re ⟪x, (Polynomial.aeval A p * G) x⟫_ℂ) :
    IsKPolynomialSpectralSet A (1 + Real.sqrt 2) (closure (numericalRange A)) := by
  constructor
  · exact spectrum_subset_closure_numericalRange A
  · intro p
    obtain ⟨G, hsymm, hprod⟩ := haux p
    exact norm_le_one_add_sqrt_two_mul_of_auxiliary_re_inner_lower_bounds
      (Polynomial.aeval A p) G hsymm hprod
