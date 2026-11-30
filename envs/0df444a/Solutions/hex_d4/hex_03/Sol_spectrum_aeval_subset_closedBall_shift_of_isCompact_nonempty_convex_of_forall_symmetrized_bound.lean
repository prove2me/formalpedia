-- Prove2me | solution 1 for spectrum_aeval_subset_closedBall_shift_of_isCompact_nonempty_convex_of_forall_symmetrized_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:50:29.770796+00:00
-- url     : https://prove2.me/submissions/aa6f39c9-a4bf-432f-9a1c-b927c64bc3ea

import Definitions.hex_22.hex_98.Def_Operator_Crouzeix_ConvexRunge
import Definitions.hex_a2.hex_b9.Def_Operator_Crouzeix_NormalProduct
import Definitions.hex_7c.hex_59.Def_Operator_Crouzeix_SmoothSupportDomain
import Definitions.hex_5b.hex_3d.Def_Operator_NumericalRange_Convex
import Definitions.hex_ad.hex_bc.Def_Operator_NumericalRange_Nonempty
import Definitions.hex_2d.hex_68.Def_Operator_Crouzeix_NormalProductSymmetrized
import Theorems.hex_d4.hex_0c.Thm_circle_center_mem_of_isCompact_nonempty_convex_of_forall_symmetrized_bound
import Theorems.hex_fc.hex_aa.Thm_spectrum_aeval_subset_closedBall_shift_of_mem_of_forall_symmetrized_bound

set_option autoImplicit false
open Complex Polynomial Set
open scoped InnerProductSpace Pointwise
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]
theorem _root_.solution
    (A : E →L[ℂ] E) {K : Set ℂ}
    (hcompact : IsCompact K) (hnonempty : K.Nonempty) (hconvex : Convex ℝ K)
    (c : ℂ) {R : ℝ}
    (hA : ‖A - c • (1 : E →L[ℂ] E)‖ < R)
    (hsymm : ∀ q : Polynomial ℂ,
      ‖Polynomial.aeval A q +
          star (crouzeixPolynomialAuxiliaryOperator A
            (SmoothJordanDomain.ball c R
              ((norm_nonneg (A - c • 1)).trans_lt hA)) q)‖ ≤
        2 * polynomialSupNorm q K)
    (p : Polynomial ℂ) (b : ℂ) :
    spectrum ℂ (Polynomial.aeval A p) ⊆
      Metric.closedBall b (polynomialSupNorm (p - Polynomial.C b) K) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · let _ := hE
    rw [spectrum.of_subsingleton]
    exact Set.empty_subset _
  let _ := hE
  exact
    spectrum_aeval_subset_closedBall_shift_of_mem_of_forall_symmetrized_bound
      A c hA hcompact
        (circle_center_mem_of_isCompact_nonempty_convex_of_forall_symmetrized_bound
          A hcompact hnonempty hconvex c hA hsymm)
        hsymm p b
