-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:24:56.284685+00:00
-- url     : https://prove2.me/submissions/d8b1a24e-4e24-4ed9-8a53-8c555a9f1996

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.RingTheory.Polynomial.Dickson
import Definitions.hex_5f.hex_5a.Def_QEC_Coding_ExpanderCodes_LPSHeckePolynomial
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Polynomial
theorem solution
    (R : Type*) [CommRing R] (p : R) :
    lpsHeckePolynomial R p 1 = X := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
