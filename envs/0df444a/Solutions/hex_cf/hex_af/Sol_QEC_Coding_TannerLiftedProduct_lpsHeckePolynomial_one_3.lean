-- Prove2me | solution 3 for QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:42:19.151335+00:00
-- url     : https://prove2.me/submissions/04ba8db5-03b6-4693-8db9-93b647fe366c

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold lpsHeckePolynomial; first | rfl | simp_all | ring | omega | grind | aesop)
