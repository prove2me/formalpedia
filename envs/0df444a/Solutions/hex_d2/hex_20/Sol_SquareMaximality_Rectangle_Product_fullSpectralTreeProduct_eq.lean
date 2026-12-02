-- Prove2me | solution 1 for SquareMaximality.Rectangle.Product.fullSpectralTreeProduct_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:05:08.227181+00:00
-- url     : https://prove2.me/submissions/8a36284a-5b40-4218-98f3-07cfe0e3762d

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
import Theorems.hex_43.hex_5d.Thm_SquareMaximality_Rectangle_Product_zeroRowProduct_eq

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
namespace SquareMaximality.Rectangle.Product
theorem _root_.solution {a t : ℕ} (ha : 0 < a) (ht : 0 < t) :
    fullSpectralTreeProduct a t = rectangularSpectralProduct a t := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
  rw [fullSpectralTreeProduct, zeroRowProduct_eq ht,
    rectangularSpectralProduct]
  field_simp
end SquareMaximality.Rectangle.Product
