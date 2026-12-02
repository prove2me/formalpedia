-- Prove2me | solution 1 for SquareMaximality.Rectangle.Product.cosh_kernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:02:02.416033+00:00
-- url     : https://prove2.me/submissions/314fb008-ccab-4162-ba25-bb9495f3f45a

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section
namespace SquareMaximality.Rectangle.Product
theorem _root_.solution (x : ℝ) :
    Real.cosh (kernel x) = 2 - Real.cos (Real.pi * x) := by
  rw [kernel]
  apply Real.cosh_arcosh
  linarith [Real.cos_le_one (Real.pi * x)]
end SquareMaximality.Rectangle.Product
