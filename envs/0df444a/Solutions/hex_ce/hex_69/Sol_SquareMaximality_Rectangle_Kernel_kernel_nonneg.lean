-- Prove2me | solution 1 for SquareMaximality.Rectangle.Kernel.kernel_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:57:14.731028+00:00
-- url     : https://prove2.me/submissions/cfd5960e-0b46-465b-8bb4-ed51420baad6

import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Kernel
open Set
open Concrete
namespace SquareMaximality.Rectangle.Kernel
theorem _root_.solution (x : ℝ) : 0 ≤ kernel x := by
  apply Real.arcosh_nonneg
  linarith [Real.cos_le_one (Real.pi * x)]
end SquareMaximality.Rectangle.Kernel
