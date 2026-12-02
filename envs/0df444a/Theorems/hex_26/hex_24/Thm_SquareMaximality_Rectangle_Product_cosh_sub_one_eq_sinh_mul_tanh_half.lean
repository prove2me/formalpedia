-- Prove2me | Theorems.hex_26.hex_24.Thm_SquareMaximality_Rectangle_Product_cosh_sub_one_eq_sinh_mul_tanh_half
-- name    : SquareMaximality.Rectangle.Product.cosh_sub_one_eq_sinh_mul_tanh_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:02:05.415541+00:00
-- url     : https://prove2.me/theorems/2624a9e6-0fe8-576c-ae14-23f2007dc791
-- title:
--   Product: cosh sub one eq sinh mul tanh half
-- statement:
--   Elementary half-angle identity used to turn the endpoint factor into a
--   hyperbolic tangent.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L145-L152
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L145-L152

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section

theorem SquareMaximality.Rectangle.Product.cosh_sub_one_eq_sinh_mul_tanh_half (z : ℝ) :
    Real.cosh z - 1 = Real.sinh z * Real.tanh (z / 2) := by sorry
