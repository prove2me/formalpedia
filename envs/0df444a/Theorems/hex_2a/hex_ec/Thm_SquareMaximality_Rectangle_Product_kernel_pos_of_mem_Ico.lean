-- Prove2me | Theorems.hex_2a.hex_ec.Thm_SquareMaximality_Rectangle_Product_kernel_pos_of_mem_Ico
-- name    : SquareMaximality.Rectangle.Product.kernel_pos_of_mem_Ico
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:01:38.831809+00:00
-- url     : https://prove2.me/theorems/2aec06e6-fa0d-5be3-9132-cebe3c23be60
-- title:
--   Product: kernel pos of mem Ico
-- statement:
--   The Product construction uses the kernel pos of mem Ico property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L100-L109
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Product.lean#L100-L109

import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Definitions.hex_83.hex_50.Def_SquareMaximality_Rectangle_Product
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Product
open Concrete
noncomputable section

theorem SquareMaximality.Rectangle.Product.kernel_pos_of_mem_Ico {a j : ℕ} (ha : 0 < a)
    (hj : j ∈ Finset.Ico 1 a) :
    0 < kernel ((j : ℝ) / (a : ℝ)) := by sorry
