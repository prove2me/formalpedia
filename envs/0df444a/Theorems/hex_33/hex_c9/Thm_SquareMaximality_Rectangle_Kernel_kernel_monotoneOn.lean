-- Prove2me | Theorems.hex_33.hex_c9.Thm_SquareMaximality_Rectangle_Kernel_kernel_monotoneOn
-- name    : SquareMaximality.Rectangle.Kernel.kernel_monotoneOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:56:54.562794+00:00
-- url     : https://prove2.me/theorems/33c99544-a6fd-5ee1-97a4-b94f24310d56
-- title:
--   Kernel: kernel monotone On
-- statement:
--   The Kernel construction uses the kernel monotone On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Kernel.lean#L162-L163
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Kernel.lean#L162-L163

import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Kernel
open Set
open Concrete

theorem SquareMaximality.Rectangle.Kernel.kernel_monotoneOn : MonotoneOn kernel (Icc (0 : ℝ) 1) := by sorry
