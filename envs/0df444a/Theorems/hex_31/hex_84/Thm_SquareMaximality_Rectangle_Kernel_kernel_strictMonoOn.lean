-- Prove2me | Theorems.hex_31.hex_84.Thm_SquareMaximality_Rectangle_Kernel_kernel_strictMonoOn
-- name    : SquareMaximality.Rectangle.Kernel.kernel_strictMonoOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:57:03.528308+00:00
-- url     : https://prove2.me/theorems/3184e954-1ccc-5883-8a45-c224d5cd5fb6
-- title:
--   Kernel: kernel strict Mono On
-- statement:
--   The Kernel construction uses the kernel strict Mono On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Kernel.lean#L141-L160
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Rectangle/Kernel.lean#L141-L160

import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Kernel
open Set
open Concrete

theorem SquareMaximality.Rectangle.Kernel.kernel_strictMonoOn : StrictMonoOn kernel (Icc (0 : ℝ) 1) := by sorry
