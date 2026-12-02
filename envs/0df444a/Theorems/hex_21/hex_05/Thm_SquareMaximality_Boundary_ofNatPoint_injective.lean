-- Prove2me | Theorems.hex_21.hex_05.Thm_SquareMaximality_Boundary_ofNatPoint_injective
-- name    : SquareMaximality.Boundary.ofNatPoint_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:38.795194+00:00
-- url     : https://prove2.me/theorems/21056308-a7e8-53fe-b3da-91a67101bfc9
-- title:
--   Boundary: of Nat Point injective
-- statement:
--   The Boundary construction uses the of Nat Point injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L27-L33
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L27-L33

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.ofNatPoint_injective : Function.Injective ofNatPoint := by sorry
