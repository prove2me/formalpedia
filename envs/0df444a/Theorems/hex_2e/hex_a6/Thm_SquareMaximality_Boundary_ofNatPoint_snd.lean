-- Prove2me | Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
-- name    : SquareMaximality.Boundary.ofNatPoint_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:07.434564+00:00
-- url     : https://prove2.me/theorems/2ea685ec-50cf-5437-8fb8-3f388e6cde00
-- title:
--   Boundary: of Nat Point snd
-- statement:
--   The Boundary construction uses the of Nat Point snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L25-L25
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean#L25-L25

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.ofNatPoint_snd (z : LatticePoint) : (ofNatPoint z).2 = (z.2 : ℤ) := by sorry

attribute [defeq] SquareMaximality.Boundary.ofNatPoint_snd
