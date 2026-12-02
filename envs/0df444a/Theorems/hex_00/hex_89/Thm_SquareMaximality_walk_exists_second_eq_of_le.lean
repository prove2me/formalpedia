-- Prove2me | Theorems.hex_00.hex_89.Thm_SquareMaximality_walk_exists_second_eq_of_le
-- name    : SquareMaximality.walk_exists_second_eq_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:09:18.232151+00:00
-- url     : https://prove2.me/theorems/0089a9f0-a289-5f48-924c-26e4b3b3c286
-- title:
--   Square Maximality: walk exists second eq of le
-- statement:
--   A lattice walk whose endpoints lie on opposite sides of a horizontal
--   level visits that level.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Degenerate.lean#L20-L43
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Degenerate.lean#L20-L43

import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph

theorem SquareMaximality.walk_exists_second_eq_of_le
    {S : Finset Point} {u v : {p : Point // p ∈ S}}
    (w : (inducedGrid S).Walk u v) (y : ℤ)
    (hu : u.1.2 ≤ y) (hv : y ≤ v.1.2) :
    ∃ z ∈ w.support, z.1.2 = y := by sorry
