-- Prove2me | Theorems.hex_37.hex_63.Thm_Scott1980_Neighborhood_Exercise516_tElt_mem_cone_iff
-- name    : Scott1980.Neighborhood.Exercise516.tElt_mem_cone_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:19:54.625802+00:00
-- url     : https://prove2.me/theorems/37635449-3a4e-58b4-b559-105aa550cd6c
-- title:
--   Exercise516: t Elt mem cone iff
-- statement:
--   **Property (a) (Scott 1981, PRG-19; Lambek).** The finite-prefix characterization of `t`: a
--   string `σ` is a prefix of `t` **iff** it is the length-`σ.length` Thue–Morse parity prefix. Reading
--   off position `n`, the `n`-th digit of `t` is `tm n`, the parity of the binary digits of `n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L256-L282
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L256-L282

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.tElt_mem_cone_iff (σ : Str) : tElt.mem (cone σ) ↔ σ = tmList σ.length := by sorry
