-- Prove2me | Theorems.hex_0c.hex_9e.Thm_Scott1980_Neighborhood_Exercise516_iterElem_succ_eq
-- name    : Scott1980.Neighborhood.Exercise516.iterElem_succ_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:16:16.569897+00:00
-- url     : https://prove2.me/theorems/0c9eaf0e-b5d0-5b46-91c9-7eef789f6fdb
-- title:
--   Exercise516: iter Elem succ eq
-- statement:
--   **Exercise 5.16 (the approximants).** The `(k+1)`-st approximant of the least fixed point is the
--   partial element of the `k`-fold Thue–Morse morphism iterate of `[0]`:
--   `Φᵏ⁺¹(⊥) = (expandᵏ[0])⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L137-L145
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L137-L145

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.iterElem_succ_eq (k : ℕ) :
    tmOp.iterElem (k + 1) = strBot (expand^[k] [false]) := by sorry
