-- Prove2me | Theorems.hex_0a.hex_75.Thm_block_divisor_square_refinement
-- name    : block_divisor_square_refinement
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T13:01:58.073238+00:00
-- url     : https://prove2.me/theorems/0a75d5a1-5ece-58fc-9a85-73962295e23a
-- title:
--   Refining multiplicative blocks preserves square-divisor certificates
-- statement:
--   For any list of natural blocks and any list of their factorizations, every old product obtained with exponents 0,1,2 can be reproduced after refinement; each reachable product divides the square of the product of all blocks.
-- source:
--   Auxiliary combinatorial step for Erdős Problem 242, https://prove2.me/theorems/f7e287e3-3713-433d-9c0a-049b8fefb2fb.

import Mathlib

theorem block_divisor_square_refinement (blocks : List (List ℕ × Fin 3)) :
    let coarse := (blocks.map fun b => b.1.prod ^ (b.2 : ℕ)).prod
    let fine := blocks.flatMap fun b => b.1.map fun v => (v,b.2)
    (fine.map fun u => u.1 ^ (u.2 : ℕ)).prod = coarse ∧
    coarse ∣ ((blocks.map fun b => b.1.prod).prod)^2 := by sorry
