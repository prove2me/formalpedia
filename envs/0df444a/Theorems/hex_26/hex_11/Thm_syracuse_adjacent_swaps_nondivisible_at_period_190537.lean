-- Prove2me | Theorems.hex_26.hex_11.Thm_syracuse_adjacent_swaps_nondivisible_at_period_190537
-- name    : syracuse_adjacent_swaps_nondivisible_at_period_190537
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:36:07.50056+00:00
-- url     : https://prove2.me/theorems/26113c45-5937-59e1-bb40-c3ba2c768a2d
-- title:
--   Affine nondivisibility after one cyclic adjacent swap at Syracuse period 190537
-- statement:
--   At period $190537$ and total valuation $301994$, form the lower mechanical word with letters $e_j=\lfloor(j+1)301994/190537\rfloor-\lfloor j301994/190537\rfloor$. Swap any cyclically adjacent pair of letters, including the pair crossing the boundary, and rotate arbitrarily. Then $2^{301994}-3^{190537}$ does not divide the affine constant of the resulting word.
-- source:
--   Explicit refinement of https://prove2.me/theorems/f8c71fe0-345c-5c60-81f0-c55cd5bee713 and https://prove2.me/theorems/2203b68b-6f67-5806-a336-b8096581646c. For the floor-word construction see M. Lothaire, Algebraic Combinatorics on Words, §2.1.

import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Mathlib.Data.List.Rotate

theorem syracuse_adjacent_swaps_nondivisible_at_period_190537 (i d : ℕ) (hi : i < 190537) :
    let e := fun j : ℕ => (j+1)*301994/190537 - j*301994/190537
    let w :=
      if i = 190536 then (List.range' 1 190535).map e ++ [e 0, e 190536]
      else (List.range' 0 i).map e ++ [e (i+1), e i] ++
        (List.range' (i+2) (190537-(i+2))).map e
    ¬ (2^(301994 : ℕ)-3^(190537 : ℕ)) ∣ syracuseAffineConstant (w.rotate d) := by sorry
