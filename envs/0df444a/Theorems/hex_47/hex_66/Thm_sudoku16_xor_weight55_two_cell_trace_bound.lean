-- Prove2me | Theorems.hex_47.hex_66.Thm_sudoku16_xor_weight55_two_cell_trace_bound
-- name    : sudoku16_xor_weight55_two_cell_trace_bound
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-14T20:01:15.033746+00:00
-- url     : https://prove2.me/theorems/47667158-e240-507f-af08-2a0dc800e2ba
-- title:
--   A seven-hole bound on the four XOR diagonals of the weight-55 heavy panel
-- statement:
--   Fix the heavy panel $H=(1,1)$ and use $(b,c)$ for the sixteen positions in a panel. Choose clues outside $H$ with at most six in $(0,0)$ and at most five in every other exterior panel. The anchor $(0,2)$ has the five positions of the public canonical mask $33091$.
--
--   A translated short change missed by the exterior clues leaves a trace, its intersection with $H$. For each $d$ in the four-element XOR group, choose a set $I_d$ of positions on the diagonal $b\mathbin{\mathrm{xor}}c=d$. Require that $I_d$ contain no entire trace of size zero, one, or two, for every $d$. Then
--   $$\sum_d |I_d|\le 7.$$
--   Thus the finite problem is to bound the sum of four independence numbers on four vertices each. An empty trace rules out the exterior choice. A singleton forbids a vertex, and a pair forbids taking its two endpoints together. The mission's short-change masks and the canonical anchor fix all input data.
-- source:
--   Weight 55, public case 52 of Gonçalo Perdigão’s XOR Sudoku mission. Four-diagonal projection of the translated short changes in https://prove2.me/definitions/7009e37d-b6f5-5ef0-a800-566c73a26b4b .

import Definitions.hex_70.hex_09.Def_sudoku16_xor_84_normalized_case
open Xor84PublicCases.Sudoku81 Xor84PublicCases.Xor84Incidence Xor84PublicCases.Xor84ShortPanel

theorem sudoku16_xor_weight55_two_cell_trace_bound :
    let heavy : Pair := (1, 1)
    let anchor : Pair := (0, 2)
    ∀ rows : Pair → Finset Pair,
      rows heavy = ∅ →
      (∀ k, k ≠ heavy → (rows k).card ≤ if k = (0, 0) then 6 else 5) →
      (∀ j, j ∈ rows anchor ↔ canonical.testBit (pairIndex j) = true) →
      ∀ holes : Q → Finset Pair,
        (∀ d, ∀ j ∈ holes d, xor4 j.1 j.2 = d) →
        (∀ d, ∀ m ∈ shortMasks, ∀ t : Cell,
          (∀ k, ∀ j ∈ rows k, m.testBit (idx (shift (slot true k j) t)) ≠ true) →
          let trace := Finset.univ.filter fun j : Pair =>
            m.testBit (idx (shift (slot true heavy j) t)) = true
          trace.card ≤ 2 → ¬ trace ⊆ holes d) →
        (∑ d : Q, (holes d).card) ≤ 7 := by sorry
