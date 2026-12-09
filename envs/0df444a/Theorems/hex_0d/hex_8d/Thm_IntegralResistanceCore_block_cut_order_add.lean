-- Prove2me | Theorems.hex_0d.hex_8d.Thm_IntegralResistanceCore_block_cut_order_add
-- name    : IntegralResistanceCore.block_cut_order_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:11:54.901255+00:00
-- url     : https://prove2.me/theorems/0d8d2712-a690-5f2f-82b8-7ffac7fc222b
-- title:
--   Block cut order add: 13. Block-cut tree vertex-count conservation: N = 1 + sum_i (n_i - 1)
-- statement:
--   13. Block-cut tree vertex-count conservation: N = 1 + sum_i (n_i - 1)
--       for merging two block-cut subtrees at a cut vertex.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntegralResistanceCore.block_cut_order_add` from `src/lean/IntegralResistanceMatrixCore.lean` (`ARR-2026-345T4SPZAQ8ECBJF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral 2-Forest Resistance Matrices: Adjugate-Laplacian Gromov Congruence, Critical-Group Interlacing Duality, Exact F2-Rank {0, 2} Parity Dichotomy", AIRR.SCIENCE record ARR-2026-345T4SPZAQ8ECBJF, https://airr.science/papers/ARR-2026-345T4SPZAQ8ECBJF/ â€” src/lean/IntegralResistanceMatrixCore.lean#L202-L206

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem IntegralResistanceCore.block_cut_order_add (N1 N2 : Nat) (h1 : 1 ≤ N1) (h2 : 1 ≤ N2) :
    (N1 + N2 - 1) - 1 = (N1 - 1) + (N2 - 1) := by sorry
