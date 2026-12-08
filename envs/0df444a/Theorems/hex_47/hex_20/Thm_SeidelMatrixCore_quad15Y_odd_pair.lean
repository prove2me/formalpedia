-- Prove2me | Theorems.hex_47.hex_20.Thm_SeidelMatrixCore_quad15Y_odd_pair
-- name    : SeidelMatrixCore.quad15Y_odd_pair
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:58:29.012641+00:00
-- url     : https://prove2.me/theorems/4720807e-9129-5197-aa71-81feb718ced5
-- title:
--   Quad15 Y odd pair: 6. Every positive-index y_m (m >= 1) is odd (hence gcd(y_m, 2) = 1)
-- statement:
--   6. Every positive-index y_m (m >= 1) is odd (hence gcd(y_m, 2) = 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelMatrixCore.quad15Y_odd_pair` from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L61-L72

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.quad15Y_odd_pair (m : Nat) :
    quad15Y (m + 1) % 2 = 1 ∧ quad15Y (m + 2) % 2 = 1 := by sorry
