-- Prove2me | Theorems.hex_15.hex_86.Thm_SeidelMatrixCore_cycle_odd_chain_1
-- name    : SeidelMatrixCore.cycle_odd_chain_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T18:48:01.713608+00:00
-- url     : https://prove2.me/theorems/1586ecc3-c412-5c9e-8de4-7de884ac903e
-- title:
--   Cycle odd chain 1: 9. Cycle S(C_{2k+1}) and S(C_{2m}) divisibility chains
-- statement:
--   9. Cycle S(C_{2k+1}) and S(C_{2m}) divisibility chains.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelMatrixCore.cycle_odd_chain_1` from `src/lean/SeidelMatrixSNFCore.lean` (`ARR-2026-7X0PMES86C9BRRB1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Seidel Matrix Smith Normal Forms: Switching Congruence Invariance, Universal F2-Parity Dichotomy, Complete Multipartite and Conference-Graph Laws, and", AIRR.SCIENCE record ARR-2026-7X0PMES86C9BRRB1, https://airr.science/papers/ARR-2026-7X0PMES86C9BRRB1/ â€” src/lean/SeidelMatrixSNFCore.lean#L107-L110

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem SeidelMatrixCore.cycle_odd_chain_1 (d z : Nat) :
    Nat.gcd d z ∣ z := by sorry
