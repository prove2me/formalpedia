-- Prove2me | Theorems.hex_2b.hex_21.Thm_FrontierF131_multi_tree_p4_fork5_invariant_product
-- name    : FrontierF131.multi_tree_p4_fork5_invariant_product
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:45:13.676889+00:00
-- url     : https://prove2.me/theorems/2b21d8ed-6bd9-5829-a7cf-a60e45c6b576
-- title:
--   Multi tree p4 fork5 invariant product: 13. Star-equivalence invariant product check on P4 (3 edges) + Fork5 (4 edges), S_T = 7:
-- statement:
--   13. Star-equivalence invariant product check on P4 (3 edges) + Fork5 (4 edges), S_T = 7:
--       SNF(D(K_{1,7})) = [1, 1, 2^5, 14], product = 448 = 2^{S_T - 2} * 2 * S_T.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF131.multi_tree_p4_fork5_invariant_product` from `src/lean/CartesianDistanceHammingSNFCore.lean` (`ARR-2026-6DW6TP5GA69CWAZZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Integral Smith Normal Forms of Distance Matrices on Cartesian Products, Mixed Hamming Graphs, and Arbitrary Tree-Hamming Hybrids", AIRR.SCIENCE record ARR-2026-6DW6TP5GA69CWAZZ, https://airr.science/papers/ARR-2026-6DW6TP5GA69CWAZZ/ â€” src/lean/CartesianDistanceHammingSNFCore.lean#L103-L107

theorem FrontierF131.multi_tree_p4_fork5_invariant_product :
    (2 ^ (7 - 2) * (2 * 7) : Nat) = 448 ∧ (1 * 1 * 2 * 2 * 2 * 2 * 2 * 14 : Nat) = 448 := by sorry
