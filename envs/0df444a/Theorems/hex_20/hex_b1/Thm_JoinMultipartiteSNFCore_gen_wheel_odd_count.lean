-- Prove2me | Theorems.hex_20.hex_b1.Thm_JoinMultipartiteSNFCore_gen_wheel_odd_count
-- name    : JoinMultipartiteSNFCore.gen_wheel_odd_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:13:24.547635+00:00
-- url     : https://prove2.me/theorems/20b1a88e-4672-506f-aeff-82c1c3282c1e
-- title:
--   Gen wheel odd count: 10. Theorem 4.1(i): Generalized wheel K_a v C_m (odd m) order balance
-- statement:
--   10. Theorem 4.1(i): Generalized wheel K_a v C_m (odd m) order balance.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.gen_wheel_odd_count` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L74-L77

theorem JoinMultipartiteSNFCore.gen_wheel_odd_count (a m : Nat) (ha : a ≥ 1) (hm : m ≥ 3) :
    (a + m - 1) + 1 = a + m := by sorry
