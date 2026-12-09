-- Prove2me | Theorems.hex_1e.hex_5d.Thm_JoinMultipartiteSNFCore_gen_wheel_even_count
-- name    : JoinMultipartiteSNFCore.gen_wheel_even_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:13:30.393693+00:00
-- url     : https://prove2.me/theorems/1e5d6eb9-deb8-5832-a9de-b03ac93953bf
-- title:
--   Gen wheel even count: 11. Theorem 4.1(ii): Generalized wheel K_a v C_{2s} (even m = 2s) order balance
-- statement:
--   11. Theorem 4.1(ii): Generalized wheel K_a v C_{2s} (even m = 2s) order balance.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.gen_wheel_even_count` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L79-L82

theorem JoinMultipartiteSNFCore.gen_wheel_even_count (a s : Nat) (ha : a ≥ 1) (hs : s ≥ 2) :
    (a + 2 * s - 3) + 1 + 1 + 1 = a + 2 * s := by sorry
