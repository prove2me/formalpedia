-- Prove2me | Theorems.hex_34.hex_f0.Thm_JoinMultipartiteSNFCore_gen_wheel_odd_singular_iff
-- name    : JoinMultipartiteSNFCore.gen_wheel_odd_singular_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:13:53.949655+00:00
-- url     : https://prove2.me/theorems/34f0ab73-205a-52bb-baf3-be134bc9a993
-- title:
--   Gen wheel odd singular iff: 15. Theorem 4.1(i): Complete Diophantine classification of singular odd wheels:
-- statement:
--   15. Theorem 4.1(i): Complete Diophantine classification of singular odd wheels:
--       (a - 2) * (2*r + 1) = 4 * (a - 1) for a >= 2, r >= 1 holds iff (a, r) = (6, 2) (i.e. K_6 v C_5).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.gen_wheel_odd_singular_iff` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L123-L154

theorem JoinMultipartiteSNFCore.gen_wheel_odd_singular_iff (a r : Nat) (ha : a ≥ 2) (hr : r ≥ 1) :
    (a - 2) * (2 * r + 1) = 4 * (a - 1) ↔ (a = 6 ∧ r = 2) := by sorry
