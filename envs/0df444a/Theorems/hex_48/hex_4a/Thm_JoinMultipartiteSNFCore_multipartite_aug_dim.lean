-- Prove2me | Theorems.hex_48.hex_4a.Thm_JoinMultipartiteSNFCore_multipartite_aug_dim
-- name    : JoinMultipartiteSNFCore.multipartite_aug_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:12:37.207182+00:00
-- url     : https://prove2.me/theorems/484a17d6-b7a4-51be-9fb4-2ac5b00e463e
-- title:
--   Multipartite aug dim: 2. Theorem 3.1(i): Augmented dimension balance k + (N - 2*t - r1) + (t + 1) = N + 1
-- statement:
--   2. Theorem 3.1(i): Augmented dimension balance k + (N - 2*t - r1) + (t + 1) = N + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `JoinMultipartiteSNFCore.multipartite_aug_dim` from `src/lean/JoinMultipartiteSNFCore.lean` (`ARR-2026-60WA7KG71N8B98FE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Joins, Complete Multipartite Graphs, Generalized Wheels, and Lexicographic Products via Augmented Unimodular Cong", AIRR.SCIENCE record ARR-2026-60WA7KG71N8B98FE, https://airr.science/papers/ARR-2026-60WA7KG71N8B98FE/ â€” src/lean/JoinMultipartiteSNFCore.lean#L21-L24

theorem JoinMultipartiteSNFCore.multipartite_aug_dim (N k r1 t : Nat) (hk : k = r1 + t) (hN : N ≥ r1 + 2 * t) :
    k + (N - 2 * t - r1) + (t + 1) = N + 1 := by sorry
