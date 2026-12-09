-- Prove2me | Theorems.hex_02.hex_fe.Thm_F136SymmetricDesignLeviCore_levi_handshake
-- name    : F136SymmetricDesignLeviCore.levi_handshake
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:11:49.083593+00:00
-- url     : https://prove2.me/theorems/02fee9b2-34f0-57a9-9439-48e1453a63c7
-- title:
--   Levi handshake: 4. Bipartite Levi graph total vertex and edge counts: |V| = 2*v, |E| = v*k, 2*|E| = (2*v)*k
-- statement:
--   4. Bipartite Levi graph total vertex and edge counts: |V| = 2*v, |E| = v*k, 2*|E| = (2*v)*k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F136SymmetricDesignLeviCore.levi_handshake` from `src/lean/SymmetricDesignLeviSNFCore.lean` (`ARR-2026-5Z9HKV2YWX9FABNT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral and Prime-Local Smith Normal Forms of Levi Graphs of Symmetric (v, k, lambda)-Designs Across Adjacency, Laplacian, Signless Laplacian, and Distance Ope", AIRR.SCIENCE record ARR-2026-5Z9HKV2YWX9FABNT, https://airr.science/papers/ARR-2026-5Z9HKV2YWX9FABNT/ â€” src/lean/SymmetricDesignLeviSNFCore.lean#L29-L31

theorem F136SymmetricDesignLeviCore.levi_handshake (v k : Nat) :
    2 * (v * k) = (2 * v) * k := by sorry
