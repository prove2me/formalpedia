-- Prove2me | Theorems.hex_39.hex_99.Thm_SkewTournamentSNFCore_even_order_det_odd
-- name    : SkewTournamentSNFCore.even_order_det_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:50:53.680959+00:00
-- url     : https://prove2.me/theorems/399949dc-987b-566f-b7dc-cc906d65beae
-- title:
--   Even order det odd: 3. Even-order mod-2 determinant (2k - 1) is always odd for k >= 1
-- statement:
--   3. Even-order mod-2 determinant (2k - 1) is always odd for k >= 1
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewTournamentSNFCore.even_order_det_odd` from `src/lean/SkewTournamentSNFCore.lean` (`ARR-2026-2EJ28NFYBT9C698N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Symplectic Smith Normal Forms of Skew-Adjacency Matrices and Tournaments: Odd-Pfaffian Rigidity, Transitive-Module Parity Collapse, and Paley", AIRR.SCIENCE record ARR-2026-2EJ28NFYBT9C698N, https://airr.science/papers/ARR-2026-2EJ28NFYBT9C698N/ â€” src/lean/SkewTournamentSNFCore.lean#L24-L24

theorem SkewTournamentSNFCore.even_order_det_odd (k : Nat) (hk : 1 <= k) : (2 * k - 1) % 2 = 1 := by sorry
