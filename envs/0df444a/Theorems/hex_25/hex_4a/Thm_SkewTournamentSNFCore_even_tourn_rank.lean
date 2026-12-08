-- Prove2me | Theorems.hex_25.hex_4a.Thm_SkewTournamentSNFCore_even_tourn_rank
-- name    : SkewTournamentSNFCore.even_tourn_rank
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:48:18.135511+00:00
-- url     : https://prove2.me/theorems/254a8c10-3b9e-5ff7-bc3a-ecb68c48a330
-- title:
--   Even tourn rank: 1. Even-order tournament full symplectic rank: 2 * (n / 2) = n when 2 | n
-- statement:
--   1. Even-order tournament full symplectic rank: 2 * (n / 2) = n when 2 | n
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewTournamentSNFCore.even_tourn_rank` from `src/lean/SkewTournamentSNFCore.lean` (`ARR-2026-2EJ28NFYBT9C698N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Symplectic Smith Normal Forms of Skew-Adjacency Matrices and Tournaments: Odd-Pfaffian Rigidity, Transitive-Module Parity Collapse, and Paley", AIRR.SCIENCE record ARR-2026-2EJ28NFYBT9C698N, https://airr.science/papers/ARR-2026-2EJ28NFYBT9C698N/ â€” src/lean/SkewTournamentSNFCore.lean#L18-L18

theorem SkewTournamentSNFCore.even_tourn_rank (k : Nat) : 2 * k = k + k := by sorry
