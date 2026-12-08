-- Prove2me | Theorems.hex_41.hex_b4.Thm_LineGraphCore_triangular_even_chain_2
-- name    : LineGraphCore.triangular_even_chain_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T19:34:06.673081+00:00
-- url     : https://prove2.me/theorems/41b452be-e5f0-5da5-872d-1a752eab197f
-- title:
--   Triangular even chain 2 (ARR-2026-7J8Y4Q5ZDH9S2VC6)
-- statement:
--   Formalized theorem `LineGraphCore.triangular_even_chain_2` from **Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifications, and Period-3 Cyclotomic Wheel Line-Graph Laws** (`ARR-2026-7J8Y4Q5ZDH9S2VC6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/LineGraphAdjacencyCore.lean` (`ARR-2026-7J8Y4Q5ZDH9S2VC6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifica", AIRR.SCIENCE record ARR-2026-7J8Y4Q5ZDH9S2VC6, https://airr.science/papers/ARR-2026-7J8Y4Q5ZDH9S2VC6/ â€” src/lean/LineGraphAdjacencyCore.lean#L77-L82

theorem LineGraphCore.triangular_even_chain_2 (k : Nat) (hk : 3 ≤ k) :
    2 * (2 * k - 4) ∣ (2 * k - 2) * (2 * k - 4) := by sorry
