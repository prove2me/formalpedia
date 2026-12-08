-- Prove2me | Theorems.hex_23.hex_d9.Thm_LineGraphCore_triangular_odd_mult_sum
-- name    : LineGraphCore.triangular_odd_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T19:27:53.234223+00:00
-- url     : https://prove2.me/theorems/23d9fa95-7f61-527f-bb54-04aab4156757
-- title:
--   Triangular odd mult sum: 2. Triangular graph T(n) = L(K_n) (n >= 5) edge count and multiplicity sums:
-- statement:
--   2. Triangular graph T(n) = L(K_n) (n >= 5) edge count and multiplicity sums:
--       M = n*(n - 1)/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LineGraphCore.triangular_odd_mult_sum` from `src/lean/LineGraphAdjacencyCore.lean` (`ARR-2026-7J8Y4Q5ZDH9S2VC6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifica", AIRR.SCIENCE record ARR-2026-7J8Y4Q5ZDH9S2VC6, https://airr.science/papers/ARR-2026-7J8Y4Q5ZDH9S2VC6/ â€” src/lean/LineGraphAdjacencyCore.lean#L29-L47

theorem LineGraphCore.triangular_odd_mult_sum (k : Nat) (hk : 2 ≤ k) :
    let n := 2 * k + 1
    let M := n * (n - 1) / 2
    (n - 1) + (M - 2 * n + 2) + (n - 2) + 1 = M := by sorry
