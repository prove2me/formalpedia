-- Prove2me | Theorems.hex_1b.hex_91.Thm_SignedLaplacianCore_biclique_bal_odd_mult
-- name    : SignedLaplacianCore.biclique_bal_odd_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:35:26.213293+00:00
-- url     : https://prove2.me/theorems/1b91c8ac-fd37-5e1f-a9a4-39b9e7998711
-- title:
--   Biclique bal odd mult: 9. Single-negative-edge balanced (K_{a,a}, K_{1,1}^-) odd and even multiplicity balances
-- statement:
--   9. Single-negative-edge balanced (K_{a,a}, K_{1,1}^-) odd and even multiplicity balances.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedLaplacianCore.biclique_bal_odd_mult` from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L77-L80

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.biclique_bal_odd_mult (a : Nat) (ha : 3 ≤ a) :
    4 + (2 * a - 5) + 1 = 2 * a := by sorry
