-- Prove2me | Theorems.hex_3a.hex_6f.Thm_SignedLaplacianCore_clique_single_even_mult
-- name    : SignedLaplacianCore.clique_single_even_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:20:53.416797+00:00
-- url     : https://prove2.me/theorems/3a6fc6b8-0c40-535d-b703-9eacf0c26fd2
-- title:
--   Clique single even mult (ARR-2026-1J4TWXRBZN9N3AT9)
-- statement:
--   Formalized theorem `SignedLaplacianCore.clique_single_even_mult` from **Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Antiperiodic Chebyshev Prism Classifications** (`ARR-2026-1J4TWXRBZN9N3AT9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L39-L41

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.clique_single_even_mult (n : Nat) (hn : 4 ≤ n) :
    1 + 2 + (n - 4) + 1 = n := by sorry
