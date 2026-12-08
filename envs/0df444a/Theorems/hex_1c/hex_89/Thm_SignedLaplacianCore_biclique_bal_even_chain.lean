-- Prove2me | Theorems.hex_1c.hex_89.Thm_SignedLaplacianCore_biclique_bal_even_chain
-- name    : SignedLaplacianCore.biclique_bal_even_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:39:37.867881+00:00
-- url     : https://prove2.me/theorems/1c891034-f06d-5546-bda9-e48a80bd22b0
-- title:
--   Biclique bal even chain (ARR-2026-1J4TWXRBZN9N3AT9)
-- statement:
--   Formalized theorem `SignedLaplacianCore.biclique_bal_even_chain` from **Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Antiperiodic Chebyshev Prism Classifications** (`ARR-2026-1J4TWXRBZN9N3AT9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L95-L98

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.biclique_bal_even_chain (k : Nat) :
    (2 * k) ∣ ((2 * k) * (2 * k - 1) * (2 * k - 1)) := by sorry
