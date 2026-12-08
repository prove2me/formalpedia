-- Prove2me | Theorems.hex_18.hex_d5.Thm_SignedLaplacianCore_prism_mod0_chain
-- name    : SignedLaplacianCore.prism_mod0_chain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:53:09.962744+00:00
-- url     : https://prove2.me/theorems/18d589c5-db99-52b1-9157-13d2371e8d2b
-- title:
--   Prism mod0 chain (ARR-2026-1J4TWXRBZN9N3AT9)
-- statement:
--   Formalized theorem `SignedLaplacianCore.prism_mod0_chain` from **Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Antiperiodic Chebyshev Prism Classifications** (`ARR-2026-1J4TWXRBZN9N3AT9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L140-L142

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.prism_mod0_chain (r : Nat) :
    2 ∣ (2 * chebC (2 * r)) := by sorry
