-- Prove2me | Theorems.hex_1f.hex_18.Thm_SignedLaplacianCore_prism_mod2_mult
-- name    : SignedLaplacianCore.prism_mod2_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:49:25.705416+00:00
-- url     : https://prove2.me/theorems/1f1849c3-8456-58d0-bd69-96e1049ad7f0
-- title:
--   Prism mod2 mult (ARR-2026-1J4TWXRBZN9N3AT9)
-- statement:
--   Formalized theorem `SignedLaplacianCore.prism_mod2_mult` from **Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Antiperiodic Chebyshev Prism Classifications** (`ARR-2026-1J4TWXRBZN9N3AT9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L131-L133

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.prism_mod2_mult (r : Nat) :
    (8 * r + 2) + 2 = 2 * (4 * r + 2) := by sorry
