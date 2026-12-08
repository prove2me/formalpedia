-- Prove2me | Theorems.hex_00.hex_23.Thm_SignedLaplacianCore_chebB_sample
-- name    : SignedLaplacianCore.chebB_sample
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T08:43:54.499582+00:00
-- url     : https://prove2.me/theorems/0023cda9-33e9-5129-961e-5d43dbedb726
-- title:
--   Cheb B sample (ARR-2026-1J4TWXRBZN9N3AT9)
-- statement:
--   Formalized theorem `SignedLaplacianCore.chebB_sample` from **Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Antiperiodic Chebyshev Prism Classifications** (`ARR-2026-1J4TWXRBZN9N3AT9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SignedLaplacianSNFCore.lean` (`ARR-2026-1J4TWXRBZN9N3AT9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Signed-Graph Laplacians: Double-Cover Odd-Part Splitting, Complete Clique- and Biclique-Frustrated Laws, and Exact Anti", AIRR.SCIENCE record ARR-2026-1J4TWXRBZN9N3AT9, https://airr.science/papers/ARR-2026-1J4TWXRBZN9N3AT9/ â€” src/lean/SignedLaplacianSNFCore.lean#L119-L120

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem SignedLaplacianCore.chebB_sample : chebB 0 = 1 ∧ chebB 1 = 3 ∧ chebB 2 = 11 ∧ chebB 3 = 41 ∧ chebB 4 = 153 := by sorry
