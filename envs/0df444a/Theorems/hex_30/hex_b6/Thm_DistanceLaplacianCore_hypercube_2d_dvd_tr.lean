-- Prove2me | Theorems.hex_30.hex_b6.Thm_DistanceLaplacianCore_hypercube_2d_dvd_tr
-- name    : DistanceLaplacianCore.hypercube_2d_dvd_tr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:56:21.135967+00:00
-- url     : https://prove2.me/theorems/30b6e5b2-d210-50ad-93a8-e37ceb86418f
-- title:
--   Hypercube 2d dvd tr: 5. Hypercube divisibility chain: 2*d | d * 2^(d-1) | d*(d+1) * 2^(2d-3) for all d >= 3
-- statement:
--   5. Hypercube divisibility chain: 2*d | d * 2^(d-1) | d*(d+1) * 2^(2d-3) for all d >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianCore.hypercube_2d_dvd_tr` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-0CZQTD01EN9N6RBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L136-L144

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem DistanceLaplacianCore.hypercube_2d_dvd_tr (d : Nat) (hd : 3 ≤ d) :
    (2 * d) ∣ (d * 2 ^ (d - 1)) := by sorry
