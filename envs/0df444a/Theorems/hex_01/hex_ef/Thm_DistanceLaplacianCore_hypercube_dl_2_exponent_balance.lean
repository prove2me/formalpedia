-- Prove2me | Theorems.hex_01.hex_ef.Thm_DistanceLaplacianCore_hypercube_dl_2_exponent_balance
-- name    : DistanceLaplacianCore.hypercube_dl_2_exponent_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:57:13.963774+00:00
-- url     : https://prove2.me/theorems/01ef3d09-ed2a-5c2f-8c9c-f2a99b2c5a77
-- title:
--   Hypercube dl 2 exponent balance (ARR-2026-0CZQTD01EN9N6RBP)
-- statement:
--   Formalized theorem `DistanceLaplacianCore.hypercube_dl_2_exponent_balance` from **Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebyshev Fan-Wheel Laws, and Complete Hypercube Q_d Classifications** (`ARR-2026-0CZQTD01EN9N6RBP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-0CZQTD01EN9N6RBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L180-L214

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem DistanceLaplacianCore.hypercube_dl_2_exponent_balance (d : Nat) (hd : 3 ≤ d) :
    (d - 2) + 1 + (d - 1) * (2 ^ d - 2 * d - 2) + d * (2 * d - 3)
      = (d - 1) * (2 ^ d - 1) - d := by sorry
