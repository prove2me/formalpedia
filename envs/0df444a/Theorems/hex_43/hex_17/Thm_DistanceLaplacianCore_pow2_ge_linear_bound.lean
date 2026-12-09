-- Prove2me | Theorems.hex_43.hex_17.Thm_DistanceLaplacianCore_pow2_ge_linear_bound
-- name    : DistanceLaplacianCore.pow2_ge_linear_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:56:14.810023+00:00
-- url     : https://prove2.me/theorems/4317d1f3-4d3c-5949-9b45-a0733636cdd8
-- title:
--   Pow2 ge linear bound: 4. Hypercube Q_d (d >= 3) exact cardinality, divisibility, and multiplicity conservation
-- statement:
--   4. Hypercube Q_d (d >= 3) exact cardinality, divisibility, and multiplicity conservation.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianCore.pow2_ge_linear_bound` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-0CZQTD01EN9N6RBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L101-L114

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem DistanceLaplacianCore.pow2_ge_linear_bound (d : Nat) (hd : 3 ≤ d) :
    2 * d + 2 ≤ 2 ^ d := by sorry
