-- Prove2me | Theorems.hex_20.hex_d3.Thm_DistanceLaplacianCore_fan_dl_mult_sum
-- name    : DistanceLaplacianCore.fan_dl_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:55:46.303429+00:00
-- url     : https://prove2.me/theorems/20d38f09-2136-5973-a5f6-3e8d53fc8237
-- title:
--   Fan dl mult sum: 3. Wheel and Fan multiplicity sums
-- statement:
--   3. Wheel and Fan multiplicity sums.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianCore.fan_dl_mult_sum` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-0CZQTD01EN9N6RBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L88-L91

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem DistanceLaplacianCore.fan_dl_mult_sum (n : Nat) (hn : 2 ≤ n) :
    (n - 1) + 1 + 1 = n + 1 := by sorry
