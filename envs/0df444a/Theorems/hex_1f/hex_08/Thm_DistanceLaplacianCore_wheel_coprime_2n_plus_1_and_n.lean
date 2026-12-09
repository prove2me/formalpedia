-- Prove2me | Theorems.hex_1f.hex_08.Thm_DistanceLaplacianCore_wheel_coprime_2n_plus_1_and_n
-- name    : DistanceLaplacianCore.wheel_coprime_2n_plus_1_and_n
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T01:55:23.249587+00:00
-- url     : https://prove2.me/theorems/1f083b36-dc94-57ec-a2f0-1b28a4edfbc8
-- title:
--   Wheel coprime 2n plus 1 and n: 2. Coprimality laws for wheel Chebyshev splitting (2n + 1 vs. 2n - 3, n, and m)
-- statement:
--   2. Coprimality laws for wheel Chebyshev splitting (2n + 1 vs. 2n - 3, n, and m).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DistanceLaplacianCore.wheel_coprime_2n_plus_1_and_n` from `src/lean/DistanceLaplacianSNFCore.lean` (`ARR-2026-0CZQTD01EN9N6RBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Distance Laplacian and Distance Signless Laplacian Smith Normal Forms: Diameter-2 Complement Duality, Exact Complete Multipartite and Chebysh", AIRR.SCIENCE record ARR-2026-0CZQTD01EN9N6RBP, https://airr.science/papers/ARR-2026-0CZQTD01EN9N6RBP/ â€” src/lean/DistanceLaplacianSNFCore.lean#L39-L62

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem DistanceLaplacianCore.wheel_coprime_2n_plus_1_and_n (n : Nat) :
    Nat.gcd (2 * n + 1) n = 1 := by sorry
