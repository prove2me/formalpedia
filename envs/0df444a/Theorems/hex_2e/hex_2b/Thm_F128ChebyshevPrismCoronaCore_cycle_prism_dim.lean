-- Prove2me | Theorems.hex_2e.hex_2b.Thm_F128ChebyshevPrismCoronaCore_cycle_prism_dim
-- name    : F128ChebyshevPrismCoronaCore.cycle_prism_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:18:52.501837+00:00
-- url     : https://prove2.me/theorems/2e2b82b3-0e50-580f-9ebc-9db72087aac2
-- title:
--   Cycle prism dim: 2. Cycle prism ambient order matches unit block + 2n core for r >= 2
-- statement:
--   2. Cycle prism ambient order matches unit block + 2n core for r >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.cycle_prism_dim` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L27-L33

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.cycle_prism_dim (n r : Nat) (hr : 2 <= r) :
    n * (r - 2) + 2 * n = n * r := by sorry
