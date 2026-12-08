-- Prove2me | Theorems.hex_48.hex_4e.Thm_F128ChebyshevPrismCoronaCore_path_prism_dim
-- name    : F128ChebyshevPrismCoronaCore.path_prism_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:18:43.665697+00:00
-- url     : https://prove2.me/theorems/484ecc7b-ad4f-5202-b839-825feba71375
-- title:
--   Path prism dim: 1. Path prism ambient order matches unit block + reduced core
-- statement:
--   1. Path prism ambient order matches unit block + reduced core.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.path_prism_dim` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L18-L24

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.path_prism_dim (n r : Nat) (hr : 1 <= r) :
    n * (r - 1) + n = n * r := by sorry
